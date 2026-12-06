mod records;
mod rooms;
mod streams;
mod token;
pub mod wire;

use futures_util::{SinkExt, StreamExt};
use query_sync_core::records::Write;
use query_sync_core::room::{Reader, Room};
use query_sync_sqlite::{records::Store as Records, stream::Store as Streams};
use serde_json::Value;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::mpsc::{self, OwnedPermit, Sender};
use tokio::task::{spawn_blocking, AbortHandle};
use tokio_tungstenite::tungstenite::protocol::{
    frame::coding::CloseCode, CloseFrame, WebSocketConfig,
};
use tokio_tungstenite::tungstenite::{Message as Frame, Utf8Bytes};
use wire::{Message, Request};

pub use token::{mint, verify};

pub const APP: &str = "@app";
pub const QUEUE: usize = 64;
pub const TICK_MS: u64 = 20;
pub const PING_MS: u64 = 10_000;
pub const ROOM_TIMEOUT_MS: u64 = 30_000;
pub const READ_BUFFER: usize = 4 * 1024;
pub const MAX_MESSAGE: usize = 1 << 20;

#[derive(Clone, Copy, Debug)]
pub enum Action<'a> {
    Pull,
    Push(&'a Write),
    Append,
    Subscribe,
    Join,
}

pub type Policy = fn(&str, &str, Action, &dyn Fn(&str) -> Option<Vec<u8>>) -> bool;

pub fn members(
    user: &str,
    _scope: &str,
    action: Action,
    get: &dyn Fn(&str) -> Option<Vec<u8>>,
) -> bool {
    let writes_members = matches!(action, Action::Push(w) if w.changes.iter().any(|(k, _)| k.starts_with("members/")));
    user == APP || (!writes_members && get(&format!("members/{user}")).is_some())
}

pub fn now_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_millis() as u64)
}

struct Peer {
    id: u64,
    user: String,
    tx: Sender<Utf8Bytes>,
    writer: AbortHandle,
}

impl Peer {
    fn send_or_kill(&self, m: Utf8Bytes) {
        if self.tx.try_send(m).is_err() {
            self.writer.abort();
        }
    }
}

struct Member {
    peer: Arc<Peer>,
    watch: bool,
    sub: Option<u64>,
    reader: Option<Reader>,
}

impl Member {
    fn gates(&self) -> impl Iterator<Item = Gate> {
        [
            self.watch.then_some(Gate::Pull),
            self.sub.map(|_| Gate::Subscribe),
            self.reader.map(|_| Gate::Join),
        ]
        .into_iter()
        .flatten()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Gate {
    Pull,
    Append,
    Subscribe,
    Join,
}

impl Gate {
    fn action(self) -> Action<'static> {
        match self {
            Gate::Pull => Action::Pull,
            Gate::Append => Action::Append,
            Gate::Subscribe => Action::Subscribe,
            Gate::Join => Action::Join,
        }
    }
}

struct Decision {
    allowed: bool,
    read: Vec<String>,
}

type Decisions = HashMap<(String, Gate), Decision>;

struct Scope {
    room: Room<Value>,
    members: HashMap<u64, Member>,
    decisions: Decisions,
}

impl Scope {
    fn new() -> Scope {
        Scope {
            room: Room::new(ROOM_TIMEOUT_MS),
            members: HashMap::new(),
            decisions: HashMap::new(),
        }
    }

    fn member(&mut self, peer: &Arc<Peer>) -> &mut Member {
        self.members.entry(peer.id).or_insert_with(|| Member {
            peer: peer.clone(),
            watch: false,
            sub: None,
            reader: None,
        })
    }

    fn end(&mut self, c: u64) -> Option<Arc<Peer>> {
        let m = self.members.remove(&c)?;
        if let Some(r) = m.reader {
            self.room.close(r);
            self.room.leave(&m.peer.user, &c.to_string());
        }
        Some(m.peer)
    }

    fn idle(&self) -> bool {
        self.members.is_empty() && self.room.is_empty()
    }
}

struct State {
    records: Records,
    streams: Streams,
    scopes: HashMap<String, Scope>,
}

impl State {
    fn scope(&mut self, scope: &str) -> &mut Scope {
        self.scopes
            .entry(scope.to_string())
            .or_insert_with(Scope::new)
    }
}

pub struct Server {
    secret: Vec<u8>,
    policy: Policy,
    state: Mutex<State>,
    next: AtomicU64,
}

type Error = Box<dyn std::error::Error + Send + Sync>;

fn ws_config() -> WebSocketConfig {
    WebSocketConfig::default()
        .read_buffer_size(READ_BUFFER)
        .max_message_size(Some(MAX_MESSAGE))
        .max_frame_size(Some(MAX_MESSAGE))
}

fn encode(m: &Message) -> Utf8Bytes {
    serde_json::to_string(m)
        .expect("a Message serializes")
        .into()
}

fn denied(scope: String, reason: impl ToString) -> Message {
    Message::Denied {
        scope,
        reason: reason.to_string(),
    }
}

impl Server {
    pub fn new(db: &Path, secret: Vec<u8>, policy: Policy) -> Result<Arc<Server>, Error> {
        Ok(Arc::new(Server {
            secret,
            policy,
            state: Mutex::new(State {
                records: Records::open(db)?,
                streams: Streams::open(db)?,
                scopes: HashMap::new(),
            }),
            next: AtomicU64::new(0),
        }))
    }

    pub async fn run(self: Arc<Self>, listener: TcpListener) {
        let s = self.clone();
        tokio::spawn(async move {
            let mut t = tokio::time::interval(Duration::from_millis(TICK_MS));
            loop {
                t.tick().await;
                let s = s.clone();
                let _ = spawn_blocking(move || s.tick(now_ms())).await;
            }
        });
        loop {
            if let Ok((tcp, _)) = listener.accept().await {
                tokio::spawn(self.clone().connection(tcp));
            }
        }
    }

    pub fn backlog(&self) -> usize {
        let st = self.state.lock().unwrap();
        let peers: HashMap<u64, &Peer> = st
            .scopes
            .values()
            .flat_map(|sc| sc.members.values().map(|m| (m.peer.id, &*m.peer)))
            .collect();
        peers
            .values()
            .map(|p| p.tx.max_capacity() - p.tx.capacity())
            .sum()
    }

    async fn connection(self: Arc<Self>, tcp: TcpStream) {
        let Ok(ws) = tokio_tungstenite::accept_async_with_config(tcp, Some(ws_config())).await
        else {
            return;
        };
        let (mut sink, mut stream) = ws.split();
        let user = match stream.next().await {
            Some(Ok(Frame::Text(t))) => match serde_json::from_str(&t) {
                Ok(Request::Hello { token }) => verify(&self.secret, &token, now_ms() / 1000),
                _ => None,
            },
            _ => None,
        };
        let Some(user) = user else {
            let close = CloseFrame {
                code: CloseCode::Policy,
                reason: "bad token".into(),
            };
            let _ = sink.send(Frame::Close(Some(close))).await;
            return;
        };
        let (tx, mut rx) = mpsc::channel(QUEUE);
        let _ = tx.try_send(encode(&Message::Welcome { user: user.clone() }));
        let mut writer = tokio::spawn(async move {
            let mut ping = tokio::time::interval(Duration::from_millis(PING_MS));
            loop {
                let frame = tokio::select! {
                    m = rx.recv() => match m {
                        Some(t) => Frame::Text(t),
                        None => break,
                    },
                    _ = ping.tick() => Frame::Ping(Default::default()),
                };
                if sink.send(frame).await.is_err() {
                    break;
                }
            }
        });
        let peer = Arc::new(Peer {
            id: self.next.fetch_add(1, Ordering::Relaxed),
            user,
            tx: tx.clone(),
            writer: writer.abort_handle(),
        });
        let mut scopes = HashSet::new();
        loop {
            let frame = tokio::select! {
                f = stream.next() => f,
                _ = &mut writer => break,
            };
            let req = match frame {
                Some(Ok(Frame::Text(t))) => match serde_json::from_str::<Request>(&t) {
                    Ok(Request::Update {
                        scope,
                        counter,
                        value,
                    }) => {
                        let mut st = self.state.lock().unwrap();
                        rooms::update(&mut st, &peer, &scope, counter, value, now_ms());
                        continue;
                    }
                    Ok(req) => req,
                    Err(_) => break,
                },
                Some(Ok(Frame::Pong(_))) => {
                    self.heartbeat(&peer, &scopes, now_ms());
                    continue;
                }
                Some(Ok(Frame::Close(_))) | None | Some(Err(_)) => break,
                Some(Ok(_)) => continue,
            };
            let Ok(permit) = tx.clone().reserve_owned().await else {
                break;
            };
            if let Request::Watch { scope }
            | Request::Subscribe { scope, .. }
            | Request::Join { scope, .. } = &req
            {
                if !scopes.contains(scope) {
                    scopes.insert(scope.clone());
                }
            }
            let (s, p) = (self.clone(), peer.clone());
            if !matches!(
                spawn_blocking(move || s.handle(&p, req, permit)).await,
                Ok(Ok(()))
            ) {
                break;
            }
        }
        writer.abort();
        let s = self.clone();
        let _ = spawn_blocking(move || s.disconnect(peer.id, &scopes)).await;
    }

    fn disconnect(&self, id: u64, scopes: &HashSet<String>) {
        let mut st = self.state.lock().unwrap();
        for scope in scopes {
            if let Some(sc) = st.scopes.get_mut(scope) {
                sc.end(id);
            }
        }
    }

    fn allowed(
        &self,
        records: &Records,
        decisions: &mut Decisions,
        user: &str,
        scope: &str,
        gate: Gate,
    ) -> Result<bool, Error> {
        if let Some(d) = decisions.get(&(user.to_string(), gate)) {
            return Ok(d.allowed);
        }
        let failed = Cell::new(None);
        let read = RefCell::new(Vec::new());
        let allowed = (self.policy)(user, scope, gate.action(), &|k| {
            read.borrow_mut().push(k.to_string());
            records.get(scope, k).unwrap_or_else(|e| {
                failed.set(Some(e));
                None
            })
        });
        if let Some(e) = failed.into_inner() {
            return Err(e.into());
        }
        let read = read.into_inner();
        decisions.insert((user.to_string(), gate), Decision { allowed, read });
        Ok(allowed)
    }

    fn handle(
        &self,
        peer: &Arc<Peer>,
        req: Request,
        reply: OwnedPermit<Utf8Bytes>,
    ) -> Result<(), Error> {
        let user = &peer.user[..];
        let mut st = self.state.lock().unwrap();
        let st = &mut *st;
        let now = now_ms();
        let gate = match &req {
            Request::Hello { .. } | Request::Update { .. } => None,
            Request::Push { scope, .. }
            | Request::Pull { scope, .. }
            | Request::Watch { scope } => Some((scope, Gate::Pull)),
            Request::Append { scope, .. } => Some((scope, Gate::Append)),
            Request::Subscribe { scope, .. } => Some((scope, Gate::Subscribe)),
            Request::Join { scope, .. } => Some((scope, Gate::Join)),
        };
        if let Some((scope, gate)) = gate {
            let State {
                records, scopes, ..
            } = &mut *st;
            let decisions = &mut scopes
                .entry(scope.clone())
                .or_insert_with(Scope::new)
                .decisions;
            if !self.allowed(records, decisions, user, scope, gate)? {
                reply.send(encode(&denied(scope.clone(), "not allowed")));
                return Ok(());
            }
        }
        let msg = match req {
            Request::Hello { .. } => denied(String::new(), "already welcomed"),
            Request::Push { scope, id, changes } => self.push(st, user, scope, id, changes)?,
            Request::Pull {
                scope,
                since,
                queries,
                pending,
            } => records::pull(st, scope, since, &queries, &pending)?,
            Request::Watch { scope } => records::watch(st, peer, scope),
            Request::Append { scope, op, payload } => streams::append(st, scope, op, payload, now)?,
            Request::Subscribe { scope, after } => streams::subscribe(st, peer, scope, after)?,
            Request::Join { scope, value } => rooms::join(st, peer, scope, value, now),
            Request::Update {
                scope,
                counter,
                value,
            } => {
                rooms::update(st, peer, &scope, counter, value, now);
                return Ok(());
            }
        };
        reply.send(encode(&msg));
        Ok(())
    }
}
