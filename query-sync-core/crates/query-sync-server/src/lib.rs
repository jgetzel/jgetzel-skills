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
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::mpsc::{self, OwnedPermit, Sender};
use tokio::task::{spawn_blocking, AbortHandle};
use tokio_tungstenite::tungstenite::protocol::{frame::coding::CloseCode, CloseFrame};
use tokio_tungstenite::tungstenite::Message as Frame;
use wire::{Message, Request};

pub use token::{mint, verify};

pub const APP: &str = "@app";
pub const QUEUE: usize = 64;
pub const TICK_MS: u64 = 50;
pub const PING_MS: u64 = 10_000;
pub const ROOM_TIMEOUT_MS: u64 = 30_000;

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

struct Conn {
    user: String,
    tx: Sender<Message>,
    writer: AbortHandle,
}

struct Scope {
    watch: HashSet<u64>,
    subs: HashMap<u64, u64>,
    room: Room<Value>,
    readers: HashMap<u64, Reader>,
}

impl Scope {
    fn new() -> Scope {
        Scope {
            watch: HashSet::new(),
            subs: HashMap::new(),
            room: Room::new(ROOM_TIMEOUT_MS),
            readers: HashMap::new(),
        }
    }

    fn has(&self, c: u64) -> bool {
        self.watch.contains(&c) || self.subs.contains_key(&c) || self.readers.contains_key(&c)
    }

    fn end(&mut self, c: u64, user: &str) {
        self.watch.remove(&c);
        self.subs.remove(&c);
        if let Some(r) = self.readers.remove(&c) {
            self.room.close(r);
            self.room.leave(user, &c.to_string());
        }
    }

    fn idle(&self) -> bool {
        self.watch.is_empty()
            && self.subs.is_empty()
            && self.readers.is_empty()
            && self.room.is_empty()
    }
}

struct State {
    records: Records,
    streams: Streams,
    conns: HashMap<u64, Conn>,
    scopes: HashMap<String, Scope>,
    next: u64,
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
}

type Error = Box<dyn std::error::Error + Send + Sync>;

fn denied(scope: String, reason: impl ToString) -> Message {
    Message::Denied {
        scope,
        reason: reason.to_string(),
    }
}

fn kill(conns: &HashMap<u64, Conn>, c: u64) {
    if let Some(conn) = conns.get(&c) {
        conn.writer.abort();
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
                conns: HashMap::new(),
                scopes: HashMap::new(),
                next: 0,
            }),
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
        st.conns
            .values()
            .map(|c| c.tx.max_capacity() - c.tx.capacity())
            .sum()
    }

    async fn connection(self: Arc<Self>, tcp: TcpStream) {
        let Ok(ws) = tokio_tungstenite::accept_async(tcp).await else {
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
        let _ = tx.try_send(Message::Welcome { user: user.clone() });
        let mut writer = tokio::spawn(async move {
            let mut ping = tokio::time::interval(Duration::from_millis(PING_MS));
            loop {
                let frame = tokio::select! {
                    m = rx.recv() => match m {
                        Some(m) => Frame::Text(serde_json::to_string(&m).expect("a Message serializes").into()),
                        None => break,
                    },
                    _ = ping.tick() => Frame::Ping(Default::default()),
                };
                if sink.send(frame).await.is_err() {
                    break;
                }
            }
        });
        let conn = Conn {
            user: user.clone(),
            tx: tx.clone(),
            writer: writer.abort_handle(),
        };
        let s = self.clone();
        let Ok(id) = spawn_blocking(move || s.register(conn)).await else {
            return;
        };
        loop {
            let frame = tokio::select! {
                f = stream.next() => f,
                _ = &mut writer => break,
            };
            let req = match frame {
                Some(Ok(Frame::Text(t))) => match serde_json::from_str::<Request>(&t) {
                    Ok(req) => req,
                    Err(_) => break,
                },
                Some(Ok(Frame::Pong(_))) => {
                    let (s, user) = (self.clone(), user.clone());
                    let _ = spawn_blocking(move || s.heartbeat(id, &user, now_ms())).await;
                    continue;
                }
                Some(Ok(Frame::Close(_))) | None | Some(Err(_)) => break,
                Some(Ok(_)) => continue,
            };
            let Ok(permit) = tx.clone().reserve_owned().await else {
                break;
            };
            let (s, user) = (self.clone(), user.clone());
            if spawn_blocking(move || s.handle(id, &user, req, permit))
                .await
                .is_err()
            {
                break;
            }
        }
        writer.abort();
        let s = self.clone();
        let _ = spawn_blocking(move || s.disconnect(id)).await;
    }

    fn register(&self, conn: Conn) -> u64 {
        let mut st = self.state.lock().unwrap();
        st.next += 1;
        let id = st.next;
        st.conns.insert(id, conn);
        id
    }

    fn disconnect(&self, id: u64) {
        let mut st = self.state.lock().unwrap();
        if let Some(conn) = st.conns.remove(&id) {
            for sc in st.scopes.values_mut() {
                sc.end(id, &conn.user);
            }
        }
    }

    fn allowed(&self, records: &Records, user: &str, scope: &str, action: Action) -> bool {
        (self.policy)(user, scope, action, &|k| {
            records.get(scope, k).ok().flatten()
        })
    }

    fn handle(&self, conn: u64, user: &str, req: Request, reply: OwnedPermit<Message>) {
        let mut st = self.state.lock().unwrap();
        let st = &mut *st;
        let now = now_ms();
        let gate = match &req {
            Request::Hello { .. } | Request::Update { .. } => None,
            Request::Push { scope, .. }
            | Request::Pull { scope, .. }
            | Request::Watch { scope } => Some((scope, Action::Pull)),
            Request::Append { scope, .. } => Some((scope, Action::Append)),
            Request::Subscribe { scope, .. } => Some((scope, Action::Subscribe)),
            Request::Join { scope, .. } => Some((scope, Action::Join)),
        };
        if let Some((scope, action)) = gate {
            if !self.allowed(&st.records, user, scope, action) {
                reply.send(denied(scope.clone(), "not allowed"));
                return;
            }
        }
        let msg = match req {
            Request::Hello { .. } => denied(String::new(), "already welcomed"),
            Request::Push { scope, id, changes } => self.push(st, user, scope, id, changes),
            Request::Pull {
                scope,
                since,
                queries,
                pending,
            } => records::pull(st, scope, since, &queries, &pending),
            Request::Watch { scope } => records::watch(st, conn, scope),
            Request::Append { scope, op, payload } => streams::append(st, scope, op, payload, now),
            Request::Subscribe { scope, after } => streams::subscribe(st, conn, scope, after),
            Request::Join { scope, value } => rooms::join(st, conn, user, scope, value, now),
            Request::Update {
                scope,
                counter,
                value,
            } => return rooms::update(st, conn, user, &scope, counter, value, now),
        };
        reply.send(msg);
    }
}
