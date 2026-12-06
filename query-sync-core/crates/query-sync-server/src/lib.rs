mod records;
mod rooms;
mod streams;
mod token;
pub mod wire;

use futures_util::{SinkExt, StreamExt};
use query_sync_core::records::Write;
use query_sync_core::rooms::{Room, Viewer};
use query_sync_sqlite::Store;
use serde_json::Value;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::ops::Deref;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::mpsc::{self, OwnedPermit, Sender};
use tokio::sync::Mutex as AsyncMutex;
use tokio::task::{spawn_blocking, AbortHandle};
use tokio_tungstenite::tungstenite::protocol::{
    frame::coding::CloseCode, CloseFrame, WebSocketConfig,
};
use tokio_tungstenite::tungstenite::{Message as Frame, Utf8Bytes};
use wire::{Kind, Message, Request};

pub use token::mint;
use token::verify;

pub const APP: &str = "@app";
pub const QUEUE: usize = 64;
const TICK_MS: u64 = 20;
const PING_MS: u64 = 10_000;
pub const ROOM_TIMEOUT_MS: u64 = 30_000;
const RECORDS_RETRY_MS: u64 = 7 * 24 * 60 * 60 * 1000;
const READ_BUFFER: usize = 4 * 1024;
pub const MAX_MESSAGE: usize = 1 << 20;
pub const MAX_SCOPES: usize = 256;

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

#[derive(Clone, Copy)]
enum Sub {
    Paging,
    Live(u64),
}

struct Member {
    peer: Arc<Peer>,
    watch: bool,
    sub: Option<Sub>,
    viewer: Option<Viewer>,
}

impl Member {
    fn gates(&self) -> impl Iterator<Item = Gate> {
        [
            self.watch.then_some(Gate::Pull),
            self.sub.map(|_| Gate::Subscribe),
            self.viewer.map(|_| Gate::Join),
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
    tail: Option<(u64, Utf8Bytes)>,
}

impl Scope {
    fn new() -> Scope {
        Scope {
            room: Room::new(ROOM_TIMEOUT_MS),
            members: HashMap::new(),
            decisions: HashMap::new(),
            tail: None,
        }
    }

    fn member(&mut self, peer: &Arc<Peer>) -> &mut Member {
        self.members.entry(peer.id).or_insert_with(|| Member {
            peer: peer.clone(),
            watch: false,
            sub: None,
            viewer: None,
        })
    }

    fn end(&mut self, c: u64) -> Option<Arc<Peer>> {
        let peer = self.members.get(&c)?.peer.clone();
        for kind in [Kind::Records, Kind::Streams, Kind::Rooms] {
            self.close(c, kind);
        }
        Some(peer)
    }

    fn close(&mut self, c: u64, kind: Kind) -> bool {
        let Some(m) = self.members.get_mut(&c) else {
            return false;
        };
        match kind {
            Kind::Records => m.watch = false,
            Kind::Streams => m.sub = None,
            Kind::Rooms => {
                if let Some(r) = m.viewer.take() {
                    self.room.close(r);
                    self.room.leave(&m.peer.user, &c.to_string());
                }
            }
        }
        if m.watch || m.sub.is_some() || m.viewer.is_some() {
            return true;
        }
        self.members.remove(&c);
        false
    }

    fn idle(&self) -> bool {
        self.members.is_empty() && self.room.is_empty()
    }
}

struct Slot {
    ticking: AtomicBool,
    scope: AsyncMutex<Scope>,
}

impl Deref for Slot {
    type Target = AsyncMutex<Scope>;

    fn deref(&self) -> &AsyncMutex<Scope> {
        &self.scope
    }
}

type Shared = Arc<Slot>;

struct Ticking<'a>(&'a AtomicBool);

impl Drop for Ticking<'_> {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

pub struct Server {
    secret: Vec<u8>,
    policy: Policy,
    store: Store,
    scopes: Mutex<HashMap<String, Shared>>,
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

fn closing(peer: &Peer, e: &Error) {
    eprintln!(
        "query-sync-server: closing connection {} after a store error: {e}",
        peer.id
    );
}

fn route(req: &Request) -> Option<(&String, Gate)> {
    match req {
        Request::Hello { .. } | Request::Update { .. } | Request::Close { .. } => None,
        Request::Push { scope, .. } | Request::Pull { scope, .. } | Request::Watch { scope } => {
            Some((scope, Gate::Pull))
        }
        Request::Append { scope, .. } => Some((scope, Gate::Append)),
        Request::Subscribe { scope, .. } => Some((scope, Gate::Subscribe)),
        Request::Join { scope, .. } => Some((scope, Gate::Join)),
    }
}

impl Server {
    pub fn new(db: &Path, secret: Vec<u8>, policy: Policy) -> Result<Arc<Server>, Error> {
        Ok(Arc::new(Server {
            secret,
            policy,
            store: Store::open(db)?,
            scopes: Mutex::new(HashMap::new()),
            next: AtomicU64::new(0),
        }))
    }

    pub async fn run(self: Arc<Self>, listener: TcpListener) {
        let s = self.clone();
        tokio::spawn(async move {
            let mut t = tokio::time::interval(Duration::from_millis(TICK_MS));
            loop {
                t.tick().await;
                s.tick(now_ms()).await;
            }
        });
        let s = self.clone();
        tokio::spawn(async move {
            let mut t = tokio::time::interval(Duration::from_secs(60));
            loop {
                t.tick().await;
                let s = s.clone();
                let before = now_ms().saturating_sub(RECORDS_RETRY_MS);
                let _ = spawn_blocking(move || s.store.forget(before)).await;
            }
        });
        loop {
            if let Ok((tcp, _)) = listener.accept().await {
                tokio::spawn(self.clone().connection(tcp));
            }
        }
    }

    fn shared(&self) -> Vec<(String, Shared)> {
        let scopes = self.scopes.lock().unwrap();
        scopes.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
    }

    fn scope(&self, scope: &str) -> Shared {
        let mut scopes = self.scopes.lock().unwrap();
        scopes
            .entry(scope.to_string())
            .or_insert_with(|| {
                Arc::new(Slot {
                    ticking: AtomicBool::new(false),
                    scope: AsyncMutex::new(Scope::new()),
                })
            })
            .clone()
    }

    pub async fn tick(&self, now_ms: u64) {
        for (scope, sc) in self.shared() {
            if !sc.ticking.swap(true, Ordering::AcqRel) {
                tokio::spawn(async move {
                    let _ticking = Ticking(&sc.ticking);
                    let mut sc = sc.lock().await;
                    streams::resend(&mut sc);
                    rooms::tick(&scope, &mut sc, now_ms);
                });
            }
        }
        let mut scopes = self.scopes.lock().unwrap();
        scopes
            .retain(|_, sc| Arc::strong_count(sc) > 1 || sc.try_lock().is_ok_and(|sc| !sc.idle()));
    }

    pub async fn backlog(&self) -> usize {
        let mut peers = HashMap::new();
        for (_, sc) in self.shared() {
            for m in sc.lock().await.members.values() {
                peers.insert(m.peer.id, m.peer.clone());
            }
        }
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
        let mut scopes: HashMap<String, Shared> = HashMap::new();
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
                        if let Some(sc) = scopes.get(&scope) {
                            rooms::update(&mut *sc.lock().await, &peer, counter, value, now_ms());
                        }
                        continue;
                    }
                    Ok(req) => req,
                    Err(_) => break,
                },
                Some(Ok(Frame::Pong(_))) => {
                    for sc in scopes.values() {
                        rooms::heartbeat(&mut *sc.lock().await, &peer, now_ms());
                    }
                    continue;
                }
                Some(Ok(Frame::Close(_))) | None | Some(Err(_)) => break,
                Some(Ok(_)) => continue,
            };
            let Ok(permit) = tx.clone().reserve_owned().await else {
                break;
            };
            if let Request::Close { scope, kind } = req {
                let remains = match scopes.get(&scope) {
                    Some(sc) => sc.lock().await.close(peer.id, kind),
                    None => false,
                };
                if !remains {
                    scopes.remove(&scope);
                }
                permit.send(encode(&Message::Closed { scope, kind }));
                continue;
            }
            if let Request::Pull {
                scope,
                since,
                queries,
                pending,
            } = req
            {
                let (s, p, sc) = (self.clone(), peer.clone(), scopes.get(&scope).cloned());
                let pulled = move || {
                    let m = s.pull(&p.user, scope.clone(), since, &queries, &pending)?;
                    s.reply_in(sc, &p.user, &scope, m, permit)
                };
                match spawn_blocking(pulled).await {
                    Ok(Ok(())) => continue,
                    Ok(Err(e)) => closing(&peer, &e),
                    Err(_) => {}
                }
                break;
            }
            let Some((scope, _)) = route(&req) else {
                permit.send(encode(&denied(String::new(), "already welcomed")));
                continue;
            };
            let joins = matches!(
                req,
                Request::Watch { .. } | Request::Subscribe { .. } | Request::Join { .. }
            );
            if joins && !scopes.contains_key(scope) && scopes.len() >= MAX_SCOPES {
                let mut gone = Vec::new();
                for (name, sc) in &scopes {
                    if !sc.lock().await.members.contains_key(&peer.id) {
                        gone.push(name.clone());
                    }
                }
                for name in gone {
                    scopes.remove(&name);
                }
                if scopes.len() >= MAX_SCOPES {
                    permit.send(encode(&denied(scope.clone(), "too many scopes")));
                    continue;
                }
            }
            let (sc, new) = match scopes.get(scope) {
                Some(sc) => (sc.clone(), None),
                None if !joins => (self.scope(scope), None),
                None => (self.scope(scope), Some(scope.clone())),
            };
            let (s, p, shared) = (self.clone(), peer.clone(), sc.clone());
            match spawn_blocking(move || s.handle(&p, &mut shared.blocking_lock(), req, permit))
                .await
            {
                Ok(Ok(allowed)) => {
                    if let Some(name) = new.filter(|_| allowed) {
                        scopes.insert(name, sc);
                    }
                }
                Ok(Err(e)) => {
                    closing(&peer, &e);
                    break;
                }
                Err(_) => break,
            }
        }
        writer.abort();
        for sc in scopes.values() {
            sc.lock().await.end(peer.id);
        }
    }

    fn allowed(
        &self,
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
            self.store.get(scope, k).unwrap_or_else(|e| {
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
        sc: &mut Scope,
        req: Request,
        reply: OwnedPermit<Utf8Bytes>,
    ) -> Result<bool, Error> {
        let user = &peer.user[..];
        let now = now_ms();
        if let Some((scope, gate)) = route(&req) {
            if !self.allowed(&mut sc.decisions, user, scope, gate)? {
                reply.send(encode(&denied(scope.clone(), "not allowed")));
                return Ok(false);
            }
        }
        let msg = match req {
            Request::Push { scope, id, changes } => self.push(sc, user, scope, id, changes)?,
            Request::Watch { scope } => records::watch(sc, peer, scope),
            Request::Append { scope, op, payload } => {
                streams::append(&self.store, sc, user, scope, op, payload, now)?
            }
            Request::Subscribe { scope, after } => {
                streams::subscribe(&self.store, sc, peer, scope, after)?
            }
            Request::Join { scope, value } => rooms::join(sc, peer, scope, value, now),
            Request::Hello { .. }
            | Request::Pull { .. }
            | Request::Close { .. }
            | Request::Update { .. } => unreachable!(),
        };
        reply.send(encode(&msg));
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use tokio::sync::mpsc::Receiver;

    async fn hall() -> (Arc<Server>, Shared, Receiver<Utf8Bytes>) {
        let server = Server::new(Path::new(":memory:"), Vec::new(), members).unwrap();
        let sc = server.scope("hall");
        let (tx, rx) = mpsc::channel(QUEUE);
        let peer = Arc::new(Peer {
            id: 0,
            user: "ann".into(),
            tx,
            writer: tokio::spawn(async {}).abort_handle(),
        });
        let mut g = sc.lock().await;
        rooms::join(&mut g, &peer, "hall".into(), json!(0), 0);
        rooms::update(&mut g, &peer, 1, json!(1), 0);
        drop(g);
        (server, sc, rx)
    }

    #[tokio::test]
    async fn a_scope_busy_at_the_tick_instant_is_drained_by_that_tick_once_free() {
        let (server, sc, mut rx) = hall().await;
        let busy = sc.lock().await;
        server.tick(0).await;
        tokio::time::sleep(Duration::from_millis(5)).await;
        assert!(rx.try_recv().is_err());
        drop(busy);
        tokio::time::timeout(Duration::from_secs(1), rx.recv())
            .await
            .expect("the tick drains the scope once it is free")
            .unwrap();
    }

    #[tokio::test]
    async fn a_tick_task_that_panics_or_is_cancelled_clears_its_flag() {
        let (_server, sc, _rx) = hall().await;
        sc.ticking.store(true, Ordering::Release);
        let s = sc.clone();
        let _ = tokio::spawn(async move {
            let _ticking = Ticking(&s.ticking);
            panic!("a tick that panics");
        })
        .await;
        assert!(!sc.ticking.load(Ordering::Acquire));
        sc.ticking.store(true, Ordering::Release);
        let busy = sc.lock().await;
        let s = sc.clone();
        let pending = tokio::spawn(async move {
            let _ticking = Ticking(&s.ticking);
            let _ = s.lock().await;
        });
        tokio::task::yield_now().await;
        pending.abort();
        let _ = pending.await;
        assert!(!sc.ticking.load(Ordering::Acquire));
        drop(busy);
    }

    #[tokio::test]
    async fn a_busy_scope_has_at_most_one_pending_tick() {
        let (server, sc, mut rx) = hall().await;
        let busy = sc.lock().await;
        for _ in 0..10 {
            server.tick(0).await;
        }
        assert_eq!(Arc::strong_count(&sc), 3);
        drop(busy);
        rx.recv().await.unwrap();
        tokio::task::yield_now().await;
        assert_eq!(Arc::strong_count(&sc), 2);
        server.tick(0).await;
        assert_eq!(Arc::strong_count(&sc), 3);
    }
}
