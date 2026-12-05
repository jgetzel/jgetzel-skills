pub mod wire;

use futures_util::{SinkExt, StreamExt};
use hmac::{Hmac, KeyInit, Mac};
use query_sync_core::records::{self, Write};
use query_sync_core::room::{Reader, Room};
use query_sync_sqlite::{records::Store as Records, stream::Store as Streams};
use serde_json::Value;
use sha2::Sha256;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::mpsc::{self, OwnedPermit, Sender};
use tokio::task::{spawn_blocking, AbortHandle};
use tokio_tungstenite::tungstenite::protocol::{frame::coding::CloseCode, CloseFrame};
use tokio_tungstenite::tungstenite::Message as Frame;
use wire::{Event, Message, Outcome, Request, Snapshot};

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
    _action: Action,
    get: &dyn Fn(&str) -> Option<Vec<u8>>,
) -> bool {
    user == APP || get(&format!("members/{user}")).is_some()
}

fn mac(secret: &[u8], claims: &str) -> Hmac<Sha256> {
    let mut m = <Hmac<Sha256> as KeyInit>::new_from_slice(secret).expect("any key length");
    m.update(claims.as_bytes());
    m
}

pub fn mint(secret: &[u8], user: &str, exp_s: u64) -> String {
    let claims = format!("{user}.{exp_s}");
    let sig: String = mac(secret, &claims)
        .finalize()
        .into_bytes()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    format!("{claims}.{sig}")
}

pub fn verify(secret: &[u8], token: &str, now_s: u64) -> Option<String> {
    let (claims, sig) = token.rsplit_once('.')?;
    let (user, exp) = claims.rsplit_once('.')?;
    let sig = (0..sig.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(sig.get(i..i + 2)?, 16).ok())
        .collect::<Option<Vec<u8>>>()?;
    mac(secret, claims).verify_slice(&sig).ok()?;
    (exp.parse::<u64>().ok()? > now_s).then(|| user.to_string())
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

pub struct Server {
    secret: Vec<u8>,
    policy: Policy,
    state: Mutex<State>,
}

type Error = Box<dyn std::error::Error + Send + Sync>;

fn bytes(v: &Value) -> Vec<u8> {
    serde_json::to_vec(v).expect("a Value serializes")
}

fn value(b: &[u8]) -> Value {
    serde_json::from_slice(b).unwrap_or(Value::Null)
}

fn get(records: &mut Records, scope: &str, key: &str) -> Option<Vec<u8>> {
    let pull = records.pull(scope, 0, &[key.to_string()], &[]).ok()?;
    let (_, answer) = pull.answers.into_iter().next()?;
    answer.into_iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

fn outcome(o: records::Outcome) -> Outcome {
    match o {
        records::Outcome::Applied { cursor } => Outcome::Applied { cursor },
        records::Outcome::Refused { reason } => Outcome::Refused { reason },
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

    pub fn tick(&self, now_ms: u64) {
        let mut st = self.state.lock().unwrap();
        let State { scopes, conns, .. } = &mut *st;
        for (scope, sc) in scopes.iter_mut() {
            sc.room.expire(now_ms);
            for (c, r) in &sc.readers {
                let Some(Ok(permit)) = conns.get(c).map(|c| c.tx.try_reserve()) else {
                    continue;
                };
                let d = sc.room.drain(*r);
                if !d.changed.is_empty() || !d.left.is_empty() {
                    permit.send(Message::Room {
                        scope: scope.clone(),
                        changed: d.changed,
                        left: d.left,
                    });
                }
            }
        }
        scopes.retain(|_, sc| !sc.idle());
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
                    let _ = spawn_blocking(move || s.heartbeat(id, &user)).await;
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

    fn heartbeat(&self, id: u64, user: &str) {
        let mut st = self.state.lock().unwrap();
        let now = now_ms();
        for sc in st.scopes.values_mut() {
            if sc.readers.contains_key(&id) {
                sc.room.heartbeat(user, &id.to_string(), now);
            }
        }
    }

    fn allowed(&self, records: &mut Records, user: &str, scope: &str, action: Action) -> bool {
        let records = RefCell::new(records);
        (self.policy)(user, scope, action, &|k| {
            get(&mut records.borrow_mut(), scope, k)
        })
    }

    fn handle(&self, id: u64, user: &str, req: Request, reply: OwnedPermit<Message>) {
        let mut st = self.state.lock().unwrap();
        let st = &mut *st;
        let now = now_ms();
        let denied = |scope: String, reason: String| Message::Denied { scope, reason };
        let msg = match req {
            Request::Hello { .. } => denied(String::new(), "already welcomed".into()),
            Request::Push {
                scope,
                id: wid,
                changes,
            } => {
                let w = Write {
                    id: wid.clone(),
                    changes: changes
                        .iter()
                        .map(|(k, v)| (k.clone(), v.as_ref().map(bytes)))
                        .collect(),
                };
                let policy = self.policy;
                let written = st.records.write(&scope, &w, |w, get| {
                    if policy(user, &scope, Action::Push(w), get) {
                        Ok(())
                    } else {
                        Err("not allowed".into())
                    }
                });
                match written {
                    Err(e) => denied(scope, e.to_string()),
                    Ok(o) => {
                        if let records::Outcome::Applied { cursor } = o {
                            self.committed(st, &scope, cursor);
                        }
                        Message::Pushed {
                            scope,
                            id: wid,
                            outcome: outcome(o),
                        }
                    }
                }
            }
            Request::Pull {
                scope,
                since,
                queries,
                pending,
            } => {
                if !self.allowed(&mut st.records, user, &scope, Action::Pull) {
                    denied(scope, "not allowed".into())
                } else {
                    match st.records.pull(&scope, since, &queries, &pending) {
                        Err(e) => denied(scope, e.to_string()),
                        Ok(p) => Message::Pulled {
                            scope,
                            cursor: p.cursor,
                            acks: p.acks.into_iter().map(|(i, o)| (i, outcome(o))).collect(),
                            answers: p
                                .answers
                                .into_iter()
                                .map(|(q, a)| {
                                    (q, a.into_iter().map(|(k, v)| (k, value(&v))).collect())
                                })
                                .collect(),
                        },
                    }
                }
            }
            Request::Watch { scope } => {
                if !self.allowed(&mut st.records, user, &scope, Action::Pull) {
                    denied(scope, "not allowed".into())
                } else {
                    st.scopes
                        .entry(scope.clone())
                        .or_insert_with(Scope::new)
                        .watch
                        .insert(id);
                    Message::Watching { scope }
                }
            }
            Request::Append { scope, op, payload } => {
                if !self.allowed(&mut st.records, user, &scope, Action::Append) {
                    denied(scope, "not allowed".into())
                } else {
                    match st.streams.append(&scope, &op, &bytes(&payload), now) {
                        Err(e) => denied(scope, e.to_string()),
                        Ok(seq) => {
                            let event = Event {
                                seq,
                                op: op.clone(),
                                payload,
                            };
                            Self::broadcast(st, &scope, event);
                            Message::Appended { scope, op, seq }
                        }
                    }
                }
            }
            Request::Subscribe { scope, after } => {
                if !self.allowed(&mut st.records, user, &scope, Action::Subscribe) {
                    denied(scope, "not allowed".into())
                } else {
                    match st.streams.read(&scope, after) {
                        Err(e) => denied(scope, e.to_string()),
                        Ok(c) => {
                            let last = c
                                .events
                                .last()
                                .map(|e| e.seq)
                                .or(c.snapshot.as_ref().map(|s| s.seq))
                                .unwrap_or(after);
                            st.scopes
                                .entry(scope.clone())
                                .or_insert_with(Scope::new)
                                .subs
                                .insert(id, last);
                            Message::Catchup {
                                scope,
                                snapshot: c.snapshot.map(|s| Snapshot {
                                    seq: s.seq,
                                    state: value(&s.state),
                                }),
                                events: c
                                    .events
                                    .into_iter()
                                    .map(|e| Event {
                                        seq: e.seq,
                                        op: e.op,
                                        payload: value(&e.payload),
                                    })
                                    .collect(),
                            }
                        }
                    }
                }
            }
            Request::Join { scope, value } => {
                if !self.allowed(&mut st.records, user, &scope, Action::Join) {
                    denied(scope, "not allowed".into())
                } else {
                    let sc = st.scopes.entry(scope.clone()).or_insert_with(Scope::new);
                    sc.room.join(user, &id.to_string(), value, now);
                    sc.readers.entry(id).or_insert_with(|| sc.room.open().0);
                    Message::Joined {
                        scope,
                        state: sc.room.snapshot(),
                    }
                }
            }
            Request::Update {
                scope,
                counter,
                value,
            } => {
                if let Some(sc) = st.scopes.get_mut(&scope) {
                    if sc.readers.contains_key(&id) {
                        sc.room.update(user, &id.to_string(), counter, value, now);
                    }
                }
                return;
            }
        };
        reply.send(msg);
    }

    fn broadcast(st: &mut State, scope: &str, event: Event) {
        let Some(sc) = st.scopes.get_mut(scope) else {
            return;
        };
        let mut behind = Vec::new();
        for (c, last) in sc.subs.iter_mut() {
            if event.seq <= *last {
                continue;
            }
            *last = event.seq;
            let msg = Message::Event {
                scope: scope.to_string(),
                event: event.clone(),
            };
            if st
                .conns
                .get(c)
                .is_none_or(|conn| conn.tx.try_send(msg).is_err())
            {
                behind.push(*c);
            }
        }
        for c in behind {
            sc.subs.remove(&c);
            kill(&st.conns, c);
        }
    }

    fn committed(&self, st: &mut State, scope: &str, cursor: u64) {
        let Some(sc) = st.scopes.get(scope) else {
            return;
        };
        let live: Vec<(u64, Vec<Action>)> = st
            .conns
            .keys()
            .filter(|c| sc.has(**c))
            .map(|c| {
                let mut actions = Vec::new();
                if sc.watch.contains(c) {
                    actions.push(Action::Pull);
                }
                if sc.subs.contains_key(c) {
                    actions.push(Action::Subscribe);
                }
                if sc.readers.contains_key(c) {
                    actions.push(Action::Join);
                }
                (*c, actions)
            })
            .collect();
        for (c, actions) in live {
            let user = st.conns[&c].user.clone();
            if actions
                .into_iter()
                .all(|a| self.allowed(&mut st.records, &user, scope, a))
            {
                continue;
            }
            if let Some(sc) = st.scopes.get_mut(scope) {
                sc.end(c, &user);
            }
            let revoked = Message::Revoked {
                scope: scope.to_string(),
            };
            if st.conns[&c].tx.try_send(revoked).is_err() {
                kill(&st.conns, c);
            }
        }
        let Some(sc) = st.scopes.get(scope) else {
            return;
        };
        for c in &sc.watch {
            if let Some(conn) = st.conns.get(c) {
                let _ = conn.tx.try_send(Message::Hint {
                    scope: scope.to_string(),
                    cursor,
                });
            }
        }
    }
}
