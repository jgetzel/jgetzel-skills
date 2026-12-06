use crate::wire::Message;
use crate::{encode, Peer, Scope, Server};
use serde_json::Value;
use std::sync::Arc;
use tokio_tungstenite::tungstenite::Utf8Bytes;

impl Server {
    pub async fn tick(&self, now_ms: u64) {
        let ticks: Vec<_> = self
            .shared()
            .into_iter()
            .map(|(scope, sc)| {
                tokio::spawn(async move { tick(&scope, &mut *sc.lock().await, now_ms) })
            })
            .collect();
        for t in ticks {
            let _ = t.await;
        }
        let mut scopes = self.scopes.lock().unwrap();
        scopes
            .retain(|_, sc| Arc::strong_count(sc) > 1 || sc.try_lock().is_ok_and(|sc| !sc.idle()));
    }
}

fn tick(scope: &str, sc: &mut Scope, now_ms: u64) {
    let Scope { room, members, .. } = sc;
    room.expire(now_ms);
    let mut last: Option<(Message, Utf8Bytes)> = None;
    for m in members.values() {
        let Some(r) = m.reader else { continue };
        let Ok(permit) = m.peer.tx.try_reserve() else {
            continue;
        };
        let d = room.drain(r);
        if d.changed.is_empty() && d.left.is_empty() {
            continue;
        }
        match &last {
            Some((Message::Room { changed, left, .. }, t))
                if *changed == d.changed && *left == d.left =>
            {
                permit.send(t.clone())
            }
            _ => {
                let msg = Message::Room {
                    scope: scope.to_string(),
                    changed: d.changed,
                    left: d.left,
                };
                let t = encode(&msg);
                permit.send(t.clone());
                last = Some((msg, t));
            }
        }
    }
}

pub(crate) fn heartbeat(sc: &mut Scope, peer: &Peer, now: u64) {
    if sc.members.get(&peer.id).is_some_and(|m| m.reader.is_some()) {
        sc.room.heartbeat(&peer.user, &peer.id.to_string(), now);
    }
}

pub(crate) fn join(
    sc: &mut Scope,
    peer: &Arc<Peer>,
    scope: String,
    value: Value,
    now: u64,
) -> Message {
    sc.room.join(&peer.user, &peer.id.to_string(), value, now);
    if sc.member(peer).reader.is_none() {
        let r = sc.room.open().0;
        sc.member(peer).reader = Some(r);
    }
    Message::Joined {
        scope,
        state: sc.room.snapshot(),
    }
}

pub(crate) fn update(sc: &mut Scope, peer: &Peer, counter: u64, value: Value, now: u64) {
    if sc.members.get(&peer.id).is_some_and(|m| m.reader.is_some()) {
        sc.room
            .update(&peer.user, &peer.id.to_string(), counter, value, now);
    }
}
