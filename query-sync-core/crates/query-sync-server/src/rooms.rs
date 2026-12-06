use crate::wire::Message;
use crate::{encode, Peer, Scope};
use query_sync_core::rooms::Drain;
use serde_json::Value;
use std::sync::Arc;
use tokio_tungstenite::tungstenite::Utf8Bytes;

pub(crate) fn tick(scope: &str, sc: &mut Scope, now_ms: u64) {
    let Scope { room, members, .. } = sc;
    room.expire(now_ms);
    let mut sent: Vec<(Arc<Drain<Value>>, Utf8Bytes)> = Vec::new();
    for m in members.values() {
        let Some(r) = m.viewer else { continue };
        let Ok(permit) = m.peer.tx.try_reserve() else {
            continue;
        };
        let d = room.drain_shared(r);
        if d.changed.is_empty() && d.left.is_empty() {
            continue;
        }
        if let Some((_, t)) = sent.iter().find(|(s, _)| Arc::ptr_eq(s, &d)) {
            permit.send(t.clone());
            continue;
        }
        let t = encode(&Message::Room {
            scope: scope.to_string(),
            changed: d.changed.clone(),
            left: d.left.clone(),
        });
        permit.send(t.clone());
        sent.push((d, t));
    }
}

pub(crate) fn heartbeat(sc: &mut Scope, peer: &Peer, now: u64) {
    if sc.members.get(&peer.id).is_some_and(|m| m.viewer.is_some()) {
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
    if sc.member(peer).viewer.is_none() {
        let r = sc.room.open().0;
        sc.member(peer).viewer = Some(r);
    }
    Message::Joined {
        scope,
        state: sc.room.snapshot(),
    }
}

pub(crate) fn update(sc: &mut Scope, peer: &Peer, counter: u64, value: Value, now: u64) {
    if sc.members.get(&peer.id).is_some_and(|m| m.viewer.is_some()) {
        sc.room
            .update(&peer.user, &peer.id.to_string(), counter, value, now);
    }
}
