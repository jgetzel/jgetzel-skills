use crate::wire::Message;
use crate::{encode, Peer, Scope};
use serde_json::Value;
use std::sync::Arc;
use tokio_tungstenite::tungstenite::Utf8Bytes;

pub(crate) fn tick(scope: &str, sc: &mut Scope, now_ms: u64) {
    let Scope { room, members, .. } = sc;
    room.expire(now_ms);
    let mut sent: Vec<(Arc<_>, Utf8Bytes)> = Vec::new();
    for m in members.values() {
        let Some(r) = m.viewer else { continue };
        let Ok(permit) = m.peer.tx.try_reserve() else {
            continue;
        };
        let d = room.drain(r);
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::QUEUE;
    use serde_json::json;
    use tokio::sync::mpsc::{self, Receiver};

    fn peer(id: u64, user: &str) -> (Arc<Peer>, Receiver<Utf8Bytes>) {
        let (tx, rx) = mpsc::channel(QUEUE);
        let writer = tokio::spawn(async {}).abort_handle();
        let user = user.into();
        (
            Arc::new(Peer {
                id,
                user,
                tx,
                writer,
            }),
            rx,
        )
    }

    fn room(rx: &mut Receiver<Utf8Bytes>) -> Message {
        serde_json::from_str(&rx.try_recv().unwrap()).unwrap()
    }

    #[tokio::test]
    async fn viewers_at_different_points_in_one_tick_each_get_their_own_drain() {
        let mut sc = Scope::default();
        let ((ann, mut a), (bob, mut b)) = (peer(0, "ann"), peer(1, "bob"));
        join(&mut sc, &ann, "hall".into(), json!(0), 0);
        join(&mut sc, &bob, "hall".into(), json!(0), 0);
        update(&mut sc, &ann, 1, json!(1), 0);
        tick("hall", &mut sc, 0);
        let changed = |c: &[(&str, i32)]| Message::Room {
            scope: "hall".into(),
            changed: c.iter().map(|(p, v)| (p.to_string(), json!(v))).collect(),
            left: vec![],
        };
        assert_eq!(room(&mut a), changed(&[("ann", 1), ("bob", 0)]));
        assert_eq!(room(&mut b), changed(&[("ann", 1)]));
    }
}
