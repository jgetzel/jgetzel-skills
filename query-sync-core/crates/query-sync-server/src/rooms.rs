use crate::wire::Message;
use crate::{encode, Peer, Scope, Server, State};
use serde_json::Value;
use std::collections::HashSet;
use std::sync::Arc;
use tokio_tungstenite::tungstenite::Utf8Bytes;

impl Server {
    pub fn tick(&self, now_ms: u64) {
        let mut st = self.state.lock().unwrap();
        for (scope, sc) in st.scopes.iter_mut() {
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
                            scope: scope.clone(),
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
        st.scopes.retain(|_, sc| !sc.idle());
    }

    pub(crate) fn heartbeat(&self, peer: &Peer, scopes: &HashSet<String>, now: u64) {
        let mut st = self.state.lock().unwrap();
        for scope in scopes {
            if let Some(sc) = st.scopes.get_mut(scope) {
                if sc.members.get(&peer.id).is_some_and(|m| m.reader.is_some()) {
                    sc.room.heartbeat(&peer.user, &peer.id.to_string(), now);
                }
            }
        }
    }
}

pub(crate) fn join(
    st: &mut State,
    peer: &Arc<Peer>,
    scope: String,
    value: Value,
    now: u64,
) -> Message {
    let sc = st.scope(&scope);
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

pub(crate) fn update(
    st: &mut State,
    peer: &Peer,
    scope: &str,
    counter: u64,
    value: Value,
    now: u64,
) {
    if let Some(sc) = st.scopes.get_mut(scope) {
        if sc.members.get(&peer.id).is_some_and(|m| m.reader.is_some()) {
            sc.room
                .update(&peer.user, &peer.id.to_string(), counter, value, now);
        }
    }
}
