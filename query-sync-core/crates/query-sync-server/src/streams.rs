use crate::wire::{bytes, Event, Message};
use crate::{denied, encode, Peer, State};
use serde_json::Value;
use std::sync::Arc;

pub(crate) fn append(
    st: &mut State,
    scope: String,
    op: String,
    payload: Value,
    now: u64,
) -> Message {
    match st.streams.append(&scope, &op, &bytes(&payload), now) {
        Err(e) => denied(scope, e),
        Ok(seq) => {
            let event = Message::Event {
                scope: scope.clone(),
                event: Event {
                    seq,
                    op: op.clone(),
                    payload,
                },
            };
            broadcast(st, &scope, seq, &event);
            Message::Appended { scope, op, seq }
        }
    }
}

pub(crate) fn subscribe(st: &mut State, peer: &Arc<Peer>, scope: String, after: u64) -> Message {
    match st.streams.read(&scope, after) {
        Err(e) => denied(scope, e),
        Ok(c) => {
            let last = c
                .events
                .last()
                .map(|e| e.seq)
                .or(c.snapshot.as_ref().map(|s| s.seq))
                .unwrap_or(after);
            st.scope(&scope).member(peer).sub = Some(last);
            Message::Catchup {
                scope,
                snapshot: c.snapshot.map(Into::into),
                events: c.events.into_iter().map(Into::into).collect(),
            }
        }
    }
}

fn broadcast(st: &mut State, scope: &str, seq: u64, event: &Message) {
    let Some(sc) = st.scopes.get_mut(scope) else {
        return;
    };
    let event = encode(event);
    for m in sc.members.values_mut() {
        if m.sub.is_none_or(|last| seq <= last) {
            continue;
        }
        if m.peer.tx.try_send(event.clone()).is_ok() {
            m.sub = Some(seq);
        } else {
            m.sub = None;
            m.peer.writer.abort();
        }
    }
}
