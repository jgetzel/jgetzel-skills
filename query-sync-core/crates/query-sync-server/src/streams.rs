use crate::wire::{bytes, Event, Message};
use crate::{denied, Peer, State};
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
            let event = Event {
                seq,
                op: op.clone(),
                payload,
            };
            broadcast(st, &scope, event);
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

fn broadcast(st: &mut State, scope: &str, event: Event) {
    let Some(sc) = st.scopes.get_mut(scope) else {
        return;
    };
    for m in sc.members.values_mut() {
        let Some(_) = m.sub.filter(|last| event.seq > *last) else {
            continue;
        };
        let msg = Message::Event {
            scope: scope.to_string(),
            event: event.clone(),
        };
        if m.peer.tx.try_send(msg).is_ok() {
            m.sub = Some(event.seq);
        } else {
            m.sub = None;
            m.peer.writer.abort();
        }
    }
}
