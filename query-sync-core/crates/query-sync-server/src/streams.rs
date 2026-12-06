use crate::wire::{bytes, Event, Message};
use crate::{encode, Error, Peer, State};
use serde_json::Value;
use std::sync::Arc;

pub(crate) fn append(
    st: &mut State,
    scope: String,
    op: String,
    payload: Value,
    now: u64,
) -> Result<Message, Error> {
    let seq = st.streams.append(&scope, &op, &bytes(&payload), now)?;
    let event = Message::Event {
        scope: scope.clone(),
        event: Event {
            seq,
            op: op.clone(),
            payload,
        },
    };
    broadcast(st, &scope, seq, &event);
    Ok(Message::Appended { scope, op, seq })
}

pub(crate) fn subscribe(
    st: &mut State,
    peer: &Arc<Peer>,
    scope: String,
    after: u64,
) -> Result<Message, Error> {
    let c = st.streams.read(&scope, after)?;
    let last = c
        .events
        .last()
        .map(|e| e.seq)
        .or(c.snapshot.as_ref().map(|s| s.seq))
        .unwrap_or(after);
    st.scope(&scope).member(peer).sub = Some(last);
    Ok(Message::Catchup {
        scope,
        snapshot: c.snapshot.map(Into::into),
        events: c.events.into_iter().map(Into::into).collect(),
    })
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
