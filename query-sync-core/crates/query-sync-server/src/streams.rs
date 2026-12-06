use crate::wire::{bytes, Event, Message};
use crate::{encode, Error, Member, Peer, Scope, Store};
use serde_json::Value;
use std::sync::Arc;
use tokio_tungstenite::tungstenite::Utf8Bytes;

const PAGE: usize = 1000;
const PAGE_BYTES: usize = 1 << 20;

pub(crate) fn append(
    store: &Store,
    sc: &mut Scope,
    user: &str,
    scope: String,
    op: String,
    payload: Value,
    now: u64,
) -> Result<Message, Error> {
    let seq = store.append(&scope, user, &op, &bytes(&payload), now)?;
    let event = Message::Event {
        scope: scope.clone(),
        event: Event {
            seq,
            op: op.clone(),
            payload,
        },
    };
    broadcast(sc, seq, &event);
    Ok(Message::Appended { scope, op, seq })
}

pub(crate) fn subscribe(
    store: &Store,
    sc: &mut Scope,
    peer: &Arc<Peer>,
    scope: String,
    after: u64,
) -> Result<Message, Error> {
    let c = store.read(&scope, after, PAGE, PAGE_BYTES)?;
    if c.more {
        if let Some(m) = sc.members.get_mut(&peer.id) {
            m.sub = None;
        }
    } else {
        let last = c
            .events
            .last()
            .map(|e| e.seq)
            .or(c.snapshot.as_ref().map(|s| s.seq))
            .unwrap_or(after);
        sc.member(peer).sub = Some(last);
    }
    Ok(Message::Catchup {
        scope,
        snapshot: c.snapshot.map(Into::into),
        events: c.events.into_iter().map(Into::into).collect(),
        more: c.more,
    })
}

fn broadcast(sc: &mut Scope, seq: u64, event: &Message) {
    let event = encode(event);
    for m in sc.members.values_mut() {
        deliver(m, seq, &event);
    }
    sc.tail = Some((seq, event));
}

pub(crate) fn resend(sc: &mut Scope) {
    let Scope { members, tail, .. } = sc;
    let Some((seq, event)) = tail else { return };
    for m in members.values_mut() {
        deliver(m, *seq, event);
    }
}

fn deliver(m: &mut Member, seq: u64, event: &Utf8Bytes) {
    if m.sub.is_some_and(|last| last < seq) && m.peer.tx.try_send(event.clone()).is_ok() {
        m.sub = Some(seq);
    }
}
