use crate::wire::{bytes, Event, Kind, Message};
use crate::{encode, Error, Peer, Scope, Store};
use serde_json::Value;
use std::sync::Arc;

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
    if sc.tail.as_ref().is_none_or(|(newest, _)| seq > *newest) {
        let event = Message::Event {
            scope: scope.clone(),
            event: Event {
                seq,
                op: op.clone(),
                payload,
            },
        };
        sc.tail = Some((seq, encode(&event)));
        resend(sc);
    }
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
        sc.close(peer.id, Kind::Streams);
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

pub(crate) fn resend(sc: &mut Scope) {
    let Scope { members, tail, .. } = sc;
    let Some((seq, event)) = tail else { return };
    for m in members.values_mut() {
        if m.sub.is_some_and(|last| last < *seq) && m.peer.tx.try_send(event.clone()).is_ok() {
            m.sub = Some(*seq);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{members, Server};
    use serde_json::json;
    use std::path::Path;
    use tokio::sync::mpsc;

    #[tokio::test]
    async fn a_subscriber_behind_the_newest_event_is_resent_it_after_a_retried_append() {
        let server = Server::new(Path::new(":memory:"), Vec::new(), members).unwrap();
        let (tx, mut rx) = mpsc::channel(1);
        let peer = Arc::new(Peer {
            id: 0,
            user: "bob".into(),
            tx,
            writer: tokio::spawn(async {}).abort_handle(),
        });
        let mut sc = Scope::new();
        let s = || "s".to_string();
        sc.member(&peer).sub = Some(0);
        for op in ["o1", "o2", "o3", "o1"] {
            append(&server.store, &mut sc, "ann", s(), op.into(), json!(op), 0).unwrap();
        }
        assert!(rx.recv().await.unwrap().contains("\"seq\":1"));
        resend(&mut sc);
        let nudge = rx
            .try_recv()
            .expect("the tick resends the newest event to a subscriber behind it");
        assert!(nudge.contains("\"seq\":3"), "{nudge}");
    }
}
