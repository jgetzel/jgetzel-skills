use crate::wire::{bytes, Event, Message};
use crate::{denied, kill, State};
use serde_json::Value;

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

pub(crate) fn subscribe(st: &mut State, conn: u64, scope: String, after: u64) -> Message {
    match st.streams.read(&scope, after) {
        Err(e) => denied(scope, e),
        Ok(c) => {
            let last = c
                .events
                .last()
                .map(|e| e.seq)
                .or(c.snapshot.as_ref().map(|s| s.seq))
                .unwrap_or(after);
            st.scope(&scope).subs.insert(conn, last);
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
