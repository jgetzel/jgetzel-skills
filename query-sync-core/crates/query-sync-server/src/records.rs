use crate::wire::{bytes, value, Message};
use crate::{denied, encode, Action, Peer, Server, State};
use query_sync_core::records::{Outcome, Write};
use serde_json::Value;
use std::sync::Arc;

impl Server {
    pub(crate) fn push(
        &self,
        st: &mut State,
        user: &str,
        scope: String,
        id: String,
        changes: Vec<(String, Option<Value>)>,
    ) -> Message {
        let w = Write {
            id,
            changes: changes
                .iter()
                .map(|(k, v)| (k.clone(), v.as_ref().map(bytes)))
                .collect(),
        };
        let policy = self.policy;
        let written = st.store.write(&scope, &w, |w, get| {
            if policy(user, &scope, Action::Push(w), get) {
                Ok(())
            } else {
                Err("not allowed".into())
            }
        });
        match written {
            Err(e) => denied(scope, e),
            Ok(o) => {
                if let Outcome::Applied { cursor } = o {
                    self.committed(st, &scope, cursor);
                }
                Message::Pushed {
                    scope,
                    id: w.id,
                    outcome: o.into(),
                }
            }
        }
    }

    fn committed(&self, st: &mut State, scope: &str, cursor: u64) {
        let State {
            store: records,
            scopes,
            ..
        } = st;
        let Some(sc) = scopes.get_mut(scope) else {
            return;
        };
        let gone: Vec<u64> = sc
            .members
            .values()
            .filter(|m| {
                !m.actions()
                    .all(|a| self.allowed(records, &m.peer.user, scope, a))
            })
            .map(|m| m.peer.id)
            .collect();
        let revoked = encode(&Message::Revoked {
            scope: scope.to_string(),
        });
        for c in gone {
            if let Some(peer) = sc.end(c) {
                peer.send_or_kill(revoked.clone());
            }
        }
        let hint = encode(&Message::Hint {
            scope: scope.to_string(),
            cursor,
        });
        for m in sc.members.values().filter(|m| m.watch) {
            let _ = m.peer.tx.try_send(hint.clone());
        }
    }
}

pub(crate) fn pull(
    st: &mut State,
    scope: String,
    since: u64,
    queries: &[String],
    pending: &[String],
) -> Message {
    match st.store.pull(&scope, since, queries, pending) {
        Err(e) => denied(scope, e),
        Ok(p) => Message::Pulled {
            scope,
            cursor: p.cursor,
            acks: p.acks.into_iter().map(|(i, o)| (i, o.into())).collect(),
            answers: p
                .answers
                .into_iter()
                .map(|(q, a)| (q, a.into_iter().map(|(k, v)| (k, value(&v))).collect()))
                .collect(),
        },
    }
}

pub(crate) fn watch(st: &mut State, peer: &Arc<Peer>, scope: String) -> Message {
    st.scope(&scope).member(peer).watch = true;
    Message::Watching { scope }
}
