use crate::wire::{bytes, value, Message};
use crate::{encode, Action, Error, Peer, Scope, Server, State};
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
    ) -> Result<Message, Error> {
        let w = Write {
            id,
            changes: changes
                .iter()
                .map(|(k, v)| (k.clone(), v.as_ref().map(bytes)))
                .collect(),
        };
        let policy = self.policy;
        let o = st.store.write(&scope, &w, |w, get| {
            if policy(user, &scope, Action::Push(w), get) {
                Ok(())
            } else {
                Err("not allowed".into())
            }
        })?;
        if let Outcome::Applied { cursor } = o {
            self.committed(st, &scope, &w, cursor);
        }
        Ok(Message::Pushed {
            scope,
            id: w.id,
            outcome: o.into(),
        })
    }

    fn committed(&self, st: &mut State, scope: &str, w: &Write, cursor: u64) {
        let State {
            store: records,
            scopes,
            ..
        } = st;
        let Some(sc) = scopes.get_mut(scope) else {
            return;
        };
        sc.decisions
            .retain(|_, d| !w.changes.iter().any(|(k, _)| d.read.contains(k)));
        let Scope {
            members, decisions, ..
        } = sc;
        let gone: Vec<(u64, bool)> = members
            .values()
            .filter_map(|m| {
                let checks: Result<Vec<bool>, Error> = m
                    .gates()
                    .map(|g| self.allowed(records, decisions, &m.peer.user, scope, g))
                    .collect();
                match checks {
                    Ok(c) if c.iter().all(|ok| *ok) => None,
                    Ok(_) => Some((m.peer.id, true)),
                    Err(_) => Some((m.peer.id, false)),
                }
            })
            .collect();
        let revoked = encode(&Message::Revoked {
            scope: scope.to_string(),
        });
        for (c, checked) in gone {
            let Some(peer) = sc.end(c) else { continue };
            if checked {
                peer.send_or_kill(revoked.clone());
            } else {
                peer.writer.abort();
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
) -> Result<Message, Error> {
    let p = st.store.pull(&scope, since, queries, pending)?;
    Ok(Message::Pulled {
        scope,
        cursor: p.cursor,
        acks: p.acks.into_iter().map(|(i, o)| (i, o.into())).collect(),
        answers: p
            .answers
            .into_iter()
            .map(|(q, a)| (q, a.into_iter().map(|(k, v)| (k, value(&v))).collect()))
            .collect(),
    })
}

pub(crate) fn watch(st: &mut State, peer: &Arc<Peer>, scope: String) -> Message {
    st.scope(&scope).member(peer).watch = true;
    Message::Watching { scope }
}
