use crate::wire::{bytes, value, Message};
use crate::{denied, kill, Action, Server, State};
use query_sync_core::records::{Outcome, Write};
use serde_json::Value;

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
        let written = st.records.write(&scope, &w, |w, get| {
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
        let Some(sc) = st.scopes.get(scope) else {
            return;
        };
        let live: Vec<(u64, Vec<Action>)> = st
            .conns
            .keys()
            .filter(|c| sc.has(**c))
            .map(|c| {
                let mut actions = Vec::new();
                if sc.watch.contains(c) {
                    actions.push(Action::Pull);
                }
                if sc.subs.contains_key(c) {
                    actions.push(Action::Subscribe);
                }
                if sc.readers.contains_key(c) {
                    actions.push(Action::Join);
                }
                (*c, actions)
            })
            .collect();
        for (c, actions) in live {
            let user = st.conns[&c].user.clone();
            if actions
                .into_iter()
                .all(|a| self.allowed(&st.records, &user, scope, a))
            {
                continue;
            }
            if let Some(sc) = st.scopes.get_mut(scope) {
                sc.end(c, &user);
            }
            let revoked = Message::Revoked {
                scope: scope.to_string(),
            };
            if st.conns[&c].tx.try_send(revoked).is_err() {
                kill(&st.conns, c);
            }
        }
        let Some(sc) = st.scopes.get(scope) else {
            return;
        };
        for c in &sc.watch {
            if let Some(conn) = st.conns.get(c) {
                let _ = conn.tx.try_send(Message::Hint {
                    scope: scope.to_string(),
                    cursor,
                });
            }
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
    match st.records.pull(&scope, since, queries, pending) {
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

pub(crate) fn watch(st: &mut State, conn: u64, scope: String) -> Message {
    st.scope(&scope).watch.insert(conn);
    Message::Watching { scope }
}
