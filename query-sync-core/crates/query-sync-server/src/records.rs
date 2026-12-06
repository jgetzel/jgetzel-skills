use crate::wire::{bytes, value, Message};
use crate::{denied, encode, Action, Error, Gate, Peer, Scope, Server, Shared};
use query_sync_core::records::{Outcome, Write};
use query_sync_sqlite::Get;
use serde_json::Value;
use std::sync::Arc;
use tokio::sync::mpsc::OwnedPermit;
use tokio_tungstenite::tungstenite::Utf8Bytes;

impl Server {
    pub(crate) fn push(
        &self,
        sc: &mut Scope,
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
        let o = self
            .store
            .write(&scope, user, &w, crate::now_ms(), |w, get| {
                if policy(user, &scope, Action::Push(w), get) {
                    Ok(())
                } else {
                    Err("not allowed".into())
                }
            })?;
        if let Outcome::Applied { cursor } = o {
            self.committed(sc, &scope, &w, cursor);
        }
        Ok(Message::Pushed {
            scope,
            id: w.id,
            outcome: o.into(),
        })
    }

    fn committed(&self, sc: &mut Scope, scope: &str, w: &Write, cursor: u64) {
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
                    .map(|g| self.allowed(decisions, &m.peer.user, scope, g))
                    .collect();
                match checks {
                    Ok(c) if c.iter().all(|ok| *ok) => None,
                    Ok(_) => Some((m.peer.id, true)),
                    Err(e) => {
                        crate::closing(&m.peer, &e);
                        Some((m.peer.id, false))
                    }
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

    pub(crate) fn pull(
        &self,
        user: &str,
        scope: String,
        since: u64,
        queries: &[String],
        pending: &[String],
    ) -> Result<Message, Error> {
        let policy = self.policy;
        let allowed = |get: Get| policy(user, &scope, Action::Pull, get);
        let Some(p) = self
            .store
            .pull_if(&scope, user, since, queries, pending, allowed)?
        else {
            return Ok(denied(scope, "not allowed"));
        };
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

    pub(crate) fn reply_in(
        &self,
        sc: Option<Shared>,
        user: &str,
        scope: &str,
        m: Message,
        reply: OwnedPermit<Utf8Bytes>,
    ) -> Result<(), Error> {
        let Some(sc) = sc else {
            reply.send(encode(&m));
            return Ok(());
        };
        let mut sc = sc.scope.blocking_lock();
        let m = match self.allowed(&mut sc.decisions, user, scope, Gate::Pull)? {
            true => m,
            false => denied(scope.to_string(), "not allowed"),
        };
        reply.send(encode(&m));
        Ok(())
    }
}

pub(crate) fn watch(sc: &mut Scope, peer: &Arc<Peer>, scope: String) -> Message {
    sc.member(peer).watch = true;
    Message::Watching { scope }
}
