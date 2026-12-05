use crate::wire::Message;
use crate::{Server, State};
use serde_json::Value;

impl Server {
    pub fn tick(&self, now_ms: u64) {
        let mut st = self.state.lock().unwrap();
        let State { scopes, conns, .. } = &mut *st;
        for (scope, sc) in scopes.iter_mut() {
            sc.room.expire(now_ms);
            for (c, r) in &sc.readers {
                let Some(Ok(permit)) = conns.get(c).map(|c| c.tx.try_reserve()) else {
                    continue;
                };
                let d = sc.room.drain(*r);
                if !d.changed.is_empty() || !d.left.is_empty() {
                    permit.send(Message::Room {
                        scope: scope.clone(),
                        changed: d.changed,
                        left: d.left,
                    });
                }
            }
        }
        scopes.retain(|_, sc| !sc.idle());
    }

    pub(crate) fn heartbeat(&self, conn: u64, user: &str, now: u64) {
        let mut st = self.state.lock().unwrap();
        for sc in st.scopes.values_mut() {
            if sc.readers.contains_key(&conn) {
                sc.room.heartbeat(user, &conn.to_string(), now);
            }
        }
    }
}

pub(crate) fn join(
    st: &mut State,
    conn: u64,
    user: &str,
    scope: String,
    value: Value,
    now: u64,
) -> Message {
    let sc = st.scope(&scope);
    sc.room.join(user, &conn.to_string(), value, now);
    sc.readers.entry(conn).or_insert_with(|| sc.room.open().0);
    Message::Joined {
        scope,
        state: sc.room.snapshot(),
    }
}

pub(crate) fn update(
    st: &mut State,
    conn: u64,
    user: &str,
    scope: &str,
    counter: u64,
    value: Value,
    now: u64,
) {
    if let Some(sc) = st.scopes.get_mut(scope) {
        if sc.readers.contains_key(&conn) {
            sc.room.update(user, &conn.to_string(), counter, value, now);
        }
    }
}
