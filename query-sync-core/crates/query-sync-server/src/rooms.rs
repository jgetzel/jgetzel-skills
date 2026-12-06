use crate::wire::Message;
use crate::{encode, Peer, Scope, Server};
use serde_json::Value;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use tokio_tungstenite::tungstenite::Utf8Bytes;

impl Server {
    pub async fn tick(&self, now_ms: u64) {
        for (scope, sc) in self.shared() {
            if !sc.ticking.swap(true, Ordering::AcqRel) {
                tokio::spawn(async move {
                    let _ticking = Ticking(&sc.ticking);
                    tick(&scope, &mut *sc.lock().await, now_ms);
                });
            }
        }
        let mut scopes = self.scopes.lock().unwrap();
        scopes
            .retain(|_, sc| Arc::strong_count(sc) > 1 || sc.try_lock().is_ok_and(|sc| !sc.idle()));
    }
}

struct Ticking<'a>(&'a AtomicBool);

impl Drop for Ticking<'_> {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

fn tick(scope: &str, sc: &mut Scope, now_ms: u64) {
    crate::streams::resend(sc);
    let Scope { room, members, .. } = sc;
    room.expire(now_ms);
    let mut last: Option<(Message, Utf8Bytes)> = None;
    for m in members.values() {
        let Some(r) = m.viewer else { continue };
        let Ok(permit) = m.peer.tx.try_reserve() else {
            continue;
        };
        let d = room.drain(r);
        if d.changed.is_empty() && d.left.is_empty() {
            continue;
        }
        match &last {
            Some((Message::Room { changed, left, .. }, t))
                if *changed == d.changed && *left == d.left =>
            {
                permit.send(t.clone())
            }
            _ => {
                let msg = Message::Room {
                    scope: scope.to_string(),
                    changed: d.changed,
                    left: d.left,
                };
                let t = encode(&msg);
                permit.send(t.clone());
                last = Some((msg, t));
            }
        }
    }
}

pub(crate) fn heartbeat(sc: &mut Scope, peer: &Peer, now: u64) {
    if sc.members.get(&peer.id).is_some_and(|m| m.viewer.is_some()) {
        sc.room.heartbeat(&peer.user, &peer.id.to_string(), now);
    }
}

pub(crate) fn join(
    sc: &mut Scope,
    peer: &Arc<Peer>,
    scope: String,
    value: Value,
    now: u64,
) -> Message {
    sc.room.join(&peer.user, &peer.id.to_string(), value, now);
    if sc.member(peer).viewer.is_none() {
        let r = sc.room.open().0;
        sc.member(peer).viewer = Some(r);
    }
    Message::Joined {
        scope,
        state: sc.room.snapshot(),
    }
}

pub(crate) fn update(sc: &mut Scope, peer: &Peer, counter: u64, value: Value, now: u64) {
    if sc.members.get(&peer.id).is_some_and(|m| m.viewer.is_some()) {
        sc.room
            .update(&peer.user, &peer.id.to_string(), counter, value, now);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{members, Shared, QUEUE};
    use serde_json::json;
    use std::path::Path;
    use std::time::Duration;
    use tokio::sync::mpsc::{self, Receiver};

    async fn hall() -> (Arc<Server>, Shared, Receiver<Utf8Bytes>) {
        let server = Server::new(Path::new(":memory:"), Vec::new(), members).unwrap();
        let sc = server.scope("hall");
        let (tx, rx) = mpsc::channel(QUEUE);
        let peer = Arc::new(Peer {
            id: 0,
            user: "ann".into(),
            tx,
            writer: tokio::spawn(async {}).abort_handle(),
        });
        let mut g = sc.lock().await;
        join(&mut g, &peer, "hall".into(), json!(0), 0);
        update(&mut g, &peer, 1, json!(1), 0);
        drop(g);
        (server, sc, rx)
    }

    #[tokio::test]
    async fn a_scope_busy_at_the_tick_instant_is_drained_by_that_tick_once_free() {
        let (server, sc, mut rx) = hall().await;
        let busy = sc.lock().await;
        server.tick(0).await;
        tokio::time::sleep(Duration::from_millis(5)).await;
        assert!(rx.try_recv().is_err());
        drop(busy);
        tokio::time::timeout(Duration::from_secs(1), rx.recv())
            .await
            .expect("the tick drains the scope once it is free")
            .unwrap();
    }

    #[tokio::test]
    async fn a_tick_task_that_panics_or_is_cancelled_clears_its_flag() {
        let (_server, sc, _rx) = hall().await;
        sc.ticking.store(true, Ordering::Release);
        let s = sc.clone();
        let _ = tokio::spawn(async move {
            let _ticking = Ticking(&s.ticking);
            panic!("a tick that panics");
        })
        .await;
        assert!(!sc.ticking.load(Ordering::Acquire));
        sc.ticking.store(true, Ordering::Release);
        let busy = sc.lock().await;
        let s = sc.clone();
        let pending = tokio::spawn(async move {
            let _ticking = Ticking(&s.ticking);
            let _ = s.lock().await;
        });
        tokio::task::yield_now().await;
        pending.abort();
        let _ = pending.await;
        assert!(!sc.ticking.load(Ordering::Acquire));
        drop(busy);
    }

    #[tokio::test]
    async fn a_busy_scope_has_at_most_one_pending_tick() {
        let (server, sc, mut rx) = hall().await;
        let busy = sc.lock().await;
        for _ in 0..10 {
            server.tick(0).await;
        }
        assert_eq!(Arc::strong_count(&sc), 3);
        drop(busy);
        rx.recv().await.unwrap();
        tokio::task::yield_now().await;
        assert_eq!(Arc::strong_count(&sc), 2);
        server.tick(0).await;
        assert_eq!(Arc::strong_count(&sc), 3);
    }
}
