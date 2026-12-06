mod rng;

use query_sync_core::rooms::{Drain, Room};
use rng::Rng;
use std::collections::HashMap;

fn room() -> Room<u64> {
    Room::new(1000)
}

fn nothing() -> Drain<u64> {
    Drain {
        changed: vec![],
        left: vec![],
    }
}

fn changed(d: &Drain<u64>) -> Vec<(&str, u64)> {
    d.changed.iter().map(|(k, v)| (k.as_str(), *v)).collect()
}

#[test]
fn stale_counter_cannot_overwrite() {
    let mut r = room();
    r.join("a", "s1", 0, 0);
    assert!(r.update("a", "s1", 5, 50, 1));
    assert!(!r.update("a", "s1", 5, 99, 2));
    assert!(!r.update("a", "s1", 3, 99, 2));
    assert_eq!(r.get("a"), Some(&50));
    assert!(r.update("a", "s1", 6, 60, 3));
    assert_eq!(r.get("a"), Some(&60));
}

#[test]
fn new_session_supersedes_old_and_old_cannot_land() {
    let mut r = room();
    r.join("a", "s1", 1, 0);
    assert!(r.update("a", "s1", 9, 2, 1));
    r.join("a", "s2", 10, 2);
    assert!(!r.update("a", "s1", 10, 99, 3));
    assert!(!r.heartbeat("a", "s1", 3));
    assert!(!r.leave("a", "s1"));
    assert_eq!(r.get("a"), Some(&10));
    assert!(
        r.update("a", "s2", 1, 11, 3),
        "the new session's counter restarts"
    );
}

#[test]
fn disconnect_expires() {
    let mut r = room();
    let (rd, _) = r.open();
    r.join("a", "s1", 1, 0);
    r.drain(rd);
    assert!(r.leave("a", "s1"));
    assert_eq!(r.get("a"), None);
    assert_eq!(
        r.drain(rd),
        Drain {
            changed: vec![],
            left: vec!["a".into()]
        }
    );
}

#[test]
fn timeout_expires() {
    let mut r = room();
    let (rd, _) = r.open();
    r.join("a", "s1", 1, 0);
    r.join("b", "s2", 2, 500);
    r.drain(rd);
    assert!(
        r.expire(1000).is_empty(),
        "heard exactly the timeout ago is still within it"
    );
    assert_eq!(r.expire(1001), vec!["a"]);
    assert_eq!(r.get("b"), Some(&2));
    assert_eq!(r.drain(rd).left, vec!["a"]);
}

#[test]
fn heartbeat_without_value_change_keeps_a_session_alive() {
    let mut r = room();
    r.join("a", "s1", 1, 0);
    assert!(r.heartbeat("a", "s1", 900));
    assert!(r.expire(1500).is_empty());
    assert_eq!(r.expire(1901), vec!["a"]);
}

#[test]
fn rejected_update_does_not_refresh_the_timeout() {
    let mut r = room();
    r.join("a", "s1", 1, 0);
    assert!(r.update("a", "s1", 1, 2, 10));
    assert!(!r.update("a", "s1", 1, 3, 900));
    assert_eq!(r.expire(1011), vec!["a"]);
}

#[test]
fn slow_viewer_gets_coalesced_state_with_bounded_pending() {
    let mut r = room();
    let (slow, _) = r.open();
    for p in ["a", "b", "c"] {
        r.join(p, p, 0, 0);
    }
    r.drain(slow);
    for c in 1..=10_000u64 {
        for p in ["a", "b", "c"] {
            assert!(r.update(p, p, c, c, 1));
        }
        assert!(r.pending_len(slow) <= 3);
    }
    let d = r.drain(slow);
    assert_eq!(
        changed(&d),
        vec![("a", 10_000), ("b", 10_000), ("c", 10_000)]
    );
    assert!(d.left.is_empty());
    assert_eq!(r.drain(slow), nothing());
}

#[test]
fn never_draining_viewer_is_bounded_under_churn() {
    let mut r = room();
    r.join("keep", "k", 0, 0);
    let (slow, _) = r.open();
    for i in 0..5000 {
        let p = format!("p{i}");
        r.join(&p, &p, 0, 0);
        r.leave(&p, &p);
        assert!(r.pending_len(slow) <= 2);
    }
}

#[test]
fn join_gets_current_state_not_a_backlog() {
    let mut r = room();
    r.join("a", "s1", 1, 0);
    for c in 1..=50 {
        r.update("a", "s1", c, c, 1);
    }
    r.join("b", "s2", 7, 2);
    let (rd, snap) = r.open();
    assert_eq!(snap, vec![("a".to_string(), 50), ("b".to_string(), 7)]);
    assert_eq!(r.drain(rd), nothing());
}

#[test]
fn leave_then_rejoin_between_drains_ends_in_the_right_state() {
    let mut r = room();
    let (rd, _) = r.open();
    r.join("a", "s1", 1, 0);
    r.drain(rd);
    r.leave("a", "s1");
    r.join("a", "s2", 2, 1);
    let d = r.drain(rd);
    assert_eq!(changed(&d), vec![("a", 2)]);
    assert!(d.left.is_empty());

    r.leave("a", "s2");
    r.join("a", "s3", 3, 2);
    r.leave("a", "s3");
    let d = r.drain(rd);
    assert_eq!(d.left, vec!["a"]);
    assert!(d.changed.is_empty());
}

#[test]
fn join_and_leave_between_drains_is_never_reported_to_a_viewer_that_never_saw_it() {
    let mut r = room();
    let (rd, _) = r.open();
    r.join("a", "s1", 1, 0);
    r.leave("a", "s1");
    assert_eq!(r.drain(rd), nothing());
}

type Model = HashMap<String, (String, u64, u64, u64)>;

#[test]
fn randomized_viewers_converge_to_the_naive_model() {
    for seed in 1..=200u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut room = Room::<u64>::new(50);
        let mut model = Model::new();
        let mut clients: Vec<(query_sync_core::rooms::Viewer, HashMap<String, u64>)> = vec![];
        let (mut now, mut sessions) = (0u64, 0u64);
        for _ in 0..400 {
            now += rng.below(20);
            let p = format!("p{}", rng.below(5));
            let known = |m: &Model| {
                m.get(&p)
                    .map(|e| e.0.clone())
                    .unwrap_or_else(|| "none".into())
            };
            let session = if rng.below(4) == 0 {
                "stale".into()
            } else {
                known(&model)
            };
            match rng.below(8) {
                0 | 1 => {
                    sessions += 1;
                    let (s, v) = (format!("s{sessions}"), rng.below(1000));
                    room.join(&p, &s, v, now);
                    model.insert(p, (s, 0, v, now));
                }
                2..=4 => {
                    let (c, v) = (rng.below(6), rng.below(1000));
                    let ok = room.update(&p, &session, c, v, now);
                    let want = model.get(&p).is_some_and(|e| e.0 == session && c > e.1);
                    assert_eq!(ok, want);
                    if want {
                        model.insert(p, (session, c, v, now));
                    }
                }
                5 => {
                    let ok = room.heartbeat(&p, &session, now);
                    let want = model.get(&p).is_some_and(|e| e.0 == session);
                    assert_eq!(ok, want);
                    if want {
                        model.get_mut(&p).unwrap().3 = now;
                    }
                }
                6 => {
                    let ok = room.leave(&p, &session);
                    let want = model.get(&p).is_some_and(|e| e.0 == session);
                    assert_eq!(ok, want);
                    if want {
                        model.remove(&p);
                    }
                }
                _ => {
                    room.expire(now);
                    model.retain(|_, e| now - e.3 <= 50);
                }
            }
            match rng.below(6) {
                0 => {
                    let (r, snap) = room.open();
                    clients.push((r, snap.into_iter().collect()));
                }
                1 | 2 if !clients.is_empty() => {
                    let i = rng.below(clients.len() as u64) as usize;
                    let (r, view) = &mut clients[i];
                    let d = room.drain(*r);
                    for k in d.left {
                        view.remove(&k);
                    }
                    view.extend(d.changed);
                    let want: HashMap<_, _> = model.iter().map(|(k, e)| (k.clone(), e.2)).collect();
                    assert_eq!(*view, want, "seed {seed}");
                }
                _ => {}
            }
            let want: Vec<_> = {
                let mut v: Vec<_> = model.iter().map(|(k, e)| (k.clone(), e.2)).collect();
                v.sort();
                v
            };
            assert_eq!(room.snapshot(), want, "seed {seed}");
        }
    }
}

#[test]
fn viewers_with_the_same_pending_set_share_one_drain() {
    let mut r = room();
    let (a, _) = r.open();
    let (b, _) = r.open();
    r.join("x", "s1", 1, 0);
    let (c, _) = r.open();
    r.update("x", "s1", 1, 2, 0);
    let (da, db, dc) = (r.drain_shared(a), r.drain_shared(b), r.drain_shared(c));
    assert!(std::sync::Arc::ptr_eq(&da, &db));
    assert_eq!(changed(&da), vec![("x", 2)]);
    assert_eq!(*dc, *da);
    r.update("x", "s1", 2, 3, 0);
    let (da, dc) = (r.drain_shared(a), r.drain_shared(c));
    assert!(std::sync::Arc::ptr_eq(&da, &dc));
    assert_eq!(changed(&da), vec![("x", 3)]);
}

#[test]
fn a_stalled_viewer_under_heavy_churn_still_gets_exactly_the_leaves_it_saw() {
    let mut r = room();
    for p in ["keep", "goes"] {
        r.join(p, p, 0, 0);
    }
    let (stalled, _) = r.open();
    let (fast, _) = r.open();
    r.leave("goes", "goes");
    for i in 0..3000 {
        let p = format!("p{i}");
        r.join(&p, &p, 0, 0);
        if i % 3 > 0 {
            r.leave(&p, &p);
        }
        r.drain(fast);
        assert!(r.pending_len(stalled) <= 1 + i / 3 + 1);
    }
    let d = r.drain(stalled);
    assert_eq!(d.left, vec!["goes"]);
    assert_eq!(d.changed.len(), 1000);
    assert_eq!(r.drain(stalled), nothing());
}

#[test]
fn randomized_lagging_viewers_under_churn_converge_to_the_naive_model() {
    for seed in 1..=30u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut room = Room::<u64>::new(u64::MAX);
        let mut model: HashMap<String, u64> = HashMap::new();
        let mut clients: Vec<(query_sync_core::rooms::Viewer, u64, HashMap<String, u64>)> = vec![];
        for step in 0..4000u64 {
            let p = format!("p{}", rng.below(40));
            match rng.below(3) {
                0 => {
                    room.join(&p, &p, step, 0);
                    model.insert(p, step);
                }
                1 => {
                    if room.update(&p, &p, step, step, 0) {
                        model.insert(p, step);
                    }
                }
                _ => {
                    room.leave(&p, &p);
                    model.remove(&p);
                }
            }
            match rng.below(40) {
                0 => {
                    let (r, snap) = room.open();
                    let lag = [1, 4, 50, 2000][rng.below(4) as usize];
                    clients.push((r, lag, snap.into_iter().collect()));
                }
                1 if clients.len() > 1 => {
                    let (r, _, _) = clients.swap_remove(rng.below(clients.len() as u64) as usize);
                    room.close(r);
                }
                _ => {}
            }
            for (r, lag, view) in clients.iter_mut() {
                if rng.below(*lag) > 0 {
                    continue;
                }
                let d = room.drain(*r);
                for k in d.left {
                    assert!(view.remove(&k).is_some(), "seed {seed}: left without known");
                }
                view.extend(d.changed);
                assert_eq!(*view, model, "seed {seed}");
            }
        }
    }
}
