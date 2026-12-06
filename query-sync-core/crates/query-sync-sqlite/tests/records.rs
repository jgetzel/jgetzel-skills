mod common;

use common::{Rng, TempDb};
use query_sync_core::records::{Outcome, Records, Write};
use query_sync_core::{lays, receive, Pend};
use query_sync_sqlite::records::Store;
use std::collections::HashMap;

fn put(id: &str, key: &str, v: &str) -> Write {
    Write {
        id: id.into(),
        changes: vec![(key.into(), Some(v.as_bytes().to_vec()))],
    }
}

fn accept(_: &Write, _: &dyn Fn(&str) -> Option<Vec<u8>>) -> Result<(), String> {
    Ok(())
}

fn refuse(_: &Write, _: &dyn Fn(&str) -> Option<Vec<u8>>) -> Result<(), String> {
    Err("locked".into())
}

fn strs(v: &[&str]) -> Vec<String> {
    v.iter().map(|s| s.to_string()).collect()
}

fn one(key: &str, v: &str) -> Vec<(String, Vec<u8>)> {
    vec![(key.into(), v.as_bytes().to_vec())]
}

#[test]
fn a_retry_after_a_lost_ack_is_applied_once_with_the_same_outcome() {
    let db = TempDb::new("retry");
    let mut s = Store::open(db.path()).unwrap();
    let first = s.write("space", &put("w1", "title", "A"), accept).unwrap();
    s.write("space", &put("w2", "title", "B"), accept).unwrap();
    let retry = s.write("space", &put("w1", "title", "A"), accept).unwrap();
    assert_eq!(first, Outcome::Applied { cursor: 1 });
    assert_eq!(retry, first);
    let p = s.pull("space", 0, &strs(&["title"]), &[]).unwrap();
    assert_eq!(p.cursor, 2);
    assert_eq!(p.answers, vec![("title".into(), one("title", "B"))]);
}

#[test]
fn a_retried_refusal_is_refused_again() {
    let db = TempDb::new("refusal");
    let mut s = Store::open(db.path()).unwrap();
    let first = s.write("space", &put("w1", "title", "A"), refuse).unwrap();
    let retry = s.write("space", &put("w1", "title", "A"), accept).unwrap();
    assert_eq!(
        first,
        Outcome::Refused {
            reason: "locked".into()
        }
    );
    assert_eq!(retry, first);
    let p = s
        .pull("space", 0, &strs(&["title"]), &strs(&["w1"]))
        .unwrap();
    assert_eq!(p.cursor, 0);
    assert_eq!(p.acks, vec![("w1".into(), first)]);
    assert_eq!(p.answers, vec![("title".into(), vec![])]);
}

#[test]
fn a_second_user_sees_the_first_users_change() {
    let db = TempDb::new("two-users");
    let path = db.path();
    let mut alice = Store::open(path).unwrap();
    let mut bob = Store::open(path).unwrap();
    let q = strs(&["layout/"]);
    let bob_cursor = bob.pull("space", 0, &q, &[]).unwrap().cursor;
    let hint = alice
        .write("space", &put("a1", "layout/desk", "x=1"), accept)
        .unwrap();
    let p = bob.pull("space", bob_cursor, &q, &[]).unwrap();
    assert_eq!(hint, Outcome::Applied { cursor: p.cursor });
    assert_eq!(
        p.answers,
        vec![("layout/".into(), one("layout/desk", "x=1"))]
    );
}

#[test]
fn scopes_have_their_own_cursors_and_records() {
    let db = TempDb::new("scopes");
    let mut s = Store::open(db.path()).unwrap();
    s.write("one", &put("w1", "k", "1"), accept).unwrap();
    assert_eq!(
        s.write("two", &put("w1", "k", "2"), accept).unwrap(),
        Outcome::Applied { cursor: 1 }
    );
    let p = s.pull("one", 0, &strs(&["k"]), &[]).unwrap();
    assert_eq!(p.answers, vec![("k".into(), one("k", "1"))]);
}

#[test]
fn a_restart_preserves_applied_writes_cursor_and_deduplication() {
    let db = TempDb::new("restart");
    let path = db.path();
    {
        let mut s = Store::open(path).unwrap();
        s.write("space", &put("w1", "title", "A"), accept).unwrap();
        s.write("space", &put("w2", "title", "B"), refuse).unwrap();
    }
    let mut s = Store::open(path).unwrap();
    assert_eq!(
        s.write("space", &put("w1", "title", "Z"), accept).unwrap(),
        Outcome::Applied { cursor: 1 }
    );
    assert_eq!(
        s.write("space", &put("w2", "title", "Z"), accept).unwrap(),
        Outcome::Refused {
            reason: "locked".into()
        }
    );
    let p = s.pull("space", 0, &strs(&["title"]), &[]).unwrap();
    assert_eq!(p.cursor, 1);
    assert_eq!(p.answers, vec![("title".into(), one("title", "A"))]);
    assert_eq!(
        s.write("space", &put("w3", "title", "C"), accept).unwrap(),
        Outcome::Applied { cursor: 2 }
    );
}

#[test]
fn changes_a_b_c_between_pulls_yield_c_once() {
    let db = TempDb::new("abc");
    let mut s = Store::open(db.path()).unwrap();
    let q = strs(&["title"]);
    let c = s.pull("space", 0, &q, &[]).unwrap().cursor;
    for (id, v) in [("w1", "A"), ("w2", "B"), ("w3", "C")] {
        s.write("space", &put(id, "title", v), accept).unwrap();
    }
    let p = s.pull("space", c, &q, &[]).unwrap();
    assert_eq!(p.answers, vec![("title".into(), one("title", "C"))]);
}

#[test]
fn an_unchanged_query_is_not_reanswered() {
    let db = TempDb::new("unchanged");
    let mut s = Store::open(db.path()).unwrap();
    s.write("space", &put("w1", "perm/alice", "editor"), accept)
        .unwrap();
    let q = strs(&["perm/", "layout/"]);
    let first = s.pull("space", 0, &q, &[]).unwrap();
    assert_eq!(first.answers.len(), 2);
    s.write("space", &put("w2", "layout/desk", "x=1"), accept)
        .unwrap();
    let next = s.pull("space", first.cursor, &q, &[]).unwrap();
    assert_eq!(
        next.answers,
        vec![("layout/".into(), one("layout/desk", "x=1"))]
    );
    assert!(s
        .pull("space", next.cursor, &q, &[])
        .unwrap()
        .answers
        .is_empty());
}

#[test]
fn the_pending_overlay_disappears_exactly_when_an_answer_includes_the_write() {
    let db = TempDb::new("overlay");
    let mut s = Store::open(db.path()).unwrap();
    let q = strs(&["layout/"]);
    let ids: HashMap<&str, u32> = HashMap::from([("w1", 1)]);
    let done = |acks: &[(String, Outcome)]| -> Vec<u32> {
        acks.iter()
            .filter(|(_, o)| matches!(o, Outcome::Applied { .. }))
            .map(|(id, _)| ids[id.as_str()])
            .collect()
    };

    let mut pending: Vec<u32> = vec![1];
    let mut applied: Vec<u32> = vec![];
    let mut inc: Vec<u32> = vec![];
    let sent = |p: &Vec<u32>| {
        p.iter()
            .map(|&id| Pend { id, sent: true })
            .collect::<Vec<_>>()
    };

    let before = s.pull("space", 0, &q, &strs(&["w1"])).unwrap();
    (pending, applied) = receive(&done(&before.acks), &pending, &applied);
    assert_eq!(before.answers, vec![("layout/".into(), vec![])]);
    assert_eq!(lays(&inc, &applied, &sent(&pending)), vec![1]);

    s.write("space", &put("w1", "layout/desk", "x=1"), accept)
        .unwrap();
    assert_eq!(lays(&inc, &applied, &sent(&pending)), vec![1]);

    let after = s.pull("space", before.cursor, &q, &strs(&["w1"])).unwrap();
    (pending, applied) = receive(&done(&after.acks), &pending, &applied);
    assert!(pending.is_empty());
    assert_eq!(lays(&inc, &applied, &sent(&pending)), vec![1]);
    assert_eq!(
        after.answers,
        vec![("layout/".into(), one("layout/desk", "x=1"))]
    );
    inc = applied.clone();
    assert!(lays(&inc, &applied, &sent(&pending)).is_empty());
}

impl Rng {
    fn pick<'a>(&mut self, v: &[&'a str]) -> &'a str {
        v[self.below(v.len() as u64) as usize]
    }

    fn some(&mut self, v: &[&str]) -> Vec<String> {
        v.iter()
            .filter(|_| self.below(2) == 0)
            .map(|s| s.to_string())
            .collect()
    }
}

fn guarded(w: &Write, get: &dyn Fn(&str) -> Option<Vec<u8>>) -> Result<(), String> {
    let locked = get("c").is_some_and(|v| v.len() == 1);
    if locked && w.changes.iter().any(|(k, _)| k.starts_with('b')) {
        Err(format!("c locks b, {} changes", w.changes.len()))
    } else {
        Ok(())
    }
}

#[test]
fn the_model_and_the_store_agree_on_random_operations() {
    const SCOPES: &[&str] = &["s0", "s1"];
    const IDS: &[&str] = &[
        "w0", "w1", "w2", "w3", "w4", "w5", "w6", "w7", "w8", "w9", "wa", "wb",
    ];
    const KEYS: &[&str] = &[
        "a",
        "ab",
        "b/x",
        "b/y",
        "c",
        "",
        "a\u{10FFFF}",
        "a\u{10FFFF}\u{10FFFF}b",
        "\u{10FFFF}",
        "\u{D7FF}x",
        "\u{E000}",
        "é",
        "éa",
        "f",
    ];
    const QUERIES: &[&str] = &[
        "",
        "a",
        "ab",
        "b/",
        "c",
        "z",
        "a\u{10FFFF}",
        "\u{10FFFF}",
        "\u{D7FF}",
        "é",
        "e",
    ];
    for seed in 1..=8u64 {
        let db = TempDb::new(&format!("random-{seed}"));
        let path = db.path();
        let mut store = Store::open(path).unwrap();
        let mut models: HashMap<&str, Records> = HashMap::new();
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        for step in 0..600 {
            let scope = rng.pick(SCOPES);
            let model = models.entry(scope).or_default();
            match rng.below(10) {
                0..=4 => {
                    let changes = (0..rng.below(4))
                        .map(|_| {
                            let k = rng.pick(KEYS).to_string();
                            let v = (rng.below(4) != 0).then(|| vec![0u8; rng.below(3) as usize]);
                            (k, v)
                        })
                        .collect();
                    let w = Write {
                        id: rng.pick(IDS).into(),
                        changes,
                    };
                    let got = store.write(scope, &w, guarded).unwrap();
                    assert_eq!(
                        got,
                        model.write("u", &w, 0, guarded),
                        "seed {seed} step {step} {w:?}"
                    );
                }
                5..=8 => {
                    let cursor = model.pull("u", 0, &[], &[]).cursor;
                    let since = rng.below(cursor + 3);
                    let queries = rng.some(QUERIES);
                    let pending = rng.some(IDS);
                    let got = store.pull(scope, since, &queries, &pending).unwrap();
                    assert_eq!(
                        got,
                        model.pull("u", since, &queries, &pending),
                        "seed {seed} step {step}"
                    );
                }
                _ => {
                    drop(store);
                    store = Store::open(path).unwrap();
                }
            }
            let key = rng.pick(KEYS);
            assert_eq!(
                store.get(scope, key).unwrap(),
                model.get(key),
                "seed {seed} step {step}"
            );
        }
    }
}
