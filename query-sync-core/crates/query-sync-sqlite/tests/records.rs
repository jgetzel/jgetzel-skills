mod common;
#[path = "../../../tests/writes/mod.rs"]
mod writes;

use common::{Rng, TempDb};
use query_sync_core::records::{Outcome, Records, Write};
use query_sync_core::{lays, receive, Pend};
use query_sync_sqlite::Store;
use std::collections::HashMap;
use writes::{accept, del, put, strs};

fn one(key: &str, v: &str) -> Vec<(String, Vec<u8>)> {
    vec![(key.into(), v.as_bytes().to_vec())]
}

#[test]
fn a_second_user_sees_the_first_users_change() {
    let db = TempDb::new("two-users");
    let path = db.path();
    let alice = Store::open(path).unwrap();
    let bob = Store::open(path).unwrap();
    let q = strs(&["layout/"]);
    let bob_cursor = bob.pull("space", "u", 0, &q, &[]).unwrap().cursor;
    let hint = alice
        .write("space", "u", &put("a1", "layout/desk", "x=1"), 0, accept)
        .unwrap();
    let p = bob.pull("space", "u", bob_cursor, &q, &[]).unwrap();
    assert_eq!(hint, Outcome::Applied { cursor: p.cursor });
    assert_eq!(
        p.answers,
        vec![("layout/".into(), one("layout/desk", "x=1"))]
    );
}

#[test]
fn the_pending_overlay_disappears_exactly_when_an_answer_includes_the_write() {
    let db = TempDb::new("overlay");
    let s = Store::open(db.path()).unwrap();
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

    let before = s.pull("space", "u", 0, &q, &strs(&["w1"])).unwrap();
    (pending, applied) = receive(&done(&before.acks), &pending, &applied);
    assert_eq!(before.answers, vec![("layout/".into(), vec![])]);
    assert_eq!(lays(&inc, &applied, &sent(&pending)), vec![1]);

    s.write("space", "u", &put("w1", "layout/desk", "x=1"), 0, accept)
        .unwrap();
    assert_eq!(lays(&inc, &applied, &sent(&pending)), vec![1]);

    let after = s
        .pull("space", "u", before.cursor, &q, &strs(&["w1"]))
        .unwrap();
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
    const USERS: &[&str] = &["u0", "u1"];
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
        let mut now = 0;
        for step in 0..600 {
            let scope = rng.pick(SCOPES);
            let user = rng.pick(USERS);
            now += rng.below(50);
            match rng.below(10) {
                0..=4 => {
                    let model = models.entry(scope).or_default();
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
                    let got = store.write(scope, user, &w, now, guarded).unwrap();
                    assert_eq!(
                        got,
                        model.write(user, &w, now, guarded),
                        "seed {seed} step {step} {w:?}"
                    );
                }
                5..=7 => {
                    let model = models.entry(scope).or_default();
                    let cursor = model.pull(user, 0, &[], &[]).cursor;
                    let since = rng.below(cursor + 3);
                    let queries = rng.some(QUERIES);
                    let pending = rng.some(IDS);
                    let got = store.pull(scope, user, since, &queries, &pending).unwrap();
                    assert_eq!(
                        got,
                        model.pull(user, since, &queries, &pending),
                        "seed {seed} step {step}"
                    );
                }
                8 => {
                    let before = now.saturating_sub(rng.below(400));
                    store.forget(before).unwrap();
                    for m in models.values_mut() {
                        m.forget(before);
                    }
                }
                _ => {
                    drop(store);
                    store = Store::open(path).unwrap();
                }
            }
            let key = rng.pick(KEYS);
            assert_eq!(
                store.get(scope, key).unwrap(),
                models.entry(scope).or_default().get(key),
                "seed {seed} step {step}"
            );
        }
    }
}

#[test]
fn a_file_from_before_per_user_dedup_opens_with_its_records_and_cursors() {
    let db = TempDb::new("old-schema");
    let old = rusqlite::Connection::open(db.path()).unwrap();
    old.execute_batch(
        "CREATE TABLE record_scopes (scope TEXT PRIMARY KEY, cursor INTEGER NOT NULL);
         CREATE TABLE records (scope TEXT NOT NULL, key TEXT NOT NULL, cursor INTEGER NOT NULL,
             value BLOB, PRIMARY KEY (scope, key));
         CREATE TABLE record_writes (scope TEXT NOT NULL, id TEXT NOT NULL, cursor INTEGER,
             refused TEXT, PRIMARY KEY (scope, id));
         INSERT INTO record_scopes VALUES ('space', 7);
         INSERT INTO records VALUES ('space', 'title', 7, x'41');
         INSERT INTO record_writes VALUES ('space', 'w7', 7, NULL);",
    )
    .unwrap();
    drop(old);
    let s = Store::open(db.path()).unwrap();
    let p = s.pull("space", "u", 0, &strs(&["title"]), &[]).unwrap();
    assert_eq!(p.cursor, 7);
    assert_eq!(p.answers, vec![("title".into(), one("title", "A"))]);
    assert_eq!(
        s.write("space", "u", &put("w8", "title", "B"), 0, accept)
            .unwrap(),
        Outcome::Applied { cursor: 8 }
    );
    drop(s);
    Store::open(db.path()).unwrap();
}

#[test]
fn forgetting_more_than_one_chunk_matches_the_model() {
    let db = TempDb::new("forget-chunks");
    let s = Store::open(db.path()).unwrap();
    let scopes = ["s0", "s1", "s2"];
    let mut models: HashMap<&str, Records> = HashMap::new();
    let mut rng = Rng(99);
    let write =
        |s: &Store, m: &mut Records, scope: &str, user: &str, id: &str, at: u64, r: &mut Rng| {
            let k = format!("k/{}", r.below(300));
            let v = (r.below(3) != 0).then(|| vec![r.below(256) as u8]);
            let w = Write {
                id: id.into(),
                changes: vec![(k, v)],
            };
            assert_eq!(
                s.write(scope, user, &w, at, accept).unwrap(),
                m.write(user, &w, at, accept)
            );
        };
    for i in 0..4_000u64 {
        let scope = scopes[rng.below(3) as usize];
        let user = ["u0", "u1"][rng.below(2) as usize];
        write(
            &s,
            models.entry(scope).or_default(),
            scope,
            user,
            &format!("w{i}"),
            i,
            &mut rng,
        );
    }
    s.forget(3_000).unwrap();
    for m in models.values_mut() {
        m.forget(3_000);
    }
    let q = strs(&["k/", "k/1"]);
    for scope in scopes {
        let m = models.entry(scope).or_default();
        for since in [0, 1, 500, 1_000, 1_400] {
            for user in ["u0", "u1"] {
                let pending = strs(&["w1", "w2999", "w3000", "w3999"]);
                assert_eq!(
                    s.pull(scope, user, since, &q, &pending).unwrap(),
                    m.pull(user, since, &q, &pending)
                );
            }
        }
        for i in [5u64, 2_999, 3_000, 3_999] {
            write(&s, m, scope, "u0", &format!("w{i}"), 5_000, &mut rng);
        }
    }
}

#[test]
fn a_gated_pull_decides_and_reads_from_one_snapshot() {
    let db = TempDb::new("gated-pull");
    let s = Store::open(db.path()).unwrap();
    s.write("space", "@app", &put("m", "members/bob", "1"), 0, accept)
        .unwrap();
    let member = |get: &dyn Fn(&str) -> Option<Vec<u8>>| get("members/bob").is_some();
    let q = strs(&["doc/"]);
    let p = s
        .pull_if("space", "bob", 0, &q, &strs(&["w"]), |get| {
            let allowed = member(get);
            s.write("space", "bob", &put("w", "doc/mine", "m"), 0, accept)
                .unwrap();
            s.write("space", "@app", &del("r", "members/bob"), 0, accept)
                .unwrap();
            s.write("space", "@app", &put("x", "doc/secret", "s"), 0, accept)
                .unwrap();
            allowed
        })
        .unwrap()
        .unwrap();
    assert_eq!(p.cursor, 1);
    assert!(p.acks.is_empty());
    assert_eq!(p.answers, vec![("doc/".into(), vec![])]);
    assert_eq!(s.pull_if("space", "bob", 0, &q, &[], member).unwrap(), None);
}
