mod rng;

use query_sync_core::records::{Answer, Outcome, Records, Write};
use rng::Rng;
use std::collections::BTreeMap;

fn put(id: &str, key: &str, v: &str) -> Write {
    Write {
        id: id.into(),
        changes: vec![(key.into(), Some(v.as_bytes().to_vec()))],
    }
}

fn accept(_: &Write, _: &dyn Fn(&str) -> Option<Vec<u8>>) -> Result<(), String> {
    Ok(())
}

fn strs(v: &[&str]) -> Vec<String> {
    v.iter().map(|s| s.to_string()).collect()
}

fn del(id: &str, key: &str) -> Write {
    Write {
        id: id.into(),
        changes: vec![(key.into(), None)],
    }
}

#[test]
fn a_retry_after_a_lost_ack_is_applied_once_with_the_same_outcome() {
    let mut r = Records::default();
    let first = r.write("ann", &put("w1", "title", "A"), 0, accept);
    r.write("ann", &put("w2", "title", "B"), 0, accept);
    let retry = r.write("ann", &put("w1", "title", "A"), 0, accept);
    assert_eq!(first, Outcome::Applied { cursor: 1 });
    assert_eq!(retry, first);
    assert_eq!(r.get("title"), Some(b"B".to_vec()));
    assert_eq!(r.pull("ann", 0, &[], &[]).cursor, 2);
}

#[test]
fn a_retried_refusal_is_refused_again_without_rechecking() {
    let mut r = Records::default();
    let refuse = |_: &Write, _: &dyn Fn(&str) -> Option<Vec<u8>>| Err("locked".to_string());
    let first = r.write("ann", &put("w1", "title", "A"), 0, refuse);
    let retry = r.write("ann", &put("w1", "title", "A"), 0, accept);
    assert_eq!(
        first,
        Outcome::Refused {
            reason: "locked".into()
        }
    );
    assert_eq!(retry, first);
    assert_eq!(r.get("title"), None);
    assert_eq!(r.pull("ann", 0, &[], &[]).cursor, 0);
}

#[test]
fn a_check_reads_the_records_it_guards() {
    let mut r = Records::default();
    r.write("ann", &put("w1", "members/alice", "editor"), 0, accept);
    let editors_only = |w: &Write, get: &dyn Fn(&str) -> Option<Vec<u8>>| match get(&format!(
        "members/{}",
        w.id
    )) {
        Some(role) if role == b"editor" => Ok(()),
        _ => Err("not an editor".to_string()),
    };
    assert_eq!(
        r.write("ann", &put("alice", "title", "A"), 0, editors_only),
        Outcome::Applied { cursor: 2 }
    );
    assert!(matches!(
        r.write("ann", &put("bob", "title", "B"), 0, editors_only),
        Outcome::Refused { .. }
    ));
}

#[test]
fn a_second_user_sees_the_first_users_change() {
    let mut r = Records::default();
    let q = strs(&["layout/"]);
    let b_cursor = r.pull("bob", 0, &q, &[]).cursor;
    r.write("ann", &put("a1", "layout/desk", "x=1"), 0, accept);
    let b = r.pull("bob", b_cursor, &q, &[]);
    assert_eq!(
        b.answers,
        vec![(
            "layout/".into(),
            vec![("layout/desk".into(), b"x=1".to_vec())]
        )]
    );
}

#[test]
fn changes_a_b_c_between_pulls_yield_c_once() {
    let mut r = Records::default();
    let q = strs(&["title"]);
    let c = r.pull("ann", 0, &q, &[]).cursor;
    for (id, v) in [("w1", "A"), ("w2", "B"), ("w3", "C")] {
        r.write("ann", &put(id, "title", v), 0, accept);
    }
    let p = r.pull("ann", c, &q, &[]);
    assert_eq!(
        p.answers,
        vec![("title".into(), vec![("title".into(), b"C".to_vec())])]
    );
}

#[test]
fn an_unchanged_query_is_not_reanswered() {
    let mut r = Records::default();
    r.write("ann", &put("w1", "perm/alice", "editor"), 0, accept);
    let q = strs(&["perm/", "layout/"]);
    let first = r.pull("ann", 0, &q, &[]);
    assert_eq!(first.answers.len(), 2);
    r.write("ann", &put("w2", "layout/desk", "x=1"), 0, accept);
    let next = r.pull("ann", first.cursor, &q, &[]);
    assert_eq!(next.answers.len(), 1);
    assert_eq!(next.answers[0].0, "layout/");
    assert!(r.pull("ann", next.cursor, &q, &[]).answers.is_empty());
}

#[test]
fn a_delete_reanswers_without_the_record() {
    let mut r = Records::default();
    r.write("ann", &put("w1", "layout/desk", "x=1"), 0, accept);
    let q = strs(&["layout/"]);
    let c = r.pull("ann", 0, &q, &[]).cursor;
    r.write("ann", &del("w2", "layout/desk"), 0, accept);
    assert_eq!(
        r.pull("ann", c, &q, &[]).answers,
        vec![("layout/".into(), vec![])]
    );
}

#[test]
fn a_pull_acks_only_the_pending_writes_it_has() {
    let mut r = Records::default();
    r.write("ann", &put("w1", "k", "1"), 0, accept);
    let p = r.pull("ann", 0, &[], &strs(&["w0", "w1", "w9"]));
    assert_eq!(p.acks, vec![("w1".into(), Outcome::Applied { cursor: 1 })]);
}

#[test]
fn a_cursor_past_the_scopes_answers_everything() {
    let mut r = Records::default();
    r.write("ann", &put("w1", "k", "1"), 0, accept);
    assert_eq!(r.pull("ann", 7, &strs(&["k"]), &[]).answers.len(), 1);
}

#[test]
fn another_users_write_with_the_same_id_neither_gets_the_first_outcome_nor_blocks_it() {
    let mut r = Records::default();
    let bobs = r.write("bob", &put("w1", "title", "B"), 0, accept);
    let anns = r.write("ann", &put("w1", "title", "A"), 0, accept);
    assert_eq!(bobs, Outcome::Applied { cursor: 1 });
    assert_eq!(anns, Outcome::Applied { cursor: 2 });
    assert_eq!(r.get("title"), Some(b"A".to_vec()));
    assert_eq!(r.write("ann", &put("w1", "title", "A"), 0, accept), anns);
    let pending = strs(&["w1"]);
    assert_eq!(
        r.pull("ann", 0, &[], &pending).acks,
        vec![("w1".into(), anns)]
    );
    assert_eq!(
        r.pull("bob", 0, &[], &pending).acks,
        vec![("w1".into(), bobs)]
    );
    assert!(r.pull("cat", 0, &[], &pending).acks.is_empty());
}

#[test]
fn a_retry_inside_the_retry_window_is_deduplicated_and_outside_it_is_a_new_write() {
    let mut r = Records::default();
    r.write("ann", &put("w1", "n", "1"), 1_000, accept);
    r.write("ann", &put("w2", "n", "2"), 2_000, accept);
    r.forget(1_500);
    assert_eq!(
        r.write("ann", &put("w2", "n", "2"), 3_000, accept),
        Outcome::Applied { cursor: 2 }
    );
    assert_eq!(
        r.write("ann", &put("w1", "n", "1"), 3_000, accept),
        Outcome::Applied { cursor: 3 }
    );
}

#[test]
fn a_pull_from_before_a_forgotten_delete_is_answered_in_full() {
    let mut r = Records::default();
    let q = strs(&["a/", "b/"]);
    r.write("ann", &put("w1", "a/x", "1"), 0, accept);
    r.write("ann", &put("w2", "b/y", "1"), 0, accept);
    let old = r.pull("bob", 0, &q, &[]).cursor;
    r.write("ann", &del("w3", "a/x"), 10, accept);
    r.write("ann", &put("w4", "b/z", "1"), 20, accept);
    r.forget(15);
    let p = r.pull("bob", old, &q, &[]);
    assert_eq!(
        p.answers,
        vec![
            ("a/".into(), vec![]),
            (
                "b/".into(),
                vec![("b/y".into(), b"1".to_vec()), ("b/z".into(), b"1".to_vec())]
            ),
        ]
    );
    assert_eq!(r.pull("bob", 3, &q, &[]).answers.len(), 1);
    assert!(r.pull("bob", p.cursor, &q, &[]).answers.is_empty());
}

#[test]
fn forgetting_keeps_live_records_and_newer_deletes() {
    let mut r = Records::default();
    r.write("ann", &put("w1", "k", "1"), 0, accept);
    r.write("ann", &del("w2", "gone"), 0, accept);
    r.write("ann", &del("w3", "later"), 10, accept);
    r.forget(5);
    assert_eq!(r.get("k"), Some(b"1".to_vec()));
    let q = strs(&["later"]);
    assert_eq!(
        r.pull("bob", 2, &q, &[]).answers,
        vec![("later".into(), vec![])]
    );
}

#[test]
fn a_pull_from_any_old_cursor_converges_across_forgetting() {
    const KEYS: &[&str] = &["a", "ab", "b/x", "b/y", "c"];
    let queries = strs(&["", "a", "b/", "c", "z"]);
    let full = |r: &Records| -> BTreeMap<String, Answer> {
        r.pull("bob", 0, &queries, &[])
            .answers
            .into_iter()
            .collect()
    };
    for seed in 1..=300u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut r = Records::default();
        let mut clients: Vec<(u64, BTreeMap<String, Answer>)> = Vec::new();
        for step in 0..120u64 {
            match rng.below(6) {
                0..=2 => {
                    let key = KEYS[rng.below(KEYS.len() as u64) as usize];
                    let w = if rng.below(3) == 0 {
                        del(&step.to_string(), key)
                    } else {
                        put(&step.to_string(), key, "v")
                    };
                    r.write("ann", &w, step, accept);
                }
                3 => r.forget(step.saturating_sub(rng.below(20))),
                4 => clients.push((r.pull("bob", 0, &[], &[]).cursor, full(&r))),
                _ if !clients.is_empty() => {
                    let i = rng.below(clients.len() as u64) as usize;
                    let (cursor, view) = &mut clients[i];
                    let p = r.pull("bob", *cursor, &queries, &[]);
                    view.extend(p.answers);
                    *cursor = p.cursor;
                    assert_eq!(*view, full(&r), "seed {seed} step {step}");
                }
                _ => {}
            }
        }
    }
}
