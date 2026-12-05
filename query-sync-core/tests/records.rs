use query_sync_core::records::{Outcome, Records, Write};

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

#[test]
fn a_retry_after_a_lost_ack_is_applied_once_with_the_same_outcome() {
    let mut r = Records::default();
    let first = r.write(&put("w1", "title", "A"), accept);
    r.write(&put("w2", "title", "B"), accept);
    let retry = r.write(&put("w1", "title", "A"), accept);
    assert_eq!(first, Outcome::Applied { cursor: 1 });
    assert_eq!(retry, first);
    assert_eq!(r.get("title"), Some(b"B".to_vec()));
    assert_eq!(r.pull(0, &[], &[]).cursor, 2);
}

#[test]
fn a_retried_refusal_is_refused_again_without_rechecking() {
    let mut r = Records::default();
    let refuse = |_: &Write, _: &dyn Fn(&str) -> Option<Vec<u8>>| Err("locked".to_string());
    let first = r.write(&put("w1", "title", "A"), refuse);
    let retry = r.write(&put("w1", "title", "A"), accept);
    assert_eq!(
        first,
        Outcome::Refused {
            reason: "locked".into()
        }
    );
    assert_eq!(retry, first);
    assert_eq!(r.get("title"), None);
    assert_eq!(r.pull(0, &[], &[]).cursor, 0);
}

#[test]
fn a_check_reads_the_records_it_guards() {
    let mut r = Records::default();
    r.write(&put("w1", "members/alice", "editor"), accept);
    let editors_only = |w: &Write, get: &dyn Fn(&str) -> Option<Vec<u8>>| match get(&format!(
        "members/{}",
        w.id
    )) {
        Some(role) if role == b"editor" => Ok(()),
        _ => Err("not an editor".to_string()),
    };
    assert_eq!(
        r.write(&put("alice", "title", "A"), editors_only),
        Outcome::Applied { cursor: 2 }
    );
    assert!(matches!(
        r.write(&put("bob", "title", "B"), editors_only),
        Outcome::Refused { .. }
    ));
}

#[test]
fn a_second_user_sees_the_first_users_change() {
    let mut r = Records::default();
    let q = strs(&["layout/"]);
    let b_cursor = r.pull(0, &q, &[]).cursor;
    r.write(&put("a1", "layout/desk", "x=1"), accept);
    let b = r.pull(b_cursor, &q, &[]);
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
    let c = r.pull(0, &q, &[]).cursor;
    for (id, v) in [("w1", "A"), ("w2", "B"), ("w3", "C")] {
        r.write(&put(id, "title", v), accept);
    }
    let p = r.pull(c, &q, &[]);
    assert_eq!(
        p.answers,
        vec![("title".into(), vec![("title".into(), b"C".to_vec())])]
    );
}

#[test]
fn an_unchanged_query_is_not_reanswered() {
    let mut r = Records::default();
    r.write(&put("w1", "perm/alice", "editor"), accept);
    let q = strs(&["perm/", "layout/"]);
    let first = r.pull(0, &q, &[]);
    assert_eq!(first.answers.len(), 2);
    r.write(&put("w2", "layout/desk", "x=1"), accept);
    let next = r.pull(first.cursor, &q, &[]);
    assert_eq!(next.answers.len(), 1);
    assert_eq!(next.answers[0].0, "layout/");
    assert!(r.pull(next.cursor, &q, &[]).answers.is_empty());
}

#[test]
fn a_delete_reanswers_without_the_record() {
    let mut r = Records::default();
    r.write(&put("w1", "layout/desk", "x=1"), accept);
    let q = strs(&["layout/"]);
    let c = r.pull(0, &q, &[]).cursor;
    r.write(
        &Write {
            id: "w2".into(),
            changes: vec![("layout/desk".into(), None)],
        },
        accept,
    );
    assert_eq!(r.pull(c, &q, &[]).answers, vec![("layout/".into(), vec![])]);
}

#[test]
fn a_pull_acks_only_the_pending_writes_it_has() {
    let mut r = Records::default();
    r.write(&put("w1", "k", "1"), accept);
    let p = r.pull(0, &[], &strs(&["w0", "w1", "w9"]));
    assert_eq!(p.acks, vec![("w1".into(), Outcome::Applied { cursor: 1 })]);
}

#[test]
fn a_cursor_past_the_scopes_answers_everything() {
    let mut r = Records::default();
    r.write(&put("w1", "k", "1"), accept);
    assert_eq!(r.pull(7, &strs(&["k"]), &[]).answers.len(), 1);
}
