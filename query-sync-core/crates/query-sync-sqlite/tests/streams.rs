mod common;

use std::collections::HashMap;

use common::{Rng, TempDb};
use query_sync_core::streams::{Catchup, Event, Log, Offer, Reader};
use query_sync_sqlite::Store;

const ALL: usize = usize::MAX;

fn fold(prev: Option<Vec<u8>>, events: &[Event<Vec<u8>>]) -> Vec<u8> {
    let mut s = prev.unwrap_or_default();
    for e in events {
        s.extend_from_slice(&e.payload);
    }
    s
}

fn apply(reader: &mut Reader, state: &mut Vec<u8>, c: Catchup<Vec<u8>, Vec<u8>>) {
    if let Some(s) = c.snapshot {
        reader.load(s.seq);
        *state = s.state;
    }
    for e in c.events {
        if reader.offer(e.seq) == Offer::Apply {
            state.extend_from_slice(&e.payload);
        }
    }
}

fn payloads(c: &Catchup<Vec<u8>, Vec<u8>>) -> Vec<Vec<u8>> {
    c.events.iter().map(|e| e.payload.clone()).collect()
}

#[test]
fn retry_after_lost_ack_does_not_append_twice() {
    let db = TempDb::new("retry");
    let s = Store::open(db.path()).unwrap();
    assert_eq!(s.append("board", "u", "a", b"x", 0).unwrap(), 1);
    assert_eq!(s.append("board", "u", "b", b"y", 0).unwrap(), 2);
    assert_eq!(s.append("board", "u", "a", b"other", 9).unwrap(), 1);
    assert_eq!(
        payloads(&s.read("board", 0, ALL, ALL).unwrap()),
        vec![b"x".to_vec(), b"y".to_vec()]
    );
}

#[test]
fn another_users_append_with_the_same_op_neither_gets_the_first_seq_nor_blocks_it() {
    let db = TempDb::new("two-users");
    let s = Store::open(db.path()).unwrap();
    assert_eq!(s.append("board", "ann", "a", b"1", 0).unwrap(), 1);
    assert_eq!(s.append("board", "bob", "a", b"2", 0).unwrap(), 2);
    assert_eq!(s.append("board", "ann", "a", b"x", 0).unwrap(), 1);
    assert_eq!(s.append("board", "bob", "a", b"x", 0).unwrap(), 2);
    assert_eq!(
        payloads(&s.read("board", 0, ALL, ALL).unwrap()),
        vec![b"1".to_vec(), b"2".to_vec()]
    );
}

#[test]
fn restart_preserves_acknowledged_events() {
    let db = TempDb::new("restart");
    let path = db.path();
    let s = Store::open(path).unwrap();
    for i in 0..5u8 {
        s.append("board", "u", &i.to_string(), &[i], 1_000).unwrap();
    }
    s.compact("board", 2, 0, fold).unwrap();
    let before = s.read("board", 0, ALL, ALL).unwrap();
    drop(s);

    let s = Store::open(path).unwrap();
    assert_eq!(s.read("board", 0, ALL, ALL).unwrap(), before);
    assert_eq!(s.append("board", "u", "1", &[1], 2_000).unwrap(), 2);
    assert_eq!(s.append("board", "u", "new", &[9], 2_000).unwrap(), 6);
}

#[test]
fn two_scopes_sequence_independently() {
    let db = TempDb::new("scopes");
    let s = Store::open(db.path()).unwrap();
    assert_eq!(s.append("a", "u", "op", b"1", 0).unwrap(), 1);
    assert_eq!(s.append("b", "u", "op", b"2", 0).unwrap(), 1);
    assert_eq!(s.append("a", "u", "op2", b"3", 0).unwrap(), 2);
    s.compact("a", 2, u64::MAX, fold).unwrap();
    assert_eq!(
        payloads(&s.read("b", 0, ALL, ALL).unwrap()),
        vec![b"2".to_vec()]
    );
    assert!(s.read("b", 0, ALL, ALL).unwrap().snapshot.is_none());
    assert_eq!(s.append("b", "u", "op2", b"4", 0).unwrap(), 2);
    assert_eq!(s.append("b", "u", "op", b"2", 0).unwrap(), 1);
    assert_eq!(
        s.read("a", 0, ALL, ALL).unwrap().snapshot.unwrap().state,
        b"13".to_vec()
    );
}

#[test]
fn concurrent_appends_to_one_scope_are_serialized() {
    let db = TempDb::new("concurrent");
    let path = db.path();
    Store::open(path).unwrap();
    let threads: Vec<_> = (0..4)
        .map(|t| {
            let path = path.to_path_buf();
            std::thread::spawn(move || {
                let s = Store::open(&path).unwrap();
                (0..25)
                    .map(|i| {
                        s.append("board", "u", &format!("{t}-{i}"), &[t], 0)
                            .unwrap()
                    })
                    .collect::<Vec<_>>()
            })
        })
        .collect();
    let mut seqs: Vec<u64> = threads
        .into_iter()
        .flat_map(|t| t.join().unwrap())
        .collect();
    seqs.sort();
    assert_eq!(seqs, (1..=100).collect::<Vec<_>>());
}

#[test]
fn snapshot_plus_paged_tail_yields_the_same_state_as_replay() {
    let mut rng = Rng(7);
    let db = TempDb::new("snapshot");
    let s = Store::open(db.path()).unwrap();
    let append = |rng: &mut Rng, scope: &str, all: &mut Vec<Vec<u8>>| {
        let p = vec![rng.next() as u8];
        s.append(scope, "u", &all.len().to_string(), &p, 0).unwrap();
        all.push(p);
        if rng.below(4) == 0 {
            s.compact(scope, rng.below(all.len() as u64 + 1), 0, fold)
                .unwrap();
        }
    };
    for round in 0..80 {
        let scope = round.to_string();
        let mut all: Vec<Vec<u8>> = Vec::new();
        for _ in 0..rng.below(20) {
            append(&mut rng, &scope, &mut all);
        }
        let after = rng.below(all.len() as u64 + 1);
        let mut reader = Reader { last: after };
        let mut state = all[..after as usize].concat();
        let limit = 1 + rng.below(5) as usize;
        loop {
            let page = s.read(&scope, reader.last, limit, ALL).unwrap();
            assert!(page.events.len() <= limit);
            let more = page.more;
            apply(&mut reader, &mut state, page);
            if !more {
                break;
            }
            if rng.below(2) == 0 {
                append(&mut rng, &scope, &mut all);
            }
        }
        assert_eq!(state, all.concat());
        assert_eq!(reader.last, all.len() as u64);
    }
}

#[test]
fn a_catch_up_page_stays_within_its_byte_budget_and_always_carries_one_event() {
    let db = TempDb::new("page-bytes");
    let s = Store::open(db.path()).unwrap();
    for (i, n) in [300usize, 400, 200, 900, 100].into_iter().enumerate() {
        s.append("board", "u", &i.to_string(), &vec![7; n], 0)
            .unwrap();
    }
    let page = |after, bytes| {
        let c = s.read("board", after, ALL, bytes).unwrap();
        let sizes: Vec<usize> = c.events.iter().map(|e| e.payload.len()).collect();
        (sizes, c.more)
    };
    assert_eq!(page(0, 900), (vec![300, 400, 200], true));
    assert_eq!(page(3, 900), (vec![900], true));
    assert_eq!(page(3, 500), (vec![900], true));
    assert_eq!(page(4, 0), (vec![100], false));
    assert_eq!(page(0, ALL), (vec![300, 400, 200, 900, 100], false));
}

#[test]
fn deduplication_survives_compaction_within_the_retry_window() {
    let db = TempDb::new("window");
    let s = Store::open(db.path()).unwrap();
    s.append("board", "u", "a", b"1", 1_000).unwrap();
    s.append("board", "u", "b", b"2", 2_000).unwrap();
    s.compact("board", 2, 1_000, fold).unwrap();
    assert!(s.read("board", 0, ALL, ALL).unwrap().events.is_empty());
    assert_eq!(s.append("board", "u", "a", b"1", 3_000).unwrap(), 1);
    assert_eq!(s.append("board", "u", "b", b"2", 3_000).unwrap(), 2);
    assert!(s.read("board", 2, ALL, ALL).unwrap().events.is_empty());

    s.compact("board", 2, 1_500, fold).unwrap();
    assert_eq!(s.append("board", "u", "b", b"2", 3_000).unwrap(), 2);
    assert_eq!(s.append("board", "u", "a", b"1", 3_000).unwrap(), 3);
}

#[test]
fn reconnect_misses_nothing() {
    let mut rng = Rng(42);
    let db = TempDb::new("reconnect");
    let s = Store::open(db.path()).unwrap();
    for round in 0..200 {
        let scope = round.to_string();
        let mut all: Vec<u8> = Vec::new();
        let away = rng.below(10);
        for i in 0..away {
            all.push(i as u8);
            s.append(&scope, "u", &i.to_string(), &[i as u8], 0)
                .unwrap();
        }
        let mut reader = Reader { last: away };
        let mut state = all.clone();
        let total = away + 1 + rng.below(20);
        let mut live: Vec<Event<Vec<u8>>> = Vec::new();
        let mut pending = Some(s.read(&scope, reader.last, ALL, ALL).unwrap());
        let mut n = away;
        while n < total || !live.is_empty() || pending.is_some() {
            match rng.below(4) {
                0 if n < total => {
                    let seq = s
                        .append(&scope, "u", &n.to_string(), &[n as u8], 0)
                        .unwrap();
                    all.push(n as u8);
                    n += 1;
                    if rng.below(3) != 0 {
                        let e = s.read(&scope, seq - 1, ALL, ALL).unwrap().events.remove(0);
                        live.push(e.clone());
                        if rng.below(4) == 0 {
                            live.push(e);
                        }
                    }
                    if rng.below(8) == 0 {
                        s.compact(&scope, rng.below(n + 1), 0, fold).unwrap();
                    }
                }
                1 if !live.is_empty() => {
                    let e = live.remove(rng.below(live.len() as u64) as usize);
                    match reader.offer(e.seq) {
                        Offer::Apply => state.extend_from_slice(&e.payload),
                        Offer::Ignore => {}
                        Offer::Gap if pending.is_none() => {
                            pending = Some(s.read(&scope, reader.last, ALL, ALL).unwrap())
                        }
                        Offer::Gap => {}
                    }
                }
                2 if pending.is_some() => apply(&mut reader, &mut state, pending.take().unwrap()),
                _ => {}
            }
        }
        let c = s.read(&scope, reader.last, ALL, ALL).unwrap();
        apply(&mut reader, &mut state, c);
        assert_eq!(state, all);
        assert_eq!(reader.last, total);
    }
}

#[test]
fn store_matches_model_under_random_operations() {
    let db = TempDb::new("model");
    let path = db.path();
    let mut rng = Rng(2026);
    let mut store = Store::open(path).unwrap();
    let mut models: HashMap<String, Log<Vec<u8>, Vec<u8>>> = HashMap::new();
    let mut now = 0;
    for _ in 0..3_000 {
        let scope = format!("s{}", rng.below(3));
        let model = models.entry(scope.clone()).or_default();
        now += rng.below(100);
        match rng.below(10) {
            0..=5 => {
                let op = format!("op{}", rng.below(40));
                let user = ["u0", "u1"][rng.below(2) as usize];
                let len = rng.below(4) as usize;
                let p = vec![rng.next() as u8; len];
                assert_eq!(
                    store.append(&scope, user, &op, &p, now).unwrap(),
                    model.append(user, &op, p, now)
                );
            }
            6 | 7 => {
                let (after, limit) = (rng.below(60), 1 + rng.below(8) as usize);
                let bytes = [0, 1, 3, 8, ALL][rng.below(5) as usize];
                assert_eq!(
                    store.read(&scope, after, limit, bytes).unwrap(),
                    model.read(after, limit, bytes, Vec::len)
                );
            }
            8 => {
                let upto = rng.below(60);
                let forget = now.saturating_sub(rng.below(2_000));
                store.compact(&scope, upto, forget, fold).unwrap();
                model.compact(upto, forget, fold);
            }
            _ => {
                drop(store);
                store = Store::open(path).unwrap();
            }
        }
    }
    for (scope, model) in &models {
        assert_eq!(
            &store.read(scope, 0, ALL, ALL).unwrap(),
            &model.read(0, ALL, ALL, Vec::len)
        );
    }
}

#[test]
fn records_and_streams_share_one_file_and_reads_do_not_block_writes() {
    let db = TempDb::new("shared");
    let events = Store::open(db.path()).unwrap();
    let records = Store::open(db.path()).unwrap();
    let reader = rusqlite::Connection::open(db.path()).unwrap();
    reader
        .execute_batch("BEGIN; SELECT count(*) FROM stream_events;")
        .unwrap();
    assert_eq!(events.append("board", "u", "a", b"1", 0).unwrap(), 1);
    let w = query_sync_core::records::Write {
        id: "w".into(),
        changes: vec![("k".into(), Some(b"v".to_vec()))],
    };
    records.write("board", "u", &w, 0, |_, _| Ok(())).unwrap();
    reader.execute_batch("COMMIT").unwrap();
    drop((events, records));

    let records = Store::open(db.path()).unwrap();
    let events = Store::open(db.path()).unwrap();
    assert_eq!(
        payloads(&events.read("board", 0, ALL, ALL).unwrap()),
        vec![b"1".to_vec()]
    );
    let pull = records.pull("board", "u", 0, &["k".into()], &[]).unwrap();
    assert_eq!(
        pull.answers,
        vec![("k".into(), vec![("k".into(), b"v".to_vec())])]
    );
}
