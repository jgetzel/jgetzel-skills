mod common;

use std::collections::HashMap;

use common::{Rng, TempDb};
use query_sync_core::stream::{Catchup, Event, Log, Offer, Reader};
use query_sync_sqlite::stream::Store;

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
    let mut s = Store::open(db.path()).unwrap();
    assert_eq!(s.append("board", "a", b"x", 0).unwrap(), 1);
    assert_eq!(s.append("board", "b", b"y", 0).unwrap(), 2);
    assert_eq!(s.append("board", "a", b"other", 9).unwrap(), 1);
    assert_eq!(
        payloads(&s.read("board", 0).unwrap()),
        vec![b"x".to_vec(), b"y".to_vec()]
    );
}

#[test]
fn restart_preserves_acknowledged_events() {
    let db = TempDb::new("restart");
    let path = db.path();
    let mut s = Store::open(path).unwrap();
    for i in 0..5u8 {
        s.append("board", &i.to_string(), &[i], 1_000).unwrap();
    }
    s.compact("board", 2, 0, fold).unwrap();
    let before = s.read("board", 0).unwrap();
    drop(s);

    let mut s = Store::open(path).unwrap();
    assert_eq!(s.read("board", 0).unwrap(), before);
    assert_eq!(s.append("board", "1", &[1], 2_000).unwrap(), 2);
    assert_eq!(s.append("board", "new", &[9], 2_000).unwrap(), 6);
}

#[test]
fn two_scopes_sequence_independently() {
    let db = TempDb::new("scopes");
    let mut s = Store::open(db.path()).unwrap();
    assert_eq!(s.append("a", "op", b"1", 0).unwrap(), 1);
    assert_eq!(s.append("b", "op", b"2", 0).unwrap(), 1);
    assert_eq!(s.append("a", "op2", b"3", 0).unwrap(), 2);
    s.compact("a", 2, u64::MAX, fold).unwrap();
    assert_eq!(payloads(&s.read("b", 0).unwrap()), vec![b"2".to_vec()]);
    assert!(s.read("b", 0).unwrap().snapshot.is_none());
    assert_eq!(s.append("b", "op2", b"4", 0).unwrap(), 2);
    assert_eq!(s.append("b", "op", b"2", 0).unwrap(), 1);
    assert_eq!(
        s.read("a", 0).unwrap().snapshot.unwrap().state,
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
                let mut s = Store::open(&path).unwrap();
                (0..25)
                    .map(|i| s.append("board", &format!("{t}-{i}"), &[t], 0).unwrap())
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
fn snapshot_plus_tail_yields_the_same_state_as_replay() {
    let mut rng = Rng(7);
    let db = TempDb::new("snapshot");
    let mut s = Store::open(db.path()).unwrap();
    for round in 0..50 {
        let scope = round.to_string();
        let mut all: Vec<Vec<u8>> = Vec::new();
        for i in 0..rng.below(20) {
            let p = vec![rng.next() as u8];
            s.append(&scope, &i.to_string(), &p, 0).unwrap();
            all.push(p);
            if rng.below(4) == 0 {
                s.compact(&scope, rng.below(i + 2), 0, fold).unwrap();
            }
        }
        let after = rng.below(all.len() as u64 + 1);
        let mut reader = Reader { last: after };
        let mut state = all[..after as usize].concat();
        apply(&mut reader, &mut state, s.read(&scope, after).unwrap());
        assert_eq!(state, all.concat());
        assert_eq!(reader.last, all.len() as u64);
    }
}

#[test]
fn deduplication_survives_compaction_within_the_retry_window() {
    let db = TempDb::new("window");
    let mut s = Store::open(db.path()).unwrap();
    s.append("board", "a", b"1", 1_000).unwrap();
    s.append("board", "b", b"2", 2_000).unwrap();
    s.compact("board", 2, 1_000, fold).unwrap();
    assert!(s.read("board", 0).unwrap().events.is_empty());
    assert_eq!(s.append("board", "a", b"1", 3_000).unwrap(), 1);
    assert_eq!(s.append("board", "b", b"2", 3_000).unwrap(), 2);
    assert!(s.read("board", 2).unwrap().events.is_empty());

    s.compact("board", 2, 1_500, fold).unwrap();
    assert_eq!(s.append("board", "b", b"2", 3_000).unwrap(), 2);
    assert_eq!(s.append("board", "a", b"1", 3_000).unwrap(), 3);
}

#[test]
fn reconnect_misses_nothing() {
    let mut rng = Rng(42);
    let db = TempDb::new("reconnect");
    let mut s = Store::open(db.path()).unwrap();
    for round in 0..200 {
        let scope = round.to_string();
        let mut all: Vec<u8> = Vec::new();
        let away = rng.below(10);
        for i in 0..away {
            all.push(i as u8);
            s.append(&scope, &i.to_string(), &[i as u8], 0).unwrap();
        }
        let mut reader = Reader { last: away };
        let mut state = all.clone();
        let total = away + 1 + rng.below(20);
        let mut live: Vec<Event<Vec<u8>>> = Vec::new();
        let mut pending = Some(s.read(&scope, reader.last).unwrap());
        let mut n = away;
        while n < total || !live.is_empty() || pending.is_some() {
            match rng.below(4) {
                0 if n < total => {
                    let seq = s.append(&scope, &n.to_string(), &[n as u8], 0).unwrap();
                    all.push(n as u8);
                    n += 1;
                    if rng.below(3) != 0 {
                        let e = s.read(&scope, seq - 1).unwrap().events.remove(0);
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
                            pending = Some(s.read(&scope, reader.last).unwrap())
                        }
                        Offer::Gap => {}
                    }
                }
                2 if pending.is_some() => apply(&mut reader, &mut state, pending.take().unwrap()),
                _ => {}
            }
        }
        let c = s.read(&scope, reader.last).unwrap();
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
                let p = vec![rng.next() as u8];
                assert_eq!(
                    store.append(&scope, &op, &p, now).unwrap(),
                    model.append(&op, p, now)
                );
            }
            6 | 7 => {
                let after = rng.below(60);
                assert_eq!(store.read(&scope, after).unwrap(), model.read(after));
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
        assert_eq!(&store.read(scope, 0).unwrap(), &model.read(0));
    }
}

#[test]
fn records_and_streams_share_one_file_and_reads_do_not_block_writes() {
    let db = TempDb::new("shared");
    let mut events = Store::open(db.path()).unwrap();
    let mut records = query_sync_sqlite::records::Store::open(db.path()).unwrap();
    let reader = rusqlite::Connection::open(db.path()).unwrap();
    reader
        .execute_batch("BEGIN; SELECT count(*) FROM stream_events;")
        .unwrap();
    assert_eq!(events.append("board", "a", b"1", 0).unwrap(), 1);
    let w = query_sync_core::records::Write {
        id: "w".into(),
        changes: vec![("k".into(), Some(b"v".to_vec()))],
    };
    records.write("board", &w, |_, _| Ok(())).unwrap();
    reader.execute_batch("COMMIT").unwrap();
    drop((events, records));

    let mut records = query_sync_sqlite::records::Store::open(db.path()).unwrap();
    let events = Store::open(db.path()).unwrap();
    assert_eq!(
        payloads(&events.read("board", 0).unwrap()),
        vec![b"1".to_vec()]
    );
    let pull = records.pull("board", 0, &["k".into()], &[]).unwrap();
    assert_eq!(
        pull.answers,
        vec![("k".into(), vec![("k".into(), b"v".to_vec())])]
    );
}
