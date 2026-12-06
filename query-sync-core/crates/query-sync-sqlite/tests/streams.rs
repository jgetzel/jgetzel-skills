mod common;

use std::collections::HashMap;

use common::{Rng, TempDb};
use query_sync_core::streams::{Catchup, Event, Log};
use query_sync_sqlite::Store;

const ALL: usize = usize::MAX;

fn fold(prev: Option<Vec<u8>>, events: &[Event<Vec<u8>>]) -> Vec<u8> {
    let mut s = prev.unwrap_or_default();
    for e in events {
        s.extend_from_slice(&e.payload);
    }
    s
}

fn payloads(c: &Catchup<Vec<u8>, Vec<u8>>) -> Vec<Vec<u8>> {
    c.events.iter().map(|e| e.payload.clone()).collect()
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
fn deduplication_survives_compaction_within_the_retry_window() {
    let db = TempDb::new("window");
    let s = Store::open(db.path()).unwrap();
    s.append("board", "u", "a", b"1", 1_000).unwrap();
    s.append("board", "u", "b", b"2", 2_000).unwrap();
    s.compact("board", 2, 1_000, fold).unwrap();
    assert!(s.read("board", 0, ALL).unwrap().events.is_empty());
    assert_eq!(s.append("board", "u", "a", b"1", 3_000).unwrap(), 1);
    assert_eq!(s.append("board", "u", "b", b"2", 3_000).unwrap(), 2);
    assert!(s.read("board", 2, ALL).unwrap().events.is_empty());

    s.compact("board", 2, 1_500, fold).unwrap();
    assert_eq!(s.append("board", "u", "b", b"2", 3_000).unwrap(), 2);
    assert_eq!(s.append("board", "u", "a", b"1", 3_000).unwrap(), 3);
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
                let p = vec![rng.next() as u8];
                assert_eq!(
                    store.append(&scope, user, &op, &p, now).unwrap(),
                    model.append(user, &op, p, now)
                );
            }
            6 | 7 => {
                let (after, limit) = (rng.below(60), 1 + rng.below(8) as usize);
                assert_eq!(
                    store.read(&scope, after, limit).unwrap(),
                    model.read(after, limit)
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
        assert_eq!(&store.read(scope, 0, ALL).unwrap(), &model.read(0, ALL));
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
        payloads(&events.read("board", 0, ALL).unwrap()),
        vec![b"1".to_vec()]
    );
    let pull = records.pull("board", "u", 0, &["k".into()], &[]).unwrap();
    assert_eq!(
        pull.answers,
        vec![("k".into(), vec![("k".into(), b"v".to_vec())])]
    );
}
