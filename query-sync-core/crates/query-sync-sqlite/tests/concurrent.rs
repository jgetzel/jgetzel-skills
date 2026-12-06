mod common;
#[path = "../../../tests/writes/mod.rs"]
mod writes;

use common::{Rng, TempDb};
use query_sync_core::records::{Outcome, Pull, Write};
use query_sync_core::streams::Catchup;
use query_sync_sqlite::Store;
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::time::Duration;
use writes::accept;

const SCOPES: [&str; 3] = ["s0", "s1", "s2"];
const WRITERS: usize = 4;
const STEPS: usize = 150;

fn put(id: &str) -> Write {
    Write {
        id: id.into(),
        changes: vec![(format!("w/{id}"), Some(id.as_bytes().to_vec()))],
    }
}

fn cursor(o: Outcome) -> u64 {
    match o {
        Outcome::Applied { cursor } => cursor,
        o => panic!("{o:?}"),
    }
}

struct Done<'a>(&'a AtomicUsize);

impl Drop for Done<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

struct Written {
    records: Vec<(usize, String, u64)>,
    events: Vec<(usize, String, u64)>,
}

fn writer(store: &Store, t: usize) -> Written {
    let mut w = Written {
        records: Vec::new(),
        events: Vec::new(),
    };
    for i in 0..STEPS {
        let id = format!("{t}-{i}");
        let rs = i % SCOPES.len();
        let c = cursor(store.write(SCOPES[rs], "u", &put(&id), 0, accept).unwrap());
        let es = (i + 1) % SCOPES.len();
        let seq = store
            .append(SCOPES[es], "u", &id, id.as_bytes(), 0)
            .unwrap();
        if i % 10 == 9 {
            let (_, old, oc) = &w.records[i - 3];
            let again = store.write(SCOPES[rs], "u", &put(old), 0, accept).unwrap();
            assert_eq!(
                again,
                Outcome::Applied { cursor: *oc },
                "a retried write gets its first outcome"
            );
            let (_, old, os) = &w.events[i - 3];
            assert_eq!(
                store.append(SCOPES[es], "u", old, b"retry", 0).unwrap(),
                *os,
                "a retried append gets its first seq"
            );
        }
        w.records.push((rs, id.clone(), c));
        w.events.push((es, id, seq));
    }
    w
}

type Seen = (
    Vec<(usize, Vec<String>, Pull)>,
    Vec<(usize, Catchup<Vec<u8>, Vec<u8>>)>,
);

fn reader(store: &Store, seed: u64, done: &AtomicUsize) -> Seen {
    let mut rng = Rng(seed);
    let (mut pulls, mut reads) = (Vec::new(), Vec::new());
    while done.load(Ordering::SeqCst) < WRITERS {
        let s = rng.below(SCOPES.len() as u64) as usize;
        if rng.below(2) == 0 {
            let pending: Vec<String> = (0..3)
                .map(|_| {
                    let t = rng.below(WRITERS as u64);
                    let i = rng.below((STEPS / SCOPES.len()) as u64) as usize * SCOPES.len() + s;
                    format!("{t}-{i}")
                })
                .collect();
            let p = store
                .pull(SCOPES[s], "u", 0, &["w/".into()], &pending)
                .unwrap();
            pulls.push((s, pending, p));
        } else {
            reads.push((s, store.read(SCOPES[s], 0, usize::MAX, usize::MAX).unwrap()));
        }
    }
    (pulls, reads)
}

fn dense(mut v: Vec<u64>) {
    v.sort();
    assert_eq!(v, (1..=v.len() as u64).collect::<Vec<_>>());
}

#[test]
fn concurrent_writes_appends_pulls_and_reads_lose_nothing_and_every_pull_is_one_snapshot() {
    let db = TempDb::new("concurrent-all");
    let store = Store::open(db.path()).unwrap();
    let done = AtomicUsize::new(0);
    let (written, seen): (Vec<Written>, Vec<Seen>) = std::thread::scope(|sc| {
        let readers: Vec<_> = (0..3)
            .map(|r| {
                let (store, done) = (&store, &done);
                sc.spawn(move || reader(store, 11 + r, done))
            })
            .collect();
        let writers: Vec<_> = (0..WRITERS)
            .map(|t| {
                let (store, done) = (&store, &done);
                sc.spawn(move || {
                    let _done = Done(done);
                    writer(store, t)
                })
            })
            .collect();
        (
            writers.into_iter().map(|h| h.join().unwrap()).collect(),
            readers.into_iter().map(|h| h.join().unwrap()).collect(),
        )
    });

    let mut cursors: HashMap<(usize, &str), u64> = HashMap::new();
    let mut seqs: HashMap<(usize, u64), &str> = HashMap::new();
    for w in &written {
        for s in 0..SCOPES.len() {
            let mine: Vec<u64> = w.records.iter().filter(|r| r.0 == s).map(|r| r.2).collect();
            assert!(mine.windows(2).all(|p| p[0] < p[1]));
            let mine: Vec<u64> = w.events.iter().filter(|e| e.0 == s).map(|e| e.2).collect();
            assert!(mine.windows(2).all(|p| p[0] < p[1]));
        }
        for (s, id, c) in &w.records {
            cursors.insert((*s, id), *c);
        }
        for (s, id, q) in &w.events {
            seqs.insert((*s, *q), id);
        }
    }
    for (s, scope) in SCOPES.iter().enumerate() {
        dense(
            cursors
                .iter()
                .filter(|(k, _)| k.0 == s)
                .map(|(_, c)| *c)
                .collect(),
        );
        dense(seqs.keys().filter(|k| k.0 == s).map(|k| k.1).collect());
        for ((_, id), _) in cursors.iter().filter(|(k, _)| k.0 == s) {
            let got = store.get(scope, &format!("w/{id}")).unwrap();
            assert_eq!(got.as_deref(), Some(id.as_bytes()));
        }
    }

    let (mut npulls, mut nreads) = (0, 0);
    for (pulls, reads) in &seen {
        for (s, pending, p) in pulls {
            npulls += 1;
            let mut want: Vec<(String, Vec<u8>)> = cursors
                .iter()
                .filter(|((cs, _), c)| cs == s && **c <= p.cursor)
                .map(|((_, id), _)| (format!("w/{id}"), id.as_bytes().to_vec()))
                .collect();
            want.sort();
            assert_eq!(p.answers, vec![("w/".to_string(), want)]);
            let acks: Vec<(String, Outcome)> = pending
                .iter()
                .filter_map(|id| {
                    let c = cursors[&(*s, id.as_str())];
                    (c <= p.cursor).then(|| (id.clone(), Outcome::Applied { cursor: c }))
                })
                .collect();
            assert_eq!(p.acks, acks);
        }
        for (s, c) in reads {
            nreads += 1;
            assert!(c.snapshot.is_none());
            for (n, e) in c.events.iter().enumerate() {
                assert_eq!(e.seq, n as u64 + 1);
                assert_eq!(seqs[&(*s, e.seq)], e.op);
                assert_eq!(e.payload, e.op.as_bytes());
            }
        }
    }
    assert!(npulls > 0 && nreads > 0);
}

#[test]
fn a_read_does_not_wait_for_an_open_write() {
    let db = TempDb::new("concurrent-open-write");
    let store = Arc::new(Store::open(db.path()).unwrap());
    store.write("s", "u", &put("a"), 0, accept).unwrap();
    let outcome = store
        .write("s", "u", &put("b"), 0, |_, _| {
            let (tx, rx) = mpsc::channel();
            let s = store.clone();
            std::thread::spawn(move || tx.send(s.pull("s", "u", 0, &["w/".into()], &[]).unwrap()));
            let p = rx
                .recv_timeout(Duration::from_secs(5))
                .expect("the read waited for the write");
            assert_eq!(p.cursor, 1);
            assert_eq!(p.answers[0].1.len(), 1);
            Ok(())
        })
        .unwrap();
    assert_eq!(outcome, Outcome::Applied { cursor: 2 });
}
