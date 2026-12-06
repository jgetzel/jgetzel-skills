mod rng;

use query_sync_core::streams::{Catchup, Event, Log, Offer, Reader};
use rng::Rng;

type L = Log<u32, Vec<u32>>;

const ALL: usize = usize::MAX;

fn fold(prev: Option<Vec<u32>>, events: &[Event<u32>]) -> Vec<u32> {
    let mut s = prev.unwrap_or_default();
    s.extend(events.iter().map(|e| e.payload));
    s
}

fn read(log: &L, after: u64, limit: usize) -> Catchup<u32, Vec<u32>> {
    log.read(after, limit, ALL, |_| 0)
}

fn apply(reader: &mut Reader, state: &mut Vec<u32>, c: Catchup<u32, Vec<u32>>) {
    if let Some(s) = c.snapshot {
        reader.load(s.seq);
        *state = s.state;
    }
    for e in c.events {
        if reader.offer(e.seq) == Offer::Apply {
            state.push(e.payload);
        }
    }
}

#[test]
fn retry_after_lost_ack_does_not_append_twice() {
    let mut log = L::default();
    assert_eq!(log.append("u", "a", 10, 0), 1);
    assert_eq!(log.append("u", "b", 20, 0), 2);
    assert_eq!(log.append("u", "a", 99, 5), 1);
    let c = read(&log, 0, ALL);
    assert_eq!(
        c.events.iter().map(|e| e.payload).collect::<Vec<_>>(),
        vec![10, 20]
    );
    assert_eq!(log.append("u", "c", 30, 0), 3);
}

#[test]
fn another_users_append_with_the_same_op_neither_gets_the_first_seq_nor_blocks_it() {
    let mut log = L::default();
    assert_eq!(log.append("ann", "a", 10, 0), 1);
    assert_eq!(log.append("bob", "a", 20, 0), 2);
    assert_eq!(log.append("ann", "a", 99, 0), 1);
    assert_eq!(log.append("bob", "a", 99, 0), 2);
    let c = read(&log, 0, ALL);
    assert_eq!(
        c.events.iter().map(|e| e.payload).collect::<Vec<_>>(),
        vec![10, 20]
    );
}

#[test]
fn reader_applies_in_order_ignores_old_and_reports_gaps() {
    let mut r = Reader::default();
    assert_eq!(r.offer(1), Offer::Apply);
    assert_eq!(r.offer(1), Offer::Ignore);
    assert_eq!(r.offer(3), Offer::Gap);
    assert_eq!(r.last, 1);
    assert_eq!(r.offer(2), Offer::Apply);
    assert_eq!(r.offer(3), Offer::Apply);
    r.load(10);
    assert_eq!(r.offer(9), Offer::Ignore);
    assert_eq!(r.offer(11), Offer::Apply);
}

fn grow(log: &mut L, rng: &mut Rng, all: &mut Vec<u32>) {
    let p = rng.next() as u32;
    log.append("u", &all.len().to_string(), p, 0);
    all.push(p);
    if rng.below(4) == 0 {
        log.compact(rng.below(all.len() as u64 + 1), 0, fold);
    }
}

#[test]
fn snapshot_plus_paged_tail_yields_the_same_state_as_replay() {
    let mut rng = Rng(7);
    for _ in 0..300 {
        let mut log = L::default();
        let mut all = Vec::new();
        for _ in 0..rng.below(30) {
            grow(&mut log, &mut rng, &mut all);
        }
        let after = rng.below(all.len() as u64 + 1);
        let mut reader = Reader { last: after };
        let mut state = all[..after as usize].to_vec();
        let limit = 1 + rng.below(5) as usize;
        loop {
            let page = read(&log, reader.last, limit);
            assert!(page.events.len() <= limit);
            let more = page.more;
            apply(&mut reader, &mut state, page);
            if !more {
                break;
            }
            if rng.below(2) == 0 {
                grow(&mut log, &mut rng, &mut all);
            }
        }
        assert_eq!(state, all);
        assert_eq!(reader.last, all.len() as u64);
    }
}

#[test]
fn a_page_says_whether_more_events_follow_it() {
    let mut log = L::default();
    for i in 0..3u32 {
        log.append("u", &i.to_string(), i, 0);
    }
    let seqs = |c: &Catchup<u32, Vec<u32>>| c.events.iter().map(|e| e.seq).collect::<Vec<_>>();
    let first = read(&log, 0, 2);
    assert_eq!((seqs(&first), first.more), (vec![1, 2], true));
    let last = read(&log, 2, 2);
    assert_eq!((seqs(&last), last.more), (vec![3], false));
    assert!(!read(&log, 0, 3).more);
    assert!(!read(&log, 3, 2).more);
}

#[test]
fn a_page_ends_at_its_byte_budget_and_always_carries_one_event() {
    let mut log = L::default();
    for (i, w) in [3u32, 4, 2, 9, 1].into_iter().enumerate() {
        log.append("u", &i.to_string(), w, 0);
    }
    let page = |after, bytes| {
        let c = log.read(after, ALL, bytes, |w| *w as usize);
        let weights: Vec<u32> = c.events.iter().map(|e| e.payload).collect();
        (weights, c.more)
    };
    assert_eq!(page(0, 9), (vec![3, 4, 2], true));
    assert_eq!(page(3, 9), (vec![9], true));
    assert_eq!(page(3, 5), (vec![9], true));
    assert_eq!(page(4, 0), (vec![1], false));
    assert_eq!(page(0, ALL), (vec![3, 4, 2, 9, 1], false));
}

#[test]
fn deduplication_survives_compaction_within_the_retry_window() {
    let mut log = L::default();
    log.append("u", "a", 1, 1_000);
    log.append("u", "b", 2, 2_000);
    log.compact(2, 1_000, fold);
    assert!(read(&log, 0, ALL).events.is_empty());
    assert_eq!(log.append("u", "a", 1, 3_000), 1);
    assert_eq!(log.append("u", "b", 2, 3_000), 2);
    assert_eq!(read(&log, 2, ALL).events, vec![]);
    log.compact(2, 1_500, fold);
    assert_eq!(log.append("u", "b", 2, 3_000), 2);
    assert_eq!(log.append("u", "a", 1, 3_000), 3);
}

#[test]
fn deduplication_of_retained_events_ignores_the_window() {
    let mut log = L::default();
    log.append("u", "a", 1, 0);
    log.append("u", "b", 2, 0);
    log.compact(1, u64::MAX, fold);
    assert_eq!(log.append("u", "b", 2, 0), 2);
}

#[test]
fn reconnect_misses_nothing() {
    let mut rng = Rng(42);
    for _ in 0..500 {
        let mut log = L::default();
        let mut all = Vec::new();
        let away = rng.below(10);
        for i in 0..away {
            all.push(i as u32);
            log.append("u", &i.to_string(), i as u32, 0);
        }
        let mut reader = Reader { last: away };
        let mut state = all.clone();
        let total = away + 1 + rng.below(20);
        let mut live: Vec<Event<u32>> = Vec::new();
        let mut pending_read: Option<Catchup<u32, Vec<u32>>> = Some(read(&log, reader.last, ALL));
        let mut n = away;
        while n < total || !live.is_empty() || pending_read.is_some() {
            match rng.below(4) {
                0 if n < total => {
                    let seq = log.append("u", &n.to_string(), n as u32, 0);
                    all.push(n as u32);
                    n += 1;
                    if rng.below(3) != 0 {
                        let e = read(&log, seq - 1, ALL).events.remove(0);
                        live.push(e.clone());
                        if rng.below(4) == 0 {
                            live.push(e);
                        }
                    }
                    if rng.below(8) == 0 {
                        log.compact(rng.below(n + 1), 0, fold);
                    }
                }
                1 if !live.is_empty() => {
                    let e = live.remove(rng.below(live.len() as u64) as usize);
                    match reader.offer(e.seq) {
                        Offer::Apply => state.push(e.payload),
                        Offer::Ignore => {}
                        Offer::Gap => {
                            pending_read = pending_read.or(Some(read(&log, reader.last, ALL)))
                        }
                    }
                }
                2 if pending_read.is_some() => {
                    apply(&mut reader, &mut state, pending_read.take().unwrap())
                }
                3 if n == total && live.is_empty() => {
                    pending_read = Some(read(&log, reader.last, ALL))
                }
                _ => {}
            }
        }
        let c = read(&log, reader.last, ALL);
        apply(&mut reader, &mut state, c);
        assert_eq!(state, all);
        assert_eq!(reader.last, total);
    }
}
