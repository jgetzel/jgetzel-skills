use query_sync_core::{lays, prune, receive, under, Pend};

#[test]
fn acknowledged_write_is_drawn_until_the_answer_includes_it() {
    let queued = vec![Pend { id: 7, sent: false }];
    assert_eq!(lays(&vec![], &vec![], &queued), vec![7]);

    let (pending, applied) = receive(&vec![7], &vec![7], &vec![]);
    assert!(pending.is_empty());
    assert_eq!(applied, vec![7]);
    assert_eq!(lays(&vec![], &applied, &vec![]), vec![7]);
    assert!(lays(&vec![7], &applied, &vec![]).is_empty());
}

#[test]
fn overlays_applied_then_sent_then_unsent_skipping_included_ids() {
    let pending = vec![
        Pend { id: 4, sent: false },
        Pend { id: 5, sent: true },
        Pend { id: 6, sent: false },
    ];
    assert_eq!(lays(&vec![1, 6], &vec![1, 2], &pending), vec![2, 5, 4]);
}

#[test]
fn merging_stored_writes_does_not_requeue_applied_ones() {
    let (pending, applied) = under(&vec![2, 3], &vec![1], &vec![1, 3, 4], &vec![]);
    assert_eq!(pending, vec![2, 3, 4]);
    assert_eq!(applied, vec![1]);
}

#[test]
fn pruning_drops_answers_that_still_need_a_forgotten_write() {
    let applied = (1..=101).collect();
    let (needed, keep) = prune(&applied, &vec![vec![], vec![1]]);
    assert_eq!(needed, (2..=101).collect::<Vec<_>>());
    assert_eq!(keep, vec![false, true]);
}
