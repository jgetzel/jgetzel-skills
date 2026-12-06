mod kernel_oracle;
mod rng;

use kernel_oracle as old;
use query_sync_core as new;

use rng::Rng;

impl Rng {
    fn ids(&mut self, max_len: u64, range: u64) -> Vec<u32> {
        (0..self.below(max_len + 1))
            .map(|_| self.below(range) as u32)
            .collect()
    }
    fn pends(&mut self, max_len: u64, range: u64) -> Vec<(u32, bool)> {
        (0..self.below(max_len + 1))
            .map(|_| (self.below(range) as u32, self.below(2) == 0))
            .collect()
    }
    fn cursor(&mut self) -> Option<i32> {
        if self.below(4) == 0 {
            None
        } else {
            Some(self.below(7) as i32 - 3)
        }
    }
}

const CASES: usize = 4000;

fn both(pends: &[(u32, bool)]) -> (Vec<old::Pend>, Vec<new::Pend>) {
    (
        pends
            .iter()
            .map(|&(id, sent)| old::Pend { id, sent })
            .collect(),
        pends
            .iter()
            .map(|&(id, sent)| new::Pend { id, sent })
            .collect(),
    )
}

#[test]
fn sync_functions_match_the_oracle() {
    let mut r = Rng(0xdeadbeefcafef00d);
    for _ in 0..CASES {
        let (a, b, c, d) = (r.ids(10, 9), r.ids(10, 9), r.ids(10, 9), r.ids(10, 9));
        assert_eq!(
            old::receive(&a, &b, &c),
            new::receive(&a, &b, &c),
            "receive {a:?} {b:?} {c:?}"
        );
        assert_eq!(
            old::under(&a, &b, &c, &d),
            new::under(&a, &b, &c, &d),
            "under {a:?} {b:?} {c:?} {d:?}"
        );
        for refused in [false, true] {
            assert_eq!(
                old::leaving(&a, &b, &c, &d, refused),
                new::leaving(&a, &b, &c, &d, refused),
                "leaving {a:?} {b:?} {c:?} {d:?} {refused}"
            );
        }
        let ps = r.pends(10, 9);
        let (po, pn) = both(&ps);
        assert_eq!(
            old::answered(&a, &po),
            new::answered(&a, &pn),
            "answered {a:?} {ps:?}"
        );
        assert_eq!(
            old::lays(&b, &a, &po),
            new::lays(&b, &a, &pn),
            "lays {b:?} {a:?} {ps:?}"
        );
    }
}

#[test]
fn prune_matches_the_oracle_including_past_the_limit() {
    let mut r = Rng(0x0123456789abcdef);
    for case in 0..CASES {
        let (len, range) = if case % 5 == 0 { (400, 300) } else { (12, 8) };
        let applied = r.ids(len, range);
        let incs: Vec<Vec<u32>> = (0..r.below(5)).map(|_| r.ids(len, range)).collect();
        assert_eq!(
            old::prune(&applied, &incs),
            new::prune(&applied, &incs),
            "prune {applied:?} {incs:?}"
        );
    }
    let applied: Vec<u32> = (0..250).collect();
    let (newest, _) = new::prune(&applied, &[vec![]]);
    assert_eq!(newest, (150..250).collect::<Vec<u32>>());
}

#[test]
fn cursor_functions_match_the_oracle() {
    let mut r = Rng(0xfeedface12345678);
    for _ in 0..CASES {
        let (stored, had) = (r.below(7) as i32 - 3, r.cursor());
        assert_eq!(
            old::cursor_of(stored, had),
            new::cursor_of(stored, had),
            "cursor_of {stored} {had:?}"
        );
        let (a, o) = (r.cursor(), r.cursor());
        assert_eq!(old::newer(a, o), new::newer(a, o), "newer {a:?} {o:?}");
    }
}
