//! Pure reconciliation for query sync. Map write IDs to `u32` values that
//! preserve the caller's write-ID order. This crate chooses which writes to
//! overlay and in which order; the caller owns query answers and patches.

pub mod records;
pub mod room;
pub mod stream;

/// A pending write: its id, and whether the server's said yes to it.
#[derive(Clone, Copy)]
pub struct Pend {
    pub id: u32,
    pub sent: bool,
}

pub fn has(v: &[u32], x: u32) -> bool {
    v.contains(&x)
}

/// out, then each of v.
pub fn push_all(mut out: Vec<u32>, v: &[u32]) -> Vec<u32> {
    out.extend_from_slice(v);
    out
}

/// Each of v not in ex, in order.
pub fn without(v: &[u32], ex: &[u32]) -> Vec<u32> {
    v.iter().copied().filter(|&x| !has(ex, x)).collect()
}

/// Each of v in inc, in order.
pub fn within(v: &[u32], inc: &[u32]) -> Vec<u32> {
    v.iter().copied().filter(|&x| has(inc, x)).collect()
}

/// Sync.receive: the writes a pull says done leave pending for applied.
pub fn receive(done: &[u32], pending: &[u32], applied: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let took = within(pending, done);
    (
        without(pending, done),
        push_all(push_all(Vec::new(), applied), &took),
    )
}

/// Whether some kept answer (each, the writes it included) lacks x.
pub fn lacked(incs: &[Vec<u32>], x: u32) -> bool {
    incs.iter().any(|inc| !has(inc, x))
}

/// Whether inc has each of the first n of v.
pub fn has_first(inc: &[u32], v: &[u32], n: usize) -> bool {
    v.iter().take(n).all(|&x| has(inc, x))
}

/// Sync.prune: the applied writes some kept answer lacks, the newest 100;
/// and, for each kept answer, whether it stays: it has every older one.
pub fn prune(applied: &[u32], incs: &[Vec<u32>]) -> (Vec<u32>, Vec<bool>) {
    let needed: Vec<u32> = applied
        .iter()
        .copied()
        .filter(|&x| lacked(incs, x))
        .collect();
    let old = needed.len().saturating_sub(100);
    let keep = incs
        .iter()
        .map(|inc| has_first(inc, &needed, old))
        .collect();
    (needed[old..].to_vec(), keep)
}

/// Two lists of ids, each in order, as one: a merge, not a sort, so each
/// keeps its own order (ids stored before they were made in order).
pub fn merge(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        if j >= b.len() || (i < a.len() && a[i] < b[j]) {
            out.push(a[i]);
            i += 1;
        } else {
            out.push(b[j]);
            j += 1;
        }
    }
    out
}

/// Sync.under: a tab's pending and applied (lp, la) under what's stored
/// (mp, ma): every write in either, and one applied in either isn't pending.
pub fn under(mp: &[u32], ma: &[u32], lp: &[u32], la: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let new_a = without(ma, la);
    let done = push_all(push_all(Vec::new(), la), &new_a);
    let new_p = without(&without(mp, lp), &done);
    (merge(&without(lp, &done), &new_p), done)
}

/// Sync.leaving: the writes a change lets go of, applied ones it drops, and,
/// unless it refused one (refused: false), pending ones it drops.
pub fn leaving(wp: &[u32], wa: &[u32], lp: &[u32], la: &[u32], refused: bool) -> Vec<u32> {
    let took = if refused { Vec::new() } else { without(wp, lp) };
    without(&push_all(push_all(Vec::new(), wa), &took), la)
}

/// Sync.answered: the writes an answer from now has, applied or sent.
pub fn answered(applied: &[u32], pending: &[Pend]) -> Vec<u32> {
    let sent = pending.iter().filter(|p| p.sent).map(|p| p.id);
    applied.iter().copied().chain(sent).collect()
}

/// What a screen's patch lays over a kept answer, in the order the server
/// applies them: applied, sent, then the rest, each it didn't include.
pub fn lays(inc: &[u32], applied: &[u32], pending: &[Pend]) -> Vec<u32> {
    let sent = pending.iter().filter(|p| p.sent).map(|p| p.id);
    let unsent = pending.iter().filter(|p| !p.sent).map(|p| p.id);
    let laid: Vec<u32> = applied.iter().copied().chain(sent).chain(unsent).collect();
    without(&laid, inc)
}

/// A tab keeps its own cursor over another tab's later one.
pub fn cursor_of(stored: i32, had: Option<i32>) -> i32 {
    had.map_or(stored, |h| h.min(stored))
}

/// Prefer a stored answer only if it was kept at a later cursor.
/// An answer without a cursor is earliest.
pub fn newer(a: Option<i32>, o: Option<i32>) -> bool {
    match (a, o) {
        (_, None) => false,
        (None, Some(_)) => true,
        (Some(x), Some(y)) => y > x,
    }
}
