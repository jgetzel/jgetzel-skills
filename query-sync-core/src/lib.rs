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

pub fn has(v: &Vec<u32>, x: u32) -> bool {
    let mut i: usize = 0;
    while i < v.len() {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

/// out, then each of v.
pub fn push_all(out: Vec<u32>, v: &Vec<u32>) -> Vec<u32> {
    let mut out = out;
    let mut i: usize = 0;
    while i < v.len() {
        out.push(v[i]);
        i += 1;
    }
    out
}

/// Each of v not in ex, in order.
pub fn without(v: &Vec<u32>, ex: &Vec<u32>) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < v.len() {
        if !has(ex, v[i]) {
            out.push(v[i]);
        }
        i += 1;
    }
    out
}

/// Each of v in inc, in order.
pub fn within(v: &Vec<u32>, inc: &Vec<u32>) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < v.len() {
        if has(inc, v[i]) {
            out.push(v[i]);
        }
        i += 1;
    }
    out
}

/// Sync.receive: the writes a pull says done leave pending for applied.
pub fn receive(done: &Vec<u32>, pending: &Vec<u32>, applied: &Vec<u32>) -> (Vec<u32>, Vec<u32>) {
    let took = within(pending, done);
    (without(pending, done), push_all(push_all(Vec::new(), applied), &took))
}

/// Whether some kept answer (each, the writes it included) lacks x.
pub fn lacked(incs: &Vec<Vec<u32>>, x: u32) -> bool {
    let mut j: usize = 0;
    while j < incs.len() {
        if !has(&incs[j], x) {
            return true;
        }
        j += 1;
    }
    false
}

/// Whether inc has each of the first n of v.
pub fn has_first(inc: &Vec<u32>, v: &Vec<u32>, n: usize) -> bool {
    let mut i: usize = 0;
    while i < n && i < v.len() {
        if !has(inc, v[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Sync.prune: the applied writes some kept answer lacks, the newest 100;
/// and, for each kept answer, whether it stays: it has every older one.
pub fn prune(applied: &Vec<u32>, incs: &Vec<Vec<u32>>) -> (Vec<u32>, Vec<bool>) {
    let mut needed: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < applied.len() {
        if lacked(incs, applied[i]) {
            needed.push(applied[i]);
        }
        i += 1;
    }
    let old: usize = if needed.len() > 100 { needed.len() - 100 } else { 0 };
    let mut newest: Vec<u32> = Vec::new();
    let mut k: usize = old;
    while k < needed.len() {
        newest.push(needed[k]);
        k += 1;
    }
    let mut keep: Vec<bool> = Vec::new();
    let mut j: usize = 0;
    while j < incs.len() {
        keep.push(has_first(&incs[j], &needed, old));
        j += 1;
    }
    (newest, keep)
}

/// Two lists of ids, each in order, as one: a merge, not a sort, so each
/// keeps its own order (ids stored before they were made in order).
pub fn merge(a: &Vec<u32>, b: &Vec<u32>) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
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
pub fn under(mp: &Vec<u32>, ma: &Vec<u32>, lp: &Vec<u32>, la: &Vec<u32>) -> (Vec<u32>, Vec<u32>) {
    let new_a = without(ma, la);
    let done = push_all(push_all(Vec::new(), la), &new_a);
    let new_p = without(&without(mp, lp), &done);
    (merge(&without(lp, &done), &new_p), done)
}

/// Sync.leaving: the writes a change lets go of, applied ones it drops, and,
/// unless it refused one (refused: false), pending ones it drops.
pub fn leaving(wp: &Vec<u32>, wa: &Vec<u32>, lp: &Vec<u32>, la: &Vec<u32>, refused: bool) -> Vec<u32> {
    let took = if refused { Vec::new() } else { without(wp, lp) };
    without(&push_all(push_all(Vec::new(), wa), &took), la)
}

/// Sync.answered: the writes an answer from now has, applied or sent.
pub fn answered(applied: &Vec<u32>, pending: &Vec<Pend>) -> Vec<u32> {
    let mut out = push_all(Vec::new(), applied);
    let mut i: usize = 0;
    while i < pending.len() {
        if pending[i].sent {
            out.push(pending[i].id);
        }
        i += 1;
    }
    out
}

/// What a screen's patch lays over a kept answer, in the order the server
/// applies them: applied, sent, then the rest, each it didn't include.
pub fn lays(inc: &Vec<u32>, applied: &Vec<u32>, pending: &Vec<Pend>) -> Vec<u32> {
    let mut laid = push_all(Vec::new(), applied);
    let mut unsent: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < pending.len() {
        if pending[i].sent {
            laid.push(pending[i].id);
        } else {
            unsent.push(pending[i].id);
        }
        i += 1;
    }
    without(&push_all(laid, &unsent), inc)
}

/// A tab keeps its own cursor over another tab's later one.
pub fn cursor_of(stored: i32, had: Option<i32>) -> i32 {
    match had {
        None => stored,
        Some(h) => {
            if h < stored {
                h
            } else {
                stored
            }
        }
    }
}

/// Prefer a stored answer only if it was kept at a later cursor.
/// An answer without a cursor is earliest.
pub fn newer(a: Option<i32>, o: Option<i32>) -> bool {
    match o {
        None => false,
        Some(y) => match a {
            None => true,
            Some(x) => y > x,
        },
    }
}
