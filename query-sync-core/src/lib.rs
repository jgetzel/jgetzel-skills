pub mod records;
pub mod rooms;
pub mod streams;

#[derive(Clone, Copy)]
pub struct Pend {
    pub id: u32,
    pub sent: bool,
}

pub fn has(v: &[u32], x: u32) -> bool {
    v.contains(&x)
}

pub fn push_all(mut out: Vec<u32>, v: &[u32]) -> Vec<u32> {
    out.extend_from_slice(v);
    out
}

pub fn without(v: &[u32], ex: &[u32]) -> Vec<u32> {
    v.iter().copied().filter(|&x| !has(ex, x)).collect()
}

pub fn within(v: &[u32], inc: &[u32]) -> Vec<u32> {
    v.iter().copied().filter(|&x| has(inc, x)).collect()
}

pub fn receive(done: &[u32], pending: &[u32], applied: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let took = within(pending, done);
    (
        without(pending, done),
        push_all(push_all(Vec::new(), applied), &took),
    )
}

pub fn lacked(incs: &[Vec<u32>], x: u32) -> bool {
    incs.iter().any(|inc| !has(inc, x))
}

pub fn has_first(inc: &[u32], v: &[u32], n: usize) -> bool {
    v.iter().take(n).all(|&x| has(inc, x))
}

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

pub fn under(mp: &[u32], ma: &[u32], lp: &[u32], la: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let new_a = without(ma, la);
    let done = push_all(push_all(Vec::new(), la), &new_a);
    let new_p = without(&without(mp, lp), &done);
    (merge(&without(lp, &done), &new_p), done)
}

pub fn leaving(wp: &[u32], wa: &[u32], lp: &[u32], la: &[u32], refused: bool) -> Vec<u32> {
    let took = if refused { Vec::new() } else { without(wp, lp) };
    without(&push_all(push_all(Vec::new(), wa), &took), la)
}

pub fn answered(applied: &[u32], pending: &[Pend]) -> Vec<u32> {
    let sent = pending.iter().filter(|p| p.sent).map(|p| p.id);
    applied.iter().copied().chain(sent).collect()
}

pub fn lays(inc: &[u32], applied: &[u32], pending: &[Pend]) -> Vec<u32> {
    let sent = pending.iter().filter(|p| p.sent).map(|p| p.id);
    let unsent = pending.iter().filter(|p| !p.sent).map(|p| p.id);
    let laid: Vec<u32> = applied.iter().copied().chain(sent).chain(unsent).collect();
    without(&laid, inc)
}

pub fn cursor_of(stored: i32, had: Option<i32>) -> i32 {
    had.map_or(stored, |h| h.min(stored))
}

pub fn newer(a: Option<i32>, o: Option<i32>) -> bool {
    match (a, o) {
        (_, None) => false,
        (None, Some(_)) => true,
        (Some(x), Some(y)) => y > x,
    }
}
