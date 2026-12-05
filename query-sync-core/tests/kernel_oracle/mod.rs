#![allow(clippy::ptr_arg, dead_code)]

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

pub fn push_all(out: Vec<u32>, v: &Vec<u32>) -> Vec<u32> {
    let mut out = out;
    let mut i: usize = 0;
    while i < v.len() {
        out.push(v[i]);
        i += 1;
    }
    out
}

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

pub fn receive(done: &Vec<u32>, pending: &Vec<u32>, applied: &Vec<u32>) -> (Vec<u32>, Vec<u32>) {
    let took = within(pending, done);
    (
        without(pending, done),
        push_all(push_all(Vec::new(), applied), &took),
    )
}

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

pub fn prune(applied: &Vec<u32>, incs: &Vec<Vec<u32>>) -> (Vec<u32>, Vec<bool>) {
    let mut needed: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < applied.len() {
        if lacked(incs, applied[i]) {
            needed.push(applied[i]);
        }
        i += 1;
    }
    let old: usize = if needed.len() > 100 {
        needed.len() - 100
    } else {
        0
    };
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

pub fn under(mp: &Vec<u32>, ma: &Vec<u32>, lp: &Vec<u32>, la: &Vec<u32>) -> (Vec<u32>, Vec<u32>) {
    let new_a = without(ma, la);
    let done = push_all(push_all(Vec::new(), la), &new_a);
    let new_p = without(&without(mp, lp), &done);
    (merge(&without(lp, &done), &new_p), done)
}

pub fn leaving(
    wp: &Vec<u32>,
    wa: &Vec<u32>,
    lp: &Vec<u32>,
    la: &Vec<u32>,
    refused: bool,
) -> Vec<u32> {
    let took = if refused { Vec::new() } else { without(wp, lp) };
    without(&push_all(push_all(Vec::new(), wa), &took), la)
}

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

pub fn newer(a: Option<i32>, o: Option<i32>) -> bool {
    match o {
        None => false,
        Some(y) => match a {
            None => true,
            Some(x) => y > x,
        },
    }
}
