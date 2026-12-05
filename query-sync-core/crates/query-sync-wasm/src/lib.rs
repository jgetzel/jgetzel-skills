//! C ABI over the kernel. Every list argument travels in one `u32` buffer as
//! `[len, items...]`, a `Pend` list as `[len, id, sent, ...]`, a list of lists
//! as `[count, list...]`. A result is a buffer `[words, ...]` of the same
//! shape; release it with `free_words(ptr, words + 1)`.

use q::Pend;
use query_sync_core as q;

struct In<'a>(&'a [u32]);

impl In<'_> {
    fn word(&mut self) -> u32 {
        let (w, rest) = self.0.split_first().expect("input buffer too short");
        self.0 = rest;
        *w
    }
    fn list(&mut self) -> Vec<u32> {
        let n = self.word() as usize;
        let (items, rest) = self.0.split_at(n);
        self.0 = rest;
        items.to_vec()
    }
    fn pends(&mut self) -> Vec<Pend> {
        let n = self.word();
        (0..n)
            .map(|_| Pend {
                id: self.word(),
                sent: self.word() != 0,
            })
            .collect()
    }
    fn lists(&mut self) -> Vec<Vec<u32>> {
        let n = self.word();
        (0..n).map(|_| self.list()).collect()
    }
}

struct Out(Vec<u32>);

impl Out {
    fn new() -> Out {
        Out(vec![0])
    }
    fn list(mut self, v: &[u32]) -> Out {
        self.0.push(v.len() as u32);
        self.0.extend_from_slice(v);
        self
    }
    fn finish(mut self) -> *mut u32 {
        self.0[0] = self.0.len() as u32 - 1;
        Box::into_raw(self.0.into_boxed_slice()) as *mut u32
    }
}

/// A zeroed buffer of `n` words for the caller to fill.
#[no_mangle]
pub extern "C" fn alloc_words(n: u32) -> *mut u32 {
    Box::into_raw(vec![0u32; n as usize].into_boxed_slice()) as *mut u32
}

/// Release a buffer from `alloc_words` or a result, with its word count.
///
/// # Safety
/// `p` and `n` must be exactly a pointer and length handed out by this module, freed once.
#[no_mangle]
pub unsafe extern "C" fn free_words(p: *mut u32, n: u32) {
    drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(
        p, n as usize,
    )));
}

/// Run `f` on the input buffer `[p, p + n)`.
unsafe fn run(p: *const u32, n: u32, f: impl FnOnce(&mut In) -> Out) -> *mut u32 {
    f(&mut In(std::slice::from_raw_parts(p, n as usize))).finish()
}

/// In: done, pending, applied. Out: pending, applied.
///
/// # Safety
/// `p` points at `n` readable words.
#[no_mangle]
pub unsafe extern "C" fn receive(p: *const u32, n: u32) -> *mut u32 {
    run(p, n, |i| {
        let (pending, applied) = q::receive(&i.list(), &i.list(), &i.list());
        Out::new().list(&pending).list(&applied)
    })
}

/// In: applied, lists of included ids. Out: needed, keep flags (0/1).
///
/// # Safety
/// `p` points at `n` readable words.
#[no_mangle]
pub unsafe extern "C" fn prune(p: *const u32, n: u32) -> *mut u32 {
    run(p, n, |i| {
        let (needed, keep) = q::prune(&i.list(), &i.lists());
        let keep: Vec<u32> = keep.into_iter().map(u32::from).collect();
        Out::new().list(&needed).list(&keep)
    })
}

/// In: stored pending, stored applied, tab pending, tab applied. Out: pending, applied.
///
/// # Safety
/// `p` points at `n` readable words.
#[no_mangle]
pub unsafe extern "C" fn under(p: *const u32, n: u32) -> *mut u32 {
    run(p, n, |i| {
        let (pending, applied) = q::under(&i.list(), &i.list(), &i.list(), &i.list());
        Out::new().list(&pending).list(&applied)
    })
}

/// In: wp, wa, lp, la, refused (0/1). Out: the writes let go.
///
/// # Safety
/// `p` points at `n` readable words.
#[no_mangle]
pub unsafe extern "C" fn leaving(p: *const u32, n: u32) -> *mut u32 {
    run(p, n, |i| {
        let (wp, wa, lp, la) = (i.list(), i.list(), i.list(), i.list());
        Out::new().list(&q::leaving(&wp, &wa, &lp, &la, i.word() != 0))
    })
}

/// In: applied, pending writes. Out: ids the answer has.
///
/// # Safety
/// `p` points at `n` readable words.
#[no_mangle]
pub unsafe extern "C" fn answered(p: *const u32, n: u32) -> *mut u32 {
    run(p, n, |i| {
        Out::new().list(&q::answered(&i.list(), &i.pends()))
    })
}

/// In: included, applied, pending writes. Out: ids to lay, in order.
///
/// # Safety
/// `p` points at `n` readable words.
#[no_mangle]
pub unsafe extern "C" fn lays(p: *const u32, n: u32) -> *mut u32 {
    run(p, n, |i| {
        Out::new().list(&q::lays(&i.list(), &i.list(), &i.pends()))
    })
}

/// `had_set` is 0 when the tab has no cursor.
#[no_mangle]
pub extern "C" fn cursor_of(stored: i32, had_set: i32, had: i32) -> i32 {
    q::cursor_of(stored, (had_set != 0).then_some(had))
}

/// A flag is 0 when the cursor is absent. Returns 0 or 1.
#[no_mangle]
pub extern "C" fn newer(a_set: i32, a: i32, o_set: i32, o: i32) -> i32 {
    q::newer((a_set != 0).then_some(a), (o_set != 0).then_some(o)) as i32
}
