use q::stream::{Offer, Reader};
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
    fn finish(mut self) -> u32 {
        self.0[0] = self.0.len() as u32 - 1;
        Box::into_raw(self.0.into_boxed_slice()) as *mut u32 as usize as u32
    }
}

#[no_mangle]
pub extern "C" fn alloc_words(n: u32) -> u32 {
    Box::into_raw(vec![0u32; n as usize].into_boxed_slice()) as *mut u32 as usize as u32
}

#[no_mangle]
pub extern "C" fn free_words(p: u32, n: u32) {
    let words = std::ptr::slice_from_raw_parts_mut(p as usize as *mut u32, n as usize);
    drop(unsafe { Box::from_raw(words) });
}

fn run(p: u32, n: u32, f: impl FnOnce(&mut In) -> Out) -> u32 {
    let words = unsafe { std::slice::from_raw_parts(p as usize as *const u32, n as usize) };
    f(&mut In(words)).finish()
}

#[no_mangle]
pub extern "C" fn receive(p: u32, n: u32) -> u32 {
    run(p, n, |i| {
        let (pending, applied) = q::receive(&i.list(), &i.list(), &i.list());
        Out::new().list(&pending).list(&applied)
    })
}

#[no_mangle]
pub extern "C" fn prune(p: u32, n: u32) -> u32 {
    run(p, n, |i| {
        let (needed, keep) = q::prune(&i.list(), &i.lists());
        let keep: Vec<u32> = keep.into_iter().map(u32::from).collect();
        Out::new().list(&needed).list(&keep)
    })
}

#[no_mangle]
pub extern "C" fn under(p: u32, n: u32) -> u32 {
    run(p, n, |i| {
        let (pending, applied) = q::under(&i.list(), &i.list(), &i.list(), &i.list());
        Out::new().list(&pending).list(&applied)
    })
}

#[no_mangle]
pub extern "C" fn leaving(p: u32, n: u32) -> u32 {
    run(p, n, |i| {
        let (wp, wa, lp, la) = (i.list(), i.list(), i.list(), i.list());
        Out::new().list(&q::leaving(&wp, &wa, &lp, &la, i.word() != 0))
    })
}

#[no_mangle]
pub extern "C" fn answered(p: u32, n: u32) -> u32 {
    run(p, n, |i| {
        Out::new().list(&q::answered(&i.list(), &i.pends()))
    })
}

#[no_mangle]
pub extern "C" fn lays(p: u32, n: u32) -> u32 {
    run(p, n, |i| {
        Out::new().list(&q::lays(&i.list(), &i.list(), &i.pends()))
    })
}

#[no_mangle]
pub extern "C" fn cursor_of(stored: i32, had_set: i32, had: i32) -> i32 {
    q::cursor_of(stored, (had_set != 0).then_some(had))
}

#[no_mangle]
pub extern "C" fn newer(a_set: i32, a: i32, o_set: i32, o: i32) -> i32 {
    q::newer((a_set != 0).then_some(a), (o_set != 0).then_some(o)) as i32
}

fn offered(last: u64, seq: u64) -> (Offer, u64) {
    let mut reader = Reader { last };
    let offer = reader.offer(seq);
    (offer, reader.last)
}

#[no_mangle]
pub extern "C" fn reader_offer_code(last: u64, seq: u64) -> u32 {
    match offered(last, seq).0 {
        Offer::Apply => 0,
        Offer::Ignore => 1,
        Offer::Gap => 2,
    }
}

#[no_mangle]
pub extern "C" fn reader_offer_last(last: u64, seq: u64) -> u64 {
    offered(last, seq).1
}
