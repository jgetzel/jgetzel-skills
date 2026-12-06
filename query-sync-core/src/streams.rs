use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq)]
pub struct Event<P> {
    pub seq: u64,
    pub op: String,
    pub payload: P,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Snapshot<S> {
    pub seq: u64,
    pub state: S,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Catchup<P, S> {
    pub snapshot: Option<Snapshot<S>>,
    pub events: Vec<Event<P>>,
    pub more: bool,
}

#[derive(Clone, Debug)]
pub struct Log<P, S> {
    head: u64,
    snapshot: Option<Snapshot<S>>,
    events: Vec<Event<P>>,
    ops: HashMap<(String, String), (u64, u64)>,
}

impl<P, S> Default for Log<P, S> {
    fn default() -> Self {
        Log {
            head: 0,
            snapshot: None,
            events: Vec::new(),
            ops: HashMap::new(),
        }
    }
}

impl<P: Clone, S: Clone> Log<P, S> {
    pub fn append(&mut self, user: &str, op: &str, payload: P, now_ms: u64) -> u64 {
        let id = (user.to_string(), op.to_string());
        if let Some(&(seq, _)) = self.ops.get(&id) {
            return seq;
        }
        self.head += 1;
        self.ops.insert(id, (self.head, now_ms));
        self.events.push(Event {
            seq: self.head,
            op: op.to_string(),
            payload,
        });
        self.head
    }
    pub fn read(
        &self,
        after: u64,
        limit: usize,
        bytes: usize,
        weigh: impl Fn(&P) -> usize,
    ) -> Catchup<P, S> {
        let snapshot = self.snapshot.as_ref().filter(|s| after < s.seq).cloned();
        let after = snapshot.as_ref().map_or(after, |s| s.seq);
        let mut tail = self.events.iter().filter(|e| e.seq > after).peekable();
        let (mut events, mut used) = (Vec::new(), 0usize);
        while let Some(e) = tail.next_if(|e| {
            events.len() < limit
                && (events.is_empty() || used.saturating_add(weigh(&e.payload)) <= bytes)
        }) {
            used = used.saturating_add(weigh(&e.payload));
            events.push(e.clone());
        }
        let more = tail.peek().is_some();
        Catchup {
            snapshot,
            events,
            more,
        }
    }
    pub fn compact(
        &mut self,
        upto: u64,
        forget_before_ms: u64,
        fold: impl FnOnce(Option<S>, &[Event<P>]) -> S,
    ) {
        let upto = upto.min(self.head);
        let from = self.snapshot.as_ref().map_or(0, |s| s.seq);
        if upto > from {
            let n = self.events.iter().take_while(|e| e.seq <= upto).count();
            let state = fold(self.snapshot.take().map(|s| s.state), &self.events[..n]);
            self.events.drain(..n);
            self.snapshot = Some(Snapshot { seq: upto, state });
        }
        let compacted = self.snapshot.as_ref().map_or(0, |s| s.seq);
        self.ops
            .retain(|_, &mut (seq, at)| seq > compacted || at >= forget_before_ms);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Offer {
    Apply,
    Ignore,
    Gap,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Reader {
    pub last: u64,
}

impl Reader {
    pub fn offer(&mut self, seq: u64) -> Offer {
        if seq <= self.last {
            Offer::Ignore
        } else if seq == self.last + 1 {
            self.last = seq;
            Offer::Apply
        } else {
            Offer::Gap
        }
    }
    pub fn load(&mut self, seq: u64) {
        self.last = seq;
    }
}
