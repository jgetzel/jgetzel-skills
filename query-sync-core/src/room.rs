//! Ephemeral room state: latest value per participant, coalesced per reader.
//! Pure: no I/O, no clock (`now_ms` is an argument).

use std::collections::{HashMap, HashSet};

struct Entry<V> {
    session: String,
    counter: u64,
    value: V,
    heard_ms: u64,
}

/// What a reader's client has been told, and which participants changed since.
#[derive(Default)]
struct Pending {
    known: HashSet<String>,
    dirty: HashSet<String>,
}

/// A connection's handle on a room's changes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Reader(u64);

/// One drain: each changed participant's latest value, and who left. Both sorted by participant.
#[derive(Debug, PartialEq, Eq)]
pub struct Drain<V> {
    pub changed: Vec<(String, V)>,
    pub left: Vec<String>,
}

/// One scope's live state: the latest value of each participant's current session.
pub struct Room<V> {
    timeout_ms: u64,
    people: HashMap<String, Entry<V>>,
    readers: HashMap<Reader, Pending>,
    next_reader: u64,
}

impl<V: Clone> Room<V> {
    pub fn new(timeout_ms: u64) -> Self {
        Room {
            timeout_ms,
            people: HashMap::new(),
            readers: HashMap::new(),
            next_reader: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.people.len()
    }

    pub fn is_empty(&self) -> bool {
        self.people.is_empty()
    }

    pub fn get(&self, participant: &str) -> Option<&V> {
        self.people.get(participant).map(|e| &e.value)
    }

    /// Every participant's current value, sorted by participant.
    pub fn snapshot(&self) -> Vec<(String, V)> {
        let mut out: Vec<_> = self
            .people
            .iter()
            .map(|(k, e)| (k.clone(), e.value.clone()))
            .collect();
        out.sort_by(|a, b| a.0.cmp(&b.0));
        out
    }

    /// A session enters with its first value; it supersedes the participant's earlier session.
    /// Session ids must be unique per connection. The counter restarts at 0.
    pub fn join(&mut self, participant: &str, session: &str, value: V, now_ms: u64) {
        let entry = Entry {
            session: session.into(),
            counter: 0,
            value,
            heard_ms: now_ms,
        };
        self.people.insert(participant.into(), entry);
        self.mark_changed(participant);
    }

    /// Accepts the update only from the participant's current session with a counter above its last.
    pub fn update(
        &mut self,
        participant: &str,
        session: &str,
        counter: u64,
        value: V,
        now_ms: u64,
    ) -> bool {
        match self.people.get_mut(participant) {
            Some(e) if e.session == session && counter > e.counter => {
                e.counter = counter;
                e.value = value;
                e.heard_ms = now_ms;
            }
            _ => return false,
        }
        self.mark_changed(participant);
        true
    }

    /// Keeps a silent session alive without changing its value. Only the current session may.
    pub fn heartbeat(&mut self, participant: &str, session: &str, now_ms: u64) -> bool {
        match self.people.get_mut(participant) {
            Some(e) if e.session == session => {
                e.heard_ms = now_ms;
                true
            }
            _ => false,
        }
    }

    /// Disconnect. A superseded session's leave is ignored.
    pub fn leave(&mut self, participant: &str, session: &str) -> bool {
        if self
            .people
            .get(participant)
            .is_none_or(|e| e.session != session)
        {
            return false;
        }
        self.remove(participant);
        true
    }

    /// Removes every participant not heard from for more than the timeout; returns them sorted.
    pub fn expire(&mut self, now_ms: u64) -> Vec<String> {
        let t = self.timeout_ms;
        let mut gone: Vec<String> = self
            .people
            .iter()
            .filter(|(_, e)| now_ms.saturating_sub(e.heard_ms) > t)
            .map(|(k, _)| k.clone())
            .collect();
        gone.sort();
        for k in &gone {
            self.remove(k);
        }
        gone
    }

    /// A new reader and the room's current state, atomically; no backlog.
    pub fn open(&mut self) -> (Reader, Vec<(String, V)>) {
        let r = Reader(self.next_reader);
        self.next_reader += 1;
        let known = self.people.keys().cloned().collect();
        self.readers.insert(
            r,
            Pending {
                known,
                dirty: HashSet::new(),
            },
        );
        (r, self.snapshot())
    }

    pub fn close(&mut self, reader: Reader) {
        self.readers.remove(&reader);
    }

    /// Entries a reader holds for undelivered changes; at most its known set plus the room size.
    pub fn pending_len(&self, reader: Reader) -> usize {
        self.readers.get(&reader).map_or(0, |p| p.dirty.len())
    }

    /// Latest value of each participant changed since the last drain, and who left. Empty for an unknown reader.
    pub fn drain(&mut self, reader: Reader) -> Drain<V> {
        let mut out = Drain {
            changed: Vec::new(),
            left: Vec::new(),
        };
        let Some(p) = self.readers.get_mut(&reader) else {
            return out;
        };
        for k in p.dirty.drain() {
            match self.people.get(&k) {
                Some(e) => {
                    p.known.insert(k.clone());
                    out.changed.push((k, e.value.clone()));
                }
                None if p.known.remove(&k) => out.left.push(k),
                None => {}
            }
        }
        out.changed.sort_by(|a, b| a.0.cmp(&b.0));
        out.left.sort();
        out
    }

    fn mark_changed(&mut self, participant: &str) {
        for p in self.readers.values_mut() {
            p.dirty.insert(participant.into());
        }
    }

    fn remove(&mut self, participant: &str) {
        self.people.remove(participant);
        for p in self.readers.values_mut() {
            if p.known.contains(participant) {
                p.dirty.insert(participant.into());
            } else {
                p.dirty.remove(participant);
            }
        }
    }
}
