use std::collections::{HashMap, HashSet};

struct Entry<V> {
    session: String,
    counter: u64,
    value: V,
    heard_ms: u64,
}

#[derive(Default)]
struct Pending {
    known: HashSet<String>,
    dirty: HashSet<String>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Reader(u64);

#[derive(Debug, PartialEq, Eq)]
pub struct Drain<V> {
    pub changed: Vec<(String, V)>,
    pub left: Vec<String>,
}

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

    pub fn snapshot(&self) -> Vec<(String, V)> {
        let mut out: Vec<_> = self
            .people
            .iter()
            .map(|(k, e)| (k.clone(), e.value.clone()))
            .collect();
        out.sort_by(|a, b| a.0.cmp(&b.0));
        out
    }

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

    pub fn heartbeat(&mut self, participant: &str, session: &str, now_ms: u64) -> bool {
        match self.people.get_mut(participant) {
            Some(e) if e.session == session => {
                e.heard_ms = now_ms;
                true
            }
            _ => false,
        }
    }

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

    pub fn pending_len(&self, reader: Reader) -> usize {
        self.readers.get(&reader).map_or(0, |p| p.dirty.len())
    }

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
