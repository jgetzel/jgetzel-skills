use std::collections::{HashMap, HashSet};
use std::sync::Arc;

const LOG_SLACK: usize = 64;

struct Entry<V> {
    session: String,
    counter: u64,
    value: V,
    heard_ms: u64,
    joined: u64,
    changed: u64,
}

struct Departure {
    participant: String,
    joined: u64,
    left: u64,
}

struct Cursor {
    since: u64,
    known: Option<HashSet<String>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Viewer(u64);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Drain<V> {
    pub changed: Vec<(String, V)>,
    pub left: Vec<String>,
}

pub struct Room<V> {
    timeout_ms: u64,
    generation: u64,
    people: HashMap<String, Entry<V>>,
    departures: Vec<Departure>,
    viewers: HashMap<Viewer, Cursor>,
    next_viewer: u64,
    shared: Vec<(u64, Arc<Drain<V>>)>,
    shared_generation: u64,
}

impl<V: Clone> Room<V> {
    pub fn new(timeout_ms: u64) -> Self {
        Room {
            timeout_ms,
            generation: 0,
            people: HashMap::new(),
            departures: Vec::new(),
            viewers: HashMap::new(),
            next_viewer: 0,
            shared: Vec::new(),
            shared_generation: 0,
        }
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
        self.generation += 1;
        let g = self.generation;
        let joined = self.people.get(participant).map_or(g, |e| e.joined);
        let entry = Entry {
            session: session.into(),
            counter: 0,
            value,
            heard_ms: now_ms,
            joined,
            changed: g,
        };
        self.people.insert(participant.into(), entry);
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
                self.generation += 1;
                e.counter = counter;
                e.value = value;
                e.heard_ms = now_ms;
                e.changed = self.generation;
                true
            }
            _ => false,
        }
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

    pub fn open(&mut self) -> (Viewer, Vec<(String, V)>) {
        let r = Viewer(self.next_viewer);
        self.next_viewer += 1;
        let since = self.generation;
        self.viewers.insert(r, Cursor { since, known: None });
        (r, self.snapshot())
    }

    pub fn close(&mut self, viewer: Viewer) {
        self.viewers.remove(&viewer);
    }

    pub fn pending_len(&self, viewer: Viewer) -> usize {
        self.viewers.get(&viewer).map_or(0, |c| {
            let d = self.pending(c);
            d.changed.len() + d.left.len()
        })
    }

    pub fn drain(&mut self, viewer: Viewer) -> Drain<V> {
        Arc::unwrap_or_clone(self.drain_shared(viewer))
    }

    pub fn drain_shared(&mut self, viewer: Viewer) -> Arc<Drain<V>> {
        if self.shared_generation != self.generation {
            self.shared.clear();
            self.shared_generation = self.generation;
        }
        let Some(c) = self.viewers.get(&viewer) else {
            return Arc::new(Drain {
                changed: Vec::new(),
                left: Vec::new(),
            });
        };
        let since = c.since;
        let d = match (&c.known, self.shared.iter().find(|s| s.0 == since)) {
            (None, Some((_, d))) => d.clone(),
            (None, None) => {
                let d = Arc::new(self.pending(c));
                self.shared.push((since, d.clone()));
                d
            }
            (Some(_), _) => Arc::new(self.pending(c)),
        };
        let g = self.generation;
        let c = self.viewers.get_mut(&viewer).unwrap();
        c.since = g;
        c.known = None;
        d
    }

    fn pending(&self, c: &Cursor) -> Drain<V> {
        let s = c.since;
        let mut changed: Vec<_> = self
            .people
            .iter()
            .filter(|(_, e)| e.changed > s)
            .map(|(k, e)| (k.clone(), e.value.clone()))
            .collect();
        changed.sort_by(|a, b| a.0.cmp(&b.0));
        let mut left: Vec<String> = match &c.known {
            Some(known) => known
                .iter()
                .filter(|k| !self.people.contains_key(*k))
                .cloned()
                .collect(),
            None => self
                .departures
                .iter()
                .filter(|d| {
                    d.joined <= s && s < d.left && !self.people.contains_key(&d.participant)
                })
                .map(|d| d.participant.clone())
                .collect(),
        };
        left.sort();
        Drain { changed, left }
    }

    fn present_at(&self, s: u64) -> HashSet<String> {
        let now = self.people.iter().filter(|(_, e)| e.joined <= s);
        let then = self
            .departures
            .iter()
            .filter(|d| d.joined <= s && s < d.left);
        now.map(|(k, _)| k.clone())
            .chain(then.map(|d| d.participant.clone()))
            .collect()
    }

    fn remove(&mut self, participant: &str) {
        let Some(e) = self.people.remove(participant) else {
            return;
        };
        self.generation += 1;
        self.departures.push(Departure {
            participant: participant.into(),
            joined: e.joined,
            left: self.generation,
        });
        let floor = self
            .viewers
            .values()
            .filter(|c| c.known.is_none())
            .map(|c| c.since)
            .min()
            .unwrap_or(self.generation);
        self.departures.retain(|d| d.left > floor);
        if self.departures.len() <= self.people.len() + LOG_SLACK {
            return;
        }
        let cut = self.departures[self.departures.len() / 2].left;
        let lagging: Vec<_> = self
            .viewers
            .iter()
            .filter(|(_, c)| c.known.is_none() && c.since < cut)
            .map(|(v, c)| (*v, c.since))
            .collect();
        for (v, s) in lagging {
            let known = self.present_at(s);
            self.viewers.get_mut(&v).unwrap().known = Some(known);
        }
        self.departures.retain(|d| d.left > cut);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_stalled_viewer_keeps_the_departure_log_and_its_own_state_bounded() {
        let mut r = Room::new(1000);
        r.join("keep", "k", 0, 0);
        let (_stalled, _) = r.open();
        for i in 0..5000 {
            let p = format!("p{i}");
            r.join(&p, &p, 0, 0);
            r.leave(&p, &p);
            assert!(r.departures.len() <= r.people.len() + LOG_SLACK);
            for c in r.viewers.values() {
                assert!(c.known.as_ref().map_or(0, HashSet::len) <= 1);
            }
        }
    }
}
