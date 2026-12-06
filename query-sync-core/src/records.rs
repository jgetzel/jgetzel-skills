use std::collections::{BTreeMap, HashMap};
use std::ops::Bound;

pub type Answer = Vec<(String, Vec<u8>)>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Write {
    pub id: String,
    pub changes: Vec<(String, Option<Vec<u8>>)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Applied { cursor: u64 },
    Refused { reason: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pull {
    pub cursor: u64,
    pub acks: Vec<(String, Outcome)>,
    pub answers: Vec<(String, Answer)>,
}

pub fn answer_all(since: u64, cursor: u64, floor: u64) -> bool {
    since == 0 || since > cursor || since < floor
}

#[derive(Default)]
pub struct Records {
    cursor: u64,
    floor: u64,
    rows: BTreeMap<String, (u64, Option<Vec<u8>>)>,
    writes: HashMap<(String, String), (Outcome, u64)>,
}

impl Records {
    pub fn get(&self, key: &str) -> Option<Vec<u8>> {
        self.rows.get(key).and_then(|(_, v)| v.clone())
    }

    pub fn write(
        &mut self,
        user: &str,
        w: &Write,
        now_ms: u64,
        check: impl FnOnce(&Write, &dyn Fn(&str) -> Option<Vec<u8>>) -> Result<(), String>,
    ) -> Outcome {
        let id = (user.to_string(), w.id.clone());
        if let Some((o, _)) = self.writes.get(&id) {
            return o.clone();
        }
        let outcome = match check(w, &|k| self.get(k)) {
            Err(reason) => Outcome::Refused { reason },
            Ok(()) => {
                self.cursor += 1;
                for (k, v) in &w.changes {
                    self.rows.insert(k.clone(), (self.cursor, v.clone()));
                }
                Outcome::Applied {
                    cursor: self.cursor,
                }
            }
        };
        self.writes.insert(id, (outcome.clone(), now_ms));
        outcome
    }

    pub fn forget(&mut self, before_ms: u64) {
        let floor = &mut self.floor;
        self.writes.retain(|_, (o, at)| {
            if let (true, Outcome::Applied { cursor }) = (*at < before_ms, &*o) {
                *floor = (*floor).max(*cursor);
            }
            *at >= before_ms
        });
        let floor = self.floor;
        self.rows.retain(|_, (c, v)| v.is_some() || *c > floor);
    }

    pub fn pull(&self, user: &str, since: u64, queries: &[String], pending: &[String]) -> Pull {
        let acks = pending
            .iter()
            .filter_map(|id| {
                let (o, _) = self.writes.get(&(user.to_string(), id.clone()))?;
                Some((id.clone(), o.clone()))
            })
            .collect();
        let all = answer_all(since, self.cursor, self.floor);
        let answers = queries
            .iter()
            .filter(|p| all || self.under(p).any(|(_, (c, _))| *c > since))
            .map(|p| {
                let a = self
                    .under(p)
                    .filter_map(|(k, (_, v))| v.clone().map(|v| (k.clone(), v)))
                    .collect();
                (p.clone(), a)
            })
            .collect();
        Pull {
            cursor: self.cursor,
            acks,
            answers,
        }
    }

    fn under<'a>(
        &'a self,
        prefix: &'a str,
    ) -> impl Iterator<Item = (&'a String, &'a (u64, Option<Vec<u8>>))> {
        self.rows
            .range::<str, _>((Bound::Included(prefix), Bound::Unbounded))
            .take_while(move |(k, _)| k.starts_with(prefix))
    }
}
