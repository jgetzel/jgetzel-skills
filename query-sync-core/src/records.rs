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

pub fn answer_all(since: u64, cursor: u64) -> bool {
    since == 0 || since > cursor
}

#[derive(Default)]
pub struct Records {
    cursor: u64,
    rows: BTreeMap<String, (u64, Option<Vec<u8>>)>,
    writes: HashMap<String, Outcome>,
}

impl Records {
    pub fn get(&self, key: &str) -> Option<Vec<u8>> {
        self.rows.get(key).and_then(|(_, v)| v.clone())
    }

    pub fn write(
        &mut self,
        w: &Write,
        check: impl FnOnce(&Write, &dyn Fn(&str) -> Option<Vec<u8>>) -> Result<(), String>,
    ) -> Outcome {
        if let Some(o) = self.writes.get(&w.id) {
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
        self.writes.insert(w.id.clone(), outcome.clone());
        outcome
    }

    pub fn pull(&self, since: u64, queries: &[String], pending: &[String]) -> Pull {
        let acks = pending
            .iter()
            .filter_map(|id| self.writes.get(id).map(|o| (id.clone(), o.clone())))
            .collect();
        let all = answer_all(since, self.cursor);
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
