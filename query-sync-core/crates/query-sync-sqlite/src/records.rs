use crate::sql;
use query_sync_core::records::{answer_all, Answer, Outcome, Pull, Write};
use rusqlite::types::Value;
use rusqlite::{params, Connection, OptionalExtension, Result, TransactionBehavior};
use std::cell::RefCell;
use std::path::Path;

pub struct Store {
    conn: Connection,
}

impl Store {
    pub fn open(path: impl AsRef<Path>) -> Result<Store> {
        Ok(Store {
            conn: crate::open(path.as_ref())?,
        })
    }

    pub fn write(
        &mut self,
        scope: &str,
        w: &Write,
        check: impl FnOnce(&Write, &dyn Fn(&str) -> Option<Vec<u8>>) -> std::result::Result<(), String>,
    ) -> Result<Outcome> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        if let Some(o) = outcome_of(&tx, scope, &w.id)? {
            return Ok(o);
        }
        let failed = RefCell::new(None);
        let get = |k: &str| {
            value(&tx, scope, k).unwrap_or_else(|e| {
                failed.replace(Some(e));
                None
            })
        };
        let checked = check(w, &get);
        if let Some(e) = failed.into_inner() {
            return Err(e);
        }
        let outcome = match checked {
            Err(reason) => {
                tx.execute(
                    "INSERT INTO record_writes (scope, id, refused) VALUES (?1, ?2, ?3)",
                    params![scope, w.id, reason],
                )?;
                Outcome::Refused { reason }
            }
            Ok(()) => {
                let cursor: u64 = tx.query_row(
                    "INSERT INTO record_scopes (scope, cursor) VALUES (?1, 1)
                     ON CONFLICT (scope) DO UPDATE SET cursor = cursor + 1 RETURNING cursor",
                    [scope],
                    |r| r.get(0),
                )?;
                for (k, v) in &w.changes {
                    tx.execute(
                        "INSERT INTO records (scope, key, cursor, value) VALUES (?1, ?2, ?3, ?4)
                         ON CONFLICT (scope, key) DO UPDATE SET cursor = excluded.cursor, value = excluded.value",
                        params![scope, k, cursor, v],
                    )?;
                }
                tx.execute(
                    "INSERT INTO record_writes (scope, id, cursor) VALUES (?1, ?2, ?3)",
                    params![scope, w.id, cursor],
                )?;
                Outcome::Applied { cursor }
            }
        };
        tx.commit()?;
        Ok(outcome)
    }

    pub fn get(&self, scope: &str, key: &str) -> Result<Option<Vec<u8>>> {
        value(&self.conn, scope, key)
    }

    pub fn pull(
        &mut self,
        scope: &str,
        since: u64,
        queries: &[String],
        pending: &[String],
    ) -> Result<Pull> {
        self.pull_with(scope, since, queries, pending, || {})
    }

    fn pull_with(
        &mut self,
        scope: &str,
        since: u64,
        queries: &[String],
        pending: &[String],
        after_cursor: impl FnOnce(),
    ) -> Result<Pull> {
        let tx = self.conn.transaction()?;
        let cursor: u64 = tx
            .query_row(
                "SELECT cursor FROM record_scopes WHERE scope = ?1",
                [scope],
                |r| r.get(0),
            )
            .optional()?
            .unwrap_or(0);
        after_cursor();
        let mut acks = Vec::new();
        for id in pending {
            if let Some(o) = outcome_of(&tx, scope, id)? {
                acks.push((id.clone(), o));
            }
        }
        let all = answer_all(since, cursor);
        let mut answers = Vec::new();
        for p in queries {
            if all || changed(&tx, scope, p, since)? {
                answers.push((p.clone(), answer(&tx, scope, p)?));
            }
        }
        tx.commit()?;
        Ok(Pull {
            cursor,
            acks,
            answers,
        })
    }
}

fn outcome_of(conn: &Connection, scope: &str, id: &str) -> Result<Option<Outcome>> {
    conn.query_row(
        "SELECT cursor, refused FROM record_writes WHERE scope = ?1 AND id = ?2",
        [scope, id],
        |r| {
            Ok(match r.get::<_, Option<u64>>(0)? {
                Some(cursor) => Outcome::Applied { cursor },
                None => Outcome::Refused { reason: r.get(1)? },
            })
        },
    )
    .optional()
}

fn value(conn: &Connection, scope: &str, key: &str) -> Result<Option<Vec<u8>>> {
    Ok(conn
        .query_row(
            "SELECT value FROM records WHERE scope = ?1 AND key = ?2",
            [scope, key],
            |r| r.get::<_, Option<Vec<u8>>>(0),
        )
        .optional()?
        .flatten())
}

fn changed(conn: &Connection, scope: &str, prefix: &str, since: u64) -> Result<bool> {
    conn.prepare_cached(
        "SELECT EXISTS (SELECT 1 FROM records
         WHERE scope = ?1 AND key >= ?2 AND key < ?3 AND cursor > ?4)",
    )?
    .query_row(params![scope, prefix, past(prefix), sql(since)], |r| {
        r.get(0)
    })
}

fn answer(conn: &Connection, scope: &str, prefix: &str) -> Result<Answer> {
    let mut st = conn.prepare_cached(
        "SELECT key, value FROM records
         WHERE scope = ?1 AND key >= ?2 AND key < ?3 AND value IS NOT NULL ORDER BY key",
    )?;
    let rows = st.query_map(params![scope, prefix, past(prefix)], |r| {
        Ok((r.get(0)?, r.get(1)?))
    })?;
    rows.collect()
}

fn past(prefix: &str) -> Value {
    let mut chars: Vec<char> = prefix.chars().collect();
    while let Some(c) = chars.pop() {
        let next = char::from_u32(c as u32 + 1).or((c == '\u{D7FF}').then_some('\u{E000}'));
        if let Some(n) = next {
            chars.push(n);
            return Value::Text(chars.into_iter().collect());
        }
    }
    Value::Blob(Vec::new())
}

#[cfg(test)]
#[path = "../tests/common/temp_db.rs"]
mod temp_db;

#[cfg(test)]
mod tests {
    use super::temp_db::TempDb;
    use super::*;

    fn put(id: &str, key: &str, v: &[u8]) -> Write {
        Write {
            id: id.into(),
            changes: vec![(key.into(), Some(v.to_vec()))],
        }
    }

    #[test]
    fn a_pulls_cursor_acks_and_answers_are_from_one_snapshot() {
        let db = TempDb::new("unit-snapshot");
        let path = db.path();
        let mut reader = Store::open(path).unwrap();
        let mut writer = Store::open(path).unwrap();
        writer
            .write("s", &put("w1", "k", b"1"), |_, _| Ok(()))
            .unwrap();
        let queries = vec!["k".to_string()];
        let pending = vec!["w2".to_string()];

        let first = reader
            .pull_with("s", 0, &queries, &pending, || {
                writer
                    .write("s", &put("w2", "k", b"2"), |_, _| Ok(()))
                    .unwrap();
            })
            .unwrap();
        assert_eq!(first.cursor, 1);
        assert!(first.acks.is_empty());
        assert_eq!(
            first.answers,
            vec![("k".into(), vec![("k".into(), b"1".to_vec())])]
        );

        let next = reader.pull("s", first.cursor, &queries, &pending).unwrap();
        assert_eq!(next.cursor, 2);
        assert_eq!(
            next.acks,
            vec![("w2".into(), Outcome::Applied { cursor: 2 })]
        );
        assert_eq!(
            next.answers,
            vec![("k".into(), vec![("k".into(), b"2".to_vec())])]
        );
    }
}
