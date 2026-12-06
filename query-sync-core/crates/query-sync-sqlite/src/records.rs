use crate::{sql, Get};
use query_sync_core::records::{answer_all, Answer, Outcome, Pull, Write};
use rusqlite::types::Value;
use rusqlite::{params, Connection, OptionalExtension, Result};
use std::cell::RefCell;
use std::collections::HashMap;

pub(crate) fn reading<T>(tx: &Connection, scope: &str, f: impl FnOnce(Get) -> T) -> Result<T> {
    let failed = RefCell::new(None);
    let get = |k: &str| {
        value(tx, scope, k).unwrap_or_else(|e| {
            failed.replace(Some(e));
            None
        })
    };
    let out = f(&get);
    match failed.into_inner() {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

pub(crate) fn write(
    tx: &Connection,
    scope: &str,
    user: &str,
    w: &Write,
    now_ms: u64,
    check: impl FnOnce(&Write, Get) -> std::result::Result<(), String>,
) -> Result<Outcome> {
    if let Some(o) = outcome_of(tx, scope, user, &w.id)? {
        return Ok(o);
    }
    Ok(match reading(tx, scope, |get| check(w, get))? {
        Err(reason) => {
            tx.prepare_cached(
                "INSERT INTO record_dedup (scope, user, id, refused, at_ms) VALUES (?1, ?2, ?3, ?4, ?5)",
            )?
            .execute(params![scope, user, w.id, reason, sql(now_ms)])?;
            Outcome::Refused { reason }
        }
        Ok(()) => {
            let cursor: u64 = tx
                .prepare_cached(
                    "INSERT INTO record_scopes (scope, cursor) VALUES (?1, 1)
                 ON CONFLICT (scope) DO UPDATE SET cursor = cursor + 1 RETURNING cursor",
                )?
                .query_row([scope], |r| r.get(0))?;
            let mut put = tx.prepare_cached(
                "INSERT INTO records (scope, key, cursor, value) VALUES (?1, ?2, ?3, ?4)
                 ON CONFLICT (scope, key) DO UPDATE SET cursor = excluded.cursor, value = excluded.value",
            )?;
            for (k, v) in &w.changes {
                put.execute(params![scope, k, cursor, v])?;
            }
            tx.prepare_cached(
                "INSERT INTO record_dedup (scope, user, id, cursor, at_ms) VALUES (?1, ?2, ?3, ?4, ?5)",
            )?
            .execute(params![scope, user, w.id, cursor, sql(now_ms)])?;
            Outcome::Applied { cursor }
        }
    })
}

pub(crate) fn forget_writes(tx: &Connection, before_ms: u64, limit: usize) -> Result<usize> {
    let mut floors: HashMap<String, u64> = HashMap::new();
    let mut n = 0;
    let mut st = tx.prepare_cached(
        "DELETE FROM record_dedup WHERE rowid IN
           (SELECT rowid FROM record_dedup WHERE at_ms < ?1 LIMIT ?2)
         RETURNING scope, cursor",
    )?;
    let mut rows = st.query(params![sql(before_ms), limit])?;
    while let Some(r) = rows.next()? {
        n += 1;
        if let Some(c) = r.get::<_, Option<u64>>(1)? {
            let f = floors.entry(r.get(0)?).or_default();
            *f = (*f).max(c);
        }
    }
    let mut raise =
        tx.prepare_cached("UPDATE record_scopes SET floor = max(floor, ?2) WHERE scope = ?1")?;
    for (scope, floor) in floors {
        raise.execute(params![scope, floor])?;
    }
    Ok(n)
}

pub(crate) fn forget_deletes(tx: &Connection, limit: usize) -> Result<usize> {
    tx.prepare_cached(
        "DELETE FROM records WHERE rowid IN
           (SELECT r.rowid FROM records r JOIN record_scopes s ON s.scope = r.scope
            WHERE r.value IS NULL AND r.cursor <= s.floor LIMIT ?1)",
    )?
    .execute([limit])
}

pub(crate) fn pull(
    tx: &Connection,
    scope: &str,
    user: &str,
    since: u64,
    queries: &[String],
    pending: &[String],
    after_cursor: impl FnOnce(),
) -> Result<Pull> {
    let (cursor, floor): (u64, u64) = tx
        .prepare_cached("SELECT cursor, floor FROM record_scopes WHERE scope = ?1")?
        .query_row([scope], |r| Ok((r.get(0)?, r.get(1)?)))
        .optional()?
        .unwrap_or((0, 0));
    after_cursor();
    let mut acks = Vec::new();
    for id in pending {
        if let Some(o) = outcome_of(tx, scope, user, id)? {
            acks.push((id.clone(), o));
        }
    }
    let all = answer_all(since, cursor, floor);
    let mut answers = Vec::new();
    for p in queries {
        if all || changed(tx, scope, p, since)? {
            answers.push((p.clone(), answer(tx, scope, p)?));
        }
    }
    Ok(Pull {
        cursor,
        acks,
        answers,
    })
}

fn outcome_of(conn: &Connection, scope: &str, user: &str, id: &str) -> Result<Option<Outcome>> {
    conn.prepare_cached(
        "SELECT cursor, refused FROM record_dedup WHERE scope = ?1 AND user = ?2 AND id = ?3",
    )?
    .query_row([scope, user, id], |r| {
        Ok(match r.get::<_, Option<u64>>(0)? {
            Some(cursor) => Outcome::Applied { cursor },
            None => Outcome::Refused { reason: r.get(1)? },
        })
    })
    .optional()
}

pub(crate) fn value(conn: &Connection, scope: &str, key: &str) -> Result<Option<Vec<u8>>> {
    Ok(conn
        .prepare_cached("SELECT value FROM records WHERE scope = ?1 AND key = ?2")?
        .query_row([scope, key], |r| r.get::<_, Option<Vec<u8>>>(0))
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
    use crate::Store;

    fn put(id: &str, key: &str, v: &[u8]) -> Write {
        Write {
            id: id.into(),
            changes: vec![(key.into(), Some(v.to_vec()))],
        }
    }

    #[test]
    fn a_pulls_cursor_acks_and_answers_are_from_one_snapshot() {
        let db = TempDb::new("unit-snapshot");
        let store = Store::open(db.path()).unwrap();
        store
            .write("s", "u", &put("w1", "k", b"1"), 0, |_, _| Ok(()))
            .unwrap();
        let queries = vec!["k".to_string()];
        let pending = vec!["w2".to_string()];

        let first = store
            .reading(|tx| {
                pull(tx, "s", "u", 0, &queries, &pending, || {
                    store
                        .write("s", "u", &put("w2", "k", b"2"), 0, |_, _| Ok(()))
                        .unwrap();
                })
            })
            .unwrap();
        assert_eq!(first.cursor, 1);
        assert!(first.acks.is_empty());
        assert_eq!(
            first.answers,
            vec![("k".into(), vec![("k".into(), b"1".to_vec())])]
        );

        let next = store
            .pull("s", "u", first.cursor, &queries, &pending)
            .unwrap();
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
