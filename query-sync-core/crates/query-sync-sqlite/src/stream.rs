use std::path::Path;

use query_sync_core::stream::{Catchup, Event, Snapshot};
use rusqlite::{params, Connection, OptionalExtension, Result, TransactionBehavior};

pub type Bytes = Vec<u8>;

pub struct StreamStore {
    conn: Connection,
}

impl StreamStore {
    pub fn open(path: impl AsRef<Path>) -> Result<Self> {
        let conn = Connection::open(path)?;
        conn.execute_batch(
            "CREATE TABLE IF NOT EXISTS stream_scopes (
                scope TEXT PRIMARY KEY,
                head INTEGER NOT NULL,
                snap_seq INTEGER NOT NULL,
                snap BLOB
            ) WITHOUT ROWID;
            CREATE TABLE IF NOT EXISTS stream_events (
                scope TEXT NOT NULL,
                seq INTEGER NOT NULL,
                op TEXT NOT NULL,
                payload BLOB NOT NULL,
                PRIMARY KEY (scope, seq)
            ) WITHOUT ROWID;
            CREATE TABLE IF NOT EXISTS stream_ops (
                scope TEXT NOT NULL,
                op TEXT NOT NULL,
                seq INTEGER NOT NULL,
                at_ms INTEGER NOT NULL,
                PRIMARY KEY (scope, op)
            ) WITHOUT ROWID;",
        )?;
        Ok(StreamStore { conn })
    }

    pub fn append(&mut self, scope: &str, op: &str, payload: &[u8], now_ms: u64) -> Result<u64> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let known: Option<u64> = tx
            .query_row(
                "SELECT seq FROM stream_ops WHERE scope = ?1 AND op = ?2",
                params![scope, op],
                |r| r.get(0),
            )
            .optional()?;
        if let Some(seq) = known {
            return Ok(seq);
        }
        tx.execute(
            "INSERT OR IGNORE INTO stream_scopes (scope, head, snap_seq) VALUES (?1, 0, 0)",
            params![scope],
        )?;
        let seq: u64 = tx.query_row(
            "UPDATE stream_scopes SET head = head + 1 WHERE scope = ?1 RETURNING head",
            params![scope],
            |r| r.get(0),
        )?;
        tx.execute(
            "INSERT INTO stream_events (scope, seq, op, payload) VALUES (?1, ?2, ?3, ?4)",
            params![scope, seq, op, payload],
        )?;
        tx.execute(
            "INSERT INTO stream_ops (scope, op, seq, at_ms) VALUES (?1, ?2, ?3, ?4)",
            params![scope, op, seq, sql(now_ms)],
        )?;
        tx.commit()?;
        Ok(seq)
    }

    pub fn read(&self, scope: &str, after: u64) -> Result<Catchup<Bytes, Bytes>> {
        let tx = self.conn.unchecked_transaction()?;
        let snapshot = tx
            .query_row(
                "SELECT snap_seq, snap FROM stream_scopes WHERE scope = ?1 AND snap_seq > ?2",
                params![scope, sql(after)],
                |r| {
                    Ok(Snapshot {
                        seq: r.get(0)?,
                        state: r.get(1)?,
                    })
                },
            )
            .optional()?;
        let after = snapshot.as_ref().map_or(after, |s| s.seq);
        let events = events_between(&tx, scope, after, u64::MAX)?;
        Ok(Catchup { snapshot, events })
    }

    pub fn compact(
        &mut self,
        scope: &str,
        upto: u64,
        forget_before_ms: u64,
        fold: impl FnOnce(Option<Bytes>, &[Event<Bytes>]) -> Bytes,
    ) -> Result<()> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let row: Option<(u64, u64, Option<Bytes>)> = tx
            .query_row(
                "SELECT head, snap_seq, snap FROM stream_scopes WHERE scope = ?1",
                params![scope],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .optional()?;
        let Some((head, from, prev)) = row else {
            return Ok(());
        };
        let upto = upto.min(head);
        if upto > from {
            let events = events_between(&tx, scope, from, upto)?;
            let state = fold(prev, &events);
            tx.execute(
                "UPDATE stream_scopes SET snap_seq = ?2, snap = ?3 WHERE scope = ?1",
                params![scope, upto, state],
            )?;
            tx.execute(
                "DELETE FROM stream_events WHERE scope = ?1 AND seq <= ?2",
                params![scope, upto],
            )?;
        }
        tx.execute(
            "DELETE FROM stream_ops WHERE scope = ?1 AND seq <= ?2 AND at_ms < ?3",
            params![scope, upto.max(from), sql(forget_before_ms)],
        )?;
        tx.commit()
    }
}

fn events_between(
    conn: &Connection,
    scope: &str,
    after: u64,
    upto: u64,
) -> Result<Vec<Event<Bytes>>> {
    let mut stmt = conn.prepare_cached(
        "SELECT seq, op, payload FROM stream_events
         WHERE scope = ?1 AND seq > ?2 AND seq <= ?3 ORDER BY seq",
    )?;
    let rows = stmt.query_map(params![scope, sql(after), sql(upto)], |r| {
        Ok(Event {
            seq: r.get(0)?,
            op: r.get(1)?,
            payload: r.get(2)?,
        })
    })?;
    rows.collect()
}

fn sql(n: u64) -> i64 {
    n.min(i64::MAX as u64) as i64
}
