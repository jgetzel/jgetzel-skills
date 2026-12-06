use query_sync_core::streams::{Catchup, Event, Snapshot};
use rusqlite::{params, Connection, OptionalExtension, Result};

use crate::sql;

pub(crate) fn append(
    tx: &Connection,
    scope: &str,
    user: &str,
    op: &str,
    payload: &[u8],
    now_ms: u64,
) -> Result<u64> {
    let known: Option<u64> = tx
        .prepare_cached("SELECT seq FROM stream_dedup WHERE scope = ?1 AND user = ?2 AND op = ?3")?
        .query_row(params![scope, user, op], |r| r.get(0))
        .optional()?;
    if let Some(seq) = known {
        return Ok(seq);
    }
    let seq: u64 = tx
        .prepare_cached(
            "INSERT INTO stream_scopes (scope, head, snap_seq) VALUES (?1, 1, 0)
         ON CONFLICT (scope) DO UPDATE SET head = head + 1 RETURNING head",
        )?
        .query_row(params![scope], |r| r.get(0))?;
    tx.prepare_cached(
        "INSERT INTO stream_events (scope, seq, op, payload) VALUES (?1, ?2, ?3, ?4)",
    )?
    .execute(params![scope, seq, op, payload])?;
    tx.prepare_cached(
        "INSERT INTO stream_dedup (scope, user, op, seq, at_ms) VALUES (?1, ?2, ?3, ?4, ?5)",
    )?
    .execute(params![scope, user, op, seq, sql(now_ms)])?;
    Ok(seq)
}

pub(crate) fn read(
    tx: &Connection,
    scope: &str,
    after: u64,
    limit: usize,
    bytes: usize,
) -> Result<Catchup<Vec<u8>, Vec<u8>>> {
    let snapshot = tx
        .prepare_cached(
            "SELECT snap_seq, snap FROM stream_scopes WHERE scope = ?1 AND snap_seq > ?2",
        )?
        .query_row(params![scope, sql(after)], |r| {
            Ok(Snapshot {
                seq: r.get(0)?,
                state: r.get(1)?,
            })
        })
        .optional()?;
    let after = snapshot.as_ref().map_or(after, |s| s.seq);
    let (upto, more) = page_end(tx, scope, after, limit, bytes)?;
    let events = events_between(tx, scope, after, upto, u64::MAX)?;
    Ok(Catchup {
        snapshot,
        events,
        more,
    })
}

pub(crate) fn compact(
    tx: &Connection,
    scope: &str,
    upto: u64,
    forget_before_ms: u64,
    fold: impl FnOnce(Option<Vec<u8>>, &[Event<Vec<u8>>]) -> Vec<u8>,
) -> Result<()> {
    let row: Option<(u64, u64, Option<Vec<u8>>)> = tx
        .prepare_cached("SELECT head, snap_seq, snap FROM stream_scopes WHERE scope = ?1")?
        .query_row(params![scope], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
        .optional()?;
    let Some((head, from, prev)) = row else {
        return Ok(());
    };
    let upto = upto.min(head);
    if upto > from {
        let events = events_between(tx, scope, from, upto, u64::MAX)?;
        let state = fold(prev, &events);
        tx.prepare_cached("UPDATE stream_scopes SET snap_seq = ?2, snap = ?3 WHERE scope = ?1")?
            .execute(params![scope, upto, state])?;
        tx.prepare_cached("DELETE FROM stream_events WHERE scope = ?1 AND seq <= ?2")?
            .execute(params![scope, upto])?;
    }
    tx.prepare_cached("DELETE FROM stream_dedup WHERE scope = ?1 AND seq <= ?2 AND at_ms < ?3")?
        .execute(params![scope, upto.max(from), sql(forget_before_ms)])?;
    Ok(())
}

fn page_end(
    tx: &Connection,
    scope: &str,
    after: u64,
    limit: usize,
    bytes: usize,
) -> Result<(u64, bool)> {
    let mut st = tx.prepare_cached(
        "SELECT seq, length(payload) FROM stream_events WHERE scope = ?1 AND seq > ?2 ORDER BY seq",
    )?;
    let mut rows = st.query(params![scope, sql(after)])?;
    let (mut upto, mut n, mut used) = (after, 0, 0usize);
    while let Some(r) = rows.next()? {
        let (seq, len): (u64, usize) = (r.get(0)?, r.get(1)?);
        if n == limit || (n > 0 && used.saturating_add(len) > bytes) {
            return Ok((upto, true));
        }
        (upto, n, used) = (seq, n + 1, used.saturating_add(len));
    }
    Ok((upto, false))
}

fn events_between(
    conn: &Connection,
    scope: &str,
    after: u64,
    upto: u64,
    limit: u64,
) -> Result<Vec<Event<Vec<u8>>>> {
    let mut stmt = conn.prepare_cached(
        "SELECT seq, op, payload FROM stream_events
         WHERE scope = ?1 AND seq > ?2 AND seq <= ?3 ORDER BY seq LIMIT ?4",
    )?;
    let rows = stmt.query_map(params![scope, sql(after), sql(upto), sql(limit)], |r| {
        Ok(Event {
            seq: r.get(0)?,
            op: r.get(1)?,
            payload: r.get(2)?,
        })
    })?;
    rows.collect()
}
