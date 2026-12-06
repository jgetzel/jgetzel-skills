mod records;
mod streams;

use query_sync_core::records::{Outcome, Pull, Write};
use query_sync_core::streams::{Catchup, Event};
use rusqlite::{Connection, Result, TransactionBehavior};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard};
use std::time::Duration;

const SCHEMA: &str = "
PRAGMA journal_mode = WAL;
CREATE TABLE IF NOT EXISTS record_scopes (
    scope TEXT PRIMARY KEY,
    cursor INTEGER NOT NULL,
    floor INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS records (
    scope TEXT NOT NULL,
    key TEXT NOT NULL,
    cursor INTEGER NOT NULL,
    value BLOB,
    PRIMARY KEY (scope, key)
);
DROP TABLE IF EXISTS record_writes;
CREATE TABLE IF NOT EXISTS record_dedup (
    scope TEXT NOT NULL,
    user TEXT NOT NULL,
    id TEXT NOT NULL,
    cursor INTEGER,
    refused TEXT,
    at_ms INTEGER NOT NULL,
    PRIMARY KEY (scope, user, id)
);
CREATE TABLE IF NOT EXISTS stream_scopes (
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
DROP TABLE IF EXISTS stream_ops;
CREATE TABLE IF NOT EXISTS stream_dedup (
    scope TEXT NOT NULL,
    user TEXT NOT NULL,
    op TEXT NOT NULL,
    seq INTEGER NOT NULL,
    at_ms INTEGER NOT NULL,
    PRIMARY KEY (scope, user, op)
) WITHOUT ROWID;
";

const FORGET_CHUNK: usize = 1000;
const FORGET_PAUSE: Duration = Duration::from_millis(1);

pub type Get<'a> = &'a dyn Fn(&str) -> Option<Vec<u8>>;

pub struct Store {
    path: PathBuf,
    writer: Mutex<Connection>,
    readers: Mutex<Vec<Connection>>,
}

impl Store {
    pub fn open(path: impl AsRef<Path>) -> Result<Store> {
        let path = path.as_ref().to_path_buf();
        let writer = connect(&path)?;
        writer.execute_batch(SCHEMA)?;
        let floored: bool = writer.query_row(
            "SELECT count(*) FROM pragma_table_info('record_scopes') WHERE name = 'floor'",
            [],
            |r| r.get(0),
        )?;
        if !floored {
            writer.execute_batch(
                "ALTER TABLE record_scopes ADD COLUMN floor INTEGER NOT NULL DEFAULT 0",
            )?;
        }
        Ok(Store {
            path,
            writer: Mutex::new(writer),
            readers: Mutex::new(Vec::new()),
        })
    }

    pub fn write(
        &self,
        scope: &str,
        user: &str,
        w: &Write,
        now_ms: u64,
        check: impl FnOnce(&Write, Get) -> std::result::Result<(), String>,
    ) -> Result<Outcome> {
        self.writing(|tx| records::write(tx, scope, user, w, now_ms, check))
    }

    pub fn forget(&self, before_ms: u64) -> Result<()> {
        while self.writing(|tx| records::forget_writes(tx, before_ms, FORGET_CHUNK))?
            == FORGET_CHUNK
        {
            std::thread::sleep(FORGET_PAUSE);
        }
        while self.writing(|tx| records::forget_deletes(tx, FORGET_CHUNK))? == FORGET_CHUNK {
            std::thread::sleep(FORGET_PAUSE);
        }
        Ok(())
    }

    pub fn get(&self, scope: &str, key: &str) -> Result<Option<Vec<u8>>> {
        self.pooled(|conn| records::value(conn, scope, key))
    }

    pub fn pull(
        &self,
        scope: &str,
        user: &str,
        since: u64,
        queries: &[String],
        pending: &[String],
    ) -> Result<Pull> {
        self.reading(|tx| records::pull(tx, scope, user, since, queries, pending))
    }

    pub fn pull_if(
        &self,
        scope: &str,
        user: &str,
        since: u64,
        queries: &[String],
        pending: &[String],
        allowed: impl FnOnce(Get) -> bool,
    ) -> Result<Option<Pull>> {
        self.reading(|tx| {
            if !records::reading(tx, scope, allowed)? {
                return Ok(None);
            }
            records::pull(tx, scope, user, since, queries, pending).map(Some)
        })
    }

    pub fn append(
        &self,
        scope: &str,
        user: &str,
        op: &str,
        payload: &[u8],
        now_ms: u64,
    ) -> Result<u64> {
        self.writing(|tx| streams::append(tx, scope, user, op, payload, now_ms))
    }

    pub fn read(
        &self,
        scope: &str,
        after: u64,
        limit: usize,
        bytes: usize,
    ) -> Result<Catchup<Vec<u8>, Vec<u8>>> {
        self.reading(|tx| streams::read(tx, scope, after, limit, bytes))
    }

    pub fn compact(
        &self,
        scope: &str,
        upto: u64,
        forget_before_ms: u64,
        fold: impl FnOnce(Option<Vec<u8>>, &[Event<Vec<u8>>]) -> Vec<u8>,
    ) -> Result<()> {
        self.writing(|tx| streams::compact(tx, scope, upto, forget_before_ms, fold))
    }

    fn writing<T>(&self, f: impl FnOnce(&Connection) -> Result<T>) -> Result<T> {
        let mut conn = lock(&self.writer);
        let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
        let out = f(&tx)?;
        tx.commit()?;
        Ok(out)
    }

    fn reading<T>(&self, f: impl FnOnce(&Connection) -> Result<T>) -> Result<T> {
        self.pooled(|conn| {
            let tx = conn.transaction()?;
            let out = f(&tx)?;
            tx.commit()?;
            Ok(out)
        })
    }

    fn pooled<T>(&self, f: impl FnOnce(&mut Connection) -> Result<T>) -> Result<T> {
        let pooled = lock(&self.readers).pop();
        let mut conn = match pooled {
            Some(conn) => conn,
            None => connect(&self.path)?,
        };
        let out = f(&mut conn);
        lock(&self.readers).push(conn);
        out
    }
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn connect(path: &Path) -> Result<Connection> {
    let conn = Connection::open(path)?;
    conn.busy_timeout(Duration::from_secs(5))?;
    conn.set_prepared_statement_cache_capacity(64);
    Ok(conn)
}

fn sql(n: u64) -> i64 {
    n.min(i64::MAX as u64) as i64
}
