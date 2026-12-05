pub mod records;
pub mod stream;

use rusqlite::{Connection, Result};
use std::path::Path;
use std::time::Duration;

const SCHEMA: &str = "
PRAGMA journal_mode = WAL;
CREATE TABLE IF NOT EXISTS record_scopes (
    scope TEXT PRIMARY KEY,
    cursor INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS records (
    scope TEXT NOT NULL,
    key TEXT NOT NULL,
    cursor INTEGER NOT NULL,
    value BLOB,
    PRIMARY KEY (scope, key)
);
CREATE TABLE IF NOT EXISTS record_writes (
    scope TEXT NOT NULL,
    id TEXT NOT NULL,
    cursor INTEGER,
    refused TEXT,
    PRIMARY KEY (scope, id)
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
CREATE TABLE IF NOT EXISTS stream_ops (
    scope TEXT NOT NULL,
    op TEXT NOT NULL,
    seq INTEGER NOT NULL,
    at_ms INTEGER NOT NULL,
    PRIMARY KEY (scope, op)
) WITHOUT ROWID;
";

fn open(path: &Path) -> Result<Connection> {
    let conn = Connection::open(path)?;
    conn.busy_timeout(Duration::from_secs(5))?;
    conn.execute_batch(SCHEMA)?;
    Ok(conn)
}

fn sql(n: u64) -> i64 {
    n.min(i64::MAX as u64) as i64
}
