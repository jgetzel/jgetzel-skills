#[path = "../../../../tests/rng/mod.rs"]
mod rng;

use std::path::{Path, PathBuf};

pub use rng::Rng;

pub struct TempDb(PathBuf);

impl TempDb {
    pub fn new(name: &str) -> TempDb {
        let db = TempDb(std::env::temp_dir().join(format!("qss-{}-{name}.db", std::process::id())));
        db.remove();
        db
    }
    pub fn path(&self) -> &Path {
        &self.0
    }
    fn remove(&self) {
        for suffix in ["", "-journal", "-wal", "-shm"] {
            let mut p = self.0.clone().into_os_string();
            p.push(suffix);
            let _ = std::fs::remove_file(p);
        }
    }
}

impl Drop for TempDb {
    fn drop(&mut self) {
        self.remove();
    }
}
