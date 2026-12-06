#![allow(dead_code)]

use query_sync_core::records::Write;

pub fn put(id: &str, key: &str, v: &str) -> Write {
    Write {
        id: id.into(),
        changes: vec![(key.into(), Some(v.as_bytes().to_vec()))],
    }
}

pub fn del(id: &str, key: &str) -> Write {
    Write {
        id: id.into(),
        changes: vec![(key.into(), None)],
    }
}

pub fn accept(_: &Write, _: &dyn Fn(&str) -> Option<Vec<u8>>) -> Result<(), String> {
    Ok(())
}

pub fn strs(v: &[&str]) -> Vec<String> {
    v.iter().map(|s| s.to_string()).collect()
}
