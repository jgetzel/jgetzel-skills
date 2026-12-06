mod child;
mod conns;
mod records;
mod rooms;
mod streams;
#[path = "../../query-sync-sqlite/tests/common/temp_db.rs"]
mod temp_db;
mod ws;

use std::collections::HashMap;
use std::time::Duration;

const SECRET: &[u8] = b"bench secret";
const GRACE: Duration = Duration::from_secs(10);

struct Args(HashMap<String, String>);

impl Args {
    fn parse(args: &[String]) -> Args {
        let pairs = args.chunks(2).map(|p| match p {
            [k, v] if k.starts_with("--") => (k[2..].to_string(), v.clone()),
            _ => usage(),
        });
        Args(pairs.collect())
    }

    fn get(&self, key: &str, default: u64) -> u64 {
        self.0
            .get(key)
            .map_or(default, |v| v.parse().unwrap_or_else(|_| usage()))
    }
}

fn usage() -> ! {
    eprintln!("usage: query-sync-bench rooms|manyrooms|streams|records|conns [--key value]...");
    std::process::exit(2)
}

fn names(prefix: &str, n: u64) -> Vec<String> {
    (0..n).map(|i| format!("{prefix}{i}")).collect()
}

fn ms(us: u64) -> f64 {
    us as f64 / 1000.0
}

fn pct(sorted: &[u64], p: usize) -> u64 {
    sorted
        .get(sorted.len().saturating_sub(1) * p / 100)
        .copied()
        .unwrap_or(0)
}

#[tokio::main]
async fn main() {
    let report = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        report(info);
        std::process::exit(101)
    }));
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some((cmd, rest)) = args.split_first() else {
        usage()
    };
    match (cmd.as_str(), rest) {
        ("serve", [db]) => child::serve(db).await,
        ("rooms", _) => rooms::rooms(&Args::parse(rest), 1, 100).await,
        ("manyrooms", _) => rooms::rooms(&Args::parse(rest), 50, 20).await,
        ("streams", _) => streams::streams(&Args::parse(rest)).await,
        ("records", _) => records::records(&Args::parse(rest)).await,
        ("conns", _) => conns::conns(&Args::parse(rest)).await,
        _ => usage(),
    }
}
