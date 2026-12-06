use crate::child::Child;
use crate::ws::clients;
use crate::{names, Args};
use std::time::{Duration, Instant};
use tokio::time::sleep;

pub async fn conns(a: &Args) {
    let m = a.get("m", 1000);
    let server = Child::start();
    let settle = Duration::from_millis(500);
    sleep(settle).await;
    let (_, before) = server.usage();
    let start = Instant::now();
    let open = clients(&server.url, &names("c", m)).await;
    let connect = start.elapsed();
    sleep(settle).await;
    let (_, after) = server.usage();
    println!(
        "m={m} connect_ms={:.0} mem_before_mb={:.1} mem_after_mb={:.1} per_conn_kb={:.1}",
        connect.as_secs_f64() * 1000.0,
        before as f64 / 1024.0,
        after as f64 / 1024.0,
        after.saturating_sub(before) as f64 / m as f64,
    );
    drop(open);
}
