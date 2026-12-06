use crate::child::{footprint_kb, Child};
use crate::ws::{append, ask, client, clients, hammer, one_and_many, op_at};
use crate::{names, Args};
use query_sync_server::wire::{Message, Request};
use std::time::Instant;

pub async fn streams(a: &Args) {
    let (c, s, appends, e) = (
        a.get("c", 10),
        a.get("s", 10),
        a.get("appends", 10_000),
        a.get("e", 100_000),
    );
    let server = Child::start();
    let url = &server.url;
    let users = names("a", c);
    let per = appends / c;
    let (one, many) = one_and_many(url, &users, s, per, append).await;
    let fill = hammer(clients(url, &users).await, e / c, |i, k| {
        op_at(append, "big".into(), i, k)
    })
    .await;
    let mut reader = client(url, &users[0]).await;
    let start = Instant::now();
    let (mut after, mut events) = (0, 0);
    loop {
        let subscribe = Request::Subscribe {
            scope: "big".into(),
            after,
        };
        let Message::Catchup {
            events: page, more, ..
        } = ask(&mut reader, &subscribe).await
        else {
            panic!("no catchup")
        };
        after = page.last().map_or(after, |e| e.seq);
        events += page.len();
        if !more {
            break;
        }
    }
    let catchup = start.elapsed();
    println!(
        "c={c} s={s} appends={} e={} append_one_per_s={one:.0} append_many_per_s={many:.0} fill_per_s={fill:.0} catchup_ms={:.1} catchup_events={events} server_peak_mb={:.1} bench_peak_mb={:.1}",
        per * c,
        e / c * c,
        catchup.as_secs_f64() * 1000.0,
        server.peak_kb() as f64 / 1024.0,
        footprint_kb(std::process::id(), "phys_footprint_peak:").unwrap_or(0) as f64 / 1024.0,
    );
}
