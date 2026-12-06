use crate::child::Child;
use crate::ws::{ask, client, clients, hammer, one_and_many, push};
use crate::{ms, names, pct, Args};
use query_sync_server::wire::{Message, Request};
use query_sync_server::APP;
use serde_json::json;
use std::time::Instant;

const HITS: u64 = 100;
const QUERIES: usize = 100;

fn hits() -> Request {
    Request::Pull {
        scope: "big".into(),
        since: 0,
        queries: vec!["hit/".into()],
        pending: vec![],
    }
}

pub async fn records(a: &Args) {
    let (c, s, pushes, pulls, k) = (
        a.get("c", 10),
        a.get("s", 10),
        a.get("pushes", 10_000),
        a.get("pulls", 10_000),
        a.get("k", 100_000),
    );
    let server = Child::start();
    let url = &server.url;
    let users = names("w", c);
    let per = pushes / c;
    let (one, many) = one_and_many(url, &users, s, per, push).await;
    let keys: Vec<String> = (0..k.saturating_sub(HITS))
        .map(|j| format!("bulk/{j:07}"))
        .chain((0..HITS.min(k)).map(|j| format!("hit/{j:03}")))
        .collect();
    let mut app = client(url, APP).await;
    for (b, chunk) in keys.chunks(1000).enumerate() {
        let fill = Request::Push {
            scope: "big".into(),
            id: format!("fill-{b}"),
            changes: chunk.iter().map(|k| (k.clone(), Some(json!(1)))).collect(),
        };
        ask(&mut app, &fill).await;
    }
    let mut reader = client(url, &users[0]).await;
    let mut lat = Vec::new();
    for _ in 0..QUERIES {
        let start = Instant::now();
        let Message::Pulled { answers, .. } = ask(&mut reader, &hits()).await else {
            panic!("no pulled")
        };
        lat.push(start.elapsed().as_micros() as u64);
        assert_eq!(answers[0].1.len() as u64, HITS.min(k));
    }
    lat.sort_unstable();
    let pull = hammer(clients(url, &users).await, pulls / c, |_, _| hits()).await;
    println!(
        "c={c} s={s} pushes={} pulls={} k={k} push_one_per_s={one:.0} push_many_per_s={many:.0} pull_per_s={pull:.0} query_p50_ms={:.2} query_max_ms={:.2}",
        per * c,
        pulls / c * c,
        ms(pct(&lat, 50)),
        ms(pct(&lat, 100)),
    );
}
