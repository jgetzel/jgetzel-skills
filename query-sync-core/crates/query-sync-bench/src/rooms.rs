use crate::child::{footprint_kb, Child};
use crate::ws::{append, ask, client, push, seed, text, Make};
use crate::{ms, names, pct, Args, GRACE};
use futures_util::{SinkExt, StreamExt};
use query_sync_server::wire::{Message, Outcome, Request};
use serde_json::json;
use std::collections::HashMap;
use std::sync::Arc;
use std::time::{Duration, Instant};
use tokio::sync::Barrier;
use tokio::task::spawn_blocking;
use tokio::time::{sleep, sleep_until};
use tokio_tungstenite::tungstenite::Message as Frame;

const SLOW_READ: Duration = Duration::from_millis(200);
const LOAD_SCOPES: u64 = 4;

#[derive(Default)]
struct Seen {
    latencies: Vec<u64>,
    received: u64,
    newest: bool,
    drain_ms: u128,
}

struct Participant {
    url: String,
    me: String,
    room: String,
    fast: u64,
    sends: u64,
    period: Duration,
    phase: Duration,
    secs: u64,
    slow: bool,
    base: Instant,
    go: Arc<Barrier>,
    done: Arc<Barrier>,
}

async fn participant(p: Participant) -> Seen {
    let mut ws = client(&p.url, &p.me).await;
    let join = Request::Join {
        scope: p.room.clone(),
        value: json!([0, 0]),
    };
    let joined = ask(&mut ws, &join).await;
    assert!(matches!(joined, Message::Joined { .. }), "{joined:?}");
    p.go.wait().await;
    let end = Instant::now() + Duration::from_secs(p.secs);
    let (mut sink, mut stream) = ws.split();
    let (sends, period, phase, base, room) = (p.sends, p.period, p.phase, p.base, p.room);
    let mine = if p.slow { 0 } else { sends };
    let sender = tokio::spawn(async move {
        sleep(phase).await;
        let mut tick = tokio::time::interval(period);
        for counter in 1..=mine {
            tick.tick().await;
            let value = json!([counter, base.elapsed().as_micros() as u64]);
            let update = Request::Update {
                scope: room.clone(),
                counter,
                value,
            };
            sink.send(text(&update)).await.unwrap();
        }
        sink
    });
    let fast: Vec<String> = (0..p.fast).map(|i| format!("p{i}")).collect();
    let mut last: HashMap<String, u64> = HashMap::new();
    let mut seen = Seen::default();
    let deadline = sleep_until((end + GRACE).into());
    tokio::pin!(deadline);
    loop {
        if p.slow && Instant::now() < end {
            sleep(SLOW_READ).await;
        }
        let frame = tokio::select! {
            f = stream.next() => f,
            _ = &mut deadline => None,
        };
        let Some(Ok(frame)) = frame else { break };
        let Frame::Text(t) = frame else { continue };
        let Message::Room { changed, .. } = serde_json::from_str(&t).unwrap() else {
            continue;
        };
        let now = base.elapsed().as_micros() as u64;
        for (who, v) in changed {
            let (counter, at) = (v[0].as_u64().unwrap(), v[1].as_u64().unwrap());
            if counter > 0 {
                seen.received += 1;
                seen.latencies.push(now.saturating_sub(at));
            }
            last.insert(who, counter);
        }
        if fast.iter().all(|f| last.get(f) == Some(&sends)) {
            seen.newest = true;
            seen.drain_ms = Instant::now().saturating_duration_since(end).as_millis();
            break;
        }
    }
    p.done.wait().await;
    drop(sender.await.unwrap());
    seen
}

fn acked(m: Message) -> String {
    match m {
        Message::Appended { op, .. } => op,
        Message::Pushed {
            id,
            outcome: Outcome::Applied { .. },
            ..
        } => id,
        m => panic!("{m:?}"),
    }
}

struct Load {
    url: String,
    scope: String,
    per_s: f64,
    count: u64,
    base: Instant,
    go: Arc<Barrier>,
    make: Make,
}

async fn load(l: Load) -> Vec<u64> {
    let ws = client(&l.url, "l0").await;
    l.go.wait().await;
    let deadline = sleep_until(
        (Instant::now() + Duration::from_secs_f64(l.count as f64 / l.per_s) + GRACE).into(),
    );
    tokio::pin!(deadline);
    let (mut sink, mut stream) = ws.split();
    let (scope, per_s, count, base, make) = (l.scope, l.per_s, l.count, l.base, l.make);
    let sender = tokio::spawn(async move {
        let mut tick = tokio::time::interval(Duration::from_secs_f64(1.0 / per_s));
        for k in 0..count {
            tick.tick().await;
            let id = format!("{k}.{}", base.elapsed().as_micros());
            sink.send(text(&make(scope.clone(), id))).await.unwrap();
        }
        sink
    });
    let mut lat = Vec::new();
    while (lat.len() as u64) < count {
        let frame = tokio::select! {
            f = stream.next() => f,
            _ = &mut deadline => None,
        };
        let Some(Ok(frame)) = frame else { break };
        let Frame::Text(t) = frame else { continue };
        let id = acked(serde_json::from_str(&t).unwrap());
        let at: u64 = id.split_once('.').unwrap().1.parse().unwrap();
        lat.push((base.elapsed().as_micros() as u64).saturating_sub(at));
    }
    drop(sender.await.unwrap());
    lat
}

pub async fn rooms(a: &Args, default_rooms: u64, default_n: u64) {
    let (count, n, hz, secs, slow) = (
        a.get("rooms", default_rooms),
        a.get("n", default_n),
        a.get("r", 15),
        a.get("t", 10),
        a.get("slow", 0),
    );
    let server = Child::start();
    let users: Vec<String> = names("p", n).into_iter().chain(names("s", slow)).collect();
    let rooms = names("room", count);
    let members: Vec<String> = users.iter().cloned().chain(names("l", 1)).collect();
    for room in &rooms {
        seed(&server.url, room, &members).await;
    }
    let joins: Vec<(&String, usize)> = rooms
        .iter()
        .flat_map(|room| (0..users.len()).map(move |i| (room, i)))
        .collect();
    let loads = [
        (
            a.get("appends", 0),
            "appends",
            append as Make,
            names("appends", LOAD_SCOPES),
        ),
        (
            a.get("pushes", 0),
            "pushes",
            push,
            names("pushes", LOAD_SCOPES),
        ),
        (a.get("roomwrites", 0), "roomwrites", push, rooms.clone()),
    ];
    for (_, _, _, scopes) in &loads[..2] {
        for scope in scopes {
            seed(&server.url, scope, &names("l", 1)).await;
        }
    }
    let (cpu0, _) = server.usage();
    let period = Duration::from_secs_f64(1.0 / hz as f64);
    let sends = secs * hz;
    let loaders: usize = loads.iter().filter(|l| l.0 > 0).map(|l| l.3.len()).sum();
    let go = Arc::new(Barrier::new(joins.len() + loaders + 1));
    let done = Arc::new(Barrier::new(joins.len()));
    let base = Instant::now();
    let sampler = tokio::spawn(sample_mem(server.pid(), secs, go.clone()));
    let loading: Vec<_> = loads
        .iter()
        .filter(|l| l.0 > 0)
        .flat_map(|(rate, kind, make, scopes)| {
            let per_s = *rate as f64 / scopes.len() as f64;
            scopes
                .iter()
                .map(move |scope| (per_s, *kind, *make, scope.clone()))
        })
        .map(|(per_s, kind, make, scope)| {
            let task = tokio::spawn(load(Load {
                url: server.url.clone(),
                scope,
                per_s,
                count: (per_s * secs as f64) as u64,
                base,
                go: go.clone(),
                make,
            }));
            (kind, task)
        })
        .collect();
    let tasks: Vec<_> = joins
        .iter()
        .enumerate()
        .map(|(k, &(room, i))| {
            let is_slow = i as u64 >= n;
            let task = tokio::spawn(participant(Participant {
                url: server.url.clone(),
                me: users[i].clone(),
                room: room.clone(),
                fast: n,
                sends,
                period,
                phase: period * k as u32 / joins.len() as u32,
                secs,
                slow: is_slow,
                base,
                go: go.clone(),
                done: done.clone(),
            }));
            (is_slow, task)
        })
        .collect();
    let (mut fast, mut slow_seen) = (Vec::new(), Vec::new());
    for (is_slow, t) in tasks {
        let seen = t.await.unwrap();
        if is_slow {
            slow_seen.push(seen);
        } else {
            fast.push(seen);
        }
    }
    let mut acks: HashMap<&str, Vec<u64>> = HashMap::new();
    for (kind, t) in loading {
        acks.entry(kind).or_default().extend(t.await.unwrap());
    }
    let mut load_stats = String::new();
    for (rate, kind, _, _) in loads {
        let mut lat = acks.remove(kind).unwrap_or_default();
        lat.sort_unstable();
        load_stats += &format!(
            " {kind}={rate} {kind}_acked={} {kind}_p50_ms={:.1} {kind}_p99_ms={:.1}",
            lat.len(),
            ms(pct(&lat, 50)),
            ms(pct(&lat, 99))
        );
    }
    let (cpu1, mem) = server.usage();
    let [early, mid, late] = sampler.await.unwrap();
    let mut lat: Vec<u64> = fast.iter().flat_map(|s| s.latencies.clone()).collect();
    lat.sort_unstable();
    let sent = count * n * sends;
    println!(
        "rooms={count} n={n} r={hz} t={secs} slow={slow} sent={sent} expected={} received={} p50_ms={:.1} p99_ms={:.1} max_ms={:.1} fast_newest={} slow_received={} slow_newest={} slow_drain_ms={} cpu_s={:.2} mem_mb={:.1} mem_early_mb={:.1} mem_mid_mb={:.1} mem_late_mb={:.1}{load_stats}",
        sent * n,
        fast.iter().map(|s| s.received).sum::<u64>(),
        ms(pct(&lat, 50)),
        ms(pct(&lat, 99)),
        ms(pct(&lat, 100)),
        u8::from(fast.iter().all(|s| s.newest)),
        slow_seen.iter().map(|s| s.received).sum::<u64>(),
        u8::from(slow_seen.iter().all(|s| s.newest)),
        slow_seen.iter().map(|s| s.drain_ms).max().unwrap_or(0),
        cpu1 - cpu0,
        mem as f64 / 1024.0,
        early as f64 / 1024.0,
        mid as f64 / 1024.0,
        late as f64 / 1024.0,
    );
}

async fn sample_mem(pid: u32, secs: u64, go: Arc<Barrier>) -> [u64; 3] {
    go.wait().await;
    let start = Instant::now();
    let mut kb = [0; 3];
    for (i, at) in [0.1, 0.5, 0.9].into_iter().enumerate() {
        let at = start + Duration::from_secs_f64(secs as f64 * at);
        sleep(at.saturating_duration_since(Instant::now())).await;
        let now = spawn_blocking(move || footprint_kb(pid, "phys_footprint:").unwrap_or(0));
        kb[i] = now.await.unwrap();
    }
    kb
}
