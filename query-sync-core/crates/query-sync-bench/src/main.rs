use futures_util::{SinkExt, StreamExt};
use query_sync_server::wire::{Message, Outcome, Request};
use query_sync_server::{members, mint, now_ms, Server, APP};
use serde_json::json;
use std::collections::HashMap;
use std::io::BufRead;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::time::{Duration, Instant};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{Barrier, Semaphore};
use tokio::time::{sleep, timeout_at};
use tokio_tungstenite::tungstenite::Message as Frame;
use tokio_tungstenite::{connect_async, MaybeTlsStream, WebSocketStream};

const SECRET: &[u8] = b"bench secret";
const SLOW_READ: Duration = Duration::from_millis(200);
const GRACE: Duration = Duration::from_secs(10);
const LOAD_SCOPES: u64 = 4;
const CONNECT_AT_ONCE: usize = 64;
const HITS: u64 = 100;
const QUERIES: usize = 100;

type Ws = WebSocketStream<MaybeTlsStream<TcpStream>>;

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

struct Child {
    proc: std::process::Child,
    url: String,
    db: PathBuf,
}

impl Child {
    fn start() -> Child {
        let db = std::env::temp_dir().join(format!("qsc-bench-{}.db", std::process::id()));
        let mut proc = Command::new(std::env::current_exe().unwrap())
            .arg("serve")
            .arg(&db)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut addr = String::new();
        std::io::BufReader::new(proc.stdout.take().unwrap())
            .read_line(&mut addr)
            .unwrap();
        Child {
            proc,
            url: format!("ws://{}", addr.trim()),
            db,
        }
    }

    fn usage(&self) -> (f64, u64) {
        let out = Command::new("ps")
            .args(["-o", "time=,rss=", "-p", &self.proc.id().to_string()])
            .output()
            .unwrap();
        let out = String::from_utf8(out.stdout).unwrap();
        let mut fields = out.split_whitespace();
        let cpu = fields
            .next()
            .unwrap()
            .split(':')
            .fold(0.0, |a, x| a * 60.0 + x.parse::<f64>().unwrap());
        let rss = fields.next().unwrap().parse().unwrap();
        (cpu, self.footprint_kb().unwrap_or(rss))
    }

    fn footprint_kb(&self) -> Option<u64> {
        let pid = self.proc.id().to_string();
        let out = Command::new("footprint").args(["-p", &pid]).output().ok()?;
        let out = String::from_utf8(out.stdout).ok()?;
        let mut fields = out.split("Footprint: ").nth(1)?.split_whitespace();
        let n: f64 = fields.next()?.parse().ok()?;
        let kb = match fields.next()? {
            "B" => n / 1024.0,
            "KB" => n,
            "MB" => n * 1024.0,
            "GB" => n * 1024.0 * 1024.0,
            _ => return None,
        };
        Some(kb as u64)
    }
}

impl Drop for Child {
    fn drop(&mut self) {
        let _ = self.proc.kill();
        let _ = self.proc.wait();
        for suffix in ["", "-wal", "-shm"] {
            let mut p = self.db.clone().into_os_string();
            p.push(suffix);
            let _ = std::fs::remove_file(p);
        }
    }
}

async fn serve(db: &str) {
    let server = Server::new(db.as_ref(), SECRET.to_vec(), members).unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    println!("{}", listener.local_addr().unwrap());
    tokio::spawn(server.run(listener));
    let _ =
        tokio::task::spawn_blocking(|| std::io::copy(&mut std::io::stdin(), &mut std::io::sink()))
            .await;
}

fn text(r: &Request) -> Frame {
    Frame::Text(serde_json::to_string(r).unwrap().into())
}

async fn recv(ws: &mut Ws) -> Message {
    loop {
        if let Frame::Text(t) = ws.next().await.expect("open").expect("a frame") {
            return serde_json::from_str(&t).unwrap();
        }
    }
}

async fn ask(ws: &mut Ws, r: &Request) -> Message {
    ws.send(text(r)).await.unwrap();
    let m = recv(ws).await;
    assert!(
        !matches!(
            m,
            Message::Denied { .. }
                | Message::Pushed {
                    outcome: Outcome::Refused { .. },
                    ..
                }
        ),
        "{m:?}"
    );
    m
}

async fn client(url: &str, user: &str) -> Ws {
    static CONNECTING: Semaphore = Semaphore::const_new(CONNECT_AT_ONCE);
    let _turn = CONNECTING.acquire().await.unwrap();
    let (mut ws, _) = connect_async(url).await.unwrap();
    let token = mint(SECRET, user, now_ms() / 1000 + 3600);
    ws.send(text(&Request::Hello { token })).await.unwrap();
    let m = recv(&mut ws).await;
    assert!(matches!(m, Message::Welcome { .. }), "{m:?}");
    ws
}

async fn seed(url: &str, scope: &str, users: &[String]) {
    let mut app = client(url, APP).await;
    let changes = users
        .iter()
        .map(|u| (format!("members/{u}"), Some(json!(true))))
        .collect();
    let id = format!("seed-{scope}");
    let scope = scope.into();
    ask(&mut app, &Request::Push { scope, id, changes }).await;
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
    let deadline = (end + GRACE).into();
    loop {
        if p.slow && Instant::now() < end {
            sleep(SLOW_READ).await;
        }
        let Ok(Some(Ok(frame))) = timeout_at(deadline, stream.next()).await else {
            break;
        };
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
    drop(sender.await.unwrap());
    seen
}

type Make = fn(String, String) -> Request;

fn append(scope: String, op: String) -> Request {
    let payload = json!({ "op": op });
    Request::Append { scope, op, payload }
}

fn push(scope: String, id: String) -> Request {
    let changes = vec![(format!("k/{id}"), Some(json!(1)))];
    Request::Push { scope, id, changes }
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
    let deadline =
        (Instant::now() + Duration::from_secs_f64(l.count as f64 / l.per_s) + GRACE).into();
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
        let Ok(Some(Ok(frame))) = timeout_at(deadline, stream.next()).await else {
            break;
        };
        let Frame::Text(t) = frame else { continue };
        let id = acked(serde_json::from_str(&t).unwrap());
        let at: u64 = id.split_once('.').unwrap().1.parse().unwrap();
        lat.push((base.elapsed().as_micros() as u64).saturating_sub(at));
    }
    drop(sender.await.unwrap());
    lat
}

async fn rooms(a: &Args, default_rooms: u64, default_n: u64) {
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
    let go = Arc::new(Barrier::new(joins.len() + loaders));
    let base = Instant::now();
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
    let mut lat: Vec<u64> = fast.iter().flat_map(|s| s.latencies.clone()).collect();
    lat.sort_unstable();
    let sent = count * n * sends;
    println!(
        "rooms={count} n={n} r={hz} t={secs} slow={slow} sent={sent} expected={} received={} p50_ms={:.1} p99_ms={:.1} max_ms={:.1} fast_newest={} slow_received={} slow_newest={} slow_drain_ms={} cpu_s={:.2} mem_mb={:.1}{load_stats}",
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
    );
}

async fn clients(url: &str, users: &[String]) -> Vec<Ws> {
    let mut out = Vec::new();
    for u in users {
        out.push(client(url, u).await);
    }
    out
}

async fn hammer<F>(wss: Vec<Ws>, per: u64, req: F) -> f64
where
    F: Fn(usize, u64) -> Request + Send + Sync + 'static,
{
    let total = wss.len() as u64 * per;
    let req = Arc::new(req);
    let start = Instant::now();
    let tasks: Vec<_> = wss
        .into_iter()
        .enumerate()
        .map(|(i, mut ws)| {
            let req = req.clone();
            tokio::spawn(async move {
                for k in 0..per {
                    ask(&mut ws, &req(i, k)).await;
                }
            })
        })
        .collect();
    for t in tasks {
        t.await.unwrap();
    }
    total as f64 / start.elapsed().as_secs_f64()
}

fn append_at(scope: String, i: usize, k: u64) -> Request {
    append(scope, format!("{i}-{k}"))
}

async fn streams(a: &Args) {
    let (c, s, appends, e) = (
        a.get("c", 10),
        a.get("s", 10),
        a.get("appends", 10_000),
        a.get("e", 100_000),
    );
    let server = Child::start();
    let url = &server.url;
    let users = names("a", c);
    for scope in ["one", "big"]
        .map(String::from)
        .into_iter()
        .chain(names("many", s))
    {
        seed(url, &scope, &users).await;
    }
    let per = appends / c;
    let one = hammer(clients(url, &users).await, per, |i, k| {
        append_at("one".into(), i, k)
    })
    .await;
    let many = hammer(clients(url, &users).await, per, move |i, k| {
        append_at(format!("many{}", i as u64 % s), i, k)
    })
    .await;
    let fill = hammer(clients(url, &users).await, e / c, |i, k| {
        append_at("big".into(), i, k)
    })
    .await;
    let mut reader = client(url, &users[0]).await;
    let start = Instant::now();
    let subscribe = Request::Subscribe {
        scope: "big".into(),
        after: 0,
    };
    let Message::Catchup { events, .. } = ask(&mut reader, &subscribe).await else {
        panic!("no catchup")
    };
    let catchup = start.elapsed();
    println!(
        "c={c} s={s} appends={} e={} append_one_per_s={one:.0} append_many_per_s={many:.0} fill_per_s={fill:.0} catchup_ms={:.1} catchup_events={}",
        per * c,
        e / c * c,
        catchup.as_secs_f64() * 1000.0,
        events.len(),
    );
}

fn push_at(scope: String, i: usize, k: u64) -> Request {
    push(scope, format!("{i}-{k}"))
}

fn hits() -> Request {
    Request::Pull {
        scope: "big".into(),
        since: 0,
        queries: vec!["hit/".into()],
        pending: vec![],
    }
}

async fn records(a: &Args) {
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
    for scope in ["one", "big"]
        .map(String::from)
        .into_iter()
        .chain(names("many", s))
    {
        seed(url, &scope, &users).await;
    }
    let per = pushes / c;
    let one = hammer(clients(url, &users).await, per, |i, k| {
        push_at("one".into(), i, k)
    })
    .await;
    let many = hammer(clients(url, &users).await, per, move |i, k| {
        push_at(format!("many{}", i as u64 % s), i, k)
    })
    .await;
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

async fn conns(a: &Args) {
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
        ("serve", [db]) => serve(db).await,
        ("rooms", _) => rooms(&Args::parse(rest), 1, 100).await,
        ("manyrooms", _) => rooms(&Args::parse(rest), 50, 20).await,
        ("streams", _) => streams(&Args::parse(rest)).await,
        ("records", _) => records(&Args::parse(rest)).await,
        ("conns", _) => conns(&Args::parse(rest)).await,
        _ => usage(),
    }
}
