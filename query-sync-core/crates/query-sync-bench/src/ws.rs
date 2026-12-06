use crate::{names, SECRET};
use futures_util::{SinkExt, StreamExt};
use query_sync_server::wire::{Message, Outcome, Request};
use query_sync_server::{mint, now_ms, APP};
use serde_json::json;
use std::sync::Arc;
use std::time::Instant;
use tokio::net::TcpStream;
use tokio::sync::Semaphore;
use tokio_tungstenite::tungstenite::Message as Frame;
use tokio_tungstenite::{connect_async, MaybeTlsStream, WebSocketStream};

const CONNECT_AT_ONCE: usize = 64;

pub type Ws = WebSocketStream<MaybeTlsStream<TcpStream>>;

pub fn text(r: &Request) -> Frame {
    Frame::Text(serde_json::to_string(r).unwrap().into())
}

pub async fn recv(ws: &mut Ws) -> Message {
    loop {
        if let Frame::Text(t) = ws.next().await.expect("open").expect("a frame") {
            return serde_json::from_str(&t).unwrap();
        }
    }
}

pub async fn ask(ws: &mut Ws, r: &Request) -> Message {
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

pub async fn client(url: &str, user: &str) -> Ws {
    static CONNECTING: Semaphore = Semaphore::const_new(CONNECT_AT_ONCE);
    let _turn = CONNECTING.acquire().await.unwrap();
    let (mut ws, _) = connect_async(url).await.unwrap();
    let token = mint(SECRET, user, now_ms() / 1000 + 3600);
    ws.send(text(&Request::Hello { token })).await.unwrap();
    let m = recv(&mut ws).await;
    assert!(matches!(m, Message::Welcome { .. }), "{m:?}");
    ws
}

pub async fn seed(url: &str, scope: &str, users: &[String]) {
    let mut app = client(url, APP).await;
    let changes = users
        .iter()
        .map(|u| (format!("members/{u}"), Some(json!(true))))
        .collect();
    let id = format!("seed-{scope}");
    let scope = scope.into();
    ask(&mut app, &Request::Push { scope, id, changes }).await;
}

pub type Make = fn(String, String) -> Request;

pub fn append(scope: String, op: String) -> Request {
    let payload = json!({ "op": op });
    Request::Append { scope, op, payload }
}

pub fn push(scope: String, id: String) -> Request {
    let changes = vec![(format!("k/{id}"), Some(json!(1)))];
    Request::Push { scope, id, changes }
}

pub async fn clients(url: &str, users: &[String]) -> Vec<Ws> {
    let mut out = Vec::new();
    for u in users {
        out.push(client(url, u).await);
    }
    out
}

pub async fn hammer<F>(wss: Vec<Ws>, per: u64, req: F) -> f64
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

pub fn op_at(make: Make, scope: String, i: usize, k: u64) -> Request {
    make(scope, format!("{i}-{k}"))
}

pub async fn one_and_many(url: &str, users: &[String], s: u64, per: u64, make: Make) -> (f64, f64) {
    for scope in ["one", "big"]
        .map(String::from)
        .into_iter()
        .chain(names("many", s))
    {
        seed(url, &scope, users).await;
    }
    let one = hammer(clients(url, users).await, per, move |i, k| {
        op_at(make, "one".into(), i, k)
    })
    .await;
    let many = hammer(clients(url, users).await, per, move |i, k| {
        op_at(make, format!("many{}", i as u64 % s), i, k)
    })
    .await;
    (one, many)
}
