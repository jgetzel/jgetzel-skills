#[path = "../../query-sync-sqlite/tests/common/temp_db.rs"]
mod temp_db;

use futures_util::{SinkExt, StreamExt};
use query_sync_server::wire::{Kind, Message, Outcome, Request};
use query_sync_server::{
    members, mint, now_ms, Action, Policy, Server, APP, MAX_MESSAGE, MAX_SCOPES, QUEUE,
    ROOM_TIMEOUT_MS,
};
use serde_json::{json, Value};
use std::sync::Arc;
use std::time::Duration;
use temp_db::TempDb;
use tokio::net::{TcpListener, TcpStream};
use tokio_tungstenite::tungstenite::Message as Frame;
use tokio_tungstenite::{connect_async, MaybeTlsStream, WebSocketStream};

const SECRET: &[u8] = b"test secret";

type Ws = WebSocketStream<MaybeTlsStream<TcpStream>>;

struct Env {
    server: Arc<Server>,
    url: String,
    db: TempDb,
}

async fn start(name: &str, scope: &str, users: &[&str]) -> Env {
    start_with(name, scope, users, members).await
}

async fn start_with(name: &str, scope: &str, users: &[&str], policy: Policy) -> Env {
    let db = TempDb::new(&format!("server-{name}"));
    let server = Server::new(db.path(), SECRET.to_vec(), policy).unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let url = format!("ws://{}", listener.local_addr().unwrap());
    tokio::spawn(server.clone().run(listener));
    let env = Env { server, url, db };
    let users: Vec<String> = users.iter().map(|u| u.to_string()).collect();
    admit(&env, scope, &users).await;
    env
}

impl Env {
    async fn client(&self, user: &str) -> Client {
        let mut c = Client(hello(&self.url, mint(SECRET, user, now_ms() / 1000 + 60)).await);
        assert_eq!(c.next().await, Message::Welcome { user: user.into() });
        c
    }
}

async fn hello(url: &str, token: String) -> Ws {
    let (mut ws, _) = connect_async(url).await.unwrap();
    let hello = serde_json::to_string(&Request::Hello { token }).unwrap();
    ws.send(Frame::Text(hello.into())).await.unwrap();
    ws
}

struct Client(Ws);

fn is_reply(m: &Message) -> bool {
    !matches!(
        m,
        Message::Hint { .. }
            | Message::Event { .. }
            | Message::Room { .. }
            | Message::Revoked { .. }
    )
}

impl Client {
    async fn send(&mut self, r: Request) {
        let text = serde_json::to_string(&r).unwrap();
        self.0.send(Frame::Text(text.into())).await.unwrap();
    }

    async fn next(&mut self) -> Message {
        self.recv().await.expect("an open connection")
    }

    async fn recv(&mut self) -> Option<Message> {
        let deadline = tokio::time::Instant::now() + Duration::from_secs(10);
        loop {
            match tokio::time::timeout_at(deadline, self.0.next())
                .await
                .expect("a message within 10 s")
            {
                Some(Ok(Frame::Text(t))) => return Some(serde_json::from_str(&t).unwrap()),
                Some(Ok(Frame::Close(_))) | Some(Err(_)) | None => return None,
                Some(Ok(_)) => {}
            }
        }
    }

    async fn until(&mut self, f: impl Fn(&Message) -> bool) -> Message {
        loop {
            let m = self.next().await;
            if f(&m) {
                return m;
            }
        }
    }

    async fn left_soon(&mut self, user: &str) {
        let left =
            self.until(|m| matches!(m, Message::Room { left, .. } if left == &[user.to_string()]));
        tokio::time::timeout(Duration::from_secs(2), left)
            .await
            .expect("a leave well before the room timeout");
    }

    async fn ask(&mut self, r: Request) -> Message {
        self.send(r).await;
        self.until(is_reply).await
    }
}

fn push(scope: &str, id: &str, key: &str, value: Option<Value>) -> Request {
    Request::Push {
        scope: scope.into(),
        id: id.into(),
        changes: vec![(key.into(), value)],
    }
}

fn pull(scope: &str, since: u64, pending: &[&str]) -> Request {
    Request::Pull {
        scope: scope.into(),
        since,
        queries: vec!["doc/".into()],
        pending: pending.iter().map(|p| p.to_string()).collect(),
    }
}

fn append(scope: &str, op: &str) -> Request {
    Request::Append {
        scope: scope.into(),
        op: op.into(),
        payload: json!(op),
    }
}

fn join(scope: &str, value: Value) -> Request {
    Request::Join {
        scope: scope.into(),
        value,
    }
}

fn watch(scope: &str) -> Request {
    Request::Watch {
        scope: scope.into(),
    }
}

fn subscribe(scope: &str, after: u64) -> Request {
    Request::Subscribe {
        scope: scope.into(),
        after,
    }
}

fn cursor(m: &Message) -> u64 {
    match m {
        Message::Pulled { cursor, .. } => *cursor,
        Message::Pushed {
            outcome: Outcome::Applied { cursor },
            ..
        } => *cursor,
        m => panic!("no cursor in {m:?}"),
    }
}

fn applied(m: &Message) {
    assert!(
        matches!(
            m,
            Message::Pushed {
                outcome: Outcome::Applied { .. },
                ..
            }
        ),
        "{m:?}"
    );
}

fn answer(m: &Message) -> Vec<(String, Value)> {
    match m {
        Message::Pulled { answers, .. } => answers.iter().flat_map(|(_, a)| a.clone()).collect(),
        m => panic!("not a pull: {m:?}"),
    }
}

fn seq(m: &Message) -> u64 {
    match m {
        Message::Event { event, .. } => event.seq,
        Message::Appended { seq, .. } => *seq,
        m => panic!("no seq in {m:?}"),
    }
}

fn room_of(m: &Message) -> (Vec<(String, Value)>, Vec<String>) {
    match m {
        Message::Room { changed, left, .. } => (changed.clone(), left.clone()),
        Message::Joined { state, .. } => (state.clone(), vec![]),
        m => panic!("not room state: {m:?}"),
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn two_users_see_each_others_record_changes_after_a_hint() {
    let env = start("two-users", "space", &["ann", "bob"]).await;
    let mut ann = env.client("ann").await;
    let mut bob = env.client("bob").await;
    assert_eq!(
        bob.ask(watch("space")).await,
        Message::Watching {
            scope: "space".into()
        }
    );
    let before = cursor(&bob.ask(pull("space", 0, &[])).await);

    let pushed = ann
        .ask(push("space", "w1", "doc/layout", Some(json!({"x": 1}))))
        .await;
    let c = cursor(&pushed);
    assert_eq!(
        bob.next().await,
        Message::Hint {
            scope: "space".into(),
            cursor: c
        }
    );

    let after = bob.ask(pull("space", before, &[])).await;
    assert_eq!(cursor(&after), c);
    assert_eq!(answer(&after), vec![("doc/layout".into(), json!({"x": 1}))]);
}

#[tokio::test(flavor = "multi_thread")]
async fn a_lost_hint_loses_nothing() {
    let env = start("lost-hint", "space", &["ann", "bob"]).await;
    let mut ann = env.client("ann").await;
    let mut bob = env.client("bob").await;
    bob.ask(watch("space")).await;
    let before = cursor(&bob.ask(pull("space", 0, &[])).await);
    drop(bob);

    ann.ask(push("space", "w1", "doc/title", Some(json!("A"))))
        .await;
    let last = cursor(
        &ann.ask(push("space", "w2", "doc/title", Some(json!("C"))))
            .await,
    );

    let mut bob = env.client("bob").await;
    let caught = bob.ask(pull("space", before, &[])).await;
    assert_eq!(cursor(&caught), last);
    assert_eq!(answer(&caught), vec![("doc/title".into(), json!("C"))]);
}

#[tokio::test(flavor = "multi_thread")]
async fn a_retried_write_after_a_dropped_connection_is_applied_once() {
    let env = start("retry-write", "space", &["ann", "bob"]).await;
    let mut bob = env.client("bob").await;
    let seeded = cursor(&bob.ask(pull("space", 0, &[])).await);

    let mut lost = env.client("ann").await;
    lost.send(push("space", "w1", "doc/n", Some(json!(1))))
        .await;
    drop(lost);
    while cursor(&bob.ask(pull("space", 0, &[])).await) == seeded {
        tokio::time::sleep(Duration::from_millis(10)).await;
    }

    let mut ann = env.client("ann").await;
    let retried = ann.ask(push("space", "w1", "doc/n", Some(json!(2)))).await;
    assert_eq!(cursor(&retried), seeded + 1);
    let p = ann.ask(pull("space", 0, &["w1"])).await;
    assert_eq!(cursor(&p), seeded + 1);
    assert_eq!(answer(&p), vec![("doc/n".into(), json!(1))]);
    match p {
        Message::Pulled { acks, .. } => {
            assert_eq!(
                acks,
                vec![("w1".into(), Outcome::Applied { cursor: seeded + 1 })]
            )
        }
        m => panic!("{m:?}"),
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn a_retried_append_after_a_dropped_connection_is_applied_once() {
    let env = start("retry-append", "feed", &["ann", "bob"]).await;
    let mut bob = env.client("bob").await;
    bob.ask(subscribe("feed", 0)).await;

    let mut lost = env.client("ann").await;
    lost.send(append("feed", "o1")).await;
    drop(lost);
    assert_eq!(seq(&bob.next().await), 1);

    let mut ann = env.client("ann").await;
    assert_eq!(seq(&ann.ask(append("feed", "o1")).await), 1);
    assert_eq!(seq(&ann.ask(append("feed", "o2")).await), 2);
    match bob.next().await {
        Message::Event { event, .. } => assert_eq!((event.seq, event.op), (2, "o2".into())),
        m => panic!("{m:?}"),
    }
    match bob.ask(subscribe("feed", 0)).await {
        Message::Catchup { events, .. } => assert_eq!(events.len(), 2),
        m => panic!("{m:?}"),
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn a_stream_reader_that_reconnects_misses_nothing_and_sees_no_duplicate() {
    let env = start("reconnect", "feed", &["ann", "bob"]).await;
    const N: u64 = 200;
    let mut bob = env.client("bob").await;
    bob.ask(subscribe("feed", 0)).await;
    let mut ann = env.client("ann").await;
    let writer = tokio::spawn(async move {
        for i in 1..=N {
            assert_eq!(seq(&ann.ask(append("feed", &format!("o{i}"))).await), i);
        }
    });

    let mut seen = Vec::new();
    while seen.len() < 50 {
        seen.push(seq(&bob.next().await));
    }
    drop(bob);
    let mut bob = env.client("bob").await;
    match bob.ask(subscribe("feed", *seen.last().unwrap())).await {
        Message::Catchup { events, .. } => seen.extend(events.iter().map(|e| e.seq)),
        m => panic!("{m:?}"),
    }
    while *seen.last().unwrap() < N {
        seen.push(seq(&bob.next().await));
    }
    writer.await.unwrap();
    assert_eq!(seen, (1..=N).collect::<Vec<_>>());
}

#[tokio::test(flavor = "multi_thread")]
async fn revocation_ends_live_subscriptions_and_the_room_session_and_refuses_catch_up_pull_and_join(
) {
    let env = start("revoke", "s", &["ann", "bob"]).await;
    let mut bob = env.client("bob").await;
    assert!(matches!(
        bob.ask(watch("s")).await,
        Message::Watching { .. }
    ));
    assert!(matches!(
        bob.ask(subscribe("s", 0)).await,
        Message::Catchup { .. }
    ));
    assert!(matches!(
        bob.ask(join("s", json!(0))).await,
        Message::Joined { .. }
    ));
    let mut ann = env.client("ann").await;
    ann.ask(join("s", json!(0))).await;

    let mut app = env.client(APP).await;
    app.ask(push("s", "revoke-bob", "members/bob", None)).await;
    assert_eq!(
        bob.until(|m| !matches!(m, Message::Room { .. })).await,
        Message::Revoked { scope: "s".into() }
    );
    ann.left_soon("bob").await;

    ann.ask(append("s", "after")).await;
    ann.ask(push("s", "w-after", "doc/x", Some(json!(1)))).await;
    ann.send(Request::Update {
        scope: "s".into(),
        counter: 1,
        value: json!(1),
    })
    .await;
    ann.ask(watch("s")).await;
    env.server.tick(now_ms()).await;

    bob.send(pull("s", 0, &[])).await;
    assert!(matches!(bob.next().await, Message::Denied { .. }));
    bob.send(subscribe("s", 0)).await;
    assert!(matches!(bob.next().await, Message::Denied { .. }));
    bob.send(join("s", json!(0))).await;
    assert!(matches!(bob.next().await, Message::Denied { .. }));
    bob.send(watch("s")).await;
    assert!(matches!(bob.next().await, Message::Denied { .. }));
}

#[tokio::test(flavor = "multi_thread")]
async fn a_slow_room_viewer_receives_coalesced_latest_state_and_server_memory_stays_bounded() {
    let env = start("slow", "hall", &["ann", "bob"]).await;
    let mut bob = env.client("bob").await;
    bob.ask(join("hall", json!(0))).await;
    let mut ann = env.client("ann").await;
    ann.ask(join("hall", json!(0))).await;

    const UPDATES: u64 = 400;
    let big = "x".repeat(128 * 1024);
    for i in 1..=UPDATES {
        ann.send(Request::Update {
            scope: "hall".into(),
            counter: i,
            value: json!([i, big]),
        })
        .await;
        ann.ask(watch("hall")).await;
        env.server.tick(now_ms()).await;
        assert!(env.server.backlog().await <= 3 * QUEUE);
    }

    let mut received = 0;
    let latest = loop {
        let (changed, _) = room_of(&bob.next().await);
        received += 1;
        if let Some((_, v)) = changed.iter().find(|(p, _)| p == "ann") {
            if v[0] == json!(UPDATES) {
                break v[0].clone();
            }
        }
    };
    assert_eq!(latest, json!(UPDATES));
    assert!(
        received < UPDATES / 2,
        "{received} messages for {UPDATES} updates"
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_join_gets_current_room_state() {
    let env = start("join", "hall", &["ann", "bob"]).await;
    let mut ann = env.client("ann").await;
    ann.ask(join("hall", json!("door"))).await;
    ann.send(Request::Update {
        scope: "hall".into(),
        counter: 1,
        value: json!("desk"),
    })
    .await;
    ann.ask(watch("hall")).await;

    let mut bob = env.client("bob").await;
    let joined = bob.ask(join("hall", json!("door"))).await;
    assert_eq!(
        room_of(&joined).0,
        vec![("ann".into(), json!("desk")), ("bob".into(), json!("door"))]
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_stale_room_update_cannot_overwrite_a_newer_one() {
    let env = start("stale", "hall", &["ann", "bob"]).await;
    let mut ann = env.client("ann").await;
    ann.ask(join("hall", json!(0))).await;
    let mut bob = env.client("bob").await;
    bob.ask(join("hall", json!(0))).await;
    let mut seen = Vec::new();
    for (counter, value) in [(2, 2), (1, 1), (3, 3)] {
        let update = Request::Update {
            scope: "hall".into(),
            counter,
            value: json!(value),
        };
        bob.send(update).await;
        tokio::time::sleep(Duration::from_millis(100)).await;
    }
    while seen.last() != Some(&json!(3)) {
        let (changed, _) = room_of(&ann.until(|m| matches!(m, Message::Room { .. })).await);
        seen.extend(
            changed
                .into_iter()
                .filter(|(p, _)| p == "bob")
                .map(|(_, v)| v),
        );
    }
    assert!(!seen.contains(&json!(1)), "{seen:?}");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_disconnect_is_seen_by_the_others_as_a_leave() {
    let env = start("leave", "hall", &["ann", "bob"]).await;
    let mut ann = env.client("ann").await;
    ann.ask(join("hall", json!(0))).await;
    let mut bob = env.client("bob").await;
    bob.ask(join("hall", json!(0))).await;
    ann.until(
        |m| matches!(m, Message::Room { changed, .. } if changed.iter().any(|(p, _)| p == "bob")),
    )
    .await;
    drop(bob);
    ann.left_soon("bob").await;
}

#[tokio::test(flavor = "multi_thread")]
async fn a_silent_participant_expires_on_timeout() {
    let env = start("expire", "hall", &["ann", "bob"]).await;
    let mut ann = env.client("ann").await;
    ann.ask(join("hall", json!(0))).await;
    let mut bob = env.client("bob").await;
    bob.ask(join("hall", json!(0))).await;
    let server = env.server.clone();
    let ticker = tokio::spawn(async move {
        loop {
            server.tick(now_ms() + ROOM_TIMEOUT_MS + 1000).await;
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
    });
    bob.until(|m| matches!(m, Message::Room { left, .. } if left.contains(&"ann".to_string())))
        .await;
    ticker.abort();
}

async fn refused(url: &str, token: String) {
    let mut ws = hello(url, token).await;
    loop {
        match ws.next().await {
            Some(Ok(Frame::Text(t))) => panic!("accepted: {t}"),
            Some(Ok(Frame::Close(_))) | None | Some(Err(_)) => return,
            Some(Ok(_)) => {}
        }
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn an_expired_or_forged_token_is_refused() {
    let env = start("tokens", "s", &["ann"]).await;
    let now_s = now_ms() / 1000;
    refused(&env.url, mint(SECRET, "ann", now_s - 1)).await;
    refused(&env.url, mint(b"another secret", "ann", now_s + 60)).await;
    refused(
        &env.url,
        mint(SECRET, "ann", now_s + 60).replacen("ann", "bob", 1),
    )
    .await;
    refused(&env.url, "garbage".into()).await;
    env.client("ann").await;
}

#[tokio::test(flavor = "multi_thread")]
async fn a_non_members_push_is_denied_and_not_remembered() {
    let env = start("nonmember", "s", &[]).await;
    let mut eve = env.client("eve").await;
    assert!(matches!(
        eve.ask(push("s", "w-eve", "doc/x", Some(json!(1)))).await,
        Message::Denied { .. }
    ));
    let mut app = env.client(APP).await;
    app.ask(push("s", "admit-eve", "members/eve", Some(json!(true))))
        .await;
    applied(&eve.ask(push("s", "w-eve", "doc/x", Some(json!(1)))).await);
}

#[tokio::test(flavor = "multi_thread")]
async fn only_the_app_writes_membership_by_default() {
    let env = start("membership", "s", &["ann"]).await;
    let mut ann = env.client("ann").await;
    for (id, key, v) in [
        ("add-eve", "members/eve", Some(json!(true))),
        ("drop-ann", "members/ann", None),
    ] {
        assert!(matches!(
            ann.ask(push("s", id, key, v)).await,
            Message::Pushed {
                outcome: Outcome::Refused { .. },
                ..
            }
        ));
    }
    applied(&ann.ask(push("s", "doc", "doc/x", Some(json!(1)))).await);
    let mut app = env.client(APP).await;
    applied(
        &app.ask(push("s", "app-add-eve", "members/eve", Some(json!(true))))
            .await,
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_message_over_the_size_limit_closes_the_connection() {
    let env = start("size-limit", "s", &["ann"]).await;
    let mut ann = env.client("ann").await;
    let fits = "x".repeat(MAX_MESSAGE / 2);
    assert!(matches!(
        ann.ask(push("s", "fits", "doc/x", Some(json!(fits)))).await,
        Message::Pushed { .. }
    ));
    let big = "x".repeat(MAX_MESSAGE);
    let req = serde_json::to_string(&push("s", "big", "doc/x", Some(json!(big)))).unwrap();
    let _ = ann.0.send(Frame::Text(req.into())).await;
    closed(&mut ann).await;
}

async fn closed(c: &mut Client) {
    if let Some(m) = c.recv().await {
        panic!("answered instead of closing: {m:?}");
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn a_store_error_closes_the_connection_instead_of_answering_denied() {
    let env = start("store-error", "s", &["ann"]).await;
    let db = rusqlite::Connection::open(env.db.path()).unwrap();

    db.execute_batch("DROP TABLE stream_events").unwrap();
    let mut ann = env.client("ann").await;
    ann.send(append("s", "o1")).await;
    closed(&mut ann).await;

    db.execute_batch("DROP TABLE record_dedup").unwrap();
    let mut ann = env.client("ann").await;
    ann.send(push("s", "w1", "doc/x", Some(json!(1)))).await;
    closed(&mut ann).await;

    db.execute_batch("DROP TABLE records").unwrap();
    let mut ann = env.client("ann").await;
    ann.send(join("s", json!(0))).await;
    closed(&mut ann).await;
}

fn unless_banned(
    user: &str,
    scope: &str,
    action: Action,
    get: &dyn Fn(&str) -> Option<Vec<u8>>,
) -> bool {
    members(user, scope, action, get) && get(&format!("banned/{user}")).is_none()
}

#[tokio::test(flavor = "multi_thread")]
async fn revocation_follows_any_key_the_policy_read() {
    let env = start_with("any-key", "s", &["ann", "bob"], unless_banned).await;
    let mut bob = env.client("bob").await;
    bob.ask(watch("s")).await;
    bob.ask(subscribe("s", 0)).await;
    bob.ask(join("s", json!(0))).await;
    let mut ann = env.client("ann").await;

    let c = cursor(&ann.ask(push("s", "w1", "doc/x", Some(json!(1)))).await);
    assert_eq!(
        bob.until(|m| !matches!(m, Message::Room { .. })).await,
        Message::Hint {
            scope: "s".into(),
            cursor: c
        }
    );

    ann.ask(push("s", "ban", "banned/bob", Some(json!(true))))
        .await;
    assert_eq!(
        bob.until(|m| !matches!(m, Message::Room { .. })).await,
        Message::Revoked { scope: "s".into() }
    );
    assert!(matches!(
        bob.ask(pull("s", 0, &[])).await,
        Message::Denied { .. }
    ));

    ann.ask(push("s", "unban", "banned/bob", None)).await;
    assert!(matches!(
        bob.ask(pull("s", 0, &[])).await,
        Message::Pulled { .. }
    ));
}

async fn admit(env: &Env, scope: &str, users: &[String]) {
    let mut app = env.client(APP).await;
    let changes = users
        .iter()
        .map(|u| (format!("members/{u}"), Some(json!(true))))
        .collect();
    let admitted = app
        .ask(Request::Push {
            scope: scope.into(),
            id: format!("admit-{}", users.join(",")),
            changes,
        })
        .await;
    applied(&admitted);
}

fn names(prefix: &str, n: usize) -> Vec<String> {
    (0..n).map(|i| format!("{prefix}{i}")).collect()
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn concurrent_writers_on_several_scopes_lose_no_update() {
    const SCOPES: usize = 4;
    const WRITERS: usize = 6;
    const N: usize = 20;
    let env = Arc::new(start("lost-update", "s0", &[]).await);
    let writers = names("w", WRITERS);
    let scopes = names("s", SCOPES);
    for scope in &scopes {
        admit(&env, scope, &writers).await;
    }
    let before = cursor(&env.client(APP).await.ask(pull("s0", 0, &[])).await);

    let mut tasks = Vec::new();
    for scope in &scopes {
        for w in &writers {
            let (env, scope, w) = (env.clone(), scope.clone(), w.clone());
            tasks.push(tokio::spawn(async move {
                let mut c = env.client(&w).await;
                let mut seqs = Vec::new();
                for i in 0..N {
                    let key = format!("doc/{w}-{i}");
                    let pushed = c.ask(push(&scope, &key, &key, Some(json!(i)))).await;
                    applied(&pushed);
                    seqs.push(seq(&c.ask(append(&scope, &key)).await));
                }
                (scope, seqs)
            }));
        }
    }
    let mut acked: std::collections::HashMap<String, Vec<u64>> = Default::default();
    for t in tasks {
        let (scope, seqs) = t.await.unwrap();
        acked.entry(scope).or_default().extend(seqs);
    }

    let total = (WRITERS * N) as u64;
    let mut app = env.client(APP).await;
    for scope in &scopes {
        let mut seqs = acked.remove(scope).unwrap();
        seqs.sort_unstable();
        assert_eq!(
            seqs,
            (1..=total).collect::<Vec<_>>(),
            "acked seqs in {scope}"
        );
        match app.ask(subscribe(scope, 0)).await {
            Message::Catchup { events, .. } => {
                let got: Vec<u64> = events.iter().map(|e| e.seq).collect();
                assert_eq!(got, (1..=total).collect::<Vec<_>>(), "stream of {scope}");
                let mut ops: Vec<&str> = events.iter().map(|e| e.op.as_str()).collect();
                ops.sort_unstable();
                ops.dedup();
                assert_eq!(ops.len(), total as usize);
            }
            m => panic!("{m:?}"),
        }
        let p = app.ask(pull(scope, 0, &[])).await;
        let admitted = if scope == "s0" { before } else { 1 };
        assert_eq!(cursor(&p), admitted + total, "cursor of {scope}");
        assert_eq!(answer(&p).len(), total as usize, "records of {scope}");
    }
}

async fn follow(
    c: &mut Client,
    scope: &str,
    seen: &mut Vec<u64>,
    total: u64,
    waiting: u32,
) -> bool {
    let mut waiting = waiting;
    while let Some(m) = c.recv().await {
        let last = seen.last().copied().unwrap_or(0);
        match m {
            Message::Catchup { events, more, .. } => {
                waiting -= 1;
                seen.extend(events.iter().map(|e| e.seq).filter(|&s| s > last));
                if more && waiting == 0 {
                    c.send(subscribe(scope, seen.last().copied().unwrap_or(0)))
                        .await;
                    waiting += 1;
                }
            }
            Message::Event { event, .. } if waiting == 0 && event.seq == last + 1 => {
                seen.push(event.seq)
            }
            Message::Event { event, .. } if waiting == 0 && event.seq > last + 1 => {
                c.send(subscribe(scope, last)).await;
                waiting += 1;
            }
            _ => {}
        }
        if seen.last().copied().unwrap_or(0) >= total {
            return true;
        }
    }
    false
}

#[tokio::test(flavor = "multi_thread")]
async fn a_catch_up_of_large_events_comes_in_pages_within_the_byte_budget_without_gap_or_duplicate()
{
    const N: u64 = 30;
    const PAGE_BYTES: usize = 1 << 20;
    let env = start("page-bytes", "s", &["ann", "bob"]).await;
    let mut ann = env.client("ann").await;
    let big = "x".repeat(200 * 1024);
    for i in 0..N {
        ann.ask(Request::Append {
            scope: "s".into(),
            op: format!("o{i}"),
            payload: json!([i, big]),
        })
        .await;
    }
    let mut bob = env.client("bob").await;
    let (mut seen, mut pages) = (Vec::new(), 0);
    let mut more = true;
    while more {
        let after = seen.last().copied().unwrap_or(0);
        let Message::Catchup {
            events, more: m, ..
        } = bob.ask(subscribe("s", after)).await
        else {
            panic!("no catchup");
        };
        let bytes: usize = events
            .iter()
            .map(|e| serde_json::to_vec(&e.payload).unwrap().len())
            .sum();
        assert!(events.len() == 1 || bytes <= PAGE_BYTES, "{bytes}");
        seen.extend(events.iter().map(|e| e.seq));
        (more, pages) = (m, pages + 1);
    }
    assert_eq!(seen, (1..=N).collect::<Vec<_>>());
    assert!(pages > 1);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn a_slow_stream_subscriber_keeps_its_room_session_and_watch_and_catches_up_without_gap_or_duplicate(
) {
    const N: u64 = 800;
    let env = start("slow-sub", "s", &["ann", "bob"]).await;
    let mut ann = env.client("ann").await;
    ann.ask(join("s", json!(0))).await;
    let mut bob = env.client("bob").await;
    bob.ask(watch("s")).await;
    bob.ask(join("s", json!(0))).await;
    assert!(matches!(
        bob.ask(subscribe("s", 0)).await,
        Message::Catchup { .. }
    ));

    let big = "x".repeat(16 * 1024);
    for i in 0..N {
        let payload = json!([i, big]);
        let op = format!("o{i}");
        ann.ask(Request::Append {
            scope: "s".into(),
            op,
            payload,
        })
        .await;
        if i % 20 == 0 {
            assert!(env.server.backlog().await <= 2 * QUEUE);
        }
    }

    let mut seen = Vec::new();
    assert!(follow(&mut bob, "s", &mut seen, N, 0).await);
    assert_eq!(seen, (1..=N).collect::<Vec<_>>());

    let c = cursor(&ann.ask(push("s", "w1", "doc/x", Some(json!(1)))).await);
    bob.until(|m| {
        m == &Message::Hint {
            scope: "s".into(),
            cursor: c,
        }
    })
    .await;
    bob.send(Request::Update {
        scope: "s".into(),
        counter: 1,
        value: json!("still here"),
    })
    .await;
    ann.until(|m| {
        matches!(m, Message::Room { changed, .. } if changed.iter().any(|(p, v)| p == "bob" && v == &json!("still here")))
    })
    .await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn a_subscriber_that_joins_during_a_burst_of_appends_sees_no_gap_and_no_duplicate() {
    const WRITERS: usize = 4;
    const N: usize = 100;
    const READERS: usize = 8;
    let env = Arc::new(start("seam", "s0", &[]).await);
    let users: Vec<String> = names("w", WRITERS)
        .into_iter()
        .chain(names("r", READERS))
        .collect();
    admit(&env, "feed", &users).await;
    let total = (WRITERS * N) as u64;

    let mut writers = Vec::new();
    for w in names("w", WRITERS) {
        let env = env.clone();
        writers.push(tokio::spawn(async move {
            let mut c = env.client(&w).await;
            for i in 0..N {
                c.ask(append("feed", &format!("{w}-{i}"))).await;
            }
        }));
    }
    let mut readers = Vec::new();
    for (i, r) in names("r", READERS).into_iter().enumerate() {
        let env = env.clone();
        readers.push(tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(3 * i as u64)).await;
            let mut seen: Vec<u64> = Vec::new();
            loop {
                let mut c = env.client(&r).await;
                c.send(subscribe("feed", seen.last().copied().unwrap_or(0)))
                    .await;
                if follow(&mut c, "feed", &mut seen, total, 1).await {
                    return (r, seen);
                }
            }
        }));
    }
    for w in writers {
        w.await.unwrap();
    }
    for r in readers {
        let (r, seen) = r.await.unwrap();
        assert_eq!(seen, (1..=total).collect::<Vec<_>>(), "{r}");
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn a_revoked_member_receives_nothing_committed_after_the_revocation_under_concurrent_load() {
    const VICTIMS: usize = 8;
    let victims = names("v", VICTIMS);
    let mut users = victims.clone();
    users.push("ann".into());
    let env = Arc::new(start("revoke-load", "s0", &[]).await);
    admit(&env, "s", &users).await;
    admit(&env, "other", &users).await;

    let mut listening = Vec::new();
    for v in &victims {
        let mut c = env.client(v).await;
        c.ask(watch("s")).await;
        c.ask(subscribe("s", 0)).await;
        c.ask(join("s", json!(0))).await;
        listening.push(tokio::spawn(async move {
            let revoked = c.until(|m| matches!(m, Message::Revoked { .. }));
            let revoked = tokio::time::timeout(Duration::from_secs(10), revoked)
                .await
                .expect("a revoked member is told within 10 s under load");
            assert_eq!(revoked, Message::Revoked { scope: "s".into() });
            if let Ok(m) = tokio::time::timeout(Duration::from_millis(300), c.next()).await {
                panic!("after revocation: {m:?}");
            }
        }));
    }

    let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let mut load = Vec::new();
    for scope in ["s", "other"] {
        let (env, stop) = (env.clone(), stop.clone());
        load.push(tokio::spawn(async move {
            let mut c = env.client("ann").await;
            c.ask(join(scope, json!(0))).await;
            let mut i = 0u64;
            while !stop.load(std::sync::atomic::Ordering::Relaxed) {
                i += 1;
                c.send(Request::Update {
                    scope: scope.into(),
                    counter: i,
                    value: json!(i),
                })
                .await;
                c.ask(append(scope, &format!("o{i}"))).await;
                c.ask(push(scope, &format!("w{i}"), "doc/x", Some(json!(i))))
                    .await;
            }
        }));
    }

    let mut app = env.client(APP).await;
    for v in &victims {
        tokio::time::sleep(Duration::from_millis(20)).await;
        let revoked = app
            .ask(push(
                "s",
                &format!("revoke-{v}"),
                &format!("members/{v}"),
                None,
            ))
            .await;
        applied(&revoked);
    }
    for l in listening {
        l.await.unwrap();
    }
    stop.store(true, std::sync::atomic::Ordering::Relaxed);
    for l in load {
        l.await.unwrap();
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn a_long_catch_up_arrives_complete_in_order_without_gap_or_duplicate_while_appends_continue()
{
    const BEFORE: usize = 2_500;
    const DURING: usize = 300;
    const READERS: usize = 4;
    let env = Arc::new(start("paged", "s0", &[]).await);
    let users: Vec<String> = names("w", 1)
        .into_iter()
        .chain(names("r", READERS))
        .collect();
    admit(&env, "feed", &users).await;
    let mut w = env.client("w0").await;
    for i in 0..BEFORE {
        w.ask(append("feed", &format!("a{i}"))).await;
    }
    let total = (BEFORE + DURING) as u64;

    let writer = tokio::spawn(async move {
        for i in 0..DURING {
            w.ask(append("feed", &format!("b{i}"))).await;
        }
    });
    let mut readers = Vec::new();
    for (i, r) in names("r", READERS).into_iter().enumerate() {
        let env = env.clone();
        readers.push(tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(5 * i as u64)).await;
            let mut c = env.client(&r).await;
            let (mut seen, mut pages) = (Vec::<u64>::new(), 0);
            loop {
                c.send(subscribe("feed", seen.last().copied().unwrap_or(0)))
                    .await;
                match c.next().await {
                    Message::Catchup { events, more, .. } => {
                        pages += 1;
                        seen.extend(events.iter().map(|e| e.seq));
                        if !more {
                            break;
                        }
                    }
                    m => panic!("{m:?} arrived between pages"),
                }
            }
            while seen.last().copied().unwrap_or(0) < total {
                seen.push(seq(&c.next().await));
            }
            (r, pages, seen)
        }));
    }
    writer.await.unwrap();
    for r in readers {
        let (r, pages, seen) = r.await.unwrap();
        assert!(pages >= 3, "{r} read {pages} pages");
        assert_eq!(seen, (1..=total).collect::<Vec<_>>(), "{r}");
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn a_scope_stuck_behind_a_slow_write_does_not_delay_room_delivery_in_another_scope() {
    let env = start("stuck", "a", &["ann", "bob", "carl"]).await;
    admit(&env, "b", &["bob".into(), "carl".into()]).await;
    let mut bob = env.client("bob").await;
    bob.ask(join("b", json!(0))).await;
    let mut carl = env.client("carl").await;
    carl.ask(join("b", json!(0))).await;
    let mut ann = env.client("ann").await;

    let db = rusqlite::Connection::open(env.db.path()).unwrap();
    db.execute_batch("BEGIN IMMEDIATE").unwrap();
    ann.send(push("a", "stuck", "doc/x", Some(json!(1)))).await;
    tokio::time::sleep(Duration::from_millis(100)).await;

    carl.send(Request::Update {
        scope: "b".into(),
        counter: 1,
        value: json!("moved"),
    })
    .await;
    let moved = bob.until(
        |m| matches!(m, Message::Room { changed, .. } if changed.contains(&("carl".into(), json!("moved")))),
    );
    tokio::time::timeout(Duration::from_secs(1), moved)
        .await
        .expect("room delivery in b while a waits on the store");

    db.execute_batch("COMMIT").unwrap();
    applied(&ann.next().await);
}

fn reason(m: &Message) -> &str {
    match m {
        Message::Denied { reason, .. } => reason,
        m => panic!("not denied: {m:?}"),
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn a_connection_is_limited_to_max_scopes_memberships_and_nothing_else_counts() {
    let env = start("max-scopes", "s", &[]).await;
    let mut eve = env.client("eve").await;
    for i in 0..MAX_SCOPES + 50 {
        assert_eq!(
            reason(&eve.ask(join(&format!("x{i}"), json!(0))).await),
            "not allowed"
        );
    }
    let mut app = env.client(APP).await;
    for i in 0..MAX_SCOPES + 50 {
        applied(
            &app.ask(push(&format!("p{i}"), "w", "doc/x", Some(json!(i))))
                .await,
        );
    }
    app.ask(push("s", "admit-eve", "members/eve", Some(json!(true))))
        .await;
    assert!(matches!(
        eve.ask(join("s", json!(0))).await,
        Message::Joined { .. }
    ));

    for i in 0..MAX_SCOPES {
        assert!(matches!(
            app.ask(watch(&format!("y{i}"))).await,
            Message::Watching { .. }
        ));
    }
    assert_eq!(
        reason(&app.ask(watch("one-too-many")).await),
        "too many scopes"
    );
    assert!(matches!(
        app.ask(push("one-too-many", "w", "doc/x", Some(json!(1))))
            .await,
        Message::Pushed { .. }
    ));
    assert!(matches!(
        app.ask(watch("y0")).await,
        Message::Watching { .. }
    ));
}

#[tokio::test(flavor = "multi_thread")]
async fn a_pull_racing_its_revocation_returns_nothing_committed_after_it() {
    let env = Arc::new(start("pull-race", "s", &["bob"]).await);
    let mut app = env.client(APP).await;
    for round in 0..20 {
        if round > 0 {
            let id = format!("admit-{round}");
            app.ask(push("s", &id, "members/bob", Some(json!(true))))
                .await;
        }
        let mut pullers = Vec::new();
        for _ in 0..4 {
            let mut bob = env.client("bob").await;
            pullers.push(tokio::spawn(async move {
                let mut seen = Vec::new();
                loop {
                    match bob.ask(pull("s", 0, &[])).await {
                        m @ Message::Pulled { .. } => seen.push(m),
                        m => return (m, seen),
                    }
                }
            }));
        }
        tokio::time::sleep(Duration::from_millis(5)).await;
        let revoke = format!("revoke-{round}");
        let revoked = cursor(&app.ask(push("s", &revoke, "members/bob", None)).await);
        let secret = format!("doc/secret-{round}");
        app.ask(push(
            "s",
            &format!("secret-{round}"),
            &secret,
            Some(json!(round)),
        ))
        .await;
        for p in pullers {
            let (last, seen) = p.await.unwrap();
            assert!(matches!(last, Message::Denied { .. }), "{last:?}");
            for m in &seen {
                assert!(cursor(m) < revoked, "round {round}: {m:?}");
                let Message::Pulled { answers, .. } = m else {
                    unreachable!()
                };
                assert!(answers
                    .iter()
                    .all(|(_, a)| a.iter().all(|(k, _)| k != &secret)));
            }
        }
    }
}

fn close(scope: &str, kind: Kind) -> Request {
    Request::Close {
        scope: scope.into(),
        kind,
    }
}

fn closed_reply(scope: &str, kind: Kind) -> Message {
    Message::Closed {
        scope: scope.into(),
        kind,
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn closing_one_channel_ends_only_that_membership_and_the_room_sees_a_leave() {
    let env = start("close", "hall", &["ann", "bob"]).await;
    let mut ann = env.client("ann").await;
    ann.ask(join("hall", json!(0))).await;
    let mut bob = env.client("bob").await;
    bob.ask(watch("hall")).await;
    bob.ask(subscribe("hall", 0)).await;
    bob.ask(join("hall", json!(0))).await;
    ann.until(
        |m| matches!(m, Message::Room { changed, .. } if changed.iter().any(|(p, _)| p == "bob")),
    )
    .await;

    assert_eq!(
        bob.ask(close("hall", Kind::Rooms)).await,
        closed_reply("hall", Kind::Rooms)
    );
    ann.left_soon("bob").await;
    let c = cursor(&ann.ask(push("hall", "w1", "doc/x", Some(json!(1)))).await);
    assert_eq!(
        bob.until(|m| !matches!(m, Message::Room { .. })).await,
        Message::Hint {
            scope: "hall".into(),
            cursor: c
        }
    );

    assert_eq!(
        bob.ask(close("hall", Kind::Records)).await,
        closed_reply("hall", Kind::Records)
    );
    ann.ask(push("hall", "w2", "doc/x", Some(json!(2)))).await;
    let s = seq(&ann.ask(append("hall", "o1")).await);
    match bob.until(|m| !matches!(m, Message::Room { .. })).await {
        Message::Event { event, .. } => assert_eq!(event.seq, s),
        m => panic!("expected only the event, got {m:?}"),
    }

    assert_eq!(
        bob.ask(close("hall", Kind::Streams)).await,
        closed_reply("hall", Kind::Streams)
    );
    ann.ask(append("hall", "o2")).await;
    ann.ask(push("hall", "w3", "doc/x", Some(json!(3)))).await;
    bob.send(close("never", Kind::Streams)).await;
    assert_eq!(bob.next().await, closed_reply("never", Kind::Streams));
}

#[tokio::test(flavor = "multi_thread")]
async fn closing_every_channel_in_a_scope_frees_its_slot_under_max_scopes() {
    let env = start("close-slot", "s", &[]).await;
    let mut app = env.client(APP).await;
    for i in 0..MAX_SCOPES {
        app.ask(watch(&format!("y{i}"))).await;
    }
    app.ask(subscribe("y0", 0)).await;
    assert_eq!(reason(&app.ask(watch("new")).await), "too many scopes");
    app.ask(close("y0", Kind::Records)).await;
    assert_eq!(reason(&app.ask(watch("new")).await), "too many scopes");
    app.ask(close("y0", Kind::Streams)).await;
    assert_eq!(
        app.ask(watch("new")).await,
        Message::Watching {
            scope: "new".into()
        }
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_revoked_scope_frees_its_slot_under_max_scopes() {
    let env = start("revoke-slot", "s", &["bob"]).await;
    let mut app = env.client(APP).await;
    let names = names("y", MAX_SCOPES);
    for scope in &names {
        admit(&env, scope, &["bob".into()]).await;
    }
    let mut bob = env.client("bob").await;
    for scope in &names {
        bob.ask(watch(scope)).await;
    }
    assert_eq!(reason(&bob.ask(watch("s")).await), "too many scopes");
    app.ask(push("y0", "revoke-bob", "members/bob", None)).await;
    bob.until(|m| matches!(m, Message::Revoked { .. })).await;
    assert_eq!(
        bob.ask(watch("s")).await,
        Message::Watching { scope: "s".into() }
    );
}

static PAUSE_BOBS_PULL: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn members_with_a_slow_pull(
    user: &str,
    scope: &str,
    action: Action,
    get: &dyn Fn(&str) -> Option<Vec<u8>>,
) -> bool {
    let allowed = members(user, scope, action, get);
    if user == "bob"
        && matches!(action, Action::Pull)
        && PAUSE_BOBS_PULL.swap(false, std::sync::atomic::Ordering::SeqCst)
    {
        std::thread::sleep(Duration::from_millis(500));
    }
    allowed
}

#[tokio::test(flavor = "multi_thread")]
async fn nothing_from_a_scope_reaches_a_user_after_revoked() {
    let env = start_with(
        "pull-after-revoke",
        "s",
        &["ann", "bob"],
        members_with_a_slow_pull,
    )
    .await;
    let mut ann = env.client("ann").await;
    ann.ask(push("s", "secret", "doc/x", Some(json!("secret"))))
        .await;
    let mut bob = env.client("bob").await;
    assert!(matches!(
        bob.ask(watch("s")).await,
        Message::Watching { .. }
    ));

    PAUSE_BOBS_PULL.store(true, std::sync::atomic::Ordering::SeqCst);
    bob.send(pull("s", 0, &[])).await;
    tokio::time::sleep(Duration::from_millis(100)).await;
    let mut app = env.client(APP).await;
    app.ask(push("s", "revoke-bob", "members/bob", None)).await;

    assert_eq!(bob.next().await, Message::Revoked { scope: "s".into() });
    let after = bob.next().await;
    assert!(
        !matches!(after, Message::Pulled { .. }),
        "after revoked: {after:?}"
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_stream_mid_catch_up_keeps_its_slot_under_max_scopes() {
    let env = start("paging-slot", "s", &[]).await;
    let mut app = env.client(APP).await;
    for i in 0..1001 {
        app.ask(append("st", &format!("o{i}"))).await;
    }
    for i in 0..MAX_SCOPES - 1 {
        assert!(matches!(
            app.ask(watch(&format!("y{i}"))).await,
            Message::Watching { .. }
        ));
    }
    let Message::Catchup { more: true, .. } = app.ask(subscribe("st", 0)).await else {
        panic!("a first page with more");
    };
    let joined = app.ask(join("zz", json!(0))).await;
    let next = app.ask(subscribe("st", 1000)).await;
    assert!(
        matches!(next, Message::Catchup { .. }),
        "{next:?} after {joined:?}"
    );
    assert_eq!(reason(&joined), "too many scopes");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_revocation_between_catch_up_pages_ends_the_catch_up_with_revoked() {
    let env = start("paging-revoked", "s", &["bob"]).await;
    let mut app = env.client(APP).await;
    for i in 0..1001 {
        app.ask(append("s", &format!("o{i}"))).await;
    }
    let mut bob = env.client("bob").await;
    let Message::Catchup { more: true, .. } = bob.ask(subscribe("s", 0)).await else {
        panic!("a first page with more");
    };
    app.ask(push("s", "out-bob", "members/bob", None)).await;
    assert_eq!(bob.next().await, Message::Revoked { scope: "s".into() });
    assert_eq!(reason(&bob.ask(subscribe("s", 1000)).await), "not allowed");
}
