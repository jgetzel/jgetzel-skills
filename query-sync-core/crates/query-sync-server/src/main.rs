use query_sync_server::{members, Server};
use tokio::net::TcpListener;

#[tokio::main]
async fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let secret = std::env::var("QUERY_SYNC_SECRET").unwrap_or_default();
    let [db, addr] = &args[..] else {
        eprintln!("usage: QUERY_SYNC_SECRET=... query-sync-server <database> <listen address>");
        std::process::exit(2);
    };
    if secret.is_empty() {
        eprintln!("QUERY_SYNC_SECRET is not set");
        std::process::exit(2);
    }
    let server = Server::new(db.as_ref(), secret.into_bytes(), members).expect("open the database");
    let listener = TcpListener::bind(addr)
        .await
        .expect("bind the listen address");
    server.run(listener).await
}
