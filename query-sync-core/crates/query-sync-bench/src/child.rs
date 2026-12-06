use crate::temp_db::TempDb;
use crate::SECRET;
use query_sync_server::{members, Server};
use std::io::BufRead;
use std::process::{Command, Stdio};
use tokio::net::TcpListener;

pub struct Child {
    proc: std::process::Child,
    pub url: String,
    _db: TempDb,
}

impl Child {
    pub fn start() -> Child {
        let db = TempDb::new("bench");
        let mut proc = Command::new(std::env::current_exe().unwrap())
            .arg("serve")
            .arg(db.path())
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
            _db: db,
        }
    }

    pub fn usage(&self) -> (f64, u64) {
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
        (
            cpu,
            footprint_kb(self.proc.id(), "phys_footprint:").unwrap_or(rss),
        )
    }

    pub fn pid(&self) -> u32 {
        self.proc.id()
    }

    pub fn peak_kb(&self) -> u64 {
        footprint_kb(self.proc.id(), "phys_footprint_peak:").unwrap_or(0)
    }
}

pub fn footprint_kb(pid: u32, key: &str) -> Option<u64> {
    let out = Command::new("footprint")
        .args(["-p", &pid.to_string()])
        .output()
        .ok()?;
    let out = String::from_utf8(out.stdout).ok()?;
    let mut fields = out.split(key).nth(1)?.split_whitespace();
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

impl Drop for Child {
    fn drop(&mut self) {
        let _ = self.proc.kill();
        let _ = self.proc.wait();
    }
}

pub async fn serve(db: &str) {
    let server = Server::new(db.as_ref(), SECRET.to_vec(), members).unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    println!("{}", listener.local_addr().unwrap());
    tokio::spawn(server.run(listener));
    let _ =
        tokio::task::spawn_blocking(|| std::io::copy(&mut std::io::stdin(), &mut std::io::sink()))
            .await;
}
