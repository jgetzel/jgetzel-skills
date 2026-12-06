import { after, before, test } from "node:test";
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { createHmac } from "node:crypto";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer, connect } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Connection, RecordsClient, RoomClient, StreamClient, load } from "./index.js";

const SECRET = "e2e-secret";
const SCOPE = "space";
const binary = new URL("../../target/debug/query-sync-server", import.meta.url).pathname;
const kernel = await load(await readFile(new URL("./query_sync.wasm", import.meta.url)));

const token = (user) => {
  const claims = `${user}.${Math.floor(Date.now() / 1000) + 3600}`;
  return `${claims}.${createHmac("sha256", SECRET).update(claims).digest("hex")}`;
};

const freePort = () =>
  new Promise((resolve) => {
    const probe = createServer().listen(0, "127.0.0.1", () => {
      const { port } = probe.address();
      probe.close(() => resolve(port));
    });
  });

const reachable = (port) =>
  new Promise((resolve) => {
    const socket = connect(port, "127.0.0.1");
    socket.on("connect", () => socket.end() && resolve(true));
    socket.on("error", () => resolve(false));
  });

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

async function until(check, what) {
  for (let i = 0; i < 250; i++) {
    if (await check()) return;
    await sleep(20);
  }
  assert.fail(`timed out waiting for ${what}`);
}

let dir;
let server;
let url;
const connections = [];

const attach = (user) => {
  const connection = new Connection({ url, token: token(user), backoff: () => 100 });
  connections.push(connection);
  connection.open();
  return connection;
};

const people = {};

before(async () => {
  dir = await mkdtemp(join(tmpdir(), "qsc-e2e-"));
  const port = await freePort();
  url = `ws://127.0.0.1:${port}`;
  server = spawn(binary, [join(dir, "db.sqlite"), `127.0.0.1:${port}`], {
    env: { ...process.env, QUERY_SYNC_SECRET: SECRET },
    stdio: "inherit",
  });
  await until(() => reachable(port), "the server to listen");

  const app = attach("@app");
  people.app = new RecordsClient(app, { kernel, scope: SCOPE, queries: ["members/"] });
  people.app.push([["members/A", true]]);
  people.app.push([["members/B", true]]);
  await until(() => people.app.state().outbox.length === 0, "admission of both users");

  for (const user of ["A", "B"]) {
    const connection = attach(user);
    const mine = { connection, events: [], denied: [], ended: [] };
    mine.records = new RecordsClient(connection, { kernel, scope: SCOPE, queries: ["items/"] });
    mine.stream = new StreamClient(connection, {
      kernel,
      scope: SCOPE,
      onEvent: (event) => mine.events.push(event.payload),
      onDenied: (message) => mine.denied.push(message.type),
    });
    mine.room = new RoomClient(connection, {
      scope: SCOPE,
      value: { x: 0 },
      onEnded: (ended) => mine.ended.push(ended.type),
    });
    people[user] = mine;
  }
  await until(
    () => ["A", "B"].every((u) => people[u].room.participants.size === 2 && people[u].records.state().cursor > 0),
    "both users to be joined and pulled",
  );
});

after(async () => {
  connections.forEach((connection) => connection.close());
  server?.kill();
  await rm(dir, { recursive: true, force: true });
});

test("a write by one user shows up for a watching user after a hint", async () => {
  people.A.records.push([["items/1", "hello"]]);
  await until(
    () => people.B.records.view("items/").rows.some(([key, value]) => key === "items/1" && value === "hello"),
    "B to see the item",
  );
  assert.deepEqual(people.A.records.state().outbox, []);
});

test("a stream reader that is dropped and reconnects ends with every event exactly once", async () => {
  const { A, B } = people;
  for (const n of [1, 2, 3]) await A.stream.append(n);
  await until(() => B.events.length === 3, "B to receive the first three");
  B.connection.ws.close();
  for (const n of [4, 5, 6]) await A.stream.append(n);
  await until(() => B.events.length >= 6, "B to catch up after reconnecting");
  await sleep(200);
  assert.deepEqual(B.events, [1, 2, 3, 4, 5, 6]);
  assert.deepEqual(A.events, [1, 2, 3, 4, 5, 6]);
});

test("a joined user sees the other's latest room update", async () => {
  const { A, B } = people;
  await until(() => B.room.participants.size === 2, "B to be back in the room");
  A.room.update({ x: 1 });
  A.room.update({ x: 2 });
  await until(() => B.room.participants.get("A")?.x === 2, "B to see A at x=2");
});

test("removing a member ends their room and stream while the others continue", async () => {
  const { A, B } = people;
  people.app.push([["members/B", null]]);
  await until(() => B.ended.includes("revoked") && B.denied.includes("revoked"), "B's room and stream to end");

  await A.stream.append(7);
  A.room.update({ x: 9 });
  await until(() => A.events.length === 7, "A to keep receiving events");
  await sleep(300);
  assert.equal(A.ended.length, 0);
  assert.deepEqual(A.denied, []);
  assert.equal(B.events.length, 6);
  assert.equal(B.room.participants.get("A").x, 2);
});

test("a long stream catch-up reaches a new reader complete, in order and once while appends continue", async () => {
  const scope = "long";
  const admin = new RecordsClient(people.app.connection, { kernel, scope });
  admin.push([["members/A", true], ["members/B", true]]);
  await until(() => admin.state().outbox.length === 0, "admission to the long stream");
  const writer = new StreamClient(people.B.connection, { kernel, scope });
  const before = 2100;
  const during = 200;
  await Promise.all(Array.from({ length: before }, (_, i) => writer.append(i)));
  const seen = [];
  new StreamClient(attach("A"), { kernel, scope, onEvent: (event) => seen.push(event.seq) });
  await Promise.all(Array.from({ length: during }, (_, i) => writer.append(before + i)));
  await until(() => seen.length >= before + during, "the whole stream");
  assert.deepEqual(
    seen,
    Array.from({ length: before + during }, (_, i) => i + 1),
  );
});

test("closing a room and a stream ends them for the server without disconnecting, and a reconnect does not reopen them", async () => {
  const scope = "zone";
  const admin = new RecordsClient(people.app.connection, { kernel, scope });
  admin.push([["members/A", true], ["members/B", true]]);
  await until(() => admin.state().outbox.length === 0, "admission to the zone");
  const a = attach("A");
  const aEvents = [];
  const aRoom = new RoomClient(a, { scope, value: { x: 1 } });
  const aStream = new StreamClient(a, { kernel, scope, onEvent: (event) => aEvents.push(event.payload) });
  const bRoom = new RoomClient(people.B.connection, { scope, value: { x: 2 } });
  const bStream = new StreamClient(people.B.connection, { kernel, scope });
  await until(() => bRoom.participants.has("A") && aRoom.participants.has("B"), "both in the zone room");
  await bStream.append("before");
  await until(() => aEvents.length === 1, "A to receive the first event");

  aRoom.close();
  aStream.close();
  await until(() => !bRoom.participants.has("A"), "B to see A leave");
  await bStream.append("after");
  a.ws.close();
  await until(() => a.up, "A to reconnect");
  await sleep(300);
  assert.equal(bRoom.participants.has("A"), false);
  assert.deepEqual(aEvents, ["before"]);
  assert.equal(a.channels.size, 0);
});
