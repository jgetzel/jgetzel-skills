import { test } from "node:test";
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { Connection, RecordsClient, RoomClient, StreamClient, load } from "./index.js";

const kernel = await load(await readFile(new URL("./query_sync.wasm", import.meta.url)));
const sleep = (ms = 5) => new Promise((resolve) => setTimeout(resolve, ms));
const atOnce = (promise, guarantee) => {
  let timer;
  const late = new Promise((_, reject) => {
    timer = setTimeout(() => reject(new Error(`still pending after 1 s: ${guarantee}`)), 1000);
  });
  return Promise.race([promise, late]).finally(() => clearTimeout(timer));
};

class FakeSocket {
  sent = [];
  send(data) {
    this.sent.push(JSON.parse(data));
  }
  close() {
    this.onclose?.();
  }
  open() {
    this.onopen();
  }
  reply(message) {
    this.onmessage({ data: JSON.stringify(message) });
  }
  types() {
    return this.sent.map((m) => m.type);
  }
  take(type) {
    return this.sent.filter((m) => m.type === type);
  }
}

function rig(options = {}) {
  const sockets = [];
  const connection = new Connection({
    url: "ws://x",
    token: "tok",
    socket: () => sockets.push(new FakeSocket()) && sockets.at(-1),
    backoff: options.backoff ?? (() => 0),
    ...options.connection,
  });
  const online = () => {
    connection.open();
    const socket = sockets.at(-1);
    socket.open();
    socket.reply({ type: "welcome", user: "ann" });
    return socket;
  };
  return { connection, sockets, online };
}

const applied = (cursor) => ({ applied: { cursor } });
const pulled = (cursor, acks = [], answers = []) => ({ type: "pulled", scope: "b", cursor, acks, answers });
const records = (connection, options = {}) =>
  new RecordsClient(connection, { kernel, scope: "b", queries: [""], newId: counter(), ...options });
const counter = () => {
  let n = 0;
  return () => `w${++n}`;
};

test("a connection says hello with its token first", () => {
  const { online } = rig();
  const socket = online();
  assert.deepEqual(socket.sent[0], { type: "hello", token: "tok" });
});

test("a dropped connection reconnects with growing backoff that resets after a welcome", async () => {
  const delays = [];
  const { connection, sockets } = rig({ backoff: (n) => (delays.push(n), 0) });
  connection.open();
  sockets[0].close();
  await sleep();
  sockets[1].close();
  await sleep();
  sockets[2].open();
  sockets[2].reply({ type: "welcome", user: "ann" });
  sockets[2].close();
  await sleep();
  assert.deepEqual(delays, [0, 1, 0]);
  assert.equal(sockets.length, 4);
});

test("after a reconnect watches, subscriptions and room joins are re-established", async () => {
  const { connection, sockets, online } = rig();
  const first = online();
  records(connection);
  new StreamClient(connection, { kernel, scope: "s", last: 3 });
  new RoomClient(connection, { scope: "r", value: [1] });
  first.close();
  await sleep();
  const second = sockets[1];
  second.open();
  assert.deepEqual(second.types(), ["hello", "watch", "pull", "subscribe", "join"]);
  assert.equal(second.take("subscribe")[0].after, 3);
});

test("a write is pushed with a client id and resent with the same id after a reconnect", async () => {
  const { connection, sockets, online } = rig();
  const first = online();
  const client = records(connection);
  const id = client.push([["title", "A"]]);
  assert.deepEqual(first.take("push"), [{ type: "push", scope: "b", id, changes: [["title", "A"]] }]);
  first.close();
  await sleep();
  sockets[1].open();
  assert.deepEqual(sockets[1].take("push").map((m) => m.id), [id]);
});

test("the outbox is reported to the caller and a persisted outbox is resent on start", () => {
  const { connection, online } = rig();
  let state;
  const stored = { outbox: [{ id: "old", changes: [["k", 1]] }] };
  const first = records(connection, { state: stored, onChange: (s) => (state = s) });
  const socket = online();
  assert.deepEqual(socket.take("push").map((m) => m.id), ["old"]);
  first.push([["k", 2]]);
  assert.deepEqual(state.outbox.map((w) => w.id), ["old", "w1"]);
});

test("a pull carries the pending write ids", () => {
  const { connection, online } = rig();
  const client = records(connection);
  const socket = online();
  client.push([["k", 1]]);
  assert.deepEqual(socket.take("pull")[0].pending, []);
  assert.deepEqual(socket.take("pull")[0].since, 0);
  socket.reply({ type: "watching", scope: "b" });
  socket.reply(pulled(1));
  socket.reply({ type: "pushed", scope: "b", id: "w1", outcome: applied(2) });
  assert.equal(socket.take("pull").length, 2);
});

test("an acked write leaves the outbox and is still overlaid until an answer includes it", () => {
  const { connection, online } = rig();
  const client = records(connection);
  const socket = online();
  socket.reply({ type: "watching", scope: "b" });
  socket.reply(pulled(1, [], [["", [["title", "A"]]]]));
  client.push([["title", "B"]]);
  assert.deepEqual(client.view("").writes.map((w) => w.id), ["w1"]);
  socket.reply({ type: "pushed", scope: "b", id: "w1", outcome: applied(2) });
  assert.deepEqual(client.state().outbox, []);
  assert.deepEqual(client.view("").writes.map((w) => w.id), ["w1"]);
  socket.reply(pulled(2, [["w1", applied(2)]], [["", [["title", "B"]]]]));
  assert.deepEqual(client.view("").writes, []);
  assert.deepEqual(client.state().applied, []);
});

test("after a pull every kept answer includes the writes the pull acked", () => {
  const { connection, online } = rig();
  const client = records(connection, { queries: ["", "x"] });
  const socket = online();
  socket.reply({ type: "watching", scope: "b" });
  socket.reply(pulled(1, [], [["", []], ["x", []]]));
  client.push([["k", 1]]);
  socket.reply({ type: "pushed", scope: "b", id: "w1", outcome: applied(2) });
  socket.reply(pulled(2, [["w1", applied(2)]], [["", [["k", 1]]]]));
  assert.deepEqual(client.view("x").writes, []);
  assert.deepEqual(client.view("").writes, []);
});

test("a hint only triggers a pull", () => {
  const { connection, online } = rig();
  records(connection);
  const socket = online();
  socket.reply({ type: "watching", scope: "b" });
  socket.reply(pulled(1, [], [["", []]]));
  const before = socket.sent.length;
  socket.reply({ type: "hint", scope: "b", cursor: 2 });
  assert.deepEqual(socket.sent.slice(before), [
    { type: "pull", scope: "b", since: 1, queries: [""], pending: [] },
  ]);
});

test("a query added later is pulled once with since 0", () => {
  const { connection, online } = rig();
  const client = records(connection);
  const socket = online();
  socket.reply({ type: "watching", scope: "b" });
  socket.reply(pulled(5, [], [["", []]]));
  client.addQuery("late");
  assert.deepEqual(socket.take("pull").at(-1), { type: "pull", scope: "b", since: 0, queries: ["late"], pending: [] });
  socket.reply(pulled(5, [], [["late", [["k", 1]]]]));
  assert.equal(socket.take("pull").length, 2);
  assert.deepEqual(client.view("late").rows, [["k", 1]]);
});

test("a refused write leaves the outbox and is reported", () => {
  const { connection, online } = rig();
  const refused = [];
  const client = records(connection, { onRefused: (r) => refused.push(r) });
  const socket = online();
  client.push([["k", 1]]);
  socket.reply({ type: "watching", scope: "b" });
  socket.reply({ type: "pushed", scope: "b", id: "w1", outcome: { refused: { reason: "no" } } });
  assert.deepEqual(refused, [{ id: "w1", changes: [["k", 1]], reason: "no" }]);
  assert.deepEqual(client.state().outbox, []);
  assert.deepEqual(client.view("").writes, []);
});

test("settled resolves when a retry after a reconnect finds the write already applied", async () => {
  const { connection, sockets, online } = rig();
  const client = records(connection);
  const first = online();
  const done = client.settled(client.push([["k", 1]]));
  first.close();
  await sleep();
  sockets[1].open();
  sockets[1].reply({ type: "welcome", user: "ann" });
  sockets[1].reply({ type: "pushed", scope: "b", id: "w1", outcome: applied(2) });
  assert.deepEqual(await done, { applied: true });
});

test("settled resolves with the refusal and rejects for an unknown write", async () => {
  const { connection, online } = rig();
  const client = records(connection);
  const socket = online();
  const done = client.settled(client.push([["k", 1]]));
  socket.reply({ type: "watching", scope: "b" });
  socket.reply({ type: "pushed", scope: "b", id: "w1", outcome: { refused: { reason: "no" } } });
  assert.deepEqual(await done, { refused: { reason: "no" } });
  await assert.rejects(client.settled("nope"));
});

test("onStatus reports up and down, once per change", async () => {
  const seen = [];
  const { connection, sockets } = rig({ connection: { onStatus: (up) => seen.push(up) } });
  connection.open();
  sockets[0].close();
  assert.deepEqual(seen, []);
  await sleep();
  sockets[1].open();
  sockets[1].close();
  assert.deepEqual(seen, [true, false]);
});

test("maxBackoff caps the default reconnect delay", () => {
  const { connection } = rig({ connection: { backoff: undefined, maxBackoff: 1000 } });
  assert.deepEqual([0, 1, 2, 3, 10].map((n) => connection.backoff(n)), [250, 500, 1000, 1000, 1000]);
  assert.equal(new Connection({ url: "u", token: "t" }).backoff(20), 30000);
});

const streamRig = (last = 0) => {
  const r = rig();
  const events = [];
  const snapshots = [];
  const stream = new StreamClient(r.connection, {
    kernel,
    scope: "s",
    last,
    newId: counter(),
    onEvent: (e) => events.push(e.seq),
    onSnapshot: (s) => snapshots.push(s.seq),
  });
  return { ...r, stream, events, snapshots };
};
const ev = (seq) => ({ type: "event", scope: "s", seq, op: `o${seq}`, payload: seq });

test("a stream subscribes from the reader's last sequence", () => {
  const { online } = streamRig(7);
  assert.deepEqual(online().take("subscribe"), [{ type: "subscribe", scope: "s", after: 7 }]);
});

test("a long catch-up arrives complete, in order, without gap or duplicate, a page at a time", () => {
  const { online, events, stream } = streamRig();
  const socket = online();
  const page = (from, to, more) => ({
    type: "catchup",
    scope: "s",
    snapshot: null,
    events: Array.from({ length: to - from + 1 }, (_, i) => ({ seq: from + i, op: "o", payload: 0 })),
    ...(more ? { more: true } : {}),
  });
  socket.reply(page(1, 3, true));
  socket.reply(ev(9));
  socket.reply(page(4, 6, true));
  socket.reply(page(7, 8, false));
  socket.reply(ev(8));
  socket.reply(ev(9));
  assert.deepEqual(
    socket.take("subscribe").map((m) => m.after),
    [0, 3, 6],
  );
  assert.deepEqual(events, [1, 2, 3, 4, 5, 6, 7, 8, 9]);
  assert.equal(stream.last, 9n);
});

test("catchup applies the snapshot then the events through the reader", () => {
  const { online, events, snapshots, stream } = streamRig();
  const socket = online();
  socket.reply({
    type: "catchup",
    scope: "s",
    snapshot: { seq: 5, state: {} },
    events: [{ seq: 5, op: "a", payload: 0 }, { seq: 6, op: "b", payload: 0 }, { seq: 7, op: "c", payload: 0 }],
  });
  assert.deepEqual(snapshots, [5]);
  assert.deepEqual(events, [6, 7]);
  assert.equal(stream.last, 7n);
});

test("a live event applies once and a repeat is ignored", () => {
  const { online, events } = streamRig();
  const socket = online();
  socket.reply({ type: "catchup", scope: "s", snapshot: null, events: [] });
  socket.reply(ev(1));
  socket.reply(ev(1));
  socket.reply(ev(2));
  assert.deepEqual(events, [1, 2]);
});

test("a gap resubscribes from last instead of applying", () => {
  const { online, events } = streamRig();
  const socket = online();
  socket.reply({ type: "catchup", scope: "s", snapshot: null, events: [] });
  socket.reply(ev(1));
  socket.reply(ev(3));
  assert.deepEqual(events, [1]);
  assert.deepEqual(socket.take("subscribe").at(-1), { type: "subscribe", scope: "s", after: 1 });
  socket.reply(ev(4));
  assert.deepEqual(events, [1]);
  socket.reply({ type: "catchup", scope: "s", snapshot: null, events: [{ seq: 2, op: "o2", payload: 2 }, { seq: 3, op: "o3", payload: 3 }] });
  assert.deepEqual(events, [1, 2, 3]);
});

test("a stream the server skipped ahead resubscribes from its last seq and other replies stay matched", () => {
  const r = rig();
  const seen = [];
  const ended = [];
  records(r.connection, { onDenied: (m) => ended.push(`records:${m.type}`) });
  new StreamClient(r.connection, {
    kernel,
    scope: "b",
    onEvent: (e) => seen.push(e.seq),
    onDenied: (m) => ended.push(`streams:${m.type}`),
  });
  const event = (seq) => ({ type: "event", scope: "b", seq, op: `o${seq}`, payload: seq });
  const socket = r.online();
  assert.deepEqual(socket.types(), ["hello", "watch", "pull", "subscribe"]);
  socket.reply({ type: "watching", scope: "b" });
  socket.reply(pulled(1));
  socket.reply({ type: "catchup", scope: "b", snapshot: null, events: [] });
  socket.reply(event(1));
  socket.reply(event(2));
  socket.reply({ type: "hint", scope: "b", cursor: 2 });
  socket.reply(event(5));
  assert.deepEqual(socket.take("subscribe").at(-1), { type: "subscribe", scope: "b", after: 2 });
  socket.reply({ type: "denied", scope: "b", reason: "not allowed" });
  socket.reply({ type: "catchup", scope: "b", snapshot: null, events: [3, 4, 5].map((seq) => ({ seq, op: `o${seq}`, payload: seq })) });
  assert.deepEqual(seen, [1, 2, 3, 4, 5]);
  assert.deepEqual(ended, []);
  socket.reply({ type: "hint", scope: "b", cursor: 3 });
  assert.equal(socket.take("pull").length, 3);
});

test("after a reconnect the stream resubscribes from last so nothing is missed or applied twice", async () => {
  const { online, sockets, events } = streamRig();
  const first = online();
  first.reply({ type: "catchup", scope: "s", snapshot: null, events: [] });
  first.reply(ev(1));
  first.reply(ev(2));
  first.close();
  await sleep();
  sockets[1].open();
  assert.deepEqual(sockets[1].take("subscribe"), [{ type: "subscribe", scope: "s", after: 2 }]);
  sockets[1].reply({ type: "welcome", user: "ann" });
  sockets[1].reply({ type: "catchup", scope: "s", snapshot: null, events: [{ seq: 2, op: "o2", payload: 2 }, { seq: 3, op: "o3", payload: 3 }] });
  assert.deepEqual(events, [1, 2, 3]);
});

test("an append keeps its op id and is resent after a reconnect until appended", async () => {
  const { online, sockets, stream } = streamRig();
  const first = online();
  const done = stream.append({ x: 1 });
  assert.deepEqual(first.take("append"), [{ type: "append", scope: "s", op: "w1", payload: { x: 1 } }]);
  first.close();
  await sleep();
  sockets[1].open();
  assert.deepEqual(sockets[1].take("append").map((m) => m.op), ["w1"]);
  sockets[1].reply({ type: "welcome", user: "ann" });
  sockets[1].reply({ type: "catchup", scope: "s", snapshot: null, events: [] });
  sockets[1].reply({ type: "appended", scope: "s", op: "w1", seq: 9 });
  assert.equal(await done, 9);
  sockets[1].close();
  await sleep();
  sockets[2].open();
  assert.deepEqual(sockets[2].take("append"), []);
});

const roomRig = () => {
  const r = rig();
  const changes = [];
  const ended = [];
  const room = new RoomClient(r.connection, {
    scope: "r",
    value: [0],
    onChange: (p) => changes.push([...p]),
    onEnded: (e) => ended.push(e),
  });
  return { ...r, room, changes, ended };
};

test("room updates carry a strictly increasing counter that restarts per join", async () => {
  const { online, sockets, room } = roomRig();
  const first = online();
  room.update([1]);
  room.update([2]);
  assert.deepEqual(first.take("update").map((m) => m.counter), [1, 2]);
  first.close();
  await sleep();
  sockets[1].open();
  sockets[1].reply({ type: "welcome", user: "ann" });
  room.update([3]);
  assert.deepEqual(sockets[1].take("update").map((m) => m.counter), [1]);
});

test("a local map of participants follows joined and room messages", () => {
  const { online, changes, room } = roomRig();
  const socket = online();
  socket.reply({ type: "joined", scope: "r", state: [["ann", [0]], ["bob", [1]]] });
  socket.reply({ type: "room", scope: "r", changed: [["bob", [2]], ["cy", [3]]], left: ["ann"] });
  assert.deepEqual([...room.participants], [["bob", [2]], ["cy", [3]]]);
  assert.equal(changes.length, 2);
});

test("a room rejoins after a reconnect with the latest local value", async () => {
  const { online, sockets, room } = roomRig();
  const first = online();
  room.update([7]);
  first.close();
  await sleep();
  sockets[1].open();
  assert.deepEqual(sockets[1].take("join"), [{ type: "join", scope: "r", value: [7] }]);
});

test("a room's denied is surfaced with its reason", () => {
  const { online, ended } = roomRig();
  online().reply({ type: "denied", scope: "r", reason: "not a member" });
  assert.deepEqual(ended, [{ type: "denied", reason: "not a member" }]);
});

test("close sends one close per channel, unregisters it and nothing is re-established after a reconnect", async () => {
  const r = rig();
  const recs = records(r.connection);
  const stream = new StreamClient(r.connection, { kernel, scope: "s" });
  const room = new RoomClient(r.connection, { scope: "r", value: [0] });
  const first = r.online();
  recs.close();
  stream.close();
  room.close();
  assert.deepEqual(first.take("close"), [
    { type: "close", scope: "b", kind: "records" },
    { type: "close", scope: "s", kind: "streams" },
    { type: "close", scope: "r", kind: "rooms" },
  ]);
  assert.equal(r.connection.channels.size, 0);
  room.update([1]);
  assert.deepEqual(first.take("update"), []);
  first.close();
  await sleep();
  const second = r.sockets[1];
  second.open();
  assert.deepEqual(second.types(), ["hello"]);
});

test("a close while offline sends nothing and the channel stays closed", async () => {
  const { stream, sockets, online } = streamRig();
  stream.close();
  const socket = online();
  assert.deepEqual(socket.types(), ["hello"]);
  assert.equal(sockets.length, 1);
});

test("closed is a reply: the next reply still reaches its own channel", () => {
  const r = rig();
  const denied = [];
  records(r.connection, { onDenied: (m) => denied.push(m.type) });
  const stream = new StreamClient(r.connection, { kernel, scope: "s" });
  const socket = r.online();
  assert.deepEqual(socket.types(), ["hello", "watch", "pull", "subscribe"]);
  stream.close();
  socket.reply({ type: "watching", scope: "b" });
  socket.reply({ type: "pulled", scope: "b", cursor: 0, acks: [], answers: [["", []]] });
  socket.reply({ type: "catchup", scope: "s", snapshot: null, events: [] });
  socket.reply({ type: "closed", scope: "s", kind: "streams" });
  assert.deepEqual(r.connection.expected, []);
  assert.deepEqual(denied, []);
});

test("closing rejects pending appends and settled waiters instead of leaving them hanging", async () => {
  const r = rig();
  const recs = records(r.connection);
  const stream = new StreamClient(r.connection, { kernel, scope: "s", newId: counter() });
  r.online();
  const appended = stream.append(1);
  const settled = recs.settled(recs.push([["doc/x", 1]]));
  stream.close();
  recs.close();
  await assert.rejects(appended, /closed/);
  await assert.rejects(settled, /closed/);
});

test("after revoked or denied a channel drops itself and is not re-established", async () => {
  const r = rig();
  const seen = [];
  records(r.connection, { onDenied: (m) => seen.push(`records:${m.type}`) });
  new StreamClient(r.connection, { kernel, scope: "s", onDenied: (m) => seen.push(`streams:${m.type}`) });
  new RoomClient(r.connection, { scope: "b", value: [0], onEnded: (m) => seen.push(`rooms:${m.type}`) });
  const first = r.online();
  assert.deepEqual(first.types(), ["hello", "watch", "pull", "subscribe", "join"]);
  first.reply({ type: "revoked", scope: "b" });
  for (const scope of ["b", "b", "s", "b"]) first.reply({ type: "denied", scope, reason: "not allowed" });
  assert.deepEqual(seen.sort(), ["records:revoked", "rooms:revoked", "streams:denied"]);
  assert.equal(r.connection.expected.length, 0);
  assert.equal(r.connection.channels.size, 0);
  first.close();
  await sleep();
  r.sockets[1].open();
  assert.deepEqual(r.sockets[1].types(), ["hello"]);
});

test("a denied append rejects that append and the subscription keeps applying events", async () => {
  const { online, stream, events } = streamRig();
  const socket = online();
  socket.reply({ type: "catchup", scope: "s", events: [], more: false });
  const appended = stream.append("x");
  socket.reply({ type: "denied", scope: "s", reason: "not allowed" });
  await assert.rejects(appended, /denied/);
  socket.reply(ev(1));
  assert.deepEqual(events, [1]);
  assert.equal(stream.connection.channels.size, 1);
});

test("a denied push is that write's refusal, a denied pull fails only that pull, and the watch stays", async () => {
  const r = rig();
  const refused = [];
  const denied = [];
  const recs = records(r.connection, { onRefused: (w) => refused.push([w.id, w.reason]), onDenied: (m) => denied.push(m) });
  const socket = r.online();
  socket.reply({ type: "watching", scope: "b" });
  const id = recs.push([["doc/x", 1]]);
  const settled = recs.settled(id);
  socket.reply({ type: "denied", scope: "b", reason: "not allowed" });
  socket.reply({ type: "denied", scope: "b", reason: "not allowed" });
  assert.deepEqual(refused, [["w1", "not allowed"]]);
  assert.deepEqual(await settled, { refused: { reason: "not allowed" } });
  assert.deepEqual([denied, recs.outbox, r.connection.channels.size], [[], [], 1]);
  socket.reply({ type: "hint", scope: "b", cursor: 3 });
  assert.equal(socket.take("pull").length, 2);
});

test("a write on a closed, denied or revoked channel fails at once and sends nothing", async () => {
  const r = rig();
  const recs = records(r.connection);
  const stream = new StreamClient(r.connection, { kernel, scope: "s", newId: counter() });
  const socket = r.online();
  const earlier = recs.push([["doc/x", 0]]);
  socket.reply({ type: "revoked", scope: "s" });
  recs.close();
  await assert.rejects(atOnce(stream.append("x"), "an append on an ended stream rejects at once"), /closed/);
  assert.throws(() => recs.push([["doc/x", 1]]), /closed/);
  await assert.rejects(atOnce(recs.settled(earlier), "settled on a closed channel rejects at once"), /closed/);
  recs.addQuery("more/");
  assert.deepEqual([socket.take("append").length, socket.take("push").length, socket.take("pull").length], [0, 1, 1]);
});

test("settled still resolves for a write applied before close", async () => {
  const r = rig();
  const recs = records(r.connection);
  const socket = r.online();
  const id = recs.push([["doc/x", 1]]);
  socket.reply({ type: "watching", scope: "b" });
  socket.reply(pulled(1));
  socket.reply({ type: "pushed", scope: "b", id, outcome: applied(2) });
  recs.close();
  assert.deepEqual(await recs.settled(id), { applied: true });
});

test("the closed for a channel does not end a new channel opened on the same scope", () => {
  const r = rig();
  const ended = [];
  const socket = r.online();
  new StreamClient(r.connection, { kernel, scope: "s" }).close();
  new RoomClient(r.connection, { scope: "s", value: 0 }).close();
  new StreamClient(r.connection, { kernel, scope: "s", onDenied: (m) => ended.push(m.type) });
  new RoomClient(r.connection, { scope: "s", value: 1, onEnded: (m) => ended.push(m.type) });
  for (const reply of ["catchup", "closed", "joined", "closed"]) {
    socket.reply({ type: reply, scope: "s", kind: "streams", events: [], more: false, state: [] });
  }
  assert.deepEqual([ended, r.connection.channels.size], [[], 2]);
});

test("a pulled that arrives after revoked is dropped", () => {
  const r = rig();
  const changes = [];
  const recs = records(r.connection, { onChange: (s) => changes.push(s) });
  const first = r.online();
  assert.deepEqual(first.types(), ["hello", "watch", "pull"]);
  first.reply({ type: "watching", scope: "b" });
  first.reply({ type: "revoked", scope: "b" });
  first.reply(pulled(2, [], [["", [["doc/x", "secret"]]]]));
  first.reply({ type: "denied", scope: "b", reason: "not allowed" });
  assert.deepEqual(recs.view("").rows, []);
  assert.equal(changes.length, 0);
  assert.equal(r.connection.expected.length, 0);
});

test("the package ships every module the client imports", async () => {
  const { readdir } = await import("node:fs/promises");
  const { files } = JSON.parse(await readFile(new URL("./package.json", import.meta.url), "utf8"));
  const modules = (await readdir(new URL(".", import.meta.url))).filter((f) => f.endsWith(".js") && !f.endsWith(".test.js"));
  assert.deepEqual(modules.filter((f) => !files.includes(f)), []);
});
