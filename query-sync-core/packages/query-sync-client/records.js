export const includeAcked = (answers, acked) =>
  answers.map((included) => [...included, ...acked.filter((id) => !included.includes(id))]);

const noop = () => {};

export class RecordsClient {
  kind = "records";

  constructor(connection, options) {
    const { kernel, scope, queries = [], state = {}, onChange = noop, onRefused = noop, onDenied = noop } = options;
    this.connection = connection;
    this.kernel = kernel;
    this.scope = scope;
    this.newId = options.newId ?? (() => crypto.randomUUID());
    this.onChange = onChange;
    this.onRefused = onRefused;
    this.onDenied = onDenied;
    this.queries = new Set(queries);
    this.cursor = state.cursor ?? 0;
    this.answers = new Map(Object.entries(state.answers ?? {}));
    this.nums = new Map();
    this.idOf = [null];
    this.writes = new Map();
    this.applied = state.applied ?? [];
    this.outbox = state.outbox ?? [];
    for (const write of [...this.applied, ...this.outbox]) this.writes.set(write.id, write);
    this.sent = new Set();
    this.waiting = new Map();
    this.pulling = null;
    this.stale = false;
    this.hinted = 0;
    connection.register(this);
  }

  num(id) {
    if (!this.nums.has(id)) this.nums.set(id, this.idOf.push(id) - 1);
    return this.nums.get(id);
  }

  toNums(ids) {
    return ids.map((id) => this.num(id));
  }

  toIds(nums) {
    return nums.map((n) => this.idOf[n]);
  }

  state() {
    return {
      outbox: this.outbox,
      applied: this.applied,
      cursor: this.cursor,
      answers: Object.fromEntries(this.answers),
    };
  }

  view(query) {
    const included = this.toNums(this.answers.get(query)?.included ?? []);
    const pending = this.outbox.map((w) => ({ id: this.num(w.id), sent: this.sent.has(w.id) }));
    const laid = this.kernel.lays(included, this.toNums(this.applied.map((w) => w.id)), pending);
    return {
      rows: this.answers.get(query)?.rows ?? [],
      writes: this.toIds(laid).map((id) => this.writes.get(id)),
    };
  }

  push(changes) {
    if (this.ended) throw new Error(`records ${this.scope} closed`);
    const write = { id: this.newId(), changes };
    this.outbox.push(write);
    this.writes.set(write.id, write);
    this.sendPush(write);
    this.onChange(this.state());
    return write.id;
  }

  settled(id) {
    if (this.applied.some((w) => w.id === id)) return Promise.resolve({ applied: true });
    if (this.ended) return Promise.reject(new Error(`records ${this.scope} closed`));
    if (this.outbox.some((w) => w.id === id)) {
      return new Promise((resolve, reject) => this.waiting.set(id, [...(this.waiting.get(id) ?? []), { resolve, reject }]));
    }
    return Promise.reject(new Error(`unknown write ${id}`));
  }

  settle(id, outcome) {
    this.waiting.get(id)?.forEach(({ resolve }) => resolve(outcome));
    this.waiting.delete(id);
  }

  addQuery(query) {
    this.queries.add(query);
    this.pump();
  }

  sendPush(write) {
    if (this.connection.send(this, { type: "push", scope: this.scope, id: write.id, changes: write.changes })) {
      this.sent.add(write.id);
    }
  }

  pump() {
    if (!this.connection.up || this.pulling || this.ended) return;
    const all = [...this.queries];
    const missing = all.filter((q) => !this.answers.has(q));
    const full = missing.length === all.length && all.length > 0;
    const wanted = full || this.stale || this.hinted > this.cursor;
    const partial = !full && missing.length > 0;
    if (!wanted && !partial) return;
    const since = full ? 0 : partial && !(this.stale || this.hinted > this.cursor) ? 0 : this.cursor;
    const queries = partial && since === 0 ? missing : all;
    this.pulling = { full: queries === all };
    if (this.pulling.full) this.stale = false;
    this.connection.send(this, {
      type: "pull",
      scope: this.scope,
      since,
      queries,
      pending: this.outbox.map((w) => w.id),
    });
  }

  reopen() {
    this.sent.clear();
    this.pulling = null;
    this.stale = true;
    this.connection.send(this, { type: "watch", scope: this.scope });
    this.outbox.forEach((write) => this.sendPush(write));
    this.pump();
  }

  closed() {
    this.pulling = null;
    this.sent.clear();
  }

  close() {
    this.end();
    this.connection.send(this, { type: "close", scope: this.scope, kind: this.kind });
  }

  end() {
    this.ended = true;
    this.connection.unregister(this);
    for (const waiters of this.waiting.values()) {
      waiters.forEach(({ reject }) => reject(new Error(`records ${this.scope} closed`)));
    }
    this.waiting.clear();
  }

  ack(acks) {
    const live = acks.filter(([id]) => this.outbox.some((w) => w.id === id));
    const refused = live.filter(([, outcome]) => outcome.refused);
    for (const [id, outcome] of refused) this.refuse(id, outcome.refused.reason);
    const done = live.filter(([, outcome]) => outcome.applied).map(([id]) => this.num(id));
    const next = this.kernel.receive(
      done,
      this.toNums(this.outbox.map((w) => w.id)),
      this.toNums(this.applied.map((w) => w.id)),
    );
    live.filter(([, outcome]) => outcome.applied).forEach(([id]) => this.settle(id, { applied: true }));
    this.outbox = this.toIds(next.pending).map((id) => this.writes.get(id));
    this.applied = this.toIds(next.applied).map((id) => this.writes.get(id));
  }

  refuse(id, reason) {
    const write = this.writes.get(id);
    this.outbox = this.outbox.filter((w) => w.id !== id);
    this.writes.delete(id);
    this.onRefused({ id, changes: write.changes, reason });
    this.settle(id, { refused: { reason } });
  }

  handle(msg, request) {
    if (msg.type === "pushed") {
      this.ack([[msg.id, msg.outcome]]);
      if (msg.outcome.applied) this.hinted = Math.max(this.hinted, msg.outcome.applied.cursor);
      this.onChange(this.state());
      this.pump();
    } else if (msg.type === "hint") {
      this.hinted = Math.max(this.hinted, msg.cursor);
      this.pump();
    } else if (msg.type === "pulled") {
      this.pulled(msg);
    } else if (msg.type === "denied" && request?.type === "push") {
      if (this.outbox.some((w) => w.id === request.id)) this.refuse(request.id, msg.reason);
      this.onChange(this.state());
    } else if (msg.type === "denied" && request?.type === "pull") {
      this.pulling = null;
    } else if (msg.type === "denied" || msg.type === "revoked") {
      this.pulling = null;
      this.end();
      this.onDenied(msg);
    }
  }

  pulled(msg) {
    const full = this.pulling?.full ?? false;
    this.pulling = null;
    this.ack(msg.acks);
    const acked = msg.acks.filter(([, outcome]) => outcome.applied).map(([id]) => id);
    const appliedIds = this.applied.map((w) => w.id);
    const fresh = new Set(msg.answers.map(([q]) => q));
    for (const [query, rows] of msg.answers) this.answers.set(query, { rows, included: appliedIds });
    if (full) {
      const kept = [...this.answers].filter(([q]) => !fresh.has(q));
      const included = includeAcked(
        kept.map(([, a]) => a.included),
        acked,
      );
      kept.forEach(([q, a], i) => this.answers.set(q, { rows: a.rows, included: included[i] }));
      this.cursor = msg.cursor;
    }
    this.prune();
    this.onChange(this.state());
    this.pump();
  }

  prune() {
    const entries = [...this.answers];
    const { needed, keep } = this.kernel.prune(
      this.toNums(this.applied.map((w) => w.id)),
      entries.map(([, a]) => this.toNums(a.included)),
    );
    const live = new Set(this.toIds(needed));
    entries.forEach(([query, a], i) => {
      if (!keep[i]) {
        this.answers.delete(query);
        this.cursor = 0;
      } else {
        this.answers.set(query, { rows: a.rows, included: a.included.filter((id) => live.has(id)) });
      }
    });
    const dropped = this.applied.filter((w) => !live.has(w.id));
    this.applied = this.applied.filter((w) => live.has(w.id));
    dropped.forEach((w) => this.writes.delete(w.id));
  }
}
