const noop = () => {};

export class StreamClient {
  kind = "streams";

  constructor(connection, options) {
    const { kernel, scope, last = 0, onEvent = noop, onSnapshot = noop, onDenied = noop } = options;
    this.connection = connection;
    this.scope = scope;
    this.newId = options.newId ?? (() => crypto.randomUUID());
    this.onEvent = onEvent;
    this.onSnapshot = onSnapshot;
    this.onDenied = onDenied;
    this.reader = new kernel.StreamReader();
    this.reader.load(BigInt(last));
    this.ops = new Map();
    this.waiting = 0;
    connection.register(this);
  }

  get last() {
    return this.reader.last;
  }

  subscribe() {
    if (this.connection.send(this, { type: "subscribe", scope: this.scope, after: Number(this.reader.last) })) {
      this.waiting++;
    }
  }

  append(payload, op = this.newId()) {
    if (this.ended) return Promise.reject(new Error(`stream ${this.scope} closed`));
    return new Promise((resolve, reject) => {
      this.ops.set(op, { payload, resolve, reject });
      this.sendAppend(op);
    });
  }

  sendAppend(op) {
    this.connection.send(this, { type: "append", scope: this.scope, op, payload: this.ops.get(op).payload });
  }

  reopen() {
    this.waiting = 0;
    this.subscribe();
    for (const op of this.ops.keys()) this.sendAppend(op);
  }

  closed() {
    this.waiting = 0;
  }

  close() {
    this.end();
    this.connection.send(this, { type: "close", scope: this.scope, kind: this.kind });
  }

  end() {
    this.ended = true;
    this.connection.unregister(this);
    for (const { reject } of this.ops.values()) reject(new Error(`stream ${this.scope} closed`));
    this.ops.clear();
  }

  apply(event) {
    const offer = this.reader.offer(BigInt(event.seq));
    if (offer === "apply") this.onEvent(event);
    if (offer === "gap") this.subscribe();
    return offer !== "gap";
  }

  handle(msg, request) {
    if (msg.type === "appended") {
      this.ops.get(msg.op)?.resolve(msg.seq);
      this.ops.delete(msg.op);
    } else if (msg.type === "catchup") {
      this.waiting = Math.max(0, this.waiting - 1);
      if (msg.snapshot && BigInt(msg.snapshot.seq) > this.reader.last) {
        this.onSnapshot(msg.snapshot);
        this.reader.load(BigInt(msg.snapshot.seq));
      }
      const whole = msg.events.every((event) => this.apply(event));
      if (whole && msg.more && this.waiting === 0) this.subscribe();
    } else if (msg.type === "event") {
      if (this.waiting === 0) this.apply(msg);
    } else if (msg.type === "denied" && request?.type === "append") {
      this.ops.get(request.op)?.reject(new Error(`append ${request.op} denied: ${msg.reason}`));
      this.ops.delete(request.op);
    } else {
      this.waiting = 0;
      this.end();
      this.onDenied(msg);
    }
  }
}
