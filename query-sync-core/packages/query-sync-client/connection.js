const REPLIES = new Set(["welcome", "pushed", "pulled", "watching", "appended", "catchup", "joined", "closed", "denied"]);
const OWNER = {
  pushed: "records",
  pulled: "records",
  watching: "records",
  hint: "records",
  appended: "streams",
  catchup: "streams",
  event: "streams",
  joined: "rooms",
  room: "rooms",
};
const REQUEST_OWNER = {
  push: "records",
  pull: "records",
  watch: "records",
  append: "streams",
  subscribe: "streams",
  join: "rooms",
};

const noop = () => {};

export class Connection {
  constructor({ url, token, socket = (u) => new WebSocket(u), maxBackoff = 30000, backoff = (attempt) => Math.min(maxBackoff, 250 * 2 ** attempt), onStatus = noop }) {
    this.url = url;
    this.token = token;
    this.socket = socket;
    this.backoff = backoff;
    this.onStatus = onStatus;
    this.channels = new Map();
    this.expected = [];
    this.attempt = 0;
    this.up = false;
    this.stopped = true;
    this.user = null;
  }

  open() {
    this.stopped = false;
    const ws = (this.ws = this.socket(this.url));
    ws.onopen = () => {
      this.up = true;
      this.onStatus(true);
      this.send({ type: "hello", token: this.token });
      for (const channel of this.channels.values()) channel.reopen();
    };
    ws.onmessage = (event) => this.receive(JSON.parse(event.data));
    ws.onclose = () => {
      if (this.ws !== ws) return;
      const wasUp = this.up;
      this.up = false;
      if (wasUp) this.onStatus(false);
      this.expected = [];
      for (const channel of this.channels.values()) channel.closed();
      if (!this.stopped) setTimeout(() => this.open(), this.backoff(this.attempt++));
    };
  }

  close() {
    this.stopped = true;
    this.ws?.close();
  }

  register(channel) {
    this.channels.set(`${channel.kind}:${channel.scope}`, channel);
    if (this.up) channel.reopen();
  }

  unregister(channel) {
    const key = `${channel.kind}:${channel.scope}`;
    if (this.channels.get(key) === channel) this.channels.delete(key);
  }

  send(request) {
    if (!this.up) return false;
    if (request.type !== "update") {
      this.expected.push({ kind: REQUEST_OWNER[request.type] ?? request.kind, scope: request.scope, request });
    }
    this.ws.send(JSON.stringify(request));
    return true;
  }

  inScope(scope) {
    return [...this.channels.values()].filter((channel) => channel.scope === scope);
  }

  receive(msg) {
    if (msg.type === "welcome") {
      this.attempt = 0;
      this.user = msg.user;
      this.expected.shift();
      return;
    }
    if (msg.type === "revoked") {
      this.inScope(msg.scope).forEach((channel) => channel.handle(msg));
      return;
    }
    if (msg.type === "denied") {
      const head = this.expected[0];
      if (head?.scope === msg.scope) {
        this.expected.shift();
        this.channels.get(`${head.kind}:${head.scope}`)?.handle(msg, head.request);
      } else {
        this.inScope(msg.scope).forEach((channel) => channel.handle(msg));
      }
      return;
    }
    if (REPLIES.has(msg.type)) this.expected.shift();
    this.channels.get(`${OWNER[msg.type]}:${msg.scope}`)?.handle(msg);
  }
}
