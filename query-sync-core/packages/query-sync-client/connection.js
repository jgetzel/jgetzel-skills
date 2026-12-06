const PUSHED = { hint: "records", event: "streams", room: "rooms" };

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
      this.send(null, { type: "hello", token: this.token });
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

  send(channel, request) {
    if (!this.up) return false;
    if (request.type !== "update") this.expected.push({ kind: channel?.kind, request });
    this.ws.send(JSON.stringify(request));
    return true;
  }

  receive(msg) {
    if (msg.type === "revoked") {
      for (const channel of [...this.channels.values()]) if (channel.scope === msg.scope) channel.handle(msg);
      return;
    }
    if (PUSHED[msg.type]) {
      this.channels.get(`${PUSHED[msg.type]}:${msg.scope}`)?.handle(msg);
      return;
    }
    const head = this.expected.shift();
    if (msg.type === "closed") return;
    if (msg.type === "welcome") {
      this.attempt = 0;
      this.user = msg.user;
      return;
    }
    this.channels.get(`${head?.kind}:${msg.scope}`)?.handle(msg, head?.request);
  }
}
