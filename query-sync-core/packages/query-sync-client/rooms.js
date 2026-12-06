const noop = () => {};

export class RoomClient {
  kind = "rooms";

  constructor(connection, { scope, value, onChange = noop, onEnded = noop }) {
    this.connection = connection;
    this.scope = scope;
    this.value = value;
    this.onChange = onChange;
    this.onEnded = onEnded;
    this.participants = new Map();
    this.counter = 0;
    this.ended = false;
    connection.register(this);
  }

  reopen() {
    if (this.ended) return;
    this.counter = 0;
    this.connection.send(this, { type: "join", scope: this.scope, value: this.value });
  }

  closed() {}

  close() {
    this.ended = true;
    this.connection.unregister(this);
    this.connection.send(this, { type: "close", scope: this.scope, kind: this.kind });
  }

  update(value) {
    this.value = value;
    if (this.ended || !this.connection.up) return;
    this.connection.send(this, { type: "update", scope: this.scope, counter: ++this.counter, value });
  }

  handle(msg) {
    if (msg.type === "joined") {
      this.participants = new Map(msg.state);
      this.onChange(this.participants);
    } else if (msg.type === "room") {
      msg.changed.forEach(([who, value]) => this.participants.set(who, value));
      msg.left.forEach((who) => this.participants.delete(who));
      this.onChange(this.participants);
    } else {
      this.ended = true;
      this.connection.unregister(this);
      this.onEnded({ type: msg.type, reason: msg.reason });
    }
  }
}
