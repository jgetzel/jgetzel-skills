export async function load(source = new URL("./query_sync.wasm", import.meta.url)) {
  let src = await source;
  if (typeof src === "string" || src instanceof URL) src = await fetch(src);
  if (src instanceof Response) {
    if (!src.ok) throw new Error(`query-sync wasm: ${src.status} ${src.url}`);
    src = await src.arrayBuffer();
  }
  const { instance } = await WebAssembly.instantiate(src, {});
  return kernel(instance.exports);
}

function kernel(x) {
  const call = (name, words, decode) => {
    const inp = x.alloc_words(words.length);
    new Uint32Array(x.memory.buffer, inp, words.length).set(words);
    const out = x[name](inp, words.length);
    x.free_words(inp, words.length);
    const n = new Uint32Array(x.memory.buffer, out, 1)[0] + 1;
    const res = Array.from(new Uint32Array(x.memory.buffer, out, n)).slice(1);
    x.free_words(out, n);
    return decode(res);
  };
  const list = (v) => [v.length, ...v];
  const lists = (vs) => [vs.length, ...vs.flatMap(list)];
  const pends = (ps) => [ps.length, ...ps.flatMap((p) => [p.id, p.sent ? 1 : 0])];
  const unlist = (res) => {
    const out = [];
    while (res.length) out.push(res.splice(0, 1 + res[0]).slice(1));
    return out;
  };
  const cur = (c) => [c == null ? 0 : 1, c ?? 0];
  return {
    receive: (done, pending, applied) =>
      call("receive", [...list(done), ...list(pending), ...list(applied)], (r) => {
        const [p, a] = unlist(r);
        return { pending: p, applied: a };
      }),
    prune: (applied, incs) =>
      call("prune", [...list(applied), ...lists(incs)], (r) => {
        const [needed, keep] = unlist(r);
        return { needed, keep: keep.map(Boolean) };
      }),
    under: (mp, ma, lp, la) =>
      call("under", [...list(mp), ...list(ma), ...list(lp), ...list(la)], (r) => {
        const [p, a] = unlist(r);
        return { pending: p, applied: a };
      }),
    leaving: (wp, wa, lp, la, refused) =>
      call("leaving", [...list(wp), ...list(wa), ...list(lp), ...list(la), refused ? 1 : 0], (r) => unlist(r)[0]),
    answered: (applied, pending) =>
      call("answered", [...list(applied), ...pends(pending)], (r) => unlist(r)[0]),
    lays: (inc, applied, pending) =>
      call("lays", [...list(inc), ...list(applied), ...pends(pending)], (r) => unlist(r)[0]),
    cursorOf: (stored, had) => x.cursor_of(stored, ...cur(had)),
    newer: (a, o) => x.newer(...cur(a), ...cur(o)) === 1,
    StreamReader: class {
      last = 0n;
      offer(seq) {
        const offer = OFFERS[x.reader_offer(this.last, seq)];
        if (offer === "apply") this.last = seq;
        return offer;
      }
      load(seq) {
        this.last = seq;
      }
    },
  };
}

const OFFERS = ["apply", "ignore", "gap"];

export { includeAcked, RecordsClient } from "./records.js";
export { StreamClient } from "./streams.js";
export { RoomClient } from "./rooms.js";
export { Connection } from "./connection.js";
