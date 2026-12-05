import { test } from "node:test";
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { load } from "./index.js";

const k = await load(await readFile(new URL("./query_sync.wasm", import.meta.url)));

test("an acknowledged write is drawn until the answer includes it", () => {
  assert.deepEqual(k.lays([], [], [{ id: 7, sent: false }]), [7]);
  const { pending, applied } = k.receive([7], [7], []);
  assert.deepEqual(pending, []);
  assert.deepEqual(applied, [7]);
  assert.deepEqual(k.lays([], applied, []), [7]);
  assert.deepEqual(k.lays([7], applied, []), []);
});

test("overlays go applied, then sent, then unsent, skipping included ids", () => {
  const pending = [{ id: 4, sent: false }, { id: 5, sent: true }, { id: 6, sent: false }];
  assert.deepEqual(k.lays([1, 6], [1, 2], pending), [2, 5, 4]);
});

test("merging stored writes does not requeue applied ones", () => {
  assert.deepEqual(k.under([2, 3], [1], [1, 3, 4], []), { pending: [2, 3, 4], applied: [1] });
});

test("pruning drops answers that still need a forgotten write", () => {
  const applied = Array.from({ length: 101 }, (_, i) => i + 1);
  const { needed, keep } = k.prune(applied, [[], [1]]);
  assert.deepEqual(needed, applied.slice(1));
  assert.deepEqual(keep, [false, true]);
});

test("leaving lets go of dropped applied writes, and pending ones unless refused", () => {
  assert.deepEqual(k.leaving([1, 2], [3, 4], [1], [4], false), [3, 2]);
  assert.deepEqual(k.leaving([1, 2], [3, 4], [1], [4], true), [3]);
});

test("an answer from now has the applied and the sent writes", () => {
  assert.deepEqual(k.answered([1], [{ id: 2, sent: true }, { id: 3, sent: false }]), [1, 2]);
});

test("a tab keeps its own cursor over another tab's later one", () => {
  assert.equal(k.cursorOf(5, null), 5);
  assert.equal(k.cursorOf(5, 3), 3);
  assert.equal(k.cursorOf(5, 9), 5);
  assert.equal(k.cursorOf(-2, -7), -7);
});

test("a stored answer is preferred only at a later cursor; none is earliest", () => {
  assert.equal(k.newer(null, null), false);
  assert.equal(k.newer(3, null), false);
  assert.equal(k.newer(null, 0), true);
  assert.equal(k.newer(3, 4), true);
  assert.equal(k.newer(4, 4), false);
});

test("empty lists and large inputs round-trip", () => {
  assert.deepEqual(k.receive([], [], []), { pending: [], applied: [] });
  const big = Array.from({ length: 5000 }, (_, i) => i);
  assert.deepEqual(k.receive(big, big, []).applied, big);
});
