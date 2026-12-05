# query-sync-client

TypeScript-typed client over the `query-sync-core` wasm kernel. Plain ES module, no bundler:

```html
<script type="module">
  import { load } from "./index.js";
  const k = await load(); // fetches ./query_sync.wasm beside index.js
  console.log(k.lays([], [], [{ id: 7, sent: false }])); // [7]
</script>
```

In Node, pass the bytes: `load(await readFile("query_sync.wasm"))`.

**Build and test:** `./check.sh packages/query-sync-client/build.sh && ./check.sh node --test packages/query-sync-client/kernel.test.js` from `query-sync-core/`, or `./check.sh` for everything.

Types are in `index.d.ts`. The stream reader, room state and WebSocket client go in new modules beside `index.js`, each bound by new exports in `crates/query-sync-wasm`.
