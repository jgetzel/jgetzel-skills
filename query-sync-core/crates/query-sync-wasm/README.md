# query-sync-wasm

The client-side kernel of `query-sync-core` as a `wasm32-unknown-unknown` module with a plain C ABI.

**Why not wasm-bindgen:** its CLI must match the crate version exactly and adds a build tool and generated glue. The kernel only moves lists of `u32`, so a 50-line loader (`packages/query-sync-client/index.js`) is fewer moving parts. The module has no imports.

**ABI:** each list argument goes in one `u32` buffer as `[len, items...]` (a pending write is `id, sent`; a list of lists is `[count, list...]`). Copy the buffer into memory from `alloc_words`, call the function with `(ptr, words)`, read the result buffer `[words, lists...]`, and release both with `free_words`. `cursor_of` and `newer` take scalars: an optional cursor is a `(set, value)` pair.

**Build:** `./check.sh packages/query-sync-client/build.sh` (needs `lld` from nix, which `check.sh` provides). Output: `packages/query-sync-client/query_sync.wasm`.
