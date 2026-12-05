#!/bin/sh
# Build the wasm kernel and put it beside index.js. Run via ../../check.sh packages/query-sync-client/build.sh
set -eu
cd "$(dirname "$0")/../.."
cargo build -p query-sync-wasm --target wasm32-unknown-unknown --release
cp target/wasm32-unknown-unknown/release/query_sync_wasm.wasm packages/query-sync-client/query_sync.wasm
