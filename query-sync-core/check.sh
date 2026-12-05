#!/bin/sh
# Run the workspace checks, or a given command (./check.sh cargo test -p x), in the nix toolchain.
set -eu
cd "$(dirname "$0")"
PATH="/nix/var/nix/profiles/default/bin:$PATH"
[ $# -gt 0 ] || set -- sh -c 'cargo fmt --all --check && cargo clippy --workspace --all-targets -- -D warnings && cargo test --workspace && packages/query-sync-client/build.sh && node --test packages/query-sync-client/kernel.test.js'
exec nix shell nixpkgs#cargo nixpkgs#rustc nixpkgs#clippy nixpkgs#rustfmt nixpkgs#lld nixpkgs#nodejs -c "$@"
