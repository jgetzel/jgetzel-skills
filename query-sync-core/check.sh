#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ $# -eq 0 ] && grep -rnE --include='*.rs' --include='*.ts' --include='*.js' --exclude-dir=target --exclude-dir=node_modules '^[[:space:]]*(//|/\*)|[[:space:]]//[[:space:]]' .; then
  echo "comments are not allowed" >&2
  exit 1
fi
PATH="/nix/var/nix/profiles/default/bin:$PATH"
[ $# -gt 0 ] || set -- sh -c 'cargo fmt --all --check && cargo clippy --workspace --all-targets -- -D warnings && cargo test --workspace && cargo build -p query-sync-server && packages/query-sync-client/build.sh && node --test packages/query-sync-client/*.test.js'
exec nix shell nixpkgs#cargo nixpkgs#rustc nixpkgs#clippy nixpkgs#rustfmt nixpkgs#lld nixpkgs#nodejs -c "$@"
