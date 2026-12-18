#!/bin/sh
# Builds claim where ./claim looks for it (and claim-tests, which check.sh runs): `lake build` here, with lake on PATH,
# else through elan from nixpkgs, then a touch, since lake leaves an up-to-date binary's mtime as it was and the launcher
# runs only a binary newer than its sources.
cd -P "$(dirname "$0")" || exit 1
if command -v lake >/dev/null 2>&1; then
  lake build claim claim-tests
elif command -v nix >/dev/null 2>&1; then
  nix shell nixpkgs#elan -c lake build claim claim-tests
else echo "claim needs lake (install elan: https://github.com/leanprover/elan) or nix" >&2; exit 1
fi && touch .lake/build/bin/claim
