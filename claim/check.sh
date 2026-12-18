#!/bin/sh
# Builds claim and its tests, refuses partial def or panicking access in non-test code, and runs claim-tests (the
# script's cases and claim's own, against a scratch ledger) on the built binary.
cd "$(dirname "$0")" || exit 1
if find Claims -name '*.lean' -print0 | xargs -0 perl nopanic.pl *.lean | grep .; then
  echo "partial def or panicking access (]! .get! .head! .toNat! .getLast! .back! panic! unreachable!) in non-test code" >&2; exit 1
fi
lean_do() { if command -v lake >/dev/null; then lake "$@"; else nix shell nixpkgs#elan -c lake "$@"; fi; }
lean_do build || exit 1
.lake/build/bin/claim-tests >.lake/claim-tests.log 2>&1 || { grep -v "^ok " .lake/claim-tests.log; exit 1; }
tail -1 .lake/claim-tests.log
