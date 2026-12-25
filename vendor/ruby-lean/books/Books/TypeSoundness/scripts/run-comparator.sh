#!/usr/bin/env bash
# Check the validator's safety theorems with `lake comparator` — an independent judge
# that does not load this package's .olean files into an elaborator at all.
#
#   scripts/run-comparator.sh
#
# What a pass means. For `validateD_safe`, `validateD_safe_boot` and `validateD_safe_run`
# (`Books/TypeSoundness/Comparator/config.json`), the comparator:
#
#   1. exports the statements from `Books/TypeSoundness/Comparator/Challenge.lean` (statement only, `sorry`
#      for a proof) and from `Books/TypeSoundness/Soundness.lean`, and checks that each
#      statement — and every constant it transitively mentions — is identical in both;
#   2. checks that the proofs in `Books.TypeSoundness.Soundness` depend on no axiom beyond `propext`,
#      `Quot.sound` and `Classical.choice`;
#   3. replays the whole exported dependency closure of the proofs into a fresh Lean
#      kernel (`leanchecker`).
#
# This is a stronger statement than `#print axioms`: it does not trust the elaborator,
# the environment extensions, or anything a file could do at elaboration time.
#
# The comparator ships with the toolchain (`lake comparator`), so it always matches it.
#
# **The sandbox is real only with `bwrap`.** `lake comparator` builds and exports the
# project inside a `bubblewrap` sandbox, which exists only on Linux. Without `bwrap` on
# PATH this runs with `--inadvisably-no-sandbox`. That weakens exactly one of the
# comparator's guarantees — protection against a *malicious* solution file tampering with
# the build — and none of 1–3 above. It is the right trade for checking our own proof and
# the wrong one for judging a stranger's.
set -euo pipefail
cd "$(dirname "$0")/../../.." || exit 1   # books/

if command -v bwrap >/dev/null; then
  echo "== sandbox: bwrap ($(command -v bwrap))"
  NO_SANDBOX=
else
  echo "== sandbox: NONE — bwrap not found, running with --inadvisably-no-sandbox"
  NO_SANDBOX=--inadvisably-no-sandbox
fi

echo "== comparator ($(cat lean-toolchain)): Books.TypeSoundness.Comparator.Challenge vs Books.TypeSoundness.Soundness"
LOG=$(mktemp /tmp/rubylean-comparator-XXXXXX.log)
trap 'rm -f "$LOG"' EXIT
lake comparator --config Books/TypeSoundness/Comparator/config.json ${NO_SANDBOX:+"$NO_SANDBOX"} >"$LOG" 2>&1 && rc=0 || rc=$?
# The build replay is hundreds of lines of linter output; keep the comparator's own.
grep -E "^(Building|Exporting|Running|Lean default kernel|Your solution|uncaught|error)|Child exited" "$LOG" | cut -c1-240 || true
if [[ $rc != 0 ]] || ! grep -q "^Your solution is okay!" "$LOG"; then
  echo "FAIL: the comparator did not accept (exit $rc)"
  exit 1
fi
echo "OK: the comparator accepts — statements match, axioms are Lean's three, the kernel replays the closure"
