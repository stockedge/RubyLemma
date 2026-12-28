#!/usr/bin/env bash
# Regression gate for the proof audit:
#   * Rails.PolicyExpression must stay in the audit root,
#   * the audit script must include both the static theorem audit and the
#     dynamically generated proof audit,
#   * positive fixtures are accepted and unimported / bad-axiom / unevaluated /
#     sorry / unverified / mismatched fixtures are rejected by the real Lean gate.
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

if ! grep -Fxq "import Rails.PolicyExpression" Rails.lean; then
  echo "FAIL: Rails.lean must import Rails.PolicyExpression" >&2
  exit 1
fi
if ! grep -Fq "lake env lean test/verify_proofs.lean" scripts/audit_proofs.sh; then
  echo "FAIL: scripts/audit_proofs.sh must run test/verify_proofs.lean" >&2
  exit 1
fi
if ! grep -Fq "test/audit_generated_lean_proofs.rb" scripts/audit_proofs.sh; then
  echo "FAIL: scripts/audit_proofs.sh must run test/audit_generated_lean_proofs.rb" >&2
  exit 1
fi

ruby -w test/audit_generated_lean_proofs.rb --self-test

echo "Proof audit wiring and fail-closed fixtures passed."
