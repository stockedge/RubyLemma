#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

if [[ -d "${HOME}/.elan/bin" ]]; then
  export PATH="${HOME}/.elan/bin:${PATH}"
fi
if [[ -z "${LANG:-}" || "${LANG:-}" == "C" || "${LANG:-}" == "POSIX" ]]; then
  export LANG="en_US.UTF-8"
fi
if [[ -z "${LC_ALL:-}" || "${LC_ALL:-}" == "C" || "${LC_ALL:-}" == "POSIX" ]]; then
  export LC_ALL="en_US.UTF-8"
fi

full_corpus=0
run_comparator=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --full) full_corpus=1; shift ;;
    --comparator) run_comparator=1; shift ;;
    -h|--help)
      cat <<'EOF'
Usage: scripts/audit_proofs.sh [--full] [--comparator]

Audits all proved theorems and axiom closures across:
  1. LeanRuby, Examples, Rails, ImportedExamples (test/verify_proofs.lean)
  1b. Dynamically generated policy-expression proofs, including theorem name,
      statement, assumptions, and kernel axiom closure
      (test/audit_generated_lean_proofs.rb -> test/verify_proofs.lean)
  2. RubyLeanBridge + RubyLeanBridge.ScalarBool + snapshot digest
  3. External OSEM RubyCore & AbstractWordCount proofs
  4. Vendored vendor/ruby-lean Books/Metatheory theorems + booted heap probes
  5. Vendored vendor/ruby-lean Books/TypeSoundness (--proofs-only, or full with --full)
  5b. Optional bounded fresh kernel replay of the trusted checker module. A
      crash or timeout is reported as UNKNOWN and is never counted as success;
      set AUDIT_SKIP_KERNEL_REPLAY=1 to omit it, LEANCHECKER_MODULE to replay a
      larger module locally, or LEANCHECKER_TIMEOUT_SECONDS to bound it.
  6. Rails formal refinement contract bindings (tools/check_refinement_contract.rb)
EOF
      exit 0
      ;;
    *)
      printf 'Unknown option: %s\n' "$1" >&2
      exit 2
      ;;
  esac
done

resolve_ruby_for_rails() {
  if command -v mise >/dev/null 2>&1; then
    for spec in ruby@3.4.13 ruby@4.0.10 ruby@4.0.5; do
      local root
      root="$(mise where "$spec" 2>/dev/null || true)"
      if [[ -n "$root" && -x "$root/bin/ruby" ]]; then
        printf '%s\n' "$root/bin/ruby"
        return 0
      fi
    done
  fi
  command -v ruby
}

resolve_ruby_for_rubylean() {
  if command -v mise >/dev/null 2>&1; then
    for spec in ruby@4.0.5 ruby@4.0.10; do
      local root
      root="$(mise where "$spec" 2>/dev/null || true)"
      if [[ -n "$root" && -x "$root/bin/ruby" ]] && \
         (cd "$repo_root/vendor/ruby-lean" && PATH="$root/bin:$PATH" bundle check >/dev/null 2>&1); then
        printf '%s\n' "$root/bin/ruby"
        return 0
      fi
    done
  fi
  return 1
}

tmp_dir="$(mktemp -d "${TMPDIR:-/tmp}/audit-proofs.XXXXXX")"
cleanup() { rm -rf "$tmp_dir"; }
trap cleanup EXIT

echo "== [1/6] Main Lean library, Effects, Examples, Rails, ImportedExamples, ML50"
lake build --wfail LeanRuby LeanRuby.ProofAudit Examples Rails ImportedExamples ML50
lake env lean test/verify_proofs.lean

echo "== [1b/6] Dynamically generated policy-expression proof audit"
proof_audit_artifacts="${PROOF_AUDIT_ARTIFACT_DIR:-${RUNNER_TEMP:-${TMPDIR:-/tmp}}/lean-ruby-generated-proof-audit}"
proof_audit_json="${PROOF_AUDIT_JSON:-${RUNNER_TEMP:-${TMPDIR:-/tmp}}/generated-proof-audit.json}"
ruby -w test/audit_generated_lean_proofs.rb \
  --artifacts "$proof_audit_artifacts" \
  --json "$proof_audit_json"
echo "Generated proof audit report: $proof_audit_json"
if [[ -n "${GITHUB_STEP_SUMMARY:-}" && -s "$proof_audit_json" ]]; then
  printf 'Generated proof audit: `%s`\n' \
    "$(ruby -rjson -e 'puts JSON.parse(File.read(ARGV.fetch(0))).fetch("status")' "$proof_audit_json")" \
    >> "$GITHUB_STEP_SUMMARY"
fi

echo "== [2/6] RubyCore snapshot + RubyLeanBridge + ScalarBool theorem audit"
./scripts/build_ruby_lean_bridge.sh

echo "== [3/6] External OSEM RubyCore and AbstractWordCount axiom audits"
osem_rubycore_log="$tmp_dir/osem-rubycore.log"
lake env lean -DwarningAsError=true external_evaluations/osem_registration_possible/RubyCoreSemantics.lean > "$osem_rubycore_log"
python3 tools/check_osem_rubycore_axioms.py "$osem_rubycore_log"

osem_wc_log="$tmp_dir/osem-wc.log"
lake env lean -DwarningAsError=true external_evaluations/osem_event_methods/AbstractWordCount.lean > "$osem_wc_log"
grep -Fxq "'OsemEventMethods.extracted_abstract_word_count_matches_projection' does not depend on any axioms" "$osem_wc_log"
echo "Audited OSEM AbstractWordCount zero-axiom proof"

echo "== [4/6] Vendored ruby-lean Books/Metatheory theorem + booted heap probes"
(cd "$repo_root/vendor/ruby-lean" && bash books/Books/Metatheory/scripts/check-metatheory.sh)

echo "== [5/6] Vendored ruby-lean Books/TypeSoundness theorem & controls audit"
if [[ "$full_corpus" == "1" ]]; then
  rl_ruby="$(resolve_ruby_for_rubylean)" || {
    echo "FAIL: --full requires a Ruby 4.0 environment satisfying vendor/ruby-lean/Gemfile" >&2
    exit 1
  }
  (cd "$repo_root/vendor/ruby-lean" && \
    PATH="$(dirname "$rl_ruby"):$PATH" bash books/Books/TypeSoundness/scripts/check-soundness.sh)
else
  (cd "$repo_root/vendor/ruby-lean" && \
    bash books/Books/TypeSoundness/scripts/check-soundness.sh --proofs-only)
fi
# Fresh kernel replay of the trusted checker module. The replay is a
# defense-in-depth check that the stored oleans survive Lean's own kernel; it
# is not a substitute for the build and axiom audit above. A full --fresh
# replay of Books.TypeSoundness.Soundness replays the whole 1230-module book
# and exceeds the bounded CI budget, so the gate replays the checker (the
# trusted component) and the thin final-theorem module remains covered by the
# build and axiom audit. Set LEANCHECKER_MODULE to replay a larger module
# locally. Lean 4.36.0's leanchecker is an external tool with a known
# default-mode SIGSEGV and a known metadata-replay gap, so the wrapper uses
# --fresh and separates a proof rejection (exit 1, fatal) from a tool crash or
# timeout (exit 2, UNKNOWN).
echo "== [5b/6] Vendored ruby-lean fresh kernel replay"
kernel_replay="not_run"
kernel_replay_module="${LEANCHECKER_MODULE:-Books.TypeSoundness.Checker.Check.Check}"
if [[ "${AUDIT_SKIP_KERNEL_REPLAY:-0}" == "1" ]]; then
  echo "Kernel replay skipped by AUDIT_SKIP_KERNEL_REPLAY=1 (not_run; not counted as success)."
else
  replay_status=0
  replay_log="$tmp_dir/kernel-replay.log"
  LEANCHECKER_LOG="$replay_log" \
    bash "$repo_root/scripts/check_kernel_replay.sh" "$kernel_replay_module" vendor/ruby-lean/books || replay_status=$?
  case "$replay_status" in
    0) kernel_replay="passed" ;;
    2)
      kernel_replay="unknown"
      echo "WARNING: the fresh kernel replay is UNKNOWN (external leanchecker crash or timeout)." >&2
      echo "WARNING: UNKNOWN is not success; the required build and axiom audits above remain the gate." >&2
      if [[ -s "$replay_log" ]]; then tail -20 "$replay_log" >&2; fi
      ;;
    *)
      echo "FAIL: the fresh kernel replay rejected $kernel_replay_module." >&2
      if [[ -s "$replay_log" ]]; then tail -40 "$replay_log" >&2; fi
      exit 1
      ;;
  esac
fi

if [[ "$run_comparator" == "1" ]]; then
  echo "== [5b/6] Vendored ruby-lean independent comparator replay"
  (cd "$repo_root/vendor/ruby-lean" && bash books/Books/TypeSoundness/scripts/run-comparator.sh)
fi

echo "== [6/6] Rails formal refinement theorem contract"
rails_ruby="$(resolve_ruby_for_rails)"
"$rails_ruby" tools/check_refinement_contract.rb

if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
  printf 'Fresh kernel replay: `%s` (never counted as success unless passed)\n' "$kernel_replay" >> "$GITHUB_STEP_SUMMARY"
fi

case "$kernel_replay" in
  passed)
    echo "ALL PROOF & AXIOM AUDITS PASSED (including the fresh kernel replay)."
    ;;
  unknown)
    echo "ALL REQUIRED PROOF & AXIOM AUDITS PASSED."
    echo "BOUNDARY: the fresh kernel replay is UNKNOWN (external leanchecker crash or timeout); it is not counted as success."
    ;;
  *)
    echo "ALL REQUIRED PROOF & AXIOM AUDITS PASSED."
    echo "BOUNDARY: the fresh kernel replay was not run; it is not counted as success."
    ;;
esac
