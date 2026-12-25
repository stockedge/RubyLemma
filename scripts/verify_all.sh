#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
tmp_root="$(mktemp -d "${TMPDIR:-/tmp}/lean-ruby-verify.XXXXXX")"
cleanup() { rm -rf "$tmp_root"; }
trap cleanup EXIT

cd "$repo_root"

python_bin="${VERIFY_ALL_PYTHON_BIN:-python3.12}"
if ! command -v "$python_bin" >/dev/null 2>&1; then
  printf 'Required Python interpreter not found: %s (set VERIFY_ALL_PYTHON_BIN to a Python >= 3.10 executable)\n' "$python_bin" >&2
  exit 2
fi
python_version="$("$python_bin" -c 'import sys; print(".".join(map(str, sys.version_info[:3])))')"
if ! "$python_bin" -c 'import sys; raise SystemExit(0 if sys.version_info >= (3, 10) else 1)'; then
  printf 'Python >= 3.10 is required by the local verification suite; found %s at %s\n' "$python_version" "$python_bin" >&2
  exit 2
fi

if [[ -z "${LANG:-}" || "${LANG:-}" == "C" || "${LANG:-}" == "POSIX" ]]; then
  export LANG="en_US.UTF-8"
fi
if [[ -z "${LC_ALL:-}" || "${LC_ALL:-}" == "C" || "${LC_ALL:-}" == "POSIX" ]]; then
  export LC_ALL="en_US.UTF-8"
fi

cache_mode="${VERIFY_ALL_CACHE_MODE:-not_recorded}"
manifest_path="${VERIFY_ALL_MANIFEST:-}"
diagnostics_dir="${VERIFY_ALL_DIAGNOSTICS_DIR:-}"
clean_checkout=0
clean_checkout_dir="${VERIFY_ALL_CLEAN_CHECKOUT_DIR:-}"

usage() {
  cat <<'EOF'
Usage: scripts/verify_all.sh [options]

Runs every local verification gate and writes a machine-readable manifest.

  --manifest PATH            Manifest JSON path (default: a fresh artifact directory)
  --diagnostics-dir PATH     Per-target logs and failure diagnostics
  --cache-mode MODE          hit | miss | disabled | not_recorded (default: not_recorded)
  --clean-checkout           Run the gate from a fresh local clone at HEAD
  --clean-checkout-dir PATH  Reuse (or create) a clean checkout directory; run twice
                             with --cache-mode miss and --cache-mode hit to exercise both
  -h, --help                 Show this help

The manifest records required target results, skips, timeouts, toolchains, commit,
cache evidence, evidence areas, and diagnostic paths. A failed target, a required
skip, an unknown target, or an unverified area never aggregates as success.
VERIFY_RAILS_DB=0 is recorded as a required skip, so it makes the manifest fail
even when every executed target passed.
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --manifest) [[ -n "${2:-}" ]] || { echo "--manifest requires a value" >&2; exit 2; }; manifest_path="$2"; shift 2 ;;
    --diagnostics-dir) [[ -n "${2:-}" ]] || { echo "--diagnostics-dir requires a value" >&2; exit 2; }; diagnostics_dir="$2"; shift 2 ;;
    --cache-mode) [[ -n "${2:-}" ]] || { echo "--cache-mode requires a value" >&2; exit 2; }; cache_mode="$2"; shift 2 ;;
    --clean-checkout) clean_checkout=1; shift ;;
    --clean-checkout-dir) [[ -n "${2:-}" ]] || { echo "--clean-checkout-dir requires a value" >&2; exit 2; }; clean_checkout_dir="$2"; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
done

case "$cache_mode" in
  hit|miss|disabled|not_recorded) ;;
  *) echo "Unknown cache mode: $cache_mode" >&2; exit 2 ;;
esac

if [[ "$clean_checkout" == "1" && "${VERIFY_ALL_IN_CLEAN_CHECKOUT:-0}" != "1" ]]; then
  if [[ -z "$clean_checkout_dir" ]]; then
    clean_checkout_dir="$(mktemp -d "${TMPDIR:-/tmp}/lean-ruby-clean-checkout.XXXXXX")"
  fi
  if [[ -z "$(find "$clean_checkout_dir" -mindepth 1 -maxdepth 1 -print -quit 2>/dev/null)" ]]; then
    echo "Creating a clean checkout at $clean_checkout_dir"
    git clone --quiet --shared "$repo_root" "$clean_checkout_dir"
    git -C "$clean_checkout_dir" checkout --quiet --detach "$(git -C "$repo_root" rev-parse HEAD)"
  else
    echo "Reusing the clean checkout at $clean_checkout_dir"
  fi
  child_args=(--cache-mode "$cache_mode")
  [[ -n "$manifest_path" ]] && child_args+=(--manifest "$manifest_path")
  [[ -n "$diagnostics_dir" ]] && child_args+=(--diagnostics-dir "$diagnostics_dir")
  VERIFY_ALL_IN_CLEAN_CHECKOUT=1 VERIFY_ALL_CLEAN_CHECKOUT_DIR="$clean_checkout_dir" \
    exec bash "$clean_checkout_dir/scripts/verify_all.sh" "${child_args[@]}"
fi

artifact_root="${VERIFY_ALL_ARTIFACT_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/lean-ruby-verify-all-artifacts.XXXXXX")}"
manifest_path="${manifest_path:-$artifact_root/verification-manifest.json}"
manifest_markdown="${manifest_path%.json}.md"
diagnostics_dir="${diagnostics_dir:-$artifact_root/diagnostics}"
targets_file="$artifact_root/targets.tsv"
mkdir -p "$diagnostics_dir"
: > "$targets_file"
current_target=""

record_target() {
  local identifier="${1//=/:}"
  printf '%s\t%s\n' "$identifier" "$2" >> "$targets_file"
}

target_begin() {
  current_target="$1"
  printf '\n==> %s\n' "$1"
}

target_ok() {
  if [[ -n "$current_target" ]]; then
    record_target "$current_target" passed
    current_target=""
  fi
}

rails_lock_ruby_version="$(awk '/^RUBY VERSION$/ { getline; sub(/^[[:space:]]*ruby /, ""); sub(/p[0-9]+$/, ""); print; exit }' rails_example/Gemfile.lock)"
rails_app_ruby_bin=""
if [[ -n "$rails_lock_ruby_version" ]] && command -v mise >/dev/null 2>&1; then
  rails_app_ruby_root="$(mise where "ruby@$rails_lock_ruby_version" 2>/dev/null || true)"
  if [[ -x "$rails_app_ruby_root/bin/ruby" ]]; then
    rails_app_ruby_bin="$rails_app_ruby_root/bin/ruby"
  fi
fi
rails_app_path="$PATH"
if [[ -n "$rails_app_ruby_bin" ]]; then
  rails_app_path="$(dirname "$rails_app_ruby_bin"):$PATH"
  export PATH="$rails_app_path"
fi

ruby4_bin="${RUBY_BIN:-}"
if [[ -z "$ruby4_bin" ]] && command -v mise >/dev/null 2>&1; then
  for spec in ruby@4.0.10 ruby@4.0.5 ruby@4; do
    ruby4_root="$(mise where "$spec" 2>/dev/null || true)"
    if [[ -x "$ruby4_root/bin/ruby" ]]; then
      ruby4_bin="$ruby4_root/bin/ruby"
      break
    fi
  done
fi
if [[ -z "$ruby4_bin" ]]; then
  ruby4_bin="ruby"
fi

vendored_ruby_bin=""
if command -v mise >/dev/null 2>&1; then
  vendored_ruby_root="$(mise where ruby@4.0.5 2>/dev/null || true)"
  if [[ -x "$vendored_ruby_root/bin/ruby" ]]; then
    vendored_ruby_bin="$vendored_ruby_root/bin/ruby"
  fi
fi

run() {
  local description="$*"
  target_begin "$description"
  local log
  # BSD mktemp (macOS) requires the X run at the end of the template. Keep
  # this portable across BSD and GNU instead of placing a suffix after it.
  log="$(mktemp "$diagnostics_dir/target.XXXXXX")"
  local status=0
  set +e
  "$@" 2>&1 | tee "$log"
  status=${PIPESTATUS[0]}
  set -e
  if (( status == 0 )); then
    target_ok
  else
    record_target "$current_target" failed
    current_target=""
    printf '\nFAILED: %s (exit %s); log: %s\n' "$description" "$status" "$log" >&2
    exit "$status"
  fi
}

write_manifest() {
  local exit_status="$1"
  local commit lean_version ruby_version quint_version python_runtime_version inputs_sha256 cache_key job_result
  local writer_status=0
  commit="$(git rev-parse HEAD 2>/dev/null || true)"
  [[ -n "$commit" ]] || commit="unknown"
  ruby_version="$(ruby -e 'print RUBY_VERSION' 2>/dev/null || true)"
  [[ -n "$ruby_version" ]] || ruby_version="unknown"
  lean_version="$(lake --version 2>/dev/null | sed -n 's/.*Lean version \([0-9][^ )]*\).*/\1/p' | head -n 1 || true)"
  [[ -n "$lean_version" ]] || lean_version="unknown"
  quint_version="$(ruby -rjson -e 'puts JSON.parse(File.read(ARGV.fetch(0))).dig("dependencies", "@informalsystems/quint")' tools/quint/package.json 2>/dev/null || true)"
  [[ -n "$quint_version" ]] || quint_version="unknown"
  python_runtime_version="$python_version"
  inputs_sha256="$(git archive --format=tar HEAD 2>/dev/null | ruby -rdigest -e 'STDIN.binmode; print Digest::SHA256.hexdigest(STDIN.read)' 2>/dev/null || true)"
  [[ -n "$inputs_sha256" ]] || inputs_sha256="$commit"
  cache_key="verify-all-v2-${lean_version}-${inputs_sha256:0:16}"
  if [[ "$exit_status" == "0" ]]; then job_result="success"; else job_result="failure"; fi

  local -a args=(
    --workflow "Lean & Ruby Transpiler CI (local verify_all)"
    --event local
    --commit "$commit"
    --toolchain "ruby=$ruby_version"
    --toolchain "python=$python_runtime_version"
    --toolchain "lean=$lean_version"
    --toolchain "quint=$quint_version"
    --job "verify_all=$job_result"
    --job-timeout verify_all=240
    --job-toolchain "verify_all=lean=$lean_version"
    --job-toolchain "verify_all=python=$python_runtime_version"
    --job-toolchain "verify_all=ruby=$ruby_version"
    --job-toolchain "verify_all=quint=$quint_version"
    --job-artifact "verify_all=$manifest_path"
    --job-artifact "verify_all=$targets_file"
    --job-diagnostic "verify_all=$diagnostics_dir"
    --limitation "Local verify_all gate. Hosted CI job results, cache-miss/cache-hit runs, and their artifacts are separate evidence."
    --limitation "The cache mode is the explicit --cache-mode value; the manifest checks commit/toolchain/input bindings but does not contact a remote cache."
    --limitation "Local manifests bind cache inputs to the committed HEAD; uncommitted working-tree changes are not included in the input digest."
    --limitation "The optional fresh kernel replay is UNKNOWN on an external tool crash or timeout and is never counted as success."
    --output "$manifest_path"
    --markdown "$manifest_markdown"
  )
  local area
  for area in proof quint rubycore rails_replay pbt publish_safety; do
    args+=(--job-area "verify_all=$area")
  done
  if [[ -s "$targets_file" ]]; then
    local target_id target_status
    while IFS=$'\t' read -r target_id target_status; do
      [[ -n "$target_id" ]] && args+=(--target "verify_all=$target_id=$target_status")
    done < "$targets_file"
  fi
  if [[ "$exit_status" != "0" ]] && ! grep -q $'\tfailed' "$targets_file" 2>/dev/null; then
    args+=(--target "verify_all=unrecorded-failure=failed")
  fi
  if [[ "$cache_mode" == "hit" || "$cache_mode" == "miss" ]]; then
    args+=(--cache "verify_all=$cache_mode,key=$cache_key,components=toolchain+inputs+schema+commit,inputs_sha256=$inputs_sha256,expected_inputs_sha256=$inputs_sha256,observed_commit=$commit,expected_commit=$commit,observed_toolchain=$lean_version,expected_toolchain=$lean_version")
  fi
  if [[ "${VERIFY_RAILS_DB:-1}" != "1" ]]; then
    args+=(--skip "Rails/ActiveRecord database tests=VERIFY_RAILS_DB=0")
  fi
  printf '\n==> Verification manifest\n'
  if command -v ruby >/dev/null 2>&1; then
    ruby tools/write_verification_manifest.rb "${args[@]}" || writer_status=$?
  else
    printf 'FAIL: ruby is required to write the verification manifest.\n' >&2
    writer_status=127
  fi
  if (( exit_status == 0 && writer_status != 0 )); then
    printf 'FAIL: verification manifest is not green; inspect %s\n' "$manifest_path" >&2
    return 1
  fi
  return 0
}

finish() {
  local exit_status=$?
  trap - EXIT INT TERM
  if [[ -n "${current_target:-}" ]]; then
    record_target "$current_target" failed
    current_target=""
  fi
  cleanup
  if ! write_manifest "$exit_status"; then
    exit_status=1
  fi
  printf 'Verification manifest: %s\n' "$manifest_path"
  printf 'Diagnostics: %s\n' "$diagnostics_dir"
  if (( exit_status == 0 )); then
    printf '\nAll local verification gates passed.\n'
  else
    printf '\nThe verification gate did not pass; see the manifest and diagnostics above.\n' >&2
  fi
  exit "$exit_status"
}

trap finish EXIT
trap 'exit 130' INT
trap 'exit 143' TERM


run ./test/publish_safety_test.sh

run lake build --wfail
run lake build --wfail Rails
run lake build --wfail Rails.QuintAst
run "$python_bin" -m unittest discover -s test -p "test_*.py"
run lake env lean test/verify_proofs.lean
run lake env lean test/effect_ir_test.lean
target_begin "Rails effect oracle matches the committed Lean contract"
lake env lean test/rails_effect_oracle.lean > "$tmp_root/rails-effect-contract.json"
diff -u rails_example/app/effects/lean_contract.json "$tmp_root/rails-effect-contract.json"
target_ok
run ruby -w test/approval_world_differential_test.rb

run ./scripts/sync_verified.sh "$tmp_root/verified"
target_begin "committed verified Ruby matches transpiler output"
diff -ru rails_example/app/verified "$tmp_root/verified"
target_ok
run ./scripts/sync_verified.sh "$tmp_root/verified-repeat"
target_begin "verified Ruby regeneration is deterministic"
diff -ru "$tmp_root/verified" "$tmp_root/verified-repeat"
target_ok
run ./scripts/sync_imported.sh "$tmp_root/imported"
target_begin "committed imported Lean matches importer output"
diff -ru ImportedExamples "$tmp_root/imported" --exclude='*Proofs.lean' --exclude='ImportedExamples.lean'
target_ok
run ./scripts/sync_imported.sh "$tmp_root/imported-repeat"
target_begin "imported Lean regeneration is deterministic"
diff -ru "$tmp_root/imported" "$tmp_root/imported-repeat"
target_ok

run ruby -w test/import_ruby_test.rb
run ruby -w test/effect_import_test.rb
run env RUBY_BIN="$ruby4_bin" ruby -w test/cli_3level_compiler_test.rb
run ruby -w test/gem_contract_test.rb
run ruby -w test/differential_test.rb
run ruby -w rails_example/test/rails_integration_test.rb
run ruby -w test/replay_quint_trace_test.rb
if [[ -n "$rails_app_ruby_bin" ]]; then
  run env -u BUNDLE_FORCE_RUBY_PLATFORM RAILS_REPLAY_RUBY_BIN="$rails_app_ruby_bin" ruby -w test/rails_formal_test.rb
else
  run ruby -w test/rails_formal_test.rb
fi
run ruby -w test/toolchain_compatibility_test.rb
run ruby -w test/ml50_sdk_test.rb --seed 89
run ruby -w test/verification_manifest_test.rb
run ruby -w -Itest -e 'require "assurance_import_test"; require "assurance_reconcile_test"; require "assurance_run_integrity_test"; require "assurance_sync_test"'
run ruby -w test/assurance_test.rb
run ruby -w test/assurance_contract_test.rb
run lake build --wfail Rails.PolicyTranslation
run lake build --wfail Rails.PolicyCertificate
run lake build --wfail Rails.CandidateExchange
run lake build --wfail Rails.PolicyComposition
run lake build --wfail Rails.ExternalVerification
run lake build --wfail Rails.SoundnessGap178
run lake build --wfail Rails.SharedMisconception
run lake build --wfail Rails.VerticalSliceBilling
run lake build --wfail Rails.CrubyYarvSemantics
run lake build --wfail Rails.SqlThreeValuedLogic
run ruby -w test/policy_expression_test.rb
run ruby -w test/policy_expression_typing_test.rb
run ruby -w test/policy_expression_translation_validation_test.rb
run ruby -w test/policy_expression_backends_test.rb
run ruby -w test/policy_certificate_test.rb
run ruby -w test/candidate_exchange_test.rb
run ruby -w test/policy_composition_test.rb
run ruby -w test/external_verification_test.rb
run ruby -w test/gap_178_test.rb
ruby -w test/gap_5_ci_test.rb
ruby -w test/gap_45_diff_perf_test.rb
ruby -w test/gap_50_release_gate_test.rb
ruby -w test/gap_211_pbt_test.rb
ruby -w test/gap_212_distribution_test.rb
ruby -w test/gap_125_ruby_coverage_test.rb
ruby -w test/gap_198_rule_completeness_test.rb
ruby -w test/gap_199_defect_taxonomy_test.rb
ruby -w test/gap_200_sideeffect_equiv_test.rb
ruby -w test/gap_29_spec_governance_test.rb
ruby -w test/gap_37_model_check_soundness_test.rb
ruby -w test/gap_191_native_identity_test.rb
ruby -w test/gap_43_five_arm_study_test.rb
ruby -w test/gap_47_oss_benchmark_test.rb
run ruby -w test/gap_47_real_oss_dataset_test.rb
run ruby -w test/gap_47_independent_audit_test.rb
ruby -w test/gap_10_bidir_bounds_test.rb
run ruby -w test/evd18_runner_and_consistency_test.rb
run ruby -w test/evd18_ci_and_bridge_test.rb
run ruby -w test/evd18_migration_ledger_release_test.rb
run ruby -w test/ruby_mission_audit_test.rb
run ruby -w test/ruby_vertical_slice_test.rb
run ruby -w test/cruby_yarv_semantics_test.rb
run ruby -w test/gem_closure_classifier_test.rb
run ruby -w test/sql_three_valued_logic_test.rb
run ruby -w test/cloudflare_pg_and_llvm_evidence_test.rb
run ruby -w test/lobsters_defect_12_repro_test.rb
run ruby -w test/generic_counterexample_engine_test.rb
run ruby -w test/generic_regression_generator_test.rb
run ruby -w test/rubygems_defect_07_repro_test.rb
run ruby -w test/gap_47_leak_free_input_test.rb
run ruby -w test/phase1_corpus_repro_test.rb
run ruby -w test/generic_semantic_analyzer_test.rb
run ruby -w test/verification_pipeline_test.rb
run ruby -w test/gap_47_leak_free_evaluator_test.rb
run ruby -w test/gem_boundary_verifier_test.rb
run ruby -w test/holdout_auto_discovery_repro_test.rb
run ruby -w test/gap_47_controls_100_benchmark_test.rb
run ruby -w test/gap_47_controls_600_benchmark_test.rb
run ruby -w test/gap_47_leak_free_ai_run_test.rb
run ruby -w test/rspec_expectation_extractor_test.rb
run ruby -w test/rspec_reachability_evidence_test.rb
run ruby -w test/rspec_g0_observation_matrix_test.rb
run ruby -w test/rspec_evidence_integrity_test.rb
run ruby tools/verify_rspec_expectation_evidence.rb --evidence rails_formal/evidence/work1_rspec_expectation_ir.json
run ruby -w test/spec_candidate_generator_test.rb
run ruby -w test/lean_test_subsumption_test.rb
run ruby -w test/underspecified_semantics_extractor_test.rb
run ruby -w test/impl_spec_correspondence_test.rb
run ruby -w test/spec_answerability_gate_test.rb
run ruby -w test/spec_workflow_cli_test.rb
run ruby -w test/g1_discount_end_to_end_test.rb
run ruby -w test/g2_ordered_domain_acceptance_matrix_test.rb
run ruby -w test/refinement_contract_positive_test.rb
run ruby -w test/understanding_debt_eval_test.rb
run ruby -w test/rspec_minitest_extended_extractor_test.rb
run ruby -w test/unseen_rails_app_eval_test.rb
run ruby -w test/work8_real_ai_eval_test.rb
run ruby tools/evd18_consistency.rb fixed-negatives
run ruby tools/gap_178.rb verify
run ruby -w test/shared_misconception_test.rb
run ruby -w test/axon05_test.rb
run ruby tools/axon05.rb compare --raw test/fixtures/axon05/neutral_method_comparison/raw.json \
  --json-out "$tmp_root/axon05-comparison.json" --markdown-out "$tmp_root/axon05-comparison.md"
run ruby tools/axon05.rb economics --input test/fixtures/axon05/neutral_cost_benefit/raw.json \
  --output "$tmp_root/axon05-economics.json" --markdown "$tmp_root/axon05-economics.md"
run ruby -w test/policy_expression_synthesizer_test.rb
run ruby -w test/policy_synthesis_comparison_test.rb
run ruby -w -Itest -e 'require "policy_witness_concretizer_test"; require "policy_intervention_observations_test"; require "policy_observation_integrity_test"; require "policy_intervention_test"; require "policy_intervention_tools_test"'
run ruby -w test/synthesis_closed_loop_test.rb
run ruby -w test/verification_portfolio_test.rb
run ruby -w test/pbt_strengthened_test.rb
run ruby -w test/pbt_exception_swap_test.rb
run ruby -w test/stateful_harness_test.rb
run ruby -w test/counterexample_shrinking_rf37_w1_test.rb
run ruby -w test/counterexample_verification_rf37_w2_test.rb
run ruby -w test/counterexample_regression_rf37_w3_test.rb
run ruby -w test/rf38_mutation_w1_test.rb
run ruby -w test/rf38_mutation_w2_test.rb
run ruby -w test/rf38_mutation_w3_test.rb
run ruby -w test/spec_views_test.rb
run ruby -w test/semantic_diff_test.rb
run ruby -w test/rf40_semantic_diff_w2_test.rb
run ruby -w test/rf40_semantic_diff_w3_test.rb
run ruby -w test/evidence_audit_test.rb
run ruby -w test/dependency_registry_test.rb
run ruby -w test/native_evidence_reexecution_test.rb
run ruby -w test/domain_synthesis_test.rb
run ruby -w test/updr_preservation_test.rb
run ruby scripts/check_updr_mutation.rb
run ruby -w test/updr_veil_test.rb
run ruby -w test/proof_carrying_test.rb
run ruby -w test/ci_invalidation_test.rb
run ruby -w test/incremental_measurement_test.rb
run ruby -w test/agent_red_team_test.rb
run ruby scripts/check_ci_invalidation.rb --base HEAD --head HEAD \
  --output "$tmp_root/ci-invalidation.json" --markdown "$tmp_root/ci-invalidation.md"
run ruby scripts/measure_incremental.rb --properties 8 --work-kb 1024 \
  --output "$tmp_root/incremental-measurement.json" --markdown "$tmp_root/incremental-measurement.md"
run ruby -w test/evaluation_and_architecture_test.rb
run ruby -w test/proof_composition_test.rb
run ruby -w test/fixtures/pbt/generated_leave_balance_test.rb
run ruby -w test/fixtures/pbt/generated_leave_authorization_test.rb
run ruby -w test/fixtures/pbt/generated_edge_domain_test.rb
run ruby tools/verification_portfolio.rb pbt --contract test/fixtures/pbt/leave_balance_contract.json \
  --output "$tmp_root/generated_leave_balance_test.rb"
target_begin "committed PBT balance harness matches generator output"
diff -u test/fixtures/pbt/generated_leave_balance_test.rb "$tmp_root/generated_leave_balance_test.rb"
target_ok
run ruby tools/verification_portfolio.rb pbt --contract test/fixtures/pbt/leave_authorization_contract.json \
  --output "$tmp_root/generated_leave_authorization_test.rb"
target_begin "committed PBT authorization harness matches generator output"
diff -u test/fixtures/pbt/generated_leave_authorization_test.rb "$tmp_root/generated_leave_authorization_test.rb"
run ruby tools/verification_portfolio.rb pbt --contract test/fixtures/pbt/edge_domain_contract.json --output "$tmp_root/generated_edge_domain_test.rb"
diff -u test/fixtures/pbt/generated_edge_domain_test.rb "$tmp_root/generated_edge_domain_test.rb"
target_ok
run ruby tools/assurance.rb check --json "$tmp_root/assurance.json" --markdown "$tmp_root/assurance.md"
run ruby tools/verification_portfolio.rb plan --input rails_formal/assurance/verification_plan.json \
  --output "$tmp_root/verification-plan.json"
run ruby tools/spec_views.rb map --output "$tmp_root/spec-map.json" --markdown "$tmp_root/spec-map.md"
run ruby tools/spec_views.rb graph --output "$tmp_root/evidence-graph.json" --mermaid "$tmp_root/evidence-graph.mmd"
run ruby tools/architecture.rb report --output "$tmp_root/architecture.json"
run ruby tools/architecture.rb bidirectional --output "$tmp_root/bidirectional.json"
run ruby tools/check_refinement_contract.rb
run ruby tools/check_counterexample_fixtures.rb
run ruby tools/defect_registry.rb verify --root "$repo_root"
run ruby -w test/defect_registry_test.rb
run ruby -w test/business_rule_inventory_test.rb
run ruby -w test/extraction_candidates_test.rb
run ruby -w test/extraction_equivalence_test.rb
run ruby -w test/extraction_effectiveness_test.rb
rails_gemfile="$repo_root/rails_example/Gemfile"
run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE="$rails_gemfile" bundle check
run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE="$rails_gemfile" bundle exec ruby tools/priority_defects.rb verify --root "$repo_root" --execute
run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE="$rails_gemfile" bundle exec ruby -w test/priority_defect_features_test.rb
run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE="$rails_gemfile" bundle exec ruby -w test/priority_defects_catalog_test.rb
run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE="$rails_gemfile" bundle exec ruby tools/defect_regression.rb verify --root "$repo_root" --execute --timeout 120
run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE="$rails_gemfile" bundle exec ruby -w test/defect_regression_test.rb
run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE="$rails_gemfile" bundle exec ruby tools/defect_evaluation.rb verify --root "$repo_root" --execute --timeout 120
run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE="$rails_gemfile" bundle exec ruby -w test/defect_evaluation_test.rb
run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE="$rails_gemfile" bundle exec ruby -w rails_example/test/active_record_authorization_test.rb
run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE="$rails_gemfile" bundle exec ruby -w rails_example/test/leave_effects_test.rb

quint_bin="${QUINT_BIN:-quint}"
if command -v "$quint_bin" >/dev/null 2>&1; then
  quint_bin_path="$(command -v "$quint_bin")"
  export QUINT_BIN="$quint_bin_path"
  export QUINT_HOME="${QUINT_HOME:-$tmp_root/quint-home}"
  if ! quint veil status >/dev/null 2>&1; then
    if [[ -d "${HOME:-}/.quint/veil" ]]; then
      mkdir -p "$QUINT_HOME"
      cp -R "${HOME}/.quint/veil" "$QUINT_HOME/"
    fi
    if ! quint veil status >/dev/null 2>&1; then
      run quint veil install
    fi
  fi
  run lake env lean --run test/validate_osem_registration_observations.lean \
    external_evaluations/osem_registration_possible/actual_observations.json
  osem_model="$tmp_root/osem-registration-observations.qnt"
  run "$python_bin" external_evaluations/osem_registration_possible/generate_quint_probe.py \
    external_evaluations/osem_registration_possible/actual_observations.json "$osem_model"
  run cmp external_evaluations/osem_registration_possible/registration_possible_observations.qnt "$osem_model"
  run quint typecheck "$osem_model"
  run quint test --backend=typescript --max-samples=1 --seed=0x0 "$osem_model"
  run lake env lean external_evaluations/osem_registration_possible/RegistrationPossible.lean
  run ruby -w test/rspec_to_quint_test.rb
  scenario_dir="$tmp_root/quint"
  mkdir -p "$scenario_dir"
  run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" bash tools/verify_rspec_quint.sh rails_example/spec/leave_approval_spec.rb \
    "two requests compete for the remaining balance" "$scenario_dir/competing"
  run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" bash tools/verify_rspec_quint.sh rails_example/spec/leave_approval_spec.rb \
    "approval retry is idempotent" "$scenario_dir/retry"
  run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" bash tools/verify_rspec_quint.sh rails_example/spec/leave_approval_spec.rb \
    "refines a long mixed operation sequence" "$scenario_dir/long-mixed-sequence"
  run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" bash tools/verify_rspec_quint.sh rails_example/spec/rails_leave_approval_spec.rb \
    "creates an idempotent request without duplicating its database row" "$scenario_dir/create-retry"
  run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" bash tools/verify_rspec_quint.sh rails_example/spec/rails_leave_approval_spec.rb \
    "forbids a same-department member from approving a leave request" "$scenario_dir/unauthorized"
  run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" bash tools/verify_rspec_quint.sh rails_example/spec/rails_leave_approval_spec.rb \
    "rejects an over-balance request without creating a row" "$scenario_dir/create-reject"
  run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" bash tools/verify_rspec_quint.sh rails_example/spec/rails_leave_approval_spec.rb \
    "creates once, approves once, and replays without consuming again" "$scenario_dir/leave"
  run quint typecheck rails_example/quint/rails_core.qnt
  run quint typecheck rails_example/quint/updr_strengthening.qnt
  run ruby tools/rails_formal.rb synthesize --root "$repo_root" \
    --model rails_example/quint/updr_strengthening.qnt --property mutually_exclusive \
    --main updr_strengthening --timeout 900 --require-strengthening \
    --output "$tmp_root/updr-strengthening.json"
  run quint verify rails_example/quint/rails_core.qnt --backend=veil \
    --invariants within_balance approvals_match_usage transactions_closed approved_has_request_row
  run quint verify rails_example/quint/rails_core.qnt --backend=veil \
    --proofs=rails_example/quint/rails_core_proofs.lean \
    --invariants within_balance approvals_match_usage transactions_closed approved_has_request_row
  run quint run --backend=typescript --seed=0x0 --max-steps=30 --max-samples=1000 \
    rails_example/quint/rails_core.qnt
  run_quint_counterexample() {
    local scenario_dir="$1" invariant="$2" trace_name="$3" total="$4"
    local trace="$scenario_dir/$trace_name.itf.json" output="$scenario_dir/$trace_name.log"
    if quint run --backend=typescript --seed=0x0 --max-steps=5 --max-samples=1000 \
      --invariant "$invariant" --out-itf="$trace" \
      "$scenario_dir/leave_approval.qnt" > "$output" 2>&1; then
      printf 'Expected Quint counterexample for invariant: %s\n' "$invariant" >&2
      return 1
    fi
    grep -q 'Invariant violated' "$output"
    test -s "$trace"
    run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" ruby tools/replay_quint_trace.rb --trace "$trace" --total "$total"
  }
  run_quint_counterexample "$scenario_dir/leave" 'used == 0' counterexample 4
  run_quint_counterexample "$scenario_dir/unauthorized" 'lastStatus != 403' unauthorized 4
  run_quint_counterexample "$scenario_dir/create-reject" 'lastStatus != 422' rejected-create 1
  run ruby tools/verify_rails_effects.rb rails_example/spec/rails_leave_approval_spec.rb
else
  printf 'Quint executable not found: %s\n' "$quint_bin" >&2
  record_target "Quint executable present" failed
  exit 1
fi

if [[ "${VERIFY_RAILS_DB:-1}" == "1" ]]; then
  if ! env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE=rails_example/Gemfile bundle check >/dev/null; then
    printf 'Rails bundle missing. Run BUNDLE_GEMFILE=rails_example/Gemfile bundle install.\n' >&2
    exit 1
  fi
  (cd rails_example && run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE=Gemfile bundle exec rspec \
    --require ./spec/rails_helper.rb spec/leave_approval_spec.rb spec/rails_leave_approval_spec.rb)
  rollback_trace="$tmp_root/rails-rollback-trace.json"
  (cd rails_example && run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE=Gemfile RAILS_ROLLBACK_TRACE_PATH="$rollback_trace" \
    bundle exec ruby test/active_record_request_test.rb)
  run lake env lean --run test/rails_rollback_trace_check.lean "$rollback_trace"
  record_target "Rails/ActiveRecord database replay and rollback trace" passed
else
  printf 'VERIFY_RAILS_DB=0: skipping Rails/ActiveRecord database tests by explicit request.\n'
fi

run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" BUNDLE_GEMFILE="$rails_gemfile" bundle exec ruby rails_example/test/action_pack_test.rb

formal_output="$tmp_root/rails-formal"
run env -u BUNDLE_FORCE_RUBY_PLATFORM PATH="$rails_app_path" RAILS_FORMAL_FORCE=1 ./scripts/run_rails_formal.sh "$formal_output"
run ruby -rjson -e 'manifest = JSON.parse(File.read(ARGV.fetch(0))); abort "Rails Formal run manifest is not passed" unless manifest.fetch("status") == "passed"; puts "Rails Formal run manifest passed (#{manifest.fetch(%q[artifacts]).length} artifacts)."' \
  "$formal_output/run_manifest.json"

run ./scripts/build_ruby_lean_bridge.sh
run lake build RubyCore.Booted
osem_proof_log="$tmp_root/osem-rubycore-proof.log"
run lake env lean -DwarningAsError=true external_evaluations/osem_registration_possible/RubyCoreSemantics.lean > "$osem_proof_log"
run "$python_bin" tools/check_osem_rubycore_axioms.py "$osem_proof_log"
osem_wc_log="$tmp_root/osem-word-count-proof.log"
run lake env lean -DwarningAsError=true external_evaluations/osem_event_methods/AbstractWordCount.lean > "$osem_wc_log"
target_begin "OSEM AbstractWordCount proof has a zero-axiom closure"
grep -Fxq "'OsemEventMethods.extracted_abstract_word_count_matches_projection' does not depend on any axioms" "$osem_wc_log"
target_ok
run "$python_bin" -c '
import json, pathlib
root = pathlib.Path("external_evaluations/osem_event_methods")
inputs = json.loads((root / "word_count_inputs.json").read_text(encoding="utf-8"))
obs = json.loads((root / "word_count_observations.json").read_text(encoding="utf-8"))
cov = json.loads((root / "frontend_coverage.json").read_text(encoding="utf-8"))
assert len(inputs) == 511 and len(obs) == 511
assert all(row.get("input") == val and isinstance(row.get("actual"), int) and row["actual"] >= 0 for row, val in zip(obs, inputs))
assert cov["schema_version"] == 1 and cov["repository"]["revision"] == "88e51877fd10fe6c5c6818ecfaac07b315ec88de"
assert cov["summary"] == {"method_count": 29, "accepted": 29, "rejected": 0}
assert len(cov["methods"]) == 29 and all(m["frontend_status"] == "accepted" for m in cov["methods"])
assert "RubyCore.Expr.def\x27" in (root / "abstract_word_count.rubycore.term").read_text(encoding="utf-8")
method_count = len(cov["methods"])
print(f"Validated {len(obs)} OSEM abstract_word_count observations and {method_count}/29 frontend methods.")
'
run env RUBY="$ruby4_bin" ./vendor/ruby-lean/bin/ruby-lean --json --compare vendor/ruby-lean/difftest/corpus/regressions/string-split-leading-vertical-tab.rb >/dev/null
run env RUBY_BIN="$ruby4_bin" ./test/rubycore_dynamic_bridge_test.sh
run env RUBY_BIN="$ruby4_bin" ruby -w test/ruby_lean_bridge_differential_test.rb
run ./test/audit_proofs_test.sh
run ./scripts/audit_proofs.sh

# Fail closed: these gates must not pass by being skipped.
if [[ -z "$vendored_ruby_bin" ]] || ! command -v uv >/dev/null 2>&1; then
  printf 'FAIL: vendored ruby-lean desugar/difftest gates need ruby@4.0.5 (mise) and uv.\n' >&2
  record_target "vendored ruby-lean desugar/difftest prerequisites" failed
  exit 1
fi
vendored_path="$(dirname "$vendored_ruby_bin"):$PATH"
run env PATH="$vendored_path" make -C vendor/ruby-lean desugar-unit
(
  cd "$repo_root/vendor/ruby-lean/difftest"
  run env PATH="$vendored_path" DIFFTEST_NO_SKIPS=1 uv run pytest -q
  run env PATH="$vendored_path" uv run difftest replay corpus/tier3 --sut lean --out "$tmp_root/difftest-tier3"
)

conversion_smoke_json="$tmp_root/conversion-report.json"
target_begin "3-level conversion range smoke report"
env RUBY_BIN="$ruby4_bin" ./scripts/conversion_report.sh --auto-rbs --summary-only --by-root --redact-root-labels --diagnostic-families --json \
  import_examples/paid_leave.rb test/fixtures/level2_effects.rb Examples/rubycore_level3.rb > "$conversion_smoke_json"
"$python_bin" -c '
import json, sys
report = json.load(open(sys.argv[1], encoding="utf-8"))
assert report["privacy_mode"] == "summary_only"
assert "files" not in report
assert [r["root"] for r in report["by_root"]] == ["root-001", "root-002", "root-003"]
assert report["summary"]["routing"] == {
    "level1": 1,
    "level2": 1,
    "level3": 1,
    "rejected": 0,
    "convertible_total": 3,
    "convertible_percent": 100.0,
}
print("Validated 3-level conversion range smoke report (3/3 routed across L1/L2/L3).")
' "$conversion_smoke_json"
target_ok

run ./scripts/check_publish_safety.sh --revision HEAD
record_target "verify_all-complete" passed
printf '\nAll local verification gates executed; writing the manifest.\n'
