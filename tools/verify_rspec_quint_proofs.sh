#!/usr/bin/env bash
set -euo pipefail

spec_file=${1:-rails_example/spec/rails_leave_approval_spec.rb}
scenario_name=${2:-"creates once, approves once, and replays without consuming again"}
quint_bin=${QUINT_BIN:-quint}
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
proof_qnt="$proof_dir/rails_scenario_proof.qnt"
source_qnt="$proof_dir/rails_scenario_full.qnt"
source_ast="$proof_dir/rails_scenario_full.ast.json"
proof_ast="$proof_dir/rails_scenario_proof.ast.json"
proof_lean="$proof_dir/rails_scenario_proofs.lean"

ruby tools/rspec_to_quint.rb --scenario "$scenario_name" "$spec_file" > "$source_qnt"
ruby tools/rspec_to_quint.rb --format proof-quint --scenario "$scenario_name" "$spec_file" > "$proof_qnt"
"$quint_bin" parse "$source_qnt" --out "$source_ast"
"$quint_bin" parse "$proof_qnt" --out "$proof_ast"
lake env lean --run test/quint_projection_check.lean \
  --source "$source_ast" --projection "$proof_ast"
cat > "$proof_lean" <<'LEAN'
module
public import Quint
set_option veil.smt.trust false
quint_module "./rails_scenario_proof.qnt" (main := leave_approval) (smt := true)
  (invariants := [no_self_approval, within_balance, approvals_match_usage, transactions_closed, approved_has_request_row, observation_histories_aligned])
#check_invariants
#gen_theorems
theorem no_self_approval_holds : holds% no_self_approval := by holds_by_invariants
theorem within_balance_holds : holds% within_balance := by holds_by_invariants
theorem approvals_match_usage_holds : holds% approvals_match_usage := by holds_by_invariants
theorem transactions_closed_holds : holds% transactions_closed := by holds_by_invariants
theorem approved_has_request_row_holds : holds% approved_has_request_row := by holds_by_invariants
theorem observation_histories_aligned_holds : holds% observation_histories_aligned := by holds_by_invariants
end leave_approval
LEAN
"$quint_bin" typecheck "$proof_qnt"
"$quint_bin" verify "$proof_qnt" --backend=veil --proofs="$proof_lean" \
  --invariants no_self_approval within_balance approvals_match_usage transactions_closed approved_has_request_row observation_histories_aligned
