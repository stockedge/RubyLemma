#!/usr/bin/env bash
set -euo pipefail

spec_file=${1:?Usage: tools/verify_rspec_quint.sh SPEC_FILE}
scenario_name=${2:?Usage: tools/verify_rspec_quint.sh SPEC_FILE SCENARIO_NAME}
output_dir=${3:?Usage: tools/verify_rspec_quint.sh SPEC_FILE SCENARIO_NAME OUTPUT_DIR}
repo_root=$(cd "$(dirname "$0")/.." && pwd)
locked_ruby_version=$(awk '/^RUBY VERSION$/ { getline; sub(/^[[:space:]]*ruby /, ""); sub(/p[0-9]+$/, ""); print; exit }' \
  "$repo_root/rails_example/Gemfile.lock")
if [[ -n "${RAILS_RUBY_BIN:-}" ]]; then
  PATH="$(dirname "$RAILS_RUBY_BIN"):$PATH"
elif [[ -n "$locked_ruby_version" ]] && command -v mise >/dev/null 2>&1; then
  locked_ruby_root=$(mise where "ruby@$locked_ruby_version" 2>/dev/null || true)
  if [[ -x "$locked_ruby_root/bin/ruby" ]]; then
    PATH="$locked_ruby_root/bin:$PATH"
  fi
fi
export PATH
actual_ruby_version=$(ruby -e 'print RUBY_VERSION')
if [[ -n "$locked_ruby_version" && "$actual_ruby_version" != "$locked_ruby_version" ]]; then
  printf 'Rails bundle requires Ruby %s, but this gate selected Ruby %s. Install the locked Ruby with mise or set RAILS_RUBY_BIN.\n' \
    "$locked_ruby_version" "$actual_ruby_version" >&2
  exit 2
fi
quint_bin=${QUINT_BIN:-quint}
mkdir -p "$output_dir"

json_file="$output_dir/scenarios.json"
quint_file="$output_dir/leave_approval.qnt"
ast_file="$output_dir/leave_approval.ast.json"
lean_scenarios_file="$output_dir/lean-scenarios.json"
ruby tools/rspec_to_quint.rb --format json "$spec_file" > "$json_file"
ruby tools/rspec_to_quint.rb --scenario "$scenario_name" "$spec_file" > "$quint_file"
lake env lean --run test/scenario_ir_check.lean --input "$json_file" > "$lean_scenarios_file"
"$quint_bin" parse "$quint_file" --out "$ast_file"
lake env lean --run test/quint_ast_bridge_check.lean --input "$ast_file"
"$quint_bin" typecheck "$quint_file"
"$quint_bin" test --backend=typescript "$quint_file" --match=extractedScenario1Test
ruby tools/replay_leave_trace.rb --quint "$quint_file" --spec "$json_file" \
  --scenario "$scenario_name" --lean-effects "$lean_scenarios_file"
