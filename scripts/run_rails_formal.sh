#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
output_dir=${1:-"$root/.rails-formal/latest"}
mkdir -p "$output_dir" "$root/.rails-formal"
export QUINT_BIN=${QUINT_BIN:-quint}
if ! command -v "$QUINT_BIN" >/dev/null 2>&1; then
  printf 'Quint executable not found: %s\n' "$QUINT_BIN" >&2
  exit 127
fi
export QUINT_BIN=$(command -v "$QUINT_BIN")
export QUINT_HOME=${QUINT_HOME:-"$root/.rails-formal/quint-home"}
if ! quint veil status >/dev/null 2>&1 && [[ ! -d "$QUINT_HOME/veil" && -d "${HOME:-}/.quint/veil" ]]; then
  mkdir -p "$QUINT_HOME"
  cp -R "${HOME}/.quint/veil" "$QUINT_HOME/"
fi
if ! quint veil status >/dev/null 2>&1; then
  printf 'Veil is not installed in QUINT_HOME=%s; run `quint veil install` first.\n' "$QUINT_HOME" >&2
  exit 1
fi
started_epoch=$(date +%s)
write_manifest() {
  exit_code=$?
  ruby "$root/tools/write_rails_formal_manifest.rb" "$output_dir" "$started_epoch" "$exit_code" || true
}
trap write_manifest EXIT

ruby "$root/tools/rails_formal.rb" extract --root "$root" --output "$output_dir/evidence.json"
ruby "$root/tools/rails_formal.rb" validate --input "$output_dir/evidence.json"
cp "$output_dir/evidence.json" "$root/.rails-formal/evidence.json"
ruby "$root/tools/rails_formal.rb" candidates --root "$root" --input "$output_dir/evidence.json" \
  --output "$output_dir/candidates.json"
ruby "$root/tools/rails_formal.rb" validate --input "$output_dir/candidates.json" --evidence "$output_dir/evidence.json"
ruby "$root/tools/rails_formal.rb" verify-scenarios --root "$root" --input "$output_dir/candidates.json" \
  --timeout 900 --output "$output_dir/candidates.json"
ruby "$root/tools/rails_formal.rb" validate --input "$output_dir/candidates.json" --evidence "$output_dir/evidence.json"

ruby "$root/tools/rails_formal.rb" synthesize --root "$root" \
  --model rails_example/quint/rails_core.qnt --property within_balance \
  --main rails_core --timeout 900 \
  --output "$output_dir/updr-rails-core.json"
ruby "$root/tools/rails_formal.rb" synthesize --root "$root" \
  --model rails_example/quint/updr_strengthening.qnt --property mutually_exclusive \
  --main updr_strengthening --timeout 900 --require-strengthening \
  --output "$output_dir/updr-strengthening-example.json"

ruby "$root/tools/rails_formal.rb" obligation --root "$root" \
  --model rails_example/quint/rails_core.qnt --property 'used <= total' \
  --candidate 'used <= total' --observation 'approvedCount == 1' \
  --precondition 'total >= 0 and requestDays > 0' \
  --enabled-action 'created and approvedCount == 0 and used + requestDays <= total' \
  --dependency-graph rails_example/formal/dependency_graph.json --timeout 900 \
  --output "$output_dir/obligation.json"
ruby "$root/tools/check_refinement_contract.rb" > "$output_dir/refinement.json"
ruby "$root/tools/rails_formal.rb" report --root "$root" --input "$output_dir/evidence.json" \
  --candidates "$output_dir/candidates.json" --updr "$output_dir/updr-rails-core.json" \
  --obligation "$output_dir/obligation.json" --refinement "$output_dir/refinement.json" \
  --output "$output_dir/report.md"
elapsed_seconds=$(( $(date +%s) - started_epoch ))
pipeline_budget=${RAILS_FORMAL_PIPELINE_BUDGET_SECONDS:-5400}
if (( elapsed_seconds > pipeline_budget )); then
  printf 'Rails Formal pipeline exceeded its %s second budget (%s seconds).\n' "$pipeline_budget" "$elapsed_seconds" >&2
  exit 124
fi
printf 'Rails Formal pipeline passed. Artifacts: %s/run_manifest.json\n' "$output_dir"
