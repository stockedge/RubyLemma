#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
osem_root="${OSEM_ROOT:-/private/tmp/rails-formal-eval-osem-full}"
expected_revision="88e51877fd10fe6c5c6818ecfaac07b315ec88de"
output_dir="${OSEM_EVAL_OUTPUT:-${TMPDIR:-/tmp}/osem-registration-possible}"

if [[ ! -d "$osem_root/.git" ]]; then
  printf 'OSEM checkout missing: %s\n' "$osem_root" >&2
  printf 'Set OSEM_ROOT to a checkout of openSUSE/osem at %s.\n' "$expected_revision" >&2
  exit 2
fi
actual_revision="$(git -C "$osem_root" rev-parse HEAD)"
if [[ "$actual_revision" != "$expected_revision" ]]; then
  printf 'OSEM revision mismatch: expected %s, got %s\n' "$expected_revision" "$actual_revision" >&2
  exit 2
fi

mkdir -p "$output_dir"
actual_json="$output_dir/actual.json"
quint_model="$output_dir/observations.qnt"
event_source="$output_dir/osem-event.rb"
rubycore_probe="$output_dir/rubycore-probe.rb"
rubycore_method="$output_dir/rubycore-method.rb"
rubycore_method_term="$output_dir/rubycore-method.lean-term"
ruby_bin="${RUBY_BIN:-ruby}"

git -C "$osem_root" show "$expected_revision:app/models/event.rb" > "$event_source"
cmp "$event_source" "$osem_root/app/models/event.rb"
(cd "$osem_root" && bundle exec rails runner -e test \
  "$repo_root/external_evaluations/osem_registration_possible/probe_event_method.rb") > "$actual_json"
"$ruby_bin" "$repo_root/external_evaluations/osem_registration_possible/run_rubycore_probe.rb" \
  "$event_source" "$actual_json" "$rubycore_probe" "$rubycore_method"
"$repo_root/vendor/ruby-lean/bin/ruby-lean" --lean-term "$rubycore_method" > "$rubycore_method_term"
if ! cmp -s "$repo_root/external_evaluations/osem_registration_possible/registration_method.rubycore.term" \
  "$rubycore_method_term"; then
  printf 'OSEM extracted method RubyCore AST changed; update and prove the projection before evaluating.\n' >&2
  diff -u "$repo_root/external_evaluations/osem_registration_possible/registration_method.rubycore.term" \
    "$rubycore_method_term" >&2 || true
  exit 2
fi
RUBY="$ruby_bin" python3 "$repo_root/external_evaluations/osem_registration_possible/verify_rubycore_probe.py" \
  "$repo_root/vendor/ruby-lean/bin/ruby-lean" "$rubycore_probe" "$actual_json"
python3 "$repo_root/external_evaluations/osem_registration_possible/generate_quint_probe.py" \
  "$actual_json" "$quint_model"
(cd "$repo_root" && lake env lean --run test/validate_osem_registration_observations.lean "$actual_json")
quint typecheck "$quint_model"
quint test --backend=typescript --max-samples=1 --seed=0x0 "$quint_model"
(cd "$repo_root" && lake env lean external_evaluations/osem_registration_possible/RegistrationPossible.lean)
printf 'OSEM scoped Rails/RubyCore/Quint/Lean check passed at %s; artifacts: %s\n' "$expected_revision" "$output_dir"
