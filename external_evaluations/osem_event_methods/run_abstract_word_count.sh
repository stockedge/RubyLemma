#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
osem_root=${OSEM_ROOT:-/private/tmp/rails-formal-eval-osem-full}
expected_revision=88e51877fd10fe6c5c6818ecfaac07b315ec88de
output_dir=${OSEM_WORD_COUNT_OUTPUT:-${TMPDIR:-/tmp}/osem-abstract-word-count}
ruby_bin=${RUBY_BIN:-ruby}

if [[ ! -d "$osem_root/.git" ]]; then
  printf 'OSEM checkout missing: %s\n' "$osem_root" >&2
  exit 2
fi
actual_revision=$(git -C "$osem_root" rev-parse HEAD)
if [[ "$actual_revision" != "$expected_revision" ]]; then
  printf 'OSEM revision mismatch: expected %s, got %s\n' "$expected_revision" "$actual_revision" >&2
  exit 2
fi

mkdir -p "$output_dir"
event_source="$output_dir/event.rb"
method_source="$output_dir/abstract_word_count.rb"
observations="$output_dir/rails-observations.json"
method_term="$output_dir/abstract_word_count.rubycore.term"
git -C "$osem_root" show "$expected_revision:app/models/event.rb" > "$event_source"
cmp "$event_source" "$osem_root/app/models/event.rb"

"$ruby_bin" "$repo_root/external_evaluations/osem_event_methods/project_abstract_word_count.rb" \
  "$event_source" "$method_source"
"$repo_root/vendor/ruby-lean/bin/ruby-lean" --lean-term "$method_source" > "$method_term"
if ! cmp -s "$repo_root/external_evaluations/osem_event_methods/abstract_word_count.rubycore.term" "$method_term"; then
  printf 'Extracted OSEM abstract_word_count AST differs from the proved projection.\n' >&2
  diff -u "$repo_root/external_evaluations/osem_event_methods/abstract_word_count.rubycore.term" "$method_term" >&2 || true
  exit 2
fi

inputs="$repo_root/external_evaluations/osem_event_methods/word_count_inputs.json"
(cd "$osem_root" && OSEM_WORD_COUNT_INPUTS="$inputs" bundle exec rails runner -e test \
  "$repo_root/external_evaluations/osem_event_methods/probe_abstract_word_count.rb") > "$observations"

RUBY_BIN="$ruby_bin" python3 "$repo_root/external_evaluations/osem_event_methods/verify_abstract_word_count.py" \
  "$repo_root/vendor/ruby-lean/bin/ruby-lean" "$method_source" "$inputs" "$observations" "$ruby_bin"
(cd "$repo_root" && lake env lean -DwarningAsError=true \
  external_evaluations/osem_event_methods/AbstractWordCount.lean)
printf 'Pinned OSEM abstract_word_count evaluation passed; artifacts: %s\n' "$output_dir"
