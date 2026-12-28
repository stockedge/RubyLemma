#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
bridge="$repo_root/scripts/compile_dynamic.sh"
fixture="$repo_root/Examples/rubycore_level3.rb"
ruby_bin="${RUBY_BIN:-ruby}"

term_output="$("$bridge" --lean-term "$fixture")"
[[ "$term_output" == *"RubyCore.Expr.def'"* ]]
[[ "$term_output" == *"RubyCore.Expr.send"* ]]

run_output="$("$bridge" --fuel 100000 "$fixture")"
[[ "$run_output" == *'"stdout":"42\n42\n\n"'* ]]
[[ "$run_output" == *'"timed_out":false'* ]]

echo "RubyCore Level 3 bridge passed (Lean AST decode + execution)."

division_fixture="$repo_root/test/fixtures/rubycore_integer_division.rb"
division_expected="$(mktemp)"
"$ruby_bin" "$division_fixture" > "$division_expected"
division_output="$("$bridge" --fuel 100000 "$division_fixture")"
printf '%s\n' "$division_output" | python3 -c '
import json, pathlib, sys
report = json.load(sys.stdin)
assert report["timed_out"] is False
assert report["exception"] is None
assert report["stdout"] == pathlib.Path(sys.argv[1]).read_text()
' "$division_expected"
echo "RubyCore integer division and modulo matched CRuby across signed operands."

hash_splat_fixture="$repo_root/test/fixtures/rubycore_hash_splat.rb"
python3 - "$hash_splat_fixture" "$bridge" "$ruby_bin" <<'PY'
import json
import subprocess
import sys

fixture, bridge, ruby_bin = sys.argv[1:]
expected = subprocess.run([ruby_bin, fixture], check=True, capture_output=True, text=True).stdout
output = subprocess.run([bridge, "--fuel", "100000", fixture], check=True, capture_output=True, text=True)
actual = json.loads(output.stdout)
assert actual["timed_out"] is False
assert actual["exception"] is None
assert actual["stdout"] == expected
PY
echo "RubyCore hash-splat ordering, nil, and duplicate-key behavior matched CRuby."

massign_fixture="$repo_root/test/fixtures/rubycore_massign_targets.rb"
massign_expected="$(mktemp)"
"$ruby_bin" "$massign_fixture" > "$massign_expected"
massign_output="$($bridge --fuel 100000 "$massign_fixture")"
printf '%s\n' "$massign_output" | python3 -c '
import json, pathlib, sys
report = json.load(sys.stdin)
expected = pathlib.Path(sys.argv[1]).read_text()
assert report["timed_out"] is False
assert report["exception"] is None
assert report["stdout"] == expected
' "$massign_expected"
echo "RubyCore multiple-assignment target order matched CRuby."

case_match_fixture="$repo_root/test/fixtures/rubycore_case_match_guard.rb"
case_match_expected="$(mktemp)"
"$ruby_bin" "$case_match_fixture" > "$case_match_expected"
case_match_output="$("$bridge" --fuel 100000 "$case_match_fixture")"
printf '%s\n' "$case_match_output" | python3 -c '
import json, pathlib, sys
report = json.load(sys.stdin)
assert report["timed_out"] is False
assert report["exception"] is None
assert report["stdout"] == pathlib.Path(sys.argv[1]).read_text()
' "$case_match_expected"
echo "RubyCore guarded case-pattern fallthrough matched CRuby."

case_alternation_fixture="$repo_root/test/fixtures/rubycore_case_match_alternation.rb"
case_alternation_expected="$(mktemp)"
"$ruby_bin" "$case_alternation_fixture" > "$case_alternation_expected"
case_alternation_output="$("$bridge" --fuel 100000 "$case_alternation_fixture")"
printf '%s\n' "$case_alternation_output" | python3 -c '
import json, pathlib, sys
report = json.load(sys.stdin)
assert report["timed_out"] is False
assert report["exception"] is None
assert report["stdout"] == pathlib.Path(sys.argv[1]).read_text()
' "$case_alternation_expected"
echo "RubyCore pattern alternation matched CRuby."

case_pin_fixture="$repo_root/test/fixtures/rubycore_case_match_pin.rb"
case_pin_expected="$(mktemp)"
"$ruby_bin" "$case_pin_fixture" > "$case_pin_expected"
case_pin_output="$("$bridge" --fuel 100000 "$case_pin_fixture")"
printf '%s\n' "$case_pin_output" | python3 -c '
import json, pathlib, sys
report = json.load(sys.stdin)
assert report["timed_out"] is False
assert report["exception"] is None
assert report["stdout"] == pathlib.Path(sys.argv[1]).read_text()
' "$case_pin_expected"
echo "RubyCore pinned-variable equality matched CRuby."

case_unless_fixture="$repo_root/test/fixtures/rubycore_case_match_unless.rb"
case_unless_expected="$(mktemp)"
"$ruby_bin" "$case_unless_fixture" > "$case_unless_expected"
case_unless_output="$("$bridge" --fuel 100000 "$case_unless_fixture")"
printf '%s\n' "$case_unless_output" | python3 -c '
import json, pathlib, sys
report = json.load(sys.stdin)
assert report["timed_out"] is False
assert report["exception"] is None
assert report["stdout"] == pathlib.Path(sys.argv[1]).read_text()
' "$case_unless_expected"
echo "RubyCore unless pattern guard matched CRuby."

case_deconstruct_fixture="$repo_root/test/fixtures/rubycore_case_match_deconstruct.rb"
case_deconstruct_expected="$(mktemp)"
"$ruby_bin" "$case_deconstruct_fixture" > "$case_deconstruct_expected"
case_deconstruct_output="$("$bridge" --fuel 100000 "$case_deconstruct_fixture")"
printf '%s\n' "$case_deconstruct_output" | python3 -c '
import json, pathlib, sys
report = json.load(sys.stdin)
assert report["timed_out"] is False
assert report["exception"] is None
assert report["stdout"] == pathlib.Path(sys.argv[1]).read_text()
' "$case_deconstruct_expected"
echo "RubyCore array/hash deconstruction, pins, rest, and TypeError matched CRuby."

unsupported_source="$(mktemp)"
trap 'rm -f "$unsupported_source" "${multi_copy:-}" "${binary_fixture:-}" "${division_expected:-}" "${massign_expected:-}" "${case_match_expected:-}" "${case_alternation_expected:-}" "${case_pin_expected:-}" "${case_unless_expected:-}" "${case_deconstruct_expected:-}"; rm -rf "${tracked_repo:-}"' EXIT
printf '%s\n' "\`ls\`" > "$unsupported_source"
set +e
unsupported_output="$("$bridge" "$unsupported_source" 2>&1)"
unsupported_status=$?
set -e
[[ "$unsupported_status" -eq 3 ]]
[[ "$unsupported_output" == *"backtick x-string"* ]]

echo "RubyCore unsupported syntax gate passed (status 3 with source reason)."

redacted_report="$("$repo_root/scripts/rubycore_coverage.sh" --json --summary-only "$unsupported_source")"
printf '%s\n' "$redacted_report" | python3 -c '
import json, sys
report = json.load(sys.stdin)
assert report["input"] == {"file_count": 1, "root_count": 1}
assert report["coverage"]["unsupported"] == 1
assert "files" not in report
assert "roots" not in report["input"]
assert sys.argv[1] not in json.dumps(report)
assert "backtick x-string" not in json.dumps(report)
' "$unsupported_source"

redacted_text="$("$repo_root/scripts/rubycore_coverage.sh" --summary-only "$unsupported_source")"
[[ "$redacted_text" == *"unsupported=1"* ]]
[[ "$redacted_text" != *"$unsupported_source"* ]]
[[ "$redacted_text" != *"backtick x-string"* ]]
echo "RubyCore privacy-preserving summary report passed."

reason_report="$($repo_root/scripts/rubycore_coverage.sh --json --summary-only --diagnostic-families "$unsupported_source")"
printf '%s\n' "$reason_report" | python3 -c '
import json, sys
report = json.load(sys.stdin)
assert report["diagnostic_families"] == [{"family": "external-process string", "count": 1}]
assert sys.argv[1] not in json.dumps(report)
assert "backtick x-string" not in json.dumps(report)
' "$unsupported_source"
echo "RubyCore path-free diagnostic-family report passed."

coverage_output="$("$repo_root/scripts/rubycore_coverage.sh" "$fixture")"
[[ "$coverage_output" == *"1/1 (100.0%)"* ]]
[[ "$coverage_output" == *"unsupported=0 parse_or_setup_errors=0 decoder_or_engine_errors=0"* ]]

echo "RubyCore Level 3 decode coverage report passed."

json_report="$("$repo_root/scripts/rubycore_coverage.sh" --json "$fixture")"
printf '%s\n' "$json_report" | python3 -c '
import json, sys
report = json.load(sys.stdin)
assert report["level"] == 3
assert report["input"]["file_count"] == 1
assert report["coverage"]["accepted"] == 1
assert report["coverage"]["unsupported"] == 0
assert report["coverage"]["parse_or_setup_errors"] == 0
assert report["coverage"]["decoder_or_engine_errors"] == 0
assert report["files"][0]["status"] == "translated"
assert report["files"][0]["exit_code"] == 0
'

echo "RubyCore JSON conversion-range report passed."

multi_copy="$(mktemp)"
cp "$fixture" "$multi_copy"
multi_report="$("$repo_root/scripts/rubycore_coverage.sh" --json "$fixture" "$multi_copy")"
printf '%s\n' "$multi_report" | python3 -c '
import json, sys
report = json.load(sys.stdin)
assert report["input"]["file_count"] == 2
assert len(report["input"]["roots"]) == 2
assert report["coverage"]["accepted"] == 2
'

echo "RubyCore multi-root coverage report passed."

rooted_report="$("$repo_root/scripts/rubycore_coverage.sh" --json --summary-only --by-root "$fixture" "$multi_copy")"
printf '%s\n' "$rooted_report" | python3 -c '
import json, sys
report = json.load(sys.stdin)
assert report["coverage"]["accepted"] == 2
assert [entry["coverage"]["accepted"] for entry in report["by_root"]] == [1, 1]
assert report["by_root"][0]["root"]
assert report["input"] == {"file_count": 2, "root_count": 2}
assert sys.argv[1] not in json.dumps(report)
assert sys.argv[2] not in json.dumps(report)
' "$fixture" "$multi_copy"

echo "RubyCore per-root privacy-preserving coverage report passed."

binary_fixture="$(mktemp)"
printf 'value = "\\x89PNG".b.force_encoding("UTF-8")\n' > "$binary_fixture"
unsupported_export_report="$("$repo_root/scripts/rubycore_coverage.sh" --json "$binary_fixture")"
printf '%s\n' "$unsupported_export_report" | python3 -c '
import json, sys
report = json.load(sys.stdin)
assert report["coverage"]["unsupported"] == 1
assert report["coverage"]["decoder_or_engine_errors"] == 0
assert report["files"][0]["status"] == "unsupported"
'
echo "RubyCore invalid UTF-8 exporter boundary passed."

tracked_repo="$(mktemp -d)"
git -C "$tracked_repo" init -q
cp "$fixture" "$tracked_repo/tracked.rb"
printf '%s\n' "\`ls\`" > "$tracked_repo/untracked.rb"
git -C "$tracked_repo" add tracked.rb
tracked_report="$("$repo_root/scripts/rubycore_coverage.sh" --json "$tracked_repo")"
printf '%s\n' "$tracked_report" | python3 -c '
import json, sys
report = json.load(sys.stdin)
assert report["input"]["file_count"] == 1
assert report["coverage"]["accepted"] == 1
assert report["files"][0]["file"].endswith("/tracked.rb")
'
echo "RubyCore tracked-repository coverage scope passed."
