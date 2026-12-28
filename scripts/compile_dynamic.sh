#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ruby_lean_root="${RUBY_LEAN_ROOT:-$repo_root/vendor/ruby-lean}"
ruby_bin="${RUBY_BIN:-ruby}"
rubycore_bin="${RUBYCORE_BIN:-$ruby_lean_root/ruby-lean/.lake/build/bin/rubycore}"
mode="run"

usage() {
  cat <<'USAGE'
Usage: scripts/compile_dynamic.sh [--lean-term] [--fuel N] FILE.rb

Compile Ruby through ruby-lean's official Prism desugarer to RubyCore v5 JSON,
then decode or execute that program with ruby-lean's RubyCore machine.

  --lean-term  Print a Lean RubyCore.Expr term instead of executing the program.
  --fuel N     Set the execution fuel (run mode only; default is rubycore's default).

Set RUBY_LEAN_ROOT, RUBY_BIN, or RUBYCORE_BIN to select the local ruby-lean
checkout, CRuby 4.0 executable, or built rubycore executable.
USAGE
}

fuel_args=()
while (($#)); do
  case "$1" in
    --lean-term)
      mode="lean-term"
      shift
      ;;
    --fuel)
      (($# >= 2)) || { echo "--fuel needs a value" >&2; exit 2; }
      fuel_args+=(--fuel "$2")
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    --*)
      echo "unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
    *)
      if [[ -n "${source_file:-}" ]]; then
        echo "only one Ruby source file is accepted" >&2
        exit 2
      fi
      source_file="$1"
      shift
      ;;
  esac
done

if [[ -z "${source_file:-}" ]]; then
  usage >&2
  exit 2
fi
if [[ "$mode" == "lean-term" && ${#fuel_args[@]} -gt 0 ]]; then
  echo "--fuel applies only when executing the program" >&2
  exit 2
fi
if [[ ! -f "$source_file" ]]; then
  echo "Ruby source file not found: $source_file" >&2
  exit 2
fi

exporter="$ruby_lean_root/desugar/bin/export-json"
if [[ ! -f "$exporter" ]]; then
  echo "ruby-lean desugarer not found: $exporter (set RUBY_LEAN_ROOT)" >&2
  exit 2
fi
if [[ ! -x "$rubycore_bin" ]]; then
  echo "rubycore executable not found: $rubycore_bin (build ruby-lean first or set RUBYCORE_BIN)" >&2
  exit 2
fi
if ! "$ruby_bin" -e 'exit(RUBY_VERSION.split(".").first.to_i >= 4 ? 0 : 1)' 2>/dev/null; then
  echo "ruby-lean's desugarer requires CRuby 4.0 or newer (set RUBY_BIN)" >&2
  exit 2
fi

json_file="$(mktemp)"
error_file="$(mktemp)"
trap 'rm -f "$json_file" "$error_file"' EXIT
if "$ruby_bin" "$exporter" "$source_file" > "$json_file" 2> "$error_file"; then
  :
else
  exporter_status=$?
  cat "$error_file" >&2
  exit "$exporter_status"
fi

args=()
if [[ "$mode" == "lean-term" ]]; then
  args+=(--lean-term)
else
  args+=("${fuel_args[@]}")
fi

"$rubycore_bin" "${args[@]}" < "$json_file"
