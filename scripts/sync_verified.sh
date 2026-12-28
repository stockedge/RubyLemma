#!/usr/bin/env bash
# Regenerates the Ruby modules under rails_example/app/verified/ (or the directory given as $1)
# from every Examples/*.lean. `Examples/PaidLeave.lean` becomes Ruby module `PaidLeave` in
# `paid_leave.rb`, so adding an example needs no edit here.
set -euo pipefail

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
ROOT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"

if ! command -v ruby >/dev/null 2>&1; then
  echo "ERROR: ruby not found on PATH; generated code needs Ruby >= 3.2 (see .ruby-version)." >&2
  exit 1
fi
# The generated files use Data.define and `case ... in`; an older ruby would only fail later with a
# syntax error from `ruby -wc` that does not mention the version.
if ! ruby -e 'exit(Gem::Version.new(RUBY_VERSION) >= Gem::Version.new("3.2") ? 0 : 1)'; then
  echo "ERROR: Ruby >= 3.2 is required, found $(ruby -e 'print RUBY_VERSION') at $(command -v ruby)." >&2
  exit 1
fi

if [[ $# -ge 1 ]]; then
  mkdir -p -- "$1"
  OUT_DIR="$(cd -- "$1" && pwd)"
else
  OUT_DIR="$ROOT_DIR/rails_example/app/verified"
  mkdir -p -- "$OUT_DIR"
fi

cd -- "$ROOT_DIR"

# CamelCase -> snake_case, keeping acronym runs together (HTTPServer -> http_server).
to_snake_case() {
  sed -E 's/([A-Z]+)([A-Z][a-z])/\1_\2/g; s/([a-z0-9])([A-Z])/\1_\2/g' <<<"$1" | tr '[:upper:]' '[:lower:]'
}

example_names=()
for src in Examples/*.lean; do
  [[ -e "$src" ]] || { echo "ERROR: no Examples/*.lean found under $ROOT_DIR" >&2; exit 1; }
  name="$(basename -- "$src" .lean)"
  if [[ ! "$name" =~ ^[A-Z][A-Za-z0-9]*$ ]]; then
    echo "ERROR: $src: file name must be a valid Ruby constant (UpperCamelCase, alphanumeric)." >&2
    exit 1
  fi
  # `lake build Examples` only compiles what Examples.lean imports.
  if ! grep -qxE "import Examples\.$name" Examples.lean; then
    echo "ERROR: Examples.lean does not contain 'import Examples.$name'." >&2
    exit 1
  fi
  example_names+=("$name")
done

lake build LeanRuby Examples lean_ruby

# Generate into a staging directory so that a failure part-way never leaves a half-updated OUT_DIR.
STAGING_DIR="$(mktemp -d)"
trap 'rm -rf -- "$STAGING_DIR"' EXIT

lake exe lean_ruby emit-runtime --out "$STAGING_DIR/lean_runtime.rb"
generated_files=("lean_runtime.rb")
for name in "${example_names[@]}"; do
  out_file="$(to_snake_case "$name").rb"
  # Two example names can snake_case to one file (HTTPServer/HttpServer), and `LeanRuntime` would
  # overwrite the emitted runtime; refuse rather than let the later one silently win.
  for already_generated in "${generated_files[@]}"; do
    if [[ "$already_generated" == "$out_file" ]]; then
      echo "ERROR: Examples.$name would be written to $out_file, which is already generated." >&2
      exit 1
    fi
  done
  lake exe lean_ruby transpile --module "Examples.$name" --ruby-module "$name" --out "$STAGING_DIR/$out_file"
  generated_files+=("$out_file")
done

for f in "$STAGING_DIR"/*.rb; do
  out="$(ruby -wc "$f" 2>&1)"
  if [[ "$out" != "Syntax OK" ]]; then
    echo "Ruby syntax/warning issue in $(basename -- "$f"):" >&2
    echo "$out" >&2
    exit 1
  fi
done

mv -f -- "$STAGING_DIR"/*.rb "$OUT_DIR"/

# Not fatal here: a stale file is reported by the CI drift check (diff -ru).
for existing in "$OUT_DIR"/*.rb; do
  [[ " ${generated_files[*]} " == *" $(basename -- "$existing") "* ]] ||
    echo "WARNING: $existing was not generated from any Examples/*.lean; delete it if the example was removed." >&2
done

echo "Synced verified Ruby modules to $OUT_DIR (all syntax OK, 0 warnings)."
