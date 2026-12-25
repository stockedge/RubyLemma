#!/usr/bin/env bash
# Regenerates ImportedExamples/<Name>.lean from import_examples/<name>.rb + <name>.rbs with
# `lean_ruby import-ruby`. The hand-written proofs next to them (ImportedExamples/*Proofs.lean) are
# never touched; `lake build ImportedExamples` then re-checks them against the new Lean.
set -euo pipefail

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
ROOT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$ROOT_DIR"

OUT_DIR="${1:-ImportedExamples}"
mkdir -p -- "$OUT_DIR"

lake build lean_ruby

# snake_case file name -> UpperCamelCase module file name (paid_leave -> PaidLeave).
to_camel_case() {
  awk -F_ '{ for (i = 1; i <= NF; i++) printf "%s%s", toupper(substr($i, 1, 1)), substr($i, 2); printf "\n" }' <<<"$1"
}

shopt -s nullglob
sources=(import_examples/*.rb)
if [[ ${#sources[@]} -eq 0 ]]; then
  echo "ERROR: no import_examples/*.rb found under $ROOT_DIR" >&2
  exit 1
fi
for source in "${sources[@]}"; do
  name="$(basename -- "$source" .rb)"
  # A class imports only the methods listed (one per line) in import_examples/<name>.methods.
  extra_args=()
  if [[ -f "import_examples/$name.methods" ]]; then
    extra_args=(--methods "$(paste -sd, "import_examples/$name.methods")")
  fi
  lake exe lean_ruby import-ruby --source "$source" --rbs "import_examples/$name.rbs" \
    ${extra_args[@]+"${extra_args[@]}"} --out "$OUT_DIR/$(to_camel_case "$name").lean"
done
# A program is a directory of Ruby files that call each other: <dir>/*.rb, <dir>/<dir>.rbs,
# methods.txt (`Class:method` lines) and optionally namespace.txt (the namespace of shared types).
for dir in import_examples/*/; do
  [[ -d "$dir" ]] || continue
  name="$(basename -- "$dir")"
  args=(--rbs "$dir/$name.rbs")
  for src in "$dir"*.rb; do args+=(--source "$src"); done
  for klass in $(cut -d: -f1 "$dir/methods.txt" | sort -u); do
    args+=(--methods "$klass:$(grep "^$klass:" "$dir/methods.txt" | cut -d: -f2 | paste -sd, -)")
  done
  [[ -f "$dir/namespace.txt" ]] && args+=(--namespace "$(tr -d '[:space:]' < "$dir/namespace.txt")")
  lake exe lean_ruby import-ruby "${args[@]}" --out "$OUT_DIR/$(to_camel_case "$name").lean"
done
echo "Synced ImportedExamples from import_examples/ to $OUT_DIR"