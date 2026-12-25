#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
vendored_ruby_lean="$repo_root/vendor/ruby-lean"
python3 "$repo_root/scripts/verify_ruby_lean_snapshot.py"
if [[ ! -f "$vendored_ruby_lean/ruby-lean/lakefile.toml" ]] ||
  ! grep -Fqx 'Fork branch: codex-features' "$vendored_ruby_lean/WORKING_COPY.md" ||
  ! grep -Fq 'a784dfa79d2d99e0ecd0d5ba6c106ce6f1dd4e5d' "$vendored_ruby_lean/WORKING_COPY.md"; then
  printf 'vendored stockedge/ruby-lean snapshot or provenance marker is missing.\n' >&2
  exit 2
fi
# `RubyCore.Generated.BootedHeap` is a build artifact. It is deliberately not
# checked in (and excluded from the vendored source digest), so a clean checkout
# must generate it before the bridge can import it. Both the generator and its
# output are pinned: a missing, truncated, or modified output fails closed.
booted_heap="$vendored_ruby_lean/ruby-lean/RubyCore/Generated/BootedHeap.lean"
generated_dir="$(mktemp -d "${TMPDIR:-/tmp}/rubylean-generated.XXXXXX")"
trap 'rm -rf "$generated_dir"' EXIT
(cd "$vendored_ruby_lean/ruby-lean" && lake build rubycore genbootedheap)
(cd "$vendored_ruby_lean/ruby-lean" && .lake/build/bin/genbootedheap > "$generated_dir/BootedHeap.lean")
python3 - "$generated_dir/BootedHeap.lean" "$booted_heap" "$vendored_ruby_lean/GENERATED_ARTIFACTS.json" <<'PY'
import hashlib
import json
import pathlib
import shutil
import sys

generated, target, manifest_path = map(pathlib.Path, sys.argv[1:])
manifest = json.loads(manifest_path.read_text())
expected = manifest["booted_heap"]["sha256"]
data = generated.read_bytes()
actual = hashlib.sha256(data).hexdigest()
if actual != expected:
    raise SystemExit(
        f"generated BootedHeap.lean digest mismatch: expected {expected}, got {actual}"
    )
if len(data) != manifest["booted_heap"]["bytes"]:
    raise SystemExit(
        f"generated BootedHeap.lean size mismatch: expected {manifest['booted_heap']['bytes']}, got {len(data)}"
    )
if not data.startswith(manifest["booted_heap"]["prefix"].encode()):
    raise SystemExit("generated BootedHeap.lean does not start with the expected generator header")
target.parent.mkdir(parents=True, exist_ok=True)
shutil.copyfile(generated, target)
print(f"Generated BootedHeap.lean ({len(data)} bytes, sha256 {actual})")
PY
(cd "$repo_root" && lake build RubyLeanBridge)
if ! smoke_output="$(cd "$repo_root" && lake env lean test/ruby_lean_bridge_smoke.lean 2>&1)"; then
  printf '%s\n' "$smoke_output" >&2
  exit 1
fi
printf '%s\n' "$smoke_output"
smoke_true_count="$(printf '%s\n' "$smoke_output" | grep -Fxc 'true' || true)"
if [[ "$smoke_true_count" -ne 12 ]]; then
  printf 'RubyCore bridge smoke test expected twelve true checks, saw %s.\n' "$smoke_true_count" >&2
  exit 1
fi
