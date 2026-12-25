#!/usr/bin/env python3
"""Verify the vendored RubyCore and proof-book Lean sources."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCE_ROOT = ROOT / "vendor/ruby-lean"
SOURCE_TREES = {
    "ruby-lean": SOURCE_ROOT / "ruby-lean",
    "books": SOURCE_ROOT / "books",
}
MANIFEST = ROOT / "vendor/ruby-lean/SOURCE_SNAPSHOT.json"
GENERATED_MANIFEST = ROOT / "vendor/ruby-lean/GENERATED_ARTIFACTS.json"
# Updated only when the reviewed vendored source snapshot is intentionally changed.
EXPECTED_TREE_SHA256 = "6e30c5873f2d65543c54a8d69e0ba712498f4de21cc7dad746a4ad9b5be58bfa"

# 3.R1: Pinned generation pipeline order and toolchain/generator metadata files.
REQUIRED_GENERATION_ORDER = (
    "verify_snapshot",
    "build_generator",
    "generate_booted_heap",
    "verify_booted_heap",
    "build_bridge",
    "bridge_differential",
    "axiom_audit",
)
PINNED_GENERATOR_COMMAND = "lake exe genbootedheap"
PINNED_METADATA_FILES = (
    "GenBootedHeap.lean",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
)
ALLOWED_NO_CACHE_MODES = ("disabled", "no_cache")


def generator_digest() -> str:
    """Compute a deterministic digest over the generator source and toolchain/dependency pins."""
    digest = sha256()
    ruby_lean_root = SOURCE_TREES["ruby-lean"]
    for name in sorted(PINNED_METADATA_FILES):
        path = ruby_lean_root / name
        rel = f"ruby-lean/{name}".encode()
        digest.update(len(rel).to_bytes(8, "big"))
        digest.update(rel)
        if path.is_file():
            data = path.read_bytes()
            digest.update(b"\x01")
            digest.update(len(data).to_bytes(8, "big"))
            digest.update(data)
        else:
            digest.update(b"\x00")
    return digest.hexdigest()


def extended_digest() -> str:
    """Compute an extended digest combining the Lean source tree digest with toolchain/generator pins."""
    digest = sha256()
    tree = tree_digest().encode()
    gen = generator_digest().encode()
    digest.update(b"tree:")
    digest.update(len(tree).to_bytes(8, "big"))
    digest.update(tree)
    digest.update(b"generator:")
    digest.update(len(gen).to_bytes(8, "big"))
    digest.update(gen)
    return digest.hexdigest()


def verify_generation_order(steps) -> None:
    """Verify that required generation and audit stages ran in strict order (3.R1 / 3.R4)."""
    if not isinstance(steps, (list, tuple)) or not steps:
        raise ValueError("generation order is missing or empty")
    positions = {}
    for idx, step in enumerate(steps):
        name = step.get("name") if isinstance(step, dict) else step
        if not isinstance(name, str) or not name:
            raise ValueError(f"invalid generation step entry at index {idx}: {step!r}")
        if name not in positions:
            positions[name] = idx
    last_pos = -1
    last_name = None
    for required in REQUIRED_GENERATION_ORDER:
        if required not in positions:
            raise ValueError(f"generation order is missing required step: {required}")
        pos = positions[required]
        if pos < last_pos:
            raise ValueError(
                f"generation order violated: {required} (index {pos}) occurred before {last_name} (index {last_pos})"
            )
        last_pos = pos
        last_name = required


def verify_cache_policy(cache) -> None:
    """Verify explicit cache-disabled evidence; reject restored or unknown/not_recorded cache (3.R2 / 3.R4)."""
    if not isinstance(cache, dict):
        raise ValueError("cache evidence is missing or not an object")
    mode = cache.get("mode")
    if mode not in ALLOWED_NO_CACHE_MODES:
        raise ValueError(
            f"cache mode must be explicitly disabled ({ALLOWED_NO_CACHE_MODES}), got {mode!r}"
        )
    restored = cache.get("restored")
    if restored is not False:
        raise ValueError(
            f"cache restore must be explicitly False (not True/unknown/not_recorded), got {restored!r}"
        )
    if "pre_clean_removed" in cache and cache["pre_clean_removed"] is not True:
        raise ValueError("pre-generation clean removal of caches/artifacts was not confirmed")


def _verify_audit_result(name: str, result) -> None:
    if not isinstance(result, dict):
        raise ValueError(f"{name} result is missing or not an object")
    status = result.get("status")
    if status != "passed":
        raise ValueError(f"{name} did not pass: status={status!r}")
    exit_code = result.get("exit_code")
    if exit_code != 0:
        raise ValueError(f"{name} exited non-zero: exit_code={exit_code!r}")
    skipped = result.get("skipped", 0)
    if not isinstance(skipped, int) or isinstance(skipped, bool) or skipped != 0:
        raise ValueError(f"{name} reported skipped tests (skip must be 0): skipped={skipped!r}")
    failed = result.get("failed", 0)
    if not isinstance(failed, int) or isinstance(failed, bool) or failed != 0:
        raise ValueError(f"{name} reported failures: failed={failed!r}")
    if name == "axiom_audit":
        forbidden = result.get("forbidden_axioms", [])
        if forbidden:
            raise ValueError(f"axiom_audit found forbidden axioms: {forbidden!r}")


def verify_clean_run_evidence(
    evidence: dict,
    *,
    expected_snapshot_sha256: str = EXPECTED_TREE_SHA256,
    expected_generator_version: str | None = None,
    expected_artifact_sha256: str | None = None,
) -> dict:
    """Fail-closed verification of a clean-checkout generation, build, and audit run (3.R1 / 3.R4)."""
    if not isinstance(evidence, dict):
        raise ValueError("run evidence must be a JSON object")
    if evidence.get("snapshot_sha256") != expected_snapshot_sha256:
        raise ValueError(
            f"snapshot digest mismatch in evidence: expected {expected_snapshot_sha256}, got {evidence.get('snapshot_sha256')!r}"
        )
    gen = evidence.get("generator")
    if not isinstance(gen, dict):
        raise ValueError("run evidence is missing generator metadata")
    if expected_generator_version is not None and gen.get("version") != expected_generator_version:
        raise ValueError(
            f"generator version mismatch: expected {expected_generator_version!r}, got {gen.get('version')!r}"
        )
    artifact = evidence.get("booted_heap")
    if not isinstance(artifact, dict) or artifact.get("present") is not True:
        raise ValueError("run evidence indicates BootedHeap.lean is missing")
    if expected_artifact_sha256 is not None and artifact.get("sha256") != expected_artifact_sha256:
        raise ValueError(
            f"BootedHeap.lean digest mismatch in evidence: expected {expected_artifact_sha256}, got {artifact.get('sha256')!r}"
        )
    verify_cache_policy(evidence.get("cache"))
    steps = evidence.get("steps")
    verify_generation_order(steps)
    for step in steps:
        if isinstance(step, dict):
            if step.get("status") == "skipped":
                raise ValueError(f"step {step.get('name')!r} was skipped (skip > 0 is forbidden)")
            if step.get("skipped", 0) != 0:
                raise ValueError(f"step {step.get('name')!r} reported skipped={step.get('skipped')!r}")
    overall_skipped = evidence.get("skipped", 0)
    if not isinstance(overall_skipped, int) or isinstance(overall_skipped, bool) or overall_skipped != 0:
        raise ValueError(f"overall skipped count must be 0, got {overall_skipped!r}")
    _verify_audit_result("bridge_differential", evidence.get("bridge_differential"))
    _verify_audit_result("axiom_audit", evidence.get("axiom_audit"))
    return {
        "status": "verified",
        "snapshot_sha256": evidence["snapshot_sha256"],
        "generator_version": gen.get("version"),
        "booted_heap_sha256": artifact.get("sha256"),
    }


def verify_generated_manifest(
    *,
    require_generated: bool = False,
    expected_generator_version: str | None = None,
    expected_generator_sha256: str | None = None,
    expected_command: str | None = None,
    expected_toolchain: str | None = None,
) -> str:
    """Check the pinned generator metadata, and the output when it exists.

    A clean checkout does not contain `BootedHeap.lean`; the bridge script
    generates it and checks the same manifest. When the file is present we
    verify it here too, so a stale or modified local artifact is rejected
    before `lake build` imports it. When `require_generated=True`, a missing
    artifact fails closed.
    """
    try:
        manifest = json.loads(GENERATED_MANIFEST.read_text())
    except (OSError, json.JSONDecodeError) as error:
        raise ValueError(f"generated artifact manifest is unreadable: {error}") from error
    generator = manifest.get("generator", {})
    if generator.get("source_snapshot_sha256") != EXPECTED_TREE_SHA256:
        raise ValueError("generated artifact manifest is not tied to the verified source snapshot")
    if expected_command is not None and generator.get("command") != expected_command:
        raise ValueError(
            f"generator command mismatch: expected {expected_command!r}, got {generator.get('command')!r}"
        )
    if expected_generator_version is not None:
        actual_version = generator.get("version")
        if actual_version != expected_generator_version:
            raise ValueError(
                f"generator version mismatch: expected {expected_generator_version!r}, got {actual_version!r}"
            )
    pinned_gen_sha = expected_generator_sha256 or generator.get("generator_sha256")
    if pinned_gen_sha is not None:
        actual_gen_sha = generator_digest()
        if actual_gen_sha != pinned_gen_sha:
            raise ValueError(
                f"generator/toolchain digest mismatch: expected {pinned_gen_sha}, got {actual_gen_sha}"
            )
    pinned_toolchain = expected_toolchain or generator.get("toolchain")
    if pinned_toolchain is not None:
        tc_path = SOURCE_TREES["ruby-lean"] / "lean-toolchain"
        if not tc_path.is_file():
            raise ValueError("pinned lean-toolchain file is missing")
        actual_tc = tc_path.read_text().strip()
        if actual_tc != pinned_toolchain:
            raise ValueError(
                f"lean-toolchain mismatch: expected {pinned_toolchain!r}, got {actual_tc!r}"
            )
    artifact = manifest.get("booted_heap", {})
    for key in ("path", "bytes", "sha256", "prefix"):
        if key not in artifact:
            raise ValueError(f"generated artifact manifest is missing booted_heap.{key}")
    path = SOURCE_ROOT / "ruby-lean" / artifact["path"]
    if not path.exists():
        if require_generated:
            raise ValueError("generated BootedHeap.lean is missing (fail closed)")
        return "absent (generated by scripts/build_ruby_lean_bridge.sh)"
    data = path.read_bytes()
    actual = sha256(data).hexdigest()
    if actual != artifact["sha256"]:
        raise ValueError(
            f"generated BootedHeap.lean digest mismatch: expected {artifact['sha256']}, got {actual}"
        )
    if len(data) != artifact["bytes"]:
        raise ValueError(
            f"generated BootedHeap.lean size mismatch: expected {artifact['bytes']}, got {len(data)}"
        )
    if not data.startswith(artifact["prefix"].encode()):
        raise ValueError("generated BootedHeap.lean has an unexpected header")
    return f"verified ({actual})"


def tree_digest() -> str:
    digest = sha256()
    for tree_name, source in SOURCE_TREES.items():
        paths = (
            path for path in source.rglob("*.lean")
            if path.is_file()
            and ".lake" not in path.relative_to(source).parts
            and not (
                tree_name == "ruby-lean"
                and path.relative_to(source).as_posix() == "RubyCore/Generated/BootedHeap.lean"
            )
        )
        # Match POSIX component ordering even on case-insensitive Windows.
        for path in sorted(paths, key=lambda p: p.relative_to(source).parts):
            relative = f"{tree_name}/{path.relative_to(source).as_posix()}".encode()
            contents = path.read_bytes()
            digest.update(len(relative).to_bytes(8, "big"))
            digest.update(relative)
            digest.update(len(contents).to_bytes(8, "big"))
            digest.update(contents)
    return digest.hexdigest()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Verify vendored RubyLean snapshot and generated artifacts.")
    parser.add_argument("--require-generated", action="store_true", help="Fail closed if BootedHeap.lean is absent.")
    parser.add_argument("--evidence", type=Path, default=None, help="Optional clean-run evidence JSON to verify.")
    args = parser.parse_args()

    actual = tree_digest()
    if actual != EXPECTED_TREE_SHA256:
        print(f"RubyLean source snapshot digest mismatch: {actual}", file=sys.stderr)
        raise SystemExit(1)
    try:
        manifest = json.loads(MANIFEST.read_text())
    except (OSError, json.JSONDecodeError) as error:
        print(f"RubyLean source snapshot manifest is unreadable: {error}", file=sys.stderr)
        raise SystemExit(1) from error
    if manifest.get("verified_source_tree_sha256") != actual:
        print("RubyLean source snapshot manifest digest does not match the verified tree", file=sys.stderr)
        raise SystemExit(1)
    if not manifest.get("head_commit") or not manifest.get("branch"):
        print("RubyLean source snapshot manifest is missing its source ref", file=sys.stderr)
        raise SystemExit(1)
    try:
        generated = verify_generated_manifest(require_generated=args.require_generated)
        if args.evidence is not None:
            evidence_data = json.loads(args.evidence.read_text())
            verify_clean_run_evidence(evidence_data, expected_snapshot_sha256=actual)
    except (OSError, json.JSONDecodeError, ValueError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1) from error
    print(f"RubyLean source snapshot verified: {actual}")
    print(f"RubyLean extended digest: {extended_digest()}")
    print(f"RubyLean generated BootedHeap.lean: {generated}")
