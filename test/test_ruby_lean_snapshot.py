import hashlib
import json
import pathlib
import sys
import tempfile
import unittest
from unittest.mock import patch


sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "scripts"))
import verify_ruby_lean_snapshot  # noqa: E402


class RubyLeanSnapshotTest(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        root = pathlib.Path(self.temporary.name)
        self.ruby_lean = root / "ruby-lean"
        self.books = root / "books"
        self.ruby_lean.mkdir()
        self.books.mkdir()
        self.roots = {"ruby-lean": self.ruby_lean, "books": self.books}
        self.patcher = patch.object(verify_ruby_lean_snapshot, "SOURCE_TREES", self.roots)
        self.patcher.start()

    def tearDown(self):
        self.patcher.stop()
        self.temporary.cleanup()

    def test_nested_checkout_hashes_sources_in_posix_component_order(self):
        source = self.books / ".lake" / "checkout" / "books"
        source.mkdir(parents=True)
        self.roots["books"] = source
        cache = source / ".lake"
        cache.mkdir()
        (cache / "Ignored.lean").write_bytes(b"ignored")
        expected = hashlib.sha256()
        for name in ("Z.lean", "a.lean"):
            (source / name).write_bytes(b"x")
            relative = f"books/{name}".encode()
            expected.update(len(relative).to_bytes(8, "big") + relative)
            expected.update((1).to_bytes(8, "big") + b"x")
        self.assertEqual(expected.hexdigest(), verify_ruby_lean_snapshot.tree_digest())

    def test_proof_book_add_change_and_delete_change_snapshot_digest(self):
        book = self.books / "Example.lean"
        book.write_text("theorem example : True := trivial\n")
        original = verify_ruby_lean_snapshot.tree_digest()

        book.write_text("theorem example : True := by trivial\n")
        changed = verify_ruby_lean_snapshot.tree_digest()
        self.assertNotEqual(original, changed)

        book.unlink()
        deleted = verify_ruby_lean_snapshot.tree_digest()
        self.assertNotEqual(changed, deleted)

        book.write_text("theorem added : True := trivial\n")
        added = verify_ruby_lean_snapshot.tree_digest()
        self.assertNotEqual(deleted, added)

    def test_snapshot_covers_both_runtime_and_proof_book_roots(self):
        runtime_module = self.ruby_lean / "RubyCore" / "Syntax.lean"
        book_theorem = self.books / "TypeSoundness.lean"
        runtime_module.parent.mkdir()
        runtime_module.write_text("inductive Expr where\n")
        book_theorem.write_text("theorem sound : True := trivial\n")
        both = verify_ruby_lean_snapshot.tree_digest()

        runtime_module.write_text("inductive Expr where\n  | nil\n")
        runtime_changed = verify_ruby_lean_snapshot.tree_digest()
        self.assertNotEqual(both, runtime_changed)

        runtime_module.write_text("inductive Expr where\n")
        book_theorem.write_text("theorem sound : True := by trivial\n")
        proof_changed = verify_ruby_lean_snapshot.tree_digest()
        self.assertNotEqual(both, proof_changed)

    def test_generated_booted_heap_manifest_rejects_missing_or_modified_output(self):
        data = b"/-\nGENERATED fixture\n"
        artifact = self.ruby_lean / "RubyCore" / "Generated" / "BootedHeap.lean"
        artifact.parent.mkdir(parents=True)
        manifest_path = pathlib.Path(self.temporary.name) / "GENERATED_ARTIFACTS.json"
        manifest_path.write_text(json.dumps({
            "generator": {"source_snapshot_sha256": verify_ruby_lean_snapshot.EXPECTED_TREE_SHA256},
            "booted_heap": {
                "path": "RubyCore/Generated/BootedHeap.lean",
                "bytes": len(data),
                "sha256": hashlib.sha256(data).hexdigest(),
                "prefix": "/-\n",
            },
        }))
        with patch.object(verify_ruby_lean_snapshot, "GENERATED_MANIFEST", manifest_path), \
                patch.object(verify_ruby_lean_snapshot, "SOURCE_ROOT", pathlib.Path(self.temporary.name)):
            self.assertIn("absent", verify_ruby_lean_snapshot.verify_generated_manifest())
            artifact.write_bytes(data)
            self.assertIn("verified", verify_ruby_lean_snapshot.verify_generated_manifest())
            artifact.write_bytes(data + b"tampered")
            with self.assertRaisesRegex(ValueError, "digest mismatch|size mismatch"):
                verify_ruby_lean_snapshot.verify_generated_manifest()

    def test_generated_manifest_must_be_tied_to_the_verified_tree(self):
        manifest_path = pathlib.Path(self.temporary.name) / "GENERATED_ARTIFACTS.json"
        manifest_path.write_text(json.dumps({
            "generator": {"source_snapshot_sha256": "0" * 64},
            "booted_heap": {"path": "RubyCore/Generated/BootedHeap.lean", "bytes": 0, "sha256": "0" * 64, "prefix": "/-\n"},
        }))
        with patch.object(verify_ruby_lean_snapshot, "GENERATED_MANIFEST", manifest_path):
            with self.assertRaisesRegex(ValueError, "not tied"):
                verify_ruby_lean_snapshot.verify_generated_manifest()

    def test_build_output_and_non_lean_files_are_excluded(self):
        source = self.ruby_lean / "RubyCore" / "Syntax.lean"
        source.parent.mkdir()
        source.write_text("inductive Expr where\n")
        digest = verify_ruby_lean_snapshot.tree_digest()

        cache = self.ruby_lean / ".lake" / "build" / "Generated.lean"
        cache.parent.mkdir(parents=True)
        cache.write_text("not a source input\n")
        metadata = self.books / "README.md"
        metadata.write_text("not a Lean source input\n")

        self.assertEqual(digest, verify_ruby_lean_snapshot.tree_digest())

    def test_extended_digest_pins_toolchain_dependencies_and_generator(self):
        (self.ruby_lean / "lean-toolchain").write_text("leanprover/lean4:v4.24.0\n")
        (self.ruby_lean / "lakefile.toml").write_text('name = "ruby-lean"\n')
        (self.ruby_lean / "lake-manifest.json").write_text('{"packages": []}\n')
        (self.ruby_lean / "GenBootedHeap.lean").write_text("def main : IO Unit := pure ()\n")

        base_ext = verify_ruby_lean_snapshot.extended_digest()
        base_gen = verify_ruby_lean_snapshot.generator_digest()

        (self.ruby_lean / "lean-toolchain").write_text("leanprover/lean4:v4.25.0\n")
        self.assertNotEqual(base_ext, verify_ruby_lean_snapshot.extended_digest())
        self.assertNotEqual(base_gen, verify_ruby_lean_snapshot.generator_digest())

        (self.ruby_lean / "lean-toolchain").write_text("leanprover/lean4:v4.24.0\n")
        self.assertEqual(base_ext, verify_ruby_lean_snapshot.extended_digest())

        (self.ruby_lean / "lake-manifest.json").write_text('{"packages": ["tampered"]}\n')
        self.assertNotEqual(base_ext, verify_ruby_lean_snapshot.extended_digest())

    def test_generated_manifest_pins_generator_version_toolchain_and_requires_artifact(self):
        (self.ruby_lean / "lean-toolchain").write_text("leanprover/lean4:v4.24.0\n")
        (self.ruby_lean / "GenBootedHeap.lean").write_text("def main : IO Unit := pure ()\n")
        gen_sha = verify_ruby_lean_snapshot.generator_digest()
        data = b"/-\nGENERATED fixture\n"
        artifact = self.ruby_lean / "RubyCore" / "Generated" / "BootedHeap.lean"
        artifact.parent.mkdir(parents=True)
        manifest_path = pathlib.Path(self.temporary.name) / "GENERATED_ARTIFACTS.json"
        manifest_path.write_text(json.dumps({
            "generator": {
                "command": "lake exe genbootedheap",
                "version": "1.0.0",
                "toolchain": "leanprover/lean4:v4.24.0",
                "generator_sha256": gen_sha,
                "source_snapshot_sha256": verify_ruby_lean_snapshot.EXPECTED_TREE_SHA256,
            },
            "booted_heap": {
                "path": "RubyCore/Generated/BootedHeap.lean",
                "bytes": len(data),
                "sha256": hashlib.sha256(data).hexdigest(),
                "prefix": "/-\n",
            },
        }))
        with patch.object(verify_ruby_lean_snapshot, "GENERATED_MANIFEST", manifest_path), \
                patch.object(verify_ruby_lean_snapshot, "SOURCE_ROOT", pathlib.Path(self.temporary.name)):
            # require_generated=True fails closed when artifact is missing
            with self.assertRaisesRegex(ValueError, "missing"):
                verify_ruby_lean_snapshot.verify_generated_manifest(require_generated=True)

            artifact.write_bytes(data)
            self.assertIn(
                "verified",
                verify_ruby_lean_snapshot.verify_generated_manifest(
                    require_generated=True,
                    expected_generator_version="1.0.0",
                    expected_command="lake exe genbootedheap",
                ),
            )

            # Generator version mismatch fails closed
            with self.assertRaisesRegex(ValueError, "generator version mismatch"):
                verify_ruby_lean_snapshot.verify_generated_manifest(
                    require_generated=True,
                    expected_generator_version="2.0.0",
                )

            # Toolchain tampering fails closed
            (self.ruby_lean / "lean-toolchain").write_text("leanprover/lean4:v9.9.9\n")
            with self.assertRaisesRegex(ValueError, "generator/toolchain digest mismatch|lean-toolchain mismatch"):
                verify_ruby_lean_snapshot.verify_generated_manifest(require_generated=True)

    def _valid_clean_run_evidence(self):
        return {
            "snapshot_sha256": verify_ruby_lean_snapshot.EXPECTED_TREE_SHA256,
            "generator": {"version": "1.0.0", "command": "lake exe genbootedheap"},
            "booted_heap": {"present": True, "sha256": "a" * 64},
            "cache": {"mode": "disabled", "restored": False, "pre_clean_removed": True},
            "steps": [
                {"name": step, "status": "passed", "skipped": 0}
                for step in verify_ruby_lean_snapshot.REQUIRED_GENERATION_ORDER
            ],
            "skipped": 0,
            "bridge_differential": {"status": "passed", "exit_code": 0, "failed": 0, "skipped": 0},
            "axiom_audit": {"status": "passed", "exit_code": 0, "failed": 0, "skipped": 0, "forbidden_axioms": []},
        }

    def test_clean_run_evidence_positive_and_all_3_r4_negative_cases(self):
        # Positive case
        valid = self._valid_clean_run_evidence()
        result = verify_ruby_lean_snapshot.verify_clean_run_evidence(
            valid,
            expected_generator_version="1.0.0",
            expected_artifact_sha256="a" * 64,
        )
        self.assertEqual("verified", result["status"])

        # Negative 1: snapshot digest mismatch
        bad_snap = self._valid_clean_run_evidence()
        bad_snap["snapshot_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "snapshot digest mismatch"):
            verify_ruby_lean_snapshot.verify_clean_run_evidence(bad_snap)

        # Negative 2: generator version changed
        bad_gen = self._valid_clean_run_evidence()
        bad_gen["generator"]["version"] = "0.9.0"
        with self.assertRaisesRegex(ValueError, "generator version mismatch"):
            verify_ruby_lean_snapshot.verify_clean_run_evidence(bad_gen, expected_generator_version="1.0.0")

        # Negative 3: artifact missing or altered
        missing_art = self._valid_clean_run_evidence()
        missing_art["booted_heap"]["present"] = False
        with self.assertRaisesRegex(ValueError, "BootedHeap.lean is missing"):
            verify_ruby_lean_snapshot.verify_clean_run_evidence(missing_art)

        altered_art = self._valid_clean_run_evidence()
        altered_art["booted_heap"]["sha256"] = "b" * 64
        with self.assertRaisesRegex(ValueError, "BootedHeap.lean digest mismatch"):
            verify_ruby_lean_snapshot.verify_clean_run_evidence(altered_art, expected_artifact_sha256="a" * 64)

        # Negative 4: generation order broken (build_bridge before generate_booted_heap)
        bad_order = self._valid_clean_run_evidence()
        bad_order["steps"] = [
            "verify_snapshot",
            "build_generator",
            "build_bridge",
            "generate_booted_heap",
            "verify_booted_heap",
            "bridge_differential",
            "axiom_audit",
        ]
        with self.assertRaisesRegex(ValueError, "generation order violated"):
            verify_ruby_lean_snapshot.verify_clean_run_evidence(bad_order)

        # Negative 5: cache restore present or unknown / not_recorded
        for bad_cache in (
            {"mode": "disabled", "restored": True},
            {"mode": "not_recorded", "restored": False},
            {"mode": "unknown", "restored": False},
            {"mode": "disabled", "restored": "unknown"},
            {"mode": "disabled", "restored": None},
            {"mode": "enabled", "restored": False},
        ):
            ev = self._valid_clean_run_evidence()
            ev["cache"] = bad_cache
            with self.assertRaisesRegex(ValueError, "cache"):
                verify_ruby_lean_snapshot.verify_clean_run_evidence(ev)

        # Negative 6: bridge differential or axiom audit failed
        bad_bridge = self._valid_clean_run_evidence()
        bad_bridge["bridge_differential"] = {"status": "failed", "exit_code": 1, "failed": 1, "skipped": 0}
        with self.assertRaisesRegex(ValueError, "bridge_differential"):
            verify_ruby_lean_snapshot.verify_clean_run_evidence(bad_bridge)

        bad_axiom = self._valid_clean_run_evidence()
        bad_axiom["axiom_audit"]["forbidden_axioms"] = ["sorryAx"]
        with self.assertRaisesRegex(ValueError, "forbidden axioms"):
            verify_ruby_lean_snapshot.verify_clean_run_evidence(bad_axiom)

        # Negative 7: skip > 0 (overall, step-level, or audit-level)
        skip_overall = self._valid_clean_run_evidence()
        skip_overall["skipped"] = 1
        with self.assertRaisesRegex(ValueError, "skipped"):
            verify_ruby_lean_snapshot.verify_clean_run_evidence(skip_overall)

        skip_step = self._valid_clean_run_evidence()
        skip_step["steps"][-1]["status"] = "skipped"
        with self.assertRaisesRegex(ValueError, "skipped"):
            verify_ruby_lean_snapshot.verify_clean_run_evidence(skip_step)

        skip_bridge = self._valid_clean_run_evidence()
        skip_bridge["bridge_differential"]["skipped"] = 2
        with self.assertRaisesRegex(ValueError, "skipped"):
            verify_ruby_lean_snapshot.verify_clean_run_evidence(skip_bridge)


if __name__ == "__main__":
    unittest.main()
