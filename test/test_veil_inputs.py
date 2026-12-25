import hashlib
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import verify_veil_inputs as verifier


class VeilInputsTest(unittest.TestCase):
    def test_installer_embedding_and_override_are_bound_together(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            embedded = root / "dist/src/lean"
            embedded.mkdir(parents=True)
            installer = embedded.parent / "veil.js"
            source = embedded / "Quint.lean"
            installer.write_bytes(b"install")
            source.write_bytes(b"library")
            digest = hashlib.sha256()
            for path in (source, installer):
                digest.update(path.relative_to(root).as_posix().encode() + b"\0")
                digest.update(hashlib.sha256(path.read_bytes()).digest())
            with patch.multiple(verifier, QUINT=root, EMBEDDING=embedded,
                                EMBEDDING_DIGEST=digest.hexdigest()), \
                    patch.dict(verifier.os.environ, QUINT_LEAN_DIR=str(embedded)):
                verifier.verify_embedding()
                for path in (source, installer):
                    data = path.read_bytes()
                    path.write_bytes(data + b"changed")
                    with self.assertRaisesRegex(ValueError, "embedding drift"):
                        verifier.verify_embedding()
                    path.write_bytes(data)
                with patch.dict(verifier.os.environ, QUINT_LEAN_DIR=str(root)):
                    with self.assertRaisesRegex(ValueError, "QUINT_LEAN_DIR"):
                        verifier.verify_embedding()

    def test_cache_rejects_extra_lean_module(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            module = root / "Quint/nested/Other.lean"
            module.parent.mkdir(parents=True)
            module.write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "unexpected Quint modules"):
                verifier.verify_checkout(root)

    def test_corruption_rejected_before_extraction(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "elan.tar.gz").write_bytes(b"damaged")
            with patch.object(verifier.tarfile, "open") as extract:
                with self.assertRaisesRegex(ValueError, "elan digest mismatch"):
                    verifier.verify_archives(root, root)
                extract.assert_not_called()

    def test_cache_rejects_toolchain_marker_and_tree_drift(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            embedded = root / "original"
            installed = root / "installed"
            embedded.mkdir()
            installed.mkdir()
            marker = hashlib.sha256()
            for name in ["lakefile.lean", "lean-toolchain", "lake-manifest.json", "Quint.lean"]:
                marker.update(name.encode())
                marker.update(name.encode())
                for path in (embedded, installed):
                    (path / name).write_text(name)
            with patch.object(verifier, "EMBEDDING", embedded):
                (installed / "lean-toolchain").write_text("wrong version")
                with self.assertRaisesRegex(ValueError, "workspace drift: lean-toolchain"):
                    verifier.verify_checkout(installed)
                (installed / "lean-toolchain").write_text("lean-toolchain")
                (installed / ".quint-built").write_text("old")
                with self.assertRaisesRegex(ValueError, "build marker drift"):
                    verifier.verify_checkout(installed)
                (installed / ".quint-built").write_text(marker.hexdigest()[:16])
                with patch.object(verifier.subprocess, "check_output", side_effect=[verifier.REV, "wrong"]):
                    with self.assertRaisesRegex(ValueError, "unexpected Veil checkout"):
                        verifier.verify_checkout(installed)


if __name__ == "__main__":
    unittest.main()
