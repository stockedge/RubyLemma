import json
import pathlib
import re
import unittest


ROOT = pathlib.Path(__file__).resolve().parents[1]
MANIFEST_PATH = ROOT / "FORMAL_BOUNDARIES.json"

PUBLIC_SOURCE_DIRS = (
    "LeanRuby",
    "RubyLeanBridge",
    "Rails",
    "Examples",
    "ImportedExamples",
    "import_examples",
    "scripts",
    "tools",
    "rails_example",
    "test/fixtures",
)
PUBLIC_ROOT_FILES = (
    "Main.lean",
    "LeanRuby.lean",
    "RubyLeanBridge.lean",
    "Rails.lean",
    "Examples.lean",
    "ImportedExamples.lean",
    "README.md",
    "QUINT_TRANSLATION_PROOF_SCOPE.md",
    "FORMAL_BOUNDARIES.json",
)

CONFIDENTIAL_PATTERNS = (
    re.compile(r"\b" + "smart" + r"hr\b", re.IGNORECASE),
    re.compile(r"\b" + "hani" + r"ca\b", re.IGNORECASE),
)


def extract_theorem_fqns(text: str) -> set[str]:
    stack: list[list[str]] = []
    found: set[str] = set()
    for line in text.splitlines():
        if m := re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", line):
            stack.append(m.group(1).split("."))
        elif m := re.match(r"^\s*end\s+([A-Za-z0-9_.]+)", line):
            parts = m.group(1).split(".")
            if stack and stack[-1] == parts:
                stack.pop()
        elif m := re.match(r"^\s*(?:@\[[^\]]+\]\s*)*(?:private\s+|protected\s+)?theorem\s+([A-Za-z0-9_.?!']+)", line):
            prefix = ".".join(part for seg in stack for part in seg)
            name = m.group(1)
            found.add(f"{prefix}.{name}" if prefix else name)
    return found


class BoundaryManifestTest(unittest.TestCase):
    def test_manifest_paths_and_theorems_exist(self):
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        self.assertEqual(1, manifest["schema_version"])
        self.assertIn("confidentiality_policy", manifest)

        for key, relative in manifest["unified_verification_gates"].items():
            self.assertTrue((ROOT / relative).is_file(), f"missing gate {key}: {relative}")

        levels = manifest["compiler_levels"]
        self.assertEqual({"level_1", "level_2", "level_3"}, set(levels.keys()))

        for level_name, info in levels.items():
            self.assertTrue(info["supported_subset"], f"{level_name} missing supported_subset")
            self.assertTrue(info["rejected_or_fail_closed"], f"{level_name} missing rejected_or_fail_closed")
            self.assertTrue(info["unproved_boundaries"], f"{level_name} missing unproved_boundaries")

            proved = info["proved_in_lean"]
            declared_theorems: set[str] = set()
            for mod in proved["lean_modules"]:
                rel = mod.replace(".", "/") + ".lean"
                candidates = [
                    ROOT / rel,
                    ROOT / "vendor" / "ruby-lean" / "books" / rel,
                ]
                found = next((p for p in candidates if p.is_file()), None)
                self.assertIsNotNone(found, f"missing Lean module {mod} ({rel})")
                declared_theorems.update(extract_theorem_fqns(found.read_text(encoding="utf-8")))

            for full_thm in proved.get("key_theorems", []):
                self.assertIn(
                    full_thm,
                    declared_theorems,
                    f"theorem {full_thm} not found in declared lean_modules {proved['lean_modules']}",
                )

            for audit_script in proved.get("audit_scripts", []):
                self.assertTrue((ROOT / audit_script).is_file(), f"missing audit script {audit_script}")

    def test_public_compiler_sources_have_no_confidential_tenant_leakage(self):
        scanned = []
        for root_file in PUBLIC_ROOT_FILES:
            p = ROOT / root_file
            if p.is_file():
                scanned.append(p)
        for directory in PUBLIC_SOURCE_DIRS:
            base = ROOT / directory
            if not base.exists():
                continue
            for path in base.rglob("*"):
                if not path.is_file():
                    continue
                if path.suffix in {".sqlite3", ".png", ".jpg", ".wasm", ".olean", ".ilean", ".o", ".c"}:
                    continue
                if any(part in {".lake", "node_modules", "__pycache__", ".git"} for part in path.parts):
                    continue
                scanned.append(path)

        leaks = []
        for path in scanned:
            text = path.read_text(encoding="utf-8", errors="ignore")
            for pattern in CONFIDENTIAL_PATTERNS:
                if pattern.search(text):
                    leaks.append((str(path.relative_to(ROOT)), pattern.pattern))
        self.assertEqual([], leaks, f"confidential target name leaked into public compiler files: {leaks}")


if __name__ == "__main__":
    unittest.main()
