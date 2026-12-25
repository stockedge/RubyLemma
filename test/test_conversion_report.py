import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "scripts"))
import conversion_report  # noqa: E402


ROOT = conversion_report.ROOT


class ConversionReportTest(unittest.TestCase):
    def ruby4(self) -> str:
        ruby = shutil.which("ruby")
        if not ruby:
            self.skipTest("CRuby is not installed")
        version = subprocess.run(
            [ruby, "-e", "print RUBY_VERSION"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=False,
        )
        if version.returncode != 0:
            self.skipTest(f"cannot determine Ruby version: {version.stderr}")
        major = int(version.stdout.split(".")[0])
        if major < 4:
            self.skipTest(f"Level 3 conversion report needs CRuby >= 4.0, found {version.stdout}")
        return ruby

    def test_static_diagnostic_family_redacts_file_paths(self):
        reason = "/private/customer-app/app/models/payroll_secret.rb:42:5: Error: missing --rbs signature provided"
        family = conversion_report.static_diagnostic_family(reason)
        self.assertNotIn("customer-app", family)
        self.assertNotIn("payroll_secret", family)
        self.assertEqual("missing RBS signature", family)

    def test_summary_only_redacts_all_private_paths_and_identifiers(self):
        with tempfile.TemporaryDirectory() as tmp:
            private_root = pathlib.Path(tmp) / "confidential-payroll-app"
            private_root.mkdir()
            pure_rb = private_root / "secret_calc.rb"
            pure_rbs = private_root / "secret_calc.rbs"
            eff_rb = private_root / "secret_effect.rb"
            eff_rbs = private_root / "secret_effect.rbs"
            dyn_rb = private_root / "secret_loop.rb"
            bad_rb = private_root / "secret_backtick.rb"

            pure_rb.write_text(
                "module SecretCalc\n  def self.bonus(x)\n    x + 1\n  end\nend\n",
                encoding="utf-8",
            )
            pure_rbs.write_text(
                "module SecretCalc\n  def self.bonus: (Integer x) -> Integer\nend\n",
                encoding="utf-8",
            )
            eff_rb.write_text(
                "module SecretEffect\n  def self.fetch(k)\n    LeanRuby::Effects.db_read(k)\n  end\nend\n",
                encoding="utf-8",
            )
            eff_rbs.write_text(
                "module SecretEffect\n  def self.fetch: (String k) -> String?\nend\n",
                encoding="utf-8",
            )
            dyn_rb.write_text("acc = 0\nfor i in [1, 2, 3]\n  acc += i\nend\nacc\n", encoding="utf-8")
            bad_rb.write_text("`secret_shell_cmd`\n", encoding="utf-8")

            proc = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "scripts" / "conversion_report.py"),
                    "--auto-rbs",
                    "--summary-only",
                    "--by-root",
                    "--redact-root-labels",
                    "--diagnostic-families",
                    "--json",
                    str(private_root),
                ],
                cwd=str(ROOT),
                env={**os.environ, "RUBY_BIN": self.ruby4()},
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )
            self.assertEqual(0, proc.returncode, proc.stderr)
            report = json.loads(proc.stdout)
            rendered = json.dumps(report, ensure_ascii=False)

            for leaked in (
                "confidential-payroll-app",
                "secret_calc",
                "secret_effect",
                "secret_loop",
                "secret_backtick",
                "secret_shell_cmd",
                str(private_root),
            ):
                self.assertNotIn(leaked, rendered)

            self.assertEqual("summary_only", report["privacy_mode"])
            self.assertNotIn("files", report)
            self.assertEqual(["root-001"], [row["root"] for row in report["by_root"]])
            self.assertEqual(
                {
                    "level1": 1,
                    "level2": 1,
                    "level3": 1,
                    "rejected": 1,
                    "convertible_total": 3,
                    "convertible_percent": 75.0,
                },
                report["summary"]["routing"],
            )
            l3_families = {row["family"] for row in report["diagnostic_families"]["level3"]}
            self.assertIn("external-process string", l3_families)

    def test_detailed_report_on_public_level_fixtures(self):
        proc = subprocess.run(
            [
                sys.executable,
                str(ROOT / "scripts" / "conversion_report.py"),
                "--auto-rbs",
                "--json",
                str(ROOT / "import_examples" / "paid_leave.rb"),
                str(ROOT / "test" / "fixtures" / "level2_effects.rb"),
                str(ROOT / "Examples" / "rubycore_level3.rb"),
            ],
            cwd=str(ROOT),
            env={**os.environ, "RUBY_BIN": self.ruby4()},
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=False,
        )
        self.assertEqual(0, proc.returncode, proc.stderr)
        report = json.loads(proc.stdout)
        routes = {pathlib.Path(row["file"]).name: row["recommended_route"] for row in report["files"]}
        self.assertEqual("level1", routes["paid_leave.rb"])
        self.assertEqual("level2", routes["level2_effects.rb"])
        self.assertEqual("level3", routes["rubycore_level3.rb"])

    def test_type_soundness_probe_summaries_mock(self):
        payload_ok = type("Proc", (), {"returncode": 0, "stdout": json.dumps({"accepted": True}), "stderr": ""})()
        payload_decline = type(
            "Proc",
            (),
            {"returncode": 1, "stdout": json.dumps({"accepted": False, "stage": "derivation", "reason": "no rule"}), "stderr": ""},
        )()
        with patch.object(conversion_report.subprocess, "run", return_value=payload_ok):
            r1 = conversion_report.probe_type_soundness("/tmp/a.rb", "ruby", {}, 10)
        with patch.object(conversion_report.subprocess, "run", return_value=payload_decline):
            r2 = conversion_report.probe_type_soundness("/tmp/b.rb", "ruby", {}, 10)
        self.assertEqual("accepted", r1["status"])
        self.assertEqual("declined", r2["status"])
        self.assertEqual("derivation", r2["stage"])


if __name__ == "__main__":
    unittest.main()
