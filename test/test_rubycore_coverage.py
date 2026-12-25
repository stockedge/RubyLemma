import json
import pathlib
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch


sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "scripts"))
import rubycore_coverage  # noqa: E402


class RubyCoreCoverageTest(unittest.TestCase):
    def test_decoder_exit_codes_are_kept_in_separate_categories(self):
        cases = {
            0: "translated",
            2: "parse_or_setup_error",
            3: "unsupported",
            4: "unsupported_export",
            17: "decoder_or_engine_error",
        }
        for exit_code, expected in cases.items():
            with self.subTest(exit_code=exit_code):
                process = type("Process", (), {"returncode": exit_code, "stderr": "reason"})()
                with patch.object(rubycore_coverage.subprocess, "run", return_value=process):
                    result = rubycore_coverage.scan_one("/private/example.rb", {}, 30)
                self.assertEqual(expected, result["status"])

    def test_timeout_is_an_engine_error_instead_of_aborting_the_scan(self):
        timeout = rubycore_coverage.subprocess.TimeoutExpired("decoder", 30)
        with patch.object(rubycore_coverage.subprocess, "run", side_effect=timeout):
            result = rubycore_coverage.scan_one("/private/example.rb", {}, 30)
        self.assertEqual("decoder_or_engine_error", result["status"])
        self.assertIn("30s per-file timeout", result["reason"])

    def test_decoder_start_failure_is_an_engine_error_instead_of_aborting_scan(self):
        with patch.object(
            rubycore_coverage.subprocess,
            "run",
            side_effect=FileNotFoundError("decoder executable missing"),
        ):
            result = rubycore_coverage.scan_one("/private/example.rb", {}, 30)

        self.assertEqual("decoder_or_engine_error", result["status"])
        self.assertIsNone(result["exit_code"])
        self.assertIn("process could not start", result["reason"])

    def test_root_labels_can_omit_private_directory_names(self):
        private_root = pathlib.Path("/private/customer-app")
        self.assertEqual("customer-app", rubycore_coverage.root_label(private_root, 0, False))
        self.assertEqual("root-001", rubycore_coverage.root_label(private_root, 0, True))

    def test_diagnostic_families_are_stable_and_do_not_expose_details(self):
        cases = {
            "block param type :it_parameters_node": "implicit `it` block parameter",
            "node type :case_match_node": "pattern matching",
            "TracePoint source-location events (line numbers change under re-render)": "source-location tracing",
            "node type :vendor_internal_node": "unsupported Prism syntax node",
            "/private/customer/app.rb:42: invalid UTF-8 source bytes": "other unsupported diagnostic",
        }
        for reason, expected in cases.items():
            with self.subTest(reason=reason):
                self.assertEqual(expected, rubycore_coverage.diagnostic_family(reason))

    def test_summary_diagnostic_report_omits_private_paths_and_raw_reasons(self):
        args = SimpleNamespace(
            summary_only=True,
            paths=["/private/customer-app"],
            diagnostic_families=True,
            by_root=False,
            redact_root_labels=False,
        )
        results = [{
            "file": "/private/customer-app/app/models/secret.rb",
            "status": "unsupported",
            "reason": "node type :case_match_node at secret.rb:17",
        }]

        report, counts = rubycore_coverage.build_report(
            args, [pathlib.Path("/private/customer-app")], [0], results
        )
        rendered = json.dumps(report)

        self.assertEqual(1, counts["unsupported"])
        self.assertEqual(
            [{"family": "pattern matching", "count": 1}],
            report["diagnostic_families"],
        )
        self.assertNotIn("customer-app", rendered)
        self.assertNotIn("secret.rb", rendered)
        self.assertNotIn("case_match_node", rendered)

    def test_failures_only_json_omits_successful_file_entries(self):
        args = SimpleNamespace(
            summary_only=False,
            paths=["/private/customer-app"],
            diagnostic_families=False,
            by_root=False,
            redact_root_labels=False,
            failures_only=True,
        )
        results = [
            {"file": "/private/customer/app/ok.rb", "status": "translated", "reason": ""},
            {"file": "/private/customer/app/gap.rb", "status": "unsupported", "reason": "case_match_node"},
        ]

        report, _counts = rubycore_coverage.build_report(
            args, [pathlib.Path("/private/customer-app")], [0, 0], results
        )

        self.assertEqual([results[1]], report["files"])

    def test_streaming_summary_counts_results_without_returning_file_records(self):
        results = iter(
            [
                {"status": "translated", "reason": "", "file": "/secret/ok.rb"},
                {"status": "unsupported", "reason": "case_match_node", "file": "/secret/gap.rb"},
                {"status": "parse_or_setup_error", "reason": "parse error", "file": "/secret/bad.rb"},
            ]
        )
        with patch.object(rubycore_coverage, "scan_one", side_effect=lambda *_args: next(results)):
            counts, families = rubycore_coverage.scan_files_summary(
                ["/secret/ok.rb", "/secret/gap.rb", "/secret/bad.rb"], "ruby", 2, 1
            )

        self.assertEqual(
            {
                "file_count": 3,
                "accepted": 1,
                "unsupported": 1,
                "parse_or_setup_errors": 1,
                "decoder_or_engine_errors": 0,
                "accepted_percent": 33.3,
            },
            counts,
        )
        self.assertEqual({"pattern matching": 1, "Ruby parse error": 1}, families)

    def test_diagnostic_family_counts_cover_every_rejected_result(self):
        args = SimpleNamespace(
            summary_only=True,
            paths=["/private/customer-app"],
            diagnostic_families=True,
            by_root=False,
            redact_root_labels=False,
        )
        results = [
            {"status": "unsupported", "reason": "node type :case_match_node"},
            {"status": "unsupported_export", "reason": "valid UTF-8 string literals"},
            {"status": "parse_or_setup_error", "reason": "parse error"},
            {"status": "decoder_or_engine_error", "reason": "decoder failed"},
            {"status": "translated", "reason": ""},
        ]

        report, counts = rubycore_coverage.build_report(
            args, [pathlib.Path("/private/customer-app")], [0] * len(results), results
        )

        rejected_count = counts["unsupported"] + counts["parse_or_setup_errors"]
        family_count = sum(row["count"] for row in report["diagnostic_families"])
        self.assertEqual(rejected_count, family_count)
        self.assertEqual(2, counts["unsupported"])
        self.assertEqual(1, counts["parse_or_setup_errors"])

    def test_overlapping_inputs_count_each_resolved_ruby_file_once(self):
        args = SimpleNamespace(paths=["repo", "repo/app/models/record.rb"])
        source = pathlib.Path("repo/app/models/record.rb")
        with patch.object(
            rubycore_coverage.pathlib.Path,
            "exists",
            return_value=True,
        ), patch.object(
            rubycore_coverage,
            "ruby_files_for",
            side_effect=[[str(source)], [str(source.resolve())]],
        ):
            inputs, files, root_indexes = rubycore_coverage.collect_files(args)

        self.assertEqual(2, len(inputs))
        self.assertEqual([str(source.resolve())], files)
        self.assertEqual([0], root_indexes)

    def test_deleted_git_tracked_ruby_files_are_not_scanned(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = pathlib.Path(temporary)
            existing = root / "present.rb"
            existing.write_text("true\n")
            git_root = SimpleNamespace(returncode=0, stdout=f"{root}\n")
            tracked_files = SimpleNamespace(stdout=b"present.rb\0deleted.rb\0")
            with patch.object(
                rubycore_coverage.subprocess,
                "run",
                side_effect=[git_root, tracked_files],
            ):
                files = rubycore_coverage.ruby_files_for(root)

        self.assertEqual([str(existing.resolve())], files)

    def test_include_untracked_scans_non_ignored_ruby_files(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = pathlib.Path(temporary)
            tracked = root / "tracked.rb"
            untracked = root / "untracked.rb"
            ignored = root / "ignored.rb"
            for path in (tracked, untracked, ignored):
                path.write_text("true\n")
            git_root = SimpleNamespace(returncode=0, stdout=f"{root}\n")
            files = SimpleNamespace(stdout=b"tracked.rb\0untracked.rb\0")
            with patch.object(
                rubycore_coverage.subprocess,
                "run",
                side_effect=[git_root, files],
            ) as run:
                result = rubycore_coverage.ruby_files_for(root, include_untracked=True)

        self.assertEqual(
            [str(tracked.resolve()), str(untracked.resolve())],
            result,
        )
        self.assertIn("--others", run.call_args.args[0])
        self.assertIn("--exclude-standard", run.call_args.args[0])


if __name__ == "__main__":
    unittest.main()
