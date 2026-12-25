#!/usr/bin/env python3
"""Measure RubyCore Level 3 decoder coverage without persisting source data."""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys


ROOT = pathlib.Path(__file__).resolve().parent.parent
BRIDGE = ROOT / "scripts" / "compile_dynamic.sh"
CATEGORY_BY_STATUS = {
    0: "translated",
    2: "parse_or_setup_error",
    3: "unsupported",
    4: "unsupported_export",
}

DIAGNOSTIC_FAMILIES = (
    ("block param type :it_parameters_node", "implicit `it` block parameter"),
    ("top-level return", "top-level return"),
    ("__LINE__/__FILE__", "source-location reflection"),
    ("TracePoint source-location events", "source-location tracing"),
    ("valid UTF-8 string literals", "non-UTF-8 string encoding"),
    ("invalid UTF-8 strings", "invalid UTF-8 string content"),
    ("hash element :assoc_splat_node", "hash splat"),
    ("case_match_node", "pattern matching"),
    ("match_predicate_node", "pattern matching"),
    ("match_required_node", "pattern matching"),
    ("match_write_node", "pattern matching"),
    ("backtick x-string", "external-process string"),
    ("eval of string", "dynamic string evaluation"),
    ("massign target :call_target_node", "multiple assignment to call target"),
    ("regex encoding flag", "regular-expression encoding flag"),
    ("parse error", "Ruby parse error"),
)


def diagnostic_family(reason: str) -> str:
    """Return a stable, path-free reason label suitable for aggregate reports."""
    for marker, family in DIAGNOSTIC_FAMILIES:
        if marker in reason:
            return family
    if reason.startswith("node type :"):
        return "unsupported Prism syntax node"
    if reason.startswith(("kwargs elem :", "hash element :")):
        return "unsupported hash or keyword element"
    if reason.startswith(("block param", "non-simple param", "keyword param", "rest param")):
        return "unsupported parameter form"
    if reason.startswith(("massign ", "for multi-target")):
        return "unsupported multiple-assignment target"
    if "timeout" in reason:
        return "decoder timeout"
    return "other unsupported diagnostic"


def ruby_files_for(path: pathlib.Path, include_untracked: bool = False) -> list[str]:
    if path.is_file():
        return [str(path)]

    absolute = path.resolve()
    git_root_result = subprocess.run(
        ["git", "-C", str(absolute), "rev-parse", "--show-toplevel"],
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        text=True,
        check=False,
    )
    if git_root_result.returncode == 0:
        git_root = pathlib.Path(git_root_result.stdout.strip()).resolve()
        relative = absolute.relative_to(git_root)
        args = ["git", "-C", str(git_root), "ls-files", "-z"]
        if include_untracked:
            args.extend(["--cached", "--others", "--exclude-standard"])
        if str(relative) != ".":
            args.extend(["--", relative.as_posix()])
        result = subprocess.run(args, stdout=subprocess.PIPE, check=True)
        ruby_files = []
        for item in result.stdout.split(b"\0"):
            if not item.endswith(b".rb"):
                continue
            source_file = git_root / os.fsdecode(item)
            if source_file.is_file():
                ruby_files.append(str(source_file))
        return ruby_files

    ruby_files: list[str] = []
    for directory, subdirectories, filenames in os.walk(absolute):
        subdirectories[:] = [name for name in subdirectories if name != ".git"]
        ruby_files.extend(
            str(pathlib.Path(directory) / filename)
            for filename in filenames
            if filename.endswith(".rb")
        )
    return ruby_files


def check_ruby_version(ruby_bin: str) -> None:
    result = subprocess.run(
        [ruby_bin, "-e", "exit(RUBY_VERSION.split('.').first.to_i >= 4 ? 0 : 1)"],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        raise RuntimeError(
            "ruby-lean's desugarer requires CRuby 4.0 or newer; "
            "set RUBY_BIN to a compatible Ruby before scanning"
        )


def root_label(path: pathlib.Path, root_index: int, redact: bool) -> str:
    if redact:
        return f"root-{root_index + 1:03d}"
    return path.name or path.parent.name or f"root-{root_index + 1}"


def summarize(items: list[dict[str, object]]) -> dict[str, int | float]:
    accepted = sum(item["status"] == "translated" for item in items)
    unsupported = sum(item["status"] in ("unsupported", "unsupported_export") for item in items)
    parse_errors = sum(item["status"] == "parse_or_setup_error" for item in items)
    decoder_errors = sum(item["status"] == "decoder_or_engine_error" for item in items)
    total = len(items)
    return {
        "file_count": total,
        "accepted": accepted,
        "unsupported": unsupported,
        "parse_or_setup_errors": parse_errors,
        "decoder_or_engine_errors": decoder_errors,
        "accepted_percent": round(100 * accepted / total, 1) if total else 0.0,
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Report tracked Ruby files accepted by ruby-lean's Level 3 decoder"
    )
    parser.add_argument("--json", action="store_true", help="print a machine-readable report")
    parser.add_argument(
        "--summary-only",
        action="store_true",
        help="omit roots, file paths, and per-file diagnostics from the report",
    )
    parser.add_argument(
        "--diagnostic-families",
        action="store_true",
        help="include path-free counts grouped by unsupported diagnostic family",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=int(os.environ.get("RUBYCORE_COVERAGE_JOBS", "1")),
        help="parallel decoder processes (default: RUBYCORE_COVERAGE_JOBS or 1)",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=int(os.environ.get("RUBYCORE_COVERAGE_TIMEOUT", "120")),
        help="maximum seconds per file decode (default: RUBYCORE_COVERAGE_TIMEOUT or 120)",
    )
    parser.add_argument(
        "--by-root",
        action="store_true",
        help="include per-input-root coverage counts (root basenames only with --summary-only)",
    )
    parser.add_argument(
        "--redact-root-labels",
        action="store_true",
        help="label --by-root entries as root-001, root-002, ... instead of using directory names",
    )
    parser.add_argument(
        "--include-untracked",
        action="store_true",
        help="also scan non-ignored untracked Ruby files in Git repositories",
    )
    parser.add_argument(
        "--failures-only",
        action="store_true",
        help="omit successfully translated files from detailed JSON output",
    )
    parser.add_argument("paths", nargs="+", metavar="FILE.rb|DIRECTORY")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be a positive integer")
    if args.timeout < 1:
        parser.error("--timeout must be a positive integer")
    if args.redact_root_labels and not args.by_root:
        parser.error("--redact-root-labels requires --by-root")
    if args.failures_only and args.summary_only:
        parser.error("--failures-only cannot be combined with --summary-only")
    return args


def collect_files(args: argparse.Namespace) -> tuple[list[pathlib.Path], list[str], list[int]]:
    inputs = [pathlib.Path(raw) for raw in args.paths]
    for path in inputs:
        if not path.exists():
            raise FileNotFoundError(path)
    root_files = [
        ruby_files_for(path, include_untracked=getattr(args, "include_untracked", False))
        for path in inputs
    ]
    files: list[str] = []
    file_root_indexes: list[int] = []
    seen_files: set[pathlib.Path] = set()
    for root_index, root in enumerate(root_files):
        for source_file in root:
            resolved_file = pathlib.Path(source_file).resolve()
            if resolved_file in seen_files:
                continue
            seen_files.add(resolved_file)
            files.append(str(resolved_file))
            file_root_indexes.append(root_index)
    return inputs, files, file_root_indexes


def scan_files(files: list[str], ruby_bin: str, jobs: int, timeout_seconds: int) -> list[dict[str, object]]:
    environment = os.environ.copy()
    environment["RUBY_BIN"] = ruby_bin
    results: list[dict[str, object] | None] = [None] * len(files)
    progress_step = max(100, len(files) // 20)
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as executor:
        futures = {
            executor.submit(scan_one, source_file, environment, timeout_seconds): index
            for index, source_file in enumerate(files)
        }
        for completed, future in enumerate(concurrent.futures.as_completed(futures), start=1):
            results[futures[future]] = future.result()
            if completed % progress_step == 0 or completed == len(files):
                print(
                    f"RubyCore Level 3 scan: {completed}/{len(files)} files",
                    file=sys.stderr,
                    flush=True,
                )
    return [item for item in results if item is not None]


def scan_files_summary(
    files: list[str], ruby_bin: str, jobs: int, timeout_seconds: int
) -> tuple[dict[str, int | float], dict[str, int]]:
    """Aggregate results as they finish instead of retaining per-file outcomes."""
    environment = os.environ.copy()
    environment["RUBY_BIN"] = ruby_bin
    totals = collections.Counter()
    families: collections.Counter[str] = collections.Counter()
    progress_step = max(100, len(files) // 20)
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as executor:
        futures = {
            executor.submit(scan_one, source_file, environment, timeout_seconds): source_file
            for source_file in files
        }
        for completed, future in enumerate(concurrent.futures.as_completed(futures), start=1):
            item = future.result()
            status = item["status"]
            if status == "translated":
                totals["accepted"] += 1
            elif status in ("unsupported", "unsupported_export"):
                totals["unsupported"] += 1
                families[diagnostic_family(str(item.get("reason", "")))] += 1
            elif status == "parse_or_setup_error":
                totals["parse_or_setup_errors"] += 1
                families[diagnostic_family(str(item.get("reason", "")))] += 1
            else:
                totals["decoder_or_engine_errors"] += 1
            if completed % progress_step == 0 or completed == len(files):
                print(
                    f"RubyCore Level 3 scan: {completed}/{len(files)} files",
                    file=sys.stderr,
                    flush=True,
                )
    total = len(files)
    counts: dict[str, int | float] = {
        "file_count": total,
        "accepted": totals["accepted"],
        "unsupported": totals["unsupported"],
        "parse_or_setup_errors": totals["parse_or_setup_errors"],
        "decoder_or_engine_errors": totals["decoder_or_engine_errors"],
        "accepted_percent": round(100 * totals["accepted"] / total, 1) if total else 0.0,
    }
    return counts, dict(families)


def build_report(
    args: argparse.Namespace,
    inputs: list[pathlib.Path],
    file_root_indexes: list[int],
    results: list[dict[str, object]],
) -> tuple[dict[str, object], dict[str, int | float]]:
    counts = summarize(results)
    report: dict[str, object] = {
        "level": 3,
        "input": (
            {"file_count": len(results), "root_count": len(inputs)}
            if args.summary_only
            else {"roots": args.paths, "file_count": len(results)}
        ),
        "coverage": {key: value for key, value in counts.items() if key != "file_count"},
    }
    if args.diagnostic_families:
        families = collections.Counter(
            diagnostic_family(str(item["reason"]))
            for item in results
            if item["status"] in ("unsupported", "unsupported_export", "parse_or_setup_error")
        )
        report["diagnostic_families"] = [
            {"family": family, "count": count}
            for family, count in families.most_common()
        ]
    if args.by_root:
        reports = []
        for root_index, path in enumerate(inputs):
            root_results = [
                results[index]
                for index, result_root_index in enumerate(file_root_indexes)
                if result_root_index == root_index
            ]
            label = root_label(path, root_index, args.redact_root_labels)
            reports.append({"root": label, "coverage": summarize(root_results)})
        report["by_root"] = reports
    if not args.summary_only:
        report["files"] = (
            [item for item in results if item["status"] != "translated"]
            if getattr(args, "failures_only", False)
            else results
        )
    return report, counts


def emit_report(args: argparse.Namespace, report: dict[str, object], counts: dict[str, int | float], results: list[dict[str, object]]) -> None:
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return
    if not args.summary_only:
        for item in results:
            if item["status"] != "translated":
                reason = str(item["reason"]).replace("\n", " ")
                print(f"{item['status'].upper()} {item['file']}: {reason}")
    print(
        f"RubyCore Level 3 decode coverage: {counts['accepted']}/{counts['file_count']} "
        f"({counts['accepted_percent']:.1f}%)"
    )
    print(
        f"unsupported={counts['unsupported']} "
        f"parse_or_setup_errors={counts['parse_or_setup_errors']} "
        f"decoder_or_engine_errors={counts['decoder_or_engine_errors']}"
    )
    if args.diagnostic_families:
        for row in report["diagnostic_families"]:
            print(f"{row['family']}: {row['count']}")


def scan_one(
    source_file: str, environment: dict[str, str], timeout_seconds: int
) -> dict[str, object]:
    try:
        result = subprocess.run(
            [str(BRIDGE), "--lean-term", source_file],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
            text=True,
            errors="replace",
            env=environment,
            check=False,
            timeout=timeout_seconds,
        )
    except subprocess.TimeoutExpired:
        return {
            "file": source_file,
            "status": "decoder_or_engine_error",
            "exit_code": None,
            "reason": f"decoder exceeded the {timeout_seconds}s per-file timeout",
        }
    except OSError as error:
        return {
            "file": source_file,
            "status": "decoder_or_engine_error",
            "exit_code": None,
            "reason": f"decoder process could not start: {error}",
        }
    category = CATEGORY_BY_STATUS.get(result.returncode, "decoder_or_engine_error")
    return {
        "file": source_file,
        "status": category,
        "exit_code": result.returncode,
        "reason": result.stderr.strip(),
    }


def main() -> int:
    args = parse_args()
    try:
        inputs, files, file_root_indexes = collect_files(args)
    except FileNotFoundError as error:
        print(f"RubyCore coverage input path not found: {error.args[0]}", file=sys.stderr)
        return 2
    if not files:
        print(f"No Ruby files found in: {' '.join(args.paths)}", file=sys.stderr)
        return 2

    ruby_bin = os.environ.get("RUBY_BIN", "ruby")
    try:
        check_ruby_version(ruby_bin)
    except (OSError, RuntimeError) as error:
        print(f"RubyCore coverage setup error: {error}", file=sys.stderr)
        return 2

    if args.summary_only and not args.by_root:
        counts, families = scan_files_summary(files, ruby_bin, args.jobs, args.timeout)
        report: dict[str, object] = {
            "level": 3,
            "input": {"file_count": len(files), "root_count": len(inputs)},
            "coverage": {key: value for key, value in counts.items() if key != "file_count"},
        }
        if args.diagnostic_families:
            report["diagnostic_families"] = [
                {"family": family, "count": count}
                for family, count in sorted(families.items(), key=lambda item: (-item[1], item[0]))
            ]
        emit_report(args, report, counts, [])
        return int(counts["parse_or_setup_errors"] > 0 or counts["decoder_or_engine_errors"] > 0)

    results = scan_files(files, ruby_bin, args.jobs, args.timeout)
    report, counts = build_report(args, inputs, file_root_indexes, results)
    emit_report(args, report, counts, results)

    return int(counts["parse_or_setup_errors"] > 0 or counts["decoder_or_engine_errors"] > 0)


if __name__ == "__main__":
    raise SystemExit(main())
