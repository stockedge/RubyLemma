#!/usr/bin/env python3
"""Measure Ruby -> Lean conversion coverage across Levels 1, 2, 3 and TypeSoundness."""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import rubycore_coverage  # noqa: E402

ROOT = rubycore_coverage.ROOT
LEAN_RUBY_BIN = ROOT / ".lake" / "build" / "bin" / "lean_ruby"
RUBY_LEAN_CHECK = ROOT / "vendor" / "ruby-lean" / "bin" / "ruby-lean-check"

STATIC_FAMILY_RULES = (
    ("no --rbs signature provided", "missing RBS signature"),
    ("missing --rbs", "missing RBS signature"),
    ("RBS", "RBS signature or type mismatch"),
    ("signature", "RBS signature or type mismatch"),
    ("import-ruby-effects", "unsupported Level 2 effect construct"),
    ("LeanRuby::Effects", "unsupported Level 2 effect construct"),
    ("unsupported", "unsupported Ruby construct"),
    ("unknown", "unresolved symbol or call"),
    ("expected", "type or syntax mismatch"),
    ("parse", "Ruby/RBS parse error"),
    ("timeout", "compiler timeout"),
)


def resolve_ruby4(explicit: str | None = None) -> str:
    candidates: list[str] = []
    if explicit:
        candidates.append(explicit)
    if env_ruby := os.environ.get("RUBY_BIN"):
        candidates.append(env_ruby)
    candidates.append("ruby")
    for spec in ("ruby@4.0.10", "ruby@4.0.5", "ruby@4"):
        try:
            mise_res = subprocess.run(
                ["mise", "where", spec],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                check=False,
            )
        except FileNotFoundError:
            break
        if mise_res.returncode == 0:
            candidate = str(pathlib.Path(mise_res.stdout.strip()) / "bin" / "ruby")
            candidates.append(candidate)
    for candidate in candidates:
        resolved = shutil.which(candidate) if os.sep not in candidate else candidate
        if not resolved or not os.path.isfile(resolved):
            continue
        try:
            rubycore_coverage.check_ruby_version(resolved)
            return resolved
        except (OSError, RuntimeError):
            continue
    raise RuntimeError(
        "CRuby >= 4.0 is required; pass --ruby or set RUBY_BIN"
    )


def resolve_type_soundness_ruby(default_ruby: str) -> str:
    if env_ts := os.environ.get("RUBY_TS_BIN"):
        return env_ts
    specs = [default_ruby]
    for spec in ("ruby@4.0.5", "ruby@4.0.10"):
        try:
            mise_res = subprocess.run(
                ["mise", "where", spec],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                check=False,
            )
        except FileNotFoundError:
            break
        if mise_res.returncode == 0:
            specs.append(str(pathlib.Path(mise_res.stdout.strip()) / "bin" / "ruby"))
    for candidate in specs:
        probe = subprocess.run(
            [candidate, "-e", "require 'bundler/setup'; require 'sorbet-static'"],
            cwd=str(ROOT / "vendor" / "ruby-lean"),
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        if probe.returncode == 0:
            return candidate
    return default_ruby


def ensure_lean_ruby_bin() -> str:
    if os.access(LEAN_RUBY_BIN, os.X_OK):
        return str(LEAN_RUBY_BIN)
    build = subprocess.run(
        ["lake", "build", "lean_ruby"],
        cwd=str(ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
    )
    if build.returncode != 0 or not os.access(LEAN_RUBY_BIN, os.X_OK):
        raise RuntimeError(f"failed to build lean_ruby binary: {build.stderr.strip()}")
    return str(LEAN_RUBY_BIN)


def static_diagnostic_family(reason: str) -> str:
    stripped = re.sub(r"(?:[A-Za-z]:)?[^\s:]+(?:\.rb|\.rbs)(?::\d+(?::\d+)?)?:?\s*", "", reason)
    lowered = stripped.lower()
    for marker, family in STATIC_FAMILY_RULES:
        if marker.lower() in lowered:
            return family
    return "other static rejection"


def resolve_rbs_for(source_file: str, rbs_path: str | None, auto_rbs: bool) -> str | None:
    if rbs_path:
        return str(pathlib.Path(rbs_path).resolve())
    if auto_rbs:
        sibling = pathlib.Path(source_file).with_suffix(".rbs")
        if sibling.is_file():
            return str(sibling.resolve())
    return None


def probe_static_level(
    lean_ruby_bin: str,
    cmd: str,
    source_file: str,
    rbs_file: str | None,
    methods: list[str],
    ruby_bin: str,
    environment: dict[str, str],
    timeout_seconds: int,
) -> dict[str, object]:
    if not rbs_file:
        return {
            "status": "not_applicable",
            "reason": "no --rbs signature provided",
        }
    argv = [
        lean_ruby_bin,
        cmd,
        "--source",
        source_file,
        "--rbs",
        rbs_file,
        "--ruby",
        ruby_bin,
    ]
    if cmd == "import-ruby":
        for spec in methods:
            argv.extend(["--methods", spec])
    try:
        res = subprocess.run(
            argv,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
            text=True,
            errors="replace",
            env=environment,
            cwd=str(ROOT),
            check=False,
            timeout=timeout_seconds,
        )
    except subprocess.TimeoutExpired:
        return {
            "status": "rejected",
            "reason": f"{cmd} exceeded the {timeout_seconds}s per-file timeout",
        }
    except OSError as error:
        return {
            "status": "rejected",
            "reason": f"{cmd} process could not start: {error}",
        }
    if res.returncode == 0:
        return {"status": "accepted", "reason": ""}
    reason = res.stderr.strip().splitlines()[-1] if res.stderr.strip() else f"{cmd} exit {res.returncode}"
    return {"status": "rejected", "reason": reason}


def probe_type_soundness(
    source_file: str, ruby_bin: str, environment: dict[str, str], timeout_seconds: int
) -> dict[str, object]:
    env = environment.copy()
    env["RUBY"] = ruby_bin
    try:
        res = subprocess.run(
            [str(RUBY_LEAN_CHECK), "--json", source_file],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            errors="replace",
            env=env,
            cwd=str(ROOT),
            check=False,
            timeout=timeout_seconds,
        )
    except subprocess.TimeoutExpired:
        return {"status": "declined", "stage": "timeout", "reason": "checker timeout"}
    except OSError as error:
        return {"status": "error", "stage": "setup", "reason": str(error)}
    if res.returncode == 2:
        return {
            "status": "unavailable",
            "stage": "setup",
            "reason": res.stderr.strip() or "ruby-lean-check tools not built",
        }
    try:
        payload = json.loads(res.stdout)
    except json.JSONDecodeError:
        return {
            "status": "error",
            "stage": "setup",
            "reason": res.stderr.strip() or f"invalid JSON from ruby-lean-check (exit {res.returncode})",
        }
    if payload.get("accepted"):
        return {"status": "accepted", "stage": "accepted", "reason": ""}
    return {
        "status": "declined",
        "stage": str(payload.get("stage", "unknown")),
        "reason": str(payload.get("reason", "")),
    }


def scan_one_all_levels(
    source_file: str,
    lean_ruby_bin: str,
    rbs_path: str | None,
    auto_rbs: bool,
    methods: list[str],
    ruby_bin: str,
    ruby_ts_bin: str,
    check_ts: bool,
    environment: dict[str, str],
    timeout_seconds: int,
) -> dict[str, object]:
    rbs_file = resolve_rbs_for(source_file, rbs_path, auto_rbs)
    l1 = probe_static_level(
        lean_ruby_bin, "import-ruby", source_file, rbs_file, methods, ruby_bin, environment, timeout_seconds
    )
    l2 = probe_static_level(
        lean_ruby_bin, "import-ruby-effects", source_file, rbs_file, methods, ruby_bin, environment, timeout_seconds
    )
    l3 = rubycore_coverage.scan_one(source_file, environment, timeout_seconds)
    if l1["status"] == "accepted":
        route = "level1"
    elif l2["status"] == "accepted":
        route = "level2"
    elif l3["status"] == "translated":
        route = "level3"
    else:
        route = "rejected"

    record: dict[str, object] = {
        "file": source_file,
        "recommended_route": route,
        "level1": l1,
        "level2": l2,
        "level3": {
            "status": l3["status"],
            "exit_code": l3["exit_code"],
            "reason": l3["reason"],
        },
    }
    if check_ts:
        record["type_soundness"] = probe_type_soundness(
            source_file, ruby_ts_bin, environment, timeout_seconds
        )
    return record


def summarize_records(records: list[dict[str, object]], check_ts: bool) -> dict[str, object]:
    total = len(records)
    l1_acc = sum(r["level1"]["status"] == "accepted" for r in records)
    l1_na = sum(r["level1"]["status"] == "not_applicable" for r in records)
    l1_rej = sum(r["level1"]["status"] == "rejected" for r in records)

    l2_acc = sum(r["level2"]["status"] == "accepted" for r in records)
    l2_na = sum(r["level2"]["status"] == "not_applicable" for r in records)
    l2_rej = sum(r["level2"]["status"] == "rejected" for r in records)

    l3_items = [r["level3"] for r in records]
    l3_summary = rubycore_coverage.summarize(l3_items)

    routes = collections.Counter(str(r["recommended_route"]) for r in records)
    summary: dict[str, object] = {
        "file_count": total,
        "routing": {
            "level1": routes["level1"],
            "level2": routes["level2"],
            "level3": routes["level3"],
            "rejected": routes["rejected"],
            "convertible_total": total - routes["rejected"],
            "convertible_percent": round(100 * (total - routes["rejected"]) / total, 1) if total else 0.0,
        },
        "level1": {
            "accepted": l1_acc,
            "rejected": l1_rej,
            "not_applicable": l1_na,
            "accepted_percent": round(100 * l1_acc / total, 1) if total else 0.0,
        },
        "level2": {
            "accepted": l2_acc,
            "rejected": l2_rej,
            "not_applicable": l2_na,
            "accepted_percent": round(100 * l2_acc / total, 1) if total else 0.0,
        },
        "level3": {k: v for k, v in l3_summary.items() if k != "file_count"},
    }
    if check_ts:
        ts_items = [r["type_soundness"] for r in records]
        ts_acc = sum(item["status"] == "accepted" for item in ts_items)
        ts_declined = sum(item["status"] == "declined" for item in ts_items)
        ts_unavail = sum(item["status"] == "unavailable" for item in ts_items)
        ts_err = sum(item["status"] == "error" for item in ts_items)
        stages = collections.Counter(
            str(item.get("stage", "unknown"))
            for item in ts_items
            if item["status"] == "declined"
        )
        summary["type_soundness"] = {
            "accepted": ts_acc,
            "declined": ts_declined,
            "unavailable": ts_unavail,
            "errors": ts_err,
            "accepted_percent": round(100 * ts_acc / total, 1) if total else 0.0,
            "declined_by_stage": dict(sorted(stages.items())),
        }
    return summary


def collect_families(records: list[dict[str, object]]) -> dict[str, list[dict[str, object]]]:
    l1_fam: collections.Counter[str] = collections.Counter()
    l2_fam: collections.Counter[str] = collections.Counter()
    l3_fam: collections.Counter[str] = collections.Counter()
    for rec in records:
        if rec["level1"]["status"] in ("rejected", "not_applicable"):
            l1_fam[static_diagnostic_family(str(rec["level1"]["reason"]))] += 1
        if rec["level2"]["status"] in ("rejected", "not_applicable"):
            l2_fam[static_diagnostic_family(str(rec["level2"]["reason"]))] += 1
        l3 = rec["level3"]
        if l3["status"] in ("unsupported", "unsupported_export", "parse_or_setup_error"):
            l3_fam[rubycore_coverage.diagnostic_family(str(l3["reason"]))] += 1
    return {
        "level1": [{"family": k, "count": v} for k, v in l1_fam.most_common()],
        "level2": [{"family": k, "count": v} for k, v in l2_fam.most_common()],
        "level3": [{"family": k, "count": v} for k, v in l3_fam.most_common()],
    }


def build_report(
    args: argparse.Namespace,
    inputs: list[pathlib.Path],
    file_root_indexes: list[int],
    records: list[dict[str, object]],
) -> dict[str, object]:
    summary = summarize_records(records, args.with_type_soundness)
    report: dict[str, object] = {
        "schema_version": 1,
        "report_kind": "rubylean_conversion_range",
        "privacy_mode": "summary_only" if args.summary_only else "detailed",
        "input": (
            {"file_count": len(records), "root_count": len(inputs)}
            if args.summary_only
            else {"roots": args.paths, "file_count": len(records)}
        ),
        "summary": summary,
    }
    if args.diagnostic_families:
        report["diagnostic_families"] = collect_families(records)
    if args.by_root:
        by_root = []
        for root_index, path in enumerate(inputs):
            root_records = [
                records[idx]
                for idx, rec_root in enumerate(file_root_indexes)
                if rec_root == root_index
            ]
            label = rubycore_coverage.root_label(path, root_index, args.redact_root_labels)
            by_root.append({"root": label, "summary": summarize_records(root_records, args.with_type_soundness)})
        report["by_root"] = by_root
    if not args.summary_only:
        report["files"] = (
            [r for r in records if r["recommended_route"] == "rejected"]
            if args.failures_only
            else records
        )
    return report


def emit_report(args: argparse.Namespace, report: dict[str, object], records: list[dict[str, object]]) -> None:
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return
    if not args.summary_only:
        for r in records:
            if args.failures_only and r["recommended_route"] != "rejected":
                continue
            print(
                f"{r['file']}: route={r['recommended_route']} "
                f"L1={r['level1']['status']} L2={r['level2']['status']} L3={r['level3']['status']}"
            )
    s = report["summary"]
    routing = s["routing"]
    l1, l2, l3 = s["level1"], s["level2"], s["level3"]
    print(
        f"RubyLean Conversion Range ({s['file_count']} files): "
        f"convertible={routing['convertible_total']}/{s['file_count']} ({routing['convertible_percent']:.1f}%)"
    )
    print(
        f"  routing: level1={routing['level1']} level2={routing['level2']} "
        f"level3={routing['level3']} rejected={routing['rejected']}"
    )
    print(
        f"  level1 (pure RBS):    accepted={l1['accepted']} rejected={l1['rejected']} not_applicable={l1['not_applicable']}"
    )
    print(
        f"  level2 (effects RBS): accepted={l2['accepted']} rejected={l2['rejected']} not_applicable={l2['not_applicable']}"
    )
    print(
        f"  level3 (RubyCore):    accepted={l3['accepted']} unsupported={l3['unsupported']} "
        f"parse_or_setup={l3['parse_or_setup_errors']} engine_errors={l3['decoder_or_engine_errors']}"
    )
    if "type_soundness" in s:
        ts = s["type_soundness"]
        print(
            f"  type_soundness:       accepted={ts['accepted']} declined={ts['declined']} "
            f"unavailable={ts['unavailable']} errors={ts['errors']}"
        )
    if args.diagnostic_families:
        for lvl, rows in report["diagnostic_families"].items():
            if rows:
                print(f"  {lvl} diagnostic families:")
                for row in rows:
                    print(f"    {row['family']}: {row['count']}")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Evaluate Ruby conversion coverage across Level 1, Level 2, Level 3, and optional TypeSoundness."
    )
    parser.add_argument("--json", action="store_true", help="emit JSON report")
    parser.add_argument("--summary-only", action="store_true", help="omit paths and raw diagnostics (for private checkouts)")
    parser.add_argument("--diagnostic-families", action="store_true", help="include path-free diagnostic family counts")
    parser.add_argument("--by-root", action="store_true", help="include independent per-root counts")
    parser.add_argument("--redact-root-labels", action="store_true", help="use root-001, root-002, ... instead of directory basenames")
    parser.add_argument("--include-untracked", action="store_true", help="include non-ignored untracked .rb files in Git repos")
    parser.add_argument("--failures-only", action="store_true", help="omit convertible files in detailed output")
    parser.add_argument("--rbs", help="explicit .rbs file for Level 1/2 analysis")
    parser.add_argument("--auto-rbs", action="store_true", help="use sibling <file>.rbs if present when --rbs is omitted")
    parser.add_argument("--methods", action="append", default=[], help="pass --methods <Class:m1,m2> to import-ruby")
    parser.add_argument("--ruby", help="CRuby >= 4.0 path (auto-detected if omitted)")
    parser.add_argument("--with-type-soundness", action="store_true", help="also evaluate vendor/ruby-lean TypeSoundness checker")
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("RUBYCORE_COVERAGE_JOBS", "1")))
    parser.add_argument("--timeout", type=int, default=int(os.environ.get("RUBYCORE_COVERAGE_TIMEOUT", "120")))
    parser.add_argument("paths", nargs="+", metavar="FILE.rb|DIRECTORY")
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.timeout < 1:
        parser.error("--timeout must be positive")
    if args.redact_root_labels and not args.by_root:
        parser.error("--redact-root-labels requires --by-root")
    if args.failures_only and args.summary_only:
        parser.error("--failures-only cannot be combined with --summary-only")
    return args


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    try:
        inputs, files, file_root_indexes = rubycore_coverage.collect_files(args)
    except FileNotFoundError as error:
        print(f"Conversion report input path not found: {error.args[0]}", file=sys.stderr)
        return 2
    if not files:
        print(f"No Ruby files found in: {' '.join(args.paths)}", file=sys.stderr)
        return 2

    try:
        ruby_bin = resolve_ruby4(args.ruby)
        lean_ruby_bin = ensure_lean_ruby_bin()
    except (OSError, RuntimeError) as error:
        print(f"Conversion report setup error: {error}", file=sys.stderr)
        return 2

    ruby_ts_bin = (
        resolve_type_soundness_ruby(ruby_bin)
        if args.with_type_soundness
        else ruby_bin
    )
    env = os.environ.copy()
    env["RUBY_BIN"] = ruby_bin

    records: list[dict[str, object] | None] = [None] * len(files)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as executor:
        futures = {
            executor.submit(
                scan_one_all_levels,
                src,
                lean_ruby_bin,
                args.rbs,
                args.auto_rbs,
                args.methods,
                ruby_bin,
                ruby_ts_bin,
                args.with_type_soundness,
                env,
                args.timeout,
            ): idx
            for idx, src in enumerate(files)
        }
        for future in concurrent.futures.as_completed(futures):
            records[futures[future]] = future.result()

    completed = [r for r in records if r is not None]
    report = build_report(args, inputs, file_root_indexes, completed)
    emit_report(args, report, completed)
    l3_summary = report["summary"]["level3"]
    return int(l3_summary["parse_or_setup_errors"] > 0 or l3_summary["decoder_or_engine_errors"] > 0)


if __name__ == "__main__":
    raise SystemExit(main())
