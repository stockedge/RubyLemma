"""W197.5 development comparison on 64-bit Windows, one trusted DLL per run."""
import argparse
import ctypes as c
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1] / "test/fixtures/ml50/benchmark"
PLAN = "67c90ab5f87970e354fd0da90836eb5903080eb4fe8d408443f86188b5781ecb"
SECONDS = 10


class Counters(c.Structure):
    _fields_ = [("cb", c.c_uint32), ("faults", c.c_uint32), ("peak", c.c_size_t),
                ("remaining", c.c_size_t * 7)]


def peak_bytes(child):
    if sys.platform != "win32":
        return None
    counters = Counters()
    counters.cb = c.sizeof(counters)
    # Keep the Popen handle alive until after the final working-set query.
    if c.WinDLL("psapi").GetProcessMemoryInfo(c.c_void_p(int(child._handle)),
                                             c.byref(counters), counters.cb):
        return counters.peak or None
    return None


def run(method, language, dll, digest, request, expected):
    prefix, suffix = (["ruby"], "rb") if language == "ruby" else ([sys.executable, "-I"], "py")
    script = ROOT / f"sqlite_{method}.{suffix}"
    command = prefix + [str(script)] + ([str(dll)] if method == "direct" else [])
    row = dict(method=method, language=language, command=command, denominator=len(expected),
               unknown=len(expected), matched=0, mismatches=0, peak_working_set_bytes=None)
    start = time.monotonic()
    try:
        row["source_sha256"] = sha256(script.read_bytes()).hexdigest()
        if method == "direct" and digest is None:
            raise ValueError("DLL unavailable")
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as child:
            try:
                out, err = child.communicate(request, timeout=SECONDS)
            except subprocess.TimeoutExpired:
                child.kill()
                child.communicate()
                raise
            finally:
                row["exit"] = child.poll()
                row["peak_working_set_bytes"] = peak_bytes(child)
        if child.returncode:
            raise ValueError(err.decode(errors="replace")[-400:] or "process failed")
        data = json.loads(out)
        if method == "direct" and (data["loaded_sha256"] != digest or sha256(dll.read_bytes()).hexdigest() != digest):
            raise ValueError("DLL identity changed")
        results = data["results"]
        if not isinstance(results, list) or len(results) != len(expected):
            raise ValueError("incomplete results")
        matches = sum(json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)
                      for a, b in zip(expected, results))
        row.update(observation=data, matched=matches, mismatches=len(expected) - matches, unknown=0)
    except (OSError, KeyError, ValueError, TypeError, subprocess.TimeoutExpired) as exc:
        row["blocked"] = str(exc)
    row["elapsed_ms"] = round((time.monotonic() - start) * 1000, 3)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dll", metavar="DLL", type=Path)
    dll = parser.parse_args().dll.absolute()
    raw = (ROOT / "sqlite-plan.json").read_bytes().replace(b"\r\n", b"\n")
    if sha256(raw).hexdigest() != PLAN:
        parser.error("pilot plan changed")
    plan = json.loads(raw)
    inputs = [case["input"] for case in plan["cases"]]
    expected = [case["expected"] for case in plan["cases"]]
    request = json.dumps(dict(sql=plan["sql"], inputs=inputs)).encode()
    try:
        digest = sha256(dll.read_bytes()).hexdigest()
    except OSError:
        digest = None
    runs = [run(method, lang, dll, digest, request, expected)
            for method in ("model", "direct") for lang in plan["runtimes"]]
    totals = {field: sum(row[field] for row in runs)
              for field in ("denominator", "matched", "mismatches", "unknown")}
    missing = sum(row["peak_working_set_bytes"] is None for row in runs)
    print(json.dumps(dict(plan_sha256=PLAN, library_sha256=digest, independent_holdout=False,
                          proof_reuse=None, timeout_seconds=SECONDS, missing_peaks=missing,
                          inputs=inputs, expected=expected, runs=runs, **totals)))
    return int(bool(totals["unknown"] or totals["mismatches"] or missing))


if __name__ == "__main__":
    sys.exit(main())
