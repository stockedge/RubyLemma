"""Run with CPython 3.12.10 -I -B after lake build ML50."""
import hashlib
import json
import platform
import random
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FRONTEND = "adapters/ml50/python/fee.py"
FIXTURE = "test/fixtures/ml50/python110/approval.py"
TEMPLATE = "tools/ml50_python.lean.in"
SEED = 110
sys.path.insert(0, str(ROOT / "adapters/ml50/python"))
from fee import lower


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def run(command, data=""):
    result = subprocess.run(command, cwd=ROOT, input=data, capture_output=True, timeout=90,
                            encoding="utf-8", errors="strict")
    if result.returncode or result.stderr:
        raise RuntimeError(result.stdout[:1500] + result.stderr[:1500])
    return result.stdout


def cases():
    for cap in [None, 0, 1, -1]:
        for n in [0, -7, 1, 2]:
            for d in [0, 3, -3]:
                yield [True, n, cap, [0], d, True]
    yield [False, 0, 0, [1], 0, True]
    yield [True, 0, 0, [], 0, True]
    rng = random.Random(SEED)
    for _ in range(256):
        amount = rng.randrange(-2**200, 2**200)
        yield [rng.random() < .85, amount, rng.choice([amount, amount + 1, amount - 1, None]),
               [rng.randrange(-10, 11) for _ in range(rng.randrange(5))],
               rng.choice([-7, -1, 0, 1, 9, 2**80]), rng.choice([False, True])]


def wire(row):
    active, n, cap, approvals, d, bonus = row
    return " ".join(map(str, [int(active), n, "_" if cap is None else cap, d, int(bonus), *approvals]))


def reference(row):
    active, n, cap, approvals, d, bonus = row
    if not active or len(approvals) == 0 or cap is None or n > cap:
        return "None"
    if d == 0:
        return "ZeroDivisionError"
    # Independent signed quotient via magnitudes, then the division identity.
    q, remainder = divmod(abs(n), abs(d))
    if (n < 0) != (d < 0):
        q = -q - int(remainder != 0)
    return str(q + (n - q * d) + int(bonus))


HARNESS = """
import sys, json
for row in json.load(sys.stdin):
    try:
        result = fee(*row)
        if result is not None and type(result) is not int:
            raise RuntimeError("wrong result type")
        print(result)
    except (TypeError, ZeroDivisionError) as exc:
        print(type(exc).__name__)
"""


def execute(directory, source, rows):
    path = directory / "native.py"
    path.write_text(source + "\n" + HARNESS, encoding="utf-8")
    return run([sys.executable, "-I", "-B", str(path)], json.dumps(rows)).splitlines()


def verify(directory):
    if platform.python_implementation() != "CPython" or platform.python_version() != "3.12.10":
        raise RuntimeError("requires CPython 3.12.10")
    source = (ROOT / FIXTURE).read_text(encoding="utf-8")
    ir = lower(source)
    rejected = []
    for old, new in [("amount: int", "amount: float"), ("//", "/"), ("bonus if", "missing if"),
                     ("is not None", "is None"), ("and approvals", "or approvals"),
                     ("def fee", "@decorator\ndef fee"), ("return amount", "return call(amount)")]:
        try:
            lower(source.replace(old, new))
        except ValueError:
            rejected.append([old, new])
        else:
            raise RuntimeError("accepted unsupported program")
    rows = list(cases())
    expected = [reference(row) for row in rows]
    if len(set(map(wire, rows))) < 300 or len(set(expected)) < 20:
        raise RuntimeError("insufficient differential domain")
    program = (ROOT / TEMPLATE).read_text(encoding="utf-8").replace("-- LOWERED", ir["expr"])
    lean = directory / "Check.lean"
    lean.write_text(program, encoding="utf-8")
    emitted = directory / "reverse.py"
    lines = run(["lake", "env", "lean", "--run", str(lean), str(emitted)],
                "".join(wire(row) + "\n" for row in rows)).splitlines()
    audit, actual = lines[:-len(rows)], lines[-len(rows):]
    reverse = emitted.read_text(encoding="utf-8")
    observations = {"lean": actual, "source": execute(directory, source, rows),
                    "reverse": execute(directory, reverse, rows)}
    for name, results in observations.items():
        if results != expected:
            raise RuntimeError(f"{name} disagreement: {audit[:12]}")
    invalid = [[1, 1, 1, [], 1, True], [True, False, None, [], 1, True],
               [True, 1, True, [], 1, True], [True, 1, 1, [True], 1, True],
               [True, 1, 1, [], False, True], [True, 1, 1, [], 1, 0]]
    guard_results = execute(directory, reverse, invalid)
    if guard_results != ["TypeError"] * len(invalid):
        raise RuntimeError("guard bypass")
    mutants = []
    for old, new in [("//", "%"), ("<=", "<"), ("and approvals", "or approvals"),
                     ("is not None", "is None"), ("+ bonus", "- bonus")]:
        variant = source.replace(old, new)
        results = execute(directory, variant, rows)
        index = next(i for i, pair in enumerate(zip(results, expected, strict=True)) if pair[0] != pair[1])
        if execute(directory, variant, [rows[index]]) != [results[index]]:
            raise RuntimeError("witness replay failed")
        mutants.append(dict(change=[old, new], sha256=digest(variant), row=rows[index],
                            expected=expected[index], observed=results[index]))
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), seed=SEED, ir=ir,
                python=sys.version, lean=run(["lake", "env", "lean", "--version"]).strip(),
                inputs=rows, expected=expected, observations=observations, invalid=invalid,
                frontend_rejections=rejected, guard_results=guard_results, mutants=mutants, audit=audit, reverse=reverse,
                generated_sha256=digest(program), reverse_sha256=digest(reverse),
                files={name: digest((ROOT / name).read_text(encoding="utf-8")) for name in
                       [FIXTURE, FRONTEND, TEMPLATE, "tools/ml50_python.py", "formal/ML50/Python.lean",
                        "formal/ML50/Semantics.lean", "formal/ML50/Profiles.lean", "formal/ML50/Syntax.lean"]})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(tmp))))
