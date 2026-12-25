"""Roslyn C# 12 and Lean payroll differential. Monetary input is in mills."""
import json
import random
import re
import sys
import tempfile
from decimal import Decimal, ROUND_HALF_EVEN
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, run, sha
from ml50_roslyn import build

FIXTURE = "test/fixtures/ml50/csharp114/Payroll.cs"
ADAPTER = "adapters/ml50/csharp/"
AST = ADAPTER + "payroll.ast"
LIMIT = 10**18
MAX = 2**31 - 1


def invoke(command, tmp, mode, source, data="", diagnostic=None):
    path = tmp / "Payroll.cs"
    path.write_bytes(source.encode())
    return run(command + [mode, str(path)], data, diagnostic)


def lower(command, tmp, source):
    if not source.isascii() or "#" in source or "\\" in source:
        raise ValueError("unsupported directive or escape")
    ir = json.loads(invoke(command, tmp, "lower", source))
    review = [json.loads(line) for line in Path(AST).read_text(encoding="utf-8").splitlines()]
    shape = [[n["kind"], n["type"], n["symbol"]] for n in ir["nodes"]]
    tokens = ir.pop("tokens")
    literals = [v for v in tokens if re.fullmatch(r"[0-9]{1,3}m?", v)]
    shape.append(["literal" if v in literals else v for v in tokens])
    if shape != review or len(literals) != 4 or not literals[0].endswith("m"):
        raise ValueError("unrecognized Roslyn tree or binding")
    for node in ir["nodes"]:
        a, b = node["start"], node["end"]
        if node["kind"] == "OmittedArraySizeExpression" and a == b and source[a-1:b+1] == "[]":
            continue
        if not 0 <= a < b <= len(source):
            raise ValueError("missing span")
    ir.update(profile="csharp12-payroll/1", plan=[int(v.removesuffix("m")) for v in literals])
    return ir


def cases():
    for gross in [None, 0, 1005, 1015, -1005, -1015, LIMIT, -LIMIT]:
        for revision in [-MAX-1, MAX-1, MAX]:
            for strict in [0, 1]:
                for xs in [[], [None, None], [None, 1005, 2005], [0, 10], [-10, None, 2]]:
                    yield [gross, revision, strict, *xs]
    rng = random.Random(114)
    for _ in range(300):
        yield [rng.randint(-LIMIT, LIMIT), rng.randint(-MAX-1, MAX), rng.randrange(2),
               *(rng.choice([None, rng.randint(-LIMIT, LIMIT)]) for _ in range(rng.randrange(8)))]


def wire(rows):
    return "".join(" ".join("_" if v is None else str(v) for v in row) + "\n" for row in rows)


def reference(row):
    gross, revision, strict, *xs = row
    if gross is None:
        return "null"
    if strict and revision == MAX:
        return "OverflowException"
    adjustment = next((x for x in xs if x is not None), 0)
    cents = Decimal(gross + adjustment).scaleb(-1).quantize(Decimal(1), rounding=ROUND_HALF_EVEN)
    return f"{int(cents)} {-MAX-1 if revision == MAX else revision+1}"


def verify(tmp):
    command = build(tmp, ADAPTER)
    source = Path(FIXTURE).read_text(encoding="utf-8")
    ir = lower(command, tmp, source)
    invoke(command, tmp, "lower", source.replace("gross.Value", "unknown.Value"), diagnostic="CS0103")
    invoke(command, tmp, "lower", source.replace("decimal net", "bool net"), diagnostic="CS0029")
    rejected = []
    for old, new in [("FirstOrDefault", "LastOrDefault"), ("ToEven", "AwayFromZero"),
                     ("gross.Value +", "gross.Value -"), ("unchecked(", "checked(")]:
        try:
            lower(command, tmp, source.replace(old, new))
        except ValueError:
            rejected.append([old, new])
        else:
            raise RuntimeError("unreviewed change accepted")
    plan = "⟨" + ", ".join(map(str, ir["plan"])) + "⟩"
    lean = Path("tools/ml50_csharp.lean.in").read_text(encoding="utf-8").replace("-- LOWERED", plan)
    (tmp / "Check.lean").write_text(lean, encoding="utf-8")
    rows = list(cases())
    expected = list(map(reference, rows))
    if len(set(expected)) < 300 or len(rows) != 540:
        raise RuntimeError("insufficient domain")
    data = wire(rows)
    lines = run(["lake", "env", "lean", "--run", str(tmp / "Check.lean"), str(tmp / "reverse.cs")],
                data).splitlines()
    reverse = (tmp / "reverse.cs").read_text(encoding="utf-8")
    invalid = [[0, MAX+1, 0], [0, -MAX-2, 0], [0, 0, -1], [0, 0, 2],
               [LIMIT+1, 0, 1], [-LIMIT-1, 0, 0], [1, 0, 0, LIMIT+1],
               ["1.1", 0, 0], [0, 0, 0, None, "0.1"]]
    back = invoke(command, tmp, "reverse", reverse, data + wire(invalid)).splitlines()
    if back[len(rows):] != ["ArgumentOutOfRangeException"] * len(invalid):
        raise RuntimeError("erasure guard failed")
    observations = dict(lean=lines[-len(rows):], source=invoke(command, tmp, "source", source, data).splitlines(),
                        reverse=back[:len(rows)])
    for name, values in observations.items():
        if values != expected:
            raise RuntimeError(f"disagreement: {name}")
    mutants = []
    for old, new in [("FirstOrDefault", "LastOrDefault"), ("ToEven", "AwayFromZero"),
                     ("gross.Value +", "gross.Value -"), ("unchecked(", "checked("),
                     ("strict ?", "!strict ?"), ("?? 0m", "?? 1m"), ("revision + 1", "revision - 1")]:
        variant = source.replace(old, new)
        values = invoke(command, tmp, "source", variant, data).splitlines()
        if len(values) != len(rows):
            raise RuntimeError("truncated observations")
        i = next(i for i, v in enumerate(values) if v != expected[i])
        if invoke(command, tmp, "source", variant, wire([rows[i]])).splitlines() != [values[i]]:
            raise RuntimeError("counterexample replay failed")
        mutants.append(dict(change=[old, new], input=rows[i], expected=expected[i],
                            actual=values[i], sha256=sha(variant)))
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), sdk="8.0.424", runtime="8.0.30",
                lean=run(["lake", "env", "lean", "--version"]).strip(), ir=ir, seed=114, inputs=rows,
                audit=lines[:-len(rows)], expected=expected, observations=observations, invalid=invalid,
                rejected=rejected, mutants=mutants, log=LOG, reverse=reverse, reverse_sha256=sha(reverse),
                generated_sha256=sha(lean), files={p: sha(Path(p).read_text(encoding="utf-8")) for p in
                    [FIXTURE, AST, ADAPTER+"Program.cs", ADAPTER+"Runner.csproj", "tools/ml50_csharp.py",
                     "tools/ml50_csharp.rb", "tools/ml50_csharp.lean.in", "tools/ml50_native_process.py", "tools/ml50_roslyn.py",
                     "formal/ML50/CSharpPayroll.lean", "formal/ML50/JavaPolicy.lean"]})


if __name__ == "__main__":
    if Path.cwd() != ROOT:
        raise RuntimeError("run from repository root")
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace(str(tmp), "{tmp}").replace("\\", "/") for a in entry["argv"]]
        print(json.dumps(report))
