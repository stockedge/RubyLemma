"""Visual Basic 16.9 checked business rule and guarded reverse replay."""
import json
import random
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, run, sha
from ml50_roslyn import build

FIXTURE = "test/fixtures/ml50/vb116/Decision.vb"
ADAPTER = "adapters/ml50/vb/"
AST = ADAPTER + "decision.ast"
MIN, MAX = -2**31, 2**31 - 1


def invoke(command, tmp, mode, source, data="", diagnostic=None):
    path = tmp / "Decision.vb"
    path.write_bytes(source.encode())
    return run(command + [mode, str(path)], data, diagnostic)


def lower(command, tmp, source):
    if not source.isascii() or "#" in source:
        raise ValueError("unsupported directive or encoding")
    ir = json.loads(invoke(command, tmp, "lower", source))
    shape = [[n["kind"], n["type"], n["symbol"]] for n in ir["nodes"]]
    shape.append(ir.pop("tokens"))
    if shape != [json.loads(line) for line in Path(AST).read_text().splitlines()]:
        raise ValueError("unreviewed binding or operation")
    constants = []
    for n in ir["nodes"]:
        a, b = n["start"], n["end"]
        if not 0 <= a < b <= len(source):
            raise ValueError("invalid source span")
        if n["kind"] == "NumericLiteralExpression":
            constants.append(int(source[a:b].replace(".", "")))
    if len(constants) != 3:
        raise ValueError("bad plan")
    ir.update(profile="vb16.9-decision/1", plan=constants)
    return ir


def cases():
    for key in ["_", "-", "OK", "ok", "Ok", "OK!"]:
        for value, adj in [(None, 1), (MIN, 0), (MIN, -1), (MAX, 1), (MAX, 0),
                           (-5, 0), (0, 0), (4, 0), (5, 0), (5, 1), (3, 2), (1, -2)]:
            for units in [0, 1, -1, 2, -2, 6]:
                yield [key, value, adj, units]
    rng = random.Random(116)
    for _ in range(384):
        yield ["OK", rng.randint(MIN, MAX), rng.randint(MIN, MAX),
               rng.choice([-1, 0, 1, 2, -7, rng.randint(MIN, MAX)])]


def reference(row):
    key, value, delta, units = row
    if key in ("_", "-"):
        return "missing"
    if key != "OK" or value is None:
        return "deny"
    total = value + delta
    if not MIN <= total <= MAX:
        return "OverflowException"
    if units == 0:
        return "DivideByZeroException"
    q = abs(total) // abs(units)
    if (total < 0) != (units < 0):
        q = -q
    if not MIN <= q <= MAX:
        return "OverflowException"
    return f"{'allow' if total >= 5 and q > 0 else 'deny'} {q}"


def wire(rows):
    return "".join(" ".join("_" if x is None else str(x) for x in row) + "\n" for row in rows)


def verify(tmp):
    command = build(tmp, ADAPTER)
    source = Path(FIXTURE).read_text(encoding="ascii")
    ir = lower(command, tmp, source)
    invoke(command, tmp, "lower", source.replace("amount.Value", "missingValue"), diagnostic="BC30451")
    invoke(command, tmp, "lower", source.replace("total \\ units", "total / units"), diagnostic="BC30512")
    rejected = []
    for old, new in [("Strict On", "Strict Off"), ("Compare Binary", "Compare Text"),
                     ("OrElse", "Or"), ("total / 2", "total \\ 2"), ("2.5", "3.5")]:
        try:
            lower(command, tmp, source.replace(old, new))
        except ValueError:
            rejected.append([old, new])
        else:
            raise RuntimeError("unreviewed syntax accepted")
    rows = list(cases())
    expected = list(map(reference, rows))
    plan = "⟨" + ", ".join(map(str, ir["plan"])) + "⟩"
    lean = Path("tools/ml50_vb.lean.in").read_text(encoding="utf-8").replace("-- LOWERED", plan)
    (tmp / "Check.lean").write_text(lean, encoding="utf-8")
    data = wire(rows)
    lines = run(["lake", "env", "lean", "--run", str(tmp / "Check.lean"), str(tmp / "reverse.vb")],
                data).splitlines()
    reverse = (tmp / "reverse.vb").read_text(encoding="utf-8")
    invalid = []
    for index in range(1, 4):
        for limit in [MIN-1, MAX+1]:
            row = ["OK", 5, 0, 1]
            row[index] = limit
            invalid.append(row)
    back = invoke(command, tmp, "reverse", reverse, data + wire(invalid)).splitlines()
    if back[len(rows):] != ["ArgumentOutOfRangeException"] * len(invalid):
        raise RuntimeError("erasure guard failed")
    observations = dict(lean=lines[-len(rows):], source=invoke(command, tmp, "source", source, data).splitlines(),
                        reverse=back[:len(rows)])
    for name, values in observations.items():
        if values != expected:
            raise RuntimeError("observation mismatch: " + name)
    mutants = []
    for old, new in [("Compare Binary", "Compare Text"), ("total / 2", "total \\ 2"),
                     ("half >=", "half >"), ("whole >=", "whole >"), ("AndAlso", "OrElse"),
                     ("+ adjustment", "- adjustment"), ('code = ""', "code Is Nothing"),
                     ("total \\ units", "total Mod units")]:
        if source.count(old) != 1:
            raise RuntimeError("ambiguous mutation")
        variant = source.replace(old, new)
        values = invoke(command, tmp, "source", variant, data).splitlines()
        if len(values) != len(rows):
            raise RuntimeError("truncated execution")
        i = next(i for i, v in enumerate(values) if v != expected[i])
        if invoke(command, tmp, "source", variant, wire([rows[i]])).splitlines() != [values[i]]:
            raise RuntimeError("unstable counterexample")
        mutants.append(dict(change=[old, new], input=rows[i], expected=expected[i],
                            actual=values[i], sha256=sha(variant)))
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), sdk="8.0.424", runtime="8.0.30",
                lean=run(["lake", "env", "lean", "--version"]).strip(), ir=ir, seed=116, inputs=rows,
                audit=lines[:-len(rows)], expected=expected, observations=observations, invalid=invalid,
                rejected=rejected, mutants=mutants, log=LOG, reverse=reverse, reverse_sha256=sha(reverse),
                generated_sha256=sha(lean), files={p: sha(Path(p).read_text(encoding="utf-8")) for p in
                    [FIXTURE, AST, ADAPTER+"Program.cs", ADAPTER+"Runner.csproj", "tools/ml50_vb.py",
                     "tools/ml50_vb.rb", "tools/ml50_vb.lean.in", "tools/ml50_native_process.py",
                     "tools/ml50_roslyn.py", "formal/ML50/VisualBasic.lean"]})


if __name__ == "__main__":
    if Path.cwd() != ROOT:
        raise RuntimeError("run from repository root")
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace(str(tmp), "{tmp}").replace("\\", "/") for a in entry["argv"]]
        print(json.dumps(report))
