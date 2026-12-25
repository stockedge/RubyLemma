"""Lower the reviewed Ada approval and compare both GNAT optimization modes."""
import json
import os
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, WSL, run, sha
from ml50_ada_native import CHANGES, FIXTURE, SOURCE, REVERSE, domain, oracle

NATIVE = "tools/ml50_ada_native.py"
INVALID = [[-2147483649, 1, 0], [2147483648, 1, 0], [1, -2147483649, 0],
           [1, 2147483648, 0], [1, 1, -2147483649], [1, 1, 2147483648]]
GRAMMAR = {
    "subtype": r"subtype Amount is Integer range (\d+) \.\. ([\d_]+);",
    "modular": r"type Ticket is mod (\d+);",
    "signature": r"function Approve \(Requested, Limit : Amount; Id : Ticket\) return Boolean",
    "pre": r"with Pre  => Limit > (\d+),",
    "post": r"Post => Approve'Result = \(Requested <= Limit and then Id /= 0\)",
    "body": r"return Requested <= Limit and then Id /= 0;",
    "request": r"Requested : constant Amount := Amount \(A\);",
    "limit": r"Limit     : constant Amount := Amount \(B\);",
    "next": r"Next_Id   : constant Ticket := Ticket \(C\) \+ (\d+);",
    "call": r"Allowed   : constant Boolean := Approve \(Requested, Limit, Next_Id\);",
}


def lower(source):
    nodes, plan = [], []
    for row, line in enumerate(source.splitlines(), 1):
        for kind, pattern in GRAMMAR.items():
            match = re.fullmatch(pattern, line.strip())
            if match:
                nodes.append(dict(kind=kind, text=match[0], span=[row, line.index(match[0])+1, len(line)]))
                plan.extend(int(value) for value in match.groups())
    if [n["kind"] for n in nodes] != list(GRAMMAR) or sha(source) != SOURCE:
        raise ValueError("unreviewed declaration, symbol or contract")
    return dict(profile="ada2022-approval/1", nodes=nodes, plan=plan, integerBits=32)


def native(reverse):
    argv = ["python3", "-I", "-B", NATIVE, "--campaign"]
    if os.getenv("ML50_ADA_DOCKER"):
        argv = ["docker", "run", "--rm", "-i", "--network=none", "-v", str(ROOT)+":/repo:ro",
                "-w", "/repo", "ml50-ada130", *argv]
    elif WSL:
        argv = WSL + ["env", "ML50_ADA_PACKAGES=" + os.environ["ML50_ADA_PACKAGES"], *argv]
    return json.loads(run(argv, reverse, timeout=180))


def verify(tmp):
    source = FIXTURE.read_text(encoding="ascii")
    ir = lower(source)
    for a, b in CHANGES + [("Ticket (C)", "Ticket (Missing)"), ("Integer;", "Float;")]:
        try:
            lower(source.replace(a, b))
        except ValueError:
            continue
        raise ValueError("unreviewed source accepted")
    text = Path("tools/ml50_ada.lean.in").read_text(encoding="utf8")
    text = text.replace("-- LOWERED", "⟨" + ",".join(map(str, ir["plan"])) + "⟩")
    check, output = tmp / "Check.lean", tmp / "reverse.adb"
    check.write_text(text, encoding="utf8")
    rows = domain()
    expected = list(map(oracle, rows))
    data = "".join(f"{a} {b} {c}\n" for a, b, c in rows + INVALID)
    lines = run(["lake", "env", "lean", "--run", str(check), str(output)], data).splitlines()
    if lines[-len(INVALID):] != ["invalid"] * len(INVALID):
        raise ValueError("unsafe Integer erasure")
    lines = lines[:-len(INVALID)]
    reverse = output.read_text(encoding="ascii")
    if sha(reverse) != REVERSE:
        raise ValueError("unreviewed regeneration")
    result = native(reverse)
    result["observations"]["lean"] = lines[-len(rows):]
    if any(values != expected for values in result["observations"].values()):
        raise ValueError("Ada mismatch")
    files = [FIXTURE.as_posix(), NATIVE, "tools/ml50_ada.py", "tools/ml50_native_process.py",
             "tools/ml50_ada.lean.in", "formal/ML50/Ada.lean", "formal/ML50/ExtendedIR.lean",
             "adapters/ml50/ada/packages.sha256"]
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), sdk="GNAT 15.2.0 Ada 2022", ir=ir,
                lean=run(["lake", "env", "lean", "--version"]).strip(), inputs=rows, expected=expected,
                invalid=INVALID, seed=130, audit=lines[:-len(rows)], log=LOG, reverse=reverse,
                reverse_sha256=sha(reverse), generated_sha256=sha(text),
                files={p: sha(Path(p).read_text(encoding="utf8")) for p in files}, **result)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as directory:
        print(json.dumps(verify(Path(directory))))
