"""Pinned GnuCOBOL invoice frontend and executable counterexamples."""
import json
import os
from pathlib import Path
import random
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, run, sha
from ml50_cobol_exhaustive import FIXTURE, native, oracle, verify

CHANGES = [
    ("rounded-total rounded =", "rounded-total ="),
    ("truncated-total =", "truncated-total rounded ="),
    ("1.05", "1.5"),
    ("/ 100", "/ 101"),
    ("on size error move 1 to rounded-error", ""),
    ("move 1 to truncated-error", "move 0 to truncated-error"),
    ("move 7.77", "move 7.76"),
    ("s9(3)v99", "s9(2)v99"),
]
INVALID = [-1000000, 1000000, True, 1.5, None, "+000001", "1\n2"]


def lower(source):
    lines = source.splitlines()
    symbols = {}
    computes = []
    for i, line in enumerate(lines, 1):
        if line.startswith("01 "):
            decl = re.fullmatch(r"01 ([a-z-]+) pic ([x0-9s()+.v]+)( comp-3)?\.", line)
            if not decl or decl[1] in symbols:
                raise ValueError("ambiguous declaration")
            symbols[decl[1]] = dict(pic=decl[2], packed=bool(decl[3]), span=[i, 1, len(line)])
        if line.lstrip().startswith("compute "):
            expr = re.fullmatch(r"        compute ([a-z-]+)( rounded)? = ([a-z-]+) \* (\d)\.(\d\d) / 100", line)
            err = re.fullmatch(r"            on size error move 1 to ([a-z-]+)", lines[i] if i < len(lines) else "")
            if not expr or not err or any(k not in symbols for k in (expr[1], expr[3], err[1])):
                raise ValueError("unresolved compute")
            computes.append(dict(target=expr[1], operand=expr[3], rounded=bool(expr[2]),
                                 rate=int(expr[4] + expr[5]), error=err[1], span=[i, 9, i+2, 19]))
    if sha(source) != "e25d394612c08d0bc5d112d61c28b89c710bf65858cb56cfeea9163810cec65f":
        raise ValueError("outside reviewed grammar")
    target = symbols[computes[0]["target"]]
    pic = re.fullmatch(r"s9\((\d)\)v(9+)", target["pic"])
    scale = len(pic[2])
    initial = int(lines[18].split()[1].replace(".", ""))
    digits = int(symbols[computes[0]["operand"]]["pic"][3])
    plan = [digits, int(pic[1]) + scale, scale, computes[0]["rate"], initial, target["packed"]]
    return dict(profile="gnucobol32-invoice/1", symbols=symbols, computes=computes, plan=plan)


def guard(n):
    if type(n) is not int or not -999999 <= n <= 999999:
        raise ValueError("not a signed six-digit integer")
    return n


def check(tmp):
    source = FIXTURE.read_text(encoding="ascii")
    ir = lower(source)
    variants = [source.replace(a, b) for a, b in CHANGES]
    for changed in variants + [source.replace("amount-cents *", "missing *"), source + "exit.\n"]:
        try:
            lower(changed)
        except ValueError:
            continue
        raise ValueError("unreviewed edit accepted")
    plan = "⟨" + ",".join(str(x).lower() for x in ir["plan"]) + "⟩"
    full = verify(tmp, plan, LOG)
    audit = full.pop("audit")
    reverse = (tmp / "reverse.cob").read_text(encoding="ascii")
    rng = random.Random(128)
    domain = {sign * x for sign in (-1, 1) for x in [*range(41), *range(95225, 95242), 999999]}
    while len(domain) < 512:
        domain.add(rng.randint(-999999, 999999))
    rows = sorted(domain)
    rng.shuffle(rows)
    for n in INVALID:
        try:
            guard(n)
        except ValueError:
            continue
        raise ValueError("lossy serialization")
    expected = list(map(oracle, rows))
    args = ["lake", "env", "lean", "--run", str(tmp / "Check.lean"), str(tmp / "again.cob")]
    wire = "".join(f"{guard(v)}\n" for v in rows)
    lines = run(args, wire + "-1000000\n1000000\n").splitlines()
    LOG[-1]["stdin"] = sha(wire + "-1000000\n1000000\n")
    if lines[:-514] != audit or lines[-2:] != ["invalid", "invalid"] or (tmp / "again.cob").read_text() != reverse:
        raise ValueError("unstable Lean audit or invalid input handling")
    outputs = native([dict(source=s, rows=rows) for s in [source, reverse, *variants]], LOG)
    observations = dict(lean=lines[-514:-2], source=outputs[0], reverse=outputs[1])
    if any(v != expected for v in observations.values()):
        raise ValueError("sample mismatch")
    mutants, replay = [], []
    for change, variant, values in zip(CHANGES, variants, outputs[2:], strict=True):
        if len(values) != len(rows):
            raise ValueError("truncated observations")
        i = next(i for i, v in enumerate(values) if v != expected[i])
        mutants.append(dict(change=change, sha256=sha(variant), input=rows[i], actual=values[i], expected=expected[i]))
        replay.append(dict(source=variant, rows=[rows[i]]))
    if native(replay, LOG) != [[m["actual"]] for m in mutants]:
        raise ValueError("unstable counterexample")
    files = [FIXTURE.relative_to(ROOT).as_posix(), "tools/ml50_cobol.py", "tools/ml50_cobol_native.py",
             "tools/ml50_cobol_exhaustive.py", "tools/ml50_native_process.py", "tools/ml50_cobol.lean.in",
             "formal/ML50/Cobol.lean", "formal/ML50/ExtendedIR.lean", "adapters/ml50/cobol/packages.sha256"]
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), sdk="GnuCOBOL 3.2.0", ir=ir,
                lean=run(["lake", "env", "lean", "--version"]).strip(), seed=128, inputs=rows, expected=expected,
                observations=observations, invalid=INVALID, mutants=mutants, audit=audit, log=LOG, exhaustive=full,
                reverse=reverse, reverse_sha256=sha(reverse), generated_sha256=sha((tmp / "Check.lean").read_text(encoding="utf8")),
                files={p: sha(Path(p).read_text(encoding="utf8")) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as directory:
        print(json.dumps(check(Path(directory))))
