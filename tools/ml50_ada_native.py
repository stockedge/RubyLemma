"""GNAT 15.2.0 reference execution with assertions and overflow checks enabled."""
import hashlib
import itertools
import json
import os
import random
import sys
from pathlib import Path
import subprocess
import tempfile

FIXTURE = Path("test/fixtures/ml50/ada130/approval.adb")
SOURCE = "5dc8c323dab37012162c469a6c1856c976c44eeadff7d5949d332444d911577e"
REVERSE = "55e3b054eda7ffb764dfe6c679ca4d428031a9f14d2a4234ac1e87553acc53c1"
CHANGES = [
    ("0 .. 1_000", "0 .. 999"), ("mod 256", "mod 255"),
    ("Limit > 0", "Limit > 1"), ("Ticket (C) + 1", "Ticket (C) + 2"),
    ("return Requested <=", "return Requested <"),
    ("(Requested <= Limit", "(Requested < Limit"),
    ("Id /= 0;", "Id = 0;"),
    ("Limit     : constant Amount := Amount (B)", "Limit     : constant Amount := Amount (A)"),
]


def invoke(argv, data=""):
    proc = subprocess.run(argv, input=data, text=True, capture_output=True, timeout=30,
                          cwd=work, env=env, encoding="ascii")
    if proc.returncode or proc.stderr:
        raise ValueError((argv, proc.returncode, proc.stderr[:400], proc.stdout[:100]))
    return proc.stdout


def setup(packages):
    if packages:
        for line in Path("adapters/ml50/ada/packages.sha256").read_text().splitlines():
            digest, name = line.split()
            pkg = Path(packages) / name
            if hashlib.sha256(pkg.read_bytes()).hexdigest() != digest:
                raise ValueError(name)
            invoke(["dpkg-deb", "-x", str(pkg.resolve()), str(work)])
        usr = work / "usr"
        target = usr / "lib/gcc/x86_64-linux-gnu/15"
        lib = str(usr / "lib/x86_64-linux-gnu")
        env.update(PATH=str(usr / "bin") + ":" + env["PATH"], LD_LIBRARY_PATH=lib,
                   COMPILER_PATH=str(usr / "libexec/gcc/x86_64-linux-gnu/15"),
                   ADA_INCLUDE_PATH=str(target / "adainclude"), ADA_OBJECTS_PATH=str(target / "adalib"),
                   LIBRARY_PATH=str(target / "adalib") + ":" + lib)
    if invoke(["gnatmake-15", "--version"]).splitlines()[0] != "GNATMAKE 15.2.0":
        raise ValueError("wrong GNAT")


def oracle(row):
    a, b, c = row
    if not (0 <= a <= 1000 and 0 <= b <= 1000 and 0 <= c <= 255):
        return "Constraint_Error"
    if not b:
        return "Assertion_Error"
    ticket = (c + 1) % 256
    return ("TRUE" if a <= b and ticket else "FALSE") + f" {ticket}"


def execute(source, rows, opt, runs):
    (work / "approval.adb").write_text(source, encoding="ascii")
    argv = ["gnatmake-15", "-q", "-f", "-gnat2022", "-gnata", "-gnato", "-gnatwe", opt, "approval.adb"]
    invoke(argv)
    wire = "".join(f"{a} {b} {c}\n" for a, b, c in rows)
    output = invoke(["./approval"], wire)
    result = output.splitlines()
    if len(result) != len(rows):
        raise ValueError("incomplete approval results")
    runs.append(dict(argv=argv, count=len(rows), source=hashlib.sha256(source.encode()).hexdigest(),
                     stdin=hashlib.sha256(wire.encode()).hexdigest(),
                     stdout=hashlib.sha256(output.encode()).hexdigest()))
    return result


def domain():
    edges = [-2147483648, -1, 0, 1, 2, 499, 500, 501, 999, 1000, 1001, 2147483647]
    rows = list(itertools.product(edges, edges, [-2147483648, -1, 0, 1, 127, 254, 255, 256, 2147483647]))
    rng = random.Random(130)
    while len(rows) < 1808:
        row = (rng.randrange(1001), rng.randrange(1, 1001), rng.randrange(256))
        if row not in rows:
            rows.append(row)
    return rows


def reference():
    source = FIXTURE.read_text(encoding="ascii")
    if hashlib.sha256(source.encode()).hexdigest() != SOURCE:
        raise ValueError("unreviewed Ada program")
    rows = domain()
    expected = list(map(oracle, rows))
    campaign = "--campaign" in sys.argv
    if campaign:
        reverse = sys.stdin.read()
        if hashlib.sha256(reverse.encode()).hexdigest() != REVERSE:
            raise ValueError("unreviewed regeneration")
    observations = {}
    runs = []
    for opt in ["-O0", "-O2"]:
        suffix = "" if opt == "-O0" else "_O2"
        result = execute(source, rows, opt, runs)
        if result != expected:
            i = next(i for i, v in enumerate(result) if v != expected[i])
            raise ValueError((opt, rows[i], result[i], expected[i]))
        observations["source" + suffix] = result
        if campaign:
            observations["reverse" + suffix] = execute(reverse, rows, opt, runs)
            if observations["reverse" + suffix] != expected:
                raise ValueError(("regeneration", opt))
    if not campaign:
        return dict(count=len(rows), outcomes=len(set(expected)))
    mutants = []
    for a, b in CHANGES:
        variant = source.replace(a, b)
        values = execute(variant, rows, "-O0", runs)
        i = next(i for i, value in enumerate(values) if value != expected[i])
        if execute(variant, [rows[i]], "-O2", runs) != [values[i]]:
            raise ValueError("unstable witness")
        mutants.append(dict(change=[a, b], input=rows[i], actual=values[i], expected=expected[i],
                            sha256=hashlib.sha256(variant.encode()).hexdigest()))
    return dict(observations=observations, mutants=mutants, runs=runs)


if __name__ == "__main__":
    env = dict(PATH=os.environ["PATH"], LC_ALL="C")
    with tempfile.TemporaryDirectory(prefix="ml50-ada-") as directory:
        work = Path(directory)
        setup(os.getenv("ML50_ADA_PACKAGES"))
        print(json.dumps(reference()))
