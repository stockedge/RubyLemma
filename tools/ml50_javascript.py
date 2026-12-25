"""ES2024 authorization with tagged binary64 and arbitrary-precision integer inputs."""
import json
import random
import struct
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, run, sha

FIXTURE = "test/fixtures/ml50/javascript115/authorize.mjs"
FRONTEND = "adapters/ml50/javascript/analyze.cjs"
HARNESS = "adapters/ml50/javascript/run.mjs"
AST = "adapters/ml50/javascript/authorize.ast"
GUARDS = {"active": ".active", "id === expected": ".same", "!!cost": ".truthy",
          "BigInt(cost) >= 0n": ".nonnegative", "quota - BigInt(cost) >= 0n": ".within"}
COSTS = ["undef", "null", "empty", "space", "zero", "one", "two", "negative", "malformed",
         "b0", "b1", "b-5", f"b{2**155}"]


def analyze(tmp, source, diagnostic=None):
    if not source.isascii() or "@ts-" in source or "\\" in source:
        raise ValueError("unreviewed source or directive")
    path = tmp / "input.mjs"
    path.write_bytes(source.encode())
    output = run(["node", FRONTEND, str(path)], diagnostic=diagnostic)
    if diagnostic:
        return
    ir = json.loads(output)
    shape = [{k: v for k, v in node.items() if k != "span"} for node in ir["nodes"]]
    reviewed = [json.loads(line) for line in Path(AST).read_text(encoding="utf-8").splitlines()]
    if shape != reviewed or any(guard not in GUARDS for guard in ir["guards"]):
        raise ValueError("unreviewed AST, symbol or type")
    for node in ir["nodes"]:
        start, end = node["span"]
        if not 0 <= start < end <= len(source):
            raise ValueError("missing span")
    return ir


def number(value):
    return "n" + str(int.from_bytes(struct.pack(">d", value), "big"))


def numeric(word):
    if word.startswith("n"):
        return struct.unpack(">d", int(word[1:]).to_bytes(8, "big"))[0]
    return int(word[1:])


def domain():
    pairs = [("undef", "b1"), ("null", "b1"), (number(1), "b1"), ("b1", number(1)),
             (number(-0.), number(0.)), (number(0.), number(-0.)), ("b0", "b0"),
             (number(float("nan")), number(float("nan"))), (number(1.), number(1.)),
             ("b1", "b2"), ("b1", "b1"), (number(2**53+1), number(2**53)),
             (number(float("inf")), number(float("inf"))), (number(float("-inf")), number(float("inf"))),
             ("n1", "n1"), ("n1", "n0"), (f"b{2**180}", f"b{2**180+1}"),
             ("n18446744073709551615", "n18446744073709551615")]
    for key, expected in pairs:
        for cost in COSTS:
            for active in (0, 1):
                yield [active, key, expected, cost, 1]
    rng = random.Random(115)
    for _ in range(512):
        key = rng.choice(["n" + str(rng.getrandbits(64)), "b" + str(rng.randint(-2**200, 2**200))])
        expected = rng.choice([key, key, "b0", number(1.)])
        cost = rng.choice(COSTS + ["b" + str(rng.getrandbits(160))])
        yield [rng.randrange(2), key, expected, cost, rng.choice([-1, 0, 1, 2, 2**155, rng.getrandbits(200)])]


def reference(row):
    active, key, target, cost, quota = row
    if key in ("undef", "null"):
        return "missing" if key == "undef" else "revoked"
    if not active or key[0] != target[0] or numeric(key) != numeric(target):
        return "deny"
    if cost in ("undef", "null", "empty", "b0"):
        return "deny"
    if cost == "malformed":
        return "SyntaxError"
    values = dict(space=0, zero=0, one=1, two=2, negative=-5)
    amount = int(cost[1:]) if cost.startswith("b") else values[cost]
    return "allow" if 0 <= amount <= quota else "deny"


def wire(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows)


def execute(tmp, source, rows):
    path = tmp / "policy.mjs"
    path.write_bytes(source.encode())
    return run(["node", HARNESS, str(path)], wire(rows)).splitlines()


def verify(tmp):
    version = run(["node", "--version"]).strip()
    if version != "v24.18.0":
        raise RuntimeError("expected Node v24.18.0")
    source = Path(FIXTURE).read_text(encoding="utf-8")
    ir = analyze(tmp, source)
    analyze(tmp, source.replace("!!cost", "!!unknownFee"), "TS2304")
    analyze(tmp, source.replace("quota -", "1 -"), "TS2365")
    analyze(tmp, source.replace("@param {boolean}", "@param {any}"), "ambiguous type")
    analyze(tmp, source.replace("!!cost", "!cost"), "TS2345")
    negatives = []
    for old, new in [("id === expected", "id == expected"),
                     ("quota -", "quota +")]:
        try:
            analyze(tmp, source.replace(old, new))
        except ValueError:
            negatives.append([old, new])
        else:
            raise RuntimeError("unexpected lowering")
    rows = list(domain())
    expected = list(map(reference, rows))
    plan = "[" + ", ".join(GUARDS[g] for g in ir["guards"]) + "]"
    lean = Path("tools/ml50_javascript.lean.in").read_text(encoding="utf-8").replace("-- LOWERED", plan)
    (tmp / "Check.lean").write_text(lean, encoding="utf-8")
    output = run(["lake", "env", "lean", "--run", str(tmp / "Check.lean"), str(tmp / "reverse.mjs")],
                 wire(rows)).splitlines()
    reverse = (tmp / "reverse.mjs").read_text(encoding="ascii")
    invalid = []
    for index, word in [(0, "invalid"), (1, "boolean"), (2, "null"), (2, "undef"), (3, "invalid"),
                        (3, "n0"), (3, "boolean"), (4, "invalid")]:
        row = [1, "b0", "b0", "one", 1]
        row[index] = word
        invalid.append(row)
    back = execute(tmp, reverse, rows + invalid)
    if back[len(rows):] != ["TypeError"] * len(invalid):
        raise RuntimeError("erasure guard failed")
    observations = dict(lean=output[-len(rows):], source=execute(tmp, source, rows), reverse=back[:len(rows)])
    for name, values in observations.items():
        if values != expected:
            raise RuntimeError("observation mismatch: " + name)
    mutants = []
    for old, new in [("=== undefined", "== undefined"), ("id === expected", "id == expected"),
                     ("!!cost", "cost != null"), ("quota -", "quota +"), (" >= 0n ?", " > 0n ?"),
                     ("active &&", "active ||"), ("BigInt(cost) >= 0n &&", "true &&"),
                     ("active &&", "BigInt(cost) >= 0n && active &&")]:
        if source.count(old) != 1:
            raise RuntimeError("ambiguous mutation")
        variant = source.replace(old, new)
        values = execute(tmp, variant, rows)
        if len(values) != len(rows):
            raise RuntimeError("truncated execution")
        i = next(i for i, v in enumerate(values) if v != expected[i])
        if execute(tmp, variant, [rows[i]]) != [values[i]]:
            raise RuntimeError("unstable witness")
        mutants.append(dict(change=[old, new], input=rows[i], expected=expected[i],
                            actual=values[i], sha256=sha(variant)))
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), node=version, seed=115, ir=ir,
                lean=run(["lake", "env", "lean", "--version"]).strip(), audit=output[:-len(rows)],
                observations=observations, inputs=rows, expected=expected, invalid=invalid,
                rejected=negatives, mutants=mutants, log=LOG, reverse=reverse, reverse_sha256=sha(reverse),
                generated_sha256=sha(lean), files={p: sha(Path(p).read_text(encoding="utf-8")) for p in
                    [FIXTURE, FRONTEND, AST, HARNESS, "tools/ml50_javascript.rb", "tools/ml50_javascript.py",
                     "tools/ml50_javascript.lean.in", "tools/ml50_native_process.py",
                     "formal/ML50/JavaScript.lean", "formal/ML50/Numeric.lean"]})


if __name__ == "__main__":
    if Path.cwd() != ROOT:
        raise RuntimeError("run from project root")
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace(str(tmp), "{tmp}").replace("\\", "/") for a in entry["argv"]]
        print(json.dumps(report))
