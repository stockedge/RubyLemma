"""Java 21 record, enum dispatch, null and checked-width reverse campaign."""
import json
import random
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, run, sha

FIXTURE = "test/fixtures/ml50/java113/Policy.java"
FRONTEND = "adapters/ml50/java/Analyze.java"
AST = "adapters/ml50/java/policy.ast"
JAVAC = ["javac", "--release", "21", "-encoding", "UTF-8", "-proc:none", "-Werror"]
JAVA = ["java", "-Duser.language=en", "-Dfile.encoding=UTF-8"]
IMAX, LMAX = 2**31 - 1, 2**63 - 1


def write(tmp, name, source):
    path = tmp / name
    path.write_bytes(source.encode())
    return str(path)


def lower(tmp, source, diagnostic=None):
    if not source.isascii() or "\\" in source:
        raise ValueError("unsupported source encoding or escape")
    path = write(tmp, "Policy.java", source)
    lines = run(JAVA + ["-cp", str(tmp), "Analyze", path, str(tmp)], diagnostic=diagnostic)
    if diagnostic:
        return
    nodes, shape, constants = [], [], []
    for line in lines.splitlines():
        start, end, kind, ty, symbol = line.split("\t")
        a, b = int(start), int(end)
        if not 0 <= a < b <= len(source):
            raise ValueError("missing source location")
        text = source[a:b]
        shape.append([kind, ty, symbol, text if kind in ("STRING_LITERAL", "MODIFIERS") else ""])
        if kind == "INT_LITERAL":
            if not text.isdecimal() or len(text) > 1 and text.startswith("0"):
                raise ValueError("only decimal plan values")
            constants.append(int(text))
        nodes.append(dict(kind=kind, type=ty, target=symbol, span=[a, b]))
    reviewed = [json.loads(line) for line in Path(AST).read_text(encoding="utf-8").splitlines()]
    if shape != reviewed or len(constants) != 4:
        raise ValueError("unsupported attributed tree")
    return dict(profile="java21-policy/1", plan=constants, nodes=nodes)


def cases():
    for present, role, name in [(0, 0, None), (1, -1, [65]*3), (1, 1, None), (1, -1, None)]:
        yield [present, role, name, IMAX, 0, LMAX]
    for role in [0, 1]:
        for name in [[], [0], [65, 66], [0xd83d, 0xde00], [0xd800, 0, 0xffff], [65, 0xd83d, 0xde00]]:
            for x, d, b in [(IMAX, -1, 0), (IMAX, 2, 0), (0, 1, LMAX),
                            (-2, 1, -LMAX-1), (-1, 0, 0), (-8, 3, 1),
                            (0, 2, 0), (-IMAX-1, -1, 0), (1, -3, -1)]:
                yield [1, role, name, x, d, b]
    rng = random.Random(113)
    for _ in range(384):
        yield [1, rng.randrange(2), [rng.randrange(65536) for _ in range(rng.randrange(10))],
               rng.randint(-IMAX-1, IMAX), rng.choice([0, 1, -1, 7, -7, rng.randint(-IMAX-1, IMAX)]),
               rng.choice([LMAX, -LMAX-1, rng.randint(-LMAX-1, LMAX)])]


def wire(row):
    p, r, name, *rest = row
    units = "_" if name is None else ",".join(map(str, name)) or "-"
    return " ".join(map(str, [p, r, units, *rest])) + "\n"


def signed(value, bits):
    sign = 1 << (bits - 1)
    return ((value & (2 * sign - 1)) ^ sign) - sign


def reference(row):
    present, role, name, x, d, b = row
    if not present or name is None or role == -1:
        return "NullPointerException"
    if len(name) < (3, 2)[role]:
        return "deny"
    if d == 0:
        return "ArithmeticException"
    n = signed(x + 1, 32)
    q = abs(n) // abs(d)
    score = signed(-q if (n < 0) != (d < 0) else q, 32)
    total = signed(b + score, 64)
    return f"{'deny' if total < 0 else 'allow'} {score} {total}"


HARNESS = """
final class Main {
    public static void main(String[] args) throws Exception {
        var reader = new java.io.BufferedReader(new java.io.InputStreamReader(System.in));
        String line;
        while ((line = reader.readLine()) != null) {
            var fields = line.split(" ");
            int p = Integer.parseInt(fields[0]), r = Integer.parseInt(fields[1]);
            StringBuilder text = new StringBuilder();
            if (!fields[2].equals("_") && !fields[2].equals("-"))
                for (String unit : fields[2].split(",")) text.append((char)Integer.parseInt(unit));
            String name = fields[2].equals("_") ? null : text.toString();
            long x = Long.parseLong(fields[3]), d = Long.parseLong(fields[4]), b = Long.parseLong(fields[5]);
            try {
                System.out.println(CALL);
            } catch (NullPointerException | ArithmeticException ex) {
                System.out.println(ex.getClass().getSimpleName());
            }
        }
    }
}
"""
CALL = "Policy.authorize(p == 0 ? null : new Policy.Request(r == -1 ? null : Policy.Role.values()[r], name, (int)x, (int)d, b))"


def execute(tmp, source, rows, reverse=False):
    call = "Policy.guarded(p,r,name,x,d,b)" if reverse else CALL
    with tempfile.TemporaryDirectory(dir=tmp) as directory:
        dest = Path(directory).resolve().relative_to(ROOT)
        path = write(dest, "Policy.java", source + HARNESS.replace("CALL", call))
        run(JAVAC + ["-classpath", str(dest), "-d", str(dest), path])
        return run(JAVA + ["-cp", str(dest), "Main"], "".join(map(wire, rows))).splitlines()


def verify(tmp):
    version = run(["javac", "-version"]).strip()
    runtime = run(["java", "--version"]).splitlines()[0]
    if version != "javac 21.0.12.1" or runtime.split()[1] != "21.0.12.1":
        raise RuntimeError(f"unexpected JDK: {version}, {runtime}")
    run(JAVAC + ["-d", str(tmp), FRONTEND])
    source = Path(FIXTURE).read_text(encoding="utf-8")
    ir = lower(tmp, source)
    lower(tmp, source.replace("r.points()", "r.unknown()"), "compiler.err.cant.resolve")
    lower(tmp, source.replace("int score", "boolean score"), "compiler.err.prob.found.req")
    rejected = []
    for old, new in [(" < ", " <= "), (" / ", " % "), ("long total", "double total"),
                     ("\"deny\"", "\"allow\""), ("return 3;", "return 2 + 1;")]:
        try:
            lower(tmp, source.replace(old, new))
        except ValueError:
            rejected.append([old, new])
        else:
            raise RuntimeError("unreviewed tree accepted")
    rows = list(cases())
    expected = list(map(reference, rows))
    if len(set(map(wire, rows))) < 490 or len(set(expected)) < 100:
        raise RuntimeError("insufficient domain")
    plan = "⟨" + ", ".join(map(str, ir["plan"])) + "⟩"
    lean = Path("tools/ml50_java.lean.in").read_text(encoding="utf-8").replace("-- LOWERED", plan)
    path = write(tmp, "Check.lean", lean)
    output = run(["lake", "env", "lean", "--run", path, str(tmp / "Reverse.java")],
                 "".join(map(wire, rows))).splitlines()
    reverse = (tmp / "Reverse.java").read_text(encoding="utf-8")
    invalid = []
    for i, n in [(0, -1), (0, 2), (1, -2), (1, 2), (3, IMAX+1), (3, -IMAX-2),
                 (4, IMAX+1), (4, -IMAX-2)]:
        row = [1, 0, [65, 66, 67], 1, 1, 0]
        row[i] = n
        invalid.append(row)
    back = execute(tmp, reverse, rows + invalid, True)
    if back[len(rows):] != ["guard"] * len(invalid):
        raise RuntimeError("erasure guard failed")
    observations = dict(lean=output[-len(rows):], source=execute(tmp, source, rows), reverse=back[:len(rows)])
    for name, observed in observations.items():
        if observed != expected:
            raise RuntimeError(f"disagreement: {name}")
    mutants = []
    for old, new in [(" < ", " <= "), (" / ", " % "), ("+ 1", "- 1"),
                     ("total >= 0", "total > 0"), ("return 2;", "return 3;"),
                     ("r.name().length()", "r.name().codePointCount(0, r.name().length())"),
                     ("+ score;", "- score;")]:
        changed = source.replace(old, new)
        values = execute(tmp, changed, rows)
        if len(values) != len(rows):
            raise RuntimeError("truncated native output")
        i = next(i for i, value in enumerate(values) if value != expected[i])
        if execute(tmp, changed, [rows[i]]) != [values[i]]:
            raise RuntimeError("unstable witness")
        mutants.append(dict(change=[old, new], input=rows[i], sha256=sha(changed),
                            expected=expected[i], actual=values[i]))
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), javac=version, java=runtime,
                lean=run(["lake", "env", "lean", "--version"]).strip(), ir=ir, seed=113,
                audit=output[:-len(rows)], observations=observations, expected=expected, inputs=rows,
                invalid=invalid, mutants=mutants, rejected=rejected, log=LOG, reverse=reverse,
                generated_sha256=sha(lean), reverse_sha256=sha(reverse),
                files={p: sha(Path(p).read_text(encoding="utf-8")) for p in
                       [FIXTURE, FRONTEND, AST, "tools/ml50_java.py", "tools/ml50_java.rb",
                        "tools/ml50_native_process.py", "tools/ml50_java.lean.in", "formal/ML50/JavaPolicy.lean"]})


if __name__ == "__main__":
    if Path.cwd() != ROOT:
        raise RuntimeError("run from repository root")
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace(str(tmp), "{tmp}").replace("\\", "/") for a in entry["argv"]]
        print(json.dumps(report))
