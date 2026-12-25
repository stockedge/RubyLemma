"""C17 packet differential. Run with python -I -B from the project root."""
import json
import random
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "adapters/ml50/c"))
sys.path.insert(0, str(ROOT / "tools"))
from bounds import lower
from ml50_native_process import WSL, LLVM, CLANG, LOG, run, sha

FIXTURE = "test/fixtures/ml50/c111/lookup.c"
FLAGS = ["-std=c17", "-Wall", "-Wextra", "-Werror", "-pedantic-errors", "-O2"]
GCC = ["gcc", "-fsanitize=undefined,bounds", "-fno-sanitize-recover=all"]


def frontend(code):
    tree = run(WSL + CLANG + FLAGS + ["-fsyntax-only", "-Xclang", "-ast-dump=json", "-x", "c", "-"], code)
    return lower(json.loads(tree), code)


def domain():
    for i in [-2147483648, -1, 0, 1, 2, 3, 4, 2147483647]:
        for offset in [-2147483648, -511, -1, 0, 2147483137, 2147483138, 2147483647]:
            yield [255, 0, 128, 1, i, 255, offset, 4294967295]
    yield [1, 2, 3, 4, -1, 0, 0, 0]
    yield [1, 2, 3, 4, 4, 0, 0, 0]
    yield [255, 0, 0, 0, 0, 255, 2147483138, 0]
    yield [255, 0, 0, 0, 0, 255, -511, 4294967295]
    rng = random.Random(111)
    for _ in range(256):
        yield [*(rng.randrange(256) for _ in range(4)), rng.randrange(-1, 5), rng.randrange(256),
               rng.randrange(-2**31, 2**31), rng.randrange(2**32)]


def specification(row):
    a, b, c, d, i, delta, offset, seed = row
    if i not in range(4):
        return str(2**32)
    value = offset + (a, b, c, d)[i] + delta
    return str(2**32 + 1 if value >= 2**31 else (value + seed) & 0xffffffff)


HARNESS = r"""
_Static_assert(__CHAR_BIT__ == 8 && __INT_MAX__ == 2147483647 && sizeof(unsigned) == 4 &&
               ~0 == -1 && sizeof(long long) == 8, "unsupported ABI");
extern int scanf(const char *, ...);
extern int printf(const char *, ...);
int main(void) {
    long long a[4], i, d, o, s;
    while (scanf("%lld%lld%lld%lld%lld%lld%lld%lld", a,a+1,a+2,a+3,&i,&d,&o,&s)==8) {
        printf("%llu\n", CALL);
    }
    return 0;
}
"""
FORWARD = "lookup((struct Packet){{(unsigned char)a[0],(unsigned char)a[1],(unsigned char)a[2],(unsigned char)a[3]}},(int)i,(unsigned char)d,(int)o,(unsigned)s)"
REVERSE = "guarded(a,4,i,d,o,s)"


def wire(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows)


def native(tmp, compiler, source, rows, call=FORWARD):
    path = str(tmp / "test.c").replace("\\", "/")
    exe = str(tmp / "probe").replace("\\", "/")
    Path(path).write_text(source + HARNESS.replace("CALL", call), encoding="ascii", newline="\n")
    run(WSL + compiler + FLAGS + [path, "-o", exe])
    output = run(WSL + [exe], wire(rows)).splitlines()
    if len(output) != len(rows):
        raise RuntimeError("incomplete observations")
    return output


def fault_probes(tmp):
    # Observe the diagnostic, never an undefined expression's numeric result.
    cases = [
        ("volatile int x = 2147483647; return x + 1;", "signed integer overflow"),
        ("volatile int *p; { volatile int local = 3; p = &local; } return *p;",
         "stack-use-after-scope"),
        ("volatile int a[4] = {0}; volatile int i = 4; return a[i];", "out of bounds"),
    ]
    exe = (tmp / "fault").as_posix()
    for body, label in cases:
        program = "int main(void) { " + body + " }\n"
        run(WSL + GCC + ["-std=c17", "-O0", "-no-pie", "-fsanitize=address",
                        "-fsanitize-address-use-after-scope", "-x", "c", "-", "-o", exe], program)
        run(WSL + ["env", "LC_ALL=C", "ASAN_OPTIONS=detect_leaks=0", exe], diagnostic=label)
    return cases


def verify(tmp):
    gcc_version = run(WSL + ["gcc", "-dumpfullversion"]).strip()
    clang_version = run(WSL + CLANG + ["--version"]).splitlines()[0].split("version ")[1].split()[0]
    if (gcc_version, clang_version) not in {("15.2.0", "21.1.8"), ("13.3.0", "18.1.3")}:
        raise RuntimeError(f"unreviewed GCC/Clang pair {gcc_version}, {clang_version}")
    code = Path(FIXTURE).read_text(encoding="ascii")
    ir = frontend(code)
    for old, new in [("i >= 4", "i >= 3"), ("+ delta", "- delta"), ("int sum", "long sum"),
                     ("return seed", "return ~seed"), ("i < 0", "i < 1")]:
        try:
            frontend(code.replace(old, new))
        except ValueError:
            continue
        raise RuntimeError(f"unrecognized AST accepted: {new}")
    for bad, diagnostic in [
        ("int f(int i) { return i++ + i; }", "-Wunsequenced"),
        ("int *f(void) { int x; return &x; }", "-Wreturn-stack-address"),
        ("int f(void) { return missing; }", "undeclared identifier"),
        ("int f(void) { return 2147483647 + 1; }", "-Winteger-overflow")]:
        run(WSL + CLANG + FLAGS + ["-fsyntax-only", "-x", "c", "-"], bad, diagnostic)
    faults = fault_probes(tmp)
    rows = list(domain())
    expected = list(map(specification, rows))
    if len(set(map(tuple, rows))) < 300 or len(set(expected)) < 100:
        raise RuntimeError("insufficient domain")
    template = Path("tools/ml50_c.lean.in").read_text(encoding="utf-8")
    plan = "⟨" + ", ".join(map(str, ir["plan"])) + "⟩"
    lean = template.replace("-- LOWERED", plan)
    (tmp / "Check.lean").write_text(lean, encoding="utf-8")
    output = run(["lake", "env", "lean", "--run", str(tmp / "Check.lean"), str(tmp / "reverse.c")],
                 wire(rows)).splitlines()
    reverse = (tmp / "reverse.c").read_text(encoding="ascii")
    observations = {"lean": output[-len(rows):]}
    versions = {}
    for name, compiler in [("gcc", GCC), ("clang", CLANG)]:
        versions[name] = run(WSL + compiler + ["--version"]).splitlines()[0]
        observations[name] = native(tmp, compiler, code, rows)
        observations[name + "_reverse"] = native(tmp, compiler, reverse, rows, REVERSE)
    for name, values in observations.items():
        if values != expected:
            raise RuntimeError(f"mismatch in {name}")
    invalid = []
    for index, value in [(0, -1), (3, 256), (4, 2**31), (5, 256), (6, -2**31-1), (7, -1), (7, 2**32)]:
        row = [0] * 8
        row[index] = value
        invalid.append(row)
    guards = {}
    for name, compiler in [("gcc", GCC), ("clang", CLANG)]:
        guards[name] = {}
        for probe, call, inputs in [("range", REVERSE, invalid),
                                    ("short", "guarded(a,3,i,d,o,s)", [rows[0]]),
                                    ("null", "guarded(0,4,i,d,o,s)", [rows[0]])]:
            results = native(tmp, compiler, reverse, inputs, call)
            if results != ["4294967298"] * len(inputs):
                raise RuntimeError(f"erasure guard bypass: {name} {probe}")
            guards[name][probe] = results
    mutants = []
    for old, new in [("i >= 4", "i >= 3"), ("i < 0", "i <= 0"), ("offset >", "offset >="),
                     ("seed +", "seed -"), ("+ delta", "| delta")]:
        changed = code.replace(old, new)
        results = native(tmp, GCC, changed, rows)
        k = next(i for i, result in enumerate(results) if result != expected[i])
        if native(tmp, CLANG, changed, [rows[k]]) != [results[k]]:
            raise RuntimeError("cross-compiler replay failed")
        mutants.append(dict(change=[old, new], input=rows[k], expected=expected[k], actual=results[k],
                            sha256=sha(changed)))
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), versions=versions, faults=faults,
                lean=run(["lake", "env", "lean", "--version"]).strip(), seed=111,
                ir=ir, inputs=rows, expected=expected, observations=observations, invalid=invalid,
                audit=output[:-len(rows)], reverse=reverse, mutants=mutants, log=LOG, guards=guards,
                generated_sha256=sha(lean), reverse_sha256=sha(reverse),
                files={p: sha(Path(p).read_text(encoding="utf-8")) for p in
                       [FIXTURE, "adapters/ml50/c/bounds.py", "adapters/ml50/c/bounds.ast",
                        "tools/ml50_native_process.py", "tools/ml50_c.py", "tools/ml50_c.rb", "tools/ml50_c.lean.in", "formal/ML50/CBounds.lean",
                        "formal/ML50/Memory.lean"]})


if __name__ == "__main__":
    if Path.cwd() != ROOT:
        raise RuntimeError("run from project root")
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [arg.replace(str(tmp), "{tmp}").replace(tmp.as_posix(), "{tmp}")
                             .replace(LLVM or "{llvm}", "{llvm}") for arg in entry["argv"]]
        print(json.dumps(report))
