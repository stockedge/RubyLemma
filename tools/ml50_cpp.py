"""C++20 exhaustive value-record fee campaign. Run with python -I -B."""
import json
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "adapters/ml50/cpp")]
from ml50_native_process import WSL, LLVM, CLANG, LOG, run, sha
from fee import lower

FIXTURE = "test/fixtures/ml50/cpp112/fee.cpp"
FLAGS = ["-std=c++20", "-Wall", "-Wextra", "-Werror", "-pedantic-errors", "-O2", "-fexceptions"]
CXX = CLANG + ["--driver-mode=g++"]
GNU = ["g++", "-fsanitize=undefined", "-fno-sanitize-recover=all"]
COUNT = 256 * 256 * 2


def frontend(source):
    ast = run(WSL + CXX + FLAGS + ["-fsyntax-only", "-Xclang", "-ast-dump=json", "-x", "c++", "-"], source)
    return lower(json.loads(ast), source)


def inputs(k):
    return [k // 512, (k // 2) % 256, k % 2]


def reference(q, u, b):
    if q == 0:
        return "-9 21 2"
    base = q * u
    charge = 7 if b else 5 if base < 500 else 3
    return f"{base + charge} 21 0"


HEADER = r"""
static_assert(__CHAR_BIT__ == 8 && __INT_MAX__ == 2147483647);
extern "C" int printf(const char*, ...);
extern "C" int scanf(const char*, ...);
int main() {
    long long q, u, b;
    while (scanf("%lld%lld%lld", &q, &u, &b) == 3) {
"""
FORWARD = r"""
        int trace = 0, caught = 0;
        Order order{static_cast<unsigned char>(q), static_cast<unsigned char>(u), b != 0};
        int value = fee(order, trace, caught);
        printf("%d %d %d\n", value, trace, caught);
"""
REVERSE = r"""
        auto r = guarded(q, u, b);
        printf("%d %d %d\n", r.value, r.trace, r.caught);
"""


def execute(tmp, compiler, source, data, reverse=False):
    src, exe = (tmp / "main.cpp").as_posix(), (tmp / "main").as_posix()
    program = source + HEADER + (REVERSE if reverse else FORWARD) + "    }\n}\n"
    Path(src).write_text(program, encoding="ascii", newline="\n")
    run(WSL + compiler + FLAGS + [src, "-o", exe])
    return run(WSL + [exe], data).splitlines()


def encode(row):
    return " ".join(map(str, row)) + "\n"


def check(tmp):
    clang = run(WSL + CXX + ["--version"]).splitlines()[0].split("version ")[1].split()[0]
    gcc = run(WSL + ["g++", "-dumpfullversion"]).strip()
    if (gcc, clang) not in {("15.2.0", "21.1.8"), ("13.3.0", "18.1.3")}:
        raise RuntimeError(f"unreviewed G++/Clang++ pair {gcc}, {clang}")
    source = Path(FIXTURE).read_text(encoding="ascii")
    ir = frontend(source)
    for old, new in [("int& trace;", "int trace;"), ("qty *", "qty +"),
                     ("price(base)", "price(static_cast<unsigned>(base))"), ("== 0", "!= 0")]:
        try:
            frontend(source.replace(old, new))
        except ValueError:
            continue
        raise RuntimeError(f"accepted changed AST: {new}")
    for bad, label in [
        ("int& f() { int x = 1; return x; }", "-Wreturn-stack-address"),
        ("int f(long); int f(unsigned); int x = f(1);", "ambiguous"),
        ("int x = unknown;", "undeclared identifier")]:
        run(WSL + CXX + FLAGS + ["-fsyntax-only", "-x", "c++", "-"], bad, label)
    lifetime = "int main(){volatile int *p; {volatile int v=7; volatile int& r=v; p=&r;} return *p;}"
    fault = (tmp / "fault").as_posix()
    run(WSL + GNU + ["-std=c++20", "-O0", "-no-pie", "-fsanitize=address",
                     "-fsanitize-address-use-after-scope", "-x", "c++", "-", "-o", fault], lifetime)
    run(WSL + ["env", "ASAN_OPTIONS=detect_leaks=0", fault], diagnostic="stack-use-after-scope")
    plan = "⟨" + ", ".join(map(str, ir["plan"])) + "⟩"
    lean = Path("tools/ml50_cpp.lean.in").read_text(encoding="utf-8").replace("-- LOWERED", plan)
    (tmp / "Check.lean").write_text(lean, encoding="utf-8")
    lines = run(["lake", "env", "lean", "--run", str(tmp / "Check.lean"), str(tmp / "out.cpp")]).splitlines()
    reverse = (tmp / "out.cpp").read_text(encoding="ascii")
    data = "".join(encode(inputs(i)) for i in range(COUNT))
    expected = [reference(*inputs(i)) for i in range(COUNT)]
    observations = {}

    def compare(name, values):
        if values != expected:
            raise RuntimeError(f"{name} differs from fee specification")
        observations[name] = dict(count=len(values), sha256=sha("\n".join(values) + "\n"))

    compare("lean", lines[-COUNT:])
    invalid = [[-1, 0, 1], [256, 1, 0], [1, -1, 0], [0, 256, 1], [1, 1, -1], [1, 1, 2]]
    for name, compiler in [("clang++", CXX), ("g++", GNU)]:
        compare(name, execute(tmp, compiler, source, data))
        out = execute(tmp, compiler, reverse, data + "".join(map(encode, invalid)), True)
        compare(name + "_reverse", out[:COUNT])
        if out[COUNT:] != ["-10 0 0"] * len(invalid):
            raise RuntimeError("invalid width accepted")
    mutants = []
    for old, new in [(">= 500", "> 500"), ("== 0", "!= 0"), ("trace, 2", "trace, 3"),
                     ("caught = trace", "caught = 0"), ("price(base)", "price(static_cast<unsigned>(base))"),
                     ("order.qty * order.unit", "static_cast<unsigned char>(order.qty * order.unit)")]:
        variant = source.replace(old, new)
        values = execute(tmp, CXX, variant, data)
        if len(values) != COUNT:
            raise RuntimeError("truncated mutant")
        diffs = [i for i in range(COUNT) if values[i] != expected[i]]
        if not diffs:
            raise RuntimeError(f"undetected mutant: {new}")
        i = diffs[0]
        if execute(tmp, GNU, variant, encode(inputs(i))) != [values[i]]:
            raise RuntimeError("mutant witness did not replay")
        mutants.append(dict(change=[old, new], sha256=sha(variant), input=inputs(i),
                            expected=expected[i], actual=values[i], differences=len(diffs)))
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), clang=clang, gcc=gcc,
                lean=run(["lake", "env", "lean", "--version"]).strip(),
                ir=ir, inputs_sha256=sha(data), count=COUNT, observations=observations,
                audit=lines[:-COUNT], invalid=invalid, mutants=mutants, reverse=reverse,
                generated_sha256=sha(lean), lifetime_probe=lifetime, log=LOG,
                files={p: sha(Path(p).read_text(encoding="utf-8")) for p in
                       [FIXTURE, "tools/ml50_cpp.py", "tools/ml50_cpp.rb", "tools/ml50_native_process.py",
                        "adapters/ml50/cpp/fee.py", "adapters/ml50/cpp/fee.ast",
                        "tools/ml50_cpp.lean.in", "formal/ML50/CppFee.lean"]})


if __name__ == "__main__":
    if Path.cwd() != ROOT:
        raise RuntimeError("run from repository root")
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = check(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace(str(tmp), "{tmp}").replace(tmp.as_posix(), "{tmp}")
                             .replace(LLVM or "{llvm}", "{llvm}") for a in entry["argv"]]
        print(json.dumps(report))
