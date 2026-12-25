"""GNU R 4.5.2 vector aggregation and warning replay."""
import json
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, WSL, run, sha

FIXTURE = "test/fixtures/ml50/r118/aggregate.R"
LIMIT = 2147483647
R_ROOT = os.getenv("ML50_WSL_R")
if WSL and not R_ROOT:
    R_ROOT = subprocess.check_output(WSL + ["realpath", ".lake/r118/runtime"], text=True, timeout=30).strip()
MUTANTS = [("x + y", "x - y"), ("x + y", "x + rev(y)"), ("na.rm = TRUE", "na.rm = FALSE"),
           ("sum(is.na(v))", "sum(!is.na(v))"), ("v[k]", "v[k+1L]"),
           ("is.na(z)", "is.nan(z)"), ("is.nan(z)", "is.na(z)"), ("sum(v,", "sum(abs(v),")]
FIELDS = {"sum(v, na.rm = TRUE)": "total", "sum(is.na(v))": "missing", "v[k]": "atIndex",
          "sum(is.na(z))": "absent", "sum(is.nan(z))": "nans"}


def native(mode, path, data="", error=None):
    prefix = ["env", "LC_ALL=C", "R_DEFAULT_PACKAGES=NULL"]
    if WSL:
        root = R_ROOT
        home = root + "/usr/lib/R"
        prefix += ["R_HOME="+home, "R_SHARE_DIR="+root+"/usr/share/R/share",
                   "LD_LIBRARY_PATH="+home+"/lib:"+root+"/usr/lib/x86_64-linux-gnu/blas", home+"/bin/exec/R"]
    else:
        prefix.append("R")
    return run(WSL + prefix + ["--vanilla", "--slave", "-f", "tools/ml50_r.R",
                               "--args", mode, Path(path).as_posix()], data, error).splitlines()


def lower(source):
    lines = native("lower", FIXTURE)
    plan = [FIELDS[x] for x in lines[:5]]
    types = dict(x="int32?[]", y="int32?[]", v="int32?[]", k="positive-int32", z="double?[]")
    spans = []
    for line in lines[5:]:
        a, b, c, d, token, _ = line.split("|")
        i, j, end, stop = map(int, [a,b,c,d])
        if i != end or source.splitlines()[i-1][j-1:stop] != token:
            raise ValueError(line)
        spans.append(dict(text=token, span=[i,j,end,stop], type=types.get(token, "syntax")))
    if not spans or not source.isascii():
        raise ValueError("invalid source")
    return dict(profile="r452-vector/1", fields=plan, nodes=spans, schema=types, op="recycledAdd")


def cases():
    yield [[], [1], 1, []]
    yield [[LIMIT, -LIMIT, None], [1,-1], 4, [None, "NaN", 1]]
    yield [[-LIMIT], [-1], 1, ["NaN"]]
    yield [[1,2,3], [1,2], 3, [None]]
    yield [[LIMIT]*8, [0], LIMIT, [0]]
    yield [[1], [], 1, [1]]
    rng = random.Random(118)
    def vector():
        return [rng.choice([None, LIMIT, -LIMIT, 0, 1, -1, rng.randint(-LIMIT, LIMIT)])
                for _ in range(rng.randrange(9))]
    for _ in range(506):
        yield [vector(), vector(), rng.randint(1,10),
               [rng.choice([None,"NaN",0,2.5,-1]) for _ in range(rng.randrange(9))]]


def show(x):
    return "_" if x is None else str(x)


def wire(row):
    return " ".join((",".join(map(show,v)) or "-") if isinstance(v,list) else str(v) for v in row)


def oracle(row):
    x,y,k,z = row
    short,long = sorted([len(x),len(y)])
    result = []
    overflow = False
    if short:
        for a,b in zip((x*long)[:long], (y*long)[:long]):
            n = None if None in (a,b) else a+b
            if n is not None and abs(n) > LIMIT:
                n,overflow = None,True
            result.append(n)
    return " ".join(map(show,[sum(i for i in result if i is not None), result.count(None),
        result[k-1] if k <= len(result) else None, z.count(None)+z.count("NaN"), z.count("NaN"),
        int(short != 0 and long % short != 0), int(overflow)]))


def verify(tmp):
    source = Path(FIXTURE).read_text(encoding="utf-8")
    ir = lower(source)
    rows = list(cases())
    expected = list(map(oracle, rows))
    data = "".join(wire(r)+"\n" for r in rows)
    plan = "["+", ".join("."+f for f in ir["fields"])+"]"
    lean = Path("tools/ml50_r.lean.in").read_text(encoding="utf-8").replace("-- LOWERED", plan)
    check, output = tmp/"Check.lean", tmp/"reverse.R"
    check.write_text(lean, encoding="utf-8")
    lines = run(["lake","env","lean","--run",str(check),str(output)], data).splitlines()
    observed = dict(lean=lines[-len(rows):], source=native("run",FIXTURE,data), reverse=native("run",output,data))
    for lane, values in observed.items():
        if len(values) != len(rows):
            raise ValueError((lane,len(values)))
        for i,v in enumerate(values):
            if v != expected[i]:
                raise ValueError((lane,rows[i],v,expected[i]))
    guards = native("guards",output)
    mutants = []
    for j,(a,b) in enumerate(MUTANTS):
        changed = source.replace(a,b)
        path = tmp/f"mutant{j}.R"
        path.write_text(changed)
        native("lower",path,error="unsupported AST")
        values = native("run",path,data)
        if len(values) != len(rows):
            raise ValueError("truncated mutation")
        i = next(i for i,v in enumerate(values) if v != expected[i])
        if native("run",path,wire(rows[i])+"\n") != [values[i]]:
            raise ValueError("unstable witness")
        mutants.append(dict(change=[a,b],sha256=sha(changed),input=rows[i],actual=values[i],expected=expected[i]))
    files = [FIXTURE,"tools/ml50_r.R","tools/ml50_r.py","tools/ml50_r.rb","tools/ml50_r.lean.in",
             "tools/ml50_native_process.py","formal/ML50/RVector.lean","formal/ML50/ExtendedIR.lean"]
    reverse = output.read_text(encoding="utf-8")
    return dict(commit=run(["git","rev-parse","HEAD"]).strip(), sdk="GNU R 4.5.2", ir=ir,
        lean=run(["lake","env","lean","--version"]).strip(), seed=118, inputs=rows, expected=expected,
        observations=observed, invalid=guards, mutants=mutants, audit=lines[:-len(rows)], log=LOG,
        reverse=reverse, reverse_sha256=sha(reverse), generated_sha256=sha(lean),
        files={p:sha(Path(p).read_text(encoding="utf-8")) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace("\\","/").replace(tmp.as_posix(),"{tmp}") for a in entry["argv"]]
            if WSL:
                entry["argv"] = [a.replace(R_ROOT, "{runtime}") for a in entry["argv"]]
        print(json.dumps(report))
