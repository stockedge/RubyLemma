"""Go 1.22 typed fee slice. Observe both actual int widths."""
import itertools
import json
import os
from pathlib import Path
import random
import re
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, run, sha

FIXTURE = "test/fixtures/ml50/go123/fee.go"
DRIVER = "tools/ml50_go_driver.go"
POLICY = "test/fixtures/ml50/policy/policy.go"
FRONT = "adapters/ml50/go123"
GO = os.getenv("ML50_GO") or os.getenv("GO_BIN") or "go"
EXT = ".exe" if os.name == "nt" else ""
ARCH = {32:"386",64:"amd64"}
SOURCE = "5cfd967e7b818ca00db6e52d3ed76b82040219e3fc3d3c75a8022772811f8360"
SSA = "b6f0b08959e1e310fedec5cc80f733123cdbd4d00bbf5a531da81c44cdc66ccf"
GUARD = """
func Valid(k int, b,d int64) bool {
    if k < 0 || k > 4 { return false }
    const top = int64(^uint(0) >> 1)
    return b >= -top-1 && b <= top && d >= -top-1 && d <= top
}
"""
MUTANTS = [('return "absent"', 'return "invalid"'), ('return "invalid"', 'return "denied"'),
           ('!account.Active','account.Active'), ('left[1] += 7','left[0] += 7'),
           ('ledger[1:]','ledger[0:]'), ('+= 7','+= 8'), ('net / parts','net % parts'),
           ('net % parts','net / parts')]
BAD = [("account.Active","account.Missing","undefined"),("+= 7",'+= "7"',"mismatched types"),
       ("actor any","actor interface{}","unsupported"),("ledger[1:]","ledger[2:]","unsupported")]


def read(path):
    return Path(path).read_text(encoding="utf-8")


def lower(source, frontend, path, width):
    d = json.loads(run([str(frontend),str(path),ARCH[width]]))
    if d["bits"] != width or sha(source) != SOURCE or sha(json.dumps(d["blocks"],separators=(",",":"))) != SSA:
        raise ValueError("unsupported")
    for n in d["nodes"]:
        if source[n["Start"]:n["End"]] != n["Text"]:
            raise ValueError("bad span")
    body = d["blocks"][-1]
    def operand(pattern):
        value, = [int(m[1]) for op in body if (m:=re.fullmatch(pattern,op))]
        return value
    d["extra"] = operand(r"t15 \+ (\d+):int")
    d["left"] = int(next(n["Text"][5:-1] for n in d["nodes"] if n["Text"].startswith("left[")))
    d["right"] = operand(r"slice t11\[(\d+):int:\]")+operand(r"&t13\[(\d+):int\]")
    return d


def cases(width):
    limit = 1 << (width-1)
    rows = list(itertools.product([width], range(5),
        [-limit,-limit+1,-14,-8,-7,0,1,limit-8,limit-7,limit-1],[-limit,-3,-1,0,1,3,limit-1]))
    rng = random.Random(123+width)
    for _ in range(162):
        rows.append((width,4,rng.randrange(-limit,limit),rng.choice([-7,2,5,0,limit-1])))
    return rows


def guards(width):
    invalid = [(width,k,0,1) for k in [-1,5]]
    if width == 32:
        for n in [-2147483649,2147483648]:
            invalid += [(width,4,n,1),(width,4,0,n)]
    return invalid


def oracle(row):
    width,k,b,d = row
    if k != 4:
        return ["absent","invalid","invalid","denied"][k]+" 0 0 0"
    if d == 0:
        return "panic-divzero"
    half = 1 << (width-1)
    n = b+7
    if n >= half:
        n -= 2*half
    q = abs(n)//abs(d)
    if (n<0) != (d<0):
        q = -q
    return f"paid {-half if q == half else q} {n-q*d} {n}"


def native(tmp,program,rows,policy=None):
    (tmp/"fee.go").write_text(program, encoding="utf-8",newline="\n")
    binary = tmp/("quote"+EXT)
    values = []
    for bits,arch in ARCH.items():
        selected = [r for r in rows if r[0]==bits]
        if not selected:
            continue
        os.environ["GOARCH"] = arch
        run([GO,"build","-trimpath","-o",str(binary),str(tmp/"main.go"),str(tmp/"fee.go")])
        calls = selected+guards(bits)
        data = str(len(calls))+"\n"+"".join(f"{k} {b} {d}\n" for _,k,b,d in calls)
        lane = run([str(binary)],data).splitlines()
        LOG[-1].update(arch=arch,program=sha(program),stdin=sha(data))
        if policy is not None:
            bridge = run([str(binary),"policy"])
            if bridge != policy:
                raise ValueError(("policy disagreement",arch))
        if len(lane) != len(calls)+1 or lane[0] != str(bits) or lane[len(selected)+1:] != ["guard"]*len(guards(bits)):
            raise ValueError(("width, guard or count",arch,lane[:2],lane[-6:]))
        values += lane[1:1+len(selected)]
    return values


def verify(tmp):
    os.environ.update(GOTOOLCHAIN="local",GOARCH="amd64",CGO_ENABLED="0",GOMAXPROCS="2",GOWORK="off")
    version = run([GO,"version"]).strip()
    if not version.startswith("go version go1.22.12 "):
        raise ValueError(version)
    frontend = tmp/("lower"+EXT)
    run([GO,"build","-trimpath","-mod=readonly","-o",str(frontend.resolve()),"."],cwd=ROOT/FRONT)
    source = read(FIXTURE)
    path = tmp/"input.go"
    path.write_text(source,encoding="utf-8",newline="\n")
    typed = [lower(source,frontend,path,w) for w in ARCH]
    if typed[0]["blocks"] != typed[1]["blocks"] or typed[0]["nodes"] != typed[1]["nodes"]:
        raise ValueError("architecture-dependent lowering")
    ir = dict(profile="go122-fee/1",widths=[t["bits"] for t in typed],nodes=typed[0]["nodes"],
              blocks=typed[0]["blocks"],plan=[typed[0][k] for k in ("extra","left","right")])
    for a,b,error in BAD:
        bad = source.replace(a,b)
        path.write_text(bad,encoding="utf-8",newline="\n")
        if error != "unsupported":
            run([str(frontend),str(path),"amd64"],diagnostic=error)
        else:
            try:
                lower(bad,frontend,path,64)
            except ValueError as exc:
                if str(exc) == error:
                    continue
                raise
            raise ValueError("unreviewed program accepted")
    plan = "⟨"+", ".join(map(str,ir["plan"]))+"⟩"
    lean = read("tools/ml50_go.lean.in").replace("-- LOWERED",plan)
    check,output = tmp/"Check.lean",tmp/"reverse.go"
    check.write_text(lean,encoding="utf-8")
    rows = cases(32)+cases(64)
    expected = list(map(oracle,rows))
    lines = run(["lake","env","lean","--run",str(check),str(output)],
                "".join(" ".join(map(str,r))+"\n" for r in rows)).splitlines()
    reverse = read(output)
    shutil.copyfile(DRIVER,tmp/"main.go")
    policy = run([GO,"run","-trimpath",POLICY])
    if len(policy.splitlines()) != 5015:
        raise ValueError("incomplete policy reference")
    observed = dict(lean=lines[-len(rows):],source=native(tmp,source+GUARD,rows,policy),
                    reverse=native(tmp,reverse,rows,policy))
    for lane,values in observed.items():
        if values != expected:
            i = next(i for i,v in enumerate(values) if v!=expected[i])
            raise ValueError((lane,rows[i],values[i],expected[i]))
    mutants = []
    for a,b in MUTANTS:
        v = source.replace(a,b)
        values = native(tmp,v+GUARD,rows)
        indices = [next(i for i,r in enumerate(rows) if r[0]==w and values[i]!=expected[i]) for w in ARCH]
        if native(tmp,v+GUARD,[rows[i] for i in indices]) != [values[i] for i in indices]:
            raise ValueError("unstable witness")
        i,j = indices
        mutants.append(dict(change=[a,b],sha256=sha(v),input=rows[i],expected=expected[i],actual=values[i],
                            amd64=dict(input=rows[j],expected=expected[j],actual=values[j])))
    files = [FIXTURE,DRIVER,POLICY,"tools/ml50_go.py","tools/ml50_go.rb","tools/ml50_go.lean.in",
             "tools/ml50_native_process.py","formal/ML50/GoFee.lean","formal/ML50/ExtendedIR.lean",
             FRONT+"/go.mod",FRONT+"/go.sum",FRONT+"/main.go"]
    return dict(commit=run(["git","rev-parse","HEAD"]).strip(),sdk=version,ir=ir,rejected=BAD,
        policy=dict(issue=95,count=5015,sha256=sha(policy)),
        lean=run(["lake","env","lean","--version"]).strip(),seed=123,inputs=rows,expected=expected,
        observations=observed,invalid=guards(32)+guards(64),mutants=mutants,audit=lines[:-len(rows)],log=LOG,
        reverse=reverse,reverse_sha256=sha(reverse),generated_sha256=sha(lean),
        files={p:sha(read(p)) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace("\\","/").replace(tmp.resolve().as_posix(),"{tmp}").replace(tmp.as_posix(),"{tmp}") for a in entry["argv"]]
        print(json.dumps(report))
