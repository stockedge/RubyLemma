"""Delphi-mode FPC settlement profile with a closed statement grammar."""
import json
import os
import random
import re
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, WSL, run, sha

FIXTURE = "test/fixtures/ml50/pascal120/settle.pas"
DRIVER = "tools/ml50_pascal_driver.pas"
NATIVE = "tools/ml50_pascal_native.py"
MIN, MAX = -(2**63), 2**63-1
INVALID = [[-1,1,0,1],[2,1,0,1],[1,-1,0,1],[1,3,0,1],[1,1,0,-32769],[1,1,0,32768]]
MUTANTS = [("Exit('nil')","Exit('blocked')"), ("[Regular, Premium]","[Premium]"),
           ("Tier = Premium","Tier = Regular"), ("Amount - 5","Amount - 6"),
           ("Amount + 9","Amount + 8"), ("Exit('zero')","Exit('nil')"),
           ("Net div","Net mod"), ("Net mod","Net div")]
RULES = [
    ("signature","PInvoice -> string","function Settle(P: PInvoice): string;"),
    ("variables","Int64,SmallInt","var Net, Residue: Int64; Share: SmallInt; begin"),
    ("nilCheck","Boolean","if P = nil then Exit('nil');"),
    ("membership","set of TLevel","if not (P^.Tier in [Regular, Premium]) then Exit('blocked');"),
    ("discount","Int64","if P^.Tier = Premium then Net := P^.Amount - 5"),
    ("charge","Int64","else Net := P^.Amount + 9;"),
    ("zero","SmallInt","if P^.Parts = 0 then Exit('zero');"),
    ("overflow","Boolean","if (Net = Low(Int64)) and (P^.Parts = -1) then Exit('overflow');"),
    ("tdiv","SmallInt","Share := Net div P^.Parts;"),
    ("tmod","Int64","Residue := Net mod P^.Parts;"),
    ("format","string","Result := IntToStr(Share) + ' ' + IntToStr(Residue) end;")]
TOKEN = re.compile(r"'[^'\n]*'|[A-Za-z][A-Za-z0-9]*|[0-9]+|:=|\S")
VALID = """function Valid(a,b,c:Int64):Boolean;
begin Result:=(a>=0) and (a<=1) and
  (b>=0) and (b<=2) and (c>=Low(SmallInt)) and (c<=High(SmallInt)) end;
"""


def read(path):
    return Path(path).read_text(encoding="utf-8")


def lower(source):
    if not source.isascii():
        raise ValueError("non-ASCII source")
    tokens = list(TOKEN.finditer(source))
    nodes = {}
    for op,typ,syntax in RULES:
        expected = TOKEN.findall(syntax)
        group,tokens = tokens[:len(expected)],tokens[len(expected):]
        texts = [t.group() for t in group]
        if texts != expected:
            raise ValueError(op)
        nodes[op] = dict(type=typ, span=[group[0].start(),group[-1].end()], tokens=texts)
    if tokens:
        raise ValueError("trailing statements")
    members = [t.lower() for t in nodes["membership"]["tokens"] if t in ("Regular","Premium")]
    return dict(profile="fpc322-settlement/1", nodes=nodes, members=members,
                discount=int(nodes["discount"]["tokens"][-1]), charge=int(nodes["charge"]["tokens"][-2]))


def cases():
    rows = [(present,tier,a,d) for present,tier in [(0,2),(1,0),(1,1),(1,2)]
            for a in [MIN,MIN+5,MIN+6,-32778,-32777,-16,-2,0,5,32758,32759,32772,32773,MAX-9,MAX]
            for d in [-32768,-3,-1,0,1,3,32767]]
    rng = random.Random(120)
    while len(rows) < 720:
        row = (1,rng.choice([1,2]),rng.randint(-1000000,1000000),rng.randint(-32768,32767))
        if row not in rows:
            rows.append(row)
    return rows


def oracle(row):
    present,tier,a,d = row
    if not present:
        return "nil"
    if tier == 0:
        return "blocked"
    n = a + (9 if tier == 1 else -5)
    if not MIN <= n <= MAX or (n == MIN and d == -1):
        return "overflow"
    if not d:
        return "zero"
    q = abs(n)//abs(d)
    if (n < 0) != (d < 0):
        q = -q
    return f"{q} {n-q*d}" if -32768 <= q <= 32767 else "range"


def wire(rows):
    return "".join(" ".join(map(str,r))+"\n" for r in rows)


def native(jobs):
    batch = dict(packages=os.getenv("ML50_FPC_PACKAGES", ".lake/fpc120" if WSL else ""),
                 jobs=[dict(program=read(DRIVER).replace("{FUNCTIONS}",program),data=wire(rows))
                       for program,rows in jobs])
    result = json.loads(run(WSL+["python3","-I","-B",NATIVE], json.dumps(batch)))
    lanes = []
    for item,job in zip(result["output"],batch["jobs"],strict=True):
        if item["source"] != sha(job["program"]):
            raise ValueError("compiled different program")
        values = item.pop("lines")
        item["observed"] = sha(json.dumps(values))
        lanes.append(values)
    return result,lanes


def verify(tmp):
    source = read(FIXTURE)
    ir = lower(source)
    members = ", ".join("."+k for k in ir["members"])
    plan = "⟨["+members+"], "+str(ir["discount"])+", "+str(ir["charge"])+"⟩"
    lean = read("tools/ml50_pascal.lean.in").replace("-- LOWERED",plan)
    check,output = tmp/"Check.lean",tmp/"reverse.pas"
    check.write_text(lean,encoding="utf-8")
    rows = cases()
    expected = list(map(oracle,rows))
    lines = run(["lake","env","lean","--run",str(check),str(output)],wire(rows)).splitlines()
    reverse = read(output)
    variants = [source.replace(a,b) for a,b in MUTANTS]
    for bad in variants+[source.replace("P^.Parts","P^.Unknown"),source+" begin end.",source.replace("SmallInt","Word")]:
        try:
            lower(bad)
        except ValueError:
            continue
        raise ValueError("accepted unreviewed program")
    jobs = [(VALID+source,rows+INVALID),(reverse,rows+INVALID)]+[(VALID+v,rows) for v in variants]
    compiler,lanes = native(jobs)
    if any(v[len(rows):] != ["guard"]*len(INVALID) for v in lanes[:2]):
        raise ValueError("guard bypass")
    observed = dict(lean=lines[-len(rows):],source=lanes[0][:len(rows)],reverse=lanes[1][:len(rows)])
    for lane,values in observed.items():
        if values != expected:
            i = next(i for i,v in enumerate(values) if v != expected[i])
            raise ValueError((lane,rows[i],values[i],expected[i]))
    mutants,replays = [],[]
    for change,v,values in zip(MUTANTS,variants,lanes[2:],strict=True):
        i = next(i for i,o in enumerate(values) if o != expected[i])
        mutants.append(dict(change=change,sha256=sha(v),input=rows[i],expected=expected[i],actual=values[i]))
        replays.append((VALID+v,[rows[i]]))
    replay,witnesses = native(replays)
    if witnesses != [[m["actual"]] for m in mutants]:
        raise ValueError("unstable witness")
    files = [FIXTURE,DRIVER,NATIVE,"tools/ml50_pascal.py","tools/ml50_pascal.rb","tools/ml50_pascal.lean.in",
             "tools/ml50_native_process.py","formal/ML50/Pascal.lean","formal/ML50/ExtendedIR.lean"]
    return dict(commit=run(["git","rev-parse","HEAD"]).strip(),compiler=compiler,replay=replay,ir=ir,
        delphi="unverified",lean=run(["lake","env","lean","--version"]).strip(),seed=120,
        inputs=rows,expected=expected,observations=observed,invalid=INVALID,mutants=mutants,
        audit=lines[:-len(rows)],log=LOG,reverse=reverse,reverse_sha256=sha(reverse),generated_sha256=sha(lean),
        files={p:sha(read(p)) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace("\\","/").replace(tmp.as_posix(),"{tmp}") for a in entry["argv"]]
        print(json.dumps(report))
