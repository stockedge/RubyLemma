"""Typed Swift decision and reference-sharing differential."""
import itertools
import json
import os
from pathlib import Path
import random
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"tools"))
from ml50_native_process import LOG, WSL, run, sha

FIXTURE = "test/fixtures/ml50/swift126/decision.swift"
DRIVER = "tools/ml50_swift_driver.swift"
NATIVE = "tools/ml50_swift_native.py"
SOURCE = "22b2935a466ee6ff84b520db5c2abcfeaf70a57421f33fb5bb2b008aabd64a15"
MIN,MAX = -2**63,2**63-1
GUARD = """
func valid(_ fields: [Substring]) -> (Int,Int,Int)? {
    guard fields.count == 3, let k = Int(fields[0]), (0...2).contains(k),
          let a = Int(fields[1]), let b = Int(fields[2]) else { return nil }
    return (k,a,b)
}
"""
MUTANTS = [('return "missing"','return "denied"'),('<= 500','< 500'),
           ('>= 0 &&','> 0 &&'),('reviewer: approved = copy.amount >= 0','reviewer: approved = copy.amount > 0'),
           ('visits += 1','visits += 2'),('var copy = original','var copy = Request(amount: amount, audit: Audit())'),
           ('&+ delta','&- delta'),(r'\(original.amount)',r'\(copy.amount)')]
BAD = [["var copy = original","let copy = original","cannot assign to property"],
       ["copy.audit.visits","copy.audit.count","has no member"],
       ["amount + delta",'amount + "1"',"cannot convert value"],
       ["guard let role","guard let _ = role","switch must be exhaustive"]]
INVALID = ["-1 1 1","3 1 1",f"0 {MIN-1} 0",f"1 {MAX+1} 0",f"2 1 {MIN-1}",f"1 1 {MAX+1}","1 2","2 0 1 3"]


def read(path):
    return Path(path).read_text(encoding="utf-8")


def native(**batch):
    batch["root"] = os.getenv("ML50_SWIFT_ROOT","/")
    argv = WSL+["python3","-I","-B",NATIVE]
    if os.getenv("ML50_SWIFT_DOCKER"):
        argv = ["docker","run","--rm","-i","--network=none","-v",str(ROOT)+":/repo:ro",
                "-w","/repo","ml50-swift126",*argv]
    return json.loads(run(argv,json.dumps(batch)))


def cases():
    rows = list(itertools.product(range(3),[MIN,MIN+1,-501,-1,0,1,499,500,501,MAX-1,MAX],
                                  [MIN,-1,0,1,500,MAX]))
    rng = random.Random(126)
    for _ in range(314):
        rows.append((rng.randrange(3),rng.randrange(MIN,MAX),rng.randint(-1000,1000)))
    return rows


def oracle(row):
    k,a,b = row
    total = a+b
    copy = (total-MIN)%(2**64)+MIN
    decision = "missing" if not k else f"{int(0<=copy and (k==2 or copy<=500))} {a} {copy} 1"
    return decision+" "+(str(total) if MIN<=total<=MAX else "trap")


def job(program,rows,opt,probe=False):
    data = [" ".join(map(str,row)) for row in rows]
    if probe:
        data.extend(INVALID)
    return dict(program=program,opt=opt,data="\n".join(data)+"\n",probe=probe)


def verify(tmp):
    source = read(FIXTURE)
    if sha(source)!=SOURCE:
        raise ValueError("unreviewed source")
    meta = native(source=source,bad=BAD)
    ir = meta.pop("ir")
    errors = meta.pop("errors")
    plan = "⟨"+", ".join(map(str,ir["plan"]))+"⟩"
    lean = read("tools/ml50_swift.lean.in").replace("-- LOWERED",plan)
    check,output = tmp/"Check.lean",tmp/"reverse.swift"
    check.write_text(lean,encoding="utf-8")
    rows = cases()
    expected = list(map(oracle,rows))
    lines = run(["lake","env","lean","--run",str(check),str(output)],
                "".join(" ".join(map(str,r))+"\n" for r in rows)).splitlines()
    reverse = read(output)
    variants = [source.replace(a,b) for a,b in MUTANTS]
    jobs = [job(p,rows,opt,True) for opt in ["-Onone","-O"] for p in (source+GUARD,reverse)]
    jobs += [job(v+GUARD,rows,"-Onone") for v in variants]
    runtime = native(driver=read(DRIVER),jobs=jobs)
    builds = runtime.pop("answers")
    if runtime != meta or any(r["program"]!=sha(j["program"]) for r,j in zip(builds,jobs,strict=True)):
        raise ValueError("inconsistent compiler or inputs")
    lanes = [r.pop("lines") for r in builds]
    traps = [[str(a),str(b),-4] for (_,a,b),v in zip(rows,expected) if v.endswith(" trap")]
    if not traps or any(r["signals"]!=traps for r in builds[:4]):
        raise ValueError("missing actual overflow trap")
    if any(v[len(rows):]!=["guard"]*len(INVALID) for v in lanes[:4]):
        raise ValueError("guard bypass")
    observed = dict(lean=lines[-len(rows):],source=lanes[0][:len(rows)],reverse=lanes[1][:len(rows)],
                    source_O=lanes[2][:len(rows)],reverse_O=lanes[3][:len(rows)])
    for lane,values in observed.items():
        if values!=expected:
            i = next(i for i,v in enumerate(values) if v!=expected[i])
            raise ValueError((lane,rows[i],values[i],expected[i]))
    mutants,replays = [],[]
    for change,v,values in zip(MUTANTS,variants,lanes[4:],strict=True):
        i = next(i for i,o in enumerate(values) if o!=expected[i])
        mutants.append(dict(change=change,sha256=sha(v),input=rows[i],actual=values[i],expected=expected[i]))
        replays.append(job(v+GUARD,[rows[i]],"-O"))
    replay = native(driver=read(DRIVER),jobs=replays)
    witnesses = replay.pop("answers")
    if replay!=meta or [w["lines"] for w in witnesses]!=[[m["actual"]] for m in mutants]:
        raise ValueError("unstable witness")
    files = [FIXTURE,DRIVER,NATIVE,"tools/ml50_swift.py","tools/ml50_swift.rb","tools/ml50_swift.lean.in",
             "tools/ml50_native_process.py","formal/ML50/Swift.lean","formal/ML50/GoFee.lean",
             "formal/ML50/ExtendedIR.lean"]
    return dict(commit=run(["git","rev-parse","HEAD"]).strip(),compiler=meta,ir=ir,builds=builds,
        replay=witnesses,rejected=errors,lean=run(["lake","env","lean","--version"]).strip(),
        seed=126,inputs=rows,expected=expected,observations=observed,invalid=INVALID,mutants=mutants,
        audit=lines[:-len(rows)],log=LOG,reverse=reverse,reverse_sha256=sha(reverse),generated_sha256=sha(lean),
        files={p:sha(read(p)) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace("\\","/").replace(tmp.as_posix(),"{tmp}") for a in entry["argv"]]
        print(json.dumps(report))
