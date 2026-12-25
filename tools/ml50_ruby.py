"""CRuby, RBS and Prism replay for the two closed leave policies."""
from datetime import date, timedelta
import itertools
import json
import os
from pathlib import Path
import random
import shutil
import hashlib
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"tools"))
from ml50_native_process import LOG, run, sha

RUBY = os.getenv("ML50_CRUBY","ruby")
FIXTURE = "test/fixtures/ml50/ruby125/leave.rb"
SIG = FIXTURE+"s"
DRIVER = "tools/ml50_ruby_driver.rb"
POLICY = "test/fixtures/ml50/policy/policy.rb"
CHANGES = [("amount <= 500","amount < 500"),("    true\n","    false\n"),
           ("(last - first).to_i + 1","(last - first).to_i"),("!enabled","enabled.nil?"),
           ("amount / 10","amount.quo(10).truncate"),("amount >= 500","amount > 500"),
           ("available - days","available + days"),("total, used)","total, 0)")]


def read(path):
    return Path(path).read_text(encoding="utf-8")


def execute(mode,*args,data=None):
    return run([RUBY,DRIVER,mode,*map(str,args)],json.dumps(data) if data is not None else "")


def cases():
    spans = [(10,0,2000,2,28,2000,3,1),(2,0,2100,2,28,2100,3,1),
             (5,4,2024,2,29,2024,2,29),(2,3,2024,1,1,2024,1,1),
             (3,0,2023,12,31,2024,1,2),(4,0,2024,2,1,2024,1,31),
             (20,5,2024,1,1,2024,1,16)]
    charges = [-2**130-1,-11,-10,-1,0,1,499,500,501,1000,2**63,2**130+1]
    for manager,flag,span,n in itertools.product(range(2),range(5),spans,charges):
        yield [manager,flag,*span,n]
    rng = random.Random(125)
    for _ in range(256):
        first = date(1800,1,1)+timedelta(days=rng.randrange(180000))
        last = first+timedelta(days=rng.randrange(-3,25))
        yield [rng.randrange(2),rng.randrange(5),rng.randrange(31),rng.randrange(25),
               first.year,first.month,first.day,last.year,last.month,last.day,rng.randint(-2**160,2**160)]


def oracle(row):
    m,f,t,u,y,a,b,z,c,d,n = row
    days = (date(z,c,d)-date(y,a,b)).days+1
    left = max(0,t-u)
    ok = f>=2 and 1<=days<=left
    grant = ok and (m==1 or n<=500)
    return " ".join(map(str,[int(ok),int(grant),days,left-days if grant else left,n//10+(3 if n>=500 else 5)]))


def rubycore(tmp,source,numbers):
    ext = ".exe" if os.name == "nt" else ""
    cli = Path(os.getenv("ML50_LEAN_RUBY",".lake/build/bin/lean_ruby"+ext)).resolve()
    core = Path(os.getenv("RUBYCORE_BIN","vendor/ruby-lean/ruby-lean/.lake/build/bin/rubycore"+ext)).resolve()
    os.environ["RUBYCORE_BIN"] = str(core)
    path = tmp/"core.rb"
    program = source.split("module LeaveQuote")[0]
    program += "".join(f"puts({n} / 10)\n" for n in numbers)
    program += 'puts(0 ? 1 : 0)\nempty = ""\nputs(empty ? 1 : 0)\nputs(nil ? 1 : 0)\nputs(false ? 1 : 0)\n'
    program += "puts(Employee.new.approve?(501))\nputs(Manager.new.approve?(501))\n"
    path.write_text(program,encoding="ascii",newline="\n")
    expected = "".join(f"{n//10}\n" for n in numbers)+"1\n1\n0\n0\nfalse\ntrue\n"
    actual = run([RUBY,str(path)])
    envelope = json.loads(run([str(cli),"import-ruby-dynamic","--source",str(path),
                               "--ruby",shutil.which(RUBY),"--fuel","100000","--run"]))
    if (envelope["timed_out"] is not False or envelope["exception"] is not None or
            envelope["stdout"] != expected or actual != expected):
        raise ValueError("RubyCore migration disagreement")
    return dict(source=sha(program),stdout=sha(actual),count=len(actual.splitlines()),
                cli=hashlib.sha256(cli.read_bytes()).hexdigest(),core=hashlib.sha256(core.read_bytes()).hexdigest())


def verify(tmp):
    source = read(FIXTURE)
    ir = json.loads(execute("parse"))
    plan = "⟨"+", ".join(map(str,ir["plan"]))+"⟩"
    lean = read("tools/ml50_ruby.lean.in").replace("-- LOWERED",plan)
    check,output = tmp/"Check.lean",tmp/"reverse.rb"
    check.write_text(lean,encoding="utf-8")
    rows = list(cases())
    expected = list(map(oracle,rows))
    lines = run(["lake","env","lean","--run",str(check),str(output)],
                "".join(" ".join(map(str,r))+"\n" for r in rows)).splitlines()
    reverse = read(output)
    observed = dict(lean=lines[-len(rows):],source=execute("run",FIXTURE,data=rows).splitlines(),
                    reverse=execute("run",output,data=rows).splitlines())
    for lane,values in observed.items():
        if len(values)!=len(rows):
            raise ValueError(("truncated",lane))
        if values!=expected:
            i = next(i for i,v in enumerate(values) if v!=expected[i])
            raise ValueError((lane,rows[i],values[i],expected[i]))
    guards = json.loads(execute("guards",output))
    numbers = sorted(set(r[-1] for r in rows))
    migration = json.loads(execute("ir",data=numbers))
    if migration != [[n,n//10,n//10,n//10] for n in numbers]:
        raise ValueError("legacy, LIR or CRuby disagreement")
    core = rubycore(tmp,source,numbers)
    policy = run([RUBY,POLICY])
    if len(policy.splitlines())!=5015 or any(execute("policy",p)!=policy for p in [FIXTURE,output]):
        raise ValueError("shared policy disagreement")
    bad = tmp/"leave.rb"
    sig = tmp/"leave.rbs"
    sig.write_text(read(SIG).replace("Integer amount","String amount"))
    rejected = [execute("reject",FIXTURE,sig).strip()]
    for body in ["policy.public_send(:approve?, amount)","raise(ArgumentError)","policy.missing(amount)"]:
        bad.write_text(source.replace("policy.approve?(amount)",body))
        rejected.append(execute("reject",bad,SIG).strip())
    mutants = []
    for a,b in CHANGES:
        changed = source.replace(a,b)
        bad.write_text(changed)
        values = execute("run",bad,data=rows).splitlines()
        if len(values)!=len(rows):
            raise ValueError("truncated mutation")
        i = next(i for i,v in enumerate(values) if v!=expected[i])
        if execute("run",bad,data=[rows[i]]).splitlines()!=[values[i]]:
            raise ValueError("unstable witness")
        mutants.append(dict(change=[a,b],sha256=sha(changed),input=rows[i],actual=values[i],expected=expected[i]))
    files = [FIXTURE,SIG,DRIVER,POLICY,"import_examples/paid_leave.rb","import_examples/paid_leave.rbs",
             "tools/ml50_ruby.py","tools/ml50_ruby.rb","tools/ml50_ruby.lean.in","tools/ml50_native_process.py",
             "formal/ML50/RubyLeave.lean","formal/ML50/ExtendedIR.lean","formal/ML50/Semantics.lean",
             "formal/ML50/Profiles.lean","adapters/ml50/ruby/adapter.rb","lib/ml50/adapters.rb","lib/ml50/adapter_sdk.rb"]
    return dict(commit=run(["git","rev-parse","HEAD"]).strip(),sdk=run([RUBY,"-v"]).strip(),ir=ir,
        versions=dict(prism="1.8.2",rbs="3.10.0",date="3.5.1"),migration=migration,rubycore=core,rejected=rejected,
        policy=dict(issue=95,count=5015,sha256=sha(policy)),lean=run(["lake","env","lean","--version"]).strip(),
        seed=125,inputs=rows,expected=expected,observations=observed,invalid=guards,mutants=mutants,
        audit=lines[:-len(rows)],log=LOG,reverse=reverse,reverse_sha256=sha(reverse),generated_sha256=sha(lean),
        files={p:sha(read(p)) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace("\\","/").replace(tmp.as_posix(),"{tmp}") for a in entry["argv"]]
        print(json.dumps(report))
