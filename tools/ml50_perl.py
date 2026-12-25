"""Perl 5.40 contextual validation. Never execute unreviewed input."""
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

FIXTURE = "test/fixtures/ml50/perl127/validate.pl"
DRIVER = "tools/ml50_perl_driver.pl"
NATIVE = "tools/ml50_perl_native.py"
SOURCE = "d4ad96df2e6a1b2b044968cfa4d1c27f1ca3085cf24f084ac2966a5e104dc6cd"
RAW = [None,"","0","00","-0","+0","1","01","-1","+1","1.0","1e0","1x","abc"," 1 ","2","-2","42","-42","9007199254740993"]
TARGETS = [*range(-15,16),42,-42,9007199254740993]
INVALID = [["99",1],["1",16],["1",-16],["1",None],[[],1],["0",{}],["1","01"]]
CHANGES = [("() : undef","() : 0"),("() : undef","(0) : undef"),('eq "$target"','== "$target"'),
           ("== $target","eq $target"),("$truth = $raw ?","$truth = defined($raw) ?"),
           ("$target >= 0","$target > 0"),("$valid, $text, $number","$valid, $number, $text"),
           ("$truth) : $valid","$truth) : $number")]


def read(path):
    return Path(path).read_text(encoding="utf-8")


def native(jobs):
    packages = os.getenv("ML50_PERL_PACKAGES",".lake/perl127" if WSL else "")
    argv = WSL+["python3","-I","-B",NATIVE]
    if os.getenv("ML50_PERL_DOCKER"):
        argv = ["docker","run","--rm","-i","--network=none","-v",str(ROOT)+":/repo:ro",
                "-w","/repo","ml50-perl127",*argv]
    return json.loads(run(argv,json.dumps(dict(packages=packages,jobs=jobs))))


# Significant PPI tokens in the closed validation grammar.
FORM = r'''use v5.40 ; use strict ; use warnings ; sub validate {
my ( $raw , $target ) = @_ ; my $many = wantarray ;
die "void\n" unless defined $many ;
return $many ? ( ) : undef unless defined $raw ;
my $text = $raw eq "$target" ? 1 : 0 ;
my $number = $raw == $target ? 1 : 0 ;
my $truth = $raw ? 1 : 0 ;
my $valid = $number && $text && $target >= 0 ? 1 : 0 ;
return $many ? ( $valid , $text , $number , $truth ) : $valid ; } 1 ;'''.split()


class UnsupportedForm(ValueError):
    pass


def lower(source,nodes,ops):
    for node in nodes:
        i,j = node["span"]
        if not source.splitlines()[i-1][j-1:].startswith(node["text"]):
            raise ValueError("incorrect token location")
    texts = [n["text"] for n in nodes]
    if texts != FORM:
        raise UnsupportedForm("unreviewed syntax or symbol")
    if sha(source)!=SOURCE:
        raise ValueError("unreviewed source")
    if not all([name,2] in ops for name in ["seq","eq","wantarray","defined"]):
        raise ValueError("unexpected context")
    minimum = int(texts[texts.index(">=")+1])
    ret = texts[texts.index("return",texts.index(">=")):]
    return dict(profile="perl540-validation/1",nodes=nodes,ops=ops,minimum=minimum,
                textFirst=ret.index("$text")<ret.index("$number"),
                signature=["Maybe String","IV64"],contexts=["scalar","list","void"])


def oracle(row):
    raw,target = row
    if raw is None:
        return "_|0||0|0|void"
    prefix = {"":0,"1x":1,"abc":0,"1.0":1,"1e0":1}
    number = prefix[raw] if raw in prefix else int(raw)
    w = int(raw in ("","abc","1x"))
    t = int(raw==str(target))
    a = int(number==target)
    ok = int(t and a and target>=0)
    return f"{ok}|4|{ok},{t},{a},{int(raw not in ('','0'))}|{w}|{w}|void"


def verify(tmp):
    source = read(FIXTURE)
    if sha(source)!=SOURCE:
        raise ValueError("unreviewed source")
    variants = [source.replace(a,b) for a,b in CHANGES]
    negative = variants+[source.replace("$raw eq","$missing eq"),source.replace("wantarray","caller")]
    trees = native([dict(mode="ops",source=source)]+[dict(mode="tree",source=s) for s in [source,*negative]])
    ir = lower(source,trees[1],trees[0])
    for changed,tokens in zip(negative,trees[2:],strict=True):
        try:
            lower(changed,tokens,trees[0])
        except UnsupportedForm:
            continue
        raise ValueError("unreviewed code accepted")
    plan = "⟨"+str(ir["minimum"])+", "+str(ir["textFirst"]).lower()+"⟩"
    lean = read("tools/ml50_perl.lean.in").replace("-- LOWERED",plan)
    check,output = tmp/"Check.lean",tmp/"reverse.pl"
    check.write_text(lean,encoding="utf-8")
    rows = list(itertools.product(RAW,TARGETS))
    random.Random(127).shuffle(rows)
    expected = list(map(oracle,rows))
    lines = run(["lake","env","lean","--run",str(check),str(output)],
                "".join(("_" if r is None else r)+"|"+str(n)+"\n" for r,n in rows)).splitlines()
    reverse = read(output)
    jobs = [dict(mode="source",source=source,rows=rows),dict(mode="reverse",source=reverse,rows=rows),
            dict(mode="guard",source=reverse,rows=INVALID)]
    lanes = native(jobs+[dict(mode="source",source=v,rows=rows) for v in variants])
    if lanes[2] != ["guard"]*len(INVALID):
        raise ValueError("guard failed")
    observed = dict(lean=lines[-len(rows):],source=lanes[0],reverse=lanes[1])
    for lane,values in observed.items():
        if len(values)!=len(rows):
            raise ValueError("truncated "+lane)
        if values!=expected:
            i = next(i for i,v in enumerate(values) if v!=expected[i])
            raise ValueError((lane,rows[i],values[i],expected[i]))
    mutants,replays = [],[]
    for change,v,values in zip(CHANGES,variants,lanes[3:],strict=True):
        if len(values)!=len(rows):
            raise ValueError("truncated mutation")
        i = next(i for i,o in enumerate(values) if o!=expected[i])
        mutants.append(dict(change=change,sha256=sha(v),input=rows[i],actual=values[i],expected=expected[i]))
        replays.append(dict(mode="source",source=v,rows=[rows[i]]))
    if native(replays)!=[[m["actual"]] for m in mutants]:
        raise ValueError("unstable witness")
    files = [FIXTURE,DRIVER,NATIVE,"tools/ml50_perl.py","tools/ml50_perl.rb","tools/ml50_perl.lean.in",
             "tools/ml50_native_process.py","formal/ML50/Perl.lean","formal/ML50/ExtendedIR.lean",
             "adapters/ml50/perl/packages.sha256"]
    return dict(commit=run(["git","rev-parse","HEAD"]).strip(),sdk="Perl 5.40.1 IV64 PPI 1.284",ir=ir,
        lean=run(["lake","env","lean","--version"]).strip(),seed=127,inputs=rows,expected=expected,
        observations=observed,invalid=INVALID,mutants=mutants,audit=lines[:-len(rows)],log=LOG,
        reverse=reverse,reverse_sha256=sha(reverse),generated_sha256=sha(lean),
        files={p:sha(read(p)) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace("\\","/").replace(tmp.as_posix(),"{tmp}") for a in entry["argv"]]
        print(json.dumps(report))
