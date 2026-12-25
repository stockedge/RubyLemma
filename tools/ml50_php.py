"""Typed authorization via PHP-Parser 5.7.0 and PHP CLI 8.5.4."""
import itertools
import json
import os
from pathlib import Path
import random
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, WSL, run, sha

FIXTURE = "test/fixtures/ml50/php122/fee.php"
NATIVE = "tools/ml50_php_native.py"
AST = "81db48c8faab1d261261f8aa527587c9c03cbe47e86dfa18b8a62aac89952b75"
SOURCE = "ddb5e1f2609409551dff77f6762ff9d5fe5cc522bee9b4797cc75b3e2054a1bb"
TOKENS = [None,0,"0",1,"1","01","",2,"abc"]
KEYS = [1,"1","01",0,"0","+1","00",2]
MIN, MAX = -2**63, 2**63-1
MUTANTS = [("strict_types=1","strict_types=0"),("$token === null","$token == null"),
           ("$token == 0","$token === 0"),("$token !== 1","$token != 1"),
           ('1 => 7','1 => 8'),('"01" => 11','"1" => 11'),
           ("$base + $extra","$base - $extra"),("$token == null","$token === null")]
INVALID = [[[],1,1],[1,False,1],[0,1,None],[1,1,1.5],["12",1,1],[1,"+1",0],[1,1,"2"]]


def read(path):
    return Path(path).read_text(encoding="utf-8")


def native(jobs):
    batch = dict(packages=os.getenv("ML50_PHP_PACKAGES",".lake/php122"),jobs=jobs)
    command = WSL+["python3","-I","-B",NATIVE]
    if os.getenv("ML50_PHP_DOCKER"):
        command = ["docker","run","--rm","-i","--network=none","-v",str(ROOT)+":/repo:ro",
                   "-w","/repo","ml50-php122",*command]
    report = json.loads(run(command,json.dumps(batch)))
    return report.pop("answers"),report


def lower(source,parsed):
    if parsed["sha256"] != AST or sha(source) != SOURCE:
        raise ValueError("unreviewed syntax, type or symbol")
    directive,charge,auth,compare = parsed["ast"]
    nodes = []
    for function in (charge,auth,compare):
        for stmt in function["stmts"]:
            attr = stmt["attributes"]
            a,b = attr["startFilePos"],attr["endFilePos"]+1
            nodes.append(dict(function=function["name"]["name"],type=function["returnType"]["name"],
                              op=stmt.get("cond",stmt)["nodeType"],span=[a,b],source=source[a:b]))
    items = auth["stmts"][0]["expr"]["expr"]["items"]
    fields = [[i["key"]["value"],i["value"]["value"]] for i in items]
    return dict(profile="php854-fee/1",ast_sha256=AST,strict=directive["declares"][0]["value"]["value"],
                fields=fields,nodes=nodes,
                signatures=[source[f["attributes"]["startFilePos"]:f["stmts"][0]["attributes"]["startFilePos"]].strip()
                            for f in (charge,auth,compare)])


def cases():
    bases = [MIN,-1,0,MAX-11,MAX-10,MAX-7,MAX-6,MAX-3,MAX-2,MAX,"10",10.0,None,True]
    rows = list(itertools.product(bases,TOKENS,KEYS))
    rng = random.Random(122)
    for _ in range(256):
        rows.append((rng.randint(MIN,MAX),1,rng.choice(KEYS[:5])))
    return rows


def oracle(row):
    base,token,key = row
    flags = "1:1" if token is None else "1:0" if token in (0,"") else "0:0"
    extra = {1:7,"1":7,"01":11,0:3,"0":3}.get(key)
    if token is None:
        result = "missing"
    elif token in (0,"0"):
        result = "revoked"
    elif token != 1:
        result = "denied"
    elif extra is None:
        result = "unpriced"
    elif type(base) is not int:
        result = "type-error"
    elif base > MAX-extra:
        result = "overflow"
    else:
        result = "paid:"+str(base+extra)
    return flags+" "+result


def wire(row):
    a,t,k = row
    return f"{a if type(a) is int else '_'} {TOKENS.index(t)} {KEYS.index(k)}\n"


def verify(tmp):
    source = read(FIXTURE)
    variants = [source.replace(a,b) for a,b in MUTANTS]
    negative = variants+[source.replace("int $base","float $base"),source.replace("array_key_exists","missing_fn")]
    parsed,compiler = native([dict(program=s,mode="parse") for s in [source,*negative]])
    ir = lower(source,parsed[0])
    for bad,tree in zip(negative,parsed[1:],strict=True):
        try:
            lower(bad,tree)
        except ValueError:
            continue
        raise ValueError("unsupported AST accepted")
    plan = "⟨"+", ".join(str(v) for _,v in ir["fields"])+"⟩"
    lean = read("tools/ml50_php.lean.in").replace("-- LOWERED",plan)
    check,output = tmp/"Check.lean",tmp/"reverse.php"
    check.write_text(lean,encoding="utf-8")
    rows = cases()
    expected = list(map(oracle,rows))
    lines = run(["lake","env","lean","--run",str(check),str(output)],"".join(map(wire,rows))).splitlines()
    reverse = read(output)
    jobs = [dict(program=source,mode="source",rows=rows),dict(program=reverse,mode="reverse",rows=rows),
            dict(program=reverse,mode="guard",rows=INVALID)]
    lanes,runtime = native(jobs+[dict(program=v,mode="source",rows=rows) for v in variants])
    if compiler != runtime or lanes[2] != ["guard"]*len(INVALID):
        raise ValueError("invalid runtime or guard result")
    observations = dict(lean=lines[-len(rows):],source=lanes[0],reverse=lanes[1])
    for lane,values in observations.items():
        if values != expected:
            i = next(i for i,v in enumerate(values) if v != expected[i])
            raise ValueError((lane,rows[i],values[i],expected[i]))
    mutants,replays = [],[]
    for change,v,values in zip(MUTANTS,variants,lanes[3:],strict=True):
        i = next(i for i,o in enumerate(values) if o != expected[i])
        mutants.append(dict(change=change,sha256=sha(v),input=rows[i],expected=expected[i],actual=values[i]))
        replays.append(dict(program=v,mode="source",rows=[rows[i]]))
    witnesses,replay = native(replays)
    if replay != compiler or witnesses != [[m["actual"]] for m in mutants]:
        raise ValueError("unstable witness")
    files = [FIXTURE,NATIVE,"tools/ml50_php_ast.php","tools/ml50_php_driver.php","tools/ml50_php.py",
             "tools/ml50_php.rb","tools/ml50_php.lean.in","tools/ml50_native_process.py",
             "formal/ML50/Php.lean","formal/ML50/ExtendedIR.lean"]
    return dict(commit=run(["git","rev-parse","HEAD"]).strip(),compiler=compiler,ir=ir,
        rejected=[p["sha256"] for p in parsed[1:]],lean=run(["lake","env","lean","--version"]).strip(),
        seed=122,inputs=rows,expected=expected,observations=observations,invalid=INVALID,mutants=mutants,
        audit=lines[:-len(rows)],log=LOG,reverse=reverse,reverse_sha256=sha(reverse),generated_sha256=sha(lean),
        files={p:sha(read(p)) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace("\\","/").replace(tmp.as_posix(),"{tmp}") for a in entry["argv"]]
        print(json.dumps(report))
