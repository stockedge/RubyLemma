"""Closed SB3 score project replay on the official Scratch VM web bundle."""
import html
import itertools
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, run, sha

FIXTURE = "test/fixtures/ml50/scratch121/project.json"
DRIVER = "tools/ml50_scratch_driver.js"
BUNDLE = Path(os.getenv("ML50_SCRATCH_VM", ".lake/scratch121/package/dist/web/scratch-vm.js")).resolve()
BUNDLE_SHA = "749129c753a9d6fd48ecbcde879caddda74f97dbd226607307c6c2d5a5b0d9fa"
SOURCE_SHA = "085eeee6547edf5ed6f4a3266aae2447ab0615adf2c0f0d05944c5552f1016ae"
MUTANTS = [("operator_add", "operator_subtract"),("operator_gt", "operator_lt"),
           ("event_broadcastandwait", "event_broadcast"),('"10"\n','"11"\n'),
           ('"4",\n            "-2"', '"5",\n            "-2"'),
           ('"-2"', '"2"'), ('"8"', '"0"'), ('"-1"', '"1"')]
INVALID = [[1.5,"1"],[None,"1"],["21","1"],["-21","2"],["1","random"],["1",1],["1","any"]]


def read(path):
    return Path(path).read_text(encoding="utf-8")


def lower(source):
    if sha(source) != SOURCE_SHA:
        raise ValueError("unreviewed SB3 graph or metadata")
    stage = json.loads(source)["targets"][0]
    nodes = []
    for name,block in stage["blocks"].items():
        start = source.index('"'+name+'": {', source.index('"blocks":'))
        _,size = json.JSONDecoder().raw_decode(source[start+len(name)+4:])
        op = block["opcode"]
        typ = {"operator_add":"Number","operator_gt":"Boolean","data_itemoflist":"Scalar"}.get(op,"Command")
        nodes.append(dict(id=name,op=op,type=typ,parent=block["parent"],next=block["next"],
                          span=[start,start+len(name)+4+size],inputs=block["inputs"],fields=block["fields"]))
    return dict(profile="scratch5300-score/1",nodes=nodes,points=list(map(int,stage["lists"]["points"][1])),
                threshold=int(stage["blocks"]["gt"]["inputs"]["OPERAND2"][1][1]))


def cases():
    raw = list(map(str,range(-20,21)))+["junk"," ","","007","0x10","+3"]
    raw += list(range(-20,21))+[True,False]
    idx = ["-1","0","1","2","3","4","last","2.9","junk","","01"]
    rows = list(itertools.product(raw,idx))
    random.Random(121).shuffle(rows)
    return rows


def oracle(row):
    raw,idx = row
    value = {"junk":0," ":0,"":0,"007":7,"0x10":16,"+3":3}.get(raw)
    points = {"1":4,"01":4,"2":-2,"2.9":-2,"3":8,"last":8}
    score = (int(raw) if value is None else value)+points.get(idx,0)
    finished = f"{score},{1 if score >= 11 else -1},1,0"
    return "|".join([f"{score},0,0,2"] + [finished]*3)


def native(tmp,jobs,guard=None):
    import hashlib
    if hashlib.sha256(BUNDLE.read_bytes()).hexdigest() != BUNDLE_SHA:
        raise ValueError("unreviewed Scratch VM bundle")
    chrome = os.environ.get("ML50_CHROME") or (r"C:\Program Files\Google\Chrome\Application\chrome.exe"
        if os.name == "nt" else shutil.which("google-chrome"))
    page = tmp/"replay.html"
    payload = json.dumps([dict(project=json.loads(p),rows=r,guard=guard if i==1 else None)
                          for i,(p,r) in enumerate(jobs)]).replace("<",r"\u003c")
    page.write_text('<html><body><pre id="result"></pre><script src="'+BUNDLE.as_uri()+'"></script>'
                    '<script>const jobs='+payload+';\n'+read(DRIVER)+'</script></body></html>',encoding="utf-8")
    with tempfile.TemporaryDirectory(dir=tmp) as profile:
        args = [chrome,"--headless","--disable-background-networking","--disable-gpu","--no-first-run",
                "--user-data-dir="+str(Path(profile).resolve()),"--dump-dom",page.resolve().as_uri()]
        proc = subprocess.run(args,capture_output=True,timeout=60)
        result = re.search(r'<pre id="result">([^<]*)</pre>',proc.stdout.decode())
        if proc.returncode or not result:
            raise ValueError((proc.returncode,proc.stderr[:300]))
        content = html.unescape(result[1])
        if content.startswith("FAILED"):
            raise ValueError(content[:300])
        browser,lanes = json.loads(content)
        if [len(v) for v in lanes] != [len(r) for _,r in jobs]:
            raise ValueError("truncated VM output")
        LOG.append(dict(argv=[Path(chrome).name,*args[1:5],"--user-data-dir={private}","--dump-dom","{page}"],
                        exit=proc.returncode,stdout=sha(content),stderr=sha(proc.stderr.decode(errors="replace")),
                        input=sha(payload),browser=browser))
        return lanes


def verify(tmp):
    source = read(FIXTURE)
    ir = lower(source)
    plan = "⟨"+str(ir["points"])+", "+str(ir["threshold"])+"⟩"
    lean = read("tools/ml50_scratch.lean.in").replace("-- LOWERED",plan)
    check,output = tmp/"Check.lean",tmp/"reverse.json"
    check.write_text(lean,encoding="utf-8")
    rows = cases()
    expected = list(map(oracle,rows))
    guards = tmp/"guard.json"
    lines = run(["lake","env","lean","--run",str(check),str(output),str(guards)],
                "".join(str(x)+"|"+i+"\n" for x,i in rows)).splitlines()
    guard = json.loads(read(guards))
    reverse = read(output)
    variants = [source.replace(a,b) for a,b in MUTANTS]
    for bad in variants+[source.replace('"next": "set"', '"next": "absent"')]:
        try:
            lower(bad)
        except ValueError:
            continue
        raise ValueError("accepted unreviewed block")
    lanes = native(tmp,[(source,rows+INVALID),(reverse,rows+INVALID)]+[(v,rows) for v in variants],guard)
    if any(v[len(rows):] != ["guard"]*len(INVALID) for v in lanes[:2]):
        raise ValueError("invalid score input accepted")
    observed = dict(lean=lines[-len(rows):],source=lanes[0][:len(rows)],reverse=lanes[1][:len(rows)])
    for lane,values in observed.items():
        if values != expected:
            i = next(i for i,v in enumerate(values) if v != expected[i])
            raise ValueError((lane,rows[i],values[i],expected[i]))
    mutants,replays = [],[]
    for change,v,values in zip(MUTANTS,variants,lanes[2:],strict=True):
        i = next(i for i,o in enumerate(values) if o != expected[i])
        mutants.append(dict(change=change,sha256=sha(v),input=rows[i],expected=expected[i],actual=values[i]))
        replays.append((v,[rows[i]]))
    if native(tmp,replays) != [[m["actual"]] for m in mutants]:
        raise ValueError("unstable witness")
    files = [FIXTURE,DRIVER,"tools/ml50_scratch.py","tools/ml50_scratch.rb","tools/ml50_scratch.lean.in",
             "tools/ml50_native_process.py","formal/ML50/Scratch.lean","formal/ML50/ExtendedIR.lean"]
    return dict(commit=run(["git","rev-parse","HEAD"]).strip(),sdk="scratch-vm@5.0.300",bundle=BUNDLE_SHA,ir=ir,
        lean=run(["lake","env","lean","--version"]).strip(),seed=121,inputs=rows,expected=expected,
        observations=observed,invalid=INVALID,guard=guard,mutants=mutants,audit=lines[:-len(rows)],log=LOG,
        reverse=reverse,reverse_sha256=sha(reverse),generated_sha256=sha(lean),
        files={p:sha(read(p)) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace("\\","/").replace(tmp.as_posix(),"{tmp}") for a in entry["argv"]]
        print(json.dumps(report))
