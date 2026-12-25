"""Typed fee slice from rustc 1.96.1 MIR, edition 2024."""
import json
import os
import random
import re
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, run, sha

FIXTURE = "test/fixtures/ml50/rust119/fee.rs"
MIR = "adapters/ml50/rust/fee.mir"
DRIVER = "tools/ml50_rust_driver.rs"
FLAGS = ["rustc", "--edition=2024", "-Dwarnings", "-Funsafe-code", "-Cpanic=unwind"]
SOURCE_SHA = "5b7cd86df16e3e432a33366e08c8e0ecdbb90c43014394114270f3016383576b"
DECODE = """
pub fn decode(a: &str, b: &str) -> Option<Order> {
    let units = match a { "_" => None, n => Some(n.parse::<u16>().ok()?) };
    Some(Order { units, price: b.parse::<u16>().ok()? })
}
"""
MUTANTS = [("ok_or(1u8)", "ok_or(5u8)"), ("n == 0", "n == 1"), ("Err(2)", "Err(6)"),
           ("checked_mul", "checked_add"), ("ok_or(3)", "ok_or(4)"),
           ("checked_add(7)", "checked_add(8)"), ("ok_or(4)", "ok_or(3)"),
           ("x * y + 7", "x * y + 6")]
INVALID = ["-1 1", "65536 1", "1 -1", "1 65536", "_ 65536", "x 1"]
FAIL = {"E0382": "let o = make(); let _ = fee(o); let _ = fee(o);",
        "E0505": "let o = make(); let r = &o; let _ = fee(o); let _ = subtotal(r);",
        "E0502": "let mut o = make(); let r = &o; let s = &mut o; s.price = 2; let _ = subtotal(r);",
        "E0308": "let _ = fee(&make());"}


def read(path):
    return Path(path).read_text(encoding="utf-8")


def lower(source, tmp):
    if sha(source) != SOURCE_SHA:
        raise ValueError("unsupported source")
    path = tmp / "fee.mir"
    run(FLAGS + ["--crate-type=lib", "--emit=mir", "-Coverflow-checks=yes", FIXTURE, "-o", str(path)])
    mir = read(path)
    if mir != read(MIR):
        raise ValueError("unreviewed MIR")
    errors = list(map(int, re.findall(r"const (\d+)_u8", mir)))
    zero, extra, probe, diagnostic = map(int, re.findall(r"const (\d+)_u16", mir))
    if zero != 0 or diagnostic != probe or probe != extra or len(errors) != 4:
        raise ValueError("inconsistent constants")
    nodes = []
    for token, op, typ in [("order.units", "ok_or", "Option<u16>"), ("n == 0","branch","bool"),
                           ("n.checked_mul(order.price)","checked_mul","Option<u16>"),
                           ("order: Order","move","Order"), ("&order","borrow","&Order"),
                           ("base.checked_add(7)","checked_add","Option<u16>"),
                           ("x * y + 7","probe","u16")]:
        start = source.index(token)
        nodes.append(dict(span=[start,start+len(token)], text=token, op=op, type=typ))
    return dict(profile="rust196-fee/1", nodes=nodes, constants=errors[:3]+[extra,errors[3]],
                result="Result<u16,u8>", mir_sha256=sha(mir))


def negative(tmp, source):
    path = tmp/"bad.rs"
    result = {}
    for code, body in FAIL.items():
        bad = source + "\nfn make()->Order {Order {units:Some(1),price:1}}\nfn main() {" + body + "}\n"
        path.write_text(bad)
        run(FLAGS + ["--emit=metadata",str(path),"-o",str(tmp/"bad.rmeta")], diagnostic="error["+code+"]")
        result[code] = sha(bad)
    return result


def cases():
    rows = [(x,y) for x in [None,0,1,2,7,255,256,32764,32768,65528,65529,65535]
            for y in [0,1,2,3,255,256,257,65528,65529,65535]]
    rng = random.Random(119)
    while len(rows) < 640:
        n = rng.randrange(1,65536)
        y = rng.choice([rng.randrange(65536), 65528//n, 65535//n, 65535//n+1])
        if y <= 65535 and (n,y) not in rows:
            rows.append((n,y))
    return rows


def oracle(row):
    n,price = row
    v = (n or 0)*price
    cost = v+7
    error = 1 if n is None else 2 if not n else 3 if v >= 65536 else 4 if cost >= 65536 else None
    result = f"Err({error})" if error else f"Ok({cost})"
    return f"{result} {cost if cost <= 65535 else 'panic'} {cost & 65535}"


def wire(row):
    return f"{'_' if row[0] is None else row[0]} {row[1]}\n"


def native(tmp, source, data, generated=False):
    path = tmp/"run_fee.rs"
    path.write_text(source + ("\n" if generated else DECODE) + read(DRIVER))
    binary = tmp/("run_fee.exe" if os.name == "nt" else "run_fee")
    lanes = []
    for flags in [["-Copt-level=0","-Coverflow-checks=yes"],["-Copt-level=3","-Coverflow-checks=no"]]:
        run(FLAGS + flags + [str(path),"-o",str(binary)])
        lines = run([str(binary)],data + "\n".join(INVALID)+"\n").splitlines()
        if lines[-len(INVALID):] != ["range"]*len(INVALID) or len(lines) != data.count("\n")+len(INVALID):
            raise ValueError("truncated run or failed range check")
        lanes.append(lines[:-len(INVALID)])
    output = []
    for debug,release in zip(*lanes,strict=True):
        result,a = debug.split()
        other,b = release.split()
        if result != other:
            raise ValueError("safe fee depends on build mode")
        output.append(f"{result} {a} {b}")
    return output


def verify(tmp):
    version = run(["rustc","-Vv"])
    if "release: 1.96.1\n" not in version:
        raise ValueError(version)
    source = read(FIXTURE)
    ir = lower(source,tmp)
    rejected = negative(tmp,source)
    rows = cases()
    data = "".join(map(wire, rows))
    expected = list(map(oracle,rows))
    plan = "⟨"+", ".join(map(str,ir["constants"]))+"⟩"
    lean = read("tools/ml50_rust.lean.in").replace("-- LOWERED",plan)
    check,output = tmp/"Check.lean", tmp/"reverse.rs"
    check.write_text(lean, encoding="utf-8")
    lines = run(["lake","env","lean","--run",str(check),str(output)],data).splitlines()
    reverse = read(output)
    observations = dict(lean=lines[-len(rows):], source=native(tmp,source,data),
                        reverse=native(tmp,reverse,data,True))
    for lane,values in observations.items():
        if values != expected:
            i = next(i for i,v in enumerate(values) if v != expected[i])
            raise ValueError((lane,rows[i],values[i],expected[i]))
    mutants = []
    for a,b in MUTANTS:
        changed = source.replace(a,b)
        values = native(tmp,changed,data)
        i = next(i for i,v in enumerate(values) if v != expected[i])
        if native(tmp,changed,wire(rows[i])) != [values[i]]:
            raise ValueError("unstable witness")
        mutants.append(dict(change=[a,b],sha256=sha(changed),input=rows[i],actual=values[i],expected=expected[i]))
    files = [FIXTURE,MIR,DRIVER,"tools/ml50_rust.py","tools/ml50_rust.rb","tools/ml50_rust.lean.in",
             "tools/ml50_native_process.py","formal/ML50/RustFee.lean","formal/ML50/ExtendedIR.lean"]
    return dict(commit=run(["git","rev-parse","HEAD"]).strip(),sdk=version, ir=ir, rejected=rejected,
        lean=run(["lake","env","lean","--version"]).strip(),seed=119,inputs=rows,expected=expected,
        observations=observations,invalid=INVALID,mutants=mutants,audit=lines[:-len(rows)],log=LOG,
        reverse=reverse,reverse_sha256=sha(reverse),generated_sha256=sha(lean),
        files={p:sha(read(p)) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace("\\","/").replace(tmp.as_posix(),"{tmp}") for a in entry["argv"]]
        print(json.dumps(report))
