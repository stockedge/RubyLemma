"""Native reference for the reviewed x86-64 range_step fixture."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

FIXTURE = Path("test/fixtures/ml50/assembly129/range.s")
SOURCE = "c003ddfdfde042139e5341293467eac4d88d64ac7db1e88127329a2d0e8a8c1d"
REVERSE = "7585a5f1eaf86caab06e357d45708f38f5e8d3019483b79b9a3a350cbc3ae9ef"
CHANGES = [
    ("add al,", "sub al,"), ("setc ", "setnc "), ("seto ", "setno "),
    ("setz ", "setnz "), ("sets ", "setns "), ("jl ", "jle "),
    ("ja ", "jae "), ("mov BYTE PTR [rdi], al", "mov BYTE PTR [rdi], 0"),
]


def run(argv):
    proc = subprocess.run(argv, capture_output=True, timeout=20, env=env)
    if proc.returncode or proc.stderr:
        raise ValueError((argv, proc.returncode, proc.stderr[:300]))
    return proc.stdout


def oracle(a, b):
    result = (a + b) % 256
    signed = result if result < 128 else result - 256
    status = 1 if signed < -32 else 2 if result > 100 else 0
    overflow = ((a ^ result) & (b ^ result) & 128) != 0
    return f"{status} {a if status else result} {b} {int(a+b>255)} {int(overflow)} {int(result==0)} {int(result>=128)}"


def probe_flags(work):
    exe = work / "flags"
    run(["gcc", "-std=c11", "-O2", "-mno-red-zone", "-Wall", "-Wextra", "-Werror",
         "tools/ml50_assembly_flags.c", "-o", str(exe)])
    raw = run([str(exe)])
    rows = raw.decode("ascii").splitlines()
    if len(rows) != 65536:
        raise ValueError("incomplete ADD probe")
    for i, row in enumerate(rows):
        a, b = divmod(i, 256)
        r = (a + b) % 256
        total = (a if a < 128 else a - 256) + (b if b < 128 else b - 256)
        expected = [r, a + b >= 256, r.bit_count() % 2 == 0, a % 16 + b % 16 >= 16,
                    r == 0, r >= 128, not -128 <= total <= 127]
        if row != " ".join(str(int(v)) for v in expected):
            raise ValueError(("ADD", a, b, row, expected))
    return dict(count=len(rows), sha256=hashlib.sha256(raw).hexdigest())


def check(work, packages):
    if platform.machine() != "x86_64" or not run(["as", "--version"]).splitlines()[0].endswith(b" 2.46"):
        raise ValueError("requires x86-64 GNU as 2.46")
    if packages:
        for line in Path("adapters/ml50/assembly/packages.sha256").read_text().splitlines():
            digest, name = line.split()
            pkg = Path(packages) / name
            if hashlib.sha256(pkg.read_bytes()).hexdigest() != digest:
                raise ValueError(name)
            run(["dpkg-deb", "-x", str(pkg), str(work)])
        env["LD_LIBRARY_PATH"] = str(work / "usr/lib/x86_64-linux-gnu")
    source = FIXTURE.read_text(encoding="ascii")
    if hashlib.sha256(source.encode()).hexdigest() != SOURCE:
        raise ValueError("unreviewed assembly")
    nodes, raw, rows = execute(work, source)
    for i, result in enumerate(rows):
        a, b = divmod(i, 256)
        if result != oracle(a, b):
            raise ValueError((a, b, result, oracle(a, b)))
    report = dict(nodes=nodes, count=len(rows), sha256=hashlib.sha256(raw).hexdigest())
    if "--campaign" in sys.argv:
        report["add_flags"] = probe_flags(work)
        reverse = sys.stdin.read()
        if hashlib.sha256(reverse.encode()).hexdigest() != REVERSE:
            raise ValueError("unreviewed regeneration")
        decoded, generated, _ = execute(work, reverse)
        if decoded != nodes or generated != raw:
            raise ValueError("round-trip mismatch")
        report["reverse"] = hashlib.sha256(generated).hexdigest()
        report["mutants"] = []
        for a, b in CHANGES:
            variant = source.replace(a, b)
            _, changed, results = execute(work, variant)
            i = next(j for j, v in enumerate(results) if v != rows[j])
            if execute(work, variant)[1] != changed:
                raise ValueError("unstable mutation")
            report["mutants"].append(dict(change=[a, b], input=divmod(i, 256),
                expected=rows[i], actual=results[i], sha256=hashlib.sha256(variant.encode()).hexdigest(),
                output_sha256=hashlib.sha256(changed).hexdigest()))
    return report


def execute(work, source):
    src, obj, binary, exe = [work / name for name in ("range.s", "range.o", "range.bin", "range")]
    src.write_text(source, encoding="ascii")
    run(["as", "--64", "--fatal-warnings", str(src), "-o", str(obj)])
    run(["objcopy", "-O", "binary", "-j", ".text", str(obj), str(binary)])
    decoder = """
import sys, json
sys.path.insert(0, sys.argv[1])
import capstone as cs
md = cs.Cs(cs.CS_ARCH_X86, cs.CS_MODE_64)
data = open(sys.argv[2], "rb").read()
instructions = [[i.address, i.bytes.hex(), i.mnemonic, i.op_str] for i in md.disasm(data, 0)]
if cs.__version__ != "5.0.7" or "".join(i[1] for i in instructions) != data.hex():
    raise ValueError("decoder version or instruction coverage")
print(json.dumps(instructions))
"""
    nodes = json.loads(run([sys.executable, "-I", "-B", "-c", decoder,
                            str(work / "usr/lib/python3/dist-packages"), str(binary)]))
    if len(nodes) != 17:
        raise ValueError("unexpected code size")
    run(["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
         "tools/ml50_assembly_driver.c", str(obj), "-o", str(exe)])
    raw = run([str(exe)])
    rows = raw.decode("ascii").splitlines()
    if len(rows) != 65536:
        raise ValueError("incomplete native domain")
    return nodes, raw, rows


if __name__ == "__main__":
    env = dict(PATH=os.environ["PATH"], LC_ALL="C")
    with tempfile.TemporaryDirectory(prefix="ml50-assembly-") as directory:
        print(json.dumps(check(Path(directory), os.getenv("ML50_ASSEMBLY_PACKAGES"))))
