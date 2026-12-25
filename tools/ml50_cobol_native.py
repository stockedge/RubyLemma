"""Compile isolated, reviewed invoice programs on x86-64 Linux."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def invoke(argv, data=b""):
    p = subprocess.run(argv, input=data, capture_output=True, timeout=40, env=env)
    if p.returncode or p.stderr:
        raise RuntimeError((p.returncode, p.stderr[:400], p.stdout[:100]))
    return p.stdout


def execute(batch):
    compiler = "cobc"
    flags = ["-free", "-std=default", "-Wall", "-Werror", "-x"]
    if batch["packages"]:
        for line in Path("adapters/ml50/cobol/packages.sha256").read_text().splitlines():
            digest, file = line.split()
            pkg = Path(batch["packages"]) / file
            if hashlib.sha256(pkg.read_bytes()).hexdigest() != digest:
                raise ValueError(file)
            invoke(["dpkg-deb", "-x", str(pkg), str(work)])
        lib = str(work / "usr/lib/x86_64-linux-gnu")
        env.update(LD_LIBRARY_PATH=lib, COB_CONFIG_DIR=str(work / "usr/share/gnucobol/config"),
                   COB_COPY_DIR=str(work / "usr/share/gnucobol/copy"),
                   C_INCLUDE_PATH=str(work / "usr/include/x86_64-linux-gnu"))
        flags.extend(["-I", str(work / "usr/include"), "-L", lib])
        compiler = str(work / "usr/bin/cobc")
    if invoke([compiler, "-dumpversion"]).strip() != b"3.2.0":
        raise ValueError("wrong GnuCOBOL")
    answers = []
    full = None
    for i, job in enumerate(batch["jobs"]):
        src, exe = work / f"job{i}.cob", work / f"job{i}"
        src.write_text(job["source"], encoding="ascii")
        invoke([compiler, *flags, "-o", str(exe), str(src)])
        if job.get("all"):
            if full is None:
                full = invoke(["seq", "-f", "%+07.0f", "--", "-999999", "999999"]) + b"       \n"
            data = invoke([str(exe)], full)
            if len(data) != 20 * 1999999 or data.count(b"\n") != 1999999:
                raise ValueError("incomplete enumeration")
            answers.append(hashlib.sha256(data).hexdigest())
        else:
            wire = "".join(f"{n:+07d}\n" for n in job["rows"]) + "       \n"
            answers.append(invoke([str(exe)], wire.encode()).decode().splitlines())
    return answers


if __name__ == "__main__":
    env = dict(PATH=os.environ["PATH"], LC_ALL="C", COB_CFLAGS="-O2")
    with tempfile.TemporaryDirectory(prefix="ml50-cobol-") as directory:
        work = Path(directory)
        print(json.dumps(execute(json.load(sys.stdin))))
