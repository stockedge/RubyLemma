"""Parse and execute the pinned Fortran 2008 slice under Linux."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

PACKAGES = {
    "gfortran-15-x86-64-linux-gnu_15.2.0-16ubuntu1_amd64.deb":"11ef9271f616d35f523c4d53173c2fa5f95a02703332e6a38899b960cca5ebe8",
    "libgfortran-15-dev_15.2.0-16ubuntu1_amd64.deb":"7b711bfd286d4148c23bfdde476349ad3da2c60f5cfe545106c9c49f1e612c51",
    "libgfortran5_16-20260322-1ubuntu1.1_amd64.deb":"0f88ef106e3bd9b41a323f2e4fe38871756bb16d6e8b8312c0654a63ba81651a",
    "python3-fparser_0.2.1-1_all.deb":"f84cbf8c55aa8c68dd52612cc4b9945a2b2ee0bf82c72fdb3c1bc13ed4b33469",
}


def execute(argv, stdin=""):
    p = subprocess.run(argv,input=stdin,capture_output=True,env=env,cwd=work,timeout=20,encoding="utf-8")
    if p.returncode or p.stderr:
        raise ValueError((p.returncode,p.stderr[:500],p.stdout[:200]))
    return p.stdout


def process(batch):
    for name,expected in PACKAGES.items():
        pkg = Path(batch["packages"])/name
        if hashlib.sha256(pkg.read_bytes()).hexdigest() != expected:
            raise ValueError(name)
        execute(["dpkg-deb","-x",str(pkg.resolve()),"."])
    env["LD_LIBRARY_PATH"] = str(work/"usr/lib/x86_64-linux-gnu")
    sys.path.insert(0,str(work/"usr/lib/python3/dist-packages"))
    from fparser.two.parser import ParserFactory
    from fparser.common.readfortran import FortranStringReader
    from fparser.two.utils import walk
    parser = ParserFactory().create(std="f2008")
    compiler = work/"usr/bin/x86_64-linux-gnu-gfortran-15"
    flags = ["-B/usr/lib/gcc/x86_64-linux-gnu/15/","-std=f2008","-fcheck=all","-ffp-contract=off",
             "-fno-fast-math","-frounding-math","-Werror"]
    version = execute([compiler,"-dumpfullversion"]).strip()
    if version != "15.2.0":
        raise ValueError(version)
    answers = []
    for job in batch["jobs"]:
        if "parse" in job:
            tree = parser(FortranStringReader(job["parse"]))
            answers.append([dict(op=type(n).__name__,span=n.item.span,text=str(n))
                            for n in walk(tree) if getattr(n,"item",None)])
            continue
        path = work/"matrix.f90"
        path.write_text(job["program"],encoding="ascii")
        binary = work/"matrix"
        execute([compiler,*flags,job["opt"],"matrix.f90","-o","matrix"])
        lines = execute([binary],job["data"]).splitlines()
        if len(lines) != int(job["data"].splitlines()[0]):
            raise ValueError("truncated native output")
        answers.append(dict(lines=lines,binary=hashlib.sha256(binary.read_bytes()).hexdigest(),
                            program=hashlib.sha256(path.read_bytes()).hexdigest(),opt=job["opt"]))
    return dict(version=version,packages=PACKAGES,flags=flags,answers=answers)


if __name__ == "__main__":
    env = os.environ.copy()
    with tempfile.TemporaryDirectory(prefix="ml50-fortran-") as directory:
        work = Path(directory)
        print(json.dumps(process(json.load(sys.stdin))))
