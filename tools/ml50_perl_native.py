"""Isolated Perl runtime and PPI parser."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def execute(argv,data=""):
    p = subprocess.run(argv,input=data,capture_output=True,env=env,timeout=15,encoding="utf-8")
    if p.returncode or p.stderr:
        raise ValueError((p.returncode,p.stderr[:300],p.stdout[:120]))
    return p.stdout


def verify(batch):
    if batch["packages"]:
        for line in Path("adapters/ml50/perl/packages.sha256").read_text().splitlines():
            expected,name = line.split()
            pkg = Path(batch["packages"])/name
            if hashlib.sha256(pkg.read_bytes()).hexdigest()!=expected:
                raise ValueError(name)
            execute(["dpkg-deb","-x",str(pkg),str(work)])
        env["PERL5LIB"] = str(work/"usr/share/perl5")+":"+str(work/"usr/lib/x86_64-linux-gnu/perl5/5.40")
    answers = []
    for job in batch["jobs"]:
        path = work/"validation.pl"
        path.write_text(job["source"],encoding="ascii")
        mode = job["mode"]
        out = execute(["perl","-w","tools/ml50_perl_driver.pl",mode,str(path)], json.dumps(job.get("rows",[])))
        answers.append(json.loads(out) if mode in ["tree","ops"] else out.splitlines())
    return answers


if __name__ == "__main__":
    env = dict(PATH=os.environ["PATH"],LC_ALL="C")
    with tempfile.TemporaryDirectory(prefix="ml50-perl-") as directory:
        work = Path(directory)
        try:
            result = verify(json.load(sys.stdin))
        except ValueError as e:
            sys.exit(str(e))
        print(json.dumps(result))
