"""Build the reviewed Pascal programs in an isolated Linux directory."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

PACKAGES = {
    "fp-compiler-3.2.2": "ba3cb3bb474116e16bf7c35b92cbc4398c766be40f1a9fc8ea8c8b36e3e554a4",
    "fp-units-rtl-3.2.2": "d557a713f7cf2addf2273c8b7645fea141745c3e8180072419d5d5f22fee027e",
}


def execute(argv, data=""):
    p = subprocess.run(argv, input=data, capture_output=True, cwd=work, encoding="ascii", timeout=15)
    if p.returncode or p.stderr:
        raise RuntimeError((argv[0], p.stderr[:250], p.stdout[:350]))
    return p.stdout


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_cases(batch):
    if batch["packages"]:
        for pkg, expected in PACKAGES.items():
            path = Path(batch["packages"]) / (pkg+"_3.2.2+dfsg-49_amd64.deb")
            if digest(path) != expected:
                raise ValueError(pkg)
            execute(["dpkg-deb", "-x", str(path.resolve()), "."])
        home = work / "usr/lib/x86_64-linux-gnu/fpc/3.2.2"
    else:
        home = Path("/usr/lib/x86_64-linux-gnu/fpc/3.2.2")
    compiler = home/"ppcx64"
    version = execute([compiler, "-iV"]).strip()
    if version != "3.2.2":
        raise ValueError(version)
    flags = ["-n", "-Mdelphi", "-Cr", "-Co", "-O1", "-Fu"+str(home/"units/x86_64-linux/rtl")]
    output = []
    for job in batch["jobs"]:
        source = work/"billing.pas"
        source.write_text(job["program"], encoding="ascii")
        log = execute([compiler, *flags, "billing.pas"])
        if log.strip():
            raise ValueError(log[:400])
        exe = work/"billing"
        lines = execute([exe], job["data"]).splitlines()
        if len(lines) != job["data"].count("\n"):
            raise ValueError("truncated Pascal output")
        output.append(dict(source=digest(source), binary=digest(exe), lines=lines))
    return dict(version=version, compiler=digest(compiler), flags=flags, output=output)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="ml50-pascal-") as directory:
        work = Path(directory)
        print(json.dumps(compile_cases(json.load(sys.stdin))))
