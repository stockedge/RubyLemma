"""Check every signed PIC S9(6) value against an independent integer rule."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
COUNT = 1999999
FIXTURE = ROOT / "test/fixtures/ml50/cobol128/invoice.cob"


def cell(magnitude, sign):
    if magnitude > 99999:
        return "+007.77 1"
    return f"{sign if magnitude else '+'}{magnitude // 100:03d}.{magnitude % 100:02d} 0"


def oracle(n):
    sign = "-" if n < 0 else "+"
    tax, remainder = divmod(abs(n), 20)
    total = abs(n) + tax
    return cell(total, sign) + " " + cell(total + (remainder >= 10), sign)


def run(argv, data=b"", log=None):
    p = subprocess.run(argv, cwd=ROOT, input=data, capture_output=True, timeout=180)
    if p.returncode or p.stderr:
        raise RuntimeError((p.returncode, p.stderr[:500], p.stdout[:500]))
    output = p.stdout.replace(b"\r\n", b"\n")
    if log is not None:
        log.append(dict(argv=argv, exit=p.returncode, stdout=hashlib.sha256(output).hexdigest(),
                        stderr=hashlib.sha256(p.stderr).hexdigest(), stdin=hashlib.sha256(data).hexdigest()))
    return output


def native(jobs, log=None):
    argv = ["python3", "-I", "-B", "tools/ml50_cobol_native.py"]
    packages = os.getenv("ML50_COBOL_PACKAGES", "")
    if os.getenv("ML50_COBOL_DOCKER"):
        argv = ["docker", "run", "--rm", "-i", "--network=none", "-v", str(ROOT)+":/repo:ro",
                "-w", "/repo", "ml50-cobol128", *argv]
    elif os.name == "nt":
        argv = ["wsl.exe", "-e", *argv]
        packages = packages or ".lake/cob128"
    data = json.dumps(dict(packages=packages, jobs=jobs)).encode()
    result = json.loads(run(argv, data, log))
    if log is not None:
        log[-1]["packages"] = packages
    return result


def verify(tmp, plan="⟨6,5,2,105,777,true⟩", log=None):
    source = FIXTURE.read_text(encoding="ascii")
    if hashlib.sha256(source.encode()).hexdigest() != "e25d394612c08d0bc5d112d61c28b89c710bf65858cb56cfeea9163810cec65f":
        raise ValueError("unreviewed invoice")
    template = (ROOT / "tools/ml50_cobol.lean.in").read_text(encoding="utf8")
    check, output = tmp / "Check.lean", tmp / "reverse.cob"
    check.write_text(template.replace("-- LOWERED", plan), encoding="utf8")
    raw = run(["lake", "env", "lean", "--run", str(check), str(output), "--all"], log=log)
    audit, records = raw[:-20 * COUNT], raw[-20 * COUNT:]
    if not audit.endswith(b"\n") or b"sorryAx" in audit or b"warning:" in audit:
        raise ValueError("invalid proof log")
    if records.count(b"\n") != COUNT:
        raise ValueError("incomplete Lean enumeration")
    reference = hashlib.sha256()
    for n in range(-999999, 1000000):
        reference.update((oracle(n) + "\n").encode())
    digest = reference.hexdigest()
    if hashlib.sha256(records).hexdigest() != digest:
        raise ValueError("Lean disagrees with decimal rule")
    if log is not None:
        log[-1]["records"] = digest
        log[-1]["count"] = records.count(b"\n")
    reverse = output.read_text(encoding="ascii")
    if reverse.count("* 1.05 / 100") != 2:
        raise ValueError("rate lost a decimal digit")
    jobs = [dict(source=s, all=True) for s in (source, reverse)]
    hashes = native(jobs, log)
    if hashes != [digest, digest]:
        raise ValueError(("native mismatch", digest, hashes))
    return dict(count=COUNT, range=[-999999, 999999], sha256=digest,
                lanes=["integer rule", "Lean", "GnuCOBOL", "regenerated GnuCOBOL"],
                reverse_sha256=hashlib.sha256(reverse.encode()).hexdigest(),
                audit=audit.decode().splitlines())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as directory:
        print(json.dumps(verify(Path(directory)), indent=2))
