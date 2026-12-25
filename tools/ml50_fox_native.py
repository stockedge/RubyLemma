"""Run only with a licensed Visual FoxPro 9 SP2 executable."""
import hashlib
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from ml50_fox import SOURCE, observations, verify

MUTANTS = [
    ('code = "A"', 'code == "A "'),
    ("SELECT (tnArea)", "SELECT 1"),
    ("amount * 100", "amount * 10"),
    ("lnTotal + ROUND", "lnTotal - ROUND"),
    ("NOT ISNULL(amount)", "NOT ISNULL(amount) AND amount > 0"),
]


def execute(exe, program):
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        list(observations(d))
        (d / "sumarea.prg").write_text(program, encoding="ascii")
        (d / "run.prg").write_bytes((SOURCE.parent / "run.prg").read_bytes())
        subprocess.run([exe, "-A", "-T", "run.prg"], cwd=d, check=True, timeout=240)
        version = (d / "version.txt").read_text("ascii")
        if "09.00.0000.7423" not in version:
            raise ValueError(version)
        data = (d / "trace.txt").read_bytes()
        rows = data.decode("ascii").splitlines()
        if len(rows) != 4096 or any(str(int(row)) != row for row in rows):
            raise ValueError("malformed trace")
        print(version, hashlib.sha256(program.encode()).hexdigest(),
              hashlib.sha256(data).hexdigest())
        return list(map(int, rows))


def main(exe):
    generated = verify()
    src = SOURCE.read_text("ascii")
    expected = list(observations())
    for program in (src, generated):
        if execute(exe, program) != expected:
            raise ValueError("VFP disagreement")
    for old, new in MUTANTS:
        rows = execute(exe, src.replace(old, new))
        diffs = [i for i, v in enumerate(rows) if v != expected[i]]
        if not diffs:
            raise ValueError(new)
        i = diffs[0]
        print(new, len(diffs), i, expected[i], rows[i])


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
