import hashlib
import os
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WSL = ["wsl.exe", "-e"] if os.name == "nt" else []
LLVM = os.getenv("ML50_WSL_LLVM")
CLANG = (["env", f"LD_LIBRARY_PATH={LLVM}/lib/x86_64-linux-gnu", f"{LLVM}/lib/llvm-21/bin/clang"]
         if WSL and LLVM else ["clang"])
LOG = []


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def run(argv, data="", diagnostic=None, *, cwd=ROOT, timeout=60):
    proc = subprocess.run(argv, cwd=cwd, input=data.encode(), capture_output=True, timeout=timeout)
    proc.stdout = proc.stdout.decode().replace("\r\n", "\n")
    proc.stderr = proc.stderr.decode().replace("\r\n", "\n")
    log = dict(argv=argv, exit=proc.returncode, stdout=sha(proc.stdout), stderr=sha(proc.stderr))
    LOG.append(log)
    if diagnostic:
        if proc.returncode <= 0 or diagnostic not in proc.stderr:
            raise RuntimeError((diagnostic, proc.stderr[:400]))
        log["diagnostic"] = diagnostic
    elif proc.returncode or proc.stderr:
        raise RuntimeError((argv, proc.stderr[:500], proc.stdout[:500]))
    return proc.stdout
