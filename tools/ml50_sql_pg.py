"""Run generated SQL cases on a disposable, Unix-socket-only PostgreSQL cluster."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def execute(args, data="", *, error=False):
    p = subprocess.run(args, input=data, capture_output=True, encoding="utf-8", timeout=40, cwd=work)
    if error:
        if p.returncode != 3 or "ERROR:  22003:" not in p.stderr:
            raise RuntimeError(("expected integer range error", p.returncode, p.stderr[:200]))
        return p.stderr.splitlines()[0]
    if p.returncode or p.stderr:
        raise RuntimeError((args[0], p.returncode, p.stderr[:300]))
    return p.stdout


if __name__ == "__main__":
    batch = json.load(sys.stdin)
    binaries = Path(os.environ.get("ML50_PG_BIN", "/usr/lib/postgresql/18/bin"))
    with tempfile.TemporaryDirectory(prefix="ml50-sql-") as work:
        version = execute([binaries / "postgres", "--version"]).strip()
        if version.split()[:3] != ["postgres", "(PostgreSQL)", "18.7"]:
            raise RuntimeError(version)
        execute([binaries / "initdb", "-D", "db", "-U", "ml50", "--auth-local=trust",
                 "--auth-host=reject", "--locale=C", "--encoding=UTF8", "--no-sync"])
        ctl = [binaries / "pg_ctl", "-D", "db", "-w"]
        execute(ctl + ["-l", "server.log", "-o", f"-k {work} -c listen_addresses='' -c statement_timeout=3000", "start"])
        try:
            cmd = [binaries / "psql", "-XqAt", "-h", work, "-U", "ml50", "-d", "postgres",
                   "-F", ":", "-P", "null=_", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose"]
            print(json.dumps(dict(version=version, rows=execute(cmd, batch["sql"]),
                                  errors=[execute(cmd, q, error=True) for q in batch["invalid"]])))
        finally:
            execute(ctl + ["-m", "fast", "stop"])
