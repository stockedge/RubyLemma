"""Observe SQLite via CPython without receiving the expected answers."""

import _sqlite3
import hashlib
import json
from pathlib import Path
import sqlite3
import sys

request = json.load(sys.stdin)
db = sqlite3.connect(":memory:")
results = []
for value in request["inputs"]:
    try:
        result, = db.execute(request["sql"], (value,)).fetchone()
        results.append({"integer": result})
    except sqlite3.OperationalError as exc:
        results.append({"error": str(exc), "code": exc.sqlite_errorcode})

print(json.dumps({
    "runtime": sys.version.split()[0],
    "extension_sha256": hashlib.sha256(Path(_sqlite3.__file__).read_bytes()).hexdigest(),
    "source_id": db.execute("SELECT sqlite_source_id()").fetchone()[0],
    "compile_options": sorted(row[0] for row in db.execute("PRAGMA compile_options")),
    "results": results,
}))
db.close()
