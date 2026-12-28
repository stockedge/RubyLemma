"""Observe the fixed SQLite pilot via a directly loaded Windows DLL."""

import ctypes as c
import hashlib
import json
from pathlib import Path
import sys

requested = Path(sys.argv[1]).resolve(strict=True)
lib = c.CDLL(str(requested))
module_path = c.WinDLL("kernel32").GetModuleFileNameW
module_path.argtypes = [c.c_void_p, c.c_wchar_p, c.c_uint32]
module_path.restype = c.c_uint32
buffer = c.create_unicode_buffer(32768)
if not 0 < module_path(lib._handle, buffer, len(buffer)) < len(buffer):
    raise RuntimeError("module path")
loaded = Path(buffer.value)
if not loaded.samefile(requested):
    raise RuntimeError("unexpected DLL")

ptr, integer, text, wide = c.c_void_p, c.c_int, c.c_char_p, c.c_int64
for name, result, args in [
    ("initialize", integer, []),
    ("open", integer, [text, c.POINTER(ptr)]),
    ("prepare_v2", integer, [ptr, text, integer, c.POINTER(ptr), ptr]),
    ("bind_int64", integer, [ptr, integer, wide]),
    ("step", integer, [ptr]),
    ("column_type", integer, [ptr, integer]),
    ("column_int64", wide, [ptr, integer]),
    ("errmsg", text, [ptr]),
    ("finalize", integer, [ptr]),
    ("close", integer, [ptr]),
]:
    function = getattr(lib, "sqlite3_" + name)
    function.restype, function.argtypes = result, args


def observe(db, sql, value):
    stmt = ptr()
    if lib.sqlite3_prepare_v2(db, sql.encode(), -1, c.byref(stmt), None):
        raise RuntimeError("prepare")
    try:
        if lib.sqlite3_bind_int64(stmt, 1, value):
            raise RuntimeError("bind")
        code = lib.sqlite3_step(stmt)
        if code != 100:
            return {"error": lib.sqlite3_errmsg(db).decode(), "code": code}
        if lib.sqlite3_column_type(stmt, 0) != 1:
            raise RuntimeError("expected integer")
        number = lib.sqlite3_column_int64(stmt, 0)
        if lib.sqlite3_step(stmt) != 101:
            raise RuntimeError("expected one row")
        return {"integer": number}
    finally:
        lib.sqlite3_finalize(stmt)


request = json.load(sys.stdin)
if lib.sqlite3_initialize():
    raise RuntimeError("initialize")
db = ptr()
if lib.sqlite3_open(b":memory:", c.byref(db)):
    raise RuntimeError("open")
try:
    results = [observe(db, request["sql"], v) for v in request["inputs"]]
finally:
    if lib.sqlite3_close(db):
        raise RuntimeError("close")
print(json.dumps(dict(runtime=sys.version.split()[0], results=results,
                      loaded_sha256=hashlib.sha256(loaded.read_bytes()).hexdigest())))
