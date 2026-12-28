"""Observe the trusted W191.1 fixture without importing the policy oracle."""

import ctypes
import hashlib
import json
from pathlib import Path
import sys


def observe(path, amounts):
    if not isinstance(amounts, list) or not all(
        type(amount) is int and 0 <= amount <= 0xFFFFFFFF for amount in amounts
    ):
        raise ValueError("expected uint32 amounts")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    library = ctypes.CDLL(str(path))
    fee = library.ml50_fee_v1
    fee.argtypes = [ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32)]
    fee.restype = ctypes.c_int32
    calls = []
    for amount in amounts:
        output = ctypes.c_uint32(0xA5A5A5A5)
        status = fee(amount, ctypes.byref(output))
        calls.append([amount, status, output.value])
    calls.append([None, fee(0, None), None])
    return {"library_sha256": digest, "calls": calls}


if __name__ == "__main__":
    print(json.dumps(observe(Path(sys.argv[1]).resolve(strict=True), json.load(sys.stdin))))
