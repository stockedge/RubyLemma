"""Bounded Visual FoxPro 9 free-table profile, issue 159."""
import hashlib
import itertools
import re
import struct
import subprocess
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "test/fixtures/ml50/fox159/sumarea.prg"
FIELDS = [(b"CODE", b"C", 1, 2, 0, 0), (b"AMOUNT", b"N", 3, 9, 2, 2),
          (b"_NullFlags", b"0", 12, 1, 0, 5)]
DOMAIN = list(itertools.product(("", "A", "AB", "B"),
              (None, -9999999, -1, 0, 1, 10, 101, 99999999)))


def header(n):
    if n not in (1, 2):
        raise ValueError("record count")
    descriptors = b"".join(struct.pack("<11scIBBB13x", *f) for f in FIELDS)
    return (struct.pack("<BBBBIHH16xBB2x", 0x30, 126, 12, 14, n, 392, 13, 0, 3)
            + descriptors + b"\r" + bytes(263))


def encode(rows):
    data = header(len(rows))
    for code, amount in rows:
        if not re.fullmatch("[A-Z]{0,2}", code):
            raise ValueError("code")
        if amount is not None and (type(amount) is not int or not -9999999 <= amount <= 99999999):
            raise ValueError("N(9,2)")
        value = " " * 9 if amount is None else f"{Decimal(amount).scaleb(-2):9.2f}"
        data += f" {code:2}{value}".encode("ascii") + bytes([int(amount is None)])
    return data + b"\x1a"


def decode(data):
    if len(data) < 392:
        raise ValueError("short header")
    n = int.from_bytes(data[4:8], "little")
    if data[:392] != header(n) or len(data) != 393 + n * 13 or data[-1] != 26:
        raise ValueError("unsupported DBF")
    rows = []
    for i in range(392, len(data)-1, 13):
        row = data[i:i+13]
        code = row[1:3].decode("ascii").rstrip(" ")
        value = row[3:12].lstrip(b" ")
        if row[12] == 1 and not value:
            cents = None
        elif row[12] == 0 and re.fullmatch(rb"-?[0-9]+\.[0-9]{2}", value):
            cents = int(value.replace(b".", b""))
        else:
            raise ValueError("null map or precision")
        rows.append((code, cents))
    if encode(rows) != data:
        raise ValueError("noncanonical record")
    return rows


def reference(rows, exact):
    return sum(v for c, v in rows if v is not None and
               (c == "A" if exact else c.startswith("A")))


def observations(directory=None):
    for i, (x, y) in enumerate(itertools.product(DOMAIN, repeat=2)):
        for area, rows in enumerate(([x, y], [y]), 1):
            raw = encode(rows)
            if directory is not None:
                (directory / f"t{i:04}{area}.dbf").write_bytes(raw)
            if decode(raw) != rows:
                raise ValueError("DBF round trip")
            for exact in (False, True):
                yield reference(rows, exact)


def lean(src):
    return subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=src,
                          capture_output=True, check=True, encoding="utf-8", timeout=90).stdout


def verify():
    source = SOURCE.read_text("ascii")
    generated = lean("import ML50.FoxPro\n#eval IO.println ML50.ExtendedIR.FoxPro.emit\n")
    canonical = generated.replace("ROUND(amount * 100, 0) + lnTotal",
                                  "lnTotal + ROUND(amount * 100, 0)")
    if source != canonical or source == generated:
        raise ValueError("unsupported PRG")
    trace = lean((ROOT / "tools/ml50_fox.lean.in").read_text("utf8"))
    expected = list(observations())
    if len(expected) != 4096 or trace.splitlines() != list(map(str, expected)):
        raise ValueError("Lean mismatch")
    print(len(expected), hashlib.sha256(trace.encode()).hexdigest())
    return generated


if __name__ == "__main__":
    verify()
