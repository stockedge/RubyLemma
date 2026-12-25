"""Bind decoded x86-64 operations, Lean and native executions for issue 129."""
import json
import os
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, WSL, run, sha
from ml50_assembly_native import CHANGES, FIXTURE, SOURCE, REVERSE, oracle

NATIVE = "tools/ml50_assembly_native.py"
INVALID = [0, 1, 2, 3, 4, 5, 7, 8]


def native(reverse=None):
    argv = ["python3", "-I", "-B", NATIVE]
    if reverse is not None:
        argv.append("--campaign")
    if os.getenv("ML50_ASSEMBLY_DOCKER"):
        argv = ["docker", "run", "--rm", "-i", "--network=none", "-v", str(ROOT)+":/repo:ro",
                "-w", "/repo", "ml50-assembly129", *argv]
    elif WSL:
        packages = os.getenv("ML50_ASSEMBLY_PACKAGES", ".lake/asm129")
        argv = WSL + ["env", "ML50_ASSEMBLY_PACKAGES=" + packages, *argv]
    return json.loads(run(argv, reverse or ""))


class InstructionMismatch(ValueError):
    pass


def lower(source, nodes):
    lines = [(i, s) for i, s in enumerate(source.splitlines(), 1) if s.startswith("    ")]
    labels = {}
    index = 0
    for line in source.splitlines():
        if line.endswith(":"):
            if line[:-1] in labels or index >= len(nodes):
                raise InstructionMismatch("invalid label")
            labels[line[:-1]] = nodes[index][0]
        elif line.startswith("    "):
            index += 1
    ops = []
    pc = 0
    for (i, s), (addr, code, op, args) in zip(lines, nodes, strict=True):
        mnemonic, _, operands = s.strip().partition(" ")
        if addr != pc or op != {"setc": "setb", "setz": "sete"}.get(mnemonic, mnemonic):
            raise InstructionMismatch("instruction mismatch")
        if op in ("jl", "ja"):
            if labels.get(operands) != int(args, 16):
                raise InstructionMismatch("unresolved or inconsistent branch")
        elif op == "cmp":
            if operands not in ("al, -32", "al, 100") or args != f"al, {int(operands[4:]) % 256:#x}":
                raise InstructionMismatch("compare mismatch")
        elif operands.lower().replace("+", " + ") != args:
            raise InstructionMismatch("operand mismatch")
        pc += len(bytes.fromhex(code))
        ops.append(dict(address=addr, encoding=code, operation=op, operands=args, span=[i, 5, len(s)]))
    if len(nodes) != 17 or pc != 47:
        raise ValueError("partial decode")
    for i, target in ((7, 13), (9, 15)):
        if int(nodes[i][3], 16) != nodes[target][0]:
            raise ValueError("bad target")
    plan = [int(nodes[i][3].removeprefix("al, "), 16) for i in (6, 8)]
    if plan != [224, 100]:
        raise ValueError("unexpected compare immediate")
    if sha(source) != SOURCE:
        raise ValueError("unreviewed code")
    return dict(profile="x86_64-range/1", ops=ops, plan=plan, memory=["u8"] * 6, flags=["CF", "OF", "ZF", "SF"])


def verify(tmp):
    source = FIXTURE.read_text(encoding="ascii")
    original = native()
    ir = lower(source, original["nodes"])
    for a, b in CHANGES + [("jl .Llow", "jl missing"), ("eax,", "ax,")]:
        try:
            lower(source.replace(a, b), original["nodes"])
        except InstructionMismatch:
            continue
        raise ValueError("unreviewed source accepted")
    plan = "⟨%d,%d⟩" % tuple(ir["plan"])
    template = Path("tools/ml50_assembly.lean.in").read_text(encoding="utf8")
    text = template.replace("-- LOWERED", plan)
    check, output = tmp / "Check.lean", tmp / "reverse.s"
    check.write_text(text, encoding="utf8")
    lines = run(["lake", "env", "lean", "--run", str(check), str(output)]).splitlines()
    reverse = output.read_text(encoding="ascii")
    if sha(reverse) != REVERSE:
        raise ValueError("regeneration outside profile")
    rows = lines[-65536:]
    if len(rows) != 65536 or original["count"] != 65536:
        raise ValueError("incomplete enumeration")
    for i, line in enumerate(rows):
        if line != oracle(*divmod(i, 256)):
            raise ValueError(("Lean mismatch", i, line))
    digest = sha("\n".join(rows) + "\n")
    campaign = native(reverse)
    probe = lines[-131072:-65536]
    flags = dict(count=len(probe), sha256=sha("\n".join(probe) + "\n"))
    if flags != campaign["add_flags"]:
        raise ValueError("ADD flags disagree")
    if (campaign["nodes"] != original["nodes"] or campaign["count"] != 65536 or
            {original["sha256"], campaign["sha256"], campaign["reverse"]} != {digest}):
        raise ValueError("unstable native execution")
    observations = {k: dict(count=65536, sha256=v) for k, v in
                    [("lean", digest), ("source", original["sha256"]), ("reverse", campaign["reverse"])]}
    files = [FIXTURE.as_posix(), NATIVE, "tools/ml50_assembly.py", "tools/ml50_assembly_driver.c",
             "tools/ml50_assembly_flags.c",
             "tools/ml50_native_process.py", "tools/ml50_assembly.lean.in", "formal/ML50/Assembly.lean",
             "formal/ML50/ExtendedIR.lean", "adapters/ml50/assembly/packages.sha256"]
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), sdk="x86-64 GNU as 2.46 Capstone 5.0.7",
                ir=ir, lean=run(["lake", "env", "lean", "--version"]).strip(), count=65536,
                observations=observations, invalid=INVALID, mutants=campaign["mutants"], audit=lines[:-131072],
                add_flags=dict(lean=flags, native=campaign["add_flags"]),
                log=LOG, reverse=reverse, reverse_sha256=sha(reverse), generated_sha256=sha(text),
                files={p: sha(Path(p).read_text(encoding="utf8")) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as directory:
        print(json.dumps(verify(Path(directory))))
