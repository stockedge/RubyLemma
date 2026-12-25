"""Kotlin/JVM policy compilation, typed IR, virtual calls and replay."""
import itertools
import json
import os
from pathlib import Path
import random
import re
import sys
import tempfile
from hashlib import sha256

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ml50_native_process import LOG, run, sha

FIXTURE = "test/fixtures/ml50/kotlin137/Policy.kt"
DRIVER = "adapters/ml50/kotlin/Main.kt"
LOCK = "adapters/ml50/kotlin/packages.sha256"
SOURCE = "e60ecf9b1fa4f9fa75cf2821d904542842b70cdf2b8d54fd48cb1fd013281586"
ROLES = ["null", "off", "on", "admin", "guest"]
INVALID = ["bad 1", "on -2147483649", "admin 2147483648", "guest 1.5", "null x", "on"]
CHANGES = [
    ("base + 1\n", "base - 1\n"), ("base + 10", "base - 10"), ("base - 1", "base + 1"),
    ("value >= 0", "value > 0"), ("role.enabled &&", "!role.enabled &&"),
    ("Admin -> true", "Admin -> false"), ("Guest -> false", "Guest -> true"),
    ('return "missing"', 'return "denied"')
]


def read(path):
    return Path(path).read_text(encoding="utf8")


def compiler():
    root = Path(os.getenv("ML50_KOTLIN", ".lake/kotlin137"))
    jars = []
    for line in read(LOCK).splitlines():
        digest, name = line.split()
        path = root / name
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(name)
        jars.append(str(path))
    return ["java", "-Xmx384m", "-XX:ActiveProcessorCount=2", "-cp", os.pathsep.join(jars),
            "org.jetbrains.kotlin.cli.jvm.K2JVMCompiler", "-no-stdlib", "-no-reflect",
            "-Werror", "-jvm-target", "21", "-classpath", str(root / "kotlin-stdlib-2.2.21.jar")]


def compile_all(tmp, sources):
    args = compiler()
    files = []
    for name, source in sources.items():
        folder = tmp / name
        folder.mkdir(parents=True)
        for filename, text in [("Policy.kt", source), ("Main.kt", read(DRIVER))]:
            file = folder / filename
            file.write_text(("package " + name + "\n" if name else "") + text, encoding="utf8")
            files.append(str(file))
    flags = ["-Xdump-directory=" + str(tmp / "ir"), "-Xphases-to-dump-before=JvmValidateIrBeforeLowering"]
    run(args + flags + ["-d", str(tmp / "classes"), *files], timeout=150)
    return os.pathsep.join([str(tmp / "classes"), args[-1]])


def execute(cp, name, rows):
    main = (name + "." if name else "") + "MainKt"
    data = "".join(f"{role} {n}\n" for role, n in rows)
    values = run(["java", "-cp", cp, main], data).splitlines()
    LOG[-1]["stdin"] = sha(data)
    if len(values) != len(rows):
        raise ValueError("truncated observations")
    return values


def check_rejections(tmp, source, cp):
    for i, (before, after, diagnostic) in enumerate([
            ("role.enabled", "role.unknown", "[UNRESOLVED_REFERENCE]"),
            ("role: Role?, base: Int", "role: Role?, base: Long", "[ARGUMENT_TYPE_MISMATCH]")]):
        changed = source.replace(before, after)
        path = tmp / f"invalid{i}.kt"
        path.write_text(changed, encoding="utf8")
        if run(compiler() + ["-Xrender-internal-diagnostic-names", "-d", str(tmp / "bad"), str(path)],
               diagnostic=diagnostic, timeout=150):
            raise ValueError("unexpected compiler output")
        LOG[-1]["source"] = sha(changed)
    for row, reason in zip(INVALID, ["IllegalStateException: unknown role"] +
                           ["NumberFormatException"] * 4 + ["IllegalArgumentException: Failed requirement"], strict=True):
        if run(["java", "-cp", cp, "regen.MainKt"], row + "\n", diagnostic=reason):
            raise ValueError("invalid input produced a decision")
        LOG[-1]["stdin"] = sha(row + "\n")


def lower(source, tmp, cp):
    if sha(source) != SOURCE:
        raise ValueError("unreviewed Kotlin")
    dump, = (tmp / "ir").rglob("*.ir")
    marker = "CLASS CLASS name:Role modality:SEALED"
    text = marker + read(dump).split(marker, 1)[1]
    required = ["origin=SAFE_CALL", "origin=ELVIS", "name:role index:0 type:<root>.Role?",
                "origin=INSTANCEOF typeOperand=<root>.Reader", "origin=IMPLICIT_CAST typeOperand=<root>.Reader",
                "public abstract fun score (base: kotlin.Int): kotlin.Int declared in <root>.Role"]
    if not all(marker in text for marker in required):
        raise ValueError("missing IR")
    operators = re.findall(r"CALL 'public final fun (plus|minus) \(other: kotlin.Int\): kotlin.Int", text)
    constants = re.findall(r"ARG other: CONST Int type=kotlin.Int value=(\d+)", text)
    if constants[:3] != ["1", "10", "1"] or operators[:3] != ["plus", "plus", "minus"]:
        raise ValueError("unexpected arithmetic")
    increments = [int(n) if op == "plus" else -int(n) for op, n in zip(operators[:3], constants[:3], strict=True)]
    bytecode = run(["javap", "-classpath", cp, "-c", "PolicyKt"])
    if not all(re.search(op + r".*" + member, bytecode) for op, member in [
            ("invokevirtual", "Role.score:"), ("instanceof", "class Reader"),
            ("checkcast", "class Reader"), ("invokevirtual", "Reader.getEnabled:")]):
        raise ValueError("dispatch or smart cast erased")
    nodes = [dict(text=s.strip(), span=[i, len(s)-len(s.lstrip())+1, len(s)])
             for i, s in enumerate(source.splitlines(), 1) if s.strip()]
    return dict(profile="kotlin2221-policy/1", plan=increments,
                nodes=nodes, typed=text.split("FILE fqName:", 1)[0], bytecode=bytecode)


def oracle(role, n):
    if role == "null":
        return "missing"
    inc = {"off": 1, "on": 1, "admin": 10, "guest": -1}[role]
    score = ((n + inc + 2**31) % 2**32) - 2**31
    return f"{score} {str(role == 'admin' or (role == 'on' and score >= 0)).lower()}"


def verify(tmp):
    source = read(FIXTURE)
    if sha(source) != SOURCE:
        raise ValueError("unreviewed source")
    cp = compile_all(tmp / "original", {"": source})
    ir = lower(source, tmp / "original", cp)
    variants = [source.replace(a, b) for a, b in CHANGES]
    for v in variants:
        try:
            lower(v, tmp / "original", cp)
        except ValueError:
            continue
        raise ValueError("unreviewed syntax accepted")
    plan = "⟨%d,%d,%d⟩" % tuple(ir["plan"])
    generated = read("tools/ml50_kotlin.lean.in").replace("-- LOWERED", plan)
    check, output = tmp / "Check.lean", tmp / "reverse.kt"
    check.write_text(generated, encoding="utf8")
    numbers = [-2**31, -2**31+1, -11, -10, -2, -1, 0, 1, 2, 2**31-11, 2**31-10, 2**31-2, 2**31-1]
    rng = random.Random(137)
    while len(numbers) < 128:
        n = rng.randint(-2**31, 2**31-1)
        if n not in numbers:
            numbers.append(n)
    rows = list(itertools.product(ROLES, numbers))
    data = [f"{role} {n}" for role, n in rows]
    lines = run(["lake", "env", "lean", "--run", str(check), str(output)],
                "\n".join(data + INVALID) + "\n").splitlines()
    if lines[-len(INVALID):] != ["invalid"] * len(INVALID):
        raise ValueError("input guard failed")
    lines = lines[:-len(INVALID)]
    reverse = read(output)
    other = {"regen": reverse, **{f"m{i}": v for i, v in enumerate(variants)}}
    cp2 = compile_all(tmp / "generated", other)
    expected = [oracle(*row) for row in rows]
    observations = dict(source=execute(cp, "", rows), reverse=execute(cp2, "regen", rows), lean=lines[-len(rows):])
    if any(v != expected for v in observations.values()):
        raise ValueError("dispatch mismatch")
    mutants = []
    for i, variant in enumerate(variants):
        actual = execute(cp2, f"m{i}", rows)
        j = next(j for j, v in enumerate(actual) if v != expected[j])
        if execute(cp2, f"m{i}", [rows[j]]) != [actual[j]]:
            raise ValueError("unstable witness")
        mutants.append(dict(change=CHANGES[i], input=rows[j], actual=actual[j], expected=expected[j], sha256=sha(variant)))
    check_rejections(tmp, source, cp2)
    files = [FIXTURE, DRIVER, LOCK, "tools/ml50_kotlin.py", "tools/ml50_kotlin.lean.in",
             "formal/ML50/Kotlin.lean", "formal/ML50/ExtendedIR.lean", "tools/ml50_native_process.py"]
    for entry in LOG:
        entry["argv"] = [a.replace("\\", "/").replace(tmp.as_posix(), "{tmp}").replace(
            Path(os.getenv("ML50_KOTLIN", ".lake/kotlin137")).as_posix(), "{jars}") for a in entry["argv"]]
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), sdk="Kotlin 2.2.21 JVM 21",
                jvm=run(["java", "--version"]).strip(), ir=ir, seed=137, inputs=rows, expected=expected,
                lean=run(["lake", "env", "lean", "--version"]).strip(), observations=observations,
                invalid=INVALID, mutants=mutants, log=LOG, reverse=reverse, reverse_sha256=sha(reverse),
                generated_sha256=sha(generated), audit=lines[:-len(rows)], files={f: sha(read(f)) for f in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as directory:
        print(json.dumps(verify(Path(directory).relative_to(ROOT))))
