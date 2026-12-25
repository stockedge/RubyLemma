"""Run Swift 6 in a private Linux directory. Trap probes always use child processes."""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import tempfile

SILGEN = "e6592906880c4d570b70cdd4a0b3f4a8aa3e2eab418a15b0b0f1fc43f1a8c9f4"


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()


def run(args, data="", diagnostic=None, trap=False):
    p = subprocess.run(args, input=data, capture_output=True, encoding="utf-8", cwd=work, env=env, timeout=25)
    if trap:
        if p.returncode != -signal.SIGILL or p.stdout:
            raise ValueError(("expected SIGILL",p.returncode,p.stdout[:100],p.stderr[:160]))
        return p.returncode
    if diagnostic:
        if p.returncode <= 0 or diagnostic not in p.stderr:
            raise ValueError((diagnostic,p.returncode,p.stderr[:300]))
        return diagnostic
    if p.returncode or p.stderr.strip():
        raise ValueError((p.returncode,p.stderr[:500],p.stdout[:100]))
    return p.stdout


def lower(source):
    (work/"decision.swift").write_text(source)
    args = [*compiler,"-module-name","Profile","decision.swift"]
    ast = run(args+["-dump-ast"])
    early = run(args+["-emit-silgen"])
    sil = run(args+["-Onone","-emit-sil"])
    if digest(early) != SILGEN:
        raise ValueError(("unreviewed SIL",digest(early)))
    checked = sil.split("// checked(",1)[1].split("} // end sil function",1)[0]
    if "sadd_with_overflow_Int64" not in checked or '"arithmetic overflow"' not in checked:
        raise ValueError("no checked addition")
    nodes = []
    for line in ast.splitlines():
        match = re.search(r'\((func_decl|var_decl) range=\[decision.swift:(\d+):(\d+) - line:(\d+):(\d+)\] "([^"]+)" interface_type="([^"]+)"',line)
        if match:
            op,a,b,c,d,name,typ = match.groups()
            nodes.append(dict(op=op,span=list(map(int,[a,b,c,d])),name=name,type=typ))
    def literal(line):
        match = re.search(r'integer_literal_expr type="Int" location=decision.swift:'+str(line)+r':(\d+) .*?value="(\d+)"',ast)
        col,value = match.groups()
        if not source.splitlines()[line-1][int(col)-1:].startswith(value):
            raise ValueError("bad literal span")
        return int(value)
    cap = int(re.search(r'integer_literal \$Builtin.IntLiteral, (\d{3}) ',early)[1])
    if cap != int(re.search(r'location=decision.swift:23:65 .*?value="(\d+)"',ast)[1]):
        raise ValueError("cap mismatch")
    if not any(n["type"]=="(Role?, Int, Int) -> String" for n in nodes):
        raise ValueError("bad decision signature")
    # swiftc prints process-local pointers in anonymous accessor declarations
    # and opaque interpolation expressions. Preserve all source literals.
    stable = re.sub(r"(?<=<anonymous @ )0x[0-9a-f]+(?=>)", "ADDR", ast)
    stable = re.sub(r'(?m)^([ \t]*\(opaque_value_expr [^\n]* ")0x[0-9a-f]+("\))$', r'\1ADDR\2', stable)
    return dict(profile="swift613-decision/1",plan=[cap,literal(20)],nodes=nodes,
                silgen=digest(early),checked=checked,ast=digest(stable))


def execute(batch):
    version = run(["swiftc","--version"]).strip()
    if not version.startswith("Swift version 6.1.3 ") or "x86_64" not in version:
        raise ValueError(version)
    result = dict(version=version,flags=compiler)
    if "source" in batch:
        source = batch["source"]
        result["ir"] = lower(source)
        result["errors"] = []
        for old,new,diagnostic in batch["bad"]:
            (work/"bad.swift").write_text(source.replace(old,new))
            result["errors"].append(run([*compiler,"-typecheck","bad.swift"],diagnostic=diagnostic))
        return result
    answers = []
    (work/"main.swift").write_text(batch["driver"])
    for job in batch["jobs"]:
        (work/"decision.swift").write_text(job["program"])
        run([*compiler,job["opt"],"-use-ld=bfd","decision.swift","main.swift","-o","runner"])
        lines = run(["./runner"],job["data"]).splitlines()
        if len(lines) != job["data"].count("\n"):
            raise ValueError("truncated output")
        signals = []
        if job["probe"]:
            for row,line in zip(job["data"].splitlines(),lines,strict=True):
                if line.endswith(" trap"):
                    _,a,b = row.split()
                    signals.append([a,b,run(["./runner",a,b],trap=True)])
            if run(["./runner","40","2"]) != "42\n":
                raise ValueError("bad checked control")
        answers.append(dict(lines=lines,opt=job["opt"],signals=signals,program=digest(job["program"]),
                            binary=hashlib.sha256((work/"runner").read_bytes()).hexdigest()))
    result["answers"] = answers
    return result


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    batch = json.load(sys.stdin)
    with tempfile.TemporaryDirectory(prefix="ml50-swift-run-") as directory:
        work = Path(directory)
        root = Path(batch["root"])
        swift = root/"usr/libexec/swift"
        env = dict(os.environ,HOME=directory,SWIFT_BACKTRACE="enable=no",TMPDIR=directory,
                   PATH=str(swift/"bin")+":"+os.environ["PATH"],
                   LD_LIBRARY_PATH=":".join(map(str,[swift/"lib/swift/linux",swift/"lib/swift/host",
                                                       root/"usr/lib/x86_64-linux-gnu"])))
        compiler = ["swiftc","-swift-version","6","-warnings-as-errors"]
        print(json.dumps(execute(batch)))
