"""Differential Fortran matrix replay with integer-only binary rounding."""
import json
import os
from pathlib import Path
import random
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"tools"))
from ml50_native_process import LOG, WSL, run, sha

FIXTURE = "test/fixtures/ml50/fortran124/aggregate.f90"
DRIVER = "tools/ml50_fortran_driver.f90"
NATIVE = "tools/ml50_fortran_native.py"
SOURCE = "bc3e918a6283e0d986aed0fba3c9759af8a19a8c25896cc4d78ab43f2799d544"
MIN,MAX = -2**31,2**31-1
MUTANTS = [("sum(int(a, int64))","sum(int(a(:,1), int64))"),("picked = a(i,j)","picked = a(3-i,j)"),
           ("a(:,j)","a(:,4-j)"),("6_int64","5_int64"),("6.0_real32","5.0_real32"),
           ("6.0_real64","5.0_real64"),("average >=","average >"),("average <=","average <")]
VALID = """pure logical function valid(x)
  integer(int64), intent(in) :: x(8)
  valid = minval(x(:6)) >= -2147483648_int64 .and. maxval(x(:6)) <= 2147483647_int64 &
      .and. x(7) >= 1 .and. x(7) <= 2 .and. x(8) >= 1 .and. x(8) <= 3
end function
"""


def read(path):
    return Path(path).read_text(encoding="utf-8")


def native(jobs):
    batch = dict(packages=os.getenv("ML50_FORTRAN_PACKAGES",".lake/f124"),jobs=jobs)
    command = WSL+["python3","-I","-B",NATIVE]
    if os.getenv("ML50_FORTRAN_DOCKER"):
        command = ["docker","run","--rm","-i","--network=none","-v",str(ROOT)+":/repo:ro",
                   "-w","/repo","ml50-fortran124",*command]
    report = json.loads(run(command,json.dumps(batch)))
    return report.pop("answers"),report


# Exact fparser forms for this closed profile. Check syntax and bindings
# independently of the final source provenance check.
FORMS = [
    "PURE SUBROUTINE aggregate(a, i, j, total, picked, column, quotient, single, average, inside)",
    "USE iso_fortran_env, ONLY: int32, int64, real32, real64",
    "IMPLICIT NONE",
    "INTEGER(KIND = int32), INTENT(IN) :: a(2, 3), i, j",
    "INTEGER(KIND = int64), INTENT(OUT) :: total, picked, column, quotient",
    "REAL(KIND = real32), INTENT(OUT) :: single",
    "REAL(KIND = real64), INTENT(OUT) :: average",
    "LOGICAL, INTENT(OUT) :: inside",
    "total = SUM(INT(a, int64))",
    "picked = a(i, j)",
    "column = SUM(INT(a(:, j), int64))",
    "quotient = total / 6_int64",
    "single = REAL(total, real32) / 6.0_real32",
    "average = REAL(total, real64) / 6.0_real64",
    "inside = average >= - 10.0_real64 .AND. average <= 10.0_real64",
    "END SUBROUTINE aggregate",
]


class UnsupportedForm(ValueError):
    pass


def lower(source,nodes):
    operations = (["Subroutine_Stmt","Use_Stmt","Implicit_Stmt"] + ["Type_Declaration_Stmt"]*5
                  + ["Assignment_Stmt"]*7 + ["End_Subroutine_Stmt"])
    text = [n["text"] for n in nodes]
    if text != FORMS or [n["op"] for n in nodes] != operations:
        raise UnsupportedForm("unsupported Fortran declaration or expression")
    if sha(source) != SOURCE:
        raise ValueError("unsupported source")
    rows,cols = map(int,re.search(r"a\((\d+), (\d+)\)",text[3]).groups())
    divisor = int(re.search(r"/ (\d+)_int64",text[11])[1])
    limit = int(re.search(r"<= (\d+)\.0_real64",text[14])[1])
    types = ["int64"]*4+["real32","real64","logical"]
    for node,typ in zip(nodes[8:15],types,strict=True):
        if node["op"] != "Assignment_Stmt":
            raise ValueError("unsupported operation")
        node["type"] = typ
    if [n["span"] for n in nodes] != [[i,i] for i in range(1,17)]:
        raise ValueError("unreviewed source locations")
    return dict(profile="f2008-matrix/1",nodes=nodes,plan=[rows,cols,divisor,limit])


def cases():
    matrices = [[1,2,3,4,5,6],[MIN]*6,[MAX]*6,[MIN,MAX]*3]
    matrices += [[v,0,0,0,0,0] for v in [-61,-60,-59,-7,-1,0,1,7,59,60,61,2**24-1,2**24,2**24+1,2**24+3,MAX]]
    rng = random.Random(124)
    matrices += [[rng.randint(MIN,MAX) for _ in range(6)] for _ in range(108)]
    return [a+[i,j] for a in matrices for j in range(1,4) for i in (1,2)]


def invalid():
    rows = []
    for index,bounds in [(0,(MIN-1,MAX+1)),(5,(MIN-1,MAX+1)),(6,(0,3)),(7,(0,4))]:
        for n in bounds:
            row = [0]*6+[1,1]
            row[index] = n
            rows.append(row)
    return rows


def nearest(n,d):
    q,r = divmod(n,d)
    return q + int(2*r>d or (2*r==d and q%2==1))


def bits(total,width):
    # Nonzero magnitudes in this profile are all normal. Round the input
    # conversion and the division separately to nearest, ties to even.
    if total == 0:
        return 0
    p,bias = (23,127) if width==32 else (52,1023)
    n = abs(total)
    quantum = 1 << max(0,n.bit_length()-1-p)
    n = nearest(n,quantum)*quantum
    exponent = n.bit_length()-(6).bit_length()
    if (n << max(0,-exponent)) < (6 << max(0,exponent)):
        exponent -= 1
    mantissa = nearest(n << max(0,p-exponent),6 << max(0,exponent-p))
    encoded = ((exponent+bias-1)<<p)+mantissa
    return encoded-(1<<(width-1)) if total<0 else encoded


def oracle(row):
    a,b,c,d,e,f,i,j = row
    columns = [(a,b),(c,d),(e,f)]
    col = columns[j-1]
    n = sum(map(sum,columns))
    q = (abs(n)//6)*(-1 if n<0 else 1)
    return " ".join(map(str,[n,col[i-1],sum(col),q,bits(n,32),bits(n,64),int(-60<=n<=60)]))


def wire(rows):
    return "".join(" ".join(map(str,r))+"\n" for r in rows)


def job(routines,rows,opt="-O0"):
    return dict(program=read(DRIVER).replace("!ROUTINES",routines),opt=opt,data=str(len(rows))+"\n"+wire(rows))


def verify(tmp):
    source = read(FIXTURE)
    variants = [source.replace(a,b) for a,b in MUTANTS]
    negative = variants+[source.replace("a(i,j)","a(i,unbound)"),source.replace("real(real32)","real(real64)")]
    parsed,compiler = native([dict(parse=s) for s in [source,*negative]])
    ir = lower(source,parsed[0])
    for bad,tree in zip(negative,parsed[1:],strict=True):
        try:
            lower(bad,tree)
        except UnsupportedForm:
            continue
        raise ValueError("unreviewed AST accepted")
    plan = "⟨"+", ".join(map(str,ir["plan"]))+"⟩"
    lean = read("tools/ml50_fortran.lean.in").replace("-- LOWERED",plan)
    check,output = tmp/"Check.lean",tmp/"reverse.f90"
    check.write_text(lean,encoding="utf-8")
    rows = cases()
    expected = list(map(oracle,rows))
    lines = run(["lake","env","lean","--run",str(check),str(output)],wire(rows)).splitlines()
    reverse = read(output)
    jobs = [job(v,rows+invalid(),opt) for opt in ["-O0","-O2"] for v in (VALID+source,reverse)]
    jobs += [job(VALID+v,rows) for v in variants]
    results,runtime = native(jobs)
    if compiler != runtime or any(r["program"] != sha(j["program"]) for r,j in zip(results,jobs,strict=True)):
        raise ValueError("wrong compiler or source")
    lanes = [r.pop("lines") for r in results]
    if any(v[len(rows):] != ["guard"]*len(invalid()) for v in lanes[:4]):
        raise ValueError("failed narrowing guard")
    observations = dict(lean=lines[-len(rows):],source=lanes[0][:len(rows)],reverse=lanes[1][:len(rows)],
                        source_O2=lanes[2][:len(rows)],reverse_O2=lanes[3][:len(rows)])
    for lane,values in observations.items():
        if values != expected:
            i = next(i for i,v in enumerate(values) if v!=expected[i])
            raise ValueError((lane,rows[i],values[i],expected[i]))
    mutants,replays = [],[]
    for change,v,values in zip(MUTANTS,variants,lanes[4:],strict=True):
        i = next(i for i,o in enumerate(values) if o!=expected[i])
        mutants.append(dict(change=change,sha256=sha(v),input=rows[i],actual=values[i],expected=expected[i]))
        replays.append(job(VALID+v,[rows[i]],"-O2"))
    witnesses,replay = native(replays)
    if replay != compiler or [w["lines"] for w in witnesses] != [[m["actual"]] for m in mutants]:
        raise ValueError("unstable witness")
    files = [FIXTURE,DRIVER,NATIVE,"tools/ml50_fortran.py","tools/ml50_fortran.rb","tools/ml50_fortran.lean.in",
             "tools/ml50_native_process.py","formal/ML50/Fortran.lean","formal/ML50/ExtendedIR.lean"]
    return dict(commit=run(["git","rev-parse","HEAD"]).strip(),compiler=compiler,ir=ir,builds=results,
        replay=witnesses,lean=run(["lake","env","lean","--version"]).strip(),seed=124,inputs=rows,expected=expected,
        observations=observations,invalid=invalid(),mutants=mutants,audit=lines[:-len(rows)],log=LOG,
        reverse=reverse,reverse_sha256=sha(reverse),generated_sha256=sha(lean),
        files={p:sha(read(p)) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace("\\","/").replace(tmp.as_posix(),"{tmp}") for a in entry["argv"]]
        print(json.dumps(report))
