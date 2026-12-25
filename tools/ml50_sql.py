"""PostgreSQL 18 permission aggregation. SQL stays local to a fresh server."""
import json
import os
from pathlib import Path
import random
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / ".lake/sql117")]
from ml50_native_process import LOG, WSL, run, sha
import sqlglot
from sqlglot import exp

FIXTURE = "test/fixtures/ml50/sql117/permissions.sql"
AST = "adapters/ml50/sql/permissions.ast"
PROFILE = "postgres18-permissions/1"
MIN, MAX = -2**31, 2**31 - 1
TYPES = {"m.role_id": "int4?", "m.active": "bool?", "p.role_id": "int4?",
         "p.scope": "text", "p.weight": "int4?", "p.allowed": "bool?",
         "matches": "int8", "resource": "text"}
MUTATIONS = [("m.active AND", "m.active OR"), ("m.role_id = p.role_id", "m.role_id IS NOT DISTINCT FROM p.role_id"),
             ("COUNT(*)", "COUNT(DISTINCT m.role_id)"), ("COUNT(p.weight)", "COUNT(*)"),
             ("SUM(p.weight)", "MAX(p.weight)"), ("matches DESC", "matches ASC"),
             ("resource ASC", "resource DESC"), ("p.scope COLLATE", "lower(p.scope) COLLATE")]


def lower(source):
    if sqlglot.__version__ != "27.29.0" or not source.isascii():
        raise ValueError("unsupported SQLGlot version or non-ASCII program")
    statements = sqlglot.parse(source, read="postgres")
    if len(statements) != 1 or not isinstance(statements[0], exp.Select):
        raise ValueError("expected one SELECT")
    query = statements[0]
    if (query.dump() != json.loads(Path(AST).read_text()) or
            query.sql(dialect="postgres") != " ".join(source.split()).removesuffix(";")):
        raise ValueError("unreviewed PostgreSQL syntax, identifier or operation")
    nodes = []
    for col in query.find_all(exp.Column):
        span = col.this.meta
        start, end = span["start"], span["end"] + 1
        if source[start:end] != col.name or col.sql() not in TYPES:
            raise ValueError("unresolved column")
        nodes.append(dict(symbol=col.sql(), type=TYPES[col.sql()], start=start, end=end))
    aggs = {("count", "*"): "countStar", ("count", "p.weight"): "countWeight",
            ("sum", "p.weight"): "sumWeight"}
    aggregates = [aggs[x.this.key, x.this.this.sql()] for x in query.expressions[1:]]
    order = {("matches", True): "matchesDesc", ("resource", False): "resourceAscC"}
    keys = [order[x.this.name, x.args["desc"]] for x in query.args["order"].expressions]
    join = query.args["joins"][0].args["on"]
    key = {("m.role_id", "p.role_id"): "roleId"}[join.this.sql(), join.expression.sql()]
    return dict(profile=PROFILE, dialect="postgres", nodes=nodes, join=key, aggregates=aggregates,
                order=keys, predicate=query.args["where"].this.sql(), collation="C",
                outputs=["text", "int8", "int8", "int8?"], ast_sha256=sha(Path(AST).read_text()))


def cases():
    one = [1, True]
    yield [one, one, [1, True, "A", MAX], [1, True, "A", MAX], [1, True, "a", None]]
    yield [one, [2, False], [1, True, "a", None], [1, True, "Z", MIN], [1, True, "é", MAX]]
    yield [[None, True], [1, None], [None, True, "a", 0], [1, True, "A", 1], [1, None, "a", 2]]
    rng = random.Random(117)
    for _ in range(253):
        key = rng.choice([None, MIN, 0, 1, MAX])
        def flags():
            return [rng.choice([key, key, key, None, 1, 0]), rng.choice([True, True, True, False, None])]
        yield [flags(), flags()] + [flags() + [rng.choice(["A", "a", "Z", "é"]),
              rng.choice([None, MIN, -1, 0, 1, MAX, rng.randint(MIN, MAX)])] for _ in range(3)]


def reference(row):
    # Independent multiplicity calculation rather than enumerating joined pairs.
    from collections import Counter
    owners = Counter(role for role, active in row[:2] if active is True and role is not None)
    stats = {}
    for role, allow, label, value in row[2:]:
        n = owners[role]
        if not n or allow is not True:
            continue
        count, known, total = stats.get(label, (0, 0, 0))
        stats[label] = count + n, known + n * (value is not None), total + n * (value or 0)
    labels = sorted(stats, key=lambda k: (-stats[k][0], k.encode()))
    return "|".join(f"{k}:{n}:{c}:{s if c else '_'}" for k in labels for n,c,s in [stats[k]]) or "-"


def wire(row):
    return " ".join("_" if x is None else str(int(x)) if isinstance(x, bool) else str(x)
                    for record in row for x in record)


def query(row, program, wide=False):
    def literal(x, typ):
        if isinstance(x, str) and x not in ("A", "Z", "a", "é"):
            raise ValueError("invalid label")
        value = "NULL" if x is None else repr(x) if isinstance(x, str) else str(x)
        return f"({value})::{typ}"
    def values(records, schema):
        return ", ".join("(" + ",".join(literal(x,t) for x,t in zip(r, schema, strict=True)) + ")" for r in records)
    num = "bigint" if wide else "integer"
    members = values(row[:2], [num, "boolean"])
    permissions = values(row[2:], [num, "boolean", "text", num])
    return (f"WITH membership(role_id,active) AS (VALUES {members}), "
            f"permission(role_id,allowed,scope,weight) AS (VALUES {permissions})\n{program}\n")


def postgres(jobs, invalid):
    sql = "".join(query(r, p, wide) + "\\echo .\n" for r,p,wide in jobs)
    data = json.dumps(dict(sql=sql, invalid=invalid))
    result = json.loads(run(WSL + ["python3", "-I", "-B", "tools/ml50_sql_pg.py"], data))
    blocks = result.pop("rows").split(".\n")
    if blocks.pop() != "" or len(blocks) != len(jobs):
        raise ValueError("truncated PostgreSQL replay")
    result["input_sha256"] = sha(data)
    return ["|".join(b.splitlines()) or "-" for b in blocks], result


def verify(tmp):
    source = Path(FIXTURE).read_text()
    ir = lower(source)
    rejected = []
    for a,b in [("m.active", "active"), ("p.allowed", "p.absent"), ("COUNT(*)", "random()"),
                ("JOIN", "LEFT JOIN"), (";", "; SELECT 1;"), ('"C"', '"POSIX"')]:
        try:
            lower(source.replace(a,b))
        except ValueError:
            rejected.append([a,b])
        else:
            raise RuntimeError("accepted unreviewed AST")
    def terms(names):
        return "[" + ", ".join("." + name for name in names) + "]"
    plan = "⟨." + ir["join"] + ", " + terms(ir["aggregates"]) + ", " + terms(ir["order"]) + "⟩"
    lean = Path("tools/ml50_sql.lean.in").read_text(encoding="utf-8").replace("-- LOWERED", plan)
    check = tmp / "Check.lean"
    check.write_text(lean, encoding="utf-8")
    rows = list(cases())
    expected = list(map(reference, rows))
    lines = run(["lake", "env", "lean", "--run", str(check), str(tmp / "reverse.sql")],
                "".join(wire(r)+"\n" for r in rows)).splitlines()
    reverse = (tmp / "reverse.sql").read_text()
    bad = []
    for index, field in [(0,0), (2,0), (2,3)]:
        for value in (MIN-1, MAX+1):
            row = [r.copy() for r in rows[0]]
            row[index][field] = value
            bad.append(row)
    variants = [source.replace(a,b) for a,b in MUTATIONS]
    jobs = [(r, p, p == reverse) for p in [source, reverse, *variants] for r in rows]
    batch, db = postgres(jobs, [query(r, reverse, True) for r in bad])
    size = len(rows)
    observed = dict(lean=lines[-size:], source=batch[:size], reverse=batch[size:2*size])
    for name, values in observed.items():
        if values != expected:
            i = next(i for i,v in enumerate(values) if v != expected[i])
            raise ValueError((name, i, rows[i], values[i], expected[i]))
    mutants, replays = [], []
    for j, variant in enumerate(variants):
        values = batch[(2+j)*size:(3+j)*size]
        i = next(i for i,v in enumerate(values) if v != expected[i])
        mutants.append(dict(change=MUTATIONS[j], sha256=sha(variant), input=rows[i],
                            expected=expected[i], actual=values[i]))
        replays.append((rows[i], variant, False))
    rerun, replay = postgres(replays, [])
    if rerun != [m["actual"] for m in mutants] or len(db["errors"]) != len(bad):
        raise ValueError("missing guard rejection or unstable mutation")
    files = [FIXTURE, AST, "adapters/ml50/sql/requirements.txt",
             "tools/ml50_sql.py", "tools/ml50_sql.rb", "tools/ml50_sql.lean.in",
             "tools/ml50_native_process.py", "tools/ml50_sql_pg.py", "formal/ML50/Sql.lean",
             "formal/ML50/ExtendedIR.lean"]
    return dict(commit=run(["git", "rev-parse", "HEAD"]).strip(), sdk=sqlglot.__version__, db=db,
                replay=replay, lean=run(["lake", "env", "lean", "--version"]).strip(), ir=ir,
                seed=117, inputs=rows, expected=expected, observations=observed, invalid=bad,
                rejected=rejected, mutants=mutants, audit=lines[:-size], log=LOG, reverse=reverse,
                reverse_sha256=sha(reverse), generated_sha256=sha(lean),
                files={p:sha(Path(p).read_text(encoding="utf-8")) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        tmp = Path(directory).resolve().relative_to(ROOT)
        report = verify(tmp)
        for entry in LOG:
            entry["argv"] = [a.replace(str(tmp), "{tmp}").replace("\\", "/") for a in entry["argv"]]
        print(json.dumps(report))
