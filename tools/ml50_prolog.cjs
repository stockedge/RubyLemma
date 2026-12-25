"use strict"
const SWIPL = require("swipl-wasm")
const {readFileSync} = require("node:fs")
const {execFileSync} = require("node:child_process")
const root = require("node:path").join(__dirname, "..")

const assert = require("node:assert/strict")
const expectedFacts = [
  "ann/ann/own", "ann/doc/own", "ann/doc/group", "ann/log/group",
  "ben/log/group", "cy/doc/group", "cy/log/group", "cy/log/group",
  "dan/log/group", "dan/cy/group"
]
function queries() {
  const rows = []
  for (const u of ["U","ann","ben","cy","dan","unknown"])
    for (const r of ["R","ann","cy","doc","log","unknown"])
      for (const p of ["P","own","group","unknown"]) {
        const terms = [u,r,p]
        const answers = expectedFacts.filter(f => f.split("/").every((v,i) =>
          /^[A-Z]/.test(terms[i]) || terms[i] === v))
        rows.push([terms.join(","), answers.join(",") + "|" + (answers[0] ?? "")])
      }
  return rows
}
async function observe(src) {
  const sw = await SWIPL({arguments:["-q"], printErr: s => { throw Error(s) }})
  const pl = sw.prolog
  const version = pl.query("current_prolog_flag(version_data,V).").once().V.swi[0]
  assert.deepEqual(version.slice(0,3), [10,1,21])
  await pl.load_string(src)
  return queries().map(([args]) => {
    const text = ["permit","first"].map((pred,i) =>
      "findall([" + args + "]," + pred + "(" + args + "),Rows" + i + ")").join(",") + "."
    const result = pl.query(text).once()
    assert.equal(result.success, true)
    return [result.Rows0, result.Rows1].map(list => list.map(t => t.join("/")).join(",")).join("|")
  })
}

async function validate(src, emitted) {
  const sw = await SWIPL({arguments:["-q"]})
  const original = src.trimEnd().split("\n")
  const canonical = emitted.trimEnd().split("\n")
  assert.equal(original.length, canonical.length)
  const spans = []
  for (const [i,line] of original.entries()) {
    for (const term of [line,canonical[i]])
      assert.match(term, /^[A-Za-z0-9_ ,():!+\\-]+\.$/)
    const goal = "read_term_from_atom('" + line + "',A,[]),read_term_from_atom('" +
      canonical[i] + "',B,[]),A =@= B."
    assert.equal(sw.prolog.query(goal.replaceAll("\\","\\\\")).once().success, true, "unsupported clause " + (i+1))
    spans.push([i+1,0,line.length])
  }
  return spans
}

async function check(src, lean, emitted) {
  const spans = await validate(src, emitted)
  assert.equal(spans.length, 22)
  await assert.rejects(validate(src.replace("grant(G, R)", "grant(H, R)"), emitted))
  await assert.rejects(validate(src + "extra(x).\\n", emitted))
  const want = queries()
  assert.equal(want.length, 144)
  assert.deepEqual(lean, want.map(r => r[1]))
  const actual = await observe(src)
  assert.deepEqual(actual, lean)
  assert.deepEqual(await observe(emitted), actual)
  console.log("SWI 10.1.21 wasm", actual.length, require("node:crypto").createHash("sha256").update(actual.join("\n")).digest("hex"))
  for (const [from,to] of [
    [", !.", "."],
    ["\\+ denied(U, R)", "denied(U, R)"],
    ["grant(G, R)", "grant(_, R)"],
    ["person(U), candidate", "person(U), !, candidate"],
    ["grant(audit, log).", "grant(audit, doc)."]
  ]) {
    assert(src.includes(from))
    const rows = await observe(src.replace(from,to))
    const i = rows.findIndex((value,index) => value !== lean[index])
    assert(i >= 0, "mutant survived " + to)
    console.log(from, want[i][0], rows.filter((v,j) => v !== lean[j]).length)
  }
}

function runLean(input) {
  return execFileSync("lake", ["env","lean","--stdin"], {input, cwd:root, encoding:"utf8"}).replaceAll("\r","")
}
const original = readFileSync(root + "/test/fixtures/ml50/prolog146/access.pl","utf8").replaceAll("\r\n","\n")
const driver = readFileSync(root + "/tools/ml50_prolog.lean.in","utf8")
const leanRows = runLean(driver).trimEnd().split("\n")
const emitted = runLean("import ML50.Prolog\n#eval IO.println ML50.ExtendedIR.Prolog.emit\n")
check(original, leanRows, emitted).catch(error => { console.error(error); process.exitCode = 1 })
