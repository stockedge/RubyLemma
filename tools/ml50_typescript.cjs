"use strict"
const assert = require("node:assert/strict")
const crypto = require("node:crypto")
const vm = require("node:vm")
const ts = require("typescript")
assert.equal(ts.version, "5.9.3")
assert.equal(process.versions.node, "24.18.0")
const hash = text => crypto.createHash("sha256").update(text).digest("hex")
const options = {
  strict:true, strictNullChecks:true, noImplicitReturns:true, noEmitOnError:true,
  target:ts.ScriptTarget.ES2022, module:ts.ModuleKind.CommonJS,
  types:[], lib:["lib.es2022.d.ts"], skipLibCheck:true
}

function compile(source, settings = options) {
  assert.equal(settings.strictNullChecks, true)
  const file = "policy.ts"
  const host = ts.createCompilerHost(settings)
  const get = host.getSourceFile.bind(host)
  host.getSourceFile = (name,...args) => name === file
    ? ts.createSourceFile(name,source,settings.target,true)
    : get(name,...args)
  const program = ts.createProgram([file],settings,host)
  const tree = program.getSourceFile(file)
  const errors = ts.getPreEmitDiagnostics(program)
  if (errors.length) throw Error("tsc " + errors.map(e=>e.code).join(","))
  const checker = program.getTypeChecker()
  const files = []
  const result = program.emit(tree,(path,body)=>files.push({path,body}))
  assert(!result.emitSkipped && files.length === 1 && files[0].path.endsWith("policy.js"))
  return {tree, checker, js:files[0].body}
}

function lower(source) {
  if (!/^[\x20-\x7e\n]+$/.test(source)) throw Error("source encoding")
  const {tree,checker,js}=compile(source)
  const nodes=[]
  function visit(node) {
    if (ts.isIdentifier(node)) {
      const symbol = checker.getSymbolAtLocation(node)
      const type = checker.getTypeAtLocation(node)
      if (!symbol || type.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown))
        throw Error("unresolved " + node.getText(tree))
    }
    if (ts.isPropertyAccessExpression(node) && node.expression.getText(tree)==="role") {
      const type=checker.typeToString(checker.getTypeAtLocation(node))
      nodes.push({field:node.name.text,type,start:node.getStart(tree),end:node.end})
    }
    ts.forEachChild(node,visit)
  }
  visit(tree)
  const fn=tree.statements[1]
  assert(ts.isFunctionDeclaration(fn) && fn.name.text==="permit")
  const sw=fn.body.statements[4]
  assert(ts.isSwitchStatement(sw))
  const member=sw.caseBlock.clauses[1]
  const ret=member.statements[1]
  assert(ts.isReturnStatement(ret) && ts.isConditionalExpression(ret.expression))
  const cmp=ret.expression.condition
  assert(ts.isBinaryExpression(cmp) && cmp.operatorToken.kind===ts.SyntaxKind.GreaterThanEqualsToken)
  const literal=cmp.right
  assert(ts.isNumericLiteral(literal) && /^(0|[1-9][0-9]{0,3})$/.test(literal.getText(tree)))
  const floor=Number(literal.text)
  const start=literal.getStart(tree), end=literal.end
  const types=Object.fromEntries(nodes.map(n=>[n.field,n.type]))
  assert.equal(types.credits,"number")
  assert.equal(types.quota,"bigint")
  assert.equal(types.active,"boolean")
  return {floor,start,end,nodes,js}
}
function tsc(source) {
  const path = require("node:path")
  const file = path.resolve("policy.ts")
  const js = path.resolve("policy.js")
  let output, status, log=""
  const sys = {...ts.sys,
    getExecutingFilePath:()=>require.resolve("typescript"),
    readFile:(name,encoding)=>path.resolve(name)===file?source:ts.sys.readFile(name,encoding),
    fileExists:name=>path.resolve(name)===file||ts.sys.fileExists(name),
    writeFile:(name,data)=>{assert.equal(path.resolve(name),js);output=data},
    write:text=>{log+=text},
    exit:code=>{status=code}
  }
  ts.executeCommandLine(sys,()=>{},["--strict","--strictNullChecks","--noImplicitReturns",
    "--noEmitOnError","--skipLibCheck","--target","ES2022","--lib","ES2022","--module","commonjs","policy.ts"])
  assert.equal(status,0,log)
  assert.equal(typeof output,"string")
  return output
}
const safe = Number.MAX_SAFE_INTEGER
const reserve = 9007199254740993n
const roles = [undefined,null,{kind:"guest"},false,[],{kind:"other"},
  {kind:"member",credits:10n},{kind:"member",credits:0.5},
  {kind:"admin",quota:10,active:true},{kind:"admin",quota:10n,active:1},
  ...[-1,0,1,9,10,11,20,safe-1,safe,safe+1].map(credits=>({kind:"member",credits})),
  ...[-1n,0n,reserve-1n,reserve,reserve+1n,reserve+10n,reserve+BigInt(safe),2n**100n]
    .flatMap(quota=>[false,true].map(active=>({kind:"admin",quota,active})))]
const costs=[-1,0,1,9,10,11,safe-10,safe-1,safe,safe+1,NaN,Infinity,0.25,null,undefined,1n,"10"]
const cases=roles.flatMap(role=>costs.map(cost=>[role,cost]))
const natural=x=>typeof x==="number" && Number.isInteger(x) && x>=0 && x<=safe

function oracle(role,cost,floor){
  if(!natural(cost)) return "invalid"
  if(role===undefined) return "missing"
  if(role===null) return "anonymous"
  if(role.kind==="guest") return "deny"
  if(role.kind==="member" && natural(role.credits))
    return BigInt(role.credits)>=BigInt(cost)+BigInt(floor) ? "allow":"deny"
  if(role.kind==="admin" && typeof role.active==="boolean" && typeof role.quota==="bigint")
    return role.active && role.quota-reserve>=BigInt(cost) ? "allow":"deny"
  return "invalid"
}

function execute(js){
  const context={exports:{}}
  vm.runInNewContext(js,context,{timeout:2000})
  return cases.map(pair=>context.exports.permit(...pair))
}

function guard(source,emitted){
  const ir=lower(source)
  const needle=ir.floor+" <= role.credits - cost"
  assert(emitted.includes(needle))
  assert.equal(source,emitted.replace(needle,"role.credits - cost >= "+ir.floor))
  return ir
}

function check(source,emitted,model){
  const ir=guard(source,emitted)
  const expected=cases.map(([r,c])=>oracle(r,c,ir.floor))
  assert.equal(expected.length,612)
  assert.deepEqual(model,expected)
  console.log(JSON.stringify({floor:ir.floor,start:ir.start,end:ir.end,nodes:ir.nodes}))
  for (const text of [source,emitted]){
    const js=tsc(text)
    assert.equal(js,compile(text).js)
    assert(!js.includes("type Role") && !js.includes(": Role"))
    const actual=execute(js)
    assert.deepEqual(actual,expected)
    console.log(hash(js),hash(actual.join("\n")))
  }
  assert.throws(()=>guard(source.replace("role.active &&","!role.active &&"),emitted))
  assert.throws(()=>guard(source+"\n",emitted))
  assert.throws(()=>compile(source,{...options,strictNullChecks:false}),assert.AssertionError)
  for(const [a,b,code] of [
    ["role.credits - cost","role.unknown - cost",2339],
    ["BigInt(cost) +","cost +",2365],
    ["role.active &&","notResolved &&",2304],
    ["if (role === null) return \"anonymous\";","",18047]
  ]){
    assert.throws(()=>compile(source.replace(a,b)),new RegExp("tsc .*"+code))
  }
  for(const [a,b] of [
    ["role === undefined","role == undefined"],
    ["cost >= ","cost > "],
    ["role.active &&","!role.active &&"],
    ["9007199254740993n","9007199254740992n"],
    ["Number.isSafeInteger(cost)","Number.isInteger(cost)"],
    ["role.credits - cost","role.credits + cost"],
    ["case \"guest\": return \"deny\"","case \"guest\": return \"allow\""]
  ]){
    const mutant=source.replace(a,b)
    assert.notEqual(source,mutant)
    const actual=execute(compile(mutant).js)
    const changed=actual.flatMap((v,i)=>v===expected[i]?[]:[i])
    assert(changed.length>0,a)
    const i=changed[0]
    console.log(a,changed.length,i,expected[i],actual[i])
  }
}
const {execFileSync}=require("node:child_process")
const fs=require("node:fs")
const path=require("node:path")
const root=path.resolve(__dirname,"..")
const read=file=>fs.readFileSync(path.join(root,file),"utf8").replaceAll("\r\n","\n")
const lean=input=>execFileSync("lake",["env","lean","--stdin"],{
  input,encoding:"utf8",cwd:root,timeout:60000
}).replaceAll("\r\n","\n")
const source=read("test/fixtures/ml50/typescript153/policy.ts")
const driver=read("tools/ml50_typescript.lean.in")
const ir=lower(source)
const emitted=lean(driver+"\n#eval IO.println (ML50.ExtendedIR.TypeScript.emit "+ir.floor+")\n")
const model=lean(driver+"\n#eval cases153 "+ir.floor+"\n").trimEnd().split("\n")
const proofs=["iff_spec","exactSubtraction","erasedCost","nullish","precisionBoundary"]
const names=proofs.map(p=>"ML50.ExtendedIR.TypeScript."+p)
const audit=lean(driver+"\n"+names.map(n=>"#check "+n+"\n#print axioms "+n).join("\n"))
for(const n of names){
  const lines=audit.split("\n").filter(line=>line.startsWith("'"+n+"' "))
  assert.equal(lines.length,1)
  if(lines[0]==="'"+n+"' does not depend on any axioms") continue
  const list=lines[0].match(/depends on axioms: \[([^\]]+)\]$/)
  assert(list && list[1].split(", ").every(a=>["propext","Classical.choice","Quot.sound"].includes(a)))
}
console.log(JSON.stringify({
  issue:153,revision:execFileSync("git",["rev-parse","HEAD"],{cwd:root,encoding:"utf8"}).trim(),
  node:process.version,typescript:ts.version,options,domain:cases.length,
  source:hash(source),emitted:hash(emitted),driver:hash(driver),proofs:audit
}))
check(source,emitted,model)
