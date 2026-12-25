"use strict"
const core=require("@abaplint/core")
const assert=require("node:assert/strict")
const crypto=require("node:crypto")
const fs=require("node:fs")
const root=require("node:path").join(__dirname,"..")
const {execFileSync}=require("node:child_process")
function parse(source) {
  const reg=new core.Registry().addFile(new core.MemoryFile("zml_fee147.prog.abap",source)).parse()
  const obj=reg.getFirstObject()
  const statements=obj.getABAPFiles()[0].getStatements()
  const issues=new core.SyntaxLogic(reg,obj).run().issues
  return {statements,issues}
}
function lower(source) {
  const {statements,issues}=parse(source)
  assert.deepEqual(issues.map(i=>i.getMessage()),[])
  const ir=statements.map(s=>({
    op:s.get().constructor.name, text:s.concatTokens(),
    line:s.getFirstToken().getStart().getRow(),
    col:s.getFirstToken().getStart().getCol(),
    end:s.getLastToken().getEnd().getCol()
  }))
  assert(!ir.some(s=>s.op==="Unknown"))
  assert.equal(crypto.createHash("sha256").update(source).digest("hex"),
    "394957fdd3006e95fc6b50e1e73094529ba129159c39b6e4fe7a72c51b320550")
  assert.equal(ir.filter(s=>s.op==="InsertInternal").length,2)
  assert.equal(ir.filter(s=>s.op==="ReadTable").length,1)
  const guard=ir.find(s=>s.op==="ElseIf" && s.text.includes(" > "))
  const [,major,minor]=guard.text.match(/^ELSEIF doc-amount > '(\d+)\.(\d\d)'\.$/)
  return {ir, lastSafe:Number(major)*100+Number(minor)}
}

function check(source,rows) {
  const plan=lower(source)
  assert.equal(plan.lastSafe,99999-125)
  for(const [from,to] of [["UNIQUE","NON-UNIQUE"],["IS INITIAL","IS NOT INITIAL"],
    ["sy-subrc","unknown_symbol"],["998.74","998.75"],["DECIMALS 2","DECIMALS 1"]]){
    assert.throws(()=>lower(source.replace(from,to)))
  }
  const amounts=[-99999,-1,0,1,9999,10000,10001,99874,99875,99999]
  const expected=[]
  for(const a of amounts) for(const b of amounts) for(const k of [1,2]){
    const table=new Map([[1,a]])
    const duplicate=table.has(k)
    if(!duplicate) table.set(k,b)
    for(const q of [1,2,3]){
      const value=table.get(q)
      let label
      if(value===undefined) label="missing 0"
      else if(value===0) label="initial 0"
      else if(value<0) label="credit 0"
      else if(value<10000) label="waived 0"
      else if(value+125>99999) label="overflow 0"
      else label="charged "+(value+125)
      expected.push([duplicate?4:0,table.has(q)?0:4,label].join(" "))
    }
  }
  assert.equal(rows.length,600)
  assert.deepEqual(rows,expected)
  console.log(plan.ir.length,rows.length,crypto.createHash("sha256").update(rows.join("\n")).digest("hex"))
  return plan
}

function read(name){
  return fs.readFileSync(name,"utf8").replaceAll("\r\n","\n")
}
const source=read(root+"/test/fixtures/ml50/abap147/zml_fee147.prog.abap")
const input=read(root+"/tools/ml50_abap.lean.in")
const rows=execFileSync("lake",["env","lean","--stdin"],{cwd:root,encoding:"utf8",input}).trimEnd().split(/\r?\n/)
const plan=check(source,rows)
if(process.argv[2]==="--model" && process.argv.length===3){
  console.log(JSON.stringify(plan))
}else{
  assert.equal(process.argv.length,3,"supply an SAP trace or --model")
  const observations=read(process.argv[2]).replace(/\n$/,"").split("\n")
  assert.deepEqual(observations,rows)
  console.log("Trace content matched. Verify SAP provenance separately.")
}
