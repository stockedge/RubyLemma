"use strict"
const { LuaFactory } = require("wasmoon")
const fs = require("node:fs")
const root = require("node:path").join(__dirname,"..")
const { execFileSync } = require("node:child_process")

const assert=require('node:assert/strict')
const variants=[["amount < limit","amount <= limit"], ["not enabled","enabled == nil"],
  ["amount == nil","amount == false"], ['math.type(amount) ~= "integer"', 'type(amount) ~= "number"'],
  ['"hole", nil', '"hole"'], ["rawget(row, 2)", "rawget(row, 5)"]]
async function compareLua(factory, original, generated, harness, expected){
  assert.equal(expected.length,488)
  async function observe(code){
    await factory.mountFile("rule.lua",code)
    const engine=await factory.createEngine()
    try {
      const rows=[]
      engine.global.set("print",s=>rows.push(s))
      await engine.doString(harness)
      assert.equal(rows.length,488)
      return rows
    } finally { engine.global.close() }
  }
  assert.deepEqual(await observe(original),expected)
  assert.deepEqual(await observe(generated),expected)
  console.log("matched",require('node:crypto').createHash("sha256").update(expected.join("\n")).digest("hex"))
  for(const [from,to] of variants){
    const rows=await observe(original.replace(from,to))
    const mismatches=rows.filter((v,i)=>v!==expected[i]).length
    assert(mismatches>0)
    console.log(from,mismatches)
  }
}

function read(name) {
  return fs.readFileSync(root + "/" + name,"utf8").replaceAll("\r\n","\n")
}
function lean(input) {
  return execFileSync("lake",["env","lean","--stdin"],{cwd:root,input,encoding:"utf8"}).replaceAll("\r\n","\n")
}
const expected=lean(read("tools/ml50_lua.lean.in")).trimEnd().split("\n")
const emitted=lean("import ML50.Lua\n#eval IO.println ML50.ExtendedIR.Lua.emit\n")
compareLua(new LuaFactory(),read("test/fixtures/ml50/lua143/rule.lua"),emitted,
  read("test/fixtures/ml50/lua143/main.lua"),expected).catch(e=>{console.error(e);process.exitCode=1})
