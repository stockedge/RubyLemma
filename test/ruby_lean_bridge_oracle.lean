import Lean
import RubyLeanBridge

open Lean
open LeanRuby.CoreToRuby
open RubyLeanBridge.ScalarBool

private partial def exprFromJson (j : Lean.Json) : Except String LeanRuby.CoreToRuby.Expr := do
  let op ← j.getObjValAs? String "op"
  match op with
  | "int" =>
      let v ← j.getObjValAs? Int "val"
      pure (.lit (.int v))
  | "bool" =>
      let v ← j.getObjValAs? Bool "val"
      pure (.lit (.bool v))
  | "var" =>
      let name ← j.getObjValAs? String "name"
      pure (.var name)
  | "neg" =>
      let a ← exprFromJson (← j.getObjVal? "a")
      pure (.prim .intNeg [a])
  | "not" =>
      let a ← exprFromJson (← j.getObjVal? "a")
      pure (.prim .boolNot [a])
  | "add" | "sub" | "mul" | "ediv" | "emod" | "lt" | "le" | "gt" | "ge" | "eq" | "beq" | "and" | "or" =>
      let l ← exprFromJson (← j.getObjVal? "l")
      let r ← exprFromJson (← j.getObjVal? "r")
      match op with
      | "add" => pure (.prim .intAdd [l, r])
      | "sub" => pure (.prim .intSub [l, r])
      | "mul" => pure (.prim .intMul [l, r])
      | "ediv" => pure (.prim .intEdiv [l, r])
      | "emod" => pure (.prim .intEmod [l, r])
      | "lt" => pure (.prim .intLt [l, r])
      | "le" => pure (.prim .intLe [l, r])
      | "gt" => pure (.prim .intLt [r, l])
      | "ge" => pure (.prim .intLe [r, l])
      | "eq" => pure (.prim .intEq [l, r])
      | "beq" => pure (.prim .boolEq [l, r])
      | "and" => pure (.prim .boolAnd [l, r])
      | "or" => pure (.prim .boolOr [l, r])
      | _ => throw s!"unreachable op {op}"
  | "ite" =>
      let c ← exprFromJson (← j.getObjVal? "c")
      let t ← exprFromJson (← j.getObjVal? "t")
      let f ← exprFromJson (← j.getObjVal? "f")
      pure (.cases c
        [{ ctorName := "Bool.true", binders := [], body := t },
         { ctorName := "Bool.false", binders := [], body := f }] none)
  | "let" =>
      let name ← j.getObjValAs? String "name"
      let rhs ← exprFromJson (← j.getObjVal? "rhs")
      let body ← exprFromJson (← j.getObjVal? "body")
      pure (.letE name rhs body)
  | "str_append" =>
      pure (.prim .strAppend [.lit (.string "a"), .lit (.string "b")])
  | "call" =>
      pure (.call "foo" [.lit (.int 1)])
  | "ctor" =>
      pure (.ctor "Pair" "mk" [.lit (.int 1), .lit (.int 2)])
  | other =>
      throw s!"unsupported oracle expr op: {other}"

private def evalToBridgeVal? : Except String Val → Option BridgeVal
  | .ok (.int n) => some (.int n)
  | .ok (.bool b) => some (.bool b)
  | _ => none

private def evalRubyToBridgeVal? : Except String RVal → Option BridgeVal
  | .ok (.int n) => some (.int n)
  | .ok (.bool b) => some (.bool b)
  | _ => none

private def ceskToBridgeVal? : RubyCore.Interp.RunResult → Option BridgeVal
  | .value (.int n) _ => some (.int n)
  | .value (.bool b) _ => some (.bool b)
  | _ => none

private def bridgeValToJson (bv : BridgeVal) : String × Lean.Json :=
  match bv with
  | .int n => ("int", toJson n)
  | .bool b => ("bool", toJson b)

private def evalCase (caseJson : Lean.Json) : IO Lean.Json := do
  let name ← IO.ofExcept (caseJson.getObjValAs? String "name")
  let exprJson ← IO.ofExcept (caseJson.getObjVal? "expr")
  let expr ← IO.ofExcept (exprFromJson exprJson)
  match embedPureCore? 64 expr with
  | none =>
      return Lean.Json.mkObj [("name", toJson name), ("embedded", toJson false)]
  | some ⟨_, t⟩ =>
      let expected := t.evalVal []
      let coreBv := evalToBridgeVal? (evalCore {} t.coreHeight [] expr)
      let rubyBv := evalRubyToBridgeVal? (evalRuby {} t.coreHeight [] (compileExpr expr))
      let ceskBv := ceskToBridgeVal? <|
        RubyCore.Interp.run (t.maxSteps + 1)
          (RubyCore.Machine.initOn RubyCore.Booted.heap t.toRubyCore)
      unless coreBv == some expected do
        throw <| IO.userError s!"evalCore mismatch on {name}: {repr coreBv} != {repr expected}"
      unless rubyBv == some expected do
        throw <| IO.userError s!"evalRuby mismatch on {name}: {repr rubyBv} != {repr expected}"
      unless ceskBv == some expected do
        throw <| IO.userError s!"RubyCore CESK mismatch on {name}: {repr ceskBv} != {repr expected}"
      let (tyName, valJson) := bridgeValToJson expected
      return Lean.Json.mkObj
        [ ("name", toJson name)
        , ("embedded", toJson true)
        , ("type", toJson tyName)
        , ("value", valJson)
        ]

def main (args : List String) : IO Unit := do
  let inputPath ← match args with
    | [path] => pure path
    | _ => throw <| IO.userError "usage: ruby_lean_bridge_oracle.lean <input.json>"
  let raw ← IO.FS.readFile inputPath
  let parsed ← IO.ofExcept (Lean.Json.parse raw)
  let cases ← IO.ofExcept parsed.getArr?
  let results ← cases.mapM evalCase
  IO.println (Lean.Json.arr results).compress
