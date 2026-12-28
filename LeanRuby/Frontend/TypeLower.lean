import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import LeanRuby.CoreToRuby.Core

/-!
Lowering of kernel/LCNF type expressions to Core `Ty`. Everything outside the supported
first-order subset is an error instead of being approximated.
-/

namespace LeanRuby.Frontend

open Lean
open Lean.Compiler.LCNF
open LeanRuby.CoreToRuby

private def unsupportedTyNames : List Name :=
  [``Float, ``Char, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Array, ``ByteArray, ``FloatArray]

def lowerTyChecked (env : Environment) (e : Lean.Expr) (maxDepth : Nat := 1024) : Except String Ty :=
  match maxDepth with
  | 0 => .error s!"type lowering depth limit exceeded while lowering `{e}`"
  | depth + 1 =>
    match e.getAppFn with
    | .const nm _ =>
      if nm == ``Nat then .ok .nat
      else if nm == ``Int then .ok .int
      else if nm == ``Bool then .ok .bool
      else if nm == ``String then .ok .string
      else if nm == ``Unit || nm == ``PUnit || nm == ``lcErased || nm == ``lcVoid then .ok .unit
      else if nm == ``List then
        match e.getAppArgs[0]? with
        | some elem => do return .list (← lowerTyChecked env elem depth)
        | none => .error s!"`List` without its element type argument: `{e}`"
      else if nm == ``Option then
        match e.getAppArgs[0]? with
        | some elem => do return .option (← lowerTyChecked env elem depth)
        | none => .error s!"`Option` without its element type argument: `{e}`"
      else if nm == ``Prod then
        let args := e.getAppArgs
        match args[0]?, args[1]? with
        | some a, some b => do return .prod (← lowerTyChecked env a depth) (← lowerTyChecked env b depth)
        | _, _ => .error s!"`Prod` without both type arguments: `{e}`"
      else if unsupportedTyNames.contains nm then
        .error s!"unsupported type `{nm}` in verified Lean -> Ruby subset"
      else
        match env.find? nm with
        | some (.inductInfo _) => .ok (.adt nm.toString)
        | _ => .error s!"unsupported type `{nm}` in verified Lean -> Ruby subset"
    | .forallE .. => .error "higher-order function type is unsupported in verified Ruby subset"
    | _ => .error s!"unsupported type expression `{e}` in verified Lean -> Ruby subset"

def peelArrowN : Lean.Expr → Nat → Lean.Expr
  | .forallE _ _ body _, n + 1 => peelArrowN body n
  | e, _ => e

end LeanRuby.Frontend
