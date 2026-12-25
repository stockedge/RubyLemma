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

partial def lowerTyChecked (env : Environment) (e : Lean.Expr) : Except String Ty := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const nm _ =>
    if nm == ``Nat then return .nat
    else if nm == ``Int then return .int
    else if nm == ``Bool then return .bool
    else if nm == ``String then return .string
    else if nm == ``Unit || nm == ``PUnit || nm == ``lcErased || nm == ``lcVoid then return .unit
    else if nm == ``List then
      match args[0]? with
      | some elem => return .list (← lowerTyChecked env elem)
      | none => throw s!"`List` without its element type argument: `{e}`"
    else if nm == ``Option then
      match args[0]? with
      | some elem => return .option (← lowerTyChecked env elem)
      | none => throw s!"`Option` without its element type argument: `{e}`"
    else if nm == ``Prod then
      match args[0]?, args[1]? with
      | some a, some b => return .prod (← lowerTyChecked env a) (← lowerTyChecked env b)
      | _, _ => throw s!"`Prod` without both type arguments: `{e}`"
    else if unsupportedTyNames.contains nm then
      throw s!"unsupported type `{nm}` in verified Lean -> Ruby subset"
    else
      match env.find? nm with
      | some (.inductInfo _) => return .adt nm.toString
      | _ => throw s!"unsupported type `{nm}` in verified Lean -> Ruby subset"
  | .forallE .. => throw "higher-order function type is unsupported in verified Ruby subset"
  | _ => throw s!"unsupported type expression `{e}` in verified Lean -> Ruby subset"

partial def peelArrowN : Lean.Expr → Nat → Lean.Expr
  | .forallE _ _ body _, n + 1 => peelArrowN body n
  | e, _ => e

end LeanRuby.Frontend
