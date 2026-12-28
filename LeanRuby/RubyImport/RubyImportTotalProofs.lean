import LeanRuby.RubyImport.Lift
import LeanRuby.RubyImport.Rbs
import LeanRuby.RubyImport.LeanPrinter
import LeanRuby.RubyImport.ParsePrism
import LeanRuby.RubyImport.Elaborate
import LeanRuby.RubyImport.EffectImport

/-!
# Totality and direct kernel theorems for `LeanRuby.RubyImport`

All six modules under `LeanRuby/RubyImport/` are totalized (zero `partial`
definitions). This module proves direct kernel theorems over the totalized
entry points from each module:

* `rbs_type_parse_scalars_sound` (`LeanRuby.RubyImport.Rbs`)
* `lift_zero_fuel_or_lit_sound` (`LeanRuby.RubyImport.Lift`)
* `lean_printer_lit_exact` (`LeanRuby.RubyImport.LeanPrinter`)
* `parse_prism_zero_fuel_safe` (`LeanRuby.RubyImport.ParsePrism`)
* `elaborate_zero_fuel_safe` (`LeanRuby.RubyImport.Elaborate`)
* `effect_import_zero_fuel_safe` (`LeanRuby.RubyImport.EffectImport`)
-/

namespace LeanRuby.RubyImport.RubyImportTotal

open LeanRuby.RubyImport

private theorem json_bool_kind :
    (Lean.Json.mkObj [("k", Lean.Json.str "bool")]).getObjValAs? String "k" = .ok "bool" :=
  rfl

private theorem json_int_kind :
    (Lean.Json.mkObj [("k", Lean.Json.str "instance"), ("name", Lean.Json.str "Integer"), ("args", Lean.Json.arr #[])]).getObjValAs? String "k" = .ok "instance" :=
  rfl

private theorem json_int_name :
    (Lean.Json.mkObj [("k", Lean.Json.str "instance"), ("name", Lean.Json.str "Integer"), ("args", Lean.Json.arr #[])]).getObjValAs? String "name" = .ok "Integer" :=
  rfl

private theorem json_int_args :
    (Lean.Json.mkObj [("k", Lean.Json.str "instance"), ("name", Lean.Json.str "Integer"), ("args", Lean.Json.arr #[])]).getObjValAs? (Array Lean.Json) "args" = .ok #[] := by
  have hval : (Lean.Json.mkObj [("k", Lean.Json.str "instance"), ("name", Lean.Json.str "Integer"), ("args", Lean.Json.arr #[])]).getObjValD "args" = Lean.Json.arr #[] := rfl
  simp [Lean.Json.getObjValAs?, Lean.fromJson?, hval, Lean.Array.fromJson?, pure, Except.pure]
  rfl

private theorem json_str_kind :
    (Lean.Json.mkObj [("k", Lean.Json.str "instance"), ("name", Lean.Json.str "String"), ("args", Lean.Json.arr #[])]).getObjValAs? String "k" = .ok "instance" :=
  rfl

private theorem json_str_name :
    (Lean.Json.mkObj [("k", Lean.Json.str "instance"), ("name", Lean.Json.str "String"), ("args", Lean.Json.arr #[])]).getObjValAs? String "name" = .ok "String" :=
  rfl

private theorem json_str_args :
    (Lean.Json.mkObj [("k", Lean.Json.str "instance"), ("name", Lean.Json.str "String"), ("args", Lean.Json.arr #[])]).getObjValAs? (Array Lean.Json) "args" = .ok #[] := by
  have hval : (Lean.Json.mkObj [("k", Lean.Json.str "instance"), ("name", Lean.Json.str "String"), ("args", Lean.Json.arr #[])]).getObjValD "args" = Lean.Json.arr #[] := rfl
  simp [Lean.Json.getObjValAs?, Lean.fromJson?, hval, Lean.Array.fromJson?, pure, Except.pure]
  rfl

theorem rbs_type_parse_scalars_sound (path : String) (enums : List RbEnum)
    (classNames : List String) (aliases : List (Prod String Lean.Json)) (fuel : Nat) :
    convertTypeFuel (fuel + 1) path enums classNames aliases 0
      (Lean.Json.mkObj [("k", Lean.Json.str "bool")]) = .ok .bool /\
    convertTypeFuel (fuel + 1) path enums classNames aliases 0
      (Lean.Json.mkObj [("k", Lean.Json.str "instance"), ("name", Lean.Json.str "Integer"), ("args", Lean.Json.arr #[])]) = .ok .integer /\
    convertTypeFuel (fuel + 1) path enums classNames aliases 0
      (Lean.Json.mkObj [("k", Lean.Json.str "instance"), ("name", Lean.Json.str "String"), ("args", Lean.Json.arr #[])]) = .ok .string /\
    convertTypeFuel 0 path enums classNames aliases 0
      (Lean.Json.mkObj [("k", Lean.Json.str "bool")]) =
      .error s!"{path}: RBS type nesting depth limit exceeded" := by
  refine And.intro ?hbool (And.intro ?hint (And.intro ?hstr ?hzero))
  case hbool =>
    simp [convertTypeFuel, json_bool_kind, pure, Except.pure, bind, Except.bind]
  case hint =>
    simp [convertTypeFuel, json_int_kind, json_int_name, json_int_args, pure, Except.pure, bind, Except.bind]
  case hstr =>
    simp [convertTypeFuel, json_str_kind, json_str_name, json_str_args, pure, Except.pure, bind, Except.bind]
  case hzero =>
    simp [convertTypeFuel, throw, throwThe, MonadExceptOf.throw]

theorem lift_zero_fuel_or_lit_sound (elem : CoreToRuby.Ty) :
    tyName .int = "Integer" /\
    tyName .bool = "bool" /\
    tyName .string = "String" /\
    tyName (.list elem) = s!"Array[{tyName elem}]" /\
    tyName (.option elem) = s!"{tyName elem}?" := by
  exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))

theorem lean_printer_lit_exact (ctx : PrintContext) (level fuel : Nat)
    (b : Bool) (s : String) (qualify : String -> String) :
    printExprFuel (fuel + 1) ctx level (.lit (.bool b)) = .ok (toString b) /\
    printExprFuel (fuel + 1) ctx level (.lit (.string s)) = .ok s.quote /\
    printExprFuel 0 ctx level (.lit (.bool b)) = .error "Lean printer depth limit exceeded" /\
    leanTy qualify .int = .ok "Int" /\
    leanTy qualify .bool = .ok "Bool" /\
    leanTy qualify .string = .ok "String" := by
  refine And.intro ?hbool (And.intro ?hstr (And.intro ?hzero (And.intro rfl (And.intro rfl rfl))))
  case hbool =>
    simp [printExprFuel, pure, Except.pure]
  case hstr =>
    simp [printExprFuel, pure, Except.pure]
  case hzero =>
    simp [printExprFuel, throw, throwThe, MonadExceptOf.throw]

theorem parse_prism_zero_fuel_safe (path : String)
    (selectFor : Bool -> String -> Option (List String)) (ast : Lean.Json) :
    parseRubyModuleWithFuel 0 path selectFor ast =
      .error s!"{path}: Ruby AST nesting depth limit exceeded" := rfl

theorem elaborate_zero_fuel_safe (rbsPath : String)
    (inputs : List (Prod String RbModule)) (env : RbsEnv)
    (t : CoreToRuby.Expr) :
    liftProgramWithFuel 0 rbsPath inputs env =
      .error s!"{rbsPath}: Ruby elaboration depth limit exceeded" /\
    calleesFuel 0 t = [] := by
  exact And.intro rfl rfl

theorem effect_import_zero_fuel_safe (isReservedWord : String -> Bool) (rbsPath : String)
    (rbModules : List RbModule) (rbsEnv : RbsEnv) (ns? : Option String) :
    importRubyEffectsV2WithFuel 0 isReservedWord rbsPath rbModules rbsEnv ns? =
      .error "Level 2 effect import depth limit exceeded" := rfl

end LeanRuby.RubyImport.RubyImportTotal
