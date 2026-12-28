import LeanRuby.Emit.Adt
import LeanRuby.Emit.Program

/-! # Direct kernel theorems for totalized `Adt` and `Program` emitter functions

Proves exact behavior of the newly totalized functions in `LeanRuby.Emit.Adt`
(`printTypeGuard`, `adtsReachableFrom`) and `LeanRuby.Emit.Program` (`findDefect`,
`printProgram?`), establishing zero `partial` across the entire `LeanRuby/Emit/`
directory. -/

namespace LeanRuby.Emit.EmitterTotal

open LeanRuby.Emit
open LeanRuby.CoreToRuby

private theorem str_join (a b c : String) : a ++ (b ++ c) = (a ++ b) ++ c :=
  String.append_assoc.symm

/-- `printTypeGuard` produces the exact `LeanRuntime` scalar guards for `.nat`,
`.int`, `.bool`, `.string`, and `none` for `.unit`. -/
theorem printTypeGuard_scalars_exact
    (adtGuards : Std.HashMap String String) (valExpr labelInterp : String)
    (depth : Nat) (boundedAdts : Std.HashSet String) :
    And
      (LeanRuby.Emit.printTypeGuard adtGuards valExpr labelInterp .nat depth boundedAdts =
        some s!"LeanRuntime.nat!({valExpr}, \"{labelInterp}\")")
      (And
        (LeanRuby.Emit.printTypeGuard adtGuards valExpr labelInterp .int depth boundedAdts =
          some s!"LeanRuntime.int!({valExpr}, \"{labelInterp}\")")
        (And
          (LeanRuby.Emit.printTypeGuard adtGuards valExpr labelInterp .bool depth boundedAdts =
            some s!"LeanRuntime.bool!({valExpr}, \"{labelInterp}\")")
          (And
            (LeanRuby.Emit.printTypeGuard adtGuards valExpr labelInterp .string depth boundedAdts =
              some s!"LeanRuntime.str!({valExpr}, \"{labelInterp}\")")
            (LeanRuby.Emit.printTypeGuard adtGuards valExpr labelInterp .unit depth boundedAdts =
              none)))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  next =>
    simp only [LeanRuby.Emit.printTypeGuard, Option.some.injEq, toString, String.append_assoc]
    simp only [str_join ", " "\""]
    rfl
  next =>
    simp only [LeanRuby.Emit.printTypeGuard, Option.some.injEq, toString, String.append_assoc]
    simp only [str_join ", " "\""]
    rfl
  next =>
    simp only [LeanRuby.Emit.printTypeGuard, Option.some.injEq, toString, String.append_assoc]
    simp only [str_join ", " "\""]
    rfl
  next =>
    simp only [LeanRuby.Emit.printTypeGuard, Option.some.injEq, toString, String.append_assoc]
    simp only [str_join ", " "\""]
    rfl
  next =>
    simp [LeanRuby.Emit.printTypeGuard]

/-- `printTypeGuard` recurses structurally on container types `.list .nat`,
`.option .int`, and `.prod .nat .bool`, producing exact nested Ruby guards. -/
theorem printTypeGuard_list_option_prod_exact
    (adtGuards : Std.HashMap String String) (valExpr labelInterp : String)
    (depth : Nat) (boundedAdts : Std.HashSet String) :
    And
      (LeanRuby.Emit.printTypeGuard adtGuards valExpr labelInterp (.list .nat) depth boundedAdts =
        some (s!"LeanRuntime.array!({valExpr}, \"{labelInterp}\").each_with_index.map \{ |v_{depth}, i_{depth}| " ++
          s!"LeanRuntime.nat!(v_{depth}, \"{labelInterp}[#\{i_{depth}}]\") }.freeze"))
      (And
        (LeanRuby.Emit.printTypeGuard adtGuards valExpr labelInterp (.option .int) depth boundedAdts =
          some (s!"LeanRuntime.option!({valExpr}, \"{labelInterp}\").then \{ |o_{depth}" ++
            s!"| LeanRuntime::INSTANCE_OF.bind_call(o_{depth}" ++
            s!", LeanRuntime::Option::Some) ? LeanRuntime::Option::Some.new(value: " ++
            s!"LeanRuntime.int!(LeanRuntime::DATA_DECONSTRUCT.bind_call(o_{depth}" ++
            s!")[0], \"{labelInterp}.value\")) : o_{depth} }"))
        (LeanRuby.Emit.printTypeGuard adtGuards valExpr labelInterp (.prod .nat .bool) depth boundedAdts =
          some (s!"LeanRuntime.prod!({valExpr}, \"{labelInterp}\") \{ |pa_{depth}, pb_{depth}| " ++
            s!"[LeanRuntime.nat!(pa_{depth}, \"{labelInterp}.fst\"), " ++
            s!"LeanRuntime.bool!(pb_{depth}, \"{labelInterp}.snd\")] }"))) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    simp only [LeanRuby.Emit.printTypeGuard, Option.some.injEq, toString, String.append_assoc]
    simp only [
      str_join ", " "\"",
      str_join ", " "i_",
      str_join "[#{" "i_"]
    rfl
  next =>
    simp only [LeanRuby.Emit.printTypeGuard, Option.some.injEq, toString, String.append_assoc]
    simp only [
      str_join ", " "\"",
      str_join "| LeanRuntime::INSTANCE_OF.bind_call(" "o_",
      str_join "LeanRuntime.int!(" "LeanRuntime::DATA_DECONSTRUCT.bind_call(",
      str_join ".value" "\""]
    rfl
  next =>
    simp only [LeanRuby.Emit.printTypeGuard, Option.some.injEq, toString, String.append_assoc]
    simp only [
      str_join ", " "\"",
      str_join ", " "pb_"]
    rfl

/-- `adtsReachableFrom` terminates immediately returning `seen` whenever `fuel = 0`
or the worklist is empty `[]`. -/
theorem adtsReachableFrom_zero_fuel_and_empty_exact
    (refsOf : String -> List String) (fuel : Nat)
    (seen : Std.HashSet String) (worklist : List String) :
    And
      (LeanRuby.Emit.adtsReachableFrom refsOf 0 seen worklist = seen)
      (LeanRuby.Emit.adtsReachableFrom refsOf fuel seen [] = seen) := by
  refine And.intro ?_ ?_
  next => rfl
  next => cases fuel <;> rfl

/-- `findDefect` rejects an unbound `.var "missing"` with the exact defect string. -/
theorem findDefect_unbound_var_rejected
    (arities : Std.HashMap String Nat) (bound : Std.HashSet String)
    (hUnbound : bound.contains "missing" = false) :
    And
      (LeanRuby.Emit.findDefect arities bound (.var "missing") =
        some "unbound variable `missing`")
      (LeanRuby.Emit.findDefect arities {} (.var "missing") =
        some "unbound variable `missing`") := by
  refine And.intro ?_ ?_
  next =>
    unfold LeanRuby.Emit.findDefect
    simp [hUnbound, toString]
  next =>
    unfold LeanRuby.Emit.findDefect
    simp [toString]

/-- `findDefect` rejects an arity-mismatched binary primitive `.prim .add [RExpr.litInt 1]`. -/
theorem findDefect_prim_arity_mismatch_rejected
    (arities : Std.HashMap String Nat) (bound : Std.HashSet String) :
    LeanRuby.Emit.findDefect arities bound (.prim .add [RExpr.litInt 1]) =
      some s!"primitive {repr RPrim.add} takes 2 operands, got 1" := by
  unfold LeanRuby.Emit.findDefect
  simp [LeanRuby.Emit.primArity, toString, String.append_assoc]
  rfl

/-- Minimal valid program used to verify `printProgram?` success and module-path checks. -/
def validSampleProgram : RProgram :=
  { adts := [],
    decls :=
      [{ name := "add_one",
         params := [Param.mk "x" .nat],
         retTy := .nat,
         body := .prim .add [.var "x", RExpr.litInt 1] }] }

/-- Program containing an unbound variable `"missing"` in method `"bad"`. -/
def invalidUnboundVarProgram : RProgram :=
  { adts := [],
    decls :=
      [{ name := "bad",
         params := [Param.mk "x" .nat],
         retTy := .nat,
         body := .var "missing" }] }

/-- `printProgram?` returns `.ok` on a valid program with a valid Ruby module path,
and returns `.error` on both an unbound variable defect and an invalid Ruby module path. -/
theorem printProgram_valid_ok_and_invalid_error :
    And
      (LeanRuby.Emit.printProgram? validSampleProgram
          { moduleName := some "ValidSample", preserveModuleName := true } =
        .ok (LeanRuby.Emit.printProgramUnchecked validSampleProgram
          { moduleName := some "ValidSample", preserveModuleName := true }))
      (And
        (LeanRuby.Emit.printProgram? invalidUnboundVarProgram {} =
          .error "bad: unbound variable `missing`")
        (LeanRuby.Emit.printProgram? validSampleProgram
            { moduleName := some "A:B", preserveModuleName := true } =
          .error "invalid Ruby module name `A:B` (expected e.g. `Payroll` or `Outer::Inner`)")) := by
  have hValidMod : LeanRuby.Emit.isValidRubyModulePath "ValidSample" = true := by
    decide
  have hInvalidMod : LeanRuby.Emit.isValidRubyModulePath "A:B" = false := by
    decide
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    simp only [LeanRuby.Emit.printProgram?, hValidMod, LeanRuby.Emit.validateProgram,
      LeanRuby.Emit.firstDuplicateMethodName?, validSampleProgram, RProgram.methods,
      RExpr.litInt]
    simp [bind, Except.bind, pure, Except.pure, LeanRuby.Emit.findDefect,
      LeanRuby.Emit.findDefectList, LeanRuby.Emit.primArity]
  next =>
    simp only [LeanRuby.Emit.printProgram?, LeanRuby.Emit.validateProgram,
      LeanRuby.Emit.firstDuplicateMethodName?, invalidUnboundVarProgram, RProgram.methods,
      toString]
    simp [bind, Except.bind, LeanRuby.Emit.findDefect, toString]
  next =>
    simp only [LeanRuby.Emit.printProgram?, hInvalidMod, toString]
    simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

end LeanRuby.Emit.EmitterTotal
