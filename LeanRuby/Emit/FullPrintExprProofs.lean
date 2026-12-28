import LeanRuby.Emit.Expr
import LeanRuby.Emit.Program
import LeanRuby.Emit.TotalPrintExprProofs

/-! # Direct kernel theorems for the full expression and program printer

This module proves direct equational theorems about the production
`LeanRuby.Emit.printExpr`, `LeanRuby.Emit.bindLocal`, `LeanRuby.Emit.lookupLocal`,
`LeanRuby.Emit.printWorkerMethod`, and `LeanRuby.Emit.printProgramUnchecked`
definitions. No shadow printers and no additional axioms are used. -/

namespace LeanRuby.Emit.FullPrintExpr

open LeanRuby.Emit
open LeanRuby.CoreToRuby

private theorem printOperand_one_zero_true (ctx : PrintCtx) (a : RExpr) :
    printOperand ctx [a] 0 true = printExpr ctx a true := by
  rw [printOperand.eq_2]
  simp

private theorem printOperand_one_zero_false (ctx : PrintCtx) (a : RExpr) :
    printOperand ctx [a] 0 false = wrapBlockArg a (printExpr ctx a false) := by
  rw [printOperand.eq_2]
  simp [wrapBlockArg]

private theorem printOperand_two_zero_true (ctx : PrintCtx) (a b : RExpr) :
    printOperand ctx [a, b] 0 true = printExpr ctx a true := by
  rw [printOperand.eq_2]
  simp

private theorem printOperand_two_one_true (ctx : PrintCtx) (a b : RExpr) :
    printOperand ctx [a, b] 1 true = printExpr ctx b true := by
  rw [printOperand.eq_3, printOperand.eq_2]
  simp

private theorem printOperand_two_one_false (ctx : PrintCtx) (a b : RExpr) :
    printOperand ctx [a, b] 1 false = wrapBlockArg b (printExpr ctx b false) := by
  rw [printOperand.eq_3, printOperand.eq_2]
  simp [wrapBlockArg]

private theorem printCallArgs_two (ctx : PrintCtx) (a b : RExpr) :
    printCallArgs ctx [a, b] =
      [wrapBlockArg a (printExpr ctx a false), wrapBlockArg b (printExpr ctx b false)] := by
  rw [printCallArgs.eq_2, printCallArgs.eq_2, printCallArgs.eq_1]

private theorem printCaseArmBlocks_single (ctx : PrintCtx) (arm : CaseArm RExpr) :
    printCaseArmBlocks ctx [arm] =
      match printPattern ctx arm.ctorName arm.binders arm.body with
      | (pattern, ctxArm) =>
        [s!"in {pattern}\n{indentLines 1 (printExpr ctxArm arm.body false)}"] := by
  rcases arm with ⟨ctorName, binders, body⟩
  rw [printCaseArmBlocks.eq_2, printCaseArmBlocks.eq_1]

theorem printExpr_comparisons_and_logic_exact (ctx : PrintCtx) (a b : RExpr)
    (needParens : Bool) :
    LeanRuby.Emit.printExpr ctx (.prim .lt [a, b]) needParens =
      (if needParens
        then s!"({LeanRuby.Emit.printExpr ctx a true} < {LeanRuby.Emit.printExpr ctx b true})"
        else s!"{LeanRuby.Emit.printExpr ctx a true} < {LeanRuby.Emit.printExpr ctx b true}") ∧
    LeanRuby.Emit.printExpr ctx (.prim .le [a, b]) needParens =
      (if needParens
        then s!"({LeanRuby.Emit.printExpr ctx a true} <= {LeanRuby.Emit.printExpr ctx b true})"
        else s!"{LeanRuby.Emit.printExpr ctx a true} <= {LeanRuby.Emit.printExpr ctx b true}") ∧
    LeanRuby.Emit.printExpr ctx (.prim .eq [a, b]) needParens =
      (if needParens
        then s!"({LeanRuby.Emit.printExpr ctx a true} == {LeanRuby.Emit.printExpr ctx b true})"
        else s!"{LeanRuby.Emit.printExpr ctx a true} == {LeanRuby.Emit.printExpr ctx b true}") ∧
    LeanRuby.Emit.printExpr ctx (.prim .boolNot [a]) needParens =
      (if needParens
        then s!"(!{LeanRuby.Emit.printExpr ctx a true})"
        else s!"!{LeanRuby.Emit.printExpr ctx a true}") ∧
    LeanRuby.Emit.printExpr ctx (.prim .boolAnd [a, b]) needParens =
      (if needParens
        then s!"({LeanRuby.Emit.printExpr ctx a true} && {LeanRuby.Emit.printExpr ctx b true})"
        else s!"{LeanRuby.Emit.printExpr ctx a true} && {LeanRuby.Emit.printExpr ctx b true}") ∧
    LeanRuby.Emit.printExpr ctx (.prim .boolOr [a, b]) needParens =
      (if needParens
        then s!"({LeanRuby.Emit.printExpr ctx a true} || {LeanRuby.Emit.printExpr ctx b true})"
        else s!"{LeanRuby.Emit.printExpr ctx a true} || {LeanRuby.Emit.printExpr ctx b true}") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LeanRuby.Emit.printExpr.eq_26, printOperand_two_zero_true, printOperand_two_one_true]
    cases needParens <;> simp [toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_25, printOperand_two_zero_true, printOperand_two_one_true]
    cases needParens <;> simp [toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_27, printOperand_two_zero_true, printOperand_two_one_true]
    cases needParens <;> simp [toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_28, printOperand_one_zero_true]
    cases needParens
    · simp [toString]
    · simp [toString, String.append_assoc]
      rw [← String.append_assoc]
      rfl
  · rw [LeanRuby.Emit.printExpr.eq_29, printOperand_two_zero_true, printOperand_two_one_true]
    cases needParens <;> simp [toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_30, printOperand_two_zero_true, printOperand_two_one_true]
    cases needParens <;> simp [toString, String.append_assoc]

theorem printExpr_string_and_option_prims_exact (ctx : PrintCtx) (a b : RExpr)
    (needParens : Bool) :
    LeanRuby.Emit.printExpr ctx (.prim .strAppend [a, b]) needParens =
      (if needParens
        then s!"({LeanRuby.Emit.printExpr ctx a true} + {LeanRuby.Emit.printExpr ctx b true})"
        else s!"{LeanRuby.Emit.printExpr ctx a true} + {LeanRuby.Emit.printExpr ctx b true}") ∧
    LeanRuby.Emit.printExpr ctx (.prim .strLen [a]) needParens =
      s!"{LeanRuby.Emit.printExpr ctx a true}.length" ∧
    LeanRuby.Emit.printExpr ctx (.prim .strByteSize [a]) needParens =
      s!"{LeanRuby.Emit.printExpr ctx a true}.bytesize" ∧
    LeanRuby.Emit.printExpr ctx (.prim .strContains [a, b]) needParens =
      s!"{LeanRuby.Emit.printExpr ctx a true}.include?({wrapBlockArg b (LeanRuby.Emit.printExpr ctx b false)})" ∧
    LeanRuby.Emit.printExpr ctx (.prim .strBlank [a]) needParens =
      s!"LeanRuntime.string_blank?({wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false)})" ∧
    LeanRuby.Emit.printExpr ctx (.prim .optNone []) needParens =
      "LeanRuntime::Option::None.new" ∧
    LeanRuby.Emit.printExpr ctx (.prim .optSome [a]) needParens =
      s!"LeanRuntime::Option::Some.new(value: {wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false)})" ∧
    LeanRuby.Emit.printExpr ctx (.prim .arrayEmpty []) needParens = "[]" ∧
    LeanRuby.Emit.printExpr ctx (.prim .arrayLen [a]) needParens =
      s!"{LeanRuby.Emit.printExpr ctx a true}.length" ∧
    LeanRuby.Emit.printExpr ctx (.prim .arrayReverse [a]) needParens =
      s!"{LeanRuby.Emit.printExpr ctx a true}.reverse" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LeanRuby.Emit.printExpr.eq_31, printOperand_two_zero_true, printOperand_two_one_true]
    cases needParens <;> simp [toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_32, printOperand_one_zero_true] <;> simp [toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_33, printOperand_one_zero_true] <;> simp [toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_36, printOperand_two_zero_true, printOperand_two_one_false] <;>
      simp [toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_38, printOperand_one_zero_false] <;>
      simp [toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_47]
  · rw [LeanRuby.Emit.printExpr.eq_48, printOperand_one_zero_false] <;>
      simp [toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_41]
  · rw [LeanRuby.Emit.printExpr.eq_46, printOperand_one_zero_true] <;>
      simp [toString, String.append_assoc]
  · rw [LeanRuby.Emit.printExpr.eq_44, printOperand_one_zero_true] <;>
      simp [toString, String.append_assoc]

theorem printExpr_arrayCons_owned_vs_unowned (ctx : PrintCtx) (h : RExpr)
    (tailVar : String) :
    (ctx.ownedAccs.contains tailVar = true →
      LeanRuby.Emit.printExpr ctx (.prim .arrayCons [h, .var tailVar]) false =
        s!"{LeanRuby.Emit.lookupLocal ctx tailVar}.unshift({wrapBlockArg h (LeanRuby.Emit.printExpr ctx h false)})") ∧
    (ctx.ownedAccs.contains tailVar = false →
      LeanRuby.Emit.printExpr ctx (.prim .arrayCons [h, .var tailVar]) false =
        s!"[{wrapBlockArg h (LeanRuby.Emit.printExpr ctx h false)}, *{LeanRuby.Emit.lookupLocal ctx tailVar}]") := by
  constructor
  · intro hOwned
    rw [LeanRuby.Emit.printExpr.eq_42]
    simp [hOwned, toString, String.append_assoc]
  · intro hUnowned
    rw [LeanRuby.Emit.printExpr.eq_42]
    simp [hUnowned, toString, String.append_assoc]

theorem printExpr_dataNew_and_dataField_exact (ctx : PrintCtx) (a b : RExpr)
    (idx : Nat) (recv : RExpr) :
    LeanRuby.Emit.printExpr ctx (.dataNew "Prod" "Prod.mk" [a, b]) false =
      s!"LeanRuntime::Prod.new({wrapBlockArg a (LeanRuby.Emit.printExpr ctx a false)}, {wrapBlockArg b (LeanRuby.Emit.printExpr ctx b false)})" ∧
    LeanRuby.Emit.printExpr ctx (.dataField idx recv) false =
      s!"LeanRuntime::DATA_DECONSTRUCT.bind_call({LeanRuby.Emit.printExpr ctx recv true})[{idx}]" := by
  constructor
  · dsimp only [RExpr.dataNew]
    rw [LeanRuby.Emit.printExpr.eq_50, printCallArgs_two] <;>
      simp [toString, String.append_assoc]
  · dsimp only [RExpr.dataField]
    rw [LeanRuby.Emit.printExpr.eq_51] <;>
      simp [toString, String.append_assoc]

theorem printExpr_send_and_general_caseIn_exact (ctx : PrintCtx)
    (fn : String) (args : List RExpr) (discr d : RExpr) (arm : CaseArm RExpr) :
    LeanRuby.Emit.printExpr ctx (.send fn args) false =
      s!"_impl_{ctx.methodNames.getD fn (methodRubyName fn)}({String.intercalate ", " (LeanRuby.Emit.printCallArgs ctx args)})" ∧
    LeanRuby.Emit.printExpr ctx (.caseIn discr [arm] (some d)) false =
      let (pattern, ctxArm) :=
        LeanRuby.Emit.printPattern ctx arm.ctorName arm.binders arm.body
      s!"case {LeanRuby.Emit.TotalPrintExpr.caseDiscrStr ctx discr}\nin {pattern}\n{indentLines 1 (LeanRuby.Emit.printExpr ctxArm arm.body false)}\nelse\n{indentLines 1 (LeanRuby.Emit.printExpr ctx d false)}\nend" := by
  constructor
  · dsimp only [RExpr.send]
    rw [LeanRuby.Emit.printExpr.eq_60] <;>
      simp [toString, String.append_assoc]
  · have hBlocks := printCaseArmBlocks_single ctx arm
    rcases arm with ⟨ctorName, binders, body⟩
    have hBlocks' : LeanRuby.Emit.printCaseArmBlocks ctx
        [{ ctorName := ctorName, binders := binders, body := body }] =
        match LeanRuby.Emit.printPattern ctx ctorName binders body with
        | (pattern, ctxArm) =>
          [s!"in {pattern}\n{indentLines 1 (LeanRuby.Emit.printExpr ctxArm body false)}"] := by
      simpa using hBlocks
    dsimp only [RExpr.caseIn]
    cases discr with
    | var name =>
      rw [LeanRuby.Emit.printExpr.eq_54]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
        LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, LeanRuby.Emit.isBlockExpr,
        LeanRuby.Emit.printExpr.eq_6, hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
      rfl
    | lit l =>
      cases l with
      | int i =>
        rw [LeanRuby.Emit.printExpr.eq_55]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
          LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, LeanRuby.Emit.isBlockExpr,
          LeanRuby.Emit.printExpr.eq_1, hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
        rfl
      | bool b =>
        rw [LeanRuby.Emit.printExpr.eq_56]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
          LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, LeanRuby.Emit.isBlockExpr,
          LeanRuby.Emit.printExpr.eq_2, hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
        rfl
      | str s =>
        rw [LeanRuby.Emit.printExpr.eq_57]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
          LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, LeanRuby.Emit.isBlockExpr,
          LeanRuby.Emit.printExpr.eq_3, hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
        rfl
      | nil =>
        rw [LeanRuby.Emit.printExpr.eq_58]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
          LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, LeanRuby.Emit.isBlockExpr,
          LeanRuby.Emit.printExpr.eq_4, hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
        rfl
    | unreach =>
      rw [LeanRuby.Emit.printExpr.eq_59]
      all_goals try (intro x hx; cases hx)
      all_goals try (intro hx; cases hx)
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
        LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, LeanRuby.Emit.isBlockExpr,
        hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
      rfl
    | prim op args =>
      rw [LeanRuby.Emit.printExpr.eq_59]
      all_goals try (intro x hx; cases hx)
      all_goals try (intro hx; cases hx)
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
        LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, LeanRuby.Emit.isBlockExpr,
        hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
      rfl
    | ctor tn cn cargs =>
      rw [LeanRuby.Emit.printExpr.eq_59]
      all_goals try (intro x hx; cases hx)
      all_goals try (intro hx; cases hx)
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
        LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, LeanRuby.Emit.isBlockExpr,
        hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
      rfl
    | proj idx recv =>
      rw [LeanRuby.Emit.printExpr.eq_59]
      all_goals try (intro x hx; cases hx)
      all_goals try (intro hx; cases hx)
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
        LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
      rfl
    | letE name rhs body =>
      rw [LeanRuby.Emit.printExpr.eq_59]
      all_goals try (intro x hx; cases hx)
      all_goals try (intro hx; cases hx)
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
        LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, LeanRuby.Emit.isBlockExpr,
        hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
      rfl
    | cases discr arms def? =>
      rw [LeanRuby.Emit.printExpr.eq_59]
      all_goals try (intro x hx; cases hx)
      all_goals try (intro hx; cases hx)
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
        LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, LeanRuby.Emit.isBlockExpr,
        hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
      rfl
    | call fn args =>
      rw [LeanRuby.Emit.printExpr.eq_59]
      all_goals try (intro x hx; cases hx)
      all_goals try (intro hx; cases hx)
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
        LeanRuby.Emit.TotalPrintExpr.caseDiscrStr, LeanRuby.Emit.isBlockExpr,
        hBlocks', wrapBlockIfNeeded, List.cons_append, List.nil_append, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc, toString]
      rfl

theorem bindLocal_fresh_no_collision (ctx : PrintCtx) (x : String) :
    let (rb, ctx') := LeanRuby.Emit.bindLocal ctx x
    LeanRuby.Emit.lookupLocal ctx' x = rb ∧
    (∀ y, y != x → LeanRuby.Emit.lookupLocal ctx' y = LeanRuby.Emit.lookupLocal ctx y) ∧
    ctx'.usedLocals.contains rb = true ∧
    (ctx.usedLocals.contains (sanitizeLocal x) = false → rb = sanitizeLocal x) := by
  dsimp only [LeanRuby.Emit.bindLocal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [LeanRuby.Emit.lookupLocal]
  · intro y hy
    have hy' : (y == x) = false := by simpa [bne] using hy
    have hxy : x ≠ y := by
      intro hEq
      subst hEq
      simp at hy'
    have hne : (x == y) = false := beq_false_of_ne hxy
    simp [LeanRuby.Emit.lookupLocal, Std.HashMap.getElem?_insert, hne]
  · rw [Std.HashSet.contains_insert]
    simp
  · intro hfresh
    simp [LeanRuby.CoreToRuby.freshName, hfresh]

private def fullBuildMethodNameMap (methods : List RMethod) : Std.HashMap String String :=
  let init : Std.HashMap String String × Std.HashSet String := ({}, {})
  let state := methods.foldl (init := init) fun (m, used) meth =>
    let final := freshName used (methodRubyName meth.name)
    (m.insert meth.name final, used.insert final)
  state.1

private def fullPrintExportedWrapper (adts : List AdtInfo) (adtConsts : Std.HashMap String String)
    (ctorConsts : Std.HashMap String String) (adtGuards : Std.HashMap String String)
    (methodNames : Std.HashMap String String) (enforceGuards : Bool) (m : RMethod) : String :=
  let initCtx : PrintCtx := { adts, adtConsts, ctorConsts, adtGuards, methodNames }
  let (rbParams, _) := m.params.foldl (init := ([], initCtx)) fun (acc, c) param =>
    let (rb, c') := bindLocal c param.name
    (acc ++ [(rb, param.ty)], c')
  let guardLines :=
    if enforceGuards then
      rbParams.filterMap fun (rb, ty) =>
        (printTypeGuard adtGuards rb rb ty).map fun g => s!"{rb} = {g}"
    else []
  let rbMethodName := methodNames.getD m.name (methodRubyName m.name)
  let paramList := String.intercalate ", " (rbParams.map (·.1))
  let callLine := s!"_impl_{rbMethodName}({paramList})"
  let fullBody :=
    if guardLines.isEmpty then callLine
    else String.intercalate "\n" guardLines ++ "\n" ++ callLine
  s!"def {rbMethodName}({paramList})\n{indentLines 1 fullBody}\n" ++
  s!"rescue ::SystemStackError\n  raise LeanRuntime::StackDepthError.new(\"{rbMethodName}\"), cause: nil\nend"

private def fullProgramHeader : String :=
  String.intercalate "\n" [
    "# frozen_string_literal: true",
    "# Auto-generated by lean_ruby (Lean 4 -> Ruby transpiler).",
    "# Core→Ruby AST step proved (compileProg_sound); printer and runtime are tested only, not proved" ]

private def fullProgramBody (prog : RProgram) : String :=
  let methodNames := fullBuildMethodNameMap prog.methods
  let (adtConsts, ctorConsts, adtGuards) := buildAdtTables prog.adts
  let tailModes := classifyTailModes prog.methods
  let adtDefs := (prog.adts.map (printAdtDef adtConsts ctorConsts)).filter (!·.isEmpty)
  let exportedMethods := prog.methods.filter fun m =>
    ([] : List String).isEmpty || ([] : List String).contains m.name
  let wrapperDefs := exportedMethods.map
    (fullPrintExportedWrapper prog.adts adtConsts ctorConsts adtGuards methodNames false)
  let workerDefs := prog.methods.map fun m =>
    printWorkerMethod prog.adts adtConsts ctorConsts adtGuards methodNames
      (tailModes.getD m.name .plain) m
  let privateParts := workerDefs
  let privateSection :=
    if privateParts.isEmpty then []
    else ["private\n\n" ++ String.intercalate "\n\n" privateParts]
  let innerSections :=
    (if adtDefs.isEmpty then [] else [String.intercalate "\n\n" adtDefs]) ++
    (if wrapperDefs.isEmpty then [] else [String.intercalate "\n\n" wrapperDefs]) ++
    privateSection
  String.intercalate "\n\n" innerSections

/-- The plain worker definition prints exactly the `_impl_<name>` method, and a validated
program with a single-segment preserved module name prints the module wrapper around its body. -/
theorem printProgram_emits_module_and_def
    (adts : List AdtInfo) (adtConsts ctorConsts adtGuards : Std.HashMap String String)
    (methodNames : Std.HashMap String String) (m : RMethod)
    (prog : RProgram) (modNm seg : String)
    (hseg : (modNm.splitOn "::").filter (!·.isEmpty) = [seg]) :
    (let initCtx : PrintCtx := { adts, adtConsts, ctorConsts, adtGuards, methodNames }
     let (rbParams, bodyCtx) := m.params.foldl (init := ([], initCtx)) fun (acc, c) param =>
       let (rb, c') := bindLocal c param.name
       (acc ++ [rb], c')
     LeanRuby.Emit.printWorkerMethod adts adtConsts ctorConsts adtGuards methodNames .plain m =
       s!"def _impl_{methodNames.getD m.name (methodRubyName m.name)}({String.intercalate ", " rbParams})\n{indentLines 1 (LeanRuby.Emit.printExpr bodyCtx m.body false)}\nend") ∧
    (LeanRuby.Emit.printProgramUnchecked prog
       { moduleName := some modNm, preserveModuleName := true, requireRuntime := false,
         inlineRuntime := false, enforceInputTypes := false, erasedTheorems := [],
         unverifiedTheorems := [] } =
       fullProgramHeader ++ "\n\nmodule " ++ seg ++ "\n  extend self\n\n" ++
         indentLines 1 (fullProgramBody prog) ++ "\nend\n") := by
  constructor
  · unfold LeanRuby.Emit.printWorkerMethod
    rfl
  · unfold LeanRuby.Emit.printProgramUnchecked
    simp [hseg, fullProgramHeader, fullProgramBody, fullBuildMethodNameMap,
      toString, String.append_assoc]
    set_option maxRecDepth 10000 in
    rfl

end LeanRuby.Emit.FullPrintExpr
