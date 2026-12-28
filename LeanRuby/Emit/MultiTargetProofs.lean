import LeanRuby.Emit.MultiTarget

/-!
# Kernel Proofs for the Total Multi-Target Emitter (`LeanRuby.Emit.MultiTarget`)

Proves 6 kernel theorems directly over `emitPythonExpr`, `emitJavaExpr`, `emitKotlinExpr`,
and `emitMultiTarget?` using only standard Lean 4 axioms (zero warnings, pure ASCII).
-/

namespace LeanRuby.Emit.MultiTarget

open LeanRuby.CoreToRuby

/-- Exact Python 3.12 emission equations for binary arithmetic (`+`, `-`, `*`)
and all 6 comparison forms (`==`, `!=`, `<`, `<=`, `>`, `>=`) on arbitrary `RExpr` operands. -/
theorem emitPythonExpr_arith_and_cmp_exact (a b : RExpr) :
    And (emitPythonExpr (.prim .add [a, b]) = s!"({emitPythonExpr a} + {emitPythonExpr b})")
    (And (emitPythonExpr (.prim .sub [a, b]) = s!"({emitPythonExpr a} - {emitPythonExpr b})")
    (And (emitPythonExpr (.prim .mul [a, b]) = s!"({emitPythonExpr a} * {emitPythonExpr b})")
    (And (emitPythonExpr (.prim .eq [a, b]) = s!"({emitPythonExpr a} == {emitPythonExpr b})")
    (And (emitPythonExpr (.prim .boolNot [.prim .eq [a, b]]) = s!"({emitPythonExpr a} != {emitPythonExpr b})")
    (And (emitPythonExpr (.prim .lt [a, b]) = s!"({emitPythonExpr a} < {emitPythonExpr b})")
    (And (emitPythonExpr (.prim .le [a, b]) = s!"({emitPythonExpr a} <= {emitPythonExpr b})")
    (And (emitPythonExpr (.prim .boolNot [.prim .le [a, b]]) = s!"({emitPythonExpr a} > {emitPythonExpr b})")
         (emitPythonExpr (.prim .boolNot [.prim .lt [a, b]]) = s!"({emitPythonExpr a} >= {emitPythonExpr b})")))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
  next => simp [emitPythonExpr]
  next => simp [emitPythonExpr]
  next => simp [emitPythonExpr]
  next => simp [emitPythonExpr]
  next => simp [emitPythonExpr]
  next => simp [emitPythonExpr]
  next => simp [emitPythonExpr]
  next => simp [emitPythonExpr]
  next => simp [emitPythonExpr]

/-- Exact Java 21 emission equations for binary arithmetic (`+`, `-`, `*`)
and all 6 comparison forms (`==`, `!=`, `<`, `<=`, `>`, `>=`) on arbitrary `RExpr` operands. -/
theorem emitJavaExpr_arith_and_cmp_exact (a b : RExpr) :
    And (emitJavaExpr (.prim .add [a, b]) = s!"({emitJavaExpr a} + {emitJavaExpr b})")
    (And (emitJavaExpr (.prim .sub [a, b]) = s!"({emitJavaExpr a} - {emitJavaExpr b})")
    (And (emitJavaExpr (.prim .mul [a, b]) = s!"({emitJavaExpr a} * {emitJavaExpr b})")
    (And (emitJavaExpr (.prim .eq [a, b]) = s!"({emitJavaExpr a} == {emitJavaExpr b})")
    (And (emitJavaExpr (.prim .boolNot [.prim .eq [a, b]]) = s!"({emitJavaExpr a} != {emitJavaExpr b})")
    (And (emitJavaExpr (.prim .lt [a, b]) = s!"({emitJavaExpr a} < {emitJavaExpr b})")
    (And (emitJavaExpr (.prim .le [a, b]) = s!"({emitJavaExpr a} <= {emitJavaExpr b})")
    (And (emitJavaExpr (.prim .boolNot [.prim .le [a, b]]) = s!"({emitJavaExpr a} > {emitJavaExpr b})")
         (emitJavaExpr (.prim .boolNot [.prim .lt [a, b]]) = s!"({emitJavaExpr a} >= {emitJavaExpr b})")))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
  next => simp [emitJavaExpr]
  next => simp [emitJavaExpr]
  next => simp [emitJavaExpr]
  next => simp [emitJavaExpr]
  next => simp [emitJavaExpr]
  next => simp [emitJavaExpr]
  next => simp [emitJavaExpr]
  next => simp [emitJavaExpr]
  next => simp [emitJavaExpr]

/-- Exact Kotlin 2.2.21 emission equations for binary arithmetic (`+`, `-`, `*`)
and all 6 comparison forms (`==`, `!=`, `<`, `<=`, `>`, `>=`) on arbitrary `RExpr` operands. -/
theorem emitKotlinExpr_arith_and_cmp_exact (a b : RExpr) :
    And (emitKotlinExpr (.prim .add [a, b]) = s!"({emitKotlinExpr a} + {emitKotlinExpr b})")
    (And (emitKotlinExpr (.prim .sub [a, b]) = s!"({emitKotlinExpr a} - {emitKotlinExpr b})")
    (And (emitKotlinExpr (.prim .mul [a, b]) = s!"({emitKotlinExpr a} * {emitKotlinExpr b})")
    (And (emitKotlinExpr (.prim .eq [a, b]) = s!"({emitKotlinExpr a} == {emitKotlinExpr b})")
    (And (emitKotlinExpr (.prim .boolNot [.prim .eq [a, b]]) = s!"({emitKotlinExpr a} != {emitKotlinExpr b})")
    (And (emitKotlinExpr (.prim .lt [a, b]) = s!"({emitKotlinExpr a} < {emitKotlinExpr b})")
    (And (emitKotlinExpr (.prim .le [a, b]) = s!"({emitKotlinExpr a} <= {emitKotlinExpr b})")
    (And (emitKotlinExpr (.prim .boolNot [.prim .le [a, b]]) = s!"({emitKotlinExpr a} > {emitKotlinExpr b})")
         (emitKotlinExpr (.prim .boolNot [.prim .lt [a, b]]) = s!"({emitKotlinExpr a} >= {emitKotlinExpr b})")))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
  next => simp [emitKotlinExpr]
  next => simp [emitKotlinExpr]
  next => simp [emitKotlinExpr]
  next => simp [emitKotlinExpr]
  next => simp [emitKotlinExpr]
  next => simp [emitKotlinExpr]
  next => simp [emitKotlinExpr]
  next => simp [emitKotlinExpr]
  next => simp [emitKotlinExpr]

/-- Exact Bool branch (`caseIn`) emission across Python (conditional expression),
Java (ternary `?:`), and Kotlin (`if (...) ... else ...`), in both arm orderings. -/
theorem emitPython_java_kotlin_branch_exact (cond tBranch fBranch : RExpr) :
    let armsTF : List (CaseArm RExpr) :=
      [{ ctorName := "Bool.true", binders := [], body := tBranch },
       { ctorName := "Bool.false", binders := [], body := fBranch }]
    let armsFT : List (CaseArm RExpr) :=
      [{ ctorName := "Bool.false", binders := [], body := fBranch },
       { ctorName := "Bool.true", binders := [], body := tBranch }]
    And (emitPythonExpr (.caseIn cond armsTF none) =
          s!"({emitPythonExpr tBranch} if {emitPythonExpr cond} else {emitPythonExpr fBranch})")
    (And (emitPythonExpr (.caseIn cond armsFT none) =
          s!"({emitPythonExpr tBranch} if {emitPythonExpr cond} else {emitPythonExpr fBranch})")
    (And (emitJavaExpr (.caseIn cond armsTF none) =
          s!"({emitJavaExpr cond} ? {emitJavaExpr tBranch} : {emitJavaExpr fBranch})")
    (And (emitJavaExpr (.caseIn cond armsFT none) =
          s!"({emitJavaExpr cond} ? {emitJavaExpr tBranch} : {emitJavaExpr fBranch})")
    (And (emitKotlinExpr (.caseIn cond armsTF none) =
          s!"(if ({emitKotlinExpr cond}) {emitKotlinExpr tBranch} else {emitKotlinExpr fBranch})")
         (emitKotlinExpr (.caseIn cond armsFT none) =
          s!"(if ({emitKotlinExpr cond}) {emitKotlinExpr tBranch} else {emitKotlinExpr fBranch})"))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  next => simp [RExpr.caseIn, emitPythonExpr]
  next => simp [RExpr.caseIn, emitPythonExpr]
  next => simp [RExpr.caseIn, emitJavaExpr]
  next => simp [RExpr.caseIn, emitJavaExpr]
  next => simp [RExpr.caseIn, emitKotlinExpr]
  next => simp [RExpr.caseIn, emitKotlinExpr]

/-- Inductive core arithmetic & comparison fragment over variables (without target-specific
literal suffixes such as `L` vs bare ints): all three targets agree identically on every expression
in this fragment. -/
inductive CoreArithCmpExpr : RExpr -> Prop where
  | var (x : String) : CoreArithCmpExpr (.var x)
  | add {a b : RExpr} : CoreArithCmpExpr a -> CoreArithCmpExpr b ->
      CoreArithCmpExpr (.prim .add [a, b])
  | sub {a b : RExpr} : CoreArithCmpExpr a -> CoreArithCmpExpr b ->
      CoreArithCmpExpr (.prim .sub [a, b])
  | mul {a b : RExpr} : CoreArithCmpExpr a -> CoreArithCmpExpr b ->
      CoreArithCmpExpr (.prim .mul [a, b])
  | neg {a : RExpr} : CoreArithCmpExpr a ->
      CoreArithCmpExpr (.prim .neg [a])
  | eq {a b : RExpr} : CoreArithCmpExpr a -> CoreArithCmpExpr b ->
      CoreArithCmpExpr (.prim .eq [a, b])
  | ne {a b : RExpr} : CoreArithCmpExpr a -> CoreArithCmpExpr b ->
      CoreArithCmpExpr (.prim .boolNot [.prim .eq [a, b]])
  | lt {a b : RExpr} : CoreArithCmpExpr a -> CoreArithCmpExpr b ->
      CoreArithCmpExpr (.prim .lt [a, b])
  | le {a b : RExpr} : CoreArithCmpExpr a -> CoreArithCmpExpr b ->
      CoreArithCmpExpr (.prim .le [a, b])
  | gt {a b : RExpr} : CoreArithCmpExpr a -> CoreArithCmpExpr b ->
      CoreArithCmpExpr (.prim .boolNot [.prim .le [a, b]])
  | ge {a b : RExpr} : CoreArithCmpExpr a -> CoreArithCmpExpr b ->
      CoreArithCmpExpr (.prim .boolNot [.prim .lt [a, b]])

/-- Structural cross-language agreement: for every expression in `CoreArithCmpExpr`,
`emitPythonExpr`, `emitJavaExpr`, and `emitKotlinExpr` emit the exact same parenthesized
arithmetic/comparison expression string. -/
theorem emitMultiTarget_cross_language_agreement_on_core_arith
    (e : RExpr) (h : CoreArithCmpExpr e) :
    And (emitPythonExpr e = emitJavaExpr e) (emitJavaExpr e = emitKotlinExpr e) := by
  induction h with
  | var x =>
    simp [emitPythonExpr, emitJavaExpr, emitKotlinExpr]
  | add _ _ iha ihb =>
    cases iha with
    | intro ha1 ha2 =>
      cases ihb with
      | intro hb1 hb2 =>
        simp [emitPythonExpr, emitJavaExpr, emitKotlinExpr, ha1, ha2, hb1, hb2]
  | sub _ _ iha ihb =>
    cases iha with
    | intro ha1 ha2 =>
      cases ihb with
      | intro hb1 hb2 =>
        simp [emitPythonExpr, emitJavaExpr, emitKotlinExpr, ha1, ha2, hb1, hb2]
  | mul _ _ iha ihb =>
    cases iha with
    | intro ha1 ha2 =>
      cases ihb with
      | intro hb1 hb2 =>
        simp [emitPythonExpr, emitJavaExpr, emitKotlinExpr, ha1, ha2, hb1, hb2]
  | neg _ iha =>
    cases iha with
    | intro ha1 ha2 =>
      simp [emitPythonExpr, emitJavaExpr, emitKotlinExpr, ha1, ha2]
  | eq _ _ iha ihb =>
    cases iha with
    | intro ha1 ha2 =>
      cases ihb with
      | intro hb1 hb2 =>
        simp [emitPythonExpr, emitJavaExpr, emitKotlinExpr, ha1, ha2, hb1, hb2]
  | ne _ _ iha ihb =>
    cases iha with
    | intro ha1 ha2 =>
      cases ihb with
      | intro hb1 hb2 =>
        simp [emitPythonExpr, emitJavaExpr, emitKotlinExpr, ha1, ha2, hb1, hb2]
  | lt _ _ iha ihb =>
    cases iha with
    | intro ha1 ha2 =>
      cases ihb with
      | intro hb1 hb2 =>
        simp [emitPythonExpr, emitJavaExpr, emitKotlinExpr, ha1, ha2, hb1, hb2]
  | le _ _ iha ihb =>
    cases iha with
    | intro ha1 ha2 =>
      cases ihb with
      | intro hb1 hb2 =>
        simp [emitPythonExpr, emitJavaExpr, emitKotlinExpr, ha1, ha2, hb1, hb2]
  | gt _ _ iha ihb =>
    cases iha with
    | intro ha1 ha2 =>
      cases ihb with
      | intro hb1 hb2 =>
        simp [emitPythonExpr, emitJavaExpr, emitKotlinExpr, ha1, ha2, hb1, hb2]
  | ge _ _ iha ihb =>
    cases iha with
    | intro ha1 ha2 =>
      cases ihb with
      | intro hb1 hb2 =>
        simp [emitPythonExpr, emitJavaExpr, emitKotlinExpr, ha1, ha2, hb1, hb2]

/-- Fail-closed validation: `emitMultiTarget?` rejects empty programs and invalid or
reserved target names across every `TargetLang`. -/
theorem emitMultiTarget_rejects_empty_program_or_bad_name
    (lang : TargetLang) (prog : RProgram) :
    And (emitMultiTarget? lang { adts := [], decls := [] } "FeeCalc" =
          .error "cannot emit empty program (no methods)")
    (And (emitMultiTarget? lang prog "" =
          .error "invalid target module/class/object name ``")
    (And (emitMultiTarget? lang prog "1bad" =
          .error "invalid target module/class/object name `1bad`")
    (And (emitMultiTarget? lang prog "bad-name" =
          .error "invalid target module/class/object name `bad-name`")
         (emitMultiTarget? lang prog "class" =
          .error "invalid target module/class/object name `class`")))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  next =>
    simp [emitMultiTarget?, isValidTargetName, isAsciiAlpha, isAsciiIdentCont,
          isAsciiDigit, targetReservedKeywords, RProgram.methods]
  next =>
    simp [emitMultiTarget?, isValidTargetName]
    rfl
  next =>
    simp [emitMultiTarget?, isValidTargetName, isAsciiAlpha]
    rfl
  next =>
    simp [emitMultiTarget?, isValidTargetName, isAsciiAlpha, isAsciiIdentCont, isAsciiDigit]
    rfl
  next =>
    simp [emitMultiTarget?, isValidTargetName, isAsciiAlpha, isAsciiIdentCont,
          isAsciiDigit, targetReservedKeywords]
    rfl

end LeanRuby.Emit.MultiTarget
