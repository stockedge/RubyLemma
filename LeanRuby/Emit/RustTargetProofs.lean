import LeanRuby.Emit.RustTarget
import LeanRuby.Emit.MultiTargetProofs
import LeanRuby.Rust.Keywords

/-!
# Kernel Proofs for the Total Safe Rust Target Emitter (`LeanRuby.Emit.RustTarget`)

Proves 6 kernel theorems directly over `emitRustExpr`, `emitRustMethod`,
`emitRustModule`, `emitRustModule?`, and `emitFiveTargets` using only standard
Lean 4 axioms (0 `partial`, 0 `sorry`, 0 warnings, pure ASCII).
-/

namespace LeanRuby.Emit.RustTarget

open LeanRuby.CoreToRuby
open LeanRuby.Emit.MultiTarget

/-- Theorem 1: Exact Rust 1.96.1 emission equations for binary arithmetic (`+`, `-`, `*`)
and all 6 comparison forms (`==`, `!=`, `<`, `<=`, `>`, `>=`) on arbitrary `RExpr` operands. -/
theorem emitRustExpr_arith_and_cmp_exact (a b : RExpr) :
    And (emitRustExpr (.prim .add [a, b]) = s!"({emitRustExpr a} + {emitRustExpr b})")
    (And (emitRustExpr (.prim .sub [a, b]) = s!"({emitRustExpr a} - {emitRustExpr b})")
    (And (emitRustExpr (.prim .mul [a, b]) = s!"({emitRustExpr a} * {emitRustExpr b})")
    (And (emitRustExpr (.prim .eq [a, b]) = s!"({emitRustExpr a} == {emitRustExpr b})")
    (And (emitRustExpr (.prim .boolNot [.prim .eq [a, b]]) = s!"({emitRustExpr a} != {emitRustExpr b})")
    (And (emitRustExpr (.prim .lt [a, b]) = s!"({emitRustExpr a} < {emitRustExpr b})")
    (And (emitRustExpr (.prim .le [a, b]) = s!"({emitRustExpr a} <= {emitRustExpr b})")
    (And (emitRustExpr (.prim .boolNot [.prim .le [a, b]]) = s!"({emitRustExpr a} > {emitRustExpr b})")
         (emitRustExpr (.prim .boolNot [.prim .lt [a, b]]) = s!"({emitRustExpr a} >= {emitRustExpr b})")))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]

/-- Theorem 2: Exact Rust 1.96.1 emission for `Bool` conditional branches (`caseIn`,
in both arm orderings and with default arm) and scoped `let` bindings (`localAssign`). -/
theorem emitRustExpr_branch_and_let_exact (cond tBranch fBranch rhs body : RExpr) (name : String) :
    let armsTF : List (CaseArm RExpr) :=
      [{ ctorName := "Bool.true", binders := [], body := tBranch },
       { ctorName := "Bool.false", binders := [], body := fBranch }]
    let armsFT : List (CaseArm RExpr) :=
      [{ ctorName := "Bool.false", binders := [], body := fBranch },
       { ctorName := "Bool.true", binders := [], body := tBranch }]
    let armT : List (CaseArm RExpr) :=
      [{ ctorName := "Bool.true", binders := [], body := tBranch }]
    And (emitRustExpr (.caseIn cond armsTF none) =
          s!"(if {emitRustExpr cond} \{ {emitRustExpr tBranch} } else \{ {emitRustExpr fBranch} })")
    (And (emitRustExpr (.caseIn cond armsFT none) =
          s!"(if {emitRustExpr cond} \{ {emitRustExpr tBranch} } else \{ {emitRustExpr fBranch} })")
    (And (emitRustExpr (.caseIn cond armT (some fBranch)) =
          s!"(if {emitRustExpr cond} \{ {emitRustExpr tBranch} } else \{ {emitRustExpr fBranch} })")
         (emitRustExpr (.localAssign name rhs body) =
          s!"\{ let {sanitizeTargetIdent name} = {emitRustExpr rhs}; {emitRustExpr body} }"))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  next => simp [RExpr.caseIn, emitRustExpr]
  next => simp [RExpr.caseIn, emitRustExpr]
  next => simp [RExpr.caseIn, emitRustExpr]
  next => simp [RExpr.localAssign, emitRustExpr]

/-- Theorem 3: Exact Rust 1.96.1 emission for Euclidean division/modulo helpers
(`natDiv`, `natMod`, `intEdiv`, `intEmod`), absolute value (`.abs()`), and non-negative
clamping (`.max(0_i64)`). -/
theorem emitRustExpr_div_mod_abs_exact (a b : RExpr) :
    And (emitRustExpr (.prim .natDiv [a, b]) = s!"lean_nat_div({emitRustExpr a}, {emitRustExpr b})")
    (And (emitRustExpr (.prim .natMod [a, b]) = s!"lean_nat_mod({emitRustExpr a}, {emitRustExpr b})")
    (And (emitRustExpr (.prim .intEdiv [a, b]) = s!"lean_int_ediv({emitRustExpr a}, {emitRustExpr b})")
    (And (emitRustExpr (.prim .intEmod [a, b]) = s!"lean_int_emod({emitRustExpr a}, {emitRustExpr b})")
    (And (emitRustExpr (.prim .intAbs [a]) = s!"({emitRustExpr a}).abs()")
    (And (emitRustExpr (.prim .maxZero [a]) = s!"({emitRustExpr a}).max(0_i64)")
         (emitRustExpr (.prim .maxZeroSub [a, b]) = s!"({emitRustExpr a} - {emitRustExpr b}).max(0_i64)")))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]
  next => simp [emitRustExpr]

/-- Theorem 4: `emitRustMethod` and `emitRustModule` emit `pub fn ... -> ...` signatures
over safe Rust types (`i64`, `bool`, `String`), reject `"unsafe"`/`"extern"` identifiers,
and emit Euclidean helpers with zero `"unsafe"` token in the module header. -/
theorem emitRustModule_emits_fn_signatures_no_unsafe (m : RMethod) (modName : String) :
    let mName := sanitizeTargetIdent m.name
    let params := String.intercalate ", " (m.params.map fun p =>
      s!"{sanitizeTargetIdent p.name}: {rustTy p.ty}")
    let ret := rustTy m.retTy
    And (emitRustMethod m =
          s!"pub fn {mName}({params}) -> {ret} \{\n    {emitRustExpr m.body}\n}")
    (And (emitRustModule { adts := [], decls := [m] } modName =
          rustModuleHeader modName ++ "\n\n" ++ emitRustMethod m ++ "\n")
    (And (And (rustTy .nat = "i64") (And (rustTy .int = "i64") (And (rustTy .bool = "bool") (rustTy .string = "String"))))
    (And (And (isValidRustName rustKeywordUnsafe = false) (isValidRustName rustKeywordExtern = false))
         (And ((rustHeaderLines "fee_calc").all (fun line => !strContainsSubstr line rustKeywordUnsafe) = true)
         (And ((rustHeaderLines "fee_calc").any (fun line => strContainsSubstr line "div_euclid") = true)
              ((rustHeaderLines "fee_calc").any (fun line => strContainsSubstr line "rem_euclid") = true)))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  next => rfl
  next => rfl
  next =>
    exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  next =>
    refine And.intro ?_ ?_
    next => decide
    next => decide
  next =>
    refine And.intro ?_ (And.intro ?_ ?_)
    next => decide
    next => decide
    next => decide

private theorem emitKotlin_eq_emitRust_on_core_arith
    (e : RExpr) (h : CoreArithCmpExpr e) :
    emitKotlinExpr e = emitRustExpr e := by
  induction h with
  | var x =>
    simp [emitKotlinExpr, emitRustExpr]
  | add _ _ iha ihb =>
    simp [emitKotlinExpr, emitRustExpr, iha, ihb]
  | sub _ _ iha ihb =>
    simp [emitKotlinExpr, emitRustExpr, iha, ihb]
  | mul _ _ iha ihb =>
    simp [emitKotlinExpr, emitRustExpr, iha, ihb]
  | neg _ iha =>
    simp [emitKotlinExpr, emitRustExpr, iha]
  | eq _ _ iha ihb =>
    simp [emitKotlinExpr, emitRustExpr, iha, ihb]
  | ne _ _ iha ihb =>
    simp [emitKotlinExpr, emitRustExpr, iha, ihb]
  | lt _ _ iha ihb =>
    simp [emitKotlinExpr, emitRustExpr, iha, ihb]
  | le _ _ iha ihb =>
    simp [emitKotlinExpr, emitRustExpr, iha, ihb]
  | gt _ _ iha ihb =>
    simp [emitKotlinExpr, emitRustExpr, iha, ihb]
  | ge _ _ iha ihb =>
    simp [emitKotlinExpr, emitRustExpr, iha, ihb]

/-- Theorem 5: Structural cross-language agreement across Python 3.12, Java 21,
Kotlin 2.2.21, and Rust 1.96.1 on the entire `CoreArithCmpExpr` inductive fragment. -/
theorem emitFiveTargets_cross_language_agreement_core_arith
    (e : RExpr) (h : CoreArithCmpExpr e) :
    And (emitPythonExpr e = emitJavaExpr e)
    (And (emitJavaExpr e = emitKotlinExpr e)
         (emitKotlinExpr e = emitRustExpr e)) := by
  have h3 := emitMultiTarget_cross_language_agreement_on_core_arith e h
  exact And.intro h3.1 (And.intro h3.2 (emitKotlin_eq_emitRust_on_core_arith e h))

/-- Theorem 6: Fail-closed validation: `emitRustModule?` rejects empty programs,
empty/digit-prefixed/hyphenated identifiers, and Rust reserved keywords (`fn`, `unsafe`). -/
theorem emitRustModule_rejects_empty_or_bad_ident (prog : RProgram) :
    And (emitRustModule? { adts := [], decls := [] } "fee_calc" =
          .error "cannot emit empty program (no methods)")
    (And (emitRustModule? prog "" =
          .error "invalid rust module name ``")
    (And (emitRustModule? prog "1bad" =
          .error "invalid rust module name `1bad`")
    (And (emitRustModule? prog "bad-name" =
          .error "invalid rust module name `bad-name`")
    (And (emitRustModule? prog "fn" =
          .error "invalid rust module name `fn`")
         (emitRustModule? prog rustKeywordUnsafe =
          .error s!"invalid rust module name `{rustKeywordUnsafe}`"))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  next =>
    simp [emitRustModule?, isValidRustName, isValidTargetName, isAsciiAlpha,
          isAsciiIdentCont, isAsciiDigit, targetReservedKeywords, rustReservedKeywords,
          RProgram.methods]
  next =>
    simp [emitRustModule?, isValidRustName, isValidTargetName]
    rfl
  next =>
    simp [emitRustModule?, isValidRustName, isValidTargetName, isAsciiAlpha]
    rfl
  next =>
    simp [emitRustModule?, isValidRustName, isValidTargetName, isAsciiAlpha,
          isAsciiIdentCont, isAsciiDigit]
    rfl
  next =>
    simp [emitRustModule?, isValidRustName, isValidTargetName, isAsciiAlpha,
          isAsciiIdentCont, isAsciiDigit, targetReservedKeywords, rustReservedKeywords]
    rfl
  next =>
    simp [emitRustModule?, isValidRustName, isValidTargetName, isAsciiAlpha,
          isAsciiIdentCont, isAsciiDigit, targetReservedKeywords, rustReservedKeywords,
          rustKeywordUnsafe]

end LeanRuby.Emit.RustTarget
