import LeanRuby.Frontend.TypeLower
import LeanRuby.Frontend.AdtExtract
import LeanRuby.Frontend.Collect
import LeanRuby.Frontend.Lower

/-! # Direct kernel theorems for totalized LeanRuby.Frontend definitions

This module proves direct equational theorems about the totalized frontend
definitions (`peelArrowN`, `lowerTyChecked`, `collectAdtsFromTy`, and
`isCompilerGeneratedName`) in `LeanRuby.Frontend`.
-/

namespace LeanRuby.Frontend.FrontendTotal

open Lean
open LeanRuby.CoreToRuby
open LeanRuby.Frontend

/-- Peeling zero arrows returns the original expression unchanged. -/
theorem peelArrowN_zero_eq_self (e : Lean.Expr) :
    LeanRuby.Frontend.peelArrowN e 0 = e := by
  cases e <;> rfl

/-- Peeling `n + 1` arrows from a `forallE` peels the leading binder and
continues on the body with `n`. -/
theorem peelArrowN_succ_forallE_peels
    (binderName : Name) (binderType body : Lean.Expr) (binderInfo : BinderInfo) (n : Nat) :
    LeanRuby.Frontend.peelArrowN (.forallE binderName binderType body binderInfo) (n + 1) =
      LeanRuby.Frontend.peelArrowN body n := rfl

/-- Scalar Lean types (`Nat`, `Int`, `Bool`, `String`) lower to their exact Core
`Ty` constructors for every positive depth budget, while zero depth fails closed. -/
theorem lowerTyChecked_scalars_exact (env : Environment) (depth : Nat) :
    And
      (LeanRuby.Frontend.lowerTyChecked env (.const ``Nat []) (depth + 1) = .ok .nat)
      (And
        (LeanRuby.Frontend.lowerTyChecked env (.const ``Int []) (depth + 1) = .ok .int)
        (And
          (LeanRuby.Frontend.lowerTyChecked env (.const ``Bool []) (depth + 1) = .ok .bool)
          (And
            (LeanRuby.Frontend.lowerTyChecked env (.const ``String []) (depth + 1) = .ok .string)
            (forall (e : Lean.Expr),
              (LeanRuby.Frontend.lowerTyChecked env e 0).isOk = false)))) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl ?_)))
  intro e
  rfl

/-- Collecting ADTs from any scalar Core `Ty` preserves the accumulator unchanged. -/
theorem collectAdtsFromTy_scalars_preserves_acc (acc : OrderedNameSet) :
    And
      (LeanRuby.Frontend.collectAdtsFromTy acc .nat = acc)
      (And
        (LeanRuby.Frontend.collectAdtsFromTy acc .int = acc)
        (And
          (LeanRuby.Frontend.collectAdtsFromTy acc .bool = acc)
          (And
            (LeanRuby.Frontend.collectAdtsFromTy acc .string = acc)
            (LeanRuby.Frontend.collectAdtsFromTy acc .unit = acc)))) :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))

/-- Collecting ADTs from `.adt nm` inserts `nm.toName` into the accumulator. -/
theorem collectAdtsFromTy_adt_inserts_name (acc : OrderedNameSet) (nm : String) :
    LeanRuby.Frontend.collectAdtsFromTy acc (.adt nm) = acc.insert nm.toName := rfl

/-- An ordinary simple user name (`.str .anonymous "foo"`) is not classified as
compiler-generated when neither the name nor `.anonymous` is tagged by the
environment predicates or instance set. -/
theorem isCompilerGeneratedName_clean_simple_false
    (env : Environment)
    (instanceNames : Std.HashSet Name)
    (hEnvFoo : LeanRuby.Frontend.isGeneratedByEnvPredicate env (.str .anonymous "foo") = false)
    (hEnvAnon : LeanRuby.Frontend.isGeneratedByEnvPredicate env .anonymous = false)
    (hInstFoo : instanceNames.contains (.str .anonymous "foo") = false)
    (hInstAnon : instanceNames.contains .anonymous = false) :
    LeanRuby.Frontend.isCompilerGeneratedName env instanceNames (.str .anonymous "foo") = false := by
  unfold LeanRuby.Frontend.isCompilerGeneratedName
  unfold LeanRuby.Frontend.isCompilerGeneratedName
  have hSufFoo : LeanRuby.Frontend.isGeneratedBySuffix env (.str .anonymous "foo") = false := by
    simp [LeanRuby.Frontend.isGeneratedBySuffix, LeanRuby.Frontend.generatedSuffixes]
  have hSufAnon : LeanRuby.Frontend.isGeneratedBySuffix env .anonymous = false := rfl
  simp [hEnvFoo, hEnvAnon, hInstFoo, hInstAnon, hSufFoo, hSufAnon]

end LeanRuby.Frontend.FrontendTotal
