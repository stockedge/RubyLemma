import LeanRuby.Emit.Expr
import LeanRuby.CoreToRuby.Proofs
import Rails.CrubyYarvSemantics
import Std.Data.String.ToInt
import Std.Data.HashMap.Lemmas

/-!
# Verified pure scalar printer round-trip and Core-to-YARV bridge

This module defines a small, fully parenthesized pure scalar expression fragment
`PureExpr` (integer and boolean literals, lowercase Ruby identifiers, integer
arithmetic and comparisons) together with:

* a canonical printer `printPureExpr` and a total recursive-descent parser
  `parsePureExpr`;
* a kernel-checked round-trip theorem `printPureExpr_roundtrip` for well-formed
  `PureExpr` values (valid non-keyword lowercase identifiers);
* concrete agreement checks with `LeanRuby.Emit.printExpr`;
* the three-layer soundness bridge `core_to_yarv_scalar_sound`, relating the
  pure evaluator `evalPure` to `LeanRuby.CoreToRuby.evalCore`,
  `LeanRuby.CoreToRuby.evalRuby`, and `Rails.CrubyYarvSemantics.execStraight`
  over `compileHighExpr`.

The fragment is deliberately narrow. Full Ruby syntax, strings, ADTs/arrays,
`LeanRuntime` guards, tail loops/trampolines, and the CRuby C VM internals
outside the straight-line YARV fragment remain differential/empirical test
coverage only; no theorem here claims equivalence for those features.
-/

namespace LeanRuby.Emit

open LeanRuby.CoreToRuby

/-! ## Pure scalar expression fragment -/

/-- Lowercase identifier start accepted by the pure fragment: `[a-z_]`. -/
def isPureIdentStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || c == '_'

/-- Continuation character of a pure identifier: `[a-z0-9_]`. -/
def isPureIdentCont (c : Char) : Bool :=
  isPureIdentStart c || c.isDigit

theorem isPureIdentStart_false_of_isDigit {c : Char} (h : c.isDigit = true) :
    isPureIdentStart c = false := by
  have hd : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat :=
    Char.isDigit_iff_toNat.mp h
  have h0 : ('0' : Char).toNat = 48 := by decide
  have h9 : ('9' : Char).toNat = 57 := by decide
  have ha : ('a' : Char).toNat = 97 := by decide
  have hz : ('z' : Char).toNat = 122 := by decide
  unfold isPureIdentStart
  have hletter : (decide ('a' ≤ c) && decide (c ≤ 'z')) = false := by
    have h1 : ¬ ('a' ≤ c) := by
      intro hle
      have hle' : ('a' : Char).toNat ≤ c.toNat := by
        simpa [Char.toNat_val] using UInt32.le_iff_toNat_le.mp (Char.le_def.mp hle)
      omega
    simp [h1]
  have hunder : (c == '_') = false := by
    cases hc : (c == '_') with
    | false => rfl
    | true =>
      rw [beq_iff_eq] at hc
      subst hc
      have hu : ('_' : Char).toNat = 95 := by decide
      omega
  simp [hletter, hunder]

theorem isDigit_false_of_isPureIdentStart {c : Char} (h : isPureIdentStart c = true) :
    c.isDigit = false := by
  by_cases hd : c.isDigit = true
  · have hfalse := isPureIdentStart_false_of_isDigit hd
    rw [h] at hfalse
    contradiction
  · simpa using hd

/-- A variable name printable and parseable without quoting or keyword capture. -/
def IsPureVarName (name : String) : Prop :=
  (∃ c cs, name.toList = c :: cs ∧ isPureIdentStart c = true ∧
    ∀ x ∈ cs, isPureIdentCont x = true) ∧
    name ≠ "true" ∧ name ≠ "false"

/-- Pure scalar expression fragment: integers, booleans, variables, integer
arithmetic (`+`, `-`, `*`), integer comparisons (`<`, `<=`, `==`). `eq` is
interpreted on integers only so that `evalCore` and `evalHighExpr` agree without
partial type dispatch. -/
inductive PureExpr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | var (name : String)
  | add (a b : PureExpr)
  | sub (a b : PureExpr)
  | mul (a b : PureExpr)
  | lt (a b : PureExpr)
  | le (a b : PureExpr)
  | eq (a b : PureExpr)
  | boolNot (a : PureExpr)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace PureExpr

/-- Well-formedness required for the printer/parser round-trip: every variable
is a valid non-keyword lowercase Ruby identifier. -/
def wellFormed : PureExpr → Prop
  | .litInt _ => True
  | .litBool _ => True
  | .var name => IsPureVarName name
  | .add a b => wellFormed a ∧ wellFormed b
  | .sub a b => wellFormed a ∧ wellFormed b
  | .mul a b => wellFormed a ∧ wellFormed b
  | .lt a b => wellFormed a ∧ wellFormed b
  | .le a b => wellFormed a ∧ wellFormed b
  | .eq a b => wellFormed a ∧ wellFormed b
  | .boolNot a => wellFormed a

/-- Expression depth, used as the sufficient Core/Ruby evaluator fuel bound. -/
def depth : PureExpr → Nat
  | .litInt _ => 0
  | .litBool _ => 0
  | .var _ => 0
  | .add a b => 1 + max (depth a) (depth b)
  | .sub a b => 1 + max (depth a) (depth b)
  | .mul a b => 1 + max (depth a) (depth b)
  | .lt a b => 1 + max (depth a) (depth b)
  | .le a b => 1 + max (depth a) (depth b)
  | .eq a b => 1 + max (depth a) (depth b)
  | .boolNot a => 1 + depth a

/-- Canonical parenthesized Ruby printer for the pure fragment. -/
def printPureExpr : PureExpr → String
  | .litInt n => if n < 0 then "(" ++ toString n ++ ")" else toString n
  | .litBool b => if b then "true" else "false"
  | .var name => name
  | .add a b => "(" ++ printPureExpr a ++ " + " ++ printPureExpr b ++ ")"
  | .sub a b => "(" ++ printPureExpr a ++ " - " ++ printPureExpr b ++ ")"
  | .mul a b => "(" ++ printPureExpr a ++ " * " ++ printPureExpr b ++ ")"
  | .lt a b => "(" ++ printPureExpr a ++ " < " ++ printPureExpr b ++ ")"
  | .le a b => "(" ++ printPureExpr a ++ " <= " ++ printPureExpr b ++ ")"
  | .eq a b => "(" ++ printPureExpr a ++ " == " ++ printPureExpr b ++ ")"
  | .boolNot a => "(!" ++ printPureExpr a ++ ")"

end PureExpr

/-- Canonical printer as a standalone helper. -/
abbrev printPureExpr : PureExpr → String := PureExpr.printPureExpr

/-! ## String digit rendering lemmas -/

theorem int_repr_toList_of_nonneg {n : Int} (h : 0 ≤ n) :
    n.repr.toList = Nat.toDigits 10 n.toNat := by
  rw [Int.repr_eq_ite]
  simp [h, Nat.toList_repr]

theorem int_repr_toList_of_neg {n : Int} (h : n < 0) :
    n.repr.toList = '-' :: Nat.toDigits 10 (-n).toNat := by
  rw [Int.repr_eq_ite]
  have hnot : ¬ (0 ≤ n) := by omega
  simp [hnot, Nat.toList_repr]

theorem printPureExpr_toList_cons (e : PureExpr) (hwf : e.wellFormed) :
    ∃ c cs, (printPureExpr e).toList = c :: cs ∧ c ≠ '-' ∧ c ≠ '!' := by
  cases e with
  | litInt n =>
    by_cases hn : n < 0
    · refine ⟨'(', '-' :: (Nat.toDigits 10 (-n).toNat ++ [')']), ?_, by decide, by decide⟩
      simp [PureExpr.printPureExpr, hn, int_repr_toList_of_neg hn]
    · have hnn : 0 ≤ n := by omega
      cases hd : Nat.toDigits 10 n.toNat with
      | nil => exact absurd hd Nat.toDigits_ne_nil
      | cons c cs =>
        have hc : c.isDigit = true := by
          have hmem' : c ∈ Nat.toDigits 10 n.toNat := by
            rw [hd]
            exact List.mem_cons_self ..
          exact Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hmem'
        refine ⟨c, cs, ?_, ?_, ?_⟩
        · have hlist : (printPureExpr (.litInt n)).toList =
              Nat.toDigits 10 n.toNat := by
            simp [PureExpr.printPureExpr, hn, int_repr_toList_of_nonneg hnn]
          rw [hlist, hd]
        · intro hminus
          have hfalse : ('-' : Char).isDigit = false := by decide
          rw [hminus, hfalse] at hc
          contradiction
        · intro hbang
          have hfalse : ('!' : Char).isDigit = false := by decide
          rw [hbang, hfalse] at hc
          contradiction
  | litBool b =>
    cases b with
    | true =>
      exact ⟨'t', ['r', 'u', 'e'], by simp [PureExpr.printPureExpr], by decide, by decide⟩
    | false =>
      exact ⟨'f', ['a', 'l', 's', 'e'], by simp [PureExpr.printPureExpr], by decide, by decide⟩
  | var name =>
    rcases hwf with ⟨⟨c, cs, hname, hstart, _hcont⟩, _hne1, _hne2⟩
    refine ⟨c, cs, ?_, ?_, ?_⟩
    · simpa [printPureExpr, PureExpr.printPureExpr] using hname
    · intro hminus
      have hfalse : isPureIdentStart '-' = false := by decide
      rw [hminus, hfalse] at hstart
      contradiction
    · intro hbang
      have hfalse : isPureIdentStart '!' = false := by decide
      rw [hbang, hfalse] at hstart
      contradiction
  | add a b =>
    refine ⟨'(', (printPureExpr a).toList ++ (' ' :: '+' :: ' ' ::
        ((printPureExpr b).toList ++ [')'])), ?_, by decide, by decide⟩
    simp [PureExpr.printPureExpr, List.append_assoc]
  | sub a b =>
    refine ⟨'(', (printPureExpr a).toList ++ (' ' :: '-' :: ' ' ::
        ((printPureExpr b).toList ++ [')'])), ?_, by decide, by decide⟩
    simp [PureExpr.printPureExpr, List.append_assoc]
  | mul a b =>
    refine ⟨'(', (printPureExpr a).toList ++ (' ' :: '*' :: ' ' ::
        ((printPureExpr b).toList ++ [')'])), ?_, by decide, by decide⟩
    simp [PureExpr.printPureExpr, List.append_assoc]
  | lt a b =>
    refine ⟨'(', (printPureExpr a).toList ++ (' ' :: '<' :: ' ' ::
        ((printPureExpr b).toList ++ [')'])), ?_, by decide, by decide⟩
    simp [PureExpr.printPureExpr, List.append_assoc]
  | le a b =>
    refine ⟨'(', (printPureExpr a).toList ++ (' ' :: '<' :: '=' :: ' ' ::
        ((printPureExpr b).toList ++ [')'])), ?_, by decide, by decide⟩
    simp [PureExpr.printPureExpr, List.append_assoc]
  | eq a b =>
    refine ⟨'(', (printPureExpr a).toList ++ (' ' :: '=' :: '=' :: ' ' ::
        ((printPureExpr b).toList ++ [')'])), ?_, by decide, by decide⟩
    simp [PureExpr.printPureExpr, List.append_assoc]
  | boolNot a =>
    refine ⟨'(', '!' :: ((printPureExpr a).toList ++ [')']), ?_, by decide, by decide⟩
    simp [PureExpr.printPureExpr]

/-! ## Total recursive-descent parser -/

namespace PureParser

/-- Take the longest prefix satisfying `p`; structurally recursive. -/
private def takeWhile (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if p c then
      let (pre, rest) := takeWhile p cs
      (c :: pre, rest)
    else ([], c :: cs)

private theorem takeWhile_append_of_all (p : Char → Bool) (pre tail : List Char)
    (hpre : ∀ c ∈ pre, p c = true)
    (htail : ∀ c rest, tail = c :: rest → p c = false) :
    takeWhile p (pre ++ tail) = (pre, tail) := by
  induction pre with
  | nil =>
    cases tail with
    | nil => rfl
    | cons c rest =>
      have hc := htail c rest rfl
      simp [takeWhile, hc]
  | cons c cs ih =>
    have hc : p c = true := hpre c (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hpre x (List.mem_cons_of_mem c hx))
    simp only [List.cons_append, takeWhile, hc, ite_true]
    rw [ih']

/-- Characters that can validly follow an atom in the canonical syntax. -/
def stopAfterAtom : List Char → Bool
  | [] => true
  | c :: _ => c == ' ' || c == ')' || c == ';'

theorem stopAfterAtom_cases (rest : List Char) (h : stopAfterAtom rest = true) :
    rest = [] ∨ ∃ r, rest = ' ' :: r ∨ rest = ')' :: r ∨ rest = ';' :: r := by
  cases rest with
  | nil => exact Or.inl rfl
  | cons c r =>
    simp only [stopAfterAtom, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨r, Or.inl (by rw [h])⟩
    · exact Or.inr ⟨r, Or.inr (Or.inl (by rw [h]))⟩
    · exact Or.inr ⟨r, Or.inr (Or.inr (by rw [h]))⟩

theorem stopAfterAtom_not_digit (rest : List Char) (h : stopAfterAtom rest = true)
    (c : Char) (r : List Char) (hr : rest = c :: r) : c.isDigit = false := by
  rcases stopAfterAtom_cases rest h with hnil | ⟨r0, hsp | hrp | hsemi⟩
  · subst hnil; cases hr
  · subst hsp; injection hr with hc _; subst hc; decide
  · subst hrp; injection hr with hc _; subst hc; decide
  · subst hsemi; injection hr with hc _; subst hc; decide

theorem stopAfterAtom_not_identCont (rest : List Char) (h : stopAfterAtom rest = true)
    (c : Char) (r : List Char) (hr : rest = c :: r) : isPureIdentCont c = false := by
  rcases stopAfterAtom_cases rest h with hnil | ⟨r0, hsp | hrp | hsemi⟩
  · subst hnil; cases hr
  · subst hsp; injection hr with hc _; subst hc; decide
  · subst hrp; injection hr with hc _; subst hc; decide
  · subst hsemi; injection hr with hc _; subst hc; decide

private inductive BinOp where
  | add | sub | mul | lt | le | eq

private def parseOp : List Char → Option (BinOp × List Char)
  | ' ' :: '+' :: ' ' :: rest => some (.add, rest)
  | ' ' :: '-' :: ' ' :: rest => some (.sub, rest)
  | ' ' :: '*' :: ' ' :: rest => some (.mul, rest)
  | ' ' :: '=' :: '=' :: ' ' :: rest => some (.eq, rest)
  | ' ' :: '<' :: '=' :: ' ' :: rest => some (.le, rest)
  | ' ' :: '<' :: ' ' :: rest => some (.lt, rest)
  | _ => none

private def applyOp : BinOp → PureExpr → PureExpr → PureExpr
  | .add, a, b => .add a b
  | .sub, a, b => .sub a b
  | .mul, a, b => .mul a b
  | .lt, a, b => .lt a b
  | .le, a, b => .le a b
  | .eq, a, b => .eq a b

/-- Parse a non-empty decimal digit list. -/
private def parseDigits (cs : List Char) : Nat :=
  Nat.ofDigitChars 10 cs 0

/-- Parse one pure expression from the front of `cs` with a fuel bound. Fuel is
strictly decreasing along recursive calls, so the parser is total. -/
private def parseExprCore : Nat → List Char → Option (PureExpr × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, c :: cs =>
    if isPureIdentStart c then
      let (more, rest) := takeWhile isPureIdentCont cs
      let name := String.ofList (c :: more)
      if name = "true" then
        some (.litBool true, rest)
      else if name = "false" then
        some (.litBool false, rest)
      else
        some (.var name, rest)
    else if c.isDigit then
      let (more, rest) := takeWhile Char.isDigit cs
      some (.litInt (parseDigits (c :: more) : Int), rest)
    else if c = '(' then
      match cs with
      | [] => none
      | c' :: rest =>
        if c' = '-' then
          let (more, rest') := takeWhile Char.isDigit rest
          match rest' with
          | ')' :: tail =>
            some (.litInt (-(parseDigits more : Int)), tail)
          | _ => none
        else if c' = '!' then
          match parseExprCore fuel rest with
          | none => none
          | some (a, rest1) =>
            match rest1 with
            | ')' :: tail => some (.boolNot a, tail)
            | _ => none
        else
          match parseExprCore fuel (c' :: rest) with
          | none => none
          | some (a, rest1) =>
            match parseOp rest1 with
            | none => none
            | some (op, rest2) =>
              match parseExprCore fuel rest2 with
              | none => none
              | some (b, rest3) =>
                match rest3 with
                | ')' :: tail => some (applyOp op a b, tail)
                | _ => none
    else none

private theorem parseExprCore_binary
    (op : BinOp) (opText : List Char) (mk : PureExpr → PureExpr → PureExpr)
    (a b : PureExpr) (hwa : a.wellFormed) (hwb : b.wellFormed)
    (iha : a.wellFormed → ∀ (fuel : Nat) (rest : List Char),
      a.depth + 1 ≤ fuel → stopAfterAtom rest = true →
      parseExprCore fuel ((printPureExpr a).toList ++ rest) = some (a, rest))
    (ihb : b.wellFormed → ∀ (fuel : Nat) (rest : List Char),
      b.depth + 1 ≤ fuel → stopAfterAtom rest = true →
      parseExprCore fuel ((printPureExpr b).toList ++ rest) = some (b, rest))
    (hprint : printPureExpr (mk a b) =
      "(" ++ printPureExpr a ++ String.ofList opText ++ printPureExpr b ++ ")")
    (hparseOp : ∀ rest : List Char, parseOp (opText ++ rest) = some (op, rest))
    (hstopOp : ∀ xs : List Char, stopAfterAtom (opText ++ xs) = true)
    (happly : applyOp op a b = mk a b)
    (fuel : Nat) (hfuel : 1 + max a.depth b.depth + 1 ≤ fuel)
    (rest : List Char) (_hstop : stopAfterAtom rest = true) :
    parseExprCore fuel ((printPureExpr (mk a b)).toList ++ rest) = some (mk a b, rest) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
    have hmaxA := Nat.le_max_left a.depth b.depth
    have hmaxB := Nat.le_max_right a.depth b.depth
    have hda : a.depth + 1 ≤ fuel' := by omega
    have hdb : b.depth + 1 ≤ fuel' := by omega
    rcases printPureExpr_toList_cons a hwa with ⟨c, cs, hpa, hcne, hcneBang⟩
    have hlist : (printPureExpr (mk a b)).toList ++ rest =
        '(' :: (c :: (cs ++ (opText ++ ((printPureExpr b).toList ++ ')' :: rest)))) := by
      rw [hprint]
      simp only [String.toList_append, String.toList_ofList, List.append_assoc,
        List.cons_append, List.nil_append,
        show "(".toList = ['('] by rfl, show ")".toList = [')'] by rfl]
      rw [hpa]
      simp only [List.cons_append]
    have hstartParen : isPureIdentStart '(' = false := by decide
    have hdigParen : ('(' : Char).isDigit = false := by decide
    have hparseA : parseExprCore fuel' ((printPureExpr a).toList ++
          (opText ++ ((printPureExpr b).toList ++ ')' :: rest))) =
        some (a, opText ++ ((printPureExpr b).toList ++ ')' :: rest)) :=
      iha hwa fuel' (opText ++ ((printPureExpr b).toList ++ ')' :: rest)) hda
        (hstopOp _)
    have hparseB : parseExprCore fuel' ((printPureExpr b).toList ++ ')' :: rest) =
        some (b, ')' :: rest) :=
      ihb hwb fuel' (')' :: rest) hdb (by simp [stopAfterAtom])
    rw [hlist]
    simp only [parseExprCore, hstartParen, hdigParen, Bool.false_eq_true, ite_true,
      ite_false, hcne, hcneBang]
    rw [show c :: (cs ++ (opText ++ ((printPureExpr b).toList ++ ')' :: rest))) =
        (printPureExpr a).toList ++
          (opText ++ ((printPureExpr b).toList ++ ')' :: rest)) by
      rw [hpa, List.cons_append]]
    rw [hparseA]
    dsimp only
    rw [hparseOp ((printPureExpr b).toList ++ ')' :: rest)]
    dsimp only
    rw [hparseB]
    simp [happly]

theorem parseExprCore_printPureExpr (e : PureExpr) :
    e.wellFormed → ∀ (fuel : Nat) (rest : List Char), e.depth + 1 ≤ fuel →
      stopAfterAtom rest = true →
      parseExprCore fuel ((printPureExpr e).toList ++ rest) = some (e, rest) := by
  induction e with
  | litInt n =>
    intro _ fuel rest hfuel hstop
    cases fuel with
    | zero => simp [PureExpr.depth] at hfuel
    | succ fuel' =>
      by_cases hn : n < 0
      · have hlist :
            (printPureExpr (.litInt n)).toList ++ rest =
              '(' :: '-' :: (Nat.toDigits 10 (-n).toNat ++ ')' :: rest) := by
          simp [PureExpr.printPureExpr, hn, int_repr_toList_of_neg hn, List.append_assoc]
        have hstartParen : isPureIdentStart '(' = false := by decide
        have hdigParen : ('(' : Char).isDigit = false := by decide
        have htake : takeWhile Char.isDigit (Nat.toDigits 10 (-n).toNat ++ ')' :: rest) =
            (Nat.toDigits 10 (-n).toNat, ')' :: rest) := by
          apply takeWhile_append_of_all
          · intro x hx
            exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hx
          · intro x r hx
            injection hx with hx _; subst hx; decide
        have hval : -(((-n).toNat : Nat) : Int) = n := by
          have hpos : 0 ≤ -n := by omega
          have hcast : ((-n).toNat : Int) = -n := Int.toNat_of_nonneg hpos
          omega
        rw [hlist]
        simp only [parseExprCore, hstartParen, hdigParen, Bool.false_eq_true, ite_true,
          ite_false]
        rw [htake]
        simp only [parseDigits, Nat.ofDigitChars_ten_toDigits]
        rw [hval]
      · have hnn : 0 ≤ n := by omega
        have hlist : (printPureExpr (.litInt n)).toList ++ rest =
            Nat.toDigits 10 n.toNat ++ rest := by
          simp [PureExpr.printPureExpr, hn, int_repr_toList_of_nonneg hnn]
        cases hdigits : Nat.toDigits 10 n.toNat with
        | nil => exact absurd hdigits Nat.toDigits_ne_nil
        | cons c more =>
          have hmem : ∀ x ∈ (c :: more), x.isDigit = true := by
            intro x hx
            have hx' : x ∈ Nat.toDigits 10 n.toNat := by
              rw [hdigits]
              exact hx
            exact Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hx'
          have hcDigit : c.isDigit = true := hmem c (List.mem_cons_self ..)
          have hstart : isPureIdentStart c = false :=
            isPureIdentStart_false_of_isDigit hcDigit
          have htake : takeWhile Char.isDigit (more ++ rest) = (more, rest) := by
            apply takeWhile_append_of_all
            · intro x hx
              exact hmem x (List.mem_cons_of_mem c hx)
            · intro x r hx
              exact stopAfterAtom_not_digit rest hstop x r hx
          rw [hlist, hdigits]
          simp only [List.cons_append]
          simp only [parseExprCore, hstart, hcDigit, Bool.false_eq_true, ite_true, ite_false]
          rw [htake]
          rw [← hdigits]
          simp only [parseDigits, Nat.ofDigitChars_ten_toDigits]
          have hcast : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg hnn
          rw [hcast]
  | litBool b =>
    intro _ fuel rest hfuel hstop
    cases fuel with
    | zero => simp [PureExpr.depth] at hfuel
    | succ fuel' =>
      cases b with
      | true =>
        have hlist : (printPureExpr (.litBool true)).toList ++ rest =
            't' :: (['r', 'u', 'e'] ++ rest) := by
          simp [PureExpr.printPureExpr]
        have hstart : isPureIdentStart 't' = true := by decide
        have htake : takeWhile isPureIdentCont (['r', 'u', 'e'] ++ rest) =
            (['r', 'u', 'e'], rest) := by
          apply takeWhile_append_of_all
          · intro x hx
            simp at hx
            rcases hx with rfl | rfl | rfl <;> decide
          · intro x r hx
            exact stopAfterAtom_not_identCont rest hstop x r hx
        rw [hlist]
        simp only [parseExprCore, hstart, ite_true]
        rw [htake]
        simp
      | false =>
        have hlist : (printPureExpr (.litBool false)).toList ++ rest =
            'f' :: (['a', 'l', 's', 'e'] ++ rest) := by
          simp [PureExpr.printPureExpr]
        have hstart : isPureIdentStart 'f' = true := by decide
        have htake : takeWhile isPureIdentCont (['a', 'l', 's', 'e'] ++ rest) =
            (['a', 'l', 's', 'e'], rest) := by
          apply takeWhile_append_of_all
          · intro x hx
            simp at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
          · intro x r hx
            exact stopAfterAtom_not_identCont rest hstop x r hx
        rw [hlist]
        simp only [parseExprCore, hstart, ite_true]
        rw [htake]
        simp
  | var name =>
    intro hwf fuel rest hfuel hstop
    cases fuel with
    | zero => simp [PureExpr.depth] at hfuel
    | succ fuel' =>
      rcases hwf with ⟨⟨c, cs, hname, hstart, hcont⟩, hne1, hne2⟩
      have hlist : (printPureExpr (.var name)).toList ++ rest = c :: (cs ++ rest) := by
        simp [PureExpr.printPureExpr, hname]
      have htake : takeWhile isPureIdentCont (cs ++ rest) = (cs, rest) := by
        apply takeWhile_append_of_all
        · intro x hx; exact hcont x hx
        · intro x r hx
          exact stopAfterAtom_not_identCont rest hstop x r hx
      have hof : String.ofList (c :: cs) = name := by
        rw [← hname]
        exact String.ofList_toList
      rw [hlist]
      simp only [parseExprCore, hstart, ite_true]
      rw [htake]
      simp [hof, hne1, hne2]
  | add a b iha ihb =>
    intro hwf fuel rest hfuel hstop
    exact parseExprCore_binary .add [' ', '+', ' '] PureExpr.add a b hwf.1 hwf.2 iha ihb
      (by simp [PureExpr.printPureExpr]) (fun rest => by simp [parseOp])
      (by simp [stopAfterAtom]) (by rfl) fuel (by simpa [PureExpr.depth] using hfuel) rest hstop
  | sub a b iha ihb =>
    intro hwf fuel rest hfuel hstop
    exact parseExprCore_binary .sub [' ', '-', ' '] PureExpr.sub a b hwf.1 hwf.2 iha ihb
      (by simp [PureExpr.printPureExpr]) (fun rest => by simp [parseOp])
      (by simp [stopAfterAtom]) (by rfl) fuel (by simpa [PureExpr.depth] using hfuel) rest hstop
  | mul a b iha ihb =>
    intro hwf fuel rest hfuel hstop
    exact parseExprCore_binary .mul [' ', '*', ' '] PureExpr.mul a b hwf.1 hwf.2 iha ihb
      (by simp [PureExpr.printPureExpr]) (fun rest => by simp [parseOp])
      (by simp [stopAfterAtom]) (by rfl) fuel (by simpa [PureExpr.depth] using hfuel) rest hstop
  | lt a b iha ihb =>
    intro hwf fuel rest hfuel hstop
    exact parseExprCore_binary .lt [' ', '<', ' '] PureExpr.lt a b hwf.1 hwf.2 iha ihb
      (by simp [PureExpr.printPureExpr]) (fun rest => by simp [parseOp])
      (by simp [stopAfterAtom]) (by rfl) fuel (by simpa [PureExpr.depth] using hfuel) rest hstop
  | le a b iha ihb =>
    intro hwf fuel rest hfuel hstop
    exact parseExprCore_binary .le [' ', '<', '=', ' '] PureExpr.le a b hwf.1 hwf.2 iha ihb
      (by simp [PureExpr.printPureExpr]) (fun rest => by simp [parseOp])
      (by simp [stopAfterAtom]) (by rfl) fuel (by simpa [PureExpr.depth] using hfuel) rest hstop
  | eq a b iha ihb =>
    intro hwf fuel rest hfuel hstop
    exact parseExprCore_binary .eq [' ', '=', '=', ' '] PureExpr.eq a b hwf.1 hwf.2 iha ihb
      (by simp [PureExpr.printPureExpr]) (fun rest => by simp [parseOp])
      (by simp [stopAfterAtom]) (by rfl) fuel (by simpa [PureExpr.depth] using hfuel) rest hstop
  | boolNot a iha =>
    intro hwf fuel rest hfuel hstop
    cases fuel with
    | zero => simp [PureExpr.depth] at hfuel
    | succ fuel' =>
      have hda : a.depth + 1 ≤ fuel' := by
        simp [PureExpr.depth] at hfuel
        omega
      have hlist : (printPureExpr (.boolNot a)).toList ++ rest =
          '(' :: '!' :: ((printPureExpr a).toList ++ ')' :: rest) := by
        simp [PureExpr.printPureExpr, List.append_assoc]
      have hstartParen : isPureIdentStart '(' = false := by decide
      have hdigParen : ('(' : Char).isDigit = false := by decide
      rw [hlist]
      simp only [parseExprCore, hstartParen, hdigParen, Bool.false_eq_true, ite_true,
        ite_false]
      rw [iha hwf fuel' (')' :: rest) hda (by simp [stopAfterAtom])]
      simp

end PureParser

/-- Total parser for the canonical pure scalar syntax. Returns `none` on any
malformed input or trailing characters. -/
def parsePureExpr (input : String) : Option PureExpr :=
  let cs := input.toList
  match PureParser.parseExprCore cs.length cs with
  | some (e, []) => some e
  | _ => none

theorem parsePureExpr_rejects_empty : parsePureExpr "" = none := rfl

theorem parsePureExpr_rejects_malformed : parsePureExpr "(1 +" = none := rfl

theorem printPureExpr_length_ge_depth (e : PureExpr) (hwf : e.wellFormed) :
    e.depth + 1 ≤ (printPureExpr e).toList.length := by
  induction e with
  | litInt n =>
    by_cases hn : n < 0
    · simp [PureExpr.depth, printPureExpr, PureExpr.printPureExpr, hn]
    · have hnn : 0 ≤ n := by omega
      simp only [PureExpr.depth]
      rw [show (printPureExpr (.litInt n)).toList = Nat.toDigits 10 n.toNat by
        simp [PureExpr.printPureExpr, hn, int_repr_toList_of_nonneg hnn]]
      exact Nat.length_toDigits_pos
  | litBool b =>
    cases b <;> simp [PureExpr.depth, printPureExpr, PureExpr.printPureExpr]
  | var name =>
    rcases hwf with ⟨⟨c, cs, hname, _hstart, _hcont⟩, _hne1, _hne2⟩
    simp only [PureExpr.depth]
    rw [show (printPureExpr (.var name)).toList = name.toList by
      simp [printPureExpr, PureExpr.printPureExpr]]
    rw [hname]
    simp
  | boolNot a iha =>
    have h1 := iha hwf
    simp [PureExpr.depth, printPureExpr, PureExpr.printPureExpr, String.toList_append] at h1 ⊢
    omega
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb
  | lt a b iha ihb | le a b iha ihb | eq a b iha ihb =>
    have h1 := iha hwf.1
    have h2 := ihb hwf.2
    simp [PureExpr.depth, printPureExpr, PureExpr.printPureExpr, String.toList_append] at *
    rw [Nat.max_def]
    by_cases hle : a.depth ≤ b.depth
    · simp [hle]; omega
    · simp [hle]; omega

theorem printPureExpr_roundtrip (e : PureExpr) (hwf : e.wellFormed) :
    parsePureExpr (printPureExpr e) = some e := by
  have hdepth := printPureExpr_length_ge_depth e hwf
  have hparse := PureParser.parseExprCore_printPureExpr e hwf
    (printPureExpr e).toList.length [] hdepth rfl
  rw [List.append_nil] at hparse
  simp only [parsePureExpr]
  rw [hparse]

/-! ## Core / Ruby AST / YARV scalar semantics -/

def toCore : PureExpr → CoreToRuby.Expr
  | .litInt n => .lit (.int n)
  | .litBool b => .lit (.bool b)
  | .var x => .var x
  | .add a b => .prim .intAdd [toCore a, toCore b]
  | .sub a b => .prim .intSub [toCore a, toCore b]
  | .mul a b => .prim .intMul [toCore a, toCore b]
  | .lt a b => .prim .intLt [toCore a, toCore b]
  | .le a b => .prim .intLe [toCore a, toCore b]
  | .eq a b => .prim .intEq [toCore a, toCore b]
  | .boolNot a => .prim .boolNot [toCore a]

def toRExpr : PureExpr → CoreToRuby.RExpr
  | .litInt n => .lit (.int n)
  | .litBool b => .lit (.bool b)
  | .var x => .var x
  | .add a b => .prim .add [toRExpr a, toRExpr b]
  | .sub a b => .prim .sub [toRExpr a, toRExpr b]
  | .mul a b => .prim .mul [toRExpr a, toRExpr b]
  | .lt a b => .prim .lt [toRExpr a, toRExpr b]
  | .le a b => .prim .le [toRExpr a, toRExpr b]
  | .eq a b => .prim .eq [toRExpr a, toRExpr b]
  | .boolNot a => .prim .boolNot [toRExpr a]

theorem compile_toCore_eq_toRExpr (e : PureExpr) :
    compileExpr (toCore e) = toRExpr e := by
  induction e with
  | litInt n => rfl
  | litBool b => rfl
  | var x => rfl
  | boolNot a iha =>
    simp [toCore, toRExpr, compileExpr, Term.map, Term.mapList, compilePrimOp, iha]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb
  | lt a b iha ihb | le a b iha ihb | eq a b iha ihb =>
    simp [toCore, toRExpr, compileExpr, Term.map, Term.mapList, compilePrimOp, iha, ihb]

/-- Pure evaluator for the scalar fragment, matching integer Core primitives and
integer-only equality. -/
def evalPure (env : String → CoreToRuby.Val) : PureExpr → Option CoreToRuby.Val
  | .litInt n => some (.int n)
  | .litBool b => some (.bool b)
  | .var x => some (env x)
  | .add a b =>
    match evalPure env a, evalPure env b with
    | some (.int x), some (.int y) => some (.int (x + y))
    | _, _ => none
  | .sub a b =>
    match evalPure env a, evalPure env b with
    | some (.int x), some (.int y) => some (.int (x - y))
    | _, _ => none
  | .mul a b =>
    match evalPure env a, evalPure env b with
    | some (.int x), some (.int y) => some (.int (x * y))
    | _, _ => none
  | .lt a b =>
    match evalPure env a, evalPure env b with
    | some (.int x), some (.int y) => some (.bool (decide (x < y)))
    | _, _ => none
  | .le a b =>
    match evalPure env a, evalPure env b with
    | some (.int x), some (.int y) => some (.bool (decide (x ≤ y)))
    | _, _ => none
  | .eq a b =>
    match evalPure env a, evalPure env b with
    | some (.int x), some (.int y) => some (.bool (decide (x = y)))
    | _, _ => none
  | .boolNot a =>
    match evalPure env a with
    | some (.bool b) => some (.bool (!b))
    | _ => none

def valToYarv : CoreToRuby.Val → Option Rails.CrubyYarvSemantics.YarvVal
  | .int i => some (.int i)
  | .bool b => some (.bool b)
  | _ => none

def toHighExpr (idxOf : String → Nat) : PureExpr → Rails.CrubyYarvSemantics.HighExpr
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .var x => .var (idxOf x)
  | .add a b => .add (toHighExpr idxOf a) (toHighExpr idxOf b)
  | .sub a b => .sub (toHighExpr idxOf a) (toHighExpr idxOf b)
  | .mul a b => .mul (toHighExpr idxOf a) (toHighExpr idxOf b)
  | .lt a b => .lt (toHighExpr idxOf a) (toHighExpr idxOf b)
  | .le a b => .le (toHighExpr idxOf a) (toHighExpr idxOf b)
  | .eq a b => .eq (toHighExpr idxOf a) (toHighExpr idxOf b)
  | .boolNot a => .boolNot (toHighExpr idxOf a)

/-- Environment correspondence for the bridge: every Core variable lookup is
mapped by `idxOf` to the same scalar YARV value. -/
def envMatches (coreEnv : CoreToRuby.Env) (idxOf : String → Nat)
    (yarvEnv : Nat → Rails.CrubyYarvSemantics.YarvVal) : Prop :=
  ∀ x v, CoreToRuby.lookupEnv coreEnv x = .ok v →
    valToYarv v = some (yarvEnv (idxOf x))

private theorem evalCore_intBinOp_step
    (prog : CoreToRuby.Prog) (fuel : Nat) (coreEnv : CoreToRuby.Env)
    (op : CoreToRuby.PrimOp) (a b : CoreToRuby.Expr) (x y : Int) (res : CoreToRuby.Val)
    (ha : evalCore prog fuel coreEnv a = .ok (.int x))
    (hb : evalCore prog fuel coreEnv b = .ok (.int y))
    (hprim : evalPrim op [.int x, .int y] = .ok res) :
    evalCore prog (fuel + 1) coreEnv (.prim op [a, b]) = .ok res := by
  simp only [evalCore] at ha hb
  dsimp only [coreSemantics] at ha hb
  simp only [evalCore, coreSemantics, Semantics.eval, Semantics.evalList, ha, hb,
    bind, Except.bind]
  exact hprim

private theorem evalCore_intBinOp
    (prog : CoreToRuby.Prog) (coreEnv : CoreToRuby.Env) (env : String → CoreToRuby.Val)
    (op : CoreToRuby.PrimOp) (f : Int → Int → CoreToRuby.Val)
    (mk : PureExpr → PureExpr → PureExpr) (a b : PureExpr)
    (iha : ∀ (fuel : Nat) (v : CoreToRuby.Val), a.depth + 1 ≤ fuel →
      evalPure env a = some v → evalCore prog fuel coreEnv (toCore a) = .ok v)
    (ihb : ∀ (fuel : Nat) (v : CoreToRuby.Val), b.depth + 1 ≤ fuel →
      evalPure env b = some v → evalCore prog fuel coreEnv (toCore b) = .ok v)
    (hpure : evalPure env (mk a b) =
      match evalPure env a, evalPure env b with
      | some (.int x), some (.int y) => some (f x y)
      | _, _ => none)
    (htoCore : toCore (mk a b) = .prim op [toCore a, toCore b])
    (hdepth : (mk a b).depth = 1 + max a.depth b.depth)
    (hprim : ∀ x y, evalPrim op [.int x, .int y] = .ok (f x y))
    (fuel : Nat) (v : CoreToRuby.Val) (hfuel : (mk a b).depth + 1 ≤ fuel)
    (heval : evalPure env (mk a b) = some v) :
    evalCore prog fuel coreEnv (toCore (mk a b)) = .ok v := by
  rw [htoCore]
  cases fuel with
  | zero => simp at hfuel
  | succ fuel' =>
    rw [hdepth] at hfuel
    have hda : a.depth + 1 ≤ fuel' := by
      have hmax := Nat.le_max_left a.depth b.depth
      omega
    have hdb : b.depth + 1 ≤ fuel' := by
      have hmax := Nat.le_max_right a.depth b.depth
      omega
    rw [hpure] at heval
    cases ha : evalPure env a with
    | none => simp [ha] at heval
    | some va =>
      cases hb : evalPure env b with
      | none => simp [ha, hb] at heval
      | some vb =>
        cases va with
        | int x =>
          cases vb with
          | int y =>
            simp only [ha, hb, Option.some.injEq] at heval
            subst v
            exact evalCore_intBinOp_step prog fuel' coreEnv op (toCore a) (toCore b) x y
              (f x y) (iha fuel' (.int x) hda ha) (ihb fuel' (.int y) hdb hb) (hprim x y)
          | _ => simp [ha, hb] at heval
        | _ => simp [ha, hb] at heval

private theorem evalCore_toCore_of_evalPure
    (prog : CoreToRuby.Prog) (coreEnv : CoreToRuby.Env) (env : String → CoreToRuby.Val)
    (hcoreEnv : ∀ x, CoreToRuby.lookupEnv coreEnv x = .ok (env x))
    (e : PureExpr) :
    ∀ (fuel : Nat) (v : CoreToRuby.Val), e.depth + 1 ≤ fuel →
      evalPure env e = some v → evalCore prog fuel coreEnv (toCore e) = .ok v := by
  induction e with
  | litInt n =>
    intro fuel v hfuel heval
    cases fuel with
    | zero => simp [PureExpr.depth] at hfuel
    | succ fuel' =>
      have hv : v = .int n := by simpa [evalPure] using heval.symm
      subst v
      simp [toCore, evalCore, coreSemantics, Semantics.eval, evalLit]
  | litBool b =>
    intro fuel v hfuel heval
    cases fuel with
    | zero => simp [PureExpr.depth] at hfuel
    | succ fuel' =>
      have hv : v = .bool b := by simpa [evalPure] using heval.symm
      subst v
      simp [toCore, evalCore, coreSemantics, Semantics.eval, evalLit]
  | var x =>
    intro fuel v hfuel heval
    cases fuel with
    | zero => simp [PureExpr.depth] at hfuel
    | succ fuel' =>
      have hv : v = env x := by simpa [evalPure] using heval.symm
      subst v
      simp [toCore, evalCore, coreSemantics, Semantics.eval, hcoreEnv x]
  | add a b iha ihb =>
    intro fuel v hfuel heval
    exact evalCore_intBinOp prog coreEnv env .intAdd (fun x y => .int (x + y))
      PureExpr.add a b iha ihb rfl rfl rfl (fun _ _ => rfl) fuel v hfuel heval
  | sub a b iha ihb =>
    intro fuel v hfuel heval
    exact evalCore_intBinOp prog coreEnv env .intSub (fun x y => .int (x - y))
      PureExpr.sub a b iha ihb rfl rfl rfl (fun _ _ => rfl) fuel v hfuel heval
  | mul a b iha ihb =>
    intro fuel v hfuel heval
    exact evalCore_intBinOp prog coreEnv env .intMul (fun x y => .int (x * y))
      PureExpr.mul a b iha ihb rfl rfl rfl (fun _ _ => rfl) fuel v hfuel heval
  | lt a b iha ihb =>
    intro fuel v hfuel heval
    exact evalCore_intBinOp prog coreEnv env .intLt (fun x y => .bool (decide (x < y)))
      PureExpr.lt a b iha ihb rfl rfl rfl (fun _ _ => rfl) fuel v hfuel heval
  | le a b iha ihb =>
    intro fuel v hfuel heval
    exact evalCore_intBinOp prog coreEnv env .intLe (fun x y => .bool (decide (x ≤ y)))
      PureExpr.le a b iha ihb rfl rfl rfl (fun _ _ => rfl) fuel v hfuel heval
  | eq a b iha ihb =>
    intro fuel v hfuel heval
    exact evalCore_intBinOp prog coreEnv env .intEq (fun x y => .bool (decide (x = y)))
      PureExpr.eq a b iha ihb rfl rfl rfl (fun _ _ => rfl) fuel v hfuel heval
  | boolNot a iha =>
    intro fuel v hfuel heval
    cases fuel with
    | zero => simp [PureExpr.depth] at hfuel
    | succ fuel' =>
      simp only [evalPure] at heval
      cases ha : evalPure env a with
      | none => simp [ha] at heval
      | some va =>
        cases va with
        | bool b =>
          simp only [ha, Option.some.injEq] at heval
          subst v
          have hda : a.depth + 1 ≤ fuel' := by
            simp [PureExpr.depth] at hfuel
            omega
          have hCoreA : evalCore prog fuel' coreEnv (toCore a) = .ok (.bool b) :=
            iha fuel' (.bool b) hda ha
          simp only [toCore, evalCore, Semantics.eval, Semantics.evalList,
            bind, Except.bind, hCoreA]
          simp [coreSemantics, evalPrim]
        | _ => simp [ha] at heval

private theorem evalHighExpr_intBinOp
    (idxOf : String → Nat) (yarvEnv : Nat → Rails.CrubyYarvSemantics.YarvVal)
    (env : String → CoreToRuby.Val)
    (mk : PureExpr → PureExpr → PureExpr)
    (highOp : Rails.CrubyYarvSemantics.HighExpr → Rails.CrubyYarvSemantics.HighExpr →
      Rails.CrubyYarvSemantics.HighExpr)
    (pureVal : Int → Int → CoreToRuby.Val)
    (yarvVal : Int → Int → Rails.CrubyYarvSemantics.YarvVal)
    (a b : PureExpr)
    (iha : ∀ (v : CoreToRuby.Val) (vy : Rails.CrubyYarvSemantics.YarvVal),
      evalPure env a = some v → valToYarv v = some vy →
      Rails.CrubyYarvSemantics.evalHighExpr yarvEnv (toHighExpr idxOf a) = some vy)
    (ihb : ∀ (v : CoreToRuby.Val) (vy : Rails.CrubyYarvSemantics.YarvVal),
      evalPure env b = some v → valToYarv v = some vy →
      Rails.CrubyYarvSemantics.evalHighExpr yarvEnv (toHighExpr idxOf b) = some vy)
    (hpure : evalPure env (mk a b) =
      match evalPure env a, evalPure env b with
      | some (.int x), some (.int y) => some (pureVal x y)
      | _, _ => none)
    (htoHigh : toHighExpr idxOf (mk a b) =
      highOp (toHighExpr idxOf a) (toHighExpr idxOf b))
    (hhigh : ∀ x y : Int,
      Rails.CrubyYarvSemantics.evalHighExpr yarvEnv (toHighExpr idxOf a) = some (.int x) →
      Rails.CrubyYarvSemantics.evalHighExpr yarvEnv (toHighExpr idxOf b) = some (.int y) →
      Rails.CrubyYarvSemantics.evalHighExpr yarvEnv
        (highOp (toHighExpr idxOf a) (toHighExpr idxOf b)) = some (yarvVal x y))
    (hpureYarv : ∀ x y, valToYarv (pureVal x y) = some (yarvVal x y))
    (v : CoreToRuby.Val) (vy : Rails.CrubyYarvSemantics.YarvVal)
    (heval : evalPure env (mk a b) = some v) (hval : valToYarv v = some vy) :
    Rails.CrubyYarvSemantics.evalHighExpr yarvEnv (toHighExpr idxOf (mk a b)) = some vy := by
  rw [htoHigh]
  rw [hpure] at heval
  cases ha : evalPure env a with
  | none => simp [ha] at heval
  | some va =>
    cases hb : evalPure env b with
    | none => simp [ha, hb] at heval
    | some vb =>
      cases va with
      | int x =>
        cases vb with
        | int y =>
          simp only [ha, hb, Option.some.injEq] at heval
          subst v
          have hval' : some (yarvVal x y) = some vy := by
            rw [← hpureYarv x y]
            exact hval
          have hvy := Option.some.inj hval'
          rw [← hvy]
          exact hhigh x y (iha (.int x) (.int x) ha rfl) (ihb (.int y) (.int y) hb rfl)
        | _ => simp [ha, hb] at heval
      | _ => simp [ha, hb] at heval

private theorem evalHighExpr_toHighExpr_of_evalPure
    (idxOf : String → Nat) (yarvEnv : Nat → Rails.CrubyYarvSemantics.YarvVal)
    (env : String → CoreToRuby.Val)
    (hyarv : ∀ x, valToYarv (env x) = some (yarvEnv (idxOf x)))
    (e : PureExpr) :
    ∀ (v : CoreToRuby.Val) (vy : Rails.CrubyYarvSemantics.YarvVal),
      evalPure env e = some v → valToYarv v = some vy →
      Rails.CrubyYarvSemantics.evalHighExpr yarvEnv (toHighExpr idxOf e) = some vy := by
  induction e with
  | litInt n =>
    intro v vy heval hval
    have hv : v = .int n := by simpa [evalPure] using heval.symm
    subst v
    have hvy : vy = Rails.CrubyYarvSemantics.YarvVal.int n := by
      simpa [valToYarv] using hval.symm
    subst vy
    rfl
  | litBool b =>
    intro v vy heval hval
    have hv : v = .bool b := by simpa [evalPure] using heval.symm
    subst v
    have hvy : vy = Rails.CrubyYarvSemantics.YarvVal.bool b := by
      simpa [valToYarv] using hval.symm
    subst vy
    rfl
  | var x =>
    intro v vy heval hval
    have hv : v = env x := by simpa [evalPure] using heval.symm
    subst v
    have hvy := hyarv x
    rw [hval] at hvy
    have this : yarvEnv (idxOf x) = vy := Option.some.inj hvy.symm
    simp [toHighExpr, Rails.CrubyYarvSemantics.evalHighExpr, this]
  | add a b iha ihb =>
    intro v vy heval hval
    exact evalHighExpr_intBinOp idxOf yarvEnv env PureExpr.add
      Rails.CrubyYarvSemantics.HighExpr.add
      (fun x y => .int (x + y)) (fun x y => Rails.CrubyYarvSemantics.YarvVal.int (x + y))
      a b iha ihb rfl rfl
      (fun x y hx hy => by
        simp [Rails.CrubyYarvSemantics.evalHighExpr, hx, hy])
      (fun _ _ => rfl) v vy heval hval
  | sub a b iha ihb =>
    intro v vy heval hval
    exact evalHighExpr_intBinOp idxOf yarvEnv env PureExpr.sub
      Rails.CrubyYarvSemantics.HighExpr.sub
      (fun x y => .int (x - y)) (fun x y => Rails.CrubyYarvSemantics.YarvVal.int (x - y))
      a b iha ihb rfl rfl
      (fun x y hx hy => by
        simp [Rails.CrubyYarvSemantics.evalHighExpr, hx, hy])
      (fun _ _ => rfl) v vy heval hval
  | mul a b iha ihb =>
    intro v vy heval hval
    exact evalHighExpr_intBinOp idxOf yarvEnv env PureExpr.mul
      Rails.CrubyYarvSemantics.HighExpr.mul
      (fun x y => .int (x * y)) (fun x y => Rails.CrubyYarvSemantics.YarvVal.int (x * y))
      a b iha ihb rfl rfl
      (fun x y hx hy => by
        simp [Rails.CrubyYarvSemantics.evalHighExpr, hx, hy])
      (fun _ _ => rfl) v vy heval hval
  | lt a b iha ihb =>
    intro v vy heval hval
    exact evalHighExpr_intBinOp idxOf yarvEnv env PureExpr.lt
      Rails.CrubyYarvSemantics.HighExpr.lt
      (fun x y => .bool (decide (x < y)))
      (fun x y => Rails.CrubyYarvSemantics.YarvVal.bool (decide (x < y)))
      a b iha ihb rfl rfl
      (fun x y hx hy => by
        simp [Rails.CrubyYarvSemantics.evalHighExpr, hx, hy])
      (fun _ _ => rfl) v vy heval hval
  | le a b iha ihb =>
    intro v vy heval hval
    exact evalHighExpr_intBinOp idxOf yarvEnv env PureExpr.le
      Rails.CrubyYarvSemantics.HighExpr.le
      (fun x y => .bool (decide (x ≤ y)))
      (fun x y => Rails.CrubyYarvSemantics.YarvVal.bool (decide (x ≤ y)))
      a b iha ihb rfl rfl
      (fun x y hx hy => by
        simp [Rails.CrubyYarvSemantics.evalHighExpr, hx, hy])
      (fun _ _ => rfl) v vy heval hval
  | eq a b iha ihb =>
    intro v vy heval hval
    exact evalHighExpr_intBinOp idxOf yarvEnv env PureExpr.eq
      Rails.CrubyYarvSemantics.HighExpr.eq
      (fun x y => .bool (decide (x = y)))
      (fun x y => Rails.CrubyYarvSemantics.YarvVal.bool (decide (x = y)))
      a b iha ihb rfl rfl
      (fun x y hx hy => by
        simp [Rails.CrubyYarvSemantics.evalHighExpr, hx, hy,
          Rails.CrubyYarvSemantics.yarvVal_int_beq])
      (fun _ _ => rfl) v vy heval hval
  | boolNot a iha =>
    intro v vy heval hval
    simp only [evalPure] at heval
    cases ha : evalPure env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | bool b =>
        simp only [ha, Option.some.injEq] at heval
        subst v
        have hvy : vy = Rails.CrubyYarvSemantics.YarvVal.bool (!b) := by
          simpa [valToYarv] using hval.symm
        subst vy
        cases b with
        | true =>
          have hHighA : Rails.CrubyYarvSemantics.evalHighExpr yarvEnv
              (toHighExpr idxOf a) = some (.bool true) :=
            iha (.bool true) (.bool true) ha rfl
          simp [toHighExpr, Rails.CrubyYarvSemantics.evalHighExpr, hHighA,
            Rails.CrubyYarvSemantics.isTruthy]
        | false =>
          have hHighA : Rails.CrubyYarvSemantics.evalHighExpr yarvEnv
              (toHighExpr idxOf a) = some (.bool false) :=
            iha (.bool false) (.bool false) ha rfl
          simp [toHighExpr, Rails.CrubyYarvSemantics.evalHighExpr, hHighA,
            Rails.CrubyYarvSemantics.isTruthy]
      | _ => simp [ha] at heval

/-- Three-layer soundness bridge: for well-formed pure scalar expressions and
environments whose Core lookups map to the same scalar YARV values, `evalPure`
agrees with the Core evaluator, the compiled Ruby-AST evaluator, and straight-line
YARV execution of `compileHighExpr`. -/
theorem core_to_yarv_scalar_sound
    (prog : CoreToRuby.Prog) (e : PureExpr) (coreEnv : CoreToRuby.Env)
    (idxOf : String → Nat) (yarvEnv : Nat → Rails.CrubyYarvSemantics.YarvVal)
    (stack : List Rails.CrubyYarvSemantics.YarvVal) (fuel : Nat)
    (env : String → CoreToRuby.Val)
    (hcoreEnv : ∀ x, CoreToRuby.lookupEnv coreEnv x = .ok (env x))
    (hyarvEnv : envMatches coreEnv idxOf yarvEnv)
    (hfuel : e.depth + 1 ≤ fuel)
    {v : CoreToRuby.Val} {vy : Rails.CrubyYarvSemantics.YarvVal}
    (heval : evalPure env e = some v)
    (hval : valToYarv v = some vy) :
    evalCore prog fuel coreEnv (toCore e) = .ok v ∧
    evalRuby (compileProg prog) fuel (compileEnv coreEnv) (compileExpr (toCore e)) =
        .ok (compileVal v) ∧
    Rails.CrubyYarvSemantics.execStraight
        (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf e)) stack yarvEnv =
        some (vy :: stack) := by
  have hCore := evalCore_toCore_of_evalPure prog coreEnv env hcoreEnv e fuel v hfuel heval
  have hRuby := compileExpr_sound prog fuel coreEnv (toCore e) v hCore
  have hyarvCompatible : ∀ x, valToYarv (env x) = some (yarvEnv (idxOf x)) := by
    intro x
    exact hyarvEnv x (env x) (hcoreEnv x)
  have hHigh := evalHighExpr_toHighExpr_of_evalPure idxOf yarvEnv env hyarvCompatible e
    v vy heval hval
  have hExec := Rails.CrubyYarvSemantics.compileHighExpr_refines_evalHighExpr
    (toHighExpr idxOf e) yarvEnv stack vy hHigh
  exact ⟨hCore, hRuby, hExec⟩

/-! ## Pure control-flow condition fragment -/

/-- A single two-branch conditional over pure scalar expressions. -/
inductive PureCond where
  | ifElse (cond thenBranch elseBranch : PureExpr)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace PureCond

/-- Well-formedness of a conditional: all three sub-expressions are well formed. -/
def wellFormed : PureCond → Prop
  | .ifElse c t e => c.wellFormed ∧ t.wellFormed ∧ e.wellFormed

end PureCond

/-- Canonical parenthesized Ruby printer for the pure conditional fragment. -/
def printPureCond : PureCond → String
  | .ifElse c t e =>
    "(if " ++ c.printPureExpr ++ " then " ++ t.printPureExpr ++
      " else " ++ e.printPureExpr ++ " end)"

/-- Total parser for the canonical pure conditional syntax. -/
def parsePureCond (input : String) : Option PureCond :=
  let fuel := input.toList.length
  match input.toList with
  | '(' :: 'i' :: 'f' :: ' ' :: rest =>
    match PureParser.parseExprCore fuel rest with
    | none => none
    | some (c, rest1) =>
      match rest1 with
      | ' ' :: 't' :: 'h' :: 'e' :: 'n' :: ' ' :: rest2 =>
        match PureParser.parseExprCore fuel rest2 with
        | none => none
        | some (t, rest3) =>
          match rest3 with
          | ' ' :: 'e' :: 'l' :: 's' :: 'e' :: ' ' :: rest4 =>
            match PureParser.parseExprCore fuel rest4 with
            | none => none
            | some (e, rest5) =>
              match rest5 with
              | ' ' :: 'e' :: 'n' :: 'd' :: ')' :: [] => some (.ifElse c t e)
              | _ => none
          | _ => none
      | _ => none
  | _ => none

theorem printPureCond_roundtrip (pc : PureCond) (hwf : pc.wellFormed) :
    parsePureCond (printPureCond pc) = some pc := by
  cases pc with
  | ifElse c t e =>
    rcases hwf with ⟨hwfc, hwft, hwfe⟩
    let restE : List Char := ' ' :: 'e' :: 'n' :: 'd' :: ')' :: []
    let restT : List Char := ' ' :: 'e' :: 'l' :: 's' :: 'e' :: ' ' ::
      ((printPureExpr e).toList ++ restE)
    let restC : List Char := ' ' :: 't' :: 'h' :: 'e' :: 'n' :: ' ' ::
      ((printPureExpr t).toList ++ restT)
    have hcs : (printPureCond (.ifElse c t e)).toList =
        '(' :: 'i' :: 'f' :: ' ' :: ((printPureExpr c).toList ++ restC) := by
      simp [printPureCond, restC, restT, restE,
        String.toList_append, List.append_assoc]
    have hlenC : c.depth + 1 ≤ (printPureCond (.ifElse c t e)).toList.length := by
      have h1 := printPureExpr_length_ge_depth c hwfc
      have h2 : (printPureExpr c).toList.length ≤
          (printPureCond (.ifElse c t e)).toList.length := by
        rw [hcs]; simp [List.length_append]; omega
      omega
    have hlenT : t.depth + 1 ≤ (printPureCond (.ifElse c t e)).toList.length := by
      have h1 := printPureExpr_length_ge_depth t hwft
      have h2 : (printPureExpr t).toList.length ≤
          (printPureCond (.ifElse c t e)).toList.length := by
        rw [hcs]; simp [restC, restT, restE, List.length_append]; omega
      omega
    have hlenE : e.depth + 1 ≤ (printPureCond (.ifElse c t e)).toList.length := by
      have h1 := printPureExpr_length_ge_depth e hwfe
      have h2 : (printPureExpr e).toList.length ≤
          (printPureCond (.ifElse c t e)).toList.length := by
        rw [hcs]; simp [restC, restT, restE, List.length_append]; omega
      omega
    have hstopC : PureParser.stopAfterAtom restC = true := by
      dsimp [restC]; simp [PureParser.stopAfterAtom]
    have hstopT : PureParser.stopAfterAtom restT = true := by
      dsimp [restT]; simp [PureParser.stopAfterAtom]
    have hstopE : PureParser.stopAfterAtom restE = true := by
      dsimp [restE]; simp [PureParser.stopAfterAtom]
    have hparseC := PureParser.parseExprCore_printPureExpr c hwfc
      (printPureCond (.ifElse c t e)).toList.length restC hlenC hstopC
    have hparseT := PureParser.parseExprCore_printPureExpr t hwft
      (printPureCond (.ifElse c t e)).toList.length restT hlenT hstopT
    have hparseE := PureParser.parseExprCore_printPureExpr e hwfe
      (printPureCond (.ifElse c t e)).toList.length restE hlenE hstopE
    rw [hcs] at hparseC hparseT hparseE
    simp only [parsePureCond, hcs]
    simp only [restC, restT, restE, List.length_cons, List.length_append,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at hparseC hparseT hparseE ⊢
    simp only [hparseC, hparseT, hparseE]

theorem parsePureCond_rejects_malformed : parsePureCond "(if true then 1)" = none := by
  decide

/-! ## Pure let-binding fragment -/

/-- A single let binding over pure scalar expressions. -/
inductive PureLet where
  | letIn (varName : String) (rhs body : PureExpr)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace PureLet

/-- Well-formedness of a let binding: the binder is a valid non-keyword
identifier and both the right-hand side and body are well formed. -/
def wellFormed : PureLet → Prop
  | .letIn varName rhs body =>
    IsPureVarName varName ∧ rhs.wellFormed ∧ body.wellFormed

end PureLet

/-- Canonical parenthesized Ruby printer for the pure let fragment. -/
def printPureLet : PureLet → String
  | .letIn varName rhs body =>
    "(" ++ varName ++ " = " ++ rhs.printPureExpr ++ "; " ++ body.printPureExpr ++ ")"

/-- Total parser for the canonical pure let syntax. -/
def parsePureLet (input : String) : Option PureLet :=
  let fuel := input.toList.length
  match input.toList with
  | '(' :: rest =>
    match PureParser.parseExprCore fuel rest with
    | none => none
    | some (lhs, rest1) =>
      match lhs with
      | .var varName =>
        match rest1 with
        | ' ' :: '=' :: ' ' :: rest2 =>
          match PureParser.parseExprCore fuel rest2 with
          | none => none
          | some (rhs, rest3) =>
            match rest3 with
            | ';' :: ' ' :: rest4 =>
              match PureParser.parseExprCore fuel rest4 with
              | none => none
              | some (body, rest5) =>
                match rest5 with
                | ')' :: [] => some (.letIn varName rhs body)
                | _ => none
            | _ => none
        | _ => none
      | _ => none
  | _ => none

theorem printPureLet_roundtrip (pl : PureLet) (hwf : pl.wellFormed) :
    parsePureLet (printPureLet pl) = some pl := by
  cases pl with
  | letIn varName rhs body =>
    rcases hwf with ⟨hwfName, hwfRhs, hwfBody⟩
    rcases hwfName with ⟨⟨c, cs, hname, hstart, hcont⟩, hne1, hne2⟩
    let restBody : List Char := ')' :: []
    let restRhs : List Char :=
      ';' :: ' ' :: ((printPureExpr body).toList ++ restBody)
    let restName : List Char :=
      ' ' :: '=' :: ' ' :: ((printPureExpr rhs).toList ++ restRhs)
    have hcs : (printPureLet (.letIn varName rhs body)).toList =
        '(' :: (varName.toList ++ restName) := by
      simp [printPureLet, restName, restRhs, restBody,
        String.toList_append, List.append_assoc]
    have hvarList : (printPureExpr (.var varName)).toList = varName.toList := by
      simp [printPureExpr, PureExpr.printPureExpr]
    have hstopName : PureParser.stopAfterAtom restName = true := by
      dsimp [restName]; simp [PureParser.stopAfterAtom]
    have hstopRhs : PureParser.stopAfterAtom restRhs = true := by
      dsimp [restRhs]; simp [PureParser.stopAfterAtom]
    have hstopBody : PureParser.stopAfterAtom restBody = true := by
      dsimp [restBody]; simp [PureParser.stopAfterAtom]
    have hwfName : IsPureVarName varName :=
      ⟨⟨c, cs, hname, hstart, hcont⟩, hne1, hne2⟩
    have hlenName : (PureExpr.var varName).depth + 1 ≤
        (printPureLet (.letIn varName rhs body)).toList.length := by
      rw [hcs]
      simp [PureExpr.depth, List.length_append]
    have hlenRhs : rhs.depth + 1 ≤
        (printPureLet (.letIn varName rhs body)).toList.length := by
      have h1 := printPureExpr_length_ge_depth rhs hwfRhs
      have h2 : (printPureExpr rhs).toList.length ≤
          (printPureLet (.letIn varName rhs body)).toList.length := by
        rw [hcs]
        simp [restName, restRhs, restBody, List.length_append]
        omega
      omega
    have hlenBody : body.depth + 1 ≤
        (printPureLet (.letIn varName rhs body)).toList.length := by
      have h1 := printPureExpr_length_ge_depth body hwfBody
      have h2 : (printPureExpr body).toList.length ≤
          (printPureLet (.letIn varName rhs body)).toList.length := by
        rw [hcs]
        simp [restName, restRhs, restBody, List.length_append]
        omega
      omega
    have hparseName := PureParser.parseExprCore_printPureExpr (.var varName) hwfName
      (printPureLet (.letIn varName rhs body)).toList.length restName hlenName hstopName
    rw [hvarList] at hparseName
    have hparseRhs := PureParser.parseExprCore_printPureExpr rhs hwfRhs
      (printPureLet (.letIn varName rhs body)).toList.length restRhs hlenRhs hstopRhs
    have hparseBody := PureParser.parseExprCore_printPureExpr body hwfBody
      (printPureLet (.letIn varName rhs body)).toList.length restBody hlenBody hstopBody
    simp only [parsePureLet, hcs]
    simp only [hcs, restName, restRhs, restBody, List.length_cons, List.length_append,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at hparseName hparseRhs hparseBody ⊢
    simp only [hparseName, hparseRhs, hparseBody]

theorem parsePureLet_rejects_malformed : parsePureLet "(x = 1)" = none := by
  decide

def toCoreLet : PureLet → CoreToRuby.Expr
  | .letIn x rhs body => .letE x (toCore rhs) (toCore body)

/-- Compile a let binding to straight-line YARV: evaluate `rhs`, store it in
`slot`, evaluate `body`, and return the body's value. -/
def compileHighLet (slot : Nat)
    (rhs body : Rails.CrubyYarvSemantics.HighExpr) :
    List Rails.CrubyYarvSemantics.YarvInstr :=
  Rails.CrubyYarvSemantics.compileHighExpr rhs ++ [.setlocal slot] ++
    Rails.CrubyYarvSemantics.compileHighExpr body ++ [.leave]

/-- Three-layer soundness bridge for pure let bindings: Core `letE` evaluation,
compiled Ruby-AST evaluation, and compiled YARV `setlocal` execution all agree
on the body value. -/
theorem core_to_yarv_let_sound
    (prog : CoreToRuby.Prog) (varName : String) (rhs body : PureExpr)
    (coreEnv : CoreToRuby.Env) (idxOf : String → Nat)
    (yarvEnv : Nat → Rails.CrubyYarvSemantics.YarvVal)
    (fuel yarvFuel : Nat) (env : String → CoreToRuby.Val)
    (hcoreEnv : ∀ x, CoreToRuby.lookupEnv coreEnv x = .ok (env x))
    (hyarvEnv : envMatches coreEnv idxOf yarvEnv)
    (hidx : ∀ x y, idxOf x = idxOf y → x = y)
    (hfuelCore : max rhs.depth body.depth + 2 ≤ fuel)
    (hfuelYarv :
      (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf rhs)).length + 1 +
        (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf body)).length + 2 ≤
        yarvFuel)
    {rhsVal : CoreToRuby.Val} {rhsYarv : Rails.CrubyYarvSemantics.YarvVal}
    {bodyVal : CoreToRuby.Val} {bodyYarv : Rails.CrubyYarvSemantics.YarvVal}
    (hrhs : evalPure env rhs = some rhsVal)
    (hvalRhs : valToYarv rhsVal = some rhsYarv)
    (hbody : evalPure (fun k => if k == varName then rhsVal else env k) body = some bodyVal)
    (hvalBody : valToYarv bodyVal = some bodyYarv) :
    evalCore prog fuel coreEnv (toCoreLet (.letIn varName rhs body)) = .ok bodyVal ∧
    evalRuby (compileProg prog) fuel (compileEnv coreEnv)
        (compileExpr (toCoreLet (.letIn varName rhs body))) = .ok (compileVal bodyVal) ∧
    Rails.CrubyYarvSemantics.evalYarv yarvFuel
        (compileHighLet (idxOf varName) (toHighExpr idxOf rhs) (toHighExpr idxOf body))
        yarvEnv = .returned bodyYarv := by
  have hcoreEnv' : ∀ x, CoreToRuby.lookupEnv
      ((varName, rhsVal) :: coreEnv) x =
      .ok (if x == varName then rhsVal else env x) := by
    intro x
    by_cases hx : varName = x
    · subst hx
      simp [CoreToRuby.lookupEnv]
    · have h1 : (varName == x) = false := by
        cases hb : (varName == x)
        · rfl
        · exact absurd (beq_iff_eq.mp hb) hx
      have h2 : (x == varName) = false := by
        cases hb : (x == varName)
        · rfl
        · exact absurd (beq_iff_eq.mp hb).symm hx
      simp [CoreToRuby.lookupEnv, h1, h2, hcoreEnv x]
  have hyarvCompatible : ∀ x, valToYarv (env x) = some (yarvEnv (idxOf x)) := by
    intro x
    exact hyarvEnv x (env x) (hcoreEnv x)
  cases fuel with
  | zero => simp at hfuelCore
  | succ fuel' =>
    have hmaxR : rhs.depth ≤ max rhs.depth body.depth := Nat.le_max_left _ _
    have hmaxB : body.depth ≤ max rhs.depth body.depth := Nat.le_max_right _ _
    have hdR : rhs.depth + 1 ≤ fuel' := by omega
    have hdB : body.depth + 1 ≤ fuel' := by omega
    have hCoreRhs := evalCore_toCore_of_evalPure prog coreEnv env hcoreEnv rhs fuel'
      rhsVal hdR hrhs
    have hCoreBody := evalCore_toCore_of_evalPure prog ((varName, rhsVal) :: coreEnv)
      (fun k => if k == varName then rhsVal else env k) hcoreEnv' body fuel' bodyVal hdB hbody
    have hCore : evalCore prog (fuel' + 1) coreEnv
        (toCoreLet (.letIn varName rhs body)) = .ok bodyVal := by
      simp only [toCoreLet, evalCore, Semantics.eval, bind, Except.bind, hCoreRhs]
      simpa [evalCore, coreSemantics] using hCoreBody
    have hRuby : evalRuby (compileProg prog) (fuel' + 1) (compileEnv coreEnv)
        (compileExpr (toCoreLet (.letIn varName rhs body))) = .ok (compileVal bodyVal) :=
      compileExpr_sound prog (fuel' + 1) coreEnv
        (toCoreLet (.letIn varName rhs body)) bodyVal hCore
    let slot := idxOf varName
    let updatedEnv : Nat → Rails.CrubyYarvSemantics.YarvVal :=
      Rails.CrubyYarvSemantics.updateLocal yarvEnv slot rhsYarv
    have hyarvBody : ∀ x,
        valToYarv (if x == varName then rhsVal else env x) =
          some (updatedEnv (idxOf x)) := by
      intro x
      by_cases hx : x = varName
      · subst hx
        simp [updatedEnv, slot, Rails.CrubyYarvSemantics.updateLocal, hvalRhs]
      · have hxbeq : (x == varName) = false := by
          cases hb : (x == varName)
          · rfl
          · exact absurd (beq_iff_eq.mp hb) hx
        have hneqIdx : (idxOf x == idxOf varName) = false := by
          cases hb : (idxOf x == idxOf varName)
          · rfl
          · have heq : idxOf x = idxOf varName := beq_iff_eq.mp hb
            exact absurd (hidx x varName heq) hx
        simp [updatedEnv, slot, Rails.CrubyYarvSemantics.updateLocal,
          hxbeq, hneqIdx, hyarvCompatible x]
    have hHighRhs : Rails.CrubyYarvSemantics.evalHighExpr yarvEnv
        (toHighExpr idxOf rhs) = some rhsYarv :=
      evalHighExpr_toHighExpr_of_evalPure idxOf yarvEnv env hyarvCompatible rhs
        rhsVal rhsYarv hrhs hvalRhs
    have hHighBody : Rails.CrubyYarvSemantics.evalHighExpr updatedEnv
        (toHighExpr idxOf body) = some bodyYarv :=
      evalHighExpr_toHighExpr_of_evalPure idxOf updatedEnv
        (fun k => if k == varName then rhsVal else env k) hyarvBody body
        bodyVal bodyYarv hbody hvalBody
    let hr := toHighExpr idxOf rhs
    let hb := toHighExpr idxOf body
    let cr := Rails.CrubyYarvSemantics.compileHighExpr hr
    let cb := Rails.CrubyYarvSemantics.compileHighExpr hb
    refine ⟨hCore, hRuby, ?_⟩
    change Rails.CrubyYarvSemantics.evalYarv yarvFuel
      (cr ++ [.setlocal slot] ++ cb ++ [.leave]) yarvEnv = .returned bodyYarv
    have hfuelBounds : cr.length + 1 + cb.length + 2 ≤ yarvFuel := hfuelYarv
    have hcrStraight : ∀ i ∈ cr,
        Rails.CrubyYarvSemantics.instrIsStraight i = true := by
      change ∀ i ∈ Rails.CrubyYarvSemantics.compileHighExpr hr,
        Rails.CrubyYarvSemantics.instrIsStraight i = true
      exact Rails.CrubyYarvSemantics.compileHighExpr_all_straight hr
    have hcbStraight : ∀ i ∈ cb,
        Rails.CrubyYarvSemantics.instrIsStraight i = true := by
      change ∀ i ∈ Rails.CrubyYarvSemantics.compileHighExpr hb,
        Rails.CrubyYarvSemantics.instrIsStraight i = true
      exact Rails.CrubyYarvSemantics.compileHighExpr_all_straight hb
    have hcrExec : Rails.CrubyYarvSemantics.execStraight cr [] yarvEnv =
        some [rhsYarv] := by
      change Rails.CrubyYarvSemantics.execStraight
        (Rails.CrubyYarvSemantics.compileHighExpr hr) [] yarvEnv = some [rhsYarv]
      simpa using Rails.CrubyYarvSemantics.compileHighExpr_refines_evalHighExpr
        hr yarvEnv [] rhsYarv hHighRhs
    have hcbExec : Rails.CrubyYarvSemantics.execStraight cb [] updatedEnv =
        some [bodyYarv] := by
      change Rails.CrubyYarvSemantics.execStraight
        (Rails.CrubyYarvSemantics.compileHighExpr hb) [] updatedEnv = some [bodyYarv]
      simpa using Rails.CrubyYarvSemantics.compileHighExpr_refines_evalHighExpr
        hb updatedEnv [] bodyYarv hHighBody
    obtain ⟨extra, hextra⟩ : ∃ n, yarvFuel = cr.length + n :=
      ⟨yarvFuel - cr.length, by omega⟩
    rw [hextra]
    let suf := [.setlocal slot] ++ cb ++ [.leave]
    have hprog0 : cr ++ [.setlocal slot] ++ cb ++ [.leave] = ([] ++ cr) ++ suf := by
      simp [suf, List.append_assoc]
    rw [hprog0]
    have hl := Rails.CrubyYarvSemantics.evalYarvLoop_append_straight
      [] cr suf [] [rhsYarv] yarvEnv extra hcrStraight hcrExec
    simp only [List.length_nil, List.nil_append, Nat.zero_add] at hl
    change Rails.CrubyYarvSemantics.evalYarvLoop (cr.length + extra)
      (cr ++ suf) 0 [] yarvEnv = .returned bodyYarv
    rw [hl]
    have hextraPos : 0 < extra := by omega
    have hgetSet : (cr ++ suf)[cr.length]? = some (.setlocal slot) := by
      rw [Rails.CrubyYarvSemantics.getElem?_append_length]
      simp [suf]
    have hstepSet : Rails.CrubyYarvSemantics.evalYarvStep (.setlocal slot) cr.length
        [rhsYarv] yarvEnv = .inr (cr.length + 1, [], updatedEnv) := by
      simp [Rails.CrubyYarvSemantics.evalYarvStep, updatedEnv, slot]
    have hset := Rails.CrubyYarvSemantics.evalYarvLoop_step_inr extra (cr ++ suf)
      cr.length (cr.length + 1) [rhsYarv] [] yarvEnv updatedEnv (.setlocal slot)
      hextraPos hgetSet hstepSet
    rw [hset]
    let preB := cr ++ [.setlocal slot]
    have hprog2 : cr ++ suf = preB ++ cb ++ [.leave] := by
      simp [suf, preB, List.append_assoc]
    have hpcB : cr.length + 1 = preB.length := by simp [preB]
    rw [hprog2, hpcB]
    let extra2 := extra - 1 - cb.length
    have hextra2 : extra - 1 = cb.length + extra2 := by omega
    rw [hextra2]
    rw [Rails.CrubyYarvSemantics.evalYarvLoop_append_straight preB cb [.leave]
      [] [bodyYarv] updatedEnv extra2 hcbStraight hcbExec]
    have hextra2Pos : 0 < extra2 := by omega
    let leavePc := preB.length + cb.length
    have hgetLeave : (preB ++ cb ++ [.leave])[leavePc]? = some .leave := by
      have hidx : leavePc = (preB ++ cb).length := by simp [leavePc]
      rw [hidx, Rails.CrubyYarvSemantics.getElem?_append_length]
      simp
    have hstepLeave : Rails.CrubyYarvSemantics.evalYarvStep .leave leavePc
        [bodyYarv] updatedEnv = .inl (.returned bodyYarv) := rfl
    exact Rails.CrubyYarvSemantics.evalYarvLoop_step_inl extra2
      (preB ++ cb ++ [.leave]) leavePc [bodyYarv] updatedEnv .leave
      (.returned bodyYarv) hextra2Pos hgetLeave hstepLeave

def toCoreCond : PureCond → CoreToRuby.Expr
  | .ifElse c t e =>
    .cases (toCore c) [⟨"Bool.true", [], toCore t⟩, ⟨"Bool.false", [], toCore e⟩] none

/-- Shape-only size of the compiled high-level YARV expression; it is independent
of the variable index assignment. -/
def pureHighLen : PureExpr → Nat
  | .litInt _ => 1
  | .litBool _ => 1
  | .var _ => 1
  | .add a b => pureHighLen a + pureHighLen b + 1
  | .sub a b => pureHighLen a + pureHighLen b + 1
  | .mul a b => pureHighLen a + pureHighLen b + 1
  | .lt a b => pureHighLen a + pureHighLen b + 1
  | .le a b => pureHighLen a + pureHighLen b + 1
  | .eq a b => pureHighLen a + pureHighLen b + 1
  | .boolNot a => pureHighLen a + 1

theorem compileHighExpr_toHighExpr_length (idxOf : String → Nat) (e : PureExpr) :
    (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf e)).length =
      pureHighLen e := by
  induction e with
  | litInt n => rfl
  | litBool b => rfl
  | var x => rfl
  | boolNot a iha =>
    simp [toHighExpr, pureHighLen, Rails.CrubyYarvSemantics.compileHighExpr, iha]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb
  | lt a b iha ihb | le a b iha ihb | eq a b iha ihb =>
    simp [toHighExpr, pureHighLen, Rails.CrubyYarvSemantics.compileHighExpr,
      List.length_append, Nat.add_assoc, iha, ihb]

/-- Three-layer soundness bridge for pure conditionals: Core `cases` evaluation,
compiled Ruby-AST evaluation, and compiled YARV conditional execution all return
the same selected branch value. -/
theorem core_to_yarv_cond_sound
    (prog : CoreToRuby.Prog) (c t e : PureExpr) (coreEnv : CoreToRuby.Env)
    (idxOf : String → Nat) (yarvEnv : Nat → Rails.CrubyYarvSemantics.YarvVal)
    (fuel : Nat) (env : String → CoreToRuby.Val)
    (hcoreEnv : ∀ x, CoreToRuby.lookupEnv coreEnv x = .ok (env x))
    (hyarvEnv : envMatches coreEnv idxOf yarvEnv)
    (hfuelCore : max c.depth (max t.depth e.depth) + 2 ≤ fuel)
    (hfuelYarv : pureHighLen c + 1 +
      max (pureHighLen t) (pureHighLen e) + 2 ≤ fuel)
    {b : Bool} {v : CoreToRuby.Val} {vy : Rails.CrubyYarvSemantics.YarvVal}
    (hcond : evalPure env c = some (.bool b))
    (hbranch : evalPure env (if b then t else e) = some v)
    (hval : valToYarv v = some vy) :
    evalCore prog fuel coreEnv (toCoreCond (.ifElse c t e)) = .ok v ∧
    evalRuby (compileProg prog) fuel (compileEnv coreEnv)
        (compileExpr (toCoreCond (.ifElse c t e))) = .ok (compileVal v) ∧
    Rails.CrubyYarvSemantics.evalYarv fuel
        (Rails.CrubyYarvSemantics.compileHighIte (toHighExpr idxOf c)
          (toHighExpr idxOf t) (toHighExpr idxOf e)) yarvEnv = .returned vy := by
  have hyarvCompatible : ∀ x, valToYarv (env x) = some (yarvEnv (idxOf x)) := by
    intro x
    exact hyarvEnv x (env x) (hcoreEnv x)
  cases fuel with
  | zero => simp at hfuelCore
  | succ fuel' =>
    have hcDepth : c.depth + 1 ≤ fuel' := by
      have hmax : c.depth ≤ max c.depth (max t.depth e.depth) := Nat.le_max_left _ _
      omega
    have htDepth : t.depth + 1 ≤ fuel' := by
      have hmaxInner : t.depth ≤ max t.depth e.depth := Nat.le_max_left _ _
      have hmax : max t.depth e.depth ≤ max c.depth (max t.depth e.depth) :=
        Nat.le_max_right _ _
      omega
    have heDepth : e.depth + 1 ≤ fuel' := by
      have hmaxInner : e.depth ≤ max t.depth e.depth := Nat.le_max_right _ _
      have hmax : max t.depth e.depth ≤ max c.depth (max t.depth e.depth) :=
        Nat.le_max_right _ _
      omega
    have hCoreC : evalCore prog fuel' coreEnv (toCore c) = .ok (.bool b) :=
      evalCore_toCore_of_evalPure prog coreEnv env hcoreEnv c fuel' (.bool b) hcDepth hcond
    have hHighC : Rails.CrubyYarvSemantics.evalHighExpr yarvEnv
        (toHighExpr idxOf c) = some (.bool b) :=
      evalHighExpr_toHighExpr_of_evalPure idxOf yarvEnv env hyarvCompatible c
        (.bool b) (.bool b) hcond rfl
    have hlenC : (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf c)).length =
        pureHighLen c := compileHighExpr_toHighExpr_length idxOf c
    have hlenT : (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf t)).length =
        pureHighLen t := compileHighExpr_toHighExpr_length idxOf t
    have hlenE : (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf e)).length =
        pureHighLen e := compileHighExpr_toHighExpr_length idxOf e
    cases b with
    | true =>
      have hbT : evalPure env t = some v := hbranch
      have hCoreT : evalCore prog fuel' coreEnv (toCore t) = .ok v :=
        evalCore_toCore_of_evalPure prog coreEnv env hcoreEnv t fuel' v htDepth hbT
      have hCore : evalCore prog (fuel' + 1) coreEnv
          (toCoreCond (.ifElse c t e)) = .ok v := by
        simp only [toCoreCond, evalCore, Semantics.eval, Semantics.evalCases,
          bind, Except.bind, hCoreC]
        simpa [coreSemantics, Val.view, ValueView.ctorFields?, bindMany, evalCore,
          Semantics.eval] using hCoreT
      have hRuby := compileExpr_sound prog (fuel' + 1) coreEnv
        (toCoreCond (.ifElse c t e)) v hCore
      have hHighT : Rails.CrubyYarvSemantics.evalHighExpr yarvEnv
          (toHighExpr idxOf t) = some vy :=
        evalHighExpr_toHighExpr_of_evalPure idxOf yarvEnv env hyarvCompatible t v vy hbT hval
      have hfuelTrue :
          (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf c)).length + 1 +
            (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf t)).length + 2 ≤
              fuel' + 1 := by
        rw [hlenC, hlenT]
        have hmax : pureHighLen t ≤ max (pureHighLen t) (pureHighLen e) :=
          Nat.le_max_left _ _
        omega
      have hyarv := Rails.CrubyYarvSemantics.compileHighIte_refines_evalHighExpr_true
        (toHighExpr idxOf c) (toHighExpr idxOf t) (toHighExpr idxOf e)
        yarvEnv (.bool true) vy (fuel' + 1) hHighC rfl hHighT hfuelTrue
      exact ⟨hCore, hRuby, hyarv⟩
    | false =>
      have hbE : evalPure env e = some v := hbranch
      have hCoreE : evalCore prog fuel' coreEnv (toCore e) = .ok v :=
        evalCore_toCore_of_evalPure prog coreEnv env hcoreEnv e fuel' v heDepth hbE
      have hCore : evalCore prog (fuel' + 1) coreEnv
          (toCoreCond (.ifElse c t e)) = .ok v := by
        simp only [toCoreCond, evalCore, Semantics.eval, Semantics.evalCases,
          bind, Except.bind, hCoreC]
        simpa [coreSemantics, Val.view, ValueView.ctorFields?, bindMany, evalCore,
          Semantics.eval] using hCoreE
      have hRuby := compileExpr_sound prog (fuel' + 1) coreEnv
        (toCoreCond (.ifElse c t e)) v hCore
      have hHighE : Rails.CrubyYarvSemantics.evalHighExpr yarvEnv
          (toHighExpr idxOf e) = some vy :=
        evalHighExpr_toHighExpr_of_evalPure idxOf yarvEnv env hyarvCompatible e v vy hbE hval
      have hfuelFalse :
          (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf c)).length + 1 +
            (Rails.CrubyYarvSemantics.compileHighExpr (toHighExpr idxOf e)).length + 1 ≤
              fuel' + 1 := by
        rw [hlenC, hlenE]
        have hmax : pureHighLen e ≤ max (pureHighLen t) (pureHighLen e) :=
          Nat.le_max_right _ _
        omega
      have hyarv := Rails.CrubyYarvSemantics.compileHighIte_refines_evalHighExpr_false
        (toHighExpr idxOf c) (toHighExpr idxOf t) (toHighExpr idxOf e)
        yarvEnv (.bool false) vy (fuel' + 1) hHighC rfl hHighE hfuelFalse
      exact ⟨hCore, hRuby, hyarv⟩

/-! ## Concrete agreement checks with `LeanRuby.Emit.printExpr` -/

/-- Empty printer context for closed scalar expressions. -/
def scalarPrintCtx : LeanRuby.Emit.PrintCtx :=
  { adts := []
    adtConsts := {}
    ctorConsts := {}
    adtGuards := {}
    methodNames := {}
    locals := {}
    usedLocals := {}
    ownedAccs := {} }

/-- Printer context binding lower-case `x` to itself. -/
def scalarPrintCtxWithX : LeanRuby.Emit.PrintCtx :=
  { scalarPrintCtx with
    locals := ({} : Std.HashMap String String).insert "x" "x" }

/-- `printPureExpr` prints the canonical literal, variable and binary forms. -/
example : printPureExpr (.litInt 42) = "42" := rfl
example : printPureExpr (.var "x") = "x" := rfl
example : printPureExpr (.add (.litInt 2) (.litInt 3)) = "(2 + 3)" := rfl

-- Concrete runtime agreement checks with `LeanRuby.Emit.printExpr` on a literal,
-- a variable and a binary expression. `LeanRuby.Emit.printExpr` is a `partial`
-- (compiled/opaque) definition, so these are evaluated by `#guard` rather than
-- kernel definitional equality.
#guard printPureExpr (.litInt 42) ==
  LeanRuby.Emit.printExpr scalarPrintCtx (.lit (.int 42))
#guard printPureExpr (.var "x") ==
  LeanRuby.Emit.printExpr scalarPrintCtxWithX (.var "x")
#guard printPureExpr (.add (.litInt 2) (.litInt 3)) ==
  LeanRuby.Emit.printExpr scalarPrintCtx (.prim .add [.lit (.int 2), .lit (.int 3)]) true

/-- `printPureCond` prints the canonical conditional form. -/
example : printPureCond (.ifElse (.lt (.var "x") (.litInt 5))
    (.add (.var "x") (.litInt 1)) (.mul (.var "x") (.litInt 2))) =
  "(if (x < 5) then (x + 1) else (x * 2) end)" := rfl

#guard printPureExpr (.boolNot (.litBool true)) ==
  LeanRuby.Emit.printExpr scalarPrintCtx (.prim .boolNot [.lit (.bool true)]) true
#guard printPureExpr (.boolNot (.lt (.litInt 1) (.litInt 2))) == "(!(1 < 2))"

#print axioms printPureExpr_roundtrip
#print axioms parsePureExpr_rejects_empty
#print axioms parsePureExpr_rejects_malformed
#print axioms printPureCond_roundtrip
#print axioms parsePureCond_rejects_malformed
#print axioms core_to_yarv_cond_sound
#print axioms core_to_yarv_scalar_sound
#print axioms printPureLet_roundtrip
#print axioms parsePureLet_rejects_malformed
#print axioms core_to_yarv_let_sound

end LeanRuby.Emit
