import ML50.ExtendedIR

namespace ML50.ExtendedIR.SAS

def limit : Int := 9007199254740992

inductive Amount where
  | missing (index : Fin 28)
  | numeric (value : Int)
  deriving DecidableEq, Repr

structure PDV where
  balance : Int
  absent : Nat
  deriving DecidableEq, Repr

def initial : PDV := ⟨0,0⟩

def rank : Amount → Nat
  | .missing i => i.val
  | .numeric _ => 28

-- Binary64 ties at the first integer past either end of the exact range.
def addExactOrTie (x y : Int) : Option Int :=
  if -limit ≤ y ∧ y ≤ limit ∧ -limit-1 ≤ x+y ∧ x+y ≤ limit+1 then
    some (max (-limit) (min limit (x+y)))
  else none

def advance (before : PDV) (first : Bool) (a : Amount) : Option PDV :=
  let state := if first then initial else before
  match a with
  | .missing _ => some ⟨state.balance, state.absent + 1⟩
  | .numeric n => (addExactOrTie state.balance n).map fun t => ⟨t,state.absent⟩

theorem all_missing_first (i : Fin 28) (n : Int) : rank (.missing i) < rank (.numeric n) :=
  i.isLt

theorem missing_order (i j : Fin 28) :
    rank (.missing i) < rank (.missing j) ↔ i < j := Iff.rfl

theorem group_reset (s t : PDV) (a : Amount) :
    advance s true a = advance t true a := by simp [advance]

theorem retain_missing (s : PDV) (i : Fin 28) :
    advance s false (.missing i) = some ⟨s.balance, s.absent + 1⟩ := rfl

theorem retain_numeric (s : PDV) (n : Int) (hn : -limit ≤ n ∧ n ≤ limit)
    (h : -limit ≤ s.balance + n ∧ s.balance + n ≤ limit) :
    advance s false (.numeric n) = some ⟨s.balance + n, s.absent⟩ := by
  have h1 : -limit-1 ≤ s.balance+n := by omega
  have h2 : s.balance+n ≤ limit+1 := by omega
  simp [advance, addExactOrTie, hn, h1, h2]
  omega

theorem ties :
    addExactOrTie limit 1 = some limit ∧ addExactOrTie (-limit) (-1) = some (-limit) := by
  decide

theorem unsupported (x y : Int) (h : x+y > limit+1 ∨ x+y < -limit-1) :
    addExactOrTie x y = none := by
  simp [addExactOrTie]
  omega

def boundary (current : Nat) (neighbor : Option Nat) : Bool :=
  neighbor != some current

theorem singleton (g : Nat) : boundary g none = true := rfl

theorem within_group (g : Nat) : boundary g (some g) = false := by
  simp [boundary]

def step (s : PDV) (prev : Option Nat) (g : Nat) (a : Amount) : Option PDV :=
  if prev.any (fun prior => prior > g) then none else advance s (boundary g prev) a

theorem unsorted_rejected (s : PDV) (i j : Nat) (a : Amount) (h : i > j) :
    step s (some i) j a = none := by
  simp [step, h]

def emit (count : Nat) (_ : count = 28) : String :=
  "data work.sales;\n" ++
  "  infile \"input.txt\" truncover;\n" ++
  "  input grp amount :best32.;\n" ++
  "run;\n" ++
  "data _null_;\n" ++
  "  set work.sales;\n" ++
  "  by grp;\n" ++
  "  retain balance absent 0;\n" ++
  "  array codes[" ++ toString count ++ "] _temporary_ (._ . .A .B .C .D .E .F .G .H .I .J .K .L .M .N .O .P .Q .R .S .T .U .V .W .X .Y .Z);\n" ++
  "  file \"output.txt\";\n" ++
  "  if first.grp then do;\n" ++
  "    balance = 0;\n" ++
  "    absent = 0;\n" ++
  "  end;\n" ++
  "  rank = 0;\n" ++
  "  do i = 1 to " ++ toString count ++ ";\n" ++
  "    if amount > codes[i] then rank = rank + 1;\n" ++
  "  end;\n" ++
  "  if missing(amount) then absent = absent + 1;\n" ++
  "  else balance = amount + balance;\n" ++
  "  begin_flag = first.grp;\n" ++
  "  end_flag = last.grp;\n" ++
  "  put grp 8. rank 4. balance 24. absent 8. begin_flag 2. end_flag 2.;\n" ++
  "run;\n"

end ML50.ExtendedIR.SAS
