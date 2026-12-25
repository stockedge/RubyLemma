import ML50.ExtendedIR

namespace ML50.ExtendedIR.VHDL

inductive Logic where
  | u | x | zero | one | z | w | l | h | dash
  deriving DecidableEq, Repr

def x01 : Logic → Option Bool
  | .zero | .l => some false
  | .one | .h => some true
  | _ => none

def rising (a b : Logic) : Bool :=
  x01 a == some false && x01 b == some true

theorem edgeCases (a b : Logic) :
    rising a b = true ↔ (a = .zero ∨ a = .l) ∧ (b = .one ∨ b = .h) := by
  cases a <;> cases b <;> decide

structure Input where
  before : Logic
  after : Logic
  reset : Logic
  enable : Logic

structure Trace where
  oldSignal : Nat
  localVar : Nat
  nextDelta : Nat
  deriving Repr, DecidableEq

def execute (q : Nat) (i : Input) : Trace :=
  let v := if rising i.before i.after then
      if i.reset == .one then 0 else
      if i.enable == .one then (q + 1) % 8 else q
    else q
  ⟨q,v,v⟩

def spec (q : Nat) (i : Input) : Nat :=
  if (i.before = .zero ∨ i.before = .l) ∧ (i.after = .one ∨ i.after = .h) then
    if i.reset = .one then 0 else
    if i.enable = .one then (if q = 7 then 0 else q + 1) else q
  else q

theorem refines (q : Nat) (i : Input) (h : q < 8) :
    execute q i = ⟨q,spec q i,spec q i⟩ := by
  have step : (q+1)%8 = if q = 7 then 0 else q+1 := by split <;> omega
  simp [execute, spec, edgeCases, step]

theorem invariant (q : Nat) (i : Input) (h : q < 8) :
    (execute q i).nextDelta < 8 := by
  simp only [execute]
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

def scan (q : Nat) : List Input → Nat
  | [] => q
  | i :: rest => scan (execute q i).nextDelta rest

theorem safe (q : Nat) (xs : List Input) (h : q < 8) : scan q xs < 8 := by
  induction xs generalizing q with
  | nil => exact h
  | cons i rest ih => exact ih _ (invariant q i h)

theorem wrap :
    execute 7 ⟨.l,.h,.zero,.one⟩ = ⟨7,0,0⟩ := rfl

theorem weakEnable :
    execute 3 ⟨.zero,.one,.zero,.h⟩ = ⟨3,3,3⟩ := rfl

def emitUpdate : String := String.intercalate "\n" [
  "              if rising_edge(clk) then",
  "                if resets(r) = '1' then",
  "                  v := (others => '0');",
  "                elsif en = '1' then",
  "                  if q = 7 then",
  "                    v := (others => '0');",
  "                  else",
  "                    v := q + 1;",
  "                  end if;",
  "                end if;",
  "              end if;"]

end ML50.ExtendedIR.VHDL
