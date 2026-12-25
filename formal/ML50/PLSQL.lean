import ML50.ExtendedIR

namespace ML50.ExtendedIR.PLSQL

inductive Status where
  | approved | denied | overflow
  deriving DecidableEq, Repr

structure State where
  caller : Int
  staged : Option Int
  deriving DecidableEq, Repr

def normalize : Option String → Option String
  | some "" => none
  | s => s

def cents (m : Int) : Int :=
  if m < 0 then -((-m + 5) / 10) else (m + 5) / 10

def approve (caller : Int) (actor : Option String) (mills : Option Int) : Status × State :=
  let saved : State := ⟨caller, none⟩
  let inserted := { saved with staged := some 0 }
  match normalize actor, mills with
  | some _, some n =>
    let c := cents n
    if c < -99999 ∨ c > 99999 then (.overflow, saved)
    else if c ≤ 0 ∨ c > 50000 then (.denied, saved)
    else (.approved, { inserted with staged := some c })
  | _, _ => (.denied, saved)

theorem empty_is_null (caller : Int) (m : Option Int) :
    approve caller (some "") m = approve caller none m := rfl

theorem null_before_conversion (caller n : Int) :
    approve caller none (some n) = (.denied, ⟨caller,none⟩) := rfl

theorem rounding_bound (n : Int) : -5 ≤ 10 * cents n - n ∧ 10 * cents n - n ≤ 5 := by
  unfold cents
  split <;> omega

theorem ties_away (n : Int) (h : n ≥ 0) :
    cents (10*n+5) = n+1 ∧ cents (-(10*n+5)) = -(n+1) := by
  unfold cents
  constructor <;> split <;> omega

theorem number_overflow (n : Int) :
    (cents n < -99999 ∨ cents n > 99999) ↔ n ≤ -999995 ∨ n ≥ 999995 := by
  unfold cents
  by_cases h : n < 0 <;> simp [h] <;> omega

theorem caller_preserved (c : Int) (a : Option String) (m : Option Int) :
    (approve c a m).2.caller = c := by
  unfold approve
  split <;> simp
  split <;> first | rfl | (split <;> rfl)

theorem rollback (c : Int) (a : Option String) (m : Option Int)
    (h : (approve c a m).1 ≠ .approved) :
    (approve c a m).2 = ⟨c,none⟩ := by
  unfold approve at *
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem approved_range (caller n : Int) :
    (approve caller (some "A") (some n)).1 = .approved ↔ 5 ≤ n ∧ n ≤ 500004 := by
  by_cases h : n < 0 <;> simp [approve, normalize, cents, h] <;>
    split <;> first | (simp; omega) | (split <;> simp <;> omega)

def emit (cap : Nat) (_ : cap = 500) : String :=
  "procedure approve(p_actor varchar2, p_mills number, p_status out varchar2) is\n" ++
  "  v_amount number(5,2);\n" ++
  "  denied exception;\n" ++
  "begin\n" ++
  "  savepoint before_approval;\n" ++
  "  insert into ora$ptt_ml50_approval values (1, 0);\n" ++
  "  if p_actor is null or p_mills is null then\n" ++
  "    raise denied;\n" ++
  "  end if;\n" ++
  "  v_amount := round(p_mills / 1000, 2);\n" ++
  "  if v_amount > " ++ toString cap ++ " or v_amount <= 0 then\n" ++
  "    raise denied;\n" ++
  "  end if;\n" ++
  "  update ora$ptt_ml50_approval set cents = v_amount * 100 where id = 1;\n" ++
  "  p_status := 'approved';\n" ++
  "exception\n" ++
  "  when denied then\n" ++
  "    rollback to before_approval;\n" ++
  "    p_status := 'denied';\n" ++
  "  when value_error then\n" ++
  "    rollback to before_approval;\n" ++
  "    p_status := 'overflow';\n" ++
  "end approve;\n"

end ML50.ExtendedIR.PLSQL
