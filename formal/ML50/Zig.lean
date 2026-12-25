import ML50.ExtendedIR

namespace ML50.ExtendedIR.Zig

inductive Failure where
  | missing | overflow | limit
  deriving DecidableEq, Repr

abbrev Byte := Fin 256
abbrev Cell := Option Byte
abbrev Result := Except Failure Cell × Cell

def checked (limit : Byte) (cell delta : Cell) : Result :=
  match cell, delta with
  | none, _ => (.error .missing, none)
  | some p, none => (.ok none, some p)
  | some p, some d =>
    let raw := p.val + d.val
    let low : Byte := ⟨raw % 256, by omega⟩
    if raw / 256 ≠ 0 then (.error .overflow, some p)
    else if low > limit then (.error .limit, some p)
    else (.ok (some low), some low)

def specification (limit : Byte) (cell delta : Cell) : Result :=
  match cell, delta with
  | none, _ => (.error .missing, none)
  | some p, none => (.ok none, some p)
  | some p, some d =>
    if h : p.val + d.val < 256 then
      if p.val + d.val ≤ limit.val then
        let v : Byte := ⟨p.val + d.val,h⟩
        (.ok (some v), some v)
      else (.error .limit, some p)
    else (.error .overflow, some p)

theorem refines (l : Byte) (c d : Cell) : checked l c d = specification l c d := by
  cases c with
  | none => rfl
  | some p =>
    cases d with
    | none => rfl
    | some n =>
      simp only [checked, specification, Fin.lt_def]
      by_cases h : p.val + n.val < 256
      · simp [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,h]
        split <;> split <;> first | rfl | omega
      · have carry : (p.val + n.val) / 256 ≠ 0 := by omega
        simp [h, carry]

theorem unchanged (l : Byte) (c d : Cell) (e : Failure)
    (err : (checked l c d).1 = .error e) : (checked l c d).2 = c := by
  cases c <;> cases d <;> simp [checked] at *
  repeat' split
  all_goals simp_all

theorem store (l : Byte) (c d : Cell) (n : Byte)
    (ok : (checked l c d).1 = .ok (some n)) :
    (checked l c d).2 = some n ∧ n.val ≤ l.val := by
  cases c <;> cases d <;> simp [checked] at *
  repeat' split
  all_goals simp_all [Fin.lt_def]

theorem absent (p l : Byte) : checked l (some p) none = (.ok none,some p) := rfl

theorem carryFirst :
    checked 200 (some 255) (some 1) = (.error .overflow,some 255) := rfl

def emit (limit : Byte) : String := String.intercalate "\n" [
  "pub const Failure = error{ Missing, Overflow, Limit };",
  "",
  "pub fn apply(cell: ?*u8, delta: ?u8) Failure!?u8 {",
  "    const ptr = cell orelse return error.Missing;",
  "    const change = delta orelse return null;",
  "    const sum = @addWithOverflow(ptr.*, change);",
  "    if (sum[1] != 0) return error.Overflow;",
  "    if (" ++ toString limit.val ++ " < sum[0]) return error.Limit;",
  "    ptr.* = sum[0];",
  "    return ptr.*;",
  "}"]

end ML50.ExtendedIR.Zig
