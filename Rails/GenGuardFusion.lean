namespace GuardFusion

-- The Boolean is on top of an arbitrary pre-existing operand stack.
abbrev Operand := Sum Bool Int

abbrev State (α : Type) := Nat × List α

def branch (sense : Bool) (taken fall : Nat) : List Operand → Option (State Operand)
  | [] => none
  | .inr _ :: _ => none
  | .inl b :: rest => some (if b == sense then taken else fall, rest)

def raw (sense join : Bool) (rhs dest after : Nat) :
    List Operand → Option (State Operand)
  | [] => none
  | .inr _ :: _ => none
  | .inl b :: rest => do
    -- dup followed by the first branch; tag 0 goes to the join, 1 to pop.
    let (tag, saved) ← branch sense 0 1 (.inl b :: .inl b :: rest)
    if tag == 0 then branch join dest after saved
    else match saved with
      | [] => none
      | _ :: tail => some (rhs, tail)

theorem fusion (sense join : Bool) (rhs dest after : Nat) (s : List Operand) :
    raw sense join rhs dest after s =
      branch sense (if sense == join then dest else after) rhs s := by
  cases s with
  | nil => rfl
  | cons top rest =>
    cases top with
    | inr _ => rfl
    | inl b => cases b <;> cases sense <;> cases join <;> rfl

-- Each intermediate join duplicates the same flag. Its fallthrough resumes
-- at the RHS following the pop. The final branch consumes the flag.
def runChain (join : Bool) (dest after : Nat) :
    List (Bool × Nat) → List Operand → Option (State Operand)
  | [], stack => branch join dest after stack
  | (sense,rhs)::more, .inl b :: rest => do
    let (tag,saved) ← branch sense 0 1 (.inl b :: .inl b :: rest)
    if tag == 0 then runChain join dest after more saved
    else match saved with
      | [] => none
      | _ :: tail => some (rhs,tail)
  | _::_, _ => none

def successor (b join : Bool) (dest after : Nat) : List (Bool × Nat) → Nat
  | [] => if b == join then dest else after
  | (sense,rhs)::more => if b == sense then successor b join dest after more else rhs

theorem chainResult (b join : Bool) (dest after : Nat) (more : List (Bool × Nat))
    (rest : List Operand) :
    runChain join dest after more (.inl b :: rest) =
      some (successor b join dest after more, rest) := by
  induction more with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨sense,rhs⟩ := pair
    cases b <;> cases sense <;> first | exact ih | rfl

theorem chainFusion (sense join : Bool) (rhs dest after : Nat) (more : List (Bool × Nat))
    (stack : List Operand) :
    runChain join dest after ((sense,rhs)::more) stack =
      branch sense (successor sense join dest after more) rhs stack := by
  cases stack with
  | nil => rfl
  | cons top rest =>
    cases top with
    | inr _ => rfl
    | inl b => rw [chainResult]; cases b <;> cases sense <;> rfl

end GuardFusion
#print axioms GuardFusion.fusion
#print axioms GuardFusion.chainFusion
