import Std

namespace GenOpcodeTraceBisim

/-- Number of base CRuby 3.4.13 opcodes. -/
def baseOpcodeCount : Nat := 110

/-- Number of `trace_*` mirror opcodes. -/
def traceOpcodeCount : Nat := 110

/-- Total number of CRuby 3.4.13 opcodes. -/
def totalOpcodeCount : Nat := 220

/-- Index type of the 110 base opcodes. -/
abbrev BaseOpcode := Fin 110

/-- Index type of the 110 `trace_*` mirror opcodes. -/
abbrev TraceOpcode := Fin 110

/-- A CRuby instruction: either a base opcode or its `trace_*` mirror. -/
inductive Instr where
  | base (idx : Fin 110)
  | trace (idx : Fin 110)
  deriving Repr, DecidableEq

/-- Pair a base opcode index with its `trace_*` mirror instruction. -/
def mirrorBase (idx : Fin 110) : Instr := .trace idx

/-- Recover the base opcode index of a base or `trace_*` instruction. -/
def baseIndexOf : Instr → Fin 110
  | .base idx => idx
  | .trace idx => idx

/-- Swap a base instruction with its `trace_*` mirror and vice versa. -/
def mirrorInstr : Instr → Instr
  | .base idx => .trace idx
  | .trace idx => .base idx

/-- Whether an instruction is a `trace_*` mirror. -/
def Instr.isTrace : Instr → Bool
  | .base _ => false
  | .trace _ => true

/-- Whether an instruction is a base opcode. -/
def Instr.isBase : Instr → Bool
  | .base _ => true
  | .trace _ => false

/-- All 110 base instructions. -/
def baseInstrs : List Instr :=
  (List.finRange 110).map Instr.base

/-- All 110 `trace_*` mirror instructions. -/
def traceInstrs : List Instr :=
  (List.finRange 110).map Instr.trace

/-- The complete 220-instruction catalog. -/
def allInstrs : List Instr := baseInstrs ++ traceInstrs

/-- Encode a base or mirror instruction as an index in `Fin 220`. -/
def instrCode : Instr → Fin 220
  | .base idx => ⟨idx.val, by omega⟩
  | .trace idx => ⟨110 + idx.val, by omega⟩

/-- Decode an index in `Fin 220` back to a base or mirror instruction. -/
def decodeCode (k : Fin 220) : Instr :=
  if h : k.val < 110 then
    .base ⟨k.val, h⟩
  else
    .trace ⟨k.val - 110, by omega⟩

theorem decodeCode_instrCode (ins : Instr) :
    decodeCode (instrCode ins) = ins := by
  cases ins with
  | base idx =>
      simp [decodeCode, instrCode, idx.isLt]
  | trace idx =>
      have h : ¬ (110 + idx.val < 110) := by omega
      simp [decodeCode, instrCode, h]

theorem instrCode_decodeCode (k : Fin 220) :
    instrCode (decodeCode k) = k := by
  unfold decodeCode
  split <;> rename_i h
  · apply Fin.ext
    simp [instrCode]
  · apply Fin.ext
    simp only [instrCode]
    have hge : 110 ≤ k.val := by omega
    omega

/-- Explicit bijectivity predicate (injective and surjective). -/
def IsBijection {α β : Type} (f : α → β) : Prop :=
  (∀ a b : α, f a = f b → a = b) ∧ (∀ b : β, ∃ a : α, f a = b)

/-- The 110 base instructions pair one-to-one with the 110 `trace_*` mirrors,
    giving 220 total instructions, and the combined encoding is a bijection
    with `Fin 220`. -/
theorem trace_bijection_110_to_110 :
    baseOpcodeCount = 110 ∧
    traceOpcodeCount = 110 ∧
    baseOpcodeCount + traceOpcodeCount = totalOpcodeCount ∧
    baseInstrs.length = 110 ∧
    traceInstrs.length = 110 ∧
    allInstrs.length = 220 ∧
    (∀ idx : Fin 110, mirrorInstr (.base idx) = .trace idx) ∧
    (∀ idx : Fin 110, mirrorInstr (.trace idx) = .base idx) ∧
    (∀ idx : Fin 110, baseIndexOf (mirrorBase idx) = idx) ∧
    (∀ ins : Instr, mirrorInstr (mirrorInstr ins) = ins) ∧
    (∀ ins : Instr, mirrorInstr ins ≠ ins) ∧
    IsBijection instrCode ∧
    IsBijection decodeCode := by
  have hbij : IsBijection instrCode := by
    refine ⟨?_, ?_⟩
    · intro a b h
      have h' := congrArg decodeCode h
      rw [decodeCode_instrCode, decodeCode_instrCode] at h'
      exact h'
    · intro b
      exact ⟨decodeCode b, instrCode_decodeCode b⟩
  have hinv : ∀ ins : Instr, mirrorInstr (mirrorInstr ins) = ins := by
    intro ins
    cases ins <;> rfl
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbij, ?_⟩
  · simp [baseInstrs]
  · simp [traceInstrs]
  · simp [allInstrs, baseInstrs, traceInstrs]
  · intro idx; rfl
  · intro idx; rfl
  · intro idx; rfl
  · intro ins; exact hinv ins
  · intro ins
    cases ins <;> simp [mirrorInstr]
  · refine ⟨?_, ?_⟩
    · intro a b h
      have h' := congrArg instrCode h
      rw [instrCode_decodeCode, instrCode_decodeCode] at h'
      exact h'
    · intro b
      exact ⟨instrCode b, decodeCode_instrCode b⟩

/-- TracePoint hook classes at the bisimulation boundary. -/
inductive TraceHook where
  | pureObserver
  | mutatingHook (delta : Nat)
  | raisingHook
  deriving Repr, DecidableEq

/-- Observable VM state in the abstract opcode model. -/
structure State where
  pc : Nat
  acc : Nat
  deriving Repr, BEq, DecidableEq

/-- Apply a trace hook to the observable state. -/
def runHook : TraceHook → State → Option State
  | .pureObserver, st => some st
  | .mutatingHook delta, st => some { st with acc := st.acc + delta }
  | .raisingHook, _ => none

/-- Closed-world trace-free base semantics for opcode `idx`. -/
def baseStep (idx : Fin 110) (st : State) : State :=
  { pc := st.pc + 1, acc := st.acc + idx.val + 1 }

/-- Base instructions ignore the hook; `trace_*` mirrors run the hook first. -/
def step (hook : TraceHook) (st : State) : Instr → Option State
  | .base idx => some (baseStep idx st)
  | .trace idx =>
      match runHook hook st with
      | some st' => some (baseStep idx st')
      | none => none

/-- Execute a finite instruction list under a hook model. -/
def exec (hook : TraceHook) : State → List Instr → Option State
  | st, [] => some st
  | st, ins :: rest =>
      match step hook st ins with
      | some st' => exec hook st' rest
      | none => none

/-- Under a pure observer hook, each `trace_*` mirror produces exactly the same
    next state as its base opcode. -/
theorem trace_nop_hook_step_bisimulation
    (idx : Fin 110) (st : State) :
    step .pureObserver st (.trace idx) = step .pureObserver st (.base idx) := by
  simp [step, runHook]

/-- Replace any subset of base opcodes with their `trace_*` mirrors. -/
def instrumentInstr (mask : Fin 110 → Bool) : Instr → Instr
  | .base idx => if mask idx then .trace idx else .base idx
  | .trace idx => .trace idx

theorem step_instrument_pure
    (mask : Fin 110 → Bool) (st : State) (ins : Instr) :
    step .pureObserver st (instrumentInstr mask ins) =
      step .pureObserver st ins := by
  cases ins with
  | base idx =>
      cases h : mask idx <;> simp [instrumentInstr, step, runHook, h]
  | trace idx =>
      simp [instrumentInstr]

theorem exec_append (hook : TraceHook) (st : State) (p q : List Instr) :
    exec hook st (p ++ q) =
      match exec hook st p with
      | some st' => exec hook st' q
      | none => none := by
  induction p generalizing st with
  | nil => rfl
  | cons ins p ih =>
      simp only [List.cons_append]
      change (match step hook st ins with
          | some st' => exec hook st' (p ++ q)
          | none => none) =
        match (match step hook st ins with
          | some st' => exec hook st' p
          | none => none) with
        | some st' => exec hook st' q
        | none => none
      cases h : step hook st ins with
      | none => rfl
      | some st' => exact ih st'

/-- Replacing any subset of base opcodes with `trace_*` mirrors preserves the
    final state of every finite program under pure observer hooks. -/
theorem trace_program_preserves_base_semantics
    (mask : Fin 110 → Bool) (st : State) (prog : List Instr) :
    exec .pureObserver st (prog.map (instrumentInstr mask)) =
      exec .pureObserver st prog := by
  induction prog generalizing st with
  | nil => rfl
  | cons ins rest ih =>
      simp only [List.map_cons]
      unfold exec
      rw [step_instrument_pure]
      cases h : step .pureObserver st ins with
      | none => rfl
      | some st' => exact ih st'

/-- A state-mutating TracePoint hook breaks bisimulation for a concrete opcode
    and state: the mirror runs on the mutated state and diverges. -/
theorem active_tracepoint_mutation_breaks_bisimulation :
    let st : State := { pc := 0, acc := 0 }
    step (.mutatingHook 1) st (.trace (0 : Fin 110)) ≠
      step (.mutatingHook 1) st (.base (0 : Fin 110)) ∧
    step (.mutatingHook 1) st (.trace (0 : Fin 110)) =
      some { pc := 1, acc := 2 } ∧
    step (.mutatingHook 1) st (.base (0 : Fin 110)) =
      some { pc := 1, acc := 1 } := by
  simp [step, runHook, baseStep]

/-- A raising TracePoint hook aborts a `trace_*` mirror where the base opcode
    succeeds. -/
theorem active_tracepoint_raise_breaks_bisimulation :
    let st : State := { pc := 0, acc := 0 }
    step .raisingHook st (.trace (0 : Fin 110)) = none ∧
    step .raisingHook st (.base (0 : Fin 110)) =
      some { pc := 1, acc := 1 } := by
  simp [step, runHook, baseStep]

/-- Pure-observer equivalence of instruction lists. -/
def equiv (p q : List Instr) : Prop :=
  ∀ st : State, exec .pureObserver st p = exec .pureObserver st q

/-- Sequential composition of two trace-instrumented programs. -/
def compose (p q : List Instr) : List Instr := p ++ q

/-- Pure-hook bisimulation is closed under sequential composition. -/
theorem trace_bisimulation_closed_under_composition
    (p₁ p₂ q₁ q₂ : List Instr)
    (hp : equiv p₁ p₂) (hq : equiv q₁ q₂) :
    equiv (compose p₁ q₁) (compose p₂ q₂) := by
  intro st
  unfold compose
  rw [exec_append, exec_append, hp st]
  cases h : exec .pureObserver st p₂ with
  | none => rfl
  | some st' => exact hq st'

end GenOpcodeTraceBisim
