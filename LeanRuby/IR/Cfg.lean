/-
Copyright (c) 2026 RubyLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RubyLean ML50 IR team
-/
import Lean

/-!
# ML50 CFG, SSA, loops, and bounded termination IR

This module is the language-independent control-flow core for ML50 issue #96. It provides:

* a small typed scalar CFG and a validated SSA form;
* structural well-formedness (entry, unique block ids, existing successors);
* a dominance relation computed by a finite dataflow iteration;
* back-edge and natural-loop detection;
* a deterministic interpreter with explicit fuel, so non-termination is represented as
  `timedOut` rather than silently assigned a value;
* a proof that a self-loop exhausts every finite fuel budget;
* separately proved loop invariant initialization, preservation, and exit facts;
* an explicit rejection of memory/alias mutation in the scalar SSA subset.

## Scope boundary

The checker is a *sufficient* validator. It does not decide language-level termination, and a
`timedOut` result is never reported as a returned value. The dominance calculation is a bounded
dataflow fixed point over the provided block list, not a decision procedure for arbitrary
higher-order control flow. Alias mutation is deliberately outside this IR and must use the
Memory IR (#99).
-/

namespace LeanRuby.IR

abbrev BlockId := Nat
abbrev Var := Nat

/-- Scalar binary operations. `div` and `mod` use Lean's floor semantics on `Int`; language
adapters must lower their own profile (truncating or floor) explicitly. -/
inductive BinOp where
  | add | sub | mul | div | mod | lt | le | eq
  deriving Repr, BEq, DecidableEq

inductive UnOp where
  | neg | not
  deriving Repr, BEq, DecidableEq

/-- Scalar instructions. `store` is present only so that the alias-sensitive instruction can be
recognized and rejected by the scalar SSA validator; it has no execution semantics here. -/
inductive Instr where
  | const (dst : Var) (value : Int)
  | copy (dst : Var) (src : Var)
  | bin (dst : Var) (op : BinOp) (lhs rhs : Var)
  | un (dst : Var) (op : UnOp) (src : Var)
  | phi (dst : Var) (incoming : List (BlockId × Var))
  | store (base : Var) (index : Int) (value : Int)
  deriving Repr, BEq, DecidableEq

inductive Terminator where
  | jump (target : BlockId)
  | branch (cond : Var) (thenBlock elseBlock : BlockId)
  | ret (value : Option Var)
  | halt
  deriving Repr, BEq, DecidableEq

structure Block where
  id : BlockId
  instrs : List Instr
  term : Terminator
  deriving Repr, BEq, DecidableEq

structure CFG where
  entry : BlockId
  blocks : List Block
  deriving Repr, BEq, DecidableEq

namespace Instr

def dst? : Instr → Option Var
  | .const dst _ => some dst
  | .copy dst _ => some dst
  | .bin dst _ _ _ => some dst
  | .un dst _ _ => some dst
  | .phi dst _ => some dst
  | .store _ _ _ => none

/-- Local uses. Phi incoming variables are edge uses and are checked globally below. -/
def uses : Instr → List Var
  | .const _ _ => []
  | .copy _ src => [src]
  | .bin _ _ lhs rhs => [lhs, rhs]
  | .un _ _ src => [src]
  | .phi _ _ => []
  | .store _ _ _ => []

def phiIncoming : Instr → List Var
  | .phi _ incoming => incoming.map Prod.snd
  | _ => []

def isMemory : Instr → Bool
  | .store _ _ _ => true
  | _ => false

end Instr

namespace Terminator

def successors : Terminator → List BlockId
  | .jump target => [target]
  | .branch _ thenBlock elseBlock => [thenBlock, elseBlock]
  | .ret _ => []
  | .halt => []

end Terminator

namespace Block

def successors (b : Block) : List BlockId := b.term.successors

end Block

namespace CFG

def blockIds (cfg : CFG) : List BlockId := cfg.blocks.map Block.id

def memId (x : BlockId) (xs : List BlockId) : Bool := xs.any (fun y => y == x)

def hasBlock (cfg : CFG) (id : BlockId) : Bool := memId id cfg.blockIds

def find? (cfg : CFG) (id : BlockId) : Option Block :=
  cfg.blocks.find? (fun b => b.id == id)

def successorsOf (cfg : CFG) (id : BlockId) : List BlockId :=
  match cfg.find? id with
  | none => []
  | some b => b.successors

def predecessorsOf (cfg : CFG) (id : BlockId) : List BlockId :=
  (cfg.blocks.filter (fun b => memId id b.successors)).map Block.id

/-- Structural well-formedness conditions used by the scalar subset. -/
def WellFormed (cfg : CFG) : Prop :=
  cfg.hasBlock cfg.entry = true ∧
  decide cfg.blockIds.Nodup = true ∧
  cfg.blocks.all (fun b => b.successors.all (fun s => cfg.hasBlock s)) = true

def validate (cfg : CFG) : Bool :=
  cfg.hasBlock cfg.entry &&
  cfg.blockIds.Nodup &&
  cfg.blocks.all (fun b => b.successors.all (fun s => cfg.hasBlock s))

theorem validate_iff_wellFormed (cfg : CFG) : validate cfg = true ↔ WellFormed cfg := by
  unfold validate WellFormed
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem validate_entry (cfg : CFG) (h : validate cfg = true) : cfg.hasBlock cfg.entry = true :=
  (cfg.validate_iff_wellFormed.mp h).1

theorem validate_successor (cfg : CFG) (h : validate cfg = true) (b : Block)
    (hb : b ∈ cfg.blocks) (s : BlockId) (hs : s ∈ b.successors) :
    cfg.hasBlock s = true := by
  have hbAll := List.all_eq_true.mp (cfg.validate_iff_wellFormed.mp h).2.2 b hb
  exact List.all_eq_true.mp hbAll s hs

/-- `Except` shaped checker used by the JSON fixtures. -/
def check (cfg : CFG) : Except String Unit :=
  if cfg.hasBlock cfg.entry then
    if cfg.blockIds.Nodup then
      if cfg.blocks.all (fun b => b.successors.all (fun s => cfg.hasBlock s)) then
        .ok ()
      else .error "successor_target_missing"
    else .error "duplicate_block_id"
  else .error "entry_block_missing"

theorem check_ok_iff (cfg : CFG) : cfg.check = .ok () ↔ cfg.validate = true := by
  unfold check validate
  by_cases h1 : cfg.hasBlock cfg.entry = true <;>
  by_cases h2 : cfg.blockIds.Nodup <;>
  by_cases h3 : cfg.blocks.all (fun b => b.successors.all (fun s => cfg.hasBlock s)) = true <;>
  simp [h1, h2, h3]

/-! ### Bounded reachability and dominance -/

/-- One dataflow expansion of a frontier set. `eraseDups` keeps the result finite. -/
def expand (cfg : CFG) (frontier : List BlockId) : List BlockId :=
  (frontier.flatMap cfg.successorsOf).eraseDups

/-- Bounded forward reachability. The iteration bound is supplied by the caller. -/
def reachableN (cfg : CFG) : Nat → List BlockId → List BlockId
  | 0, frontier => frontier.eraseDups
  | n + 1, frontier => reachableN cfg n (cfg.expand frontier)

def reachable (cfg : CFG) : List BlockId :=
  cfg.reachableN (cfg.blocks.length + 1) [cfg.entry]

def isReachable (cfg : CFG) (id : BlockId) : Bool := memId id cfg.reachable

/-- Predecessor intersection for one dominance pass. -/
def intersect (xs ys : List BlockId) : List BlockId :=
  xs.filter (fun x => memId x ys)

def domOf (cfg : CFG) (dom : List (BlockId × List BlockId)) (b : Block) : List BlockId :=
  if b.id == cfg.entry then [cfg.entry]
  else
    match cfg.predecessorsOf b.id with
    | [] => []
    | p :: ps =>
        b.id :: ps.foldl
          (fun acc pred =>
            match dom.find? (fun entry => entry.1 == pred) with
            | none => acc
            | some entry => intersect acc entry.2)
          (match dom.find? (fun entry => entry.1 == p) with
           | none => []
           | some entry => entry.2)

def domPass (cfg : CFG) (dom : List (BlockId × List BlockId)) : List (BlockId × List BlockId) :=
  cfg.blocks.map (fun b => (b.id, cfg.domOf dom b))

def domInit (cfg : CFG) : List (BlockId × List BlockId) :=
  cfg.blocks.map (fun b => (b.id, if b.id == cfg.entry then [cfg.entry] else cfg.blockIds))

def domIterate (cfg : CFG) : Nat → List (BlockId × List BlockId)
  | 0 => cfg.domInit
  | n + 1 => cfg.domPass (cfg.domIterate n)

def domSet (cfg : CFG) (id : BlockId) : List BlockId :=
  match (cfg.domIterate (cfg.blocks.length + 1)).find? (fun entry => entry.1 == id) with
  | none => []
  | some entry => entry.2

/-- A block always dominates itself; other blocks must appear in the computed fixed point. -/
def dominates (cfg : CFG) (a b : BlockId) : Bool :=
  (a == b) || memId a (cfg.domSet b)

theorem dominates_self (cfg : CFG) (a : BlockId) : cfg.dominates a a = true := by
  simp [dominates]

/-- Back edge: an edge whose target dominates its source. -/
def isBackEdge (cfg : CFG) (head tail : BlockId) : Bool :=
  memId head (cfg.successorsOf tail) && cfg.dominates head tail

def backEdges (cfg : CFG) : List (BlockId × BlockId) :=
  (cfg.blocks.flatMap fun b =>
    (b.successors.filter (fun s => cfg.isBackEdge s b.id)).map (fun s => (s, b.id)))

theorem selfLoop_isBackEdge (cfg : CFG) (id : BlockId) :
    cfg.isBackEdge id id = true ↔ memId id (cfg.successorsOf id) = true := by
  simp [isBackEdge, dominates_self]

/-- Reverse reachability from a loop tail to its header, used to outline a natural loop. -/
def reverseReach (cfg : CFG) : Nat → List BlockId → List BlockId
  | 0, frontier => frontier.eraseDups
  | n + 1, frontier =>
      let next := (frontier.flatMap cfg.predecessorsOf).eraseDups
      reverseReach cfg n (frontier ++ next)

def loopBody (cfg : CFG) (head tail : BlockId) : List BlockId :=
  head :: (cfg.reverseReach (cfg.blocks.length + 1) [tail]).filter (fun x => x != head)

theorem loopBody_contains_head (cfg : CFG) (head tail : BlockId) :
    memId head (cfg.loopBody head tail) = true := by
  simp [loopBody, memId]

/-- Well-formed loop annotation: header dominates the tail and the tail -> head edge exists. -/
def IsNaturalLoop (cfg : CFG) (head tail : BlockId) : Prop :=
  cfg.isBackEdge head tail = true ∧ memId head (cfg.loopBody head tail) = true

theorem selfLoop_isNaturalLoop (cfg : CFG) (id : BlockId)
    (h : memId id (cfg.successorsOf id) = true) : cfg.IsNaturalLoop id id := by
  constructor
  · simpa [selfLoop_isBackEdge] using h
  · exact cfg.loopBody_contains_head id id

/-! ### SSA validation -/

def blockDefs (b : Block) : List Var := b.instrs.filterMap Instr.dst?

def cfgDefs (cfg : CFG) : List Var := cfg.blocks.flatMap blockDefs

def hasStoreInstrs (instrs : List Instr) : Bool := instrs.any Instr.isMemory

def hasStore (cfg : CFG) : Bool := cfg.blocks.any (fun b => hasStoreInstrs b.instrs)

def instrsDefinedBefore (instrs : List Instr) : Bool :=
  let rec go (defined : List Var) : List Instr → Bool
    | [] => true
    | i :: rest =>
        i.uses.all (fun v => memId v defined) && go (defined ++ i.dst?.toList) rest
  go [] instrs

def blockUsesDefinedBefore (b : Block) : Bool := instrsDefinedBefore b.instrs

def phiIncomingDefined (cfg : CFG) : Bool :=
  let defs := cfg.cfgDefs
  cfg.blocks.all fun b => b.instrs.all fun i =>
    i.phiIncoming.all (fun v => memId v defs)

/-- Scalar SSA validity. Memory/alias operations are rejected rather than approximated. -/
def validateSSA (cfg : CFG) : Except String Unit :=
  if cfg.hasStore then
    .error "alias_mutation_requires_memory_ir"
  else if !cfg.blockIds.Nodup then
    .error "duplicate_block_id"
  else if !cfg.cfgDefs.Nodup then
    .error "ssa_duplicate_definition"
  else if !cfg.blocks.all blockUsesDefinedBefore then
    .error "ssa_use_before_definition"
  else if !cfg.phiIncomingDefined then
    .error "ssa_phi_incoming_undefined"
  else
    .ok ()

theorem validateSSA_rejects_store (cfg : CFG) (h : cfg.validateSSA = .ok ()) :
    cfg.hasStore = false := by
  unfold validateSSA at h
  split at h <;> simp_all

theorem validateSSA_no_store_instr (cfg : CFG) (h : cfg.validateSSA = .ok ())
    (b : Block) (hb : b ∈ cfg.blocks) (i : Instr) (hi : i ∈ b.instrs) :
    i.isMemory = false := by
  have hNoStore : cfg.hasStore = false := cfg.validateSSA_rejects_store h
  have hbAll : hasStoreInstrs b.instrs = false := by
    simpa [hasStore] using (List.any_eq_false.mp hNoStore b hb)
  simpa [hasStoreInstrs] using (List.any_eq_false.mp hbAll i hi)

/-! ### Deterministic scalar interpreter with explicit fuel -/

abbrev Env := Var → Int

namespace Env

def get (env : Env) (v : Var) : Int := env v

def set (env : Env) (v : Var) (x : Int) : Env :=
  fun w => if w = v then x else env w

@[simp] theorem get_set_same (env : Env) (v : Var) (x : Int) : (env.set v x).get v = x := by
  simp [get, set]

theorem get_set_other (env : Env) (v w : Var) (x : Int) (h : w ≠ v) :
    (env.set v x).get w = env.get w := by
  simp [get, set, h]

end Env

def emptyEnv : Env := fun _ => 0

def evalBin (op : BinOp) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => if b = 0 then 0 else Int.fdiv a b
  | .mod => if b = 0 then 0 else Int.fmod a b
  | .lt => if a < b then 1 else 0
  | .le => if a ≤ b then 1 else 0
  | .eq => if a = b then 1 else 0

def evalUn (op : UnOp) (a : Int) : Int :=
  match op with
  | .neg => -a
  | .not => if a = 0 then 1 else 0

def evalInstr (env : Env) : Instr → Option Env
  | .const dst value => some (env.set dst value)
  | .copy dst src => some (env.set dst (env.get src))
  | .bin dst op lhs rhs => some (env.set dst (evalBin op (env.get lhs) (env.get rhs)))
  | .un dst op src => some (env.set dst (evalUn op (env.get src)))
  | .phi dst _ => some (env.set dst (env.get dst))
  | .store _ _ _ => none

def evalInstrs (env : Env) : List Instr → Option Env
  | [] => some env
  | i :: rest =>
      match evalInstr env i with
      | none => none
      | some env' => evalInstrs env' rest

theorem evalInstr_copy_equates (env : Env) (dst src : Var) :
    ∃ env', evalInstr env (.copy dst src) = some env' ∧ env'.get dst = env'.get src := by
  refine ⟨env.set dst (env.get src), rfl, ?_⟩
  by_cases _h : dst = src <;> simp [Env.get, Env.set]

/-- A store never receives a value in the scalar evaluator: alias mutation must be rejected or
delegated to the Memory IR. -/
theorem evalInstr_store_is_none (env : Env) (base : Var) (index value : Int) :
    evalInstr env (.store base index value) = none := rfl

inductive Outcome where
  | returned (value : Option Int) (env : Env)
  | halted (env : Env)
  | timedOut
  | stuck

def Outcome.value? : Outcome → Option Int
  | .returned value _ => value
  | _ => none

def Outcome.isTimedOut : Outcome → Bool
  | .timedOut => true
  | _ => false

/-- Fuel-bounded execution. Every recursive call decreases the fuel by one. -/
def run (cfg : CFG) : Nat → Env → BlockId → Outcome
  | 0, _, _ => .timedOut
  | n + 1, env, pc =>
      match cfg.find? pc with
      | none => .stuck
      | some b =>
          match evalInstrs env b.instrs with
          | none => .stuck
          | some env' =>
              match b.term with
              | .jump target => run cfg n env' target
              | .branch cond thenBlock elseBlock =>
                  run cfg n env' (if env'.get cond = 0 then elseBlock else thenBlock)
              | .ret value => .returned (value.map env'.get) env'
              | .halt => .halted env'

/-- If a program returns within `n` steps, giving it any larger fuel returns the same value.
This is the bounded-termination refinement used by the oracle: timeout is never a value. -/
theorem run_returned_mono (cfg : CFG) :
    ∀ (n : Nat) (env : Env) (pc : BlockId) (value : Option Int) (env' : Env),
      run cfg n env pc = .returned value env' →
      ∀ k, run cfg (n + k) env pc = .returned value env' := by
  intro n
  induction n with
  | zero =>
      intro env pc value env' h k
      simp [run] at h
  | succ n ih =>
      intro env pc value env' h k
      have hk : n + 1 + k = n + (k + 1) := by omega
      rw [hk]
      simp only [run] at h ⊢
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · exact ih _ _ _ _ h k
          · exact ih _ _ _ _ h k
          · exact h
          · exact h

/-- A concrete non-terminating CFG: an unconditional self-loop. -/
def spin : CFG :=
  { entry := 0, blocks := [{ id := 0, instrs := [], term := .jump 0 }] }

theorem spin_timedOut : ∀ (n : Nat) (env : Env), spin.run n env 0 = .timedOut := by
  intro n
  induction n with
  | zero => intro env; rfl
  | succ n ih =>
      intro env
      simp [spin, run, CFG.find?]
      exact ih env

/-- Divergence is represented explicitly, never as a returned value. -/
theorem spin_never_returns (n : Nat) (env : Env) (value : Option Int) (env' : Env) :
    spin.run n env 0 ≠ .returned value env' := by
  rw [spin_timedOut]
  intro h
  cases h

theorem spin_back_edge : spin.backEdges = [(0, 0)] := by decide

/-- A finite counted loop summing `0 + 1 + ... + (n-1)`. -/
def sumTo : Nat → Int
  | 0 => 0
  | n + 1 => sumTo n + n

def countingLoop : CFG :=
  { entry := 0
    blocks :=
      [ { id := 0
          instrs := [.const 0 0, .const 1 0, .const 2 3, .const 4 1]
          term := .jump 1 }
      , { id := 1
          instrs := [.bin 3 .lt 0 2]
          term := .branch 3 2 3 }
      , { id := 2
          instrs := [.bin 1 .add 1 0, .bin 0 .add 0 4]
          term := .jump 1 }
      , { id := 3
          instrs := []
          term := .ret (some 1) } ] }

/-- Loop-body state, mirroring block 2: `(counter, accumulator)`. -/
def loopStep (s : Nat × Int) : Nat × Int :=
  (s.1 + 1, s.2 + (s.1 : Int))

def loopInvariant (s : Nat × Int) : Prop :=
  s.2 = sumTo s.1

theorem loopInvariant_init : loopInvariant (0, 0) := by
  simp [loopInvariant, sumTo]

theorem loopInvariant_preserved (s : Nat × Int) (h : loopInvariant s) :
    loopInvariant (loopStep s) := by
  obtain ⟨c, a⟩ := s
  simp [loopInvariant, loopStep, sumTo] at h ⊢
  rw [h]

theorem loopInvariant_exit (c : Nat) : loopInvariant (c, sumTo c) := by
  simp [loopInvariant]

theorem countdown_sum_exit : sumTo 3 = 3 := by decide

/-- The concrete loop returns 3 after enough fuel; the proof is by kernel evaluation of the
finite interpreter. This is a bounded result, not a general termination claim. -/
theorem countingLoop_returns_three :
    (countingLoop.run 32 emptyEnv 0).value? = some 3 := by decide

theorem countingLoop_back_edge : countingLoop.backEdges = [(1, 2)] := by decide

theorem countingLoop_header_dominates_body : countingLoop.dominates 1 2 = true := by decide

/-- A non-terminating loop with real body arithmetic: the counter is incremented every iteration
and control returns to the same header. It is not the same control-flow graph as `countingLoop`
with its exit block removed, but it exercises the same bounded-fuel classification. -/
def incrementingLoop : CFG :=
  { entry := 0
    blocks :=
      [ { id := 0
          instrs := [.const 1 1, .bin 0 .add 0 1]
          term := .jump 0 } ] }

theorem incrementingLoop_timedOut (n : Nat) (env : Env) :
    incrementingLoop.run n env 0 = .timedOut := by
  induction n generalizing env with
  | zero => rfl
  | succ n ih =>
      simp [incrementingLoop, run, CFG.find?, evalInstrs, evalInstr, Env.set, Env.get, evalBin]
      exact ih _

/-! ### SSA meaning-preservation example

The scalar SSA form is obtained by versioning destinations. A concrete before/after pair is
proved equal by kernel reduction; the general transformation is exercised by the schema fixtures
and the runtime oracle, while this theorem records the semantic obligation shape. -/

/-- Straight-line SSA construction state. The substitution keeps the current SSA version of each
source variable; `next` is the next fresh version. Loop phi placement is not performed here and
remains a separate validated obligation. -/
structure SSAState where
  next : Var
  subst : List (Var × Var)

def SSAState.lookup (b : SSAState) (v : Var) : Var :=
  match b.subst.find? (fun entry => entry.1 == v) with
  | some entry => entry.2
  | none => v

def SSAState.fresh (b : SSAState) (dst : Var) : Var × SSAState :=
  (b.next, { next := b.next + 1, subst := (dst, b.next) :: b.subst })

def SSAState.rename (b : SSAState) : Instr → Instr × SSAState
  | .const dst value =>
      let (dst', b') := b.fresh dst
      (.const dst' value, b')
  | .copy dst src =>
      let (dst', b') := b.fresh dst
      (.copy dst' (b.lookup src), b')
  | .bin dst op lhs rhs =>
      let (dst', b') := b.fresh dst
      (.bin dst' op (b.lookup lhs) (b.lookup rhs), b')
  | .un dst op src =>
      let (dst', b') := b.fresh dst
      (.un dst' op (b.lookup src), b')
  | .phi dst incoming =>
      let (dst', b') := b.fresh dst
      (.phi dst' (incoming.map (fun entry => (entry.1, b.lookup entry.2))), b')
  | .store base index value =>
      (.store (b.lookup base) index value, b)

def toSSA (instrs : List Instr) (b : SSAState) : List Instr × SSAState :=
  match instrs with
  | [] => ([], b)
  | i :: rest =>
      let (i', b') := b.rename i
      let (rest', b'') := toSSA rest b'
      (i' :: rest', b'')

def straightSource : List Instr :=
  [.const 0 2, .const 1 3, .bin 2 .add 0 1, .copy 3 2, .bin 4 .mul 3 0]

def straightSSA : List Instr :=
  [.const 10 2, .const 11 3, .bin 12 .add 10 11, .copy 13 12, .bin 14 .mul 13 10]

def straightSSAComputed : List Instr := (toSSA straightSource ⟨10, []⟩).1

theorem straightSource_toSSA : straightSSAComputed = straightSSA := by decide

def evalResult (instrs : List Instr) (v : Var) : Option Int :=
  match evalInstrs emptyEnv instrs with
  | none => none
  | some env => some (env.get v)

theorem straight_ssa_preserves_value : evalResult straightSSA 14 = evalResult straightSource 4 := by
  decide

theorem straight_ssa_computed_value : evalResult straightSSAComputed 14 = some 10 := by
  decide

end CFG

end LeanRuby.IR
