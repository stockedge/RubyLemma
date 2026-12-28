import Std

/-!
W190: Direct C-to-YARV refinement for a bounded CRuby `insns.def` VM fragment.

The abstract model (YarvInsn / YarvState) is a small stack-machine semantics.
The concrete model (CVmState / cVmStepWithTrap) executes explicit C-level
pointer and stack-frame updates corresponding to CRuby's `insns.def` macros
(PUSH, POP, GET_SP, SET_PC, TOPN, vm_opt_plus).  The refinement relation
`refines` maps the unified C memory buffer anchored at `ep`/`base`/`sp` back
to the abstract value stack, locals array and program counter.

All syntax in this file is pure ASCII.
-/

namespace DeepCrubyCVm

/-- Slow-path handler used when basic-operation (BOP) flags are not intact,
for example after `Integer#+` has been redefined. -/
abbrev SlowHandler := Int -> Int -> Option Int

/-- Abstract YARV instruction subset modeled by this module. -/
inductive YarvInsn where
  | putobject (v : Int)
  | getlocal (idx : Nat)
  | setlocal (idx : Nat)
  | opt_plus
  | opt_minus
  | opt_mult
  | opt_lt
  | opt_eq
  | branchunless (target : Nat)
  | jump (target : Nat)
  | leave
  deriving Repr, BEq, DecidableEq

/-- Abstract YARV state: value stack (top at head), locals array, pc and
whether the arithmetic BOP fast path is intact. -/
structure YarvState where
  stack : List Int
  locals : List Int
  pc : Nat
  bopIntact : Bool
  deriving Repr, BEq, DecidableEq

/-- Concrete CRuby C VM state.  `mem` is the unified stack+locals buffer:
locals occupy `[ep, base)` and the value stack occupies `[base, sp)`. -/
structure CVmState where
  mem : List Int
  ep : Nat
  base : Nat
  sp : Nat
  pc : Nat
  cfpFrameDepth : Nat
  bopFlags : Bool
  deriving Repr, BEq, DecidableEq

/-- Concrete failure modes of the modeled `insns.def` C VM. -/
inductive CVmTrap where
  | stackUnderflow
  | localOutOfBounds
  | invalidPc
  | stackOverflow
  | unmodeledSubsystem (name : String)
  deriving Repr, BEq, DecidableEq

/-- Unified buffer write primitive.  In-bounds writes update `mem[idx]`;
writing exactly at the end grows the buffer, mirroring stack extension. -/
def memSet (mem : List Int) (idx : Nat) (v : Int) : Option (List Int) :=
  if idx < mem.length then
    some (mem.set idx v)
  else if idx = mem.length then
    some (mem ++ [v])
  else
    none

/-- Unified buffer read primitive (`GET_SP` / `TOPN`). -/
def memGet (mem : List Int) (idx : Nat) : Option Int :=
  mem[idx]?

/-- Stack-pointer and frame-slot safety invariant. -/
def spInvariant (c : CVmState) : Prop :=
  c.ep <= c.base /\ c.base <= c.sp /\ c.sp <= c.mem.length

/-- Refinement relation between the concrete unified C buffer and the
abstract YARV state.  The abstract stack is stored bottom-to-top as the
concrete stack segment `[base, sp)`, hence `y.stack.reverse = seg`. -/
def refines (c : CVmState) (y : YarvState) : Prop :=
  spInvariant c /\
  c.pc = y.pc /\
  c.bopFlags = y.bopIntact /\
  Exists (fun (pref : List Int) =>
    Exists (fun (locs : List Int) =>
      Exists (fun (seg : List Int) =>
        Exists (fun (suff : List Int) =>
          c.mem = ((pref ++ locs) ++ seg) ++ suff /\
          pref.length = c.ep /\
          locs.length = c.base - c.ep /\
          seg.length = c.sp - c.base /\
          y.locals = locs /\
          y.stack.reverse = seg))))

/-- Abstract YARV binary operation evaluation.  When `bopIntact` is false,
the slow-path method-dispatch handler is consulted. -/
def evalBinary (slow : SlowHandler) (bopIntact : Bool)
    (fast : Int -> Int -> Int) (a b : Int) : Option Int :=
  if bopIntact then
    some (fast a b)
  else
    slow a b

/-- Abstract YARV single-step semantics. -/
def yarvStep (slow : SlowHandler) (prog : List YarvInsn)
    (y : YarvState) : Option YarvState :=
  match prog[y.pc]? with
  | none => none
  | some insn =>
      match insn with
      | .putobject v =>
          some { y with stack := v :: y.stack, pc := y.pc + 1 }
      | .getlocal idx =>
          match y.locals[idx]? with
          | some v =>
              some { y with stack := v :: y.stack, pc := y.pc + 1 }
          | none => none
      | .setlocal idx =>
          match y.stack with
          | [] => none
          | v :: rest =>
              if idx < y.locals.length then
                some { y with
                  stack := rest
                  locals := y.locals.set idx v
                  pc := y.pc + 1 }
              else
                none
      | .opt_plus =>
          match y.stack with
          | b :: a :: rest =>
              match evalBinary slow y.bopIntact (fun a b => a + b) a b with
              | some r => some { y with stack := r :: rest, pc := y.pc + 1 }
              | none => none
          | _ => none
      | .opt_minus =>
          match y.stack with
          | b :: a :: rest =>
              match evalBinary slow y.bopIntact (fun a b => a - b) a b with
              | some r => some { y with stack := r :: rest, pc := y.pc + 1 }
              | none => none
          | _ => none
      | .opt_mult =>
          match y.stack with
          | b :: a :: rest =>
              match evalBinary slow y.bopIntact (fun a b => a * b) a b with
              | some r => some { y with stack := r :: rest, pc := y.pc + 1 }
              | none => none
          | _ => none
      | .opt_lt =>
          match y.stack with
          | b :: a :: rest =>
              match evalBinary slow y.bopIntact
                  (fun a b => if a < b then (1 : Int) else 0) a b with
              | some r => some { y with stack := r :: rest, pc := y.pc + 1 }
              | none => none
          | _ => none
      | .opt_eq =>
          match y.stack with
          | b :: a :: rest =>
              match evalBinary slow y.bopIntact
                  (fun a b => if a = b then (1 : Int) else 0) a b with
              | some r => some { y with stack := r :: rest, pc := y.pc + 1 }
              | none => none
          | _ => none
      | .branchunless target =>
          match y.stack with
          | [] => none
          | cond :: rest =>
              some { y with
                stack := rest
                pc := if cond = 0 then target else y.pc + 1 }
      | .jump target =>
          some { y with pc := target }
      | .leave =>
          match y.stack with
          | v :: _ => some { y with stack := [v], pc := prog.length }
          | [] => none

/-- C-level PUSH: write `mem[sp] := val`, then `sp := sp + 1`, `pc := pc + 1`.
When `sp = mem.length` this extends the unified buffer (stack extension). -/
def cPushValue (c : CVmState) (v : Int) : Except CVmTrap CVmState :=
  match memSet c.mem c.sp v with
  | some mem' =>
      .ok { c with mem := mem', sp := c.sp + 1, pc := c.pc + 1 }
  | none => .error .stackOverflow

/-- C-level `setlocal`: pop top of stack, store into `mem[ep + idx]`,
`sp := sp - 1`, `pc := pc + 1`. -/
def cPopToLocal (c : CVmState) (idx : Nat) : Except CVmTrap CVmState :=
  match memGet c.mem (c.sp - 1) with
  | none => .error .stackUnderflow
  | some v =>
      match memSet c.mem (c.ep + idx) v with
      | some mem' =>
          .ok { c with mem := mem', sp := c.sp - 1, pc := c.pc + 1 }
      | none => .error .stackOverflow

/-- C-level pop2 -> push used by `vm_opt_plus` and friends:
`mem[sp - 2] := result`, `sp := sp - 1`, `pc := pc + 1`. -/
def cPop2Push (c : CVmState) (result : Int) : Except CVmTrap CVmState :=
  match memSet c.mem (c.sp - 2) result with
  | some mem' =>
      .ok { c with mem := mem', sp := c.sp - 1, pc := c.pc + 1 }
  | none => .error .stackOverflow

/-- C-level conditional branch pop. -/
def cBranchUnlessPop (c : CVmState) (cond : Int) (target : Nat) :
    Except CVmTrap CVmState :=
  .ok { c with
    sp := c.sp - 1
    pc := if cond = 0 then target else c.pc + 1 }

/-- C-level `leave`: move the return value to the frame base, set the frame
pointer, restore `sp`, set `pc` to program end, and decrement
`cfpFrameDepth := cfpFrameDepth - 1`. -/
def cLeaveFrame (c : CVmState) (v : Int) (progLen : Nat) :
    Except CVmTrap CVmState :=
  match memSet c.mem c.base v with
  | some mem' =>
      .ok { c with
        mem := mem'
        sp := c.base + 1
        pc := progLen
        cfpFrameDepth := c.cfpFrameDepth - 1 }
  | none => .error .stackOverflow

/-- Concrete C-level VM step returning the explicit trap on failure. -/
def cVmStepWithTrap (slow : SlowHandler) (prog : List YarvInsn)
    (c : CVmState) : Except CVmTrap CVmState :=
  match prog[c.pc]? with
  | none => .error .invalidPc
  | some insn =>
      match insn with
      | .putobject v =>
          cPushValue c v
      | .getlocal idx =>
          if idx < c.base - c.ep then
            match memGet c.mem (c.ep + idx) with
            | some v => cPushValue c v
            | none => .error .localOutOfBounds
          else
            .error .localOutOfBounds
      | .setlocal idx =>
          if idx < c.base - c.ep then
            if c.base < c.sp then
              cPopToLocal c idx
            else
              .error .stackUnderflow
          else
            .error .localOutOfBounds
      | .opt_plus =>
          if c.sp < c.base + 2 then
            .error .stackUnderflow
          else
            match memGet c.mem (c.sp - 2), memGet c.mem (c.sp - 1) with
            | some a, some b =>
                match evalBinary slow c.bopFlags (fun a b => a + b) a b with
                | some r => cPop2Push c r
                | none => .error (.unmodeledSubsystem "opt_plus_fallback")
            | _, _ => .error .stackUnderflow
      | .opt_minus =>
          if c.sp < c.base + 2 then
            .error .stackUnderflow
          else
            match memGet c.mem (c.sp - 2), memGet c.mem (c.sp - 1) with
            | some a, some b =>
                match evalBinary slow c.bopFlags (fun a b => a - b) a b with
                | some r => cPop2Push c r
                | none => .error (.unmodeledSubsystem "opt_minus_fallback")
            | _, _ => .error .stackUnderflow
      | .opt_mult =>
          if c.sp < c.base + 2 then
            .error .stackUnderflow
          else
            match memGet c.mem (c.sp - 2), memGet c.mem (c.sp - 1) with
            | some a, some b =>
                match evalBinary slow c.bopFlags (fun a b => a * b) a b with
                | some r => cPop2Push c r
                | none => .error (.unmodeledSubsystem "opt_mult_fallback")
            | _, _ => .error .stackUnderflow
      | .opt_lt =>
          if c.sp < c.base + 2 then
            .error .stackUnderflow
          else
            match memGet c.mem (c.sp - 2), memGet c.mem (c.sp - 1) with
            | some a, some b =>
                match evalBinary slow c.bopFlags
                    (fun a b => if a < b then (1 : Int) else 0) a b with
                | some r => cPop2Push c r
                | none => .error (.unmodeledSubsystem "opt_lt_fallback")
            | _, _ => .error .stackUnderflow
      | .opt_eq =>
          if c.sp < c.base + 2 then
            .error .stackUnderflow
          else
            match memGet c.mem (c.sp - 2), memGet c.mem (c.sp - 1) with
            | some a, some b =>
                match evalBinary slow c.bopFlags
                    (fun a b => if a = b then (1 : Int) else 0) a b with
                | some r => cPop2Push c r
                | none => .error (.unmodeledSubsystem "opt_eq_fallback")
            | _, _ => .error .stackUnderflow
      | .branchunless target =>
          if c.base < c.sp then
            match memGet c.mem (c.sp - 1) with
            | some cond => cBranchUnlessPop c cond target
            | none => .error .stackUnderflow
          else
            .error .stackUnderflow
      | .jump target =>
          .ok { c with pc := target }
      | .leave =>
          if c.base < c.sp then
            match memGet c.mem (c.sp - 1) with
            | some v => cLeaveFrame c v prog.length
            | none => .error .stackUnderflow
          else
            .error .stackUnderflow

/-- Concrete C VM step as an option (traps become `none`, matching the
abstract `Option` transition shape used by the refinement theorems). -/
def cVmStep (slow : SlowHandler) (prog : List YarvInsn)
    (c : CVmState) : Option CVmState :=
  match cVmStepWithTrap slow prog c with
  | .ok c' => some c'
  | .error _ => none

/-- Abstract YARV return value: top of the abstract value stack. -/
def yarvReturnValue (y : YarvState) : Option Int :=
  match y.stack with
  | v :: _ => some v
  | [] => none

/-- Concrete C VM return value: top of the concrete stack segment. -/
def cVmReturnValue (c : CVmState) : Option Int :=
  if c.base < c.sp then
    memGet c.mem (c.sp - 1)
  else
    none

/-- Return value once the current program has reached its `leave` terminal pc. -/
def yarvLeaveReturnValue (prog : List YarvInsn) (y : YarvState) : Option Int :=
  if y.pc = prog.length then yarvReturnValue y else none

def cVmLeaveReturnValue (prog : List YarvInsn) (c : CVmState) : Option Int :=
  if c.pc = prog.length then cVmReturnValue c else none

/-- Iterated abstract YARV execution for exactly `k` steps. -/
def yarvRun (slow : SlowHandler) (prog : List YarvInsn) :
    Nat -> YarvState -> Option YarvState
  | 0, y => some y
  | k + 1, y =>
      match yarvStep slow prog y with
      | some y' => yarvRun slow prog k y'
      | none => none

/-- Iterated concrete C VM execution for exactly `k` steps. -/
def cVmRun (slow : SlowHandler) (prog : List YarvInsn) :
    Nat -> CVmState -> Option CVmState
  | 0, c => some c
  | k + 1, c =>
      match cVmStep slow prog c with
      | some c' => cVmRun slow prog k c'
      | none => none

-- ---------------------------------------------------------------------------
-- Memory and list helper lemmas
-- ---------------------------------------------------------------------------

theorem set_append_left (xs ys : List Int) (i : Nat) (v : Int)
    (h : i < xs.length) :
    (xs ++ ys).set i v = xs.set i v ++ ys := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xt ih =>
      cases i with
      | zero => simp
      | succ k =>
          have hk : k < xt.length := by simpa using h
          simp [List.set_cons_succ, ih k hk]

theorem set_append_right (xs ys : List Int) (j : Nat) (v : Int) :
    (xs ++ ys).set (xs.length + j) v = xs ++ ys.set j v := by
  induction xs with
  | nil => simp
  | cons x xt ih =>
      have hidx : (x :: xt).length + j = (xt.length + j) + 1 := by
        simp only [List.length_cons]
        omega
      rw [hidx]
      simp only [List.cons_append, List.set_cons_succ]
      rw [ih]

theorem memSet_lt (mem : List Int) (idx : Nat) (v : Int)
    (h : idx < mem.length) :
    memSet mem idx v = some (mem.set idx v) := by
  simp [memSet, h]

theorem memSet_eq_length (mem : List Int) (idx : Nat) (v : Int)
    (h : idx = mem.length) :
    memSet mem idx v = some (mem ++ [v]) := by
  simp [memSet, h]

theorem memSet_append_mid (xs ys : List Int) (i : Nat) (v : Int)
    (h : i < xs.length) :
    memSet (xs ++ ys) i v = some (xs.set i v ++ ys) := by
  have hlt : i < (xs ++ ys).length := by
    rw [List.length_append]
    omega
  rw [memSet_lt (xs ++ ys) i v hlt, set_append_left xs ys i v h]

theorem memSet_append_tail (xs : List Int) (y : Int) (ys : List Int) (v : Int) :
    memSet (xs ++ y :: ys) xs.length v = some (xs ++ v :: ys) := by
  have hlen : xs.length < (xs ++ y :: ys).length := by
    rw [List.length_append]
    simp
  rw [memSet_lt (xs ++ y :: ys) xs.length v hlen]
  have hset : (xs ++ y :: ys).set xs.length v = xs ++ (y :: ys).set 0 v := by
    have h := set_append_right xs (y :: ys) 0 v
    rwa [Nat.add_zero] at h
  rw [hset]
  simp

theorem memSet_append_right (xs ys : List Int) (j : Nat) (v : Int)
    (h : j < ys.length) :
    memSet (xs ++ ys) (xs.length + j) v = some (xs ++ ys.set j v) := by
  have hlt : xs.length + j < (xs ++ ys).length := by
    rw [List.length_append]
    omega
  rw [memSet_lt (xs ++ ys) (xs.length + j) v hlt, set_append_right xs ys j v]

theorem memGet_append_mid (xs ys : List Int) (j : Nat) :
    memGet (xs ++ ys) (xs.length + j) = ys[j]? := by
  unfold memGet
  induction xs with
  | nil => simp
  | cons x xt ih =>
      have hidx : (x :: xt).length + j = (xt.length + j) + 1 := by
        simp only [List.length_cons]
        omega
      rw [hidx]
      simp [ih]

theorem memGet_append_cons (xs ys : List Int) (v : Int) :
    memGet (xs ++ v :: ys) xs.length = some v := by
  unfold memGet
  induction xs with
  | nil => simp
  | cons x xt ih =>
      have hidx : (x :: xt).length = xt.length + 1 := rfl
      rw [hidx]
      simp

theorem memSet_some_length_le (mem : List Int) (idx : Nat) (v : Int)
    (mem' : List Int) (h : memSet mem idx v = some mem') :
    idx < mem'.length /\
    (mem'.length = mem.length \/ mem'.length = mem.length + 1) := by
  unfold memSet at h
  split at h
  case isTrue hlt =>
    simp only [Option.some.injEq] at h
    subst h
    constructor
    case left =>
      rw [List.length_set]
      exact hlt
    case right =>
      left
      rw [List.length_set]
  case isFalse hnot =>
    split at h
    case isTrue heq =>
      simp only [Option.some.injEq] at h
      subst h
      constructor
      case left =>
        rw [List.length_append]
        simp only [List.length_singleton]
        rw [heq]
        omega
      case right =>
        right
        rw [List.length_append]
        simp
    case isFalse hgt =>
      simp at h

-- ---------------------------------------------------------------------------
-- Concrete stack-invariant preservation
-- ---------------------------------------------------------------------------

theorem cPushValue_ok_spInvariant (c c' : CVmState) (v : Int)
    (hinv : spInvariant c) (h : cPushValue c v = .ok c') :
    spInvariant c' := by
  unfold cPushValue at h
  cases hset : memSet c.mem c.sp v with
  | none => simp [hset] at h
  | some mem' =>
      simp only [hset] at h
      simp only [Except.ok.injEq] at h
      subst c'
      obtain ⟨hlt, _⟩ := memSet_some_length_le _ _ _ _ hset
      rcases hinv with ⟨h1, h2, h3⟩
      unfold spInvariant
      dsimp only
      constructor
      case left => exact h1
      case right =>
        constructor
        case left => omega
        case right => omega

theorem cPopToLocal_ok_spInvariant (c c' : CVmState) (idx : Nat)
    (hinv : spInvariant c) (hne : c.base < c.sp)
    (h : cPopToLocal c idx = .ok c') :
    spInvariant c' := by
  unfold cPopToLocal at h
  cases hget : memGet c.mem (c.sp - 1) with
  | none => simp [hget] at h
  | some v =>
      simp only [hget] at h
      cases hset : memSet c.mem (c.ep + idx) v with
      | none => simp [hset] at h
      | some mem' =>
          simp only [hset] at h
          simp only [Except.ok.injEq] at h
          subst c'
          obtain ⟨_, hlen⟩ := memSet_some_length_le _ _ _ _ hset
          rcases hinv with ⟨h1, h2, h3⟩
          unfold spInvariant
          dsimp only
          constructor
          case left => exact h1
          case right =>
            constructor
            case left => omega
            case right =>
              cases hlen with
              | inl hEq => omega
              | inr hEq => omega

theorem cPop2Push_ok_spInvariant (c c' : CVmState) (result : Int)
    (hinv : spInvariant c) (hne : c.base + 2 <= c.sp)
    (h : cPop2Push c result = .ok c') :
    spInvariant c' := by
  unfold cPop2Push at h
  cases hset : memSet c.mem (c.sp - 2) result with
  | none => simp [hset] at h
  | some mem' =>
      simp only [hset] at h
      simp only [Except.ok.injEq] at h
      subst c'
      obtain ⟨hlt, hlen⟩ := memSet_some_length_le _ _ _ _ hset
      rcases hinv with ⟨h1, h2, h3⟩
      unfold spInvariant
      dsimp only
      constructor
      case left => exact h1
      case right =>
        constructor
        case left => omega
        case right =>
          cases hlen with
          | inl hEq => omega
          | inr hEq => omega

theorem cBranchUnlessPop_ok_spInvariant (c c' : CVmState) (cond : Int)
    (target : Nat) (hinv : spInvariant c) (hne : c.base < c.sp)
    (h : cBranchUnlessPop c cond target = .ok c') :
    spInvariant c' := by
  unfold cBranchUnlessPop at h
  simp only [Except.ok.injEq] at h
  subst c'
  rcases hinv with ⟨h1, h2, h3⟩
  unfold spInvariant
  dsimp only
  constructor
  case left => exact h1
  case right =>
    constructor
    case left =>
      have hlt := hne
      omega
    case right => omega

theorem cLeaveFrame_ok_spInvariant (c c' : CVmState) (v : Int) (progLen : Nat)
    (hinv : spInvariant c)
    (h : cLeaveFrame c v progLen = .ok c') :
    spInvariant c' := by
  unfold cLeaveFrame at h
  cases hset : memSet c.mem c.base v with
  | none => simp [hset] at h
  | some mem' =>
      simp only [hset] at h
      simp only [Except.ok.injEq] at h
      subst c'
      obtain ⟨hlt, _⟩ := memSet_some_length_le _ _ _ _ hset
      rcases hinv with ⟨h1, h2, h3⟩
      unfold spInvariant
      dsimp only
      constructor
      case left => exact h1
      case right =>
        constructor
        case left => omega
        case right => omega

theorem cVmStepWithTrap_ok_spInvariant
    (slow : SlowHandler) (prog : List YarvInsn) (c c' : CVmState)
    (hinv : spInvariant c)
    (h : cVmStepWithTrap slow prog c = .ok c') :
    spInvariant c' := by
  unfold cVmStepWithTrap at h
  cases hlook : prog[c.pc]? with
  | none => simp [hlook] at h
  | some insn =>
      simp only [hlook] at h
      cases insn with
      | putobject v =>
          exact cPushValue_ok_spInvariant c c' v hinv h
      | getlocal idx =>
          by_cases hidx : idx < c.base - c.ep
          · simp only [hidx] at h
            cases hget : memGet c.mem (c.ep + idx) with
            | none => simp [hget] at h
            | some v =>
                simp only [hget] at h
                exact cPushValue_ok_spInvariant c c' v hinv h
          · simp only [hidx] at h
            simp at h
      | setlocal idx =>
          by_cases hidx : idx < c.base - c.ep
          · simp only [hidx] at h
            by_cases hne : c.base < c.sp
            · simp only [hne] at h
              exact cPopToLocal_ok_spInvariant c c' idx hinv hne h
            · simp only [hne] at h
              simp at h
          · simp only [hidx] at h
            simp at h
      | opt_plus =>
          by_cases hne : c.sp < c.base + 2
          · simp only [hne] at h
            simp at h
          · simp only [hne] at h
            cases hget1 : memGet c.mem (c.sp - 2) with
            | none => simp [hget1] at h
            | some a =>
                simp only [hget1] at h
                cases hget2 : memGet c.mem (c.sp - 1) with
                | none => simp [hget2] at h
                | some b =>
                    simp only [hget2] at h
                    cases heval : evalBinary slow c.bopFlags (fun a b => a + b) a b with
                    | none => simp [heval] at h
                    | some r =>
                        simp only [heval] at h
                        have hne2 : c.base + 2 <= c.sp := by omega
                        exact cPop2Push_ok_spInvariant c c' r hinv hne2 h
      | opt_minus =>
          by_cases hne : c.sp < c.base + 2
          · simp only [hne] at h
            simp at h
          · simp only [hne] at h
            cases hget1 : memGet c.mem (c.sp - 2) with
            | none => simp [hget1] at h
            | some a =>
                simp only [hget1] at h
                cases hget2 : memGet c.mem (c.sp - 1) with
                | none => simp [hget2] at h
                | some b =>
                    simp only [hget2] at h
                    cases heval : evalBinary slow c.bopFlags (fun a b => a - b) a b with
                    | none => simp [heval] at h
                    | some r =>
                        simp only [heval] at h
                        have hne2 : c.base + 2 <= c.sp := by omega
                        exact cPop2Push_ok_spInvariant c c' r hinv hne2 h
      | opt_mult =>
          by_cases hne : c.sp < c.base + 2
          · simp only [hne] at h
            simp at h
          · simp only [hne] at h
            cases hget1 : memGet c.mem (c.sp - 2) with
            | none => simp [hget1] at h
            | some a =>
                simp only [hget1] at h
                cases hget2 : memGet c.mem (c.sp - 1) with
                | none => simp [hget2] at h
                | some b =>
                    simp only [hget2] at h
                    cases heval : evalBinary slow c.bopFlags (fun a b => a * b) a b with
                    | none => simp [heval] at h
                    | some r =>
                        simp only [heval] at h
                        have hne2 : c.base + 2 <= c.sp := by omega
                        exact cPop2Push_ok_spInvariant c c' r hinv hne2 h
      | opt_lt =>
          by_cases hne : c.sp < c.base + 2
          · simp only [hne] at h
            simp at h
          · simp only [hne] at h
            cases hget1 : memGet c.mem (c.sp - 2) with
            | none => simp [hget1] at h
            | some a =>
                simp only [hget1] at h
                cases hget2 : memGet c.mem (c.sp - 1) with
                | none => simp [hget2] at h
                | some b =>
                    simp only [hget2] at h
                    cases heval : evalBinary slow c.bopFlags
                        (fun a b => if a < b then (1 : Int) else 0) a b with
                    | none => simp [heval] at h
                    | some r =>
                        simp only [heval] at h
                        have hne2 : c.base + 2 <= c.sp := by omega
                        exact cPop2Push_ok_spInvariant c c' r hinv hne2 h
      | opt_eq =>
          by_cases hne : c.sp < c.base + 2
          · simp only [hne] at h
            simp at h
          · simp only [hne] at h
            cases hget1 : memGet c.mem (c.sp - 2) with
            | none => simp [hget1] at h
            | some a =>
                simp only [hget1] at h
                cases hget2 : memGet c.mem (c.sp - 1) with
                | none => simp [hget2] at h
                | some b =>
                    simp only [hget2] at h
                    cases heval : evalBinary slow c.bopFlags
                        (fun a b => if a = b then (1 : Int) else 0) a b with
                    | none => simp [heval] at h
                    | some r =>
                        simp only [heval] at h
                        have hne2 : c.base + 2 <= c.sp := by omega
                        exact cPop2Push_ok_spInvariant c c' r hinv hne2 h
      | branchunless target =>
          by_cases hne : c.base < c.sp
          · simp only [hne] at h
            cases hget : memGet c.mem (c.sp - 1) with
            | none => simp [hget] at h
            | some cond =>
                simp only [hget] at h
                exact cBranchUnlessPop_ok_spInvariant c c' cond target hinv hne h
          · simp only [hne] at h
            simp at h
      | jump target =>
          simp only [Except.ok.injEq] at h
          subst c'
          rcases hinv with ⟨h1, h2, h3⟩
          unfold spInvariant
          dsimp only
          exact And.intro h1 (And.intro h2 h3)
      | leave =>
          by_cases hne : c.base < c.sp
          · simp only [hne] at h
            cases hget : memGet c.mem (c.sp - 1) with
            | none => simp [hget] at h
            | some v =>
                simp only [hget] at h
                exact cLeaveFrame_ok_spInvariant c c' v prog.length hinv h
          · simp only [hne] at h
            simp at h

theorem c_vm_step_preserves_sp_invariant
    (slow : SlowHandler) (prog : List YarvInsn) (c c' : CVmState)
    (hinv : spInvariant c)
    (hstep : cVmStep slow prog c = some c') :
    spInvariant c' := by
  have hok : cVmStepWithTrap slow prog c = .ok c' := by
    unfold cVmStep at hstep
    cases htr : cVmStepWithTrap slow prog c with
    | ok s =>
        rw [htr] at hstep
        simp only [Option.some.injEq] at hstep
        subst hstep
        rfl
    | error e =>
        rw [htr] at hstep
        simp at hstep
  exact cVmStepWithTrap_ok_spInvariant slow prog c c' hinv hok

-- ---------------------------------------------------------------------------
-- Refinement helpers and step simulation theorems
-- ---------------------------------------------------------------------------

theorem memGet_append_prefix (xs ys : List Int) (j : Nat)
    (h : j < xs.length) :
    memGet (xs ++ ys) j = xs[j]? := by
  unfold memGet
  induction xs generalizing j with
  | nil => simp at h
  | cons x xt ih =>
      cases j with
      | zero => simp
      | succ k =>
          have hk : k < xt.length := by simpa using h
          simp only [List.cons_append, List.getElem?_cons_succ]
          exact ih k hk

theorem memGet_stack (pref locs seg suff : List Int) (j : Nat)
    (h : j < seg.length) :
    memGet (((pref ++ locs) ++ seg) ++ suff)
      ((pref ++ locs).length + j) = seg[j]? := by
  have hassoc : (((pref ++ locs) ++ seg) ++ suff) =
      (pref ++ locs) ++ (seg ++ suff) := by
    simp [List.append_assoc]
  rw [hassoc, memGet_append_mid]
  exact memGet_append_prefix seg suff j h

theorem memGet_locals (pref locs seg suff : List Int) (j : Nat)
    (h : j < locs.length) :
    memGet (((pref ++ locs) ++ seg) ++ suff) (pref.length + j) =
      locs[j]? := by
  have hassoc : (((pref ++ locs) ++ seg) ++ suff) =
      pref ++ ((locs ++ seg) ++ suff) := by
    simp [List.append_assoc]
  rw [hassoc, memGet_append_mid]
  have hassoc2 : (locs ++ seg) ++ suff = locs ++ (seg ++ suff) := by
    simp [List.append_assoc]
  rw [hassoc2]
  exact memGet_append_prefix locs (seg ++ suff) j h

theorem memSet_append_any (xs ys : List Int) (v : Int) :
    memSet (xs ++ ys) xs.length v = some (xs ++ v :: ys.tail) := by
  cases ys with
  | nil =>
      have h : xs ++ [] = xs := by simp
      rw [h]
      exact memSet_eq_length xs xs.length v rfl
  | cons y ys =>
      simpa using memSet_append_tail xs y ys v

theorem memSet_locals (pref locs seg suff : List Int) (v : Int)
    (idx : Nat) (hidx : idx < locs.length) :
    memSet (((pref ++ locs) ++ seg) ++ suff) (pref.length + idx) v =
      some (((pref ++ locs.set idx v) ++ seg) ++ suff) := by
  have hassoc : (((pref ++ locs) ++ seg) ++ suff) =
      pref ++ ((locs ++ seg) ++ suff) := by
    simp [List.append_assoc]
  rw [hassoc]
  have hlen : idx < ((locs ++ seg) ++ suff).length := by
    simp only [List.length_append]
    omega
  rw [memSet_append_right pref ((locs ++ seg) ++ suff) idx v hlen]
  congr 1
  have hassoc2 : (locs ++ seg) ++ suff = locs ++ (seg ++ suff) := by
    simp [List.append_assoc]
  rw [hassoc2, set_append_left locs (seg ++ suff) idx v hidx]
  simp [List.append_assoc]

theorem nat_add_succ_sub_one_sub (a b : Nat) :
    a + (b + 1) - 1 - a = b := by
  have h1 : a + (b + 1) - 1 = a + b := by
    rw [Nat.add_sub_assoc (by omega)]
    omega
  rw [h1, Nat.add_sub_cancel_left]

theorem sp_eq_base_add_len (base sp segLen : Nat)
    (hbase : base <= sp) (hlen : segLen = sp - base) :
    sp = base + segLen := by
  calc sp = (sp - base) + base := (Nat.sub_add_cancel hbase).symm
    _ = segLen + base := by rw [← hlen]
    _ = base + segLen := Nat.add_comm _ _

theorem refines_of_parts {c : CVmState} {y : YarvState}
    {pref locs seg suff : List Int}
    (hinv : spInvariant c) (hpc : c.pc = y.pc)
    (hbop : c.bopFlags = y.bopIntact)
    (hmem : c.mem = ((pref ++ locs) ++ seg) ++ suff)
    (hpref : pref.length = c.ep)
    (hlocs : locs.length = c.base - c.ep)
    (hseg : seg.length = c.sp - c.base)
    (hyloc : y.locals = locs)
    (hystack : y.stack.reverse = seg) : refines c y := by
  unfold refines
  exact ⟨hinv, hpc, hbop, pref, locs, seg, suff,
    hmem, hpref, hlocs, hseg, hyloc, hystack⟩

theorem refines_top_read (c : CVmState) (y : YarvState)
    (v : Int) (rest : List Int)
    (h : refines c y) (hstack : y.stack = v :: rest) :
    memGet c.mem (c.sp - 1) = some v := by
  obtain ⟨hinv, hpc, hbop, pref, locs, seg, suff,
    hmem, hpref, hlocs, hseg, hyloc, hystack⟩ := h
  have hsegEq : seg = rest.reverse ++ [v] := by
    rw [← hystack]
    simp [hstack, List.reverse_cons]
  have hbaseLen : (pref ++ locs).length = c.base := by
    rw [List.length_append, hpref, hlocs]
    rcases hinv with ⟨h1, h2, _⟩
    omega
  have hspEq : c.sp = c.base + seg.length := by
    rcases hinv with ⟨_, hbaseSp, _⟩
    omega
  have hspMinus : c.sp - 1 =
      (pref ++ locs).length + rest.reverse.length := by
    have hseglen : seg.length = rest.reverse.length + 1 := by
      rw [hsegEq]
      simp
    rw [hbaseLen, hspEq, hseglen]
    omega
  have hlt : rest.reverse.length < seg.length := by
    rw [hsegEq]
    simp
  rw [hmem, hspMinus, memGet_stack pref locs seg suff rest.reverse.length hlt]
  rw [hsegEq]
  have hget : (rest.reverse ++ [v])[rest.reverse.length]? = some v := by
    induction rest.reverse with
    | nil => simp
    | cons x xt ih =>
        simp only [List.cons_append, List.length_cons, List.getElem?_cons_succ]
        exact ih
  exact hget

theorem refines_bop_reads (c : CVmState) (y : YarvState)
    (a b : Int) (rest : List Int)
    (h : refines c y) (hstack : y.stack = b :: a :: rest) :
    memGet c.mem (c.sp - 2) = some a ∧
    memGet c.mem (c.sp - 1) = some b := by
  obtain ⟨hinv, hpc, hbop, pref, locs, seg, suff,
    hmem, hpref, hlocs, hseg, hyloc, hystack⟩ := h
  have hsegEq : seg = rest.reverse ++ [a, b] := by
    rw [← hystack]
    simp [hstack, List.reverse_cons, List.append_assoc]
  have hbaseLen : (pref ++ locs).length = c.base := by
    rw [List.length_append, hpref, hlocs]
    rcases hinv with ⟨h1, h2, _⟩
    omega
  have hspEq : c.sp = c.base + seg.length := by
    rcases hinv with ⟨_, hbaseSp, _⟩
    omega
  have hseglen : seg.length = rest.reverse.length + 2 := by
    rw [hsegEq]
    simp
  have hsp2 : c.sp - 2 =
      (pref ++ locs).length + rest.reverse.length := by
    rw [hbaseLen, hspEq, hseglen]
    omega
  have hsp1 : c.sp - 1 =
      (pref ++ locs).length + (rest.reverse.length + 1) := by
    rw [hbaseLen, hspEq, hseglen]
    omega
  have hlt0 : rest.reverse.length < seg.length := by
    rw [hsegEq]
    simp
  have hlt1 : rest.reverse.length + 1 < seg.length := by
    rw [hsegEq]
    simp
  constructor
  · rw [hmem, hsp2, memGet_stack pref locs seg suff rest.reverse.length hlt0]
    rw [hsegEq]
    have hget : (rest.reverse ++ [a, b])[rest.reverse.length]? = some a := by
      induction rest.reverse with
      | nil => simp
      | cons x xt ih =>
          simp only [List.cons_append, List.length_cons, List.getElem?_cons_succ]
          exact ih
    exact hget
  · rw [hmem, hsp1,
      memGet_stack pref locs seg suff (rest.reverse.length + 1) hlt1]
    rw [hsegEq]
    have hget : (rest.reverse ++ [a, b])[rest.reverse.length + 1]? =
        some b := by
      induction rest.reverse with
      | nil => simp
      | cons x xt ih =>
          simp only [List.cons_append, List.length_cons, List.getElem?_cons_succ]
          have hlen : xt.length + 1 = (x :: xt).length := by simp
          exact ih
    exact hget

theorem refines_local_get (c : CVmState) (y : YarvState) (idx : Nat)
    (h : refines c y) (hidx : idx < c.base - c.ep) :
    memGet c.mem (c.ep + idx) = y.locals[idx]? := by
  obtain ⟨hinv, hpc, hbop, pref, locs, seg, suff,
    hmem, hpref, hlocs, hseg, hyloc, hystack⟩ := h
  have hidxLocs : idx < locs.length := by
    rw [hlocs]
    exact hidx
  have hidxEq : c.ep + idx = pref.length + idx := by rw [hpref]
  rw [hmem, hidxEq, memGet_locals pref locs seg suff idx hidxLocs]
  rw [hyloc]

theorem cPushValue_refines (c c' : CVmState) (y : YarvState) (v : Int)
    (h : refines c y) (hpush : cPushValue c v = .ok c') :
    refines c' { y with stack := v :: y.stack, pc := y.pc + 1 } := by
  obtain ⟨hinv, hpc, hbop, pref, locs, seg, suff,
    hmem, hpref, hlocs, hseg, hyloc, hystack⟩ := h
  have hrel : refines c y := ⟨hinv, hpc, hbop, pref, locs, seg, suff,
    hmem, hpref, hlocs, hseg, hyloc, hystack⟩
  have hinv' : spInvariant c' :=
    cPushValue_ok_spInvariant c c' v hinv hpush
  unfold cPushValue at hpush
  cases hset : memSet c.mem c.sp v with
  | none => simp [hset] at hpush
  | some mem' =>
      simp only [hset] at hpush
      simp only [Except.ok.injEq] at hpush
      subst c'
      have hspLen : c.sp = (pref ++ locs ++ seg).length := by
        simp only [List.length_append, hpref, hlocs, hseg]
        rcases hinv with ⟨h1, h2, h3⟩
        omega
      have hmemEq : c.mem = (pref ++ locs ++ seg) ++ suff := by
        simpa [List.append_assoc] using hmem
      have hsetVal : memSet c.mem c.sp v =
          some ((pref ++ locs ++ seg) ++ v :: suff.tail) := by
        rw [hmemEq, hspLen]
        exact memSet_append_any (pref ++ locs ++ seg) suff v
      rw [hsetVal] at hset
      simp only [Option.some.injEq] at hset
      subst mem'
      refine refines_of_parts (pref := pref) (locs := locs)
        (seg := seg ++ [v]) (suff := suff.tail) ?_ ?_ hbop ?_ hpref hlocs ?_ ?_ ?_
      · exact hinv'
      · simp [hpc]
      · simp [List.append_assoc]
      · simp only [List.length_append, List.length_singleton, hseg]
        have hbaseSp : c.base <= c.sp := hinv.2.1
        omega
      · simpa using hyloc
      · simp [List.reverse_cons, hystack]

theorem cPopToLocal_refines (c c' : CVmState) (y : YarvState)
    (idx : Nat) (v : Int) (rest : List Int)
    (h : refines c y) (hstack : y.stack = v :: rest)
    (hidx : idx < y.locals.length)
    (hpop : cPopToLocal c idx = .ok c') :
    refines c' { y with stack := rest, locals := y.locals.set idx v, pc := y.pc + 1 } := by
  obtain ⟨hinv, hpc, hbop, pref, locs, seg, suff,
    hmem, hpref, hlocs, hseg, hyloc, hystack⟩ := h
  have hsegEq : seg = rest.reverse ++ [v] := by
    rw [← hystack]
    simp [hstack, List.reverse_cons]
  have hbaseLen : (pref ++ locs).length = c.base := by
    rw [List.length_append, hpref, hlocs]
    rcases hinv with ⟨h1, h2, _⟩
    omega
  have hseglen : seg.length = rest.reverse.length + 1 := by
    rw [hsegEq]
    simp
  have hne : c.base < c.sp := by
    rcases hinv with ⟨_, hbaseSp, _⟩
    omega
  have hinv' : spInvariant c' :=
    cPopToLocal_ok_spInvariant c c' idx hinv hne hpop
  have hidxLocs : idx < locs.length := by
    rw [← hyloc]
    exact hidx
  have htop : memGet c.mem (c.sp - 1) = some v :=
    refines_top_read c y v rest ⟨hinv, hpc, hbop, pref, locs, seg, suff,
      hmem, hpref, hlocs, hseg, hyloc, hystack⟩ hstack
  have hsetEq : memSet c.mem (c.ep + idx) v =
      some (((pref ++ locs.set idx v) ++ seg) ++ suff) := by
    have hidxEq : c.ep + idx = pref.length + idx := by rw [hpref]
    rw [hmem, hidxEq]
    exact memSet_locals pref locs seg suff v idx hidxLocs
  unfold cPopToLocal at hpop
  simp only [htop] at hpop
  simp only [hsetEq] at hpop
  simp only [Except.ok.injEq] at hpop
  subst c'
  refine refines_of_parts (pref := pref) (locs := locs.set idx v)
    (seg := rest.reverse) (suff := v :: suff) ?_ ?_ hbop ?_ ?_ ?_ ?_ ?_ ?_
  · exact hinv'
  · simp [hpc]
  · simp [hsegEq, List.append_assoc]
  · exact hpref
  · simp only [List.length_set]
    exact hlocs
  · have hOld : rest.reverse.length + 1 = c.sp - c.base := by
      rw [← hseglen]
      exact hseg
    have hspEq : c.sp = c.base + (rest.reverse.length + 1) :=
      sp_eq_base_add_len c.base c.sp (rest.reverse.length + 1)
        (Nat.le_of_lt hne) hOld
    rw [hspEq]
    simp [List.length_reverse]
  · rw [hyloc]
  · rfl

theorem cPop2Push_refines (c c' : CVmState) (y : YarvState)
    (a b result : Int) (rest : List Int)
    (h : refines c y) (hstack : y.stack = b :: a :: rest)
    (hpop : cPop2Push c result = .ok c') :
    refines c' { y with stack := result :: rest, pc := y.pc + 1 } := by
  obtain ⟨hinv, hpc, hbop, pref, locs, seg, suff,
    hmem, hpref, hlocs, hseg, hyloc, hystack⟩ := h
  have hsegEq : seg = rest.reverse ++ [a, b] := by
    rw [← hystack]
    simp [hstack, List.reverse_cons, List.append_assoc]
  have hbaseLen : (pref ++ locs).length = c.base := by
    rw [List.length_append, hpref, hlocs]
    rcases hinv with ⟨h1, h2, _⟩
    omega
  have hseglen : seg.length = rest.reverse.length + 2 := by
    rw [hsegEq]
    simp
  have hne : c.base + 2 <= c.sp := by
    rcases hinv with ⟨_, hbaseSp, _⟩
    omega
  have hinv' : spInvariant c' :=
    cPop2Push_ok_spInvariant c c' result hinv hne hpop
  have hsp2 : c.sp - 2 = ((pref ++ locs) ++ rest.reverse).length := by
    rw [List.length_append, hbaseLen]
    rcases hinv with ⟨_, hbaseSp, _⟩
    omega
  have hmemReduced : c.mem =
      ((pref ++ locs) ++ rest.reverse) ++ (a :: b :: suff) := by
    rw [hmem, hsegEq]
    simp [List.append_assoc]
  have hsetVal : memSet c.mem (c.sp - 2) result =
      some (((pref ++ locs) ++ rest.reverse) ++ result :: b :: suff) := by
    rw [hmemReduced, hsp2]
    exact memSet_append_tail ((pref ++ locs) ++ rest.reverse) a (b :: suff) result
  unfold cPop2Push at hpop
  rw [hsetVal] at hpop
  simp only [Except.ok.injEq] at hpop
  subst c'
  refine refines_of_parts (pref := pref) (locs := locs)
    (seg := rest.reverse ++ [result]) (suff := b :: suff)
    ?_ ?_ hbop ?_ hpref hlocs ?_ ?_ ?_
  · exact hinv'
  · simp [hpc]
  · simp [List.append_assoc]
  · simp only [List.length_append, List.length_singleton]
    have hOld : rest.reverse.length + 2 = c.sp - c.base := by
      rw [← hseglen]
      exact hseg
    rcases hinv with ⟨_, hbaseSp, _⟩
    omega
  · simpa using hyloc
  · simp [List.reverse_cons]

theorem cBranchUnlessPop_refines (c c' : CVmState) (y : YarvState)
    (cond : Int) (rest : List Int) (target : Nat)
    (h : refines c y) (hstack : y.stack = cond :: rest)
    (hbr : cBranchUnlessPop c cond target = .ok c') :
    refines c' { y with stack := rest, pc := if cond = 0 then target else y.pc + 1 } := by
  obtain ⟨hinv, hpc, hbop, pref, locs, seg, suff,
    hmem, hpref, hlocs, hseg, hyloc, hystack⟩ := h
  have hsegEq : seg = rest.reverse ++ [cond] := by
    rw [← hystack]
    simp [hstack, List.reverse_cons]
  have hseglen : seg.length = rest.reverse.length + 1 := by
    rw [hsegEq]
    simp
  have hbaseLen : (pref ++ locs).length = c.base := by
    rw [List.length_append, hpref, hlocs]
    rcases hinv with ⟨h1, h2, _⟩
    omega
  have hne : c.base < c.sp := by
    rcases hinv with ⟨_, hbaseSp, _⟩
    omega
  have hinv' : spInvariant c' :=
    cBranchUnlessPop_ok_spInvariant c c' cond target hinv hne hbr
  unfold cBranchUnlessPop at hbr
  simp only [Except.ok.injEq] at hbr
  subst c'
  refine refines_of_parts (pref := pref) (locs := locs)
    (seg := rest.reverse) (suff := cond :: suff)
    ?_ ?_ hbop ?_ hpref hlocs ?_ ?_ ?_
  · exact hinv'
  · simp [hpc]
  · rw [hmem, hsegEq]
    simp [List.append_assoc]
  · have hOld : rest.reverse.length + 1 = c.sp - c.base := by
      rw [← hseglen]
      exact hseg
    have hspEq : c.sp = c.base + (rest.reverse.length + 1) :=
      sp_eq_base_add_len c.base c.sp (rest.reverse.length + 1)
        (Nat.le_of_lt hne) hOld
    rw [hspEq]
    simp [List.length_reverse]
  · simpa using hyloc
  · rfl

theorem cLeaveFrame_refines (c c' : CVmState) (y : YarvState)
    (v : Int) (rest : List Int) (progLen : Nat)
    (h : refines c y) (hstack : y.stack = v :: rest)
    (hleave : cLeaveFrame c v progLen = .ok c') :
    refines c' { y with stack := [v], pc := progLen } := by
  obtain ⟨hinv, hpc, hbop, pref, locs, seg, suff,
    hmem, hpref, hlocs, hseg, hyloc, hystack⟩ := h
  have hsegEq : seg = rest.reverse ++ [v] := by
    rw [← hystack]
    simp [hstack, List.reverse_cons]
  have hbaseLen : (pref ++ locs).length = c.base := by
    rw [List.length_append, hpref, hlocs]
    rcases hinv with ⟨h1, h2, _⟩
    omega
  have hinv' : spInvariant c' :=
    cLeaveFrame_ok_spInvariant c c' v progLen hinv hleave
  have hsegNonempty : seg != [] := by
    rw [hsegEq]
    simp
  have htail : (seg ++ suff).tail = seg.tail ++ suff := by
    cases seg with
    | nil => simp at hsegNonempty
    | cons x xs => simp
  have hsetVal : memSet c.mem c.base v =
      some ((pref ++ locs) ++ v :: (seg.tail ++ suff)) := by
    have hassoc : c.mem = (pref ++ locs) ++ (seg ++ suff) := by
      rw [hmem]
      simp [List.append_assoc]
    rw [hassoc, ← hbaseLen]
    have h := memSet_append_any (pref ++ locs) (seg ++ suff) v
    rw [htail] at h
    exact h
  unfold cLeaveFrame at hleave
  rw [hsetVal] at hleave
  simp only [Except.ok.injEq] at hleave
  subst c'
  refine refines_of_parts (pref := pref) (locs := locs)
    (seg := [v]) (suff := seg.tail ++ suff)
    ?_ ?_ hbop ?_ hpref hlocs ?_ ?_ ?_
  · exact hinv'
  · rfl
  · simp [List.append_assoc]
  · simp only [List.length_singleton]
    omega
  · simpa using hyloc
  · rfl

theorem cVmStep_some_ok (slow : SlowHandler) (prog : List YarvInsn)
    (c c' : CVmState)
    (h : cVmStep slow prog c = some c') :
    cVmStepWithTrap slow prog c = .ok c' := by
  unfold cVmStep at h
  cases htr : cVmStepWithTrap slow prog c with
  | ok s =>
      rw [htr] at h
      simp only [Option.some.injEq] at h
      subst h
      rfl
  | error e =>
      rw [htr] at h
      simp at h

theorem c_vm_insn_refines_yarv_step
    (slow : SlowHandler) (prog : List YarvInsn) (c c' : CVmState)
    (y : YarvState)
    (h : refines c y)
    (hstep : cVmStep slow prog c = some c') :
    Exists (fun (y' : YarvState) =>
      yarvStep slow prog y = some y' /\ refines c' y') := by
  have hrel : refines c y := h
  obtain ⟨hinv, hpc, hbop, pref, locs, seg, suff,
    hmem, hpref, hlocs, hseg, hyloc, hystack⟩ := h
  have hok : cVmStepWithTrap slow prog c = .ok c' :=
    cVmStep_some_ok slow prog c c' hstep
  unfold cVmStepWithTrap at hok
  cases hlook : prog[c.pc]? with
  | none => simp [hlook] at hok
  | some insn =>
      simp only [hlook] at hok
      have hlookY : prog[y.pc]? = some insn := by
        rw [← hpc]
        exact hlook
      cases insn with
      | putobject v =>
          have hpush : cPushValue c v = .ok c' := hok
          have hy' : refines c' { y with stack := v :: y.stack, pc := y.pc + 1 } := cPushValue_refines c c' y v hrel hpush
          refine ⟨{ y with stack := v :: y.stack, pc := y.pc + 1 }, ?_, hy'⟩
          simp [yarvStep, hlookY]
      | getlocal idx =>
          by_cases hidx : idx < c.base - c.ep
          · simp only [hidx] at hok
            cases hget : memGet c.mem (c.ep + idx) with
            | none => simp [hget] at hok
            | some v =>
                simp only [hget] at hok
                have hpush : cPushValue c v = .ok c' := hok
                have haux : refines c' { y with stack := v :: y.stack, pc := y.pc + 1 } :=
                  cPushValue_refines c c' y v hrel hpush
                have hlocalEq := refines_local_get c y idx hrel hidx
                have hgetY : y.locals[idx]? = some v := by
                  rw [← hlocalEq]
                  exact hget
                refine ⟨{ y with stack := v :: y.stack, pc := y.pc + 1 }, ?_, haux⟩
                simp [yarvStep, hlookY, hgetY]
          · simp only [hidx] at hok
            simp at hok
      | setlocal idx =>
          by_cases hidx : idx < c.base - c.ep
          · simp only [hidx] at hok
            by_cases hne : c.base < c.sp
            · simp only [hne] at hok
              cases hst : y.stack with
              | nil =>
                  exfalso
                  have hsegNil : seg = [] := by
                    rw [← hystack]
                    simp [hst]
                  have hsegZero : seg.length = 0 := by simp [hsegNil]
                  rw [hseg] at hsegZero
                  rcases hinv with ⟨_, hbaseSp, _⟩
                  omega
              | cons v rest =>
                  have hidxY : idx < y.locals.length := by
                    rw [hyloc, hlocs]
                    exact hidx
                  have haux : refines c' { y with stack := rest, locals := y.locals.set idx v, pc := y.pc + 1 } :=
                    cPopToLocal_refines c c' y idx v rest hrel hst hidxY hok
                  refine ⟨{ y with stack := rest, locals := y.locals.set idx v, pc := y.pc + 1 }, ?_, haux⟩
                  simp [yarvStep, hlookY, hst, hidxY]
            · simp only [hne] at hok
              simp at hok
          · simp only [hidx] at hok
            simp at hok
      | opt_plus =>
          by_cases hne : c.sp < c.base + 2
          · simp only [hne] at hok
            simp at hok
          · simp only [hne] at hok
            cases hget1 : memGet c.mem (c.sp - 2) with
            | none => simp [hget1] at hok
            | some a =>
                simp only [hget1] at hok
                cases hget2 : memGet c.mem (c.sp - 1) with
                | none => simp [hget2] at hok
                | some b =>
                    simp only [hget2] at hok
                    cases heval : evalBinary slow c.bopFlags
                        (fun a b => a + b) a b with
                    | none => simp [heval] at hok
                    | some r =>
                        simp only [heval] at hok
                        cases hst : y.stack with
                        | nil =>
                            exfalso
                            have hspge : c.base + 2 <= c.sp := by omega
                            have hsegNil : seg = [] := by
                              rw [← hystack]
                              simp [hst]
                            have hsegZero : seg.length = 0 := by
                              simp [hsegNil]
                            rw [hseg] at hsegZero
                            omega
                        | cons b' t1 =>
                            cases t1 with
                            | nil =>
                                exfalso
                                have hspge : c.base + 2 <= c.sp := by omega
                                have hsegOne : seg.length = 1 := by
                                  rw [← hystack]
                                  simp [hst]
                                rw [hseg] at hsegOne
                                omega
                            | cons a' rest =>
                                have hreads :=
                                  refines_bop_reads c y a' b' rest hrel hst
                                have haEq : a = a' := by
                                  rw [hget1] at hreads
                                  exact Option.some.inj hreads.1
                                have hbEq : b = b' := by
                                  rw [hget2] at hreads
                                  exact Option.some.inj hreads.2
                                have heval' : evalBinary slow y.bopIntact
                                    (fun a b => a + b) a' b' = some r := by
                                  rw [← hbop, ← haEq, ← hbEq]
                                  exact heval
                                have haux : refines c' { y with
                                    stack := r :: rest, pc := y.pc + 1 } :=
                                  cPop2Push_refines c c' y a' b' r rest
                                    hrel hst hok
                                refine ⟨{ y with stack := r :: rest, pc := y.pc + 1 }, ?_, haux⟩
                                simp [yarvStep, hlookY, hst, heval']
      | opt_minus =>
          by_cases hne : c.sp < c.base + 2
          · simp only [hne] at hok
            simp at hok
          · simp only [hne] at hok
            cases hget1 : memGet c.mem (c.sp - 2) with
            | none => simp [hget1] at hok
            | some a =>
                simp only [hget1] at hok
                cases hget2 : memGet c.mem (c.sp - 1) with
                | none => simp [hget2] at hok
                | some b =>
                    simp only [hget2] at hok
                    cases heval : evalBinary slow c.bopFlags
                        (fun a b => a - b) a b with
                    | none => simp [heval] at hok
                    | some r =>
                        simp only [heval] at hok
                        cases hst : y.stack with
                        | nil =>
                            exfalso
                            have hspge : c.base + 2 <= c.sp := by omega
                            have hsegNil : seg = [] := by
                              rw [← hystack]
                              simp [hst]
                            have hsegZero : seg.length = 0 := by
                              simp [hsegNil]
                            rw [hseg] at hsegZero
                            omega
                        | cons b' t1 =>
                            cases t1 with
                            | nil =>
                                exfalso
                                have hspge : c.base + 2 <= c.sp := by omega
                                have hsegOne : seg.length = 1 := by
                                  rw [← hystack]
                                  simp [hst]
                                rw [hseg] at hsegOne
                                omega
                            | cons a' rest =>
                                have hreads :=
                                  refines_bop_reads c y a' b' rest hrel hst
                                have haEq : a = a' := by
                                  rw [hget1] at hreads
                                  exact Option.some.inj hreads.1
                                have hbEq : b = b' := by
                                  rw [hget2] at hreads
                                  exact Option.some.inj hreads.2
                                have heval' : evalBinary slow y.bopIntact
                                    (fun a b => a - b) a' b' = some r := by
                                  rw [← hbop, ← haEq, ← hbEq]
                                  exact heval
                                have haux : refines c' { y with
                                    stack := r :: rest, pc := y.pc + 1 } :=
                                  cPop2Push_refines c c' y a' b' r rest
                                    hrel hst hok
                                refine ⟨{ y with stack := r :: rest, pc := y.pc + 1 }, ?_, haux⟩
                                simp [yarvStep, hlookY, hst, heval']
      | opt_mult =>
          by_cases hne : c.sp < c.base + 2
          · simp only [hne] at hok
            simp at hok
          · simp only [hne] at hok
            cases hget1 : memGet c.mem (c.sp - 2) with
            | none => simp [hget1] at hok
            | some a =>
                simp only [hget1] at hok
                cases hget2 : memGet c.mem (c.sp - 1) with
                | none => simp [hget2] at hok
                | some b =>
                    simp only [hget2] at hok
                    cases heval : evalBinary slow c.bopFlags
                        (fun a b => a * b) a b with
                    | none => simp [heval] at hok
                    | some r =>
                        simp only [heval] at hok
                        cases hst : y.stack with
                        | nil =>
                            exfalso
                            have hspge : c.base + 2 <= c.sp := by omega
                            have hsegNil : seg = [] := by
                              rw [← hystack]
                              simp [hst]
                            have hsegZero : seg.length = 0 := by
                              simp [hsegNil]
                            rw [hseg] at hsegZero
                            omega
                        | cons b' t1 =>
                            cases t1 with
                            | nil =>
                                exfalso
                                have hspge : c.base + 2 <= c.sp := by omega
                                have hsegOne : seg.length = 1 := by
                                  rw [← hystack]
                                  simp [hst]
                                rw [hseg] at hsegOne
                                omega
                            | cons a' rest =>
                                have hreads :=
                                  refines_bop_reads c y a' b' rest hrel hst
                                have haEq : a = a' := by
                                  rw [hget1] at hreads
                                  exact Option.some.inj hreads.1
                                have hbEq : b = b' := by
                                  rw [hget2] at hreads
                                  exact Option.some.inj hreads.2
                                have heval' : evalBinary slow y.bopIntact
                                    (fun a b => a * b) a' b' = some r := by
                                  rw [← hbop, ← haEq, ← hbEq]
                                  exact heval
                                have haux : refines c' { y with
                                    stack := r :: rest, pc := y.pc + 1 } :=
                                  cPop2Push_refines c c' y a' b' r rest
                                    hrel hst hok
                                refine ⟨{ y with stack := r :: rest, pc := y.pc + 1 }, ?_, haux⟩
                                simp [yarvStep, hlookY, hst, heval']
      | opt_lt =>
          by_cases hne : c.sp < c.base + 2
          · simp only [hne] at hok
            simp at hok
          · simp only [hne] at hok
            cases hget1 : memGet c.mem (c.sp - 2) with
            | none => simp [hget1] at hok
            | some a =>
                simp only [hget1] at hok
                cases hget2 : memGet c.mem (c.sp - 1) with
                | none => simp [hget2] at hok
                | some b =>
                    simp only [hget2] at hok
                    cases heval : evalBinary slow c.bopFlags
                        (fun a b => if a < b then (1 : Int) else 0) a b with
                    | none => simp [heval] at hok
                    | some r =>
                        simp only [heval] at hok
                        cases hst : y.stack with
                        | nil =>
                            exfalso
                            have hspge : c.base + 2 <= c.sp := by omega
                            have hsegNil : seg = [] := by
                              rw [← hystack]
                              simp [hst]
                            have hsegZero : seg.length = 0 := by
                              simp [hsegNil]
                            rw [hseg] at hsegZero
                            omega
                        | cons b' t1 =>
                            cases t1 with
                            | nil =>
                                exfalso
                                have hspge : c.base + 2 <= c.sp := by omega
                                have hsegOne : seg.length = 1 := by
                                  rw [← hystack]
                                  simp [hst]
                                rw [hseg] at hsegOne
                                omega
                            | cons a' rest =>
                                have hreads :=
                                  refines_bop_reads c y a' b' rest hrel hst
                                have haEq : a = a' := by
                                  rw [hget1] at hreads
                                  exact Option.some.inj hreads.1
                                have hbEq : b = b' := by
                                  rw [hget2] at hreads
                                  exact Option.some.inj hreads.2
                                have heval' : evalBinary slow y.bopIntact
                                    (fun a b => if a < b then (1 : Int) else 0)
                                    a' b' = some r := by
                                  rw [← hbop, ← haEq, ← hbEq]
                                  exact heval
                                have haux : refines c' { y with
                                    stack := r :: rest, pc := y.pc + 1 } :=
                                  cPop2Push_refines c c' y a' b' r rest
                                    hrel hst hok
                                refine ⟨{ y with stack := r :: rest, pc := y.pc + 1 }, ?_, haux⟩
                                simp [yarvStep, hlookY, hst, heval']
      | opt_eq =>
          by_cases hne : c.sp < c.base + 2
          · simp only [hne] at hok
            simp at hok
          · simp only [hne] at hok
            cases hget1 : memGet c.mem (c.sp - 2) with
            | none => simp [hget1] at hok
            | some a =>
                simp only [hget1] at hok
                cases hget2 : memGet c.mem (c.sp - 1) with
                | none => simp [hget2] at hok
                | some b =>
                    simp only [hget2] at hok
                    cases heval : evalBinary slow c.bopFlags
                        (fun a b => if a = b then (1 : Int) else 0) a b with
                    | none => simp [heval] at hok
                    | some r =>
                        simp only [heval] at hok
                        cases hst : y.stack with
                        | nil =>
                            exfalso
                            have hspge : c.base + 2 <= c.sp := by omega
                            have hsegNil : seg = [] := by
                              rw [← hystack]
                              simp [hst]
                            have hsegZero : seg.length = 0 := by
                              simp [hsegNil]
                            rw [hseg] at hsegZero
                            omega
                        | cons b' t1 =>
                            cases t1 with
                            | nil =>
                                exfalso
                                have hspge : c.base + 2 <= c.sp := by omega
                                have hsegOne : seg.length = 1 := by
                                  rw [← hystack]
                                  simp [hst]
                                rw [hseg] at hsegOne
                                omega
                            | cons a' rest =>
                                have hreads :=
                                  refines_bop_reads c y a' b' rest hrel hst
                                have haEq : a = a' := by
                                  rw [hget1] at hreads
                                  exact Option.some.inj hreads.1
                                have hbEq : b = b' := by
                                  rw [hget2] at hreads
                                  exact Option.some.inj hreads.2
                                have heval' : evalBinary slow y.bopIntact
                                    (fun a b => if a = b then (1 : Int) else 0)
                                    a' b' = some r := by
                                  rw [← hbop, ← haEq, ← hbEq]
                                  exact heval
                                have haux : refines c' { y with
                                    stack := r :: rest, pc := y.pc + 1 } :=
                                  cPop2Push_refines c c' y a' b' r rest
                                    hrel hst hok
                                refine ⟨{ y with stack := r :: rest, pc := y.pc + 1 }, ?_, haux⟩
                                simp [yarvStep, hlookY, hst, heval']
      | branchunless target =>
          by_cases hne : c.base < c.sp
          · simp only [hne] at hok
            cases hget : memGet c.mem (c.sp - 1) with
            | none => simp [hget] at hok
            | some cond =>
                simp only [hget] at hok
                cases hst : y.stack with
                | nil =>
                    exfalso
                    have hsegNil : seg = [] := by
                      rw [← hystack]
                      simp [hst]
                    have hsegZero : seg.length = 0 := by simp [hsegNil]
                    rw [hseg] at hsegZero
                    rcases hinv with ⟨_, hbaseSp, _⟩
                    omega
                | cons cond' rest =>
                    have htop : memGet c.mem (c.sp - 1) = some cond' :=
                      refines_top_read c y cond' rest hrel hst
                    have hcondEq : cond = cond' := by
                      rw [hget] at htop
                      exact Option.some.inj htop
                    rw [hcondEq] at hok
                    have haux : refines c' { y with stack := rest, pc := if cond' = 0 then target else y.pc + 1 } :=
                      cBranchUnlessPop_refines c c' y cond' rest target
                        hrel hst hok
                    refine ⟨{ y with stack := rest, pc := if cond' = 0 then target else y.pc + 1 },
                      ?_, haux⟩
                    simp [yarvStep, hlookY, hst]
          · simp only [hne] at hok
            simp at hok
      | jump target =>
          simp only [Except.ok.injEq] at hok
          subst c'
          have hinv' : spInvariant { c with pc := target } := by
            simpa [spInvariant] using hinv
          have hy' : refines { c with pc := target }
              { y with pc := target } :=
            refines_of_parts (pref := pref) (locs := locs)
              (seg := seg) (suff := suff)
              hinv' rfl hbop hmem hpref hlocs hseg hyloc hystack
          refine ⟨{ y with pc := target }, ?_, hy'⟩
          simp [yarvStep, hlookY]
      | leave =>
          by_cases hne : c.base < c.sp
          · simp only [hne] at hok
            cases hget : memGet c.mem (c.sp - 1) with
            | none => simp [hget] at hok
            | some v =>
                simp only [hget] at hok
                cases hst : y.stack with
                | nil =>
                    exfalso
                    have hsegNil : seg = [] := by
                      rw [← hystack]
                      simp [hst]
                    have hsegZero : seg.length = 0 := by simp [hsegNil]
                    rw [hseg] at hsegZero
                    rcases hinv with ⟨_, hbaseSp, _⟩
                    omega
                | cons v' rest =>
                    have htop : memGet c.mem (c.sp - 1) = some v' :=
                      refines_top_read c y v' rest hrel hst
                    have hvEq : v = v' := by
                      rw [hget] at htop
                      exact Option.some.inj htop
                    rw [hvEq] at hok
                    have haux : refines c' { y with stack := [v'], pc := prog.length } :=
                      cLeaveFrame_refines c c' y v' rest prog.length
                        hrel hst hok
                    refine ⟨{ y with stack := [v'], pc := prog.length }, ?_, haux⟩
                    simp [yarvStep, hlookY, hst]
          · simp only [hne] at hok
            simp at hok

theorem c_vm_run_refines_yarv_run
    (slow : SlowHandler) (prog : List YarvInsn) :
    forall (k : Nat) (c : CVmState) (y : YarvState) (c' : CVmState),
      refines c y ->
      cVmRun slow prog k c = some c' ->
      Exists (fun (y' : YarvState) =>
        yarvRun slow prog k y = some y' /\ refines c' y') := by
  intro k
  induction k with
  | zero =>
      intro c y c' hrel hrun
      have hc : c = c' := by
        unfold cVmRun at hrun
        exact Option.some.inj hrun
      subst c'
      exact ⟨y, by unfold yarvRun; rfl, hrel⟩
  | succ k ih =>
      intro c y c' hrel hrun
      unfold cVmRun at hrun
      cases hstep : cVmStep slow prog c with
      | none => simp [hstep] at hrun
      | some cs =>
          simp only [hstep] at hrun
          obtain ⟨ys, hystep, hrefs⟩ :=
            c_vm_insn_refines_yarv_step slow prog c cs y hrel hstep
          obtain ⟨y', hyrun, hrefc'⟩ := ih cs ys c' hrefs hrun
          refine ⟨y', ?_, hrefc'⟩
          unfold yarvRun
          rw [hystep]
          exact hyrun

theorem c_vm_bop_fallback_preserves_refinement
    (slow : SlowHandler) (prog : List YarvInsn) (c c' : CVmState)
    (y : YarvState) (a b r : Int) (rest : List Int)
    (h : refines c y)
    (hpc : prog[c.pc]? = some .opt_plus)
    (hstack : y.stack = b :: a :: rest)
    (hbop : c.bopFlags = false)
    (hslow : slow a b = some r)
    (hstep : cVmStepWithTrap slow prog c = .ok c') :
    Exists (fun (y' : YarvState) =>
      yarvStep slow prog y = some y' /\ refines c' y' /\
      y'.stack = r :: rest /\ y'.pc = y.pc + 1) := by
  have hstepOpt : cVmStep slow prog c = some c' := by
    unfold cVmStep
    rw [hstep]
  obtain ⟨y', hy', href⟩ :=
    c_vm_insn_refines_yarv_step slow prog c c' y h hstepOpt
  have hpcY : c.pc = y.pc := h.2.1
  have hbopY : c.bopFlags = y.bopIntact := h.2.2.1
  have hlookY : prog[y.pc]? = some .opt_plus := by
    rw [← hpcY]
    exact hpc
  have hyIntactFalse : y.bopIntact = false := by
    rw [← hbopY]
    exact hbop
  have hyTarget : yarvStep slow prog y =
      some { y with stack := r :: rest, pc := y.pc + 1 } := by
    simp [yarvStep, hlookY, evalBinary, hstack, hyIntactFalse, hslow]
  rw [hyTarget] at hy'
  simp only [Option.some.injEq] at hy'
  subst hy'
  exact ⟨{ y with stack := r :: rest, pc := y.pc + 1 },
    hyTarget, href, rfl, rfl⟩

def cVmTrapDecision : CVmTrap -> String
  | .stackUnderflow => "refuted"
  | .localOutOfBounds => "refuted"
  | .invalidPc => "refuted"
  | .stackOverflow => "refuted"
  | .unmodeledSubsystem _ => "unknown"

def cVmOutcomeDecision (slow : SlowHandler) (prog : List YarvInsn)
    (c : CVmState) : String :=
  match cVmStepWithTrap slow prog c with
  | .ok _ => "checked"
  | .error t => cVmTrapDecision t

def underflowProgram : List YarvInsn := [.opt_plus]

def underflowConcrete : CVmState :=
  { mem := [], ep := 0, base := 0, sp := 0, pc := 0
    cfpFrameDepth := 1, bopFlags := true }

def underflowAbstract : YarvState :=
  { stack := [], locals := [], pc := 0, bopIntact := true }

theorem c_vm_stack_underflow_counterexample :
    refines underflowConcrete underflowAbstract /\
    cVmStepWithTrap (fun _ _ => none) underflowProgram underflowConcrete =
      .error .stackUnderflow /\
    cVmStep (fun _ _ => none) underflowProgram underflowConcrete = none /\
    yarvStep (fun _ _ => none) underflowProgram underflowAbstract = none := by
  have href : refines underflowConcrete underflowAbstract := by
    refine refines_of_parts (c := underflowConcrete)
      (y := underflowAbstract) (pref := []) (locs := [])
      (seg := []) (suff := []) ?_ rfl rfl ?_ rfl rfl rfl rfl rfl
    · simp [spInvariant, underflowConcrete]
    · simp [underflowConcrete]
  refine ⟨href, ?_, ?_, ?_⟩
  · simp [cVmStepWithTrap, underflowConcrete, underflowProgram]
  · simp [cVmStep, cVmStepWithTrap, underflowConcrete, underflowProgram]
  · simp [yarvStep, underflowProgram, underflowAbstract]

theorem unmodeled_cvm_subsystem_fails_closed
    (slow : SlowHandler) (prog : List YarvInsn) (c : CVmState)
    (name : String)
    (htrap : cVmStepWithTrap slow prog c =
      .error (.unmodeledSubsystem name)) :
    cVmOutcomeDecision slow prog c = "unknown" /\
    cVmStep slow prog c = none := by
  constructor
  · unfold cVmOutcomeDecision
    rw [htrap]
    rfl
  · unfold cVmStep
    rw [htrap]

end DeepCrubyCVm
