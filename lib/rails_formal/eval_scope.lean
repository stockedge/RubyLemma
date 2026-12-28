import Std

namespace EvalScope

abbrev Frame := List (Option Int)

inductive Op where
  | push (n : Int)
  | get (depth : Nat) (index : Nat)
  | put (depth : Nat) (index : Nat)
  | bitAnd | bitOr | bitXor
  | add | sub | mul | floorDiv | floorMod | dup | pop | leave
  | absolute | magnitude
  | successor | nextInt | predecessor | positive | negate | complement

-- CRuby local indices count backwards from the end of each local table.
def slot (f : Frame) (n : Nat) : Option Nat :=
  if 3 <= n && n <= f.length + 2 then some (f.length + 2 - n) else none

inductive Outcome where
  | returned (value : Int)
  | zeroDivisionError

-- negSucc n represents the infinite bitwise complement of n.
def signedBit (x : Int) (i : Nat) : Bool :=
  match x with
  | .ofNat n => n.testBit i
  | .negSucc n => !(n.testBit i)

def bitAnd : Int → Int → Int
  | .ofNat x, .ofNat y => .ofNat (x &&& y)
  | .ofNat x, .negSucc y => .ofNat (x ^^^ (x &&& y))
  | .negSucc x, .ofNat y => .ofNat (y ^^^ (x &&& y))
  | .negSucc x, .negSucc y => .negSucc (x ||| y)

def bitOr : Int → Int → Int
  | .ofNat x, .ofNat y => .ofNat (x ||| y)
  | .ofNat x, .negSucc y => .negSucc (y ^^^ (x &&& y))
  | .negSucc x, .ofNat y => .negSucc (x ^^^ (x &&& y))
  | .negSucc x, .negSucc y => .negSucc (x &&& y)

def bitXor : Int → Int → Int
  | .ofNat x, .ofNat y | .negSucc x, .negSucc y => .ofNat (x ^^^ y)
  | .ofNat x, .negSucc y | .negSucc x, .ofNat y => .negSucc (x ^^^ y)

theorem signedBits (x y : Int) (i : Nat) :
    signedBit (bitAnd x y) i = (signedBit x i && signedBit y i) ∧
    signedBit (bitOr x y) i = (signedBit x i || signedBit y i) ∧
    signedBit (bitXor x y) i = (signedBit x i ^^ signedBit y i) := by
  cases x <;> cases y <;> rename_i a b <;>
    cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    simp [signedBit, bitAnd, bitOr, bitXor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, ha, hb]

def runOutcome : List Op -> List Frame -> List Int -> Option (Prod Outcome (List Frame))
  | [.leave], frames, [v] => some (.returned v,frames)
  | .push n :: code, fs, s => runOutcome code fs (n :: s)
  | .get depth n :: code, fs, s => do
    let frame <- fs[depth]?
    let i <- slot frame n
    let some (some v) := frame[i]? | none
    runOutcome code fs (v :: s)
  | .put depth n :: code, fs, v :: s => do
    let frame <- fs[depth]?
    let i <- slot frame n
    runOutcome code (fs.set depth (frame.set i (some v))) s
  | .bitAnd :: code, fs, y :: x :: s => runOutcome code fs (bitAnd x y :: s)
  | .bitOr :: code, fs, y :: x :: s => runOutcome code fs (bitOr x y :: s)
  | .bitXor :: code, fs, y :: x :: s => runOutcome code fs (bitXor x y :: s)
  | .add :: code, fs, y :: x :: s => runOutcome code fs ((x+y) :: s)
  | .sub :: code, fs, y :: x :: s => runOutcome code fs ((x-y) :: s)
  | .mul :: code, fs, y :: x :: s => runOutcome code fs ((x*y) :: s)
  | .floorDiv :: code, fs, y :: x :: s =>
    if y == 0 then some (.zeroDivisionError,fs) else runOutcome code fs (Int.fdiv x y :: s)
  | .floorMod :: code, fs, y :: x :: s =>
    if y == 0 then some (.zeroDivisionError,fs) else runOutcome code fs (Int.fmod x y :: s)
  | .absolute :: code, fs, x :: s | .magnitude :: code, fs, x :: s =>
    runOutcome code fs (Int.ofNat x.natAbs :: s)
  | .successor :: code, fs, x :: s => runOutcome code fs ((x+1) :: s)
  | .nextInt :: code, fs, x :: s => runOutcome code fs ((x+1) :: s)
  | .predecessor :: code, fs, x :: s => runOutcome code fs ((x-1) :: s)
  | .positive :: code, fs, x :: s => runOutcome code fs (x :: s)
  | .negate :: code, fs, x :: s => runOutcome code fs ((-x) :: s)
  | .complement :: code, fs, x :: s => runOutcome code fs ((-x-1) :: s)
  | .dup :: code, fs, x :: s => runOutcome code fs (x :: x :: s)
  | .pop :: code, fs, _ :: s => runOutcome code fs s
  | _, _, _ => none

def run (code : List Op) (fs : List Frame) (stack : List Int) : Option (Prod Int (List Frame)) :=
  match runOutcome code fs stack with
  | some (.returned v, final) => some (v, final)
  | _ => none

abbrev Result := Option (Outcome × List Frame)

-- A successful ensure updates the frame without replacing the pending value
-- or exception. A new fault replaces the pending outcome.
def finish (pending : Result) (cleanup : Option (List Op)) : Result := do
  let (prior, fs) ← pending
  match cleanup with
  | none => pure (prior, fs)
  | some code =>
    let (result, final) ← runOutcome code fs []
    match result with
    | .returned _ => pure (prior, final)
    | .zeroDivisionError => pure (.zeroDivisionError, final)

-- The private frame of implicit eval is not visible in its caller.
def handle (body : Result) (recovery cleanup : Option (List Op)) : Result := do
  let (outcome, _ :: caller) ← body | none
  let pending := match outcome, recovery with
    | .zeroDivisionError, some code => runOutcome code caller []
    | _, _ => some (outcome, caller)
  finish pending cleanup

theorem handleReturned (privateFrame : Frame) (caller : List Frame) (v : Int)
    (recovery cleanup : Option (List Op)) :
    handle (some (.returned v, privateFrame :: caller)) recovery cleanup =
      finish (some (.returned v, caller)) cleanup := by rfl

theorem handleFault (privateFrame : Frame) (caller : List Frame)
    (code : List Op) (cleanup : Option (List Op)) :
    handle (some (.zeroDivisionError, privateFrame :: caller)) (some code) cleanup =
      finish (runOutcome code caller []) cleanup := by rfl

theorem ensurePreserves (prior : Outcome) (fs final : List Frame) (code : List Op)
    (v : Int) (h : runOutcome code fs [] = some (.returned v, final)) :
    finish (some (prior, fs)) (some code) = some (prior, final) := by
  simp [finish, h]

theorem ensureOverrides (prior : Outcome) (fs final : List Frame) (code : List Op)
    (h : runOutcome code fs [] = some (.zeroDivisionError, final)) :
    finish (some (prior, fs)) (some code) = some (.zeroDivisionError, final) := by
  simp [finish, h]

-- A saved Binding retains the local table only when eval introduced names.
def bindingFrames (inner : Frame) (outer : List Frame) : List Frame :=
  if inner.isEmpty then outer else inner :: outer

def bindingExit : Result → Result
  | some (out,inner :: outer) => some (out,bindingFrames inner outer)
  | _ => none

theorem bindingExitPreserves (out : Outcome) (inner : Frame) (outer : List Frame) :
    bindingExit (some (out,inner :: outer)) = some (out,bindingFrames inner outer) := by rfl

theorem bindingOuterLookup (inner : Frame) (outer : List Frame) (d : Nat) :
    (bindingFrames inner outer)[if inner.isEmpty then d else d+1]? = outer[d]? := by
  cases inner <;> rfl

theorem bindingNewLookup (v : Option Int) (rest : Frame) (outer : List Frame) :
    (bindingFrames (v :: rest) outer)[0]? = some (v :: rest) := by rfl

def chain : List (Prod Nat (List Op)) -> List Frame -> Option (Prod (List Int) (List Frame))
  | [], fs => some ([], fs)
  | (n, code) :: rest, fs => do
    let (v, inner :: next) <- run code (List.replicate n none :: fs) [] | none
    let (vs, final) <- chain rest (bindingFrames inner next)
    pure (v :: vs, final)

-- Independent chunks compose only at the very same intermediate state.
theorem chain_append (xs ys : List (Prod Nat (List Op)))
    (start mid final : List Frame) (a b : List Int)
    (first : chain xs start = some (a, mid))
    (second : chain ys mid = some (b, final)) :
    chain (xs ++ ys) start = some (a ++ b, final) := by
  induction xs generalizing start a with
  | nil =>
    simp [chain] at first
    obtain rfl := first.1
    simpa [first.2] using second
  | cons head rest ih =>
    obtain ⟨n, code⟩ := head
    cases h : run code (List.replicate n none :: start) [] with
    | none => simp [chain, h] at first
    | some pair =>
      obtain ⟨v, frames⟩ := pair
      cases frames with
      | nil => simp [chain, h] at first
      | cons inner next =>
        cases tailEq : chain rest (bindingFrames inner next) with
        | none => simp [chain, h, tailEq] at first
        | some tail =>
          obtain ⟨vs, last⟩ := tail
          simp [chain, h, tailEq] at first
          obtain ⟨rfl, rfl⟩ := first
          simp [chain, h, ih (bindingFrames inner next) vs tailEq]

theorem absoluteStep (code : List Op) (fs : List Frame) (x : Int) (s : List Int) :
    runOutcome (.absolute :: code) fs (x :: s) = runOutcome code fs (Int.ofNat x.natAbs :: s) ∧
    runOutcome (.magnitude :: code) fs (x :: s) = runOutcome code fs (Int.ofNat x.natAbs :: s) :=
  ⟨rfl, rfl⟩

inductive Raw where
  | localOp (name : String) (index depth : Nat)
  | op (name : String)
  | arg (name : String) (value : Int)
  | send (name mid : String) (flag argc : Nat)
  | mark (id : Nat)
  | branch (id : Nat)
  | constant (name : String)
  | script (bytes : List Nat)

abbrev Entry := String × Nat × Nat × Nat × Nat × List Raw
abbrev Caller := List Raw × List Entry
abbrev Arms := Option (List Op) × Option (List Op) × Option (List Op)

def decodeArmOp (child : Bool) (slots : Nat) : Raw → Option Op
  | .op "putobject_INT2FIX_0_" => some (.push 0)
  | .op "putobject_INT2FIX_1_" => some (.push 1)
  | .arg "putobject" n => some (.push n)
  | .op "dup" => some .dup
  | .op "pop" => some .pop
  | .arg name n => do
    guard (3 ≤ n ∧ n ≤ slots + 2)
    if name == (if child then "getlocal_WC_1" else "getlocal_WC_0") then
      some (.get 0 n.toNat)
    else if name == (if child then "setlocal_WC_1" else "setlocal_WC_0") then
      some (.put 0 n.toNat)
    else none
  | .send "opt_plus" "+" 16 1 => some .add
  | .send "opt_minus" "-" 16 1 => some .sub
  | .send "opt_mult" "*" 16 1 => some .mul
  | .send "opt_send_without_block" "div" 16 1 => some .floorDiv
  | .send "opt_send_without_block" "modulo" 16 1 => some .floorMod
  | .send "opt_div" "/" 16 1 => some .floorDiv
  | .send "opt_and" "&" 16 1 => some .bitAnd
  | .send "opt_or" "|" 16 1 => some .bitOr
  | .send "opt_send_without_block" "^" 16 1 => some .bitXor
  | .send "opt_mod" "%" 16 1 => some .floorMod
  | .send "opt_send_without_block" "abs" 16 0 => some .absolute
  | .send "opt_send_without_block" "magnitude" 16 0 => some .magnitude
  | .send "opt_succ" "succ" 16 0 => some .successor
  | .send "opt_send_without_block" "next" 16 0 => some .nextInt
  | .send "opt_send_without_block" "pred" 16 0 => some .predecessor
  | .send "opt_send_without_block" "+@" 16 0 => some .positive
  | .send "opt_send_without_block" "-@" 16 0 => some .negate
  | .send "opt_send_without_block" "~" 16 0 => some .complement
  | _ => none

def height : Nat → Op → Option Nat
  | n, .get .. | n, .push _ => some (n+1)
  | n+1, .put .. | n+1, .pop => some n
  | n+1, .dup => some (n+2)
  | n+2, .bitAnd | n+2, .bitOr | n+2, .bitXor
  | n+2, .add | n+2, .sub | n+2, .mul | n+2, .floorDiv | n+2, .floorMod => some (n+1)
  | n+1, .absolute | n+1, .magnitude
  | n+1, .successor | n+1, .nextInt | n+1, .predecessor
  | n+1, .positive | n+1, .negate | n+1, .complement => some (n+1)
  | _, _ => none

def decodeLocal (sizes : List Nat) (write : Bool) (index depth : Nat) : Option Op := do
  let size ← sizes[depth]?
  guard (3 ≤ index ∧ index ≤ size + 2)
  pure (if write then .put depth index else .get depth index)

def decodeBodyOp (sizes : List Nat) : Raw → Option Op
  | .localOp "getlocal" i d => decodeLocal sizes false i d
  | .localOp "setlocal" i d => decodeLocal sizes true i d
  | .arg "getlocal_WC_0" i => decodeLocal sizes false i.toNat 0
  | .arg "setlocal_WC_0" i => decodeLocal sizes true i.toNat 0
  | .arg "getlocal_WC_1" i => decodeLocal sizes false i.toNat 1
  | .arg "setlocal_WC_1" i => decodeLocal sizes true i.toNat 1
  | raw => decodeArmOp false 0 raw

def decodeBody (sizes : List Nat) (raw : List Raw) : Option (List Op) := do
  let .op "leave" :: rev := raw.reverse | none
  let code ← rev.reverse.mapM (decodeBodyOp sizes)
  let depth ← code.foldlM height 0
  guard (depth == 1)
  pure (code ++ [.leave])

abbrev RawStep := Nat × List Raw
abbrev Program := Nat × List Op

-- Decode against the frames produced by the preceding execution.
def runRawChain : List RawStep → List Frame →
    Option (List Program × List Int × List Frame)
  | [], fs => some ([], [], fs)
  | (n, raw) :: rest, fs => do
    let code ← decodeBody (n :: fs.map List.length) raw
    let (v, inner :: next) ← run code (List.replicate n none :: fs) [] | none
    let (programs, vs, final) ← runRawChain rest (bindingFrames inner next)
    pure ((n,code) :: programs, v :: vs, final)

theorem rawChainCorrect (steps : List RawStep) (fs : List Frame)
    (programs : List Program) (vs : List Int) (final : List Frame)
    (observed : runRawChain steps fs = some (programs,vs,final)) :
    chain programs fs = some (vs,final) := by
  induction steps generalizing fs programs vs with
  | nil =>
    simp [runRawChain] at observed
    obtain ⟨rfl,rfl,rfl⟩ := observed
    rfl
  | cons step rest ih =>
    obtain ⟨n,raw⟩ := step
    cases hd : decodeBody (n :: fs.map List.length) raw with
    | none => simp [runRawChain, hd] at observed
    | some code =>
      rcases hr : run code (List.replicate n none :: fs) [] with _ | ⟨v, _ | ⟨privateFrame,next⟩⟩
      · simp [runRawChain, hd, hr] at observed
      · simp [runRawChain, hd, hr] at observed
      rcases ht : runRawChain rest (bindingFrames privateFrame next) with _ | ⟨ps,values,last⟩
      · simp [runRawChain, hd, hr, ht] at observed
      simp [runRawChain, hd, hr, ht] at observed
      obtain ⟨rfl,rfl,rfl⟩ := observed
      simp [chain, hr, ih (bindingFrames privateFrame next) ps values ht]

abbrev OutcomeTrace := Option (List Outcome × List Frame)

def resumeAfter (exit : Result) (k : Outcome → List Frame → OutcomeTrace) : OutcomeTrace :=
  match bindingExit exit with
  | some (out,fs) => k out fs
  | none => none

-- The caller supplied the next observed invocation, including after a fault.
def runResumed : List RawStep → List Frame → List Outcome → OutcomeTrace
  | [], fs, done => some (done.reverse,fs)
  | (n,raw) :: rest, fs, done =>
    resumeAfter ((decodeBody (n :: fs.map List.length) raw).bind fun code =>
      runOutcome code (List.replicate n none :: fs) [])
      (fun out next => runResumed rest next (out :: done))

end EvalScope
