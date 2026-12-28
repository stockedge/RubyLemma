import Std

namespace GenOpcodeExt

/-- Values in the pure integer/array/hash subset of YARV. -/
inductive Value where
  | nil : Value
  | bool (b : Bool) : Value
  | int (n : Int) : Value
  | sym (s : String) : Value
  | ary (xs : List (Option Int)) : Value
  | hash (entries : List (String × Value)) : Value
  deriving Repr

/-- Structural equality for the modelled values. -/
def valueEq : Value -> Value -> Bool
  | .nil, .nil => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .sym a, .sym b => a == b
  | .ary a, .ary b => a == b
  | _, _ => false

def optToValue : Option Int -> Value
  | none => .nil
  | some n => .int n

def valueToOpt : Value -> Option Int
  | .int n => some n
  | .nil => none
  | _ => none

abbrev IntAry := List (Option Int)
abbrev HashEntries := List (String × Value)
abbrev Env := Nat -> Value

/-- Call metadata stored in YARV call instructions.  Flag 16 is the normal
    argument simple call flag for the pure methods covered here. -/
structure CallMeta where
  mid : String
  flag : Nat
  argc : Nat
  deriving Repr, BEq, DecidableEq

def checkCall (mid : String) (argc : Nat) (m : CallMeta) : Bool :=
  m.flag == 16 && m.mid == mid && m.argc == argc

/-- Fail-closed decoder for call metadata: any flag other than 16, or any
    method name/arity outside the explicit allow-list, yields none. -/
def decodeCall (allowed : List (String × Nat)) (raw : CallMeta) : Option CallMeta :=
  if raw.flag == 16 && decide ((raw.mid, raw.argc) ∈ allowed) then some raw else none

theorem call_metadata_rejects_bad_flag (allowed : List (String × Nat)) (raw : CallMeta)
    (hflag : raw.flag ≠ 16) :
    decodeCall allowed raw = none := by
  simp [decodeCall, hflag]

theorem call_metadata_rejects_bad_metadata (allowed : List (String × Nat)) (raw : CallMeta)
    (hmeta : (raw.mid, raw.argc) ∉ allowed) :
    decodeCall allowed raw = none := by
  simp [decodeCall, hmeta]

/-- YARV array indexing, including negative indices. -/
def aryAt (xs : IntAry) (i : Int) : Option Int :=
  let off := if i < 0 then (xs.length : Int) + i else i
  if off < 0 then none else (xs[off.toNat]?).join

def padTake (n : Nat) (xs : IntAry) : List Value :=
  (List.range n).map (fun i => optToValue ((xs[i]?).join))

/-- Ordered hash source semantics: later duplicate keys overwrite earlier ones. -/
def hashLookup (entries : HashEntries) (k : String) : Value :=
  entries.foldl (fun acc e => if e.1 = k then e.2 else acc) .nil

def litEntries (es : List (String × Option Int)) : HashEntries :=
  es.map (fun e => (e.1, optToValue e.2))

theorem hashLookup_duplicate_last (k : String) (v1 v2 : Value)
    (pre post : HashEntries) :
    hashLookup (pre ++ [(k, v1)] ++ post ++ [(k, v2)]) k = v2 := by
  simp [hashLookup, List.foldl_append]

/-- Collect pairs from a top-first YARV stack.  The top is the last pair's
    value, followed by its key.  The accumulator ends in source order. -/
def newHashCollect : Nat -> List Value -> HashEntries -> Option (HashEntries × List Value)
  | 0, st, acc => some (acc, st)
  | _ + 1, [], _ => none
  | _ + 1, [_], _ => none
  | n + 1, v :: k :: rest, acc =>
      match k with
      | .sym s => newHashCollect n rest ((s, v) :: acc)
      | _ => none

def hashStack (entries : HashEntries) : List Value :=
  (entries.reverse).flatMap (fun e => [e.2, .sym e.1])

theorem newHashCollect_flatMap (rs : HashEntries) (acc : HashEntries) :
    newHashCollect rs.length (rs.flatMap (fun e => [e.2, .sym e.1])) acc
      = some (rs.reverse ++ acc, []) := by
  induction rs generalizing acc with
  | nil => simp [newHashCollect]
  | cons e rs ih =>
      rcases e with ⟨k, v⟩
      change newHashCollect (rs.length + 1)
        ([v, .sym k] ++ rs.flatMap (fun e => [e.2, .sym e.1])) acc = _
      simp only [List.cons_append, List.nil_append, newHashCollect]
      rw [ih ((k, v) :: acc)]
      simp [List.reverse_cons, List.append_assoc]

theorem newHashCollect_hashStack (entries : HashEntries) :
    newHashCollect entries.length (hashStack entries) [] = some (entries, []) := by
  unfold hashStack
  have h := newHashCollect_flatMap entries.reverse []
  simpa using h

/-- Linear YARV operations covered by W75 (branches are handled by the
    dedicated safe-navigation interpreter below). -/
inductive Op where
  | nop
  | pushVal (v : Value)
  | pushInt (n : Int)
  | pushSym (s : String)
  | pushAry (xs : IntAry)
  | pushHash (entries : List (String × Option Int))
  | pushDupHash (entries : List (String × Option Int))
  | newHash (operand : Nat)
  | aryFreeze (xs : IntAry) (m : CallMeta)
  | hashFreeze (entries : List (String × Option Int)) (m : CallMeta)
  | dup
  | pop
  | swap
  | optReverse (n : Nat)
  | expandArray (n : Nat) (flags : Nat)
  | getLocal (slot : Nat)
  | setLocal (slot : Nat)
  | aref (m : CallMeta)
  | eq (m : CallMeta)
  | optPlus (m : CallMeta)
  | optSucc (m : CallMeta)
  | optAbs (m : CallMeta)
  | newArray (n : Nat)
  | leave

def decodeCallOp (allowed : List (String × Nat)) (ctor : CallMeta -> Op) (raw : CallMeta) : Option Op :=
  match decodeCall allowed raw with
  | some m => some (ctor m)
  | none => none

theorem decodeCallOp_bad_flag (allowed : List (String × Nat)) (ctor : CallMeta -> Op) (raw : CallMeta)
    (hflag : raw.flag ≠ 16) :
    decodeCallOp allowed ctor raw = none := by
  simp [decodeCallOp, call_metadata_rejects_bad_flag allowed raw hflag]

theorem decodeCallOp_bad_metadata (allowed : List (String × Nat)) (ctor : CallMeta -> Op) (raw : CallMeta)
    (hmeta : (raw.mid, raw.argc) ∉ allowed) :
    decodeCallOp allowed ctor raw = none := by
  simp [decodeCallOp, call_metadata_rejects_bad_metadata allowed raw hmeta]

structure State where
  stack : List Value
  locals : Env

def assign (env : Env) (slot : Nat) (v : Value) : Env :=
  fun s => if s = slot then v else env s

def reverseTop {α : Type} (n : Nat) (xs : List α) : List α :=
  (xs.take n).reverse ++ xs.drop n

def intAbs (n : Int) : Int := if n < 0 then -n else n

def step (st : State) : Op -> Option State
  | .nop => some st
  | .pushVal v => some { st with stack := v :: st.stack }
  | .pushInt n => some { st with stack := .int n :: st.stack }
  | .pushSym s => some { st with stack := .sym s :: st.stack }
  | .pushAry xs => some { st with stack := .ary xs :: st.stack }
  | .pushHash es => some { st with stack := .hash (litEntries es) :: st.stack }
  | .pushDupHash es => some { st with stack := .hash (litEntries es) :: st.stack }
  | .newHash operand =>
      if operand % 2 != 0 then none
      else
        match newHashCollect (operand / 2) st.stack [] with
        | some (entries, rest) => some { st with stack := .hash entries :: rest }
        | none => none
  | .aryFreeze xs m =>
      if checkCall "freeze" 0 m then some { st with stack := .ary xs :: st.stack } else none
  | .hashFreeze es m =>
      if checkCall "freeze" 0 m then some { st with stack := .hash (litEntries es) :: st.stack } else none
  | .dup =>
      match st.stack with
      | x :: _ => some { st with stack := x :: st.stack }
      | [] => none
  | .pop =>
      match st.stack with
      | _ :: rest => some { st with stack := rest }
      | [] => none
  | .swap =>
      match st.stack with
      | a :: b :: rest => some { st with stack := b :: a :: rest }
      | _ => none
  | .optReverse n =>
      if n ≤ st.stack.length then
        some { st with stack := reverseTop n st.stack }
      else none
  | .expandArray n flags =>
      if flags != 0 then none
      else
        match st.stack with
        | .ary xs :: rest => some { st with stack := padTake n xs ++ rest }
        | _ => none
  | .getLocal slot => some { st with stack := st.locals slot :: st.stack }
  | .setLocal slot =>
      match st.stack with
      | v :: rest => some { st with stack := rest, locals := assign st.locals slot v }
      | [] => none
  | .aref m =>
      if !checkCall "[]" 1 m then none
      else
        match st.stack with
        | idx :: recv :: rest =>
            match recv, idx with
            | .ary xs, .int i => some { st with stack := optToValue (aryAt xs i) :: rest }
            | .hash entries, .sym s => some { st with stack := hashLookup entries s :: rest }
            | _, _ => none
        | _ => none
  | .eq m =>
      if !checkCall "==" 1 m then none
      else
        match st.stack with
        | rhs :: lhs :: rest =>
            some { st with stack := .bool (valueEq lhs rhs) :: rest }
        | _ => none
  | .optPlus m =>
      if !checkCall "+" 1 m then none
      else
        match st.stack with
        | .int b :: .int a :: rest => some { st with stack := .int (a + b) :: rest }
        | _ => none
  | .optSucc m =>
      if !checkCall "succ" 0 m then none
      else
        match st.stack with
        | .int a :: rest => some { st with stack := .int (a + 1) :: rest }
        | _ => none
  | .optAbs m =>
      if !checkCall "abs" 0 m then none
      else
        match st.stack with
        | .int a :: rest => some { st with stack := .int (intAbs a) :: rest }
        | _ => none
  | .newArray n =>
      if st.stack.length < n then none
      else
        let chunk := st.stack.take n
        some { st with stack := .ary (chunk.reverse.map valueToOpt) :: st.stack.drop n }
  | .leave =>
      match st.stack with
      | v :: _ => some { st with stack := [v] }
      | [] => none

def run (st : State) : List Op -> Option State
  | [] => some st
  | op :: ops =>
      match step st op with
      | some st' => run st' ops
      | none => none

theorem run_append (st : State) (p q : List Op) :
    run st (p ++ q) =
      match run st p with
      | some st' => run st' q
      | none => none := by
  induction p generalizing st with
  | nil => simp [run]
  | cons op p ih =>
      change (match step st op with
        | some st' => run st' (p ++ q)
        | none => none) =
        (match (match step st op with
        | some st' => run st' p
        | none => none) with
        | some st' => run st' q
        | none => none)
      cases h : step st op with
      | none => rfl
      | some st' =>
          simp only
          exact ih st'

/-- Removing any nop from the middle of a program preserves execution. -/
theorem nop_preserves (st : State) (pre post : List Op) :
    run st (pre ++ [.nop] ++ post) = run st (pre ++ post) := by
  induction pre generalizing st with
  | nil => simp [run, step]
  | cons op pre ih =>
      simp only [List.cons_append]
      unfold run
      cases h : step st op with
      | none => simp
      | some st' =>
          simp only
          exact ih st'

/-- Safe navigation (`x&.op`) interpreter: dup; branchnil L; op; L; leave. -/
inductive SafeOp where
  | pushOpt (x : Option Int)
  | dup
  | branchNil (label : Nat)
  | callUnary
  | label (label : Nat)
  | leave

def skipToLabel (lbl : Nat) : List SafeOp -> List SafeOp
  | [] => []
  | .label l :: rest => if l = lbl then rest else skipToLabel lbl rest
  | _ :: rest => skipToLabel lbl rest

def execSafeFuel (f : Int -> Int) : Nat -> List (Option Int) -> List SafeOp -> Option (List (Option Int))
  | 0, _, _ => none
  | _ + 1, stack, [] => some stack
  | fuel + 1, stack, .pushOpt x :: rest => execSafeFuel f fuel (x :: stack) rest
  | fuel + 1, stack, .dup :: rest =>
      match stack with
      | x :: _ => execSafeFuel f fuel (x :: stack) rest
      | [] => none
  | fuel + 1, stack, .branchNil lbl :: rest =>
      match stack with
      | x :: restStack =>
          if x.isNone then execSafeFuel f fuel restStack (skipToLabel lbl rest)
          else execSafeFuel f fuel restStack rest
      | [] => none
  | fuel + 1, stack, .label _ :: rest => execSafeFuel f fuel stack rest
  | fuel + 1, stack, .callUnary :: rest =>
      match stack with
      | some n :: restStack => execSafeFuel f fuel (some (f n) :: restStack) rest
      | none :: _ => none
      | [] => none
  | _ + 1, stack, .leave :: _ =>
      match stack with
      | v :: _ => some [v]
      | [] => none

def execSafe (f : Int -> Int) (stack : List (Option Int)) (ops : List SafeOp) :
    Option (List (Option Int)) :=
  execSafeFuel f (ops.length + 1) stack ops

theorem safeNav_preserves (f : Int -> Int) (x : Option Int) :
    execSafe f [] [.pushOpt x, .dup, .branchNil 1, .callUnary, .label 1, .leave]
      = some [Option.map f x] := by
  cases x with
  | none => simp [execSafe, execSafeFuel, skipToLabel, Option.map]
  | some n => simp [execSafe, execSafeFuel, Option.map]

/-- Frozen array literal lookup: opt_ary_freeze; getlocal i; opt_aref. -/
theorem optAryFreeze_preserves (xs : IntAry) (i : Int) (mf ma : CallMeta)
    (hf : checkCall "freeze" 0 mf = true)
    (ha : checkCall "[]" 1 ma = true) :
    run { stack := [], locals := fun _ => .nil }
        [.aryFreeze xs mf, .pushInt i, .aref ma, .leave]
      = some { stack := [optToValue (aryAt xs i)], locals := fun _ => .nil } := by
  simp [run, step, hf, ha]

/-- Literal and dynamic hash construction followed by lookup and equality.
    Literal forms use `opt_hash_freeze` / `duphash`; the dynamic form uses
    `newhash` with an even number of stack slots (2 per entry). -/
theorem hashLiteral_preserves
    (lit : List (String × Option Int)) (dyn : HashEntries) (key : String)
    (input : Value) (mf ma me : CallMeta)
    (hf : checkCall "freeze" 0 mf = true)
    (ha : checkCall "[]" 1 ma = true)
    (he : checkCall "==" 1 me = true) :
    (run { stack := [], locals := fun _ => .nil }
        [.hashFreeze lit mf, .pushSym key, .aref ma, .pushVal input, .eq me, .leave]
      = some { stack := [.bool (valueEq (hashLookup (litEntries lit) key) input)],
               locals := fun _ => .nil })
    ∧
    (run { stack := [], locals := fun _ => .nil }
        [.pushDupHash lit, .pushSym key, .aref ma, .pushVal input, .eq me, .leave]
      = some { stack := [.bool (valueEq (hashLookup (litEntries lit) key) input)],
               locals := fun _ => .nil })
    ∧
    (run { stack := hashStack dyn, locals := fun _ => .nil }
        [.newHash (2 * dyn.length), .pushSym key, .aref ma, .pushVal input, .eq me, .leave]
      = some { stack := [.bool (valueEq (hashLookup dyn key) input)],
               locals := fun _ => .nil }) := by
  constructor
  · simp [run, step, hf, ha, he]
  · constructor
    · simp [run, step, ha, he]
    · have hcol : newHashCollect dyn.length (hashStack dyn) [] = some (dyn, []) :=
        newHashCollect_hashStack dyn
      have heven : 2 * dyn.length % 2 = 0 := by omega
      simp [run, step, ha, he, heven, hcol]

theorem newHash_rejects_odd (operand : Nat) (st : State) (hodd : operand % 2 ≠ 0) :
    step st (.newHash operand) = none := by
  simp [step, hodd]

/-- Simultaneous assignment: every RHS expression is evaluated in the old
    environment before any local slot is overwritten. -/
def assignAll (env : Env) : List Nat -> List Value -> Env
  | s :: ss, v :: vs => assignAll (assign env s v) ss vs
  | _, _ => env

def multiAssignSource (env : Env) (slots : List Nat) (rhs : List (Env -> Value)) : Env :=
  assignAll env slots (rhs.map (fun f => f env))

theorem run_setlocals_correct (env : Env) (slots : List Nat) (vals : List Value)
    (h : slots.length = vals.length) :
    run { stack := vals, locals := env } (slots.map Op.setLocal)
      = some { stack := [], locals := assignAll env slots vals } := by
  induction slots generalizing env vals with
  | nil =>
      cases vals with
      | nil => simp [run, assignAll]
      | cons _ _ => simp at h
  | cons s ss ih =>
      cases vals with
      | nil => simp at h
      | cons v vs =>
          have hlen : ss.length = vs.length := by simpa using h
          simp [run, step, assignAll, ih (assign env s v) vs hlen]

theorem reverseTop_push {α : Type} (vals : List α) :
    reverseTop vals.length vals.reverse = vals := by
  unfold reverseTop
  have htake : vals.reverse.take vals.length = vals.reverse := by
    apply List.take_of_length_le
    simp
  have hdrop : vals.reverse.drop vals.length = [] := by
    apply List.drop_eq_nil_of_le
    simp
  rw [htake, hdrop, List.reverse_reverse]
  simp

theorem optReverse_multiAssign_preserves
    (slots : List Nat) (rhs : List (Env -> Value)) (env : Env)
    (hlen : slots.length = rhs.length) :
    run { stack := (rhs.map (fun f => f env)).reverse, locals := env }
        (Op.optReverse rhs.length :: slots.map Op.setLocal)
      = some { stack := [], locals := multiAssignSource env slots rhs } := by
  unfold multiAssignSource
  have hlen' : slots.length = (rhs.map (fun f => f env)).length := by simpa using hlen
  have hrev : reverseTop rhs.length (rhs.map (fun f => f env)).reverse
      = rhs.map (fun f => f env) := by
    rw [show rhs.length = (rhs.map (fun f => f env)).length by simp]
    exact reverseTop_push _
  have hstep : step { stack := (rhs.map (fun f => f env)).reverse, locals := env }
      (Op.optReverse rhs.length)
      = some { stack := rhs.map (fun f => f env), locals := env } := by
    unfold step
    simp [hrev]
  simp only [run, hstep]
  exact run_setlocals_correct env slots (rhs.map (fun f => f env)) hlen'

theorem optReverse_cycle_preserves (env : Env) (a b c : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    multiAssignSource env [a, b, c] [fun e => e c, fun e => e a, fun e => e b]
        a = env c ∧
    multiAssignSource env [a, b, c] [fun e => e c, fun e => e a, fun e => e b]
        b = env a ∧
    multiAssignSource env [a, b, c] [fun e => e c, fun e => e a, fun e => e b]
        c = env b := by
  simp [multiAssignSource, assignAll, assign, hab, hac, hbc]

/-- expandarray binds the first n elements of the input array to the n
    following local slots, supplying nil for missing elements. -/
theorem expandArray_preserves (slots : List Nat) (xs : IntAry) (env : Env) :
    run { stack := [.ary xs], locals := env }
        (Op.expandArray slots.length 0 :: slots.map Op.setLocal)
      = some { stack := [], locals := assignAll env slots (padTake slots.length xs) } := by
  have hstep : step { stack := [.ary xs], locals := env } (Op.expandArray slots.length 0)
      = some { stack := padTake slots.length xs, locals := env } := by
    simp [step]
  simp only [run, hstep]
  have hlen : slots.length = (padTake slots.length xs).length := by
    simp [padTake]
  exact run_setlocals_correct env slots (padTake slots.length xs) hlen

theorem expandArray_rejects_bad_flags (n flags : Nat) (st : State) (h : flags ≠ 0) :
    step st (.expandArray n flags) = none := by
  simp [step, h]

/-- A simple integer expression translation used by nop-containing methods. -/
theorem getlocal_add_const_preserves (slot : Nat) (a k : Int) (env : Env) (m : CallMeta)
    (hm : checkCall "+" 1 m = true) (hslot : env slot = .int a) :
    run { stack := [], locals := env }
        [.getLocal slot, .pushInt k, .optPlus m, .leave]
      = some { stack := [.int (a + k)], locals := env } := by
  simp [run, step, hm, hslot]

theorem optAryFreeze_local_preserves (xs : IntAry) (slot : Nat) (i : Int)
    (env : Env) (mf ma : CallMeta)
    (hf : checkCall "freeze" 0 mf = true)
    (ha : checkCall "[]" 1 ma = true)
    (hi : env slot = .int i) :
    run { stack := [], locals := env }
        [.aryFreeze xs mf, .getLocal slot, .aref ma, .leave]
      = some { stack := [optToValue (aryAt xs i)], locals := env } := by
  simp [run, step, hf, ha, hi]

def padOptTake (n : Nat) (xs : IntAry) : IntAry :=
  (List.range n).map (fun i => (xs[i]?).join)

theorem valueToOpt_optToValue (o : Option Int) : valueToOpt (optToValue o) = o := by
  cases o <;> rfl

theorem run_getLocals (env : Env) (slots : List Nat) (st : List Value) :
    run { stack := st, locals := env } (slots.map Op.getLocal)
      = some { stack := (slots.map env).reverse ++ st, locals := env } := by
  induction slots generalizing st with
  | nil => simp [run]
  | cons s ss ih =>
      simp [run, step, ih, List.map_cons, List.reverse_cons, List.append_assoc]

theorem run_getLocals_newArray (env : Env) (slots : List Nat) :
    run { stack := [], locals := env }
        (slots.map Op.getLocal ++ [Op.newArray slots.length, Op.leave])
      = some { stack := [.ary ((slots.map env).map valueToOpt)], locals := env } := by
  rw [run_append]
  simp only [run_getLocals env slots [], List.append_nil]
  simp [run, step]
  congr 1
  have htake : (List.map (valueToOpt ∘ env) slots).reverse.take slots.length
      = (List.map (valueToOpt ∘ env) slots).reverse := by
    apply List.take_of_length_le
    simp
  rw [htake, List.reverse_reverse]

end GenOpcodeExt
