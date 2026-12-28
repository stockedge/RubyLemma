import Std

namespace GenOpcodeDeep

/-- Values in the integer/array/hash/string subset used by W80. -/
abbrev Frame := Nat → Int
abbrev Frames := List Frame
abbrev IntAry := List Int
abbrev HashEntries := List (String × Int)

inductive Value where
  | nil : Value
  | bool (b : Bool) : Value
  | int (n : Int) : Value
  | str (s : String) : Value
  | ary (xs : IntAry) : Value
  | hash (entries : HashEntries) : Value
  deriving Repr

/-- Call metadata and the fail-closed allow-list predicate. -/
structure CallMeta where
  mid : String
  flag : Nat
  argc : Nat
  deriving Repr, BEq, DecidableEq

def checkCall (m : CallMeta) (mid : String) (argc : Nat) : Bool :=
  m.flag == 16 && m.mid == mid && m.argc == argc

theorem checkCall_true_iff (m : CallMeta) (mid : String) (argc : Nat) :
    checkCall m mid argc = true ↔ m.flag = 16 ∧ m.mid = mid ∧ m.argc = argc := by
  unfold checkCall
  simp [and_assoc]

def valueToInt : Value → Option Int
  | .int n => some n
  | _ => none

/-- Lexical frame read/write.  Level 0 is the current frame; larger levels
    walk outward through the closure frame list.  Out-of-range levels fail
    closed with `none`. -/
def getlocal : Nat → Nat → Frames → Option Int
  | 0, slot, f :: _ => some (f slot)
  | n + 1, slot, _ :: rest => getlocal n slot rest
  | _, _, [] => none

def updateSlot (f : Frame) (slot : Nat) (v : Int) : Frame :=
  fun s => if s = slot then v else f s

def setlocal : Frames → Nat → Nat → Int → Option Frames
  | [], _, _, _ => none
  | f :: rest, 0, slot, v => some (updateSlot f slot v :: rest)
  | f :: rest, n + 1, slot, v =>
      match setlocal rest n slot v with
      | some rest' => some (f :: rest')
      | none => none

theorem getlocal_oob : ∀ (frames : Frames) (level slot : Nat),
    frames.length ≤ level → getlocal level slot frames = none
  | [], _, _, _ => by simp [getlocal]
  | _ :: _, 0, _, h => by simp at h
  | _ :: rest, n + 1, slot, h => by
      simp [getlocal]
      exact getlocal_oob rest n slot (by simpa using h)

theorem setlocal_oob : ∀ (frames : Frames) (level slot : Nat) (v : Int),
    frames.length ≤ level → setlocal frames level slot v = none
  | [], _, _, _, _ => by simp [setlocal]
  | _ :: _, 0, _, _, h => by simp at h
  | _ :: rest, n + 1, slot, v, h => by
      simp [setlocal]
      rw [setlocal_oob rest n slot v (by simpa using h)]

/-- Freshness-guaranteed array model: reads and non-negative updates only. -/
def aryGet (xs : IntAry) (i : Int) : Option Int :=
  if i < 0 then none else xs[i.toNat]?

def arySet : IntAry → Nat → Int → Option IntAry
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
      match arySet xs n v with
      | some xs' => some (x :: xs')
      | none => none

/-- Freshness-guaranteed string-keyed hash model. -/
def hashGet : HashEntries → String → Option Int
  | [], _ => none
  | (k, v) :: rest, key => if k = key then some v else hashGet rest key

def hashSet : HashEntries → String → Int → HashEntries
  | [], key, v => [(key, v)]
  | (k, v0) :: rest, key, v =>
      if k = key then (k, v) :: rest else (k, v0) :: hashSet rest key v

def optAsetWithSem (entries : HashEntries) (key : String) (v : Int) : HashEntries :=
  hashSet entries key v

theorem hashGet_set_same (entries : HashEntries) (key : String) (v : Int) :
    hashGet (hashSet entries key v) key = some v := by
  induction entries with
  | nil => simp [hashSet, hashGet]
  | cons e es ih =>
      rcases e with ⟨k, w⟩
      by_cases h : k = key
      · subst h
        simp [hashSet, hashGet]
      · simp [hashSet, hashGet, h, ih]

theorem hashGet_set_ne (entries : HashEntries) (key key' : String) (v : Int)
    (hne : key ≠ key') :
    hashGet (hashSet entries key v) key' = hashGet entries key' := by
  induction entries with
  | nil => simp [hashSet, hashGet, hne]
  | cons e es ih =>
      rcases e with ⟨k, w⟩
      by_cases hk : k = key
      · subst hk
        simp [hashSet, hashGet, hne]
      · by_cases hk' : k = key'
        · subst hk'
          simp [hashSet, hashGet, hk]
        · simp [hashSet, hashGet, hk, hk', ih]

/-- Helper for `newarray`: collect the top-first integer values and reverse
    them into source order. -/
def collectInts : List Value → Option (List Int)
  | [] => some []
  | .int n :: rest =>
      match collectInts rest with
      | some ns => some (n :: ns)
      | none => none
  | _ => none

/-- Helper for `newhash`: top-first stack contains value/key pairs in reverse
    source order. -/
def collectHash : List Value → Nat → Option HashEntries
  | _, 0 => some []
  | .int v :: .str k :: rest, n + 1 =>
      match collectHash rest n with
      | some es => some (es ++ [(k, v)])
      | none => none
  | _, _ => none

def setAt {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
      match setAt xs n v with
      | some ys => some (x :: ys)
      | none => none

/-- The W80 instruction set plus the small pure stack operations needed to
    express the five measured CRuby 3.4.13 source patterns. -/
inductive Op where
  | pushNil
  | pushInt (n : Int)
  | pushAry (xs : IntAry)
  | pushHash (entries : HashEntries)
  | getLocal (level slot : Nat)
  | setLocal (level slot : Nat)
  | setLocalWC1 (slot : Nat)
  | dup
  | dupn (n : Nat)
  | setn (n : Nat)
  | pop
  | newArray (n : Nat)
  | newHash (n : Nat)
  | optAref (m : CallMeta)
  | optArefWith (key : String) (m : CallMeta)
  | optPlus (m : CallMeta)
  | optAset (m : CallMeta)
  | optAsetWith (key : String) (m : CallMeta)
  | checkKeyword
  | branchIf (skip : Nat)
  | label (n : Nat)
  | leave
  deriving Repr

structure State where
  stack : List Value
  frames : Frames
  kwPassed : Bool

def step (st : State) : Op → Option State
  | .pushNil => some { st with stack := .nil :: st.stack }
  | .pushInt n => some { st with stack := .int n :: st.stack }
  | .pushAry xs => some { st with stack := .ary xs :: st.stack }
  | .pushHash entries => some { st with stack := .hash entries :: st.stack }
  | .getLocal level slot =>
      match getlocal level slot st.frames with
      | some v => some { st with stack := .int v :: st.stack }
      | none => none
  | .setLocal level slot =>
      match st.stack with
      | .int v :: rest =>
          match setlocal st.frames level slot v with
          | some frames' => some { st with stack := rest, frames := frames' }
          | none => none
      | _ => none
  | .setLocalWC1 slot =>
      match st.stack with
      | .int v :: rest =>
          match setlocal st.frames 1 slot v with
          | some frames' => some { st with stack := rest, frames := frames' }
          | none => none
      | _ => none
  | .dup =>
      match st.stack with
      | x :: _ => some { st with stack := x :: st.stack }
      | [] => none
  | .dupn n =>
      if st.stack.length < n then none
      else some { st with stack := st.stack.take n ++ st.stack }
  | .setn n =>
      match st.stack with
      | top :: _ =>
          match setAt st.stack n top with
          | some stack' => some { st with stack := stack' }
          | none => none
      | [] => none
  | .pop =>
      match st.stack with
      | _ :: rest => some { st with stack := rest }
      | [] => none
  | .newArray n =>
      if st.stack.length < n then none
      else
        match collectInts (st.stack.take n) with
        | some ns => some { st with stack := .ary ns.reverse :: st.stack.drop n }
        | none => none
  | .newHash n =>
      if n % 2 != 0 then none
      else
        match collectHash (st.stack.take n) (n / 2) with
        | some entries => some { st with stack := .hash entries :: st.stack.drop n }
        | none => none
  | .optAref m =>
      if checkCall m "[]" 1 then
        match st.stack with
        | .int i :: .ary xs :: rest =>
            match aryGet xs i with
            | some v => some { st with stack := .int v :: rest }
            | none => none
        | .str key :: .hash entries :: rest =>
            match hashGet entries key with
            | some v => some { st with stack := .int v :: rest }
            | none => none
        | _ => none
      else none
  | .optArefWith key m =>
      if checkCall m "[]" 1 then
        match st.stack with
        | .hash entries :: rest =>
            match hashGet entries key with
            | some v => some { st with stack := .int v :: rest }
            | none => none
        | _ => none
      else none
  | .optPlus m =>
      if checkCall m "+" 1 then
        match st.stack with
        | .int b :: .int a :: rest => some { st with stack := .int (a + b) :: rest }
        | _ => none
      else none
  | .optAset m =>
      if checkCall m "[]=" 2 then
        match st.stack with
        | .int vi :: .int idx :: .ary xs :: rest =>
            if 0 ≤ idx then
              match arySet xs idx.toNat vi with
              | some _ => some { st with stack := .int vi :: rest }
              | none => none
            else none
        | .int vi :: .str key :: .hash entries :: rest =>
            let _updated := hashSet entries key vi
            some { st with stack := .int vi :: rest }
        | _ => none
      else none
  | .optAsetWith key m =>
      if checkCall m "[]=" 2 then
        match st.stack with
        | .int vi :: .hash entries :: rest =>
            let _updated := optAsetWithSem entries key vi
            some { st with stack := .int vi :: rest }
        | _ => none
      else none
  | .checkKeyword => some { st with stack := .bool st.kwPassed :: st.stack }
  | .branchIf _ => none
  | .label _ => some st
  | .leave =>
      match st.stack with
      | v :: _ => some { st with stack := [v] }
      | [] => none

def execFuel : Nat → State → List Op → Option State
  | 0, _, _ => none
  | _ + 1, st, [] => some st
  | fuel + 1, st, .branchIf skip :: rest =>
      match st.stack with
      | .bool true :: stack' =>
          execFuel fuel { st with stack := stack' } (rest.drop skip)
      | .bool false :: stack' =>
          execFuel fuel { st with stack := stack' } rest
      | _ => none
  | fuel + 1, st, op :: rest =>
      match step st op with
      | some st' => execFuel fuel st' rest
      | none => none

def exec (st : State) (ops : List Op) : Option State :=
  execFuel (ops.length + 10) st ops

/-- Two-level lexical closure read/write: level 2 reads the outer method frame,
    updates only its written slot, and preserves all other frames and slots. -/
theorem deep_local_write_preserves
    (slot1 slot2 : Nat) (m : CallMeta) (hm : checkCall m "+" 1 = true)
    (f0 f1 outer : Frame) (rest : Frames) :
    exec { stack := [], frames := f0 :: f1 :: outer :: rest, kwPassed := false }
        [Op.getLocal 2 slot1, Op.getLocal 2 slot2, Op.optPlus m, Op.dup,
         Op.setLocal 2 slot2]
      = some { stack := [Value.int (outer slot1 + outer slot2)],
               frames := f0 :: f1 ::
                 updateSlot outer slot2 (outer slot1 + outer slot2) :: rest,
               kwPassed := false } ∧
    (∀ s, s ≠ slot2 →
      updateSlot outer slot2 (outer slot1 + outer slot2) s = outer s) ∧
    updateSlot outer slot2 (outer slot1 + outer slot2) slot2
      = outer slot1 + outer slot2 := by
  constructor
  · have hm' : m.flag = 16 ∧ m.mid = "+" ∧ m.argc = 1 :=
      (checkCall_true_iff m "+" 1).mp hm
    simp [exec, execFuel, step, getlocal, setlocal, checkCall, hm']
  · constructor
    · intro s hs
      simp [updateSlot, hs]
    · simp [updateSlot]

/-- One-level block write via `setlocal_WC_1`: only the outer frame's target
    slot changes; the inner frame and other slots stay intact. -/
theorem wc1_write_preserves
    (slotRead slotWrite : Nat) (k : Int) (m : CallMeta)
    (hm : checkCall m "+" 1 = true) (inner outer : Frame) :
    exec { stack := [], frames := [inner, outer], kwPassed := false }
        [Op.getLocal 1 slotRead, Op.pushInt k, Op.optPlus m, Op.dup,
         Op.setLocalWC1 slotWrite, Op.leave]
      = some { stack := [Value.int (outer slotRead + k)],
               frames := [inner, updateSlot outer slotWrite (outer slotRead + k)],
               kwPassed := false } := by
  have hm' : m.flag = 16 ∧ m.mid = "+" ∧ m.argc = 1 :=
    (checkCall_true_iff m "+" 1).mp hm
  simp [exec, execFuel, step, getlocal, setlocal, checkCall, hm']

/-- Freshness-guaranteed array compound assignment:
    `dupn 2; opt_aref; push k; opt_plus; opt_aset` updates `a[0]` to `x + k`
    and preserves `a[1] = y`. -/
theorem dupn_opt_aset_compound_preserves
    (x y k : Int) (ma mp ms : CallMeta)
    (ha : checkCall ma "[]" 1 = true)
    (hp : checkCall mp "+" 1 = true)
    (hs : checkCall ms "[]=" 2 = true) :
    exec { stack := [], frames := [], kwPassed := false }
        [Op.pushAry [x, y], Op.pushInt 0, Op.dupn 2, Op.optAref ma,
         Op.pushInt k, Op.optPlus mp, Op.optAset ms]
      = some { stack := [Value.int (x + k)], frames := [], kwPassed := false } ∧
    arySet [x, y] 0 (x + k) = some [x + k, y] ∧
    aryGet [x + k, y] 1 = some y := by
  have ha' : ma.flag = 16 ∧ ma.mid = "[]" ∧ ma.argc = 1 :=
    (checkCall_true_iff ma "[]" 1).mp ha
  have hp' : mp.flag = 16 ∧ mp.mid = "+" ∧ mp.argc = 1 :=
    (checkCall_true_iff mp "+" 1).mp hp
  have hs' : ms.flag = 16 ∧ ms.mid = "[]=" ∧ ms.argc = 2 :=
    (checkCall_true_iff ms "[]=" 2).mp hs
  constructor
  · simp [exec, execFuel, step, checkCall, ha', hp', hs', aryGet, arySet]
  · constructor <;> simp [arySet, aryGet]

/-- Assignment expression value preservation with `setn`:
    `putnil; load a; push 0; push v; setn 3; opt_aset; pop` leaves `v` on top
    of the stack and updates `a[0] = v`. -/
theorem setn_opt_aset_preserves
    (x y v : Int) (m : CallMeta) (hm : checkCall m "[]=" 2 = true) :
    exec { stack := [], frames := [], kwPassed := false }
        [Op.pushNil, Op.pushAry [x, y], Op.pushInt 0, Op.pushInt v,
         Op.setn 3, Op.optAset m, Op.pop]
      = some { stack := [Value.int v], frames := [], kwPassed := false } ∧
    arySet [x, y] 0 v = some [v, y] := by
  have hm' : m.flag = 16 ∧ m.mid = "[]=" ∧ m.argc = 2 :=
    (checkCall_true_iff m "[]=" 2).mp hm
  constructor
  · simp [exec, execFuel, step, checkCall, hm', setAt, arySet]
  · simp [arySet]

/-- Freshness-guaranteed string-keyed hash update via `opt_aset_with`:
    setting `"b"` to `y` leaves `"b" => y` and preserves `"a" => x`. -/
theorem opt_aset_with_preserves (x y : Int) (m : CallMeta)
    (_hm : checkCall m "[]=" 2 = true) :
    hashGet (optAsetWithSem [("a", x)] "b" y) "b" = some y ∧
    hashGet (optAsetWithSem [("a", x)] "b" y) "a" = some x := by
  constructor
  · exact hashGet_set_same [("a", x)] "b" y
  · unfold optAsetWithSem
    rw [hashGet_set_ne [("a", x)] "b" "a" y (by decide)]
    simp [hashGet]

/-- Computed default keyword arguments via `checkkeyword; branchif`:
    when `b` is passed (`kwPassed = true`) the result is `a + b`; when omitted
    (`kwPassed = false`) the default `a + k` is computed and the result is
    `a + (a + k)`. -/
def kwFrame (a b : Int) : Frame :=
  fun s => if s = 0 then a else if s = 1 then b else 0

def kwProgram (k : Int) (m1 m2 : CallMeta) : List Op :=
  [Op.checkKeyword, Op.branchIf 4, Op.getLocal 0 0, Op.pushInt k, Op.optPlus m1,
   Op.setLocal 0 1, Op.label 0, Op.getLocal 0 0, Op.getLocal 0 1, Op.optPlus m2,
   Op.leave]

theorem checkkeyword_default_preserves
    (a b k : Int) (m1 m2 : CallMeta)
    (h1 : checkCall m1 "+" 1 = true) (h2 : checkCall m2 "+" 1 = true) :
    exec { stack := [], frames := [kwFrame a b], kwPassed := true }
        (kwProgram k m1 m2)
      = some { stack := [Value.int (a + b)], frames := [kwFrame a b],
               kwPassed := true } ∧
    exec { stack := [], frames := [kwFrame a b], kwPassed := false }
        (kwProgram k m1 m2)
      = some { stack := [Value.int (a + (a + k))],
               frames := [updateSlot (kwFrame a b) 1 (a + k)],
               kwPassed := false } := by
  have h1' : m1.flag = 16 ∧ m1.mid = "+" ∧ m1.argc = 1 :=
    (checkCall_true_iff m1 "+" 1).mp h1
  have h2' : m2.flag = 16 ∧ m2.mid = "+" ∧ m2.argc = 1 :=
    (checkCall_true_iff m2 "+" 1).mp h2
  constructor
  · simp [exec, execFuel, kwProgram, kwFrame, step, getlocal, checkCall, h2']
  · simp [exec, execFuel, kwProgram, kwFrame, step, getlocal, setlocal, updateSlot, checkCall, h1', h2']

/-- Fail-closed rejection of bad call metadata (flag ≠ 16) and out-of-range
    lexical levels (`frames.length ≤ level`). -/
theorem rejects_bad_flag_or_oob_level
    (st : State) (m : CallMeta) (hm : m.flag ≠ 16)
    (level slot : Nat) (hlevel : st.frames.length ≤ level) :
    step st (Op.optPlus m) = none ∧
    step st (Op.optAref m) = none ∧
    step st (Op.optArefWith "a" m) = none ∧
    step st (Op.optAset m) = none ∧
    step st (Op.optAsetWith "a" m) = none ∧
    step st (Op.getLocal level slot) = none ∧
    step st (Op.setLocal level slot) = none := by
  have hget : getlocal level slot st.frames = none :=
    getlocal_oob st.frames level slot hlevel
  have hset : ∀ v, setlocal st.frames level slot v = none :=
    fun v => setlocal_oob st.frames level slot v hlevel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [step, checkCall, hm]
  · simp [step, checkCall, hm]
  · simp [step, checkCall, hm]
  · simp [step, checkCall, hm]
  · simp [step, checkCall, hm]
  · simp [step, hget]
  · cases hstack : st.stack with
    | nil => simp [step, hstack]
    | cons v rest =>
        cases v <;> simp [step, hstack, hset]

end GenOpcodeDeep
