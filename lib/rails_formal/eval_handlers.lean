namespace EvalScope

def decodeArm (slots : Nat) (child cleanup : Bool) (raw : List Raw) : Option (List Op) := do
  let code ← raw.mapM (decodeArmOp child slots)
  let depth ← code.foldlM height 0
  guard (depth == if cleanup then 0 else 1)
  pure (code ++ if cleanup then [.push 0,.leave] else [.leave])

def decodeRecovery (slots : Nat) (raw : List Raw) : Option (List Op) := do
  let .arg "getlocal_WC_0" 3 :: .constant "ZeroDivisionError" :: .arg "checkmatch" 3 ::
      .branch miss :: rest := raw | none
  let .arg "throw" 0 :: .arg "getlocal_WC_0" 3 :: .mark target :: .op "leave" :: body :=
    rest.reverse | none
  guard (miss == target)
  decodeArm slots true false body.reverse

def decodeHandlers (slots : Nat) (text : List Nat) (raw : Caller) : Option Arms := do
  let .mark entry :: .op "putself" :: .script bytes :: .send "opt_send_without_block" "eval" 20 1 ::
      .mark stop :: tail := raw.1 | none
  guard (bytes == text && entry != stop)
  let (recovery, resume, rest, entries) ← match raw.2 with
    | ("rescue",a,b,c,0,child) :: ("retry",d,e,f,0,[]) :: more => do
      let .op "nop" :: .mark next :: after := tail | none
      guard (a == entry && b == stop && c == next && d == stop && e == next && f == entry &&
        next != entry && next != stop)
      let code ← decodeRecovery slots child
      pure (some code, next, after, more)
    | entries => pure (none, stop, tail, entries)
  match entries, rest with
  | [], [.op "leave"] =>
    guard recovery.isSome
    pure (recovery,none,none)
  | [("ensure",a,b,c,1,child)], inlineCode => do
    let .op "leave" :: .mark dest :: normal := inlineCode.reverse | none
    guard (a == entry && b == resume && c == dest && dest != entry && dest != stop && dest != resume)
    let .arg "throw" 0 :: .arg "getlocal_WC_0" 3 :: exceptional := child.reverse | none
    let clean ← decodeArm slots true true exceptional.reverse
    let inlineArm ← decodeArm slots false true normal.reverse
    pure (recovery,some clean,some inlineArm)
  | _, _ => none

inductive ArmExpr where
  | literal (value : Int)
  | read (index : Nat)
  | store (index : Nat) (rhs : ArmExpr)
  | unary (op : Op) (arg : ArmExpr)
  | binary (op : Op) (lhs rhs : ArmExpr)

def lowerExpr (slots : Nat) : ArmExpr → List Op
  | .literal n => [.push n]
  | .read i => [.get 0 (slots + 2 - i)]
  | .store i rhs => lowerExpr slots rhs ++ [.dup, .put 0 (slots + 2 - i)]
  | .unary op arg => lowerExpr slots arg ++ [op]
  | .binary op lhs rhs => lowerExpr slots lhs ++ lowerExpr slots rhs ++ [op]

abbrev LocalFrame (n : Nat) := { f : Frame // f.length = n }
abbrev ArmResult := Option (Outcome × List Frame)

def ArmExpr.valid (n : Nat) : ArmExpr → Bool
  | .literal _ => true
  | .read i => i < n
  | .store i rhs => i < n && rhs.valid n
  | .unary op a => height 1 op == some 1 && a.valid n
  | .binary op a b => (match op with
      | .add | .sub | .mul | .floorDiv | .floorMod | .bitAnd | .bitOr | .bitXor => true
      | _ => false) && a.valid n && b.valid n

def sourceUnary (op : Op) (x : Int) (k : Int → ArmResult) : ArmResult :=
  match op with
  | .positive => k x
  | .negate => k (-x)
  | .complement => k (-x-1)
  | .absolute | .magnitude => k (Int.ofNat x.natAbs)
  | .successor | .nextInt => k (x+1)
  | .predecessor => k (x-1)
  | _ => none

def sourceBinary (op : Op) (x y : Int) (fs : List Frame) (k : Int → ArmResult) : ArmResult :=
  match op with
  | .add => k (x+y)
  | .sub => k (x-y)
  | .mul => k (x*y)
  | .bitAnd => k (bitAnd x y)
  | .bitOr => k (bitOr x y)
  | .bitXor => k (bitXor x y)
  | .floorDiv => if y == 0 then some (.zeroDivisionError,fs) else k (Int.fdiv x y)
  | .floorMod => if y == 0 then some (.zeroDivisionError,fs) else k (Int.fmod x y)
  | _ => none

-- Source evaluation uses forward local indices and has no operand stack.
def sourceExpr {n : Nat} (tail : List Frame) :
    ArmExpr → LocalFrame n → (Int → LocalFrame n → ArmResult) → ArmResult
  | .literal x, f, k => k x f
  | .read i, f, k => do
    let some (some x) := f.val[i]? | none
    k x f
  | .store i rhs, f, k => sourceExpr tail rhs f fun x g =>
    k x ⟨g.val.set i (some x), by simp [g.property]⟩
  | .unary op arg, f, k => sourceExpr tail arg f fun x g =>
    sourceUnary op x (fun v => k v g)
  | .binary op lhs rhs, f, k => sourceExpr tail lhs f fun x g =>
    sourceExpr tail rhs g fun y h => sourceBinary op x y (h.val :: tail) (fun v => k v h)

theorem localIndex {n i : Nat} (f : LocalFrame n) (hi : i < n) :
    slot f.val (n + 2 - i) = some i := by
  unfold slot
  rw [f.property]
  have bounds : 3 ≤ n + 2 - i ∧ n + 2 - i ≤ n + 2 := ⟨by omega, Nat.sub_le _ _⟩
  simp [bounds, Nat.sub_sub_self (show i ≤ n + 2 by omega)]

theorem lowerExprCorrect {n : Nat} (e : ArmExpr) (ok : e.valid n = true)
    (f : LocalFrame n) (tail : List Frame) (s : List Int) (code : List Op) :
    runOutcome (lowerExpr n e ++ code) (f.val :: tail) s =
      sourceExpr tail e f (fun v g => runOutcome code (g.val :: tail) (v :: s)) := by
  induction e generalizing f s code with
  | literal => rfl
  | read i =>
    simp only [ArmExpr.valid, decide_eq_true_eq] at ok
    simp [lowerExpr, runOutcome, localIndex f ok, sourceExpr]
  | store i rhs ih =>
    simp only [ArmExpr.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [lowerExpr, List.append_assoc, ih ok.2, sourceExpr]
    congr 1
    funext x g
    simp [runOutcome, localIndex g ok.1]
  | unary op a ih =>
    simp only [ArmExpr.valid, Bool.and_eq_true] at ok
    rw [lowerExpr, List.append_assoc, ih ok.2, sourceExpr]
    congr 1
    funext x g
    cases op <;> first | rfl | simp [height] at ok
  | binary op a b ia ib =>
    simp only [ArmExpr.valid, Bool.and_eq_true] at ok
    rw [lowerExpr, List.append_assoc, List.append_assoc, ia ok.1.2, sourceExpr]
    congr 1
    funext x g
    rw [ib ok.2]
    congr 1
    funext y h
    cases op <;> first | rfl | simp at ok

def discardExpr (slots : Nat) : ArmExpr → List Op
  | .store i rhs => lowerExpr slots rhs ++ [.put 0 (slots + 2 - i)]
  | other => lowerExpr slots other ++ [.pop]

def lowerRecovery (slots : Nat) : List ArmExpr → List Op
  | [] => []
  | [last] => lowerExpr slots last ++ [.leave]
  | first :: rest => discardExpr slots first ++ lowerRecovery slots rest

def lowerCleanup (slots : Nat) (body : List ArmExpr) : List Op :=
  body.flatMap (discardExpr slots) ++ [.push 0, .leave]

theorem discardExprCorrect {n : Nat} (e : ArmExpr) (ok : e.valid n = true)
    (f : LocalFrame n) (tail : List Frame) (s : List Int) (code : List Op) :
    runOutcome (discardExpr n e ++ code) (f.val :: tail) s =
      sourceExpr tail e f (fun _ g => runOutcome code (g.val :: tail) s) := by
  cases e with
  | store i rhs =>
    simp only [ArmExpr.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [discardExpr, List.append_assoc, lowerExprCorrect rhs ok.2, sourceExpr]
    congr 1
    funext x g
    simp [runOutcome, localIndex g ok.1]
  | _ =>
    rw [discardExpr, List.append_assoc, lowerExprCorrect _ ok]
    rfl
    all_goals simp

def evalRecovery {n : Nat} (tail : List Frame) : List ArmExpr → LocalFrame n → ArmResult
  | [], _ => none
  | [e], f => sourceExpr tail e f fun v g => some (.returned v,g.val :: tail)
  | e :: rest, f => sourceExpr tail e f fun _ g => evalRecovery tail rest g

def evalCleanup {n : Nat} (tail : List Frame) : List ArmExpr → LocalFrame n → ArmResult
  | [], f => some (.returned 0,f.val :: tail)
  | e :: rest, f => sourceExpr tail e f fun _ g => evalCleanup tail rest g

theorem lowerRecoveryCorrect {n : Nat} (body : List ArmExpr)
    (ok : body.all (ArmExpr.valid n) = true) (f : LocalFrame n) (tail : List Frame) :
    runOutcome (lowerRecovery n body) (f.val :: tail) [] = evalRecovery tail body f := by
  induction body generalizing f with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    cases rest with
    | nil =>
      rw [lowerRecovery, lowerExprCorrect _ ok.1, evalRecovery]
      rfl
    | cons a more =>
      rw [lowerRecovery, discardExprCorrect _ ok.1, evalRecovery]
      congr 1
      funext _ g
      exact ih ok.2 g
      all_goals simp

theorem lowerCleanupCorrect {n : Nat} (body : List ArmExpr)
    (ok : body.all (ArmExpr.valid n) = true) (f : LocalFrame n) (tail : List Frame) :
    runOutcome (lowerCleanup n body) (f.val :: tail) [] = evalCleanup tail body f := by
  induction body generalizing f with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rw [lowerCleanup, List.flatMap_cons, List.append_assoc, discardExprCorrect _ ok.1, evalCleanup]
    congr 1
    funext _ g
    exact ih ok.2 g

def runArm (fs : List Frame) (arm : Option (List Op)) :=
  arm.map fun code => runOutcome code fs []

theorem decodedArmsCorrect {n : Nat} (rescue cleanup : Option (List ArmExpr))
    (ok : (rescue.getD [] ++ cleanup.getD []).all (ArmExpr.valid n) = true)
    (decoded : Option Arms)
    (agree : decoded = some (rescue.map (lowerRecovery n), cleanup.map (lowerCleanup n),
      cleanup.map (lowerCleanup n))) (f : LocalFrame n) (tail : List Frame) :
    decoded.map (fun a => (runArm (f.val :: tail) a.1, runArm (f.val :: tail) a.2.1,
      runArm (f.val :: tail) a.2.2)) =
    some (rescue.map (fun b => evalRecovery tail b f), cleanup.map (fun b => evalCleanup tail b f),
      cleanup.map (fun b => evalCleanup tail b f)) := by
  simp only [List.all_append, Bool.and_eq_true] at ok
  rw [agree]
  cases rescue <;> cases cleanup <;>
    simp only [Option.getD_some, Option.map_some, Option.map_none, runArm] at *
  all_goals simp only [lowerRecoveryCorrect _ ok.1, lowerCleanupCorrect _ ok.2]

def frameFits (n : Nat) : Result → Prop
  | none => True
  | some (_, f :: _) => f.length = n
  | _ => False

theorem exprFits {n : Nat} (e : ArmExpr) (tail : List Frame) (f : LocalFrame n)
    (k : Int → LocalFrame n → ArmResult) (ok : ∀ v g, frameFits n (k v g)) :
    frameFits n (sourceExpr tail e f k) := by
  induction e generalizing f k with
  | literal => exact ok _ _
  | read i =>
    rw [sourceExpr]
    cases h : f.val[i]? with
    | none => trivial
    | some x => cases x <;> first | trivial | exact ok _ _
  | store i rhs ih =>
    rw [sourceExpr]
    apply ih
    exact fun _ _ => ok _ _
  | unary op a ih =>
    rw [sourceExpr]
    apply ih
    intro x g
    cases op <;> first | trivial | exact ok _ _
  | binary op a b ia ib =>
    rw [sourceExpr]
    apply ia
    intro x g
    apply ib
    intro y h
    cases op <;> first | trivial | exact ok _ _ | (rw [sourceBinary]; split; exact h.property; exact ok _ _)

theorem recoveryFits {n : Nat} (body : List ArmExpr) (tail : List Frame) (f : LocalFrame n) :
    frameFits n (evalRecovery tail body f) := by
  induction body generalizing f with
  | nil => trivial
  | cons e rest ih =>
    cases rest with
    | nil =>
      rw [evalRecovery]
      exact exprFits _ _ _ _ (fun _ g => g.property)
    | cons a more =>
      rw [evalRecovery]
      · exact exprFits _ _ _ _ (fun _ g => ih g)
      · simp

def sourceFinish (pending : Result) (cleanup : Option (List ArmExpr)) : Result :=
  match pending, cleanup with
  | _, none => pending
  | some (prior,f :: tail), some body => do
    let (out,fs) ← evalCleanup tail body (n := f.length) ⟨f,rfl⟩
    match out with
    | .returned _ => some (prior,fs)
    | .zeroDivisionError => some (.zeroDivisionError,fs)
  | _, _ => none

def sourceHandle (body : Result) (rescue cleanup : Option (List ArmExpr)) : Result :=
  match body with
  | some (out,_ :: f :: tail) =>
    let pending := match out,rescue with
      | .zeroDivisionError, some arm => evalRecovery tail arm (n := f.length) ⟨f,rfl⟩
      | _, _ => some (out,f :: tail)
    sourceFinish pending cleanup
  | _ => none

theorem finishCorrect {n : Nat} (pending : Result) (fits : frameFits n pending)
    (cleanup : Option (List ArmExpr)) (ok : (cleanup.getD []).all (ArmExpr.valid n) = true) :
    finish pending (cleanup.map (lowerCleanup n)) = sourceFinish pending cleanup := by
  rcases pending with _ | ⟨prior, _ | ⟨f,tail⟩⟩
  · cases cleanup <;> rfl
  · contradiction
  · change f.length = n at fits
    subst n
    cases cleanup with
    | none => rfl
    | some arm =>
      have eq := lowerCleanupCorrect arm ok (n := f.length) ⟨f,rfl⟩ tail
      simp [finish, sourceFinish, eq]

def callerFits (n : Nat) : Result → Prop
  | none => True
  | some (_, _ :: f :: _) => f.length = n
  | _ => False

theorem handleCorrect {n : Nat} (body : Result) (fits : callerFits n body)
    (rescue cleanup : Option (List ArmExpr))
    (ok : (rescue.getD [] ++ cleanup.getD []).all (ArmExpr.valid n) = true) :
    handle body (rescue.map (lowerRecovery n)) (cleanup.map (lowerCleanup n)) =
      sourceHandle body rescue cleanup := by
  simp only [List.all_append, Bool.and_eq_true] at ok
  rcases body with _ | ⟨out, _ | ⟨inner, _ | ⟨f,tail⟩⟩⟩
  · rfl
  · contradiction
  · contradiction
  · change f.length = n at fits
    subst n
    cases out with
    | returned v => exact finishCorrect (some (.returned v,f :: tail)) rfl cleanup ok.2
    | zeroDivisionError =>
      cases rescue with
      | none => exact finishCorrect (some (.zeroDivisionError,f :: tail)) rfl cleanup ok.2
      | some arm =>
        change finish (runOutcome (lowerRecovery f.length arm) (f :: tail) []) _ = _
        have eq := lowerRecoveryCorrect arm ok.1 (n := f.length) ⟨f,rfl⟩ tail
        rw [show runOutcome (lowerRecovery f.length arm) (f :: tail) [] = _ from eq]
        exact finishCorrect _ (recoveryFits arm tail (n := f.length) ⟨f,rfl⟩) cleanup ok.2

-- Slot numbers are relative to the caller. An eval-local store at depth 0
-- cannot initialize a caller slot with the same number.
def stores (depth : Nat) (early : Bool) : List Op → List Nat
  | [] => []
  | .put d n :: rest =>
    if d == depth then n :: stores depth early rest else stores depth early rest
  | .floorDiv :: rest | .floorMod :: rest =>
    if early then [] else stores depth early rest
  | _ :: rest => stores depth early rest

def armReads (initialized : List Nat) : List Op → Bool
  | [] => true
  | .get 0 n :: rest => initialized.contains n && armReads initialized rest
  | .put 0 n :: rest => armReads (n :: initialized) rest
  | .get .. :: _ | .put .. :: _ => false
  | _ :: rest => armReads initialized rest

theorem literalDivisionStep (n x : Int) (rest : List Op) (fs : List Frame) (stack : List Int) :
    runOutcome (.push n :: .floorDiv :: rest) fs (x :: stack) =
      (if n == 0 then some (.zeroDivisionError,fs)
       else runOutcome rest fs (Int.fdiv x n :: stack)) := by rfl

theorem literalModuloStep (n x : Int) (rest : List Op) (fs : List Frame) (stack : List Int) :
    runOutcome (.push n :: .floorMod :: rest) fs (x :: stack) =
      (if n == 0 then some (.zeroDivisionError,fs)
       else runOutcome rest fs (Int.fmod x n :: stack)) := by rfl

-- None denotes an unknown integer, including a value outside the analysis budget.
def keepConstant (n : Int) : Option Int :=
  if n.natAbs < (2^128)^8 then some n else none

def unaryConstant (op : Op) (x : Int) : Option Int :=
  match op with
  | .positive => keepConstant x
  | .negate => keepConstant (-x)
  | .absolute | .magnitude => keepConstant (Int.ofNat x.natAbs)
  | .complement => keepConstant (-x-1)
  | .successor | .nextInt => keepConstant (x+1)
  | .predecessor => keepConstant (x-1)
  | _ => none

def binaryConstant (op : Op) (x y : Int) : Option Int :=
  match op with
  | .add => keepConstant (x+y)
  | .sub => keepConstant (x-y)
  | .mul => keepConstant (x*y)
  | .floorDiv => keepConstant (Int.fdiv x y)
  | .bitAnd => keepConstant (bitAnd x y)
  | .bitOr => keepConstant (bitOr x y)
  | .bitXor => keepConstant (bitXor x y)
  | .floorMod => keepConstant (Int.fmod x y)
  | _ => none

inductive IntFact where
  | unknown
  | exact (n : Int)
  | nonzero
  deriving DecidableEq

def IntFact.value : IntFact → Option Int
  | .exact n => some n
  | _ => none

def IntFact.ofValue (x : Option Int) : IntFact :=
  (x.map IntFact.exact).getD .unknown

def IntFact.includes : IntFact → Int → Prop
  | .unknown, _ => True
  | .exact n, x => x = n
  | .nonzero, x => x ≠ 0

def IntFact.join (a b : IntFact) : IntFact :=
  if a = b then a
  else if a = .unknown ∨ b = .unknown ∨ a = .exact 0 ∨ b = .exact 0 then .unknown
  else .nonzero

theorem joinIncludes (a b : IntFact) (x : Int)
    (h : a.includes x ∨ b.includes x) : (a.join b).includes x := by
  unfold IntFact.join
  split
  · subst b
    exact h.elim id id
  · split
    · trivial
    · cases a <;> cases b <;> simp_all [IntFact.includes] <;> omega

theorem joinedDivisorNonzero (a b : IntFact) (x : Int)
    (joined : a.join b = .nonzero) (h : a.includes x ∨ b.includes x) : x ≠ 0 := by
  have hx := joinIncludes a b x h
  rw [joined] at hx
  exact hx

def IntFact.signed (op : Op) (a : IntFact) : IntFact :=
  match op, a with
  | .absolute, .nonzero | .magnitude, .nonzero => .nonzero
  | .positive, .nonzero | .negate, .nonzero => .nonzero
  | _, _ => .ofValue (a.value.bind (unaryConstant op))

def IntFact.product : IntFact → IntFact → IntFact
  | .exact x, .exact y => .ofValue (keepConstant (x*y))
  | .nonzero, .nonzero => .nonzero
  | .nonzero, .exact n | .exact n, .nonzero => if n = 0 then .unknown else .nonzero
  | _, _ => .unknown

theorem keptIncludes (x : Int) : (IntFact.ofValue (keepConstant x)).includes x := by
  unfold keepConstant
  split <;> simp [IntFact.ofValue, IntFact.includes]

theorem absoluteIncludes (a : IntFact) (x : Int) (h : a.includes x) :
    (a.signed .absolute).includes (Int.ofNat x.natAbs) ∧
    (a.signed .magnitude).includes (Int.ofNat x.natAbs) := by
  cases a with
  | exact n =>
    change x = n at h
    subst n
    exact ⟨keptIncludes _, keptIncludes _⟩
  | unknown => exact ⟨True.intro, True.intro⟩
  | nonzero =>
    change x ≠ 0 at h
    have hn : Int.ofNat x.natAbs ≠ 0 := by simp [h]
    exact ⟨hn, hn⟩

theorem signIncludes (a : IntFact) (x : Int) (h : a.includes x) :
    (a.signed .positive).includes x ∧ (a.signed .negate).includes (-x) := by
  cases a with
  | exact n =>
    change x = n at h
    subst n
    exact ⟨keptIncludes x, keptIncludes (-x)⟩
  | unknown => exact ⟨True.intro, True.intro⟩
  | nonzero => exact ⟨h, Int.neg_ne_zero.mpr h⟩

theorem productIncludes (a b : IntFact) (x y : Int)
    (hx : a.includes x) (hy : b.includes y) : (a.product b).includes (x*y) := by
  cases a <;> cases b <;> simp_all [IntFact.product, IntFact.includes]
  all_goals first | apply keptIncludes | (rename_i n; by_cases hn : n = 0 <;> simp_all)

abbrev KnownSlots := Nat → Nat → IntFact

structure AccessSummary where
  path : List Op
  normal : Option KnownSlots
  faults : Option KnownSlots

def mergeFacts : Option KnownSlots → Option KnownSlots → Option KnownSlots
  | none, y => y
  | x, none => x
  | some f, some g => some (fun d i => (f d i).join (g d i))

def callerFacts (f : KnownSlots) : KnownSlots := fun d i => f (d+1) i

def AccessSummary.prepend (a : AccessSummary) (op : Op) : AccessSummary :=
  {a with path := op :: a.path}

-- Project to accesses and possible faults, stopping at a guaranteed fault.
def projectAccess : List Op → List IntFact → KnownSlots → AccessSummary
  | [], _, _ => ⟨[],none,none⟩
  | .push n :: rest, s, f => projectAccess rest (.exact n :: s) f
  | .get d i :: rest, s, f => (projectAccess rest (f d i :: s) f).prepend (.get d i)
  | .put d i :: rest, x :: s, f =>
    (projectAccess rest s (fun a b => if a == d && b == i then x else f a b)).prepend (.put d i)
  | .dup :: rest, x :: s, f => projectAccess rest (x :: x :: s) f
  | .pop :: rest, _ :: s, f => projectAccess rest s f
  | .leave :: _, _, f => ⟨[.leave],some f,none⟩
  | op :: rest, x :: s, f =>
    match op with
    | .bitAnd | .bitOr | .bitXor
    | .add | .sub | .mul | .floorDiv | .floorMod =>
      match s with
      | y :: tail =>
        let result := match op with
          | .mul => y.product x
          | _ => IntFact.ofValue (y.value.bind fun l => x.value.bind (binaryConstant op l))
        let next := projectAccess rest (result :: tail) f
        match op, x with
        | .floorDiv, .exact 0 | .floorMod, .exact 0 => ⟨[op],none,some f⟩
        | .floorDiv, .unknown | .floorMod, .unknown =>
          {next with path := op :: next.path, faults := mergeFacts (some f) next.faults}
        | _, _ => next
      | [] => ⟨[op],none,none⟩
    | _ => projectAccess rest (x.signed op :: s) f
  | op :: _, [], _ => ⟨[op],none,none⟩

def accessPath (ops : List Op) := (projectAccess ops [] (fun _ _ => .unknown)).path

def handlerReads (body : List Op) (frames : List Frame)
    (recovery cleanup : Option (List Op)) : Bool :=
  match frames with
  | _ :: caller :: _ =>
    let inputs := (List.range caller.length).filterMap fun i =>
      if (caller[i]?.join).isSome then some (caller.length + 2 - i) else none
    let summary := projectAccess body [] (fun _ _ => .unknown)
    let body := summary.path
    let normal := stores 1 false body ++ inputs
    let failed := stores 1 true body ++ inputs
    let failedFacts := summary.faults.map callerFacts
    let rescued := projectAccess (recovery.getD [.leave]) [] (failedFacts.getD (fun _ _ => .unknown))
    let cleanupFacts := mergeFacts (summary.normal.map callerFacts)
      (if failedFacts.isSome then mergeFacts rescued.normal rescued.faults else none)
    let rescueCode := rescued.path
    let ensureCode := (projectAccess (cleanup.getD []) [] (cleanupFacts.getD (fun _ _ => .unknown))).path
    let returns := body.any fun op => match op with
      | .leave => true
      | _ => false
    let mayFail := body.any fun op => match op with
      | .floorDiv | .floorMod => true
      | _ => false
    (!returns || armReads normal ensureCode) &&
      (!mayFail || (armReads failed rescueCode &&
        armReads (stores 0 true rescueCode ++ failed) ensureCode))
  | _ => false

end EvalScope
