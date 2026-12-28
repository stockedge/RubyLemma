import Std

/-!
W228: Kotlin 2.2.21 Deep Verification Stack.

This module models and proves six core properties of Kotlin 2.2.21 on JVM 21:

1. Safe-call (`?.`) + Elvis (`?:`) totality vs non-null assertion (`!!`) NPE
   counterexample (`kotlin_null_safety_elvis_and_bang_npe_counterexample`).
2. Exhaustive `when` over `sealed class Role` (`Admin` / `Reader` / `Guest`)
   and smart-cast payload access (`kotlin_sealed_when_exhaustive_and_smart_cast_sound`).
3. `tailrec` sum-down loop closed form and JVM `int32` two's-complement wrap
   (`kotlin_tailrec_loop_and_int32_wrap_sound`).
4. Lowered JVM bytecode sequence (`ifnull`, `instanceof`, `checkcast`,
   `invokevirtual`, `getfield`) refining Kotlin null-safe `sealed class`
   evaluation (`kotlin_jvm_bytecode_instanceof_checkcast_refines`).
5. `kotlinx.coroutines.sync.Mutex` conservation vs unsynchronized coroutine
   lost-update race counterexample
   (`kotlin_coroutine_mutex_conserves_vs_unsync_race_counterexample`).
6. Java platform-type (`String!`) nullability escape or `kotlin-reflect`
   dynamic dispatch failing closed to `unknown` and `normativeApproved = false`
   (`kotlin_java_platform_type_or_reflection_fails_closed`).

All syntax in this file is pure ASCII.
-/

namespace KotlinDeepVerification

/-! ## 1. Kotlin null-safety (`?.`, `?:`, `!!`) -/

inductive KotlinResult (alpha : Type) where
  | ok (value : alpha)
  | npe
  deriving Repr, BEq, DecidableEq

/-- Safe-call `opt?.let(f)`. -/
def safeCall {alpha beta : Type} (opt : Option alpha) (f : alpha -> beta) :
    Option beta :=
  opt.map f

/-- Elvis operator `opt ?: fallback`. -/
def elvis {alpha : Type} (opt : Option alpha) (fallback : alpha) : alpha :=
  opt.getD fallback

/-- Safe-call combined with Elvis fallback: always total, never throws NPE. -/
def safeCallElvis {alpha beta : Type} (opt : Option alpha)
    (f : alpha -> beta) (fallback : beta) : KotlinResult beta :=
  KotlinResult.ok (elvis (safeCall opt f) fallback)

/-- Non-null assertion `opt!!`: throws `NullPointerException` on `none`. -/
def bangBang {alpha : Type} (opt : Option alpha) : KotlinResult alpha :=
  match opt with
  | some v => KotlinResult.ok v
  | none => KotlinResult.npe

/-- Theorem 1: safe-call `?.` + Elvis `?:` is total and never throws on `none`,
whereas non-null assertion `!!` on `none` throws `NullPointerException`. -/
theorem kotlin_null_safety_elvis_and_bang_npe_counterexample
    (opt : Option Int) (f : Int -> Int) (fallback : Int) :
    safeCallElvis opt f fallback =
      KotlinResult.ok (match opt with | some x => f x | none => fallback) /\
    safeCallElvis (none : Option Int) f fallback = KotlinResult.ok fallback /\
    bangBang (none : Option Int) = KotlinResult.npe := by
  constructor
  case left =>
    cases opt <;> rfl
  case right =>
    constructor <;> rfl

/-! ## 2. JVM `int32` wraparound and `tailrec` loop -/

def int32Min : Int := -2147483648
def int32Max : Int := 2147483647
def int32Mod : Int := 4294967296

/-- Kotlin `Int` / JVM 32-bit two's-complement wraparound. -/
def int32Wrap (x : Int) : Int :=
  (x + 2147483648) % 4294967296 - 2147483648

/-- Kotlin `tailrec fun sumDown(n: Int, acc: Int = 0): Int`. -/
def tailrecSumDown : Nat -> Nat -> Nat
  | 0, acc => acc
  | n + 1, acc => tailrecSumDown n (acc + (n + 1))

private theorem tailrecSumDown_double (n acc : Nat) :
    2 * tailrecSumDown n acc = 2 * acc + n * (n + 1) := by
  induction n generalizing acc with
  | zero =>
      simp [tailrecSumDown]
  | succ k ih =>
      simp only [tailrecSumDown]
      rw [ih (acc + (k + 1))]
      have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
        calc
          (k + 1) * (k + 1 + 1) = (k + 1) * (k + 2) := rfl
          _ = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
          _ = k * (k + 1) + 2 * (k + 1) := by
            rw [Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
      omega

/-- Theorem 3: `tailrec` sum-down loop matches closed-form `n * (n + 1) / 2`
and Kotlin `Int` 32-bit wraparound matches JVM `int32` bounds and wrap edges. -/
theorem kotlin_tailrec_loop_and_int32_wrap_sound (n : Nat) (x : Int) :
    tailrecSumDown n 0 = n * (n + 1) / 2 /\
    (int32Min <= int32Wrap x /\ int32Wrap x <= int32Max) /\
    int32Wrap (int32Max + 1) = int32Min /\
    int32Wrap (int32Min - 1) = int32Max := by
  constructor
  case left =>
    have h := tailrecSumDown_double n 0
    omega
  case right =>
    constructor
    case left =>
      unfold int32Min int32Max int32Wrap
      omega
    case right =>
      constructor <;> decide

/-! ## 3. Exhaustive `sealed class Role` and smart-cast policy -/

inductive Role where
  | admin
  | reader (enabled : Bool)
  | guest
  deriving Repr, BEq, DecidableEq

/-- Virtual method `Role.score(base: Int): Int` with JVM `int32` wrap. -/
def roleScore (r : Role) (base : Int) : Int :=
  int32Wrap (base + match r with
    | Role.admin => 10
    | Role.reader _ => 1
    | Role.guest => -1)

/-- Exhaustive `when (role)` access policy with smart-cast payload access. -/
def whenRoleAllowed (r : Role) (value : Int) : Bool :=
  match r with
  | Role.admin => true
  | Role.reader enabled => enabled && decide (value >= 0)
  | Role.guest => false

/-- Null-safe `decideAccess(role: Role?, base: Int)`. -/
def decideAccess (role : Option Role) (base : Int) : Option (Prod Int Bool) :=
  match role with
  | none => none
  | some r =>
      let v := roleScore r base
      some (v, whenRoleAllowed r v)

/-- Theorem 2: exhaustive `when` over `sealed class Role` covers every branch
and smart-cast payload access matches exact access-control policy. -/
theorem kotlin_sealed_when_exhaustive_and_smart_cast_sound
    (r : Role) (base : Int) :
    (exists out : Prod Int Bool, decideAccess (some r) base = some out) /\
    (match r with
     | Role.admin =>
         decideAccess (some r) base = some (int32Wrap (base + 10), true)
     | Role.reader enabled =>
         decideAccess (some r) base =
           some (int32Wrap (base + 1),
                 enabled && decide (int32Wrap (base + 1) >= 0))
     | Role.guest =>
         decideAccess (some r) base = some (int32Wrap (base - 1), false)) := by
  cases r with
  | admin =>
      constructor
      case left =>
        exact Exists.intro (int32Wrap (base + 10), true) rfl
      case right =>
        rfl
  | reader enabled =>
      constructor
      case left =>
        exact Exists.intro
          (int32Wrap (base + 1), enabled && decide (int32Wrap (base + 1) >= 0))
          rfl
      case right =>
        rfl
  | guest =>
      constructor
      case left =>
        refine Exists.intro (int32Wrap (base + (-1)), false) ?_
        rfl
      case right =>
        simp [decideAccess, roleScore, whenRoleAllowed, Int.sub_eq_add_neg]

/-! ## 4. Lowered JVM bytecode (`ifnull`, `instanceof`, `checkcast`, `invokevirtual`, `getfield`) -/

inductive JvmClassTag where
  | roleAdmin
  | roleReader
  | roleGuest
  deriving Repr, BEq, DecidableEq

inductive JvmVal where
  | vNull
  | vRef (role : Role)
  | vInt (n : Int)
  | vBool (b : Bool)
  deriving Repr, BEq, DecidableEq

inductive JvmFault where
  | nullPointerException
  | classCastException
  | noWhenBranchMatched
  | stackUnderflow
  | invalidPc
  | outOfFuel
  deriving Repr, BEq, DecidableEq

inductive JvmInsn where
  | aloadRole
  | iloadBase
  | ifnull (target : Nat)
  | instanceof (cls : JvmClassTag)
  | ifeq (target : Nat)
  | checkcast (cls : JvmClassTag)
  | invokevirtualScore
  | getfieldReaderEnabled
  | evalReaderGuard
  | pushBool (b : Bool)
  | returnPair
  | returnNone
  | throwNoWhenBranch
  deriving Repr, BEq, DecidableEq

def matchesClassTag (r : Role) (cls : JvmClassTag) : Bool :=
  match r, cls with
  | Role.admin, JvmClassTag.roleAdmin => true
  | Role.reader _, JvmClassTag.roleReader => true
  | Role.guest, JvmClassTag.roleGuest => true
  | _, _ => false

/-- Lowered JVM 21 bytecode sequence for `decideAccess(role: Role?, base: Int)`. -/
def loweredDecideBytecode : List JvmInsn :=
  [ JvmInsn.aloadRole,                      -- 0
    JvmInsn.ifnull 24,                      -- 1
    JvmInsn.aloadRole,                      -- 2
    JvmInsn.iloadBase,                      -- 3
    JvmInsn.invokevirtualScore,             -- 4
    JvmInsn.aloadRole,                      -- 5
    JvmInsn.instanceof JvmClassTag.roleReader, -- 6
    JvmInsn.ifeq 13,                        -- 7
    JvmInsn.aloadRole,                      -- 8
    JvmInsn.checkcast JvmClassTag.roleReader, -- 9
    JvmInsn.getfieldReaderEnabled,          -- 10
    JvmInsn.evalReaderGuard,                -- 11
    JvmInsn.returnPair,                     -- 12
    JvmInsn.aloadRole,                      -- 13
    JvmInsn.instanceof JvmClassTag.roleAdmin, -- 14
    JvmInsn.ifeq 18,                        -- 15
    JvmInsn.pushBool true,                  -- 16
    JvmInsn.returnPair,                     -- 17
    JvmInsn.aloadRole,                      -- 18
    JvmInsn.instanceof JvmClassTag.roleGuest, -- 19
    JvmInsn.ifeq 23,                        -- 20
    JvmInsn.pushBool false,                 -- 21
    JvmInsn.returnPair,                     -- 22
    JvmInsn.throwNoWhenBranch,              -- 23
    JvmInsn.returnNone                      -- 24
  ]

def roleToJvmVal (role : Option Role) : JvmVal :=
  match role with
  | none => JvmVal.vNull
  | some r => JvmVal.vRef r

/-- Total fuel-bounded JVM bytecode interpreter for the lowered instruction set. -/
def execJvm (code : List JvmInsn) (roleArg : JvmVal) (baseArg : Int) :
    Nat -> Nat -> List JvmVal -> Except JvmFault (Option (Prod Int Bool))
  | 0, _, _ => Except.error JvmFault.outOfFuel
  | fuel + 1, pc, stack =>
      match code[pc]? with
      | none => Except.error JvmFault.invalidPc
      | some insn =>
          match insn with
          | JvmInsn.aloadRole =>
              execJvm code roleArg baseArg fuel (pc + 1) (roleArg :: stack)
          | JvmInsn.iloadBase =>
              execJvm code roleArg baseArg fuel (pc + 1) (JvmVal.vInt baseArg :: stack)
          | JvmInsn.ifnull target =>
              match stack with
              | JvmVal.vNull :: rest =>
                  execJvm code roleArg baseArg fuel target rest
              | JvmVal.vRef _ :: rest =>
                  execJvm code roleArg baseArg fuel (pc + 1) rest
              | _ => Except.error JvmFault.stackUnderflow
          | JvmInsn.instanceof cls =>
              match stack with
              | JvmVal.vNull :: rest =>
                  execJvm code roleArg baseArg fuel (pc + 1) (JvmVal.vBool false :: rest)
              | JvmVal.vRef r :: rest =>
                  execJvm code roleArg baseArg fuel (pc + 1)
                    (JvmVal.vBool (matchesClassTag r cls) :: rest)
              | _ => Except.error JvmFault.stackUnderflow
          | JvmInsn.ifeq target =>
              match stack with
              | JvmVal.vBool false :: rest =>
                  execJvm code roleArg baseArg fuel target rest
              | JvmVal.vBool true :: rest =>
                  execJvm code roleArg baseArg fuel (pc + 1) rest
              | _ => Except.error JvmFault.stackUnderflow
          | JvmInsn.checkcast cls =>
              match stack with
              | JvmVal.vNull :: rest =>
                  execJvm code roleArg baseArg fuel (pc + 1) (JvmVal.vNull :: rest)
              | JvmVal.vRef r :: rest =>
                  if matchesClassTag r cls then
                    execJvm code roleArg baseArg fuel (pc + 1) (JvmVal.vRef r :: rest)
                  else
                    Except.error JvmFault.classCastException
              | _ => Except.error JvmFault.stackUnderflow
          | JvmInsn.invokevirtualScore =>
              match stack with
              | JvmVal.vInt b :: JvmVal.vRef r :: rest =>
                  execJvm code roleArg baseArg fuel (pc + 1)
                    (JvmVal.vInt (roleScore r b) :: rest)
              | JvmVal.vInt _ :: JvmVal.vNull :: _ =>
                  Except.error JvmFault.nullPointerException
              | _ => Except.error JvmFault.stackUnderflow
          | JvmInsn.getfieldReaderEnabled =>
              match stack with
              | JvmVal.vRef (Role.reader enabled) :: rest =>
                  execJvm code roleArg baseArg fuel (pc + 1)
                    (JvmVal.vBool enabled :: rest)
              | JvmVal.vNull :: _ =>
                  Except.error JvmFault.nullPointerException
              | JvmVal.vRef _ :: _ =>
                  Except.error JvmFault.classCastException
              | _ => Except.error JvmFault.stackUnderflow
          | JvmInsn.evalReaderGuard =>
              match stack with
              | JvmVal.vBool enabled :: JvmVal.vInt v :: rest =>
                  execJvm code roleArg baseArg fuel (pc + 1)
                    (JvmVal.vBool (enabled && decide (v >= 0)) :: JvmVal.vInt v :: rest)
              | _ => Except.error JvmFault.stackUnderflow
          | JvmInsn.pushBool b =>
              execJvm code roleArg baseArg fuel (pc + 1) (JvmVal.vBool b :: stack)
          | JvmInsn.returnPair =>
              match stack with
              | JvmVal.vBool allowed :: JvmVal.vInt v :: _ =>
                  Except.ok (some (v, allowed))
              | _ => Except.error JvmFault.stackUnderflow
          | JvmInsn.returnNone =>
              Except.ok none
          | JvmInsn.throwNoWhenBranch =>
              Except.error JvmFault.noWhenBranchMatched

def execDecideBytecode (role : Option Role) (base : Int) :
    Except JvmFault (Option (Prod Int Bool)) :=
  execJvm loweredDecideBytecode (roleToJvmVal role) base 32 0 []

/-- Theorem 4: lowered JVM bytecode sequence (`ifnull`, `instanceof`,
`checkcast`, `invokevirtual`, `getfield`) refines Kotlin null-safe
`sealed class` evaluation without `NullPointerException` or `ClassCastException`. -/
theorem kotlin_jvm_bytecode_instanceof_checkcast_refines
    (role : Option Role) (base : Int) :
    execDecideBytecode role base = Except.ok (decideAccess role base) := by
  cases role with
  | none =>
      rfl
  | some r =>
      cases r with
      | admin =>
          rfl
      | reader enabled =>
          rfl
      | guest =>
          rfl

/-! ## 5. `kotlinx.coroutines.sync.Mutex` conservation vs unsynchronized race -/

structure MutexState where
  balance : Nat
  mutexHeld : Bool
  owner : Option Nat
  deriving Repr, BEq, DecidableEq

/-- Execute one `mutex.withLock { balance += delta }` critical section when unlocked. -/
def mutexWithLockDeposit (st : MutexState) (cid : Nat) (delta : Nat) : MutexState :=
  if st.mutexHeld then
    st
  else
    let locked : MutexState := { st with mutexHeld := true, owner := some cid }
    let updated : MutexState := { locked with balance := locked.balance + delta }
    { updated with mutexHeld := false, owner := none }

/-- Run a sequence of `Mutex`-serialized coroutine deposits `(cid, delta)`. -/
def runMutexDeposits : MutexState -> List (Prod Nat Nat) -> MutexState
  | st, [] => st
  | st, (cid, delta) :: rest =>
      runMutexDeposits (mutexWithLockDeposit st cid delta) rest

def sumDeposits : List (Prod Nat Nat) -> Nat
  | [] => 0
  | (_, delta) :: rest => delta + sumDeposits rest

private theorem runMutexDeposits_conserves
    (st : MutexState) (tasks : List (Prod Nat Nat))
    (hunlocked : st.mutexHeld = false) :
    (runMutexDeposits st tasks).balance = st.balance + sumDeposits tasks /\
    (runMutexDeposits st tasks).mutexHeld = false := by
  induction tasks generalizing st with
  | nil =>
      simp [runMutexDeposits, sumDeposits, hunlocked]
  | cons hd tl ih =>
      cases hd with
      | mk cid delta =>
          simp only [runMutexDeposits, mutexWithLockDeposit, hunlocked,
            Bool.false_eq_true, ite_false, sumDeposits]
          have hnext := ih
            { balance := st.balance + delta, mutexHeld := false, owner := none } rfl
          simp only at hnext
          exact And.intro (by omega) hnext.2

/-- Unsynchronized coroutine interleaving state (no `Mutex`). -/
structure UnsyncRaceState where
  sharedBalance : Nat
  localRead1 : Nat
  localRead2 : Nat
  deriving Repr, BEq, DecidableEq

inductive UnsyncOp where
  | c1Read
  | c2Read
  | c1Write (delta : Nat)
  | c2Write (delta : Nat)
  deriving Repr, BEq, DecidableEq

def stepUnsync (st : UnsyncRaceState) (op : UnsyncOp) : UnsyncRaceState :=
  match op with
  | UnsyncOp.c1Read => { st with localRead1 := st.sharedBalance }
  | UnsyncOp.c2Read => { st with localRead2 := st.sharedBalance }
  | UnsyncOp.c1Write d => { st with sharedBalance := st.localRead1 + d }
  | UnsyncOp.c2Write d => { st with sharedBalance := st.localRead2 + d }

def runUnsync : UnsyncRaceState -> List UnsyncOp -> UnsyncRaceState
  | st, [] => st
  | st, op :: rest => runUnsync (stepUnsync st op) rest

/-- Concrete lost-update interleaving: both coroutines read `0` before writing `+10`. -/
def lostUpdateTrace : List UnsyncOp :=
  [UnsyncOp.c1Read, UnsyncOp.c2Read, UnsyncOp.c1Write 10, UnsyncOp.c2Write 10]

def unsyncRaceFinalBalance : Nat :=
  (runUnsync { sharedBalance := 0, localRead1 := 0, localRead2 := 0 }
    lostUpdateTrace).sharedBalance

def unsyncRaceExpectedBalance : Nat := 20

/-- Theorem 5: `kotlinx.coroutines.sync.Mutex`-protected coroutine updates
conserve total balance and release the mutex, whereas unsynchronized concurrent
read-modify-write coroutines exhibit a concrete lost-update counterexample
(`10 < 20`). -/
theorem kotlin_coroutine_mutex_conserves_vs_unsync_race_counterexample
    (init : Nat) (tasks : List (Prod Nat Nat)) :
    (runMutexDeposits { balance := init, mutexHeld := false, owner := none } tasks).balance =
      init + sumDeposits tasks /\
    (runMutexDeposits { balance := init, mutexHeld := false, owner := none } tasks).mutexHeld =
      false /\
    unsyncRaceFinalBalance = 10 /\
    unsyncRaceExpectedBalance = 20 /\
    unsyncRaceFinalBalance < unsyncRaceExpectedBalance := by
  have hmutex := runMutexDeposits_conserves
    { balance := init, mutexHeld := false, owner := none } tasks rfl
  have hfinal : unsyncRaceFinalBalance = 10 := by decide
  have hexp : unsyncRaceExpectedBalance = 20 := by decide
  have hlt : unsyncRaceFinalBalance < unsyncRaceExpectedBalance := by decide
  exact And.intro hmutex.1
    (And.intro hmutex.2 (And.intro hfinal (And.intro hexp hlt)))

/-! ## 6. Java platform-type (`String!`) and `kotlin-reflect` fail-closed boundary -/

inductive VerifyStatus where
  | checked
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

structure KotlinBoundaryInput where
  hasJavaPlatformTypeEscape : Bool
  usesKotlinReflect : Bool
  deriving Repr, BEq, DecidableEq

structure VerificationDecision where
  status : VerifyStatus
  normativeApproved : Bool
  deriving Repr, BEq, DecidableEq

/-- Evaluate Kotlin boundary conditions; platform-type nullability escapes and
dynamic `kotlin-reflect` dispatch strictly fail closed to `unknown`, and
`normativeApproved` is always `false`. -/
def evaluateKotlinBoundary (inp : KotlinBoundaryInput) : VerificationDecision :=
  if inp.hasJavaPlatformTypeEscape || inp.usesKotlinReflect then
    { status := VerifyStatus.unknown, normativeApproved := false }
  else
    { status := VerifyStatus.checked, normativeApproved := false }

/-- Theorem 6: unannotated Java platform type (`String!`) nullability escape
or dynamic `kotlin-reflect` dispatch fails closed to `unknown` and
`normativeApproved = false`. -/
theorem kotlin_java_platform_type_or_reflection_fails_closed
    (inp : KotlinBoundaryInput)
    (h : inp.hasJavaPlatformTypeEscape = true \/ inp.usesKotlinReflect = true) :
    (evaluateKotlinBoundary inp).status = VerifyStatus.unknown /\
    (evaluateKotlinBoundary inp).normativeApproved = false /\
    ((evaluateKotlinBoundary inp).status != VerifyStatus.checked) = true := by
  have hor : (inp.hasJavaPlatformTypeEscape || inp.usesKotlinReflect) = true := by
    cases h with
    | inl hplat =>
        simp [hplat]
    | inr hrefl =>
        simp [hrefl]
  simp [evaluateKotlinBoundary, hor]
  decide

end KotlinDeepVerification
