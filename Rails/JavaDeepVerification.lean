import Std

/-!
W227: Java 21 Deep Verification Stack.

Formalizes and proves six core theorems for Java 21 / JVM bytecode verification:
1. `jvm_bytecode_stack_delta_exact`: exact operand-stack delta across all 18
   modeled JVM 21 bytecode instructions.
2. `jvm_compiled_arith_branch_refines_source`: compiled JVM bytecode sequence
   refines source integer arithmetic and conditional branch policy for all
   32-bit signed integers.
3. `java_int32_overflow_wrap_counterexample_vs_addExact`: concrete two's-complement
   overflow counterexample `wrapInt32 (2147483647 + 1) = -2147483648 < 0` vs
   `addExact32` trapping with `ArithmeticException` outside `[-2^31, 2^31 - 1]`.
4. `java_div_zero_throws_arithmetic_exception`: `idiv` / `irem` with divisor 0
   faults with `ArithmeticException`, while nonzero divisors match Java
   truncated-toward-zero integer division (`-7 / 2 = -3`, `-7 % 2 = -1`).
5. `java_synchronized_lock_cycle_deadlock_vs_ordered_safe`: 2-thread inverted
   monitor acquisition reaches a wait-cycle deadlock (`refuted`), whereas
   strictly ordered monitor locking prevents deadlock and `AtomicLong`
   transfers preserve total sum conservation.
6. `java_reflection_or_opaque_jni_fails_closed`: dynamic `Class.forName` /
   `Method.invoke` reflection or opaque JNI native libraries without source
   fail closed to `unknown` with `normativeApproved = false`.

Pure ASCII, total definitions, standard kernel foundations only.
-/

namespace JavaDeepVerification

/-! ## 32-bit signed integer arithmetic and Java division semantics -/

def int32Min : Int := -2147483648
def int32Max : Int := 2147483647
def int32Mod : Int := 4294967296

def isInt32 (n : Int) : Bool :=
  decide (int32Min <= n) && decide (n <= int32Max)

/-- Two's-complement 32-bit signed wraparound matching Java `int`. -/
def wrapInt32 (n : Int) : Int :=
  ((n - int32Min) % int32Mod) + int32Min

theorem wrapInt32_bounds (n : Int) :
    int32Min <= wrapInt32 n /\ wrapInt32 n <= int32Max := by
  unfold wrapInt32 int32Min int32Max int32Mod
  have h0 : 0 <= (n - -2147483648) % 4294967296 :=
    Int.emod_nonneg (n - -2147483648) (by decide)
  have h1 : (n - -2147483648) % 4294967296 < 4294967296 :=
    Int.emod_lt_of_pos (n - -2147483648) (by decide)
  omega

theorem wrapInt32_of_range (n : Int) (hlo : int32Min <= n) (hhi : n <= int32Max) :
    wrapInt32 n = n := by
  unfold wrapInt32 int32Min int32Max int32Mod at *
  have h0 : 0 <= n - -2147483648 := by omega
  have h1 : n - -2147483648 < 4294967296 := by omega
  have hm : (n - -2147483648) % 4294967296 = n - -2147483648 :=
    Int.emod_eq_of_lt h0 h1
  omega

theorem wrapInt32_of_isInt32 (n : Int) (h : isInt32 n = true) :
    wrapInt32 n = n := by
  unfold isInt32 at h
  have hparts := Bool.and_eq_true_iff.mp h
  have hlo : int32Min <= n := of_decide_eq_true hparts.1
  have hhi : n <= int32Max := of_decide_eq_true hparts.2
  exact wrapInt32_of_range n hlo hhi

theorem wrapInt32_idem (n : Int) :
    wrapInt32 (wrapInt32 n) = wrapInt32 n := by
  have hb := wrapInt32_bounds n
  exact wrapInt32_of_range (wrapInt32 n) hb.1 hb.2

inductive JvmException where
  | arithmeticException
  | stackUnderflow
  | illegalPc
  | outOfFuel
  deriving Repr, BEq, DecidableEq

/-- Java `Math.addExact(int, int)` semantics. -/
def addExact32 (a b : Int) : Except JvmException Int :=
  if isInt32 (a + b) then
    Except.ok (a + b)
  else
    Except.error JvmException.arithmeticException

/-- Java `idiv` semantics: divisor 0 throws `ArithmeticException`,
otherwise truncated-toward-zero division wrapped to 32-bit signed `int`. -/
def javaIdiv (a b : Int) : Except JvmException Int :=
  if b == 0 then
    Except.error JvmException.arithmeticException
  else
    Except.ok (wrapInt32 (Int.tdiv a b))

/-- Java `irem` semantics: divisor 0 throws `ArithmeticException`,
otherwise truncated-toward-zero remainder wrapped to 32-bit signed `int`. -/
def javaIrem (a b : Int) : Except JvmException Int :=
  if b == 0 then
    Except.error JvmException.arithmeticException
  else
    Except.ok (wrapInt32 (Int.tmod a b))

/-! ## JVM 21 bytecode instructions and operational semantics -/

inductive JvmInsn where
  | iload (slot : Nat)
  | istore (slot : Nat)
  | iconst (val : Int)
  | bipush (val : Int)
  | sipush (val : Int)
  | iadd
  | isub
  | imul
  | idiv
  | irem
  | if_icmplt (target : Nat)
  | if_icmpge (target : Nat)
  | ifeq (target : Nat)
  | ifne (target : Nat)
  | goto (target : Nat)
  | ireturn
  | dup
  | pop
  deriving Repr, BEq, DecidableEq

/-- Exact operand-stack height delta of each modeled JVM bytecode instruction. -/
def stackDelta : JvmInsn -> Int
  | JvmInsn.iload _ => 1
  | JvmInsn.istore _ => -1
  | JvmInsn.iconst _ => 1
  | JvmInsn.bipush _ => 1
  | JvmInsn.sipush _ => 1
  | JvmInsn.iadd => -1
  | JvmInsn.isub => -1
  | JvmInsn.imul => -1
  | JvmInsn.idiv => -1
  | JvmInsn.irem => -1
  | JvmInsn.if_icmplt _ => -2
  | JvmInsn.if_icmpge _ => -2
  | JvmInsn.ifeq _ => -1
  | JvmInsn.ifne _ => -1
  | JvmInsn.goto _ => 0
  | JvmInsn.ireturn => -1
  | JvmInsn.dup => 1
  | JvmInsn.pop => -1

structure JvmFrame where
  pc : Nat
  locals : List Int
  stack : List Int
  deriving Repr, BEq, DecidableEq

inductive StepOutcome where
  | next (frame : JvmFrame)
  | ret (val : Int) (remStack : List Int)
  | fault (err : JvmException)
  deriving Repr, BEq, DecidableEq

def stepOutcomeStackLen : StepOutcome -> Option Nat
  | StepOutcome.next f => some f.stack.length
  | StepOutcome.ret _ rem => some rem.length
  | StepOutcome.fault _ => none

def getLocal (locals : List Int) (slot : Nat) : Int :=
  match locals[slot]? with
  | some v => v
  | none => 0

def setLocal : List Int -> Nat -> Int -> List Int
  | [], 0, v => [v]
  | [], k + 1, v => 0 :: setLocal [] k v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: setLocal xs k v

/-- Single-step JVM bytecode semantics over locals and operand stack. -/
def stepInsn (ins : JvmInsn) (st : JvmFrame) : StepOutcome :=
  match ins with
  | JvmInsn.iload slot =>
      StepOutcome.next
        { st with
          pc := st.pc + 1,
          stack := wrapInt32 (getLocal st.locals slot) :: st.stack }
  | JvmInsn.istore slot =>
      match st.stack with
      | v :: rest =>
          StepOutcome.next
            { st with
              pc := st.pc + 1,
              locals := setLocal st.locals slot (wrapInt32 v),
              stack := rest }
      | [] => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.iconst val =>
      StepOutcome.next
        { st with pc := st.pc + 1, stack := wrapInt32 val :: st.stack }
  | JvmInsn.bipush val =>
      StepOutcome.next
        { st with pc := st.pc + 1, stack := wrapInt32 val :: st.stack }
  | JvmInsn.sipush val =>
      StepOutcome.next
        { st with pc := st.pc + 1, stack := wrapInt32 val :: st.stack }
  | JvmInsn.iadd =>
      match st.stack with
      | rhs :: lhs :: rest =>
          StepOutcome.next
            { st with pc := st.pc + 1, stack := wrapInt32 (lhs + rhs) :: rest }
      | _ => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.isub =>
      match st.stack with
      | rhs :: lhs :: rest =>
          StepOutcome.next
            { st with pc := st.pc + 1, stack := wrapInt32 (lhs - rhs) :: rest }
      | _ => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.imul =>
      match st.stack with
      | rhs :: lhs :: rest =>
          StepOutcome.next
            { st with pc := st.pc + 1, stack := wrapInt32 (lhs * rhs) :: rest }
      | _ => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.idiv =>
      match st.stack with
      | rhs :: lhs :: rest =>
          match javaIdiv lhs rhs with
          | Except.ok q =>
              StepOutcome.next { st with pc := st.pc + 1, stack := q :: rest }
          | Except.error e => StepOutcome.fault e
      | _ => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.irem =>
      match st.stack with
      | rhs :: lhs :: rest =>
          match javaIrem lhs rhs with
          | Except.ok r =>
              StepOutcome.next { st with pc := st.pc + 1, stack := r :: rest }
          | Except.error e => StepOutcome.fault e
      | _ => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.if_icmplt target =>
      match st.stack with
      | rhs :: lhs :: rest =>
          StepOutcome.next
            { st with
              pc := if lhs < rhs then target else st.pc + 1,
              stack := rest }
      | _ => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.if_icmpge target =>
      match st.stack with
      | rhs :: lhs :: rest =>
          StepOutcome.next
            { st with
              pc := if lhs >= rhs then target else st.pc + 1,
              stack := rest }
      | _ => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.ifeq target =>
      match st.stack with
      | v :: rest =>
          StepOutcome.next
            { st with
              pc := if v == 0 then target else st.pc + 1,
              stack := rest }
      | [] => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.ifne target =>
      match st.stack with
      | v :: rest =>
          StepOutcome.next
            { st with
              pc := if v != 0 then target else st.pc + 1,
              stack := rest }
      | [] => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.goto target =>
      StepOutcome.next { st with pc := target }
  | JvmInsn.ireturn =>
      match st.stack with
      | v :: rest => StepOutcome.ret (wrapInt32 v) rest
      | [] => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.dup =>
      match st.stack with
      | v :: rest =>
          StepOutcome.next { st with pc := st.pc + 1, stack := v :: v :: rest }
      | [] => StepOutcome.fault JvmException.stackUnderflow
  | JvmInsn.pop =>
      match st.stack with
      | _ :: rest =>
          StepOutcome.next { st with pc := st.pc + 1, stack := rest }
      | [] => StepOutcome.fault JvmException.stackUnderflow

/-- Theorem 1: Every non-faulting JVM bytecode step across all 18 modeled
instructions updates the operand-stack height by `stackDelta ins`. -/
theorem jvm_bytecode_stack_delta_exact
    (ins : JvmInsn) (st : JvmFrame) (out : StepOutcome) (n : Nat)
    (hstep : stepInsn ins st = out)
    (hlen : stepOutcomeStackLen out = some n) :
    (n : Int) = (st.stack.length : Int) + stackDelta ins := by
  subst hstep
  cases ins with
  | iload slot =>
      simp only [stepInsn, stepOutcomeStackLen, Option.some.injEq,
                 List.length_cons] at hlen
      simp only [stackDelta]
      omega
  | istore slot =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons v rest =>
          simp only [stepInsn, hst, stepOutcomeStackLen, Option.some.injEq] at hlen
          simp only [List.length_cons, stackDelta]
          omega
  | iconst val =>
      simp only [stepInsn, stepOutcomeStackLen, Option.some.injEq,
                 List.length_cons] at hlen
      simp only [stackDelta]
      omega
  | bipush val =>
      simp only [stepInsn, stepOutcomeStackLen, Option.some.injEq,
                 List.length_cons] at hlen
      simp only [stackDelta]
      omega
  | sipush val =>
      simp only [stepInsn, stepOutcomeStackLen, Option.some.injEq,
                 List.length_cons] at hlen
      simp only [stackDelta]
      omega
  | iadd =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons rhs tail =>
          cases tail with
          | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
          | cons lhs rest =>
              simp only [stepInsn, hst, stepOutcomeStackLen, Option.some.injEq,
                         List.length_cons] at hlen
              simp only [List.length_cons, stackDelta]
              omega
  | isub =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons rhs tail =>
          cases tail with
          | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
          | cons lhs rest =>
              simp only [stepInsn, hst, stepOutcomeStackLen, Option.some.injEq,
                         List.length_cons] at hlen
              simp only [List.length_cons, stackDelta]
              omega
  | imul =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons rhs tail =>
          cases tail with
          | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
          | cons lhs rest =>
              simp only [stepInsn, hst, stepOutcomeStackLen, Option.some.injEq,
                         List.length_cons] at hlen
              simp only [List.length_cons, stackDelta]
              omega
  | idiv =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons rhs tail =>
          cases tail with
          | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
          | cons lhs rest =>
              cases hdiv : javaIdiv lhs rhs with
              | error e =>
                  simp [stepInsn, hst, hdiv, stepOutcomeStackLen] at hlen
              | ok q =>
                  simp only [stepInsn, hst, hdiv, stepOutcomeStackLen,
                             Option.some.injEq, List.length_cons] at hlen
                  simp only [List.length_cons, stackDelta]
                  omega
  | irem =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons rhs tail =>
          cases tail with
          | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
          | cons lhs rest =>
              cases hrem : javaIrem lhs rhs with
              | error e =>
                  simp [stepInsn, hst, hrem, stepOutcomeStackLen] at hlen
              | ok r =>
                  simp only [stepInsn, hst, hrem, stepOutcomeStackLen,
                             Option.some.injEq, List.length_cons] at hlen
                  simp only [List.length_cons, stackDelta]
                  omega
  | if_icmplt target =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons rhs tail =>
          cases tail with
          | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
          | cons lhs rest =>
              simp only [stepInsn, hst, stepOutcomeStackLen, Option.some.injEq] at hlen
              simp only [List.length_cons, stackDelta]
              omega
  | if_icmpge target =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons rhs tail =>
          cases tail with
          | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
          | cons lhs rest =>
              simp only [stepInsn, hst, stepOutcomeStackLen, Option.some.injEq] at hlen
              simp only [List.length_cons, stackDelta]
              omega
  | ifeq target =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons v rest =>
          simp only [stepInsn, hst, stepOutcomeStackLen, Option.some.injEq] at hlen
          simp only [List.length_cons, stackDelta]
          omega
  | ifne target =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons v rest =>
          simp only [stepInsn, hst, stepOutcomeStackLen, Option.some.injEq] at hlen
          simp only [List.length_cons, stackDelta]
          omega
  | goto target =>
      simp only [stepInsn, stepOutcomeStackLen, Option.some.injEq] at hlen
      simp only [stackDelta]
      omega
  | ireturn =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons v rest =>
          simp only [stepInsn, hst, stepOutcomeStackLen, Option.some.injEq] at hlen
          simp only [List.length_cons, stackDelta]
          omega
  | dup =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons v rest =>
          simp only [stepInsn, hst, stepOutcomeStackLen, Option.some.injEq,
                     List.length_cons] at hlen
          simp only [List.length_cons, stackDelta]
          omega
  | pop =>
      cases hst : st.stack with
      | nil => simp [stepInsn, hst, stepOutcomeStackLen] at hlen
      | cons v rest =>
          simp only [stepInsn, hst, stepOutcomeStackLen, Option.some.injEq] at hlen
          simp only [List.length_cons, stackDelta]
          omega

/-! ## Compiled JVM bytecode refinement of source arithmetic & branch policy -/

def runJvm : Nat -> List JvmInsn -> JvmFrame -> Except JvmException Int
  | 0, _, _ => Except.error JvmException.outOfFuel
  | fuel + 1, code, st =>
      match code[st.pc]? with
      | none => Except.error JvmException.illegalPc
      | some ins =>
          match stepInsn ins st with
          | StepOutcome.next st' => runJvm fuel code st'
          | StepOutcome.ret v _ => Except.ok v
          | StepOutcome.fault e => Except.error e

/-- Source Java integer arithmetic & conditional branch policy:
```java
int sum = x + y;
int scaled = sum * 3;
if (scaled < 100) return scaled + 7;
else return scaled - 5;
```
-/
def sourceArithBranchPolicy (x y : Int) : Int :=
  let sum := wrapInt32 (x + y)
  let scaled := wrapInt32 (sum * 3)
  if scaled < 100 then
    wrapInt32 (scaled + 7)
  else
    wrapInt32 (scaled - 5)

/-- Compiled JVM bytecode emitted by `javac 21` for `sourceArithBranchPolicy`. -/
def compiledArithBranchBytecode : List JvmInsn :=
  [ JvmInsn.iload 0,        -- 0
    JvmInsn.iload 1,        -- 1
    JvmInsn.iadd,           -- 2
    JvmInsn.istore 2,       -- 3
    JvmInsn.iload 2,        -- 4
    JvmInsn.iconst 3,       -- 5
    JvmInsn.imul,           -- 6
    JvmInsn.istore 3,       -- 7
    JvmInsn.iload 3,        -- 8
    JvmInsn.bipush 100,     -- 9
    JvmInsn.if_icmpge 15,   -- 10
    JvmInsn.iload 3,        -- 11
    JvmInsn.bipush 7,       -- 12
    JvmInsn.iadd,           -- 13
    JvmInsn.ireturn,        -- 14
    JvmInsn.iload 3,        -- 15
    JvmInsn.iconst 5,       -- 16
    JvmInsn.isub,           -- 17
    JvmInsn.ireturn         -- 18
  ]

private theorem wrapInt32_const_3 : wrapInt32 3 = 3 := by decide
private theorem wrapInt32_const_5 : wrapInt32 5 = 5 := by decide
private theorem wrapInt32_const_7 : wrapInt32 7 = 7 := by decide
private theorem wrapInt32_const_100 : wrapInt32 100 = 100 := by decide

/-- Theorem 2: Compiled JVM bytecode sequence refines source integer arithmetic
and conditional branch policy for all 32-bit signed integers `x`, `y`. -/
theorem jvm_compiled_arith_branch_refines_source
    (x y : Int)
    (hx : isInt32 x = true)
    (hy : isInt32 y = true) :
    runJvm 32 compiledArithBranchBytecode
      { pc := 0, locals := [x, y, 0, 0], stack := [] } =
      Except.ok (sourceArithBranchPolicy x y) := by
  have hwx : wrapInt32 x = x := wrapInt32_of_isInt32 x hx
  have hwy : wrapInt32 y = y := wrapInt32_of_isInt32 y hy
  simp only [compiledArithBranchBytecode, sourceArithBranchPolicy,
             runJvm, stepInsn, getLocal, setLocal,
             hwx, hwy, wrapInt32_idem,
             wrapInt32_const_3, wrapInt32_const_100,
             List.getElem?_cons_zero, List.getElem?_cons_succ]
  by_cases hge : wrapInt32 (wrapInt32 (x + y) * 3) >= 100
  case pos =>
    have hnotlt : Not (wrapInt32 (wrapInt32 (x + y) * 3) < 100) := by omega
    simp only [hge, hnotlt, ite_true, ite_false,
               wrapInt32_idem, wrapInt32_const_5,
               List.getElem?_cons_zero, List.getElem?_cons_succ]
  case neg =>
    have hlt : wrapInt32 (wrapInt32 (x + y) * 3) < 100 := by omega
    simp only [hge, hlt, ite_true, ite_false,
               wrapInt32_idem, wrapInt32_const_7,
               List.getElem?_cons_zero, List.getElem?_cons_succ]

/-! ## Java `int32` overflow wraparound vs `Math.addExact` -/

/-- Theorem 3: Concrete wraparound counterexample
`wrapInt32 (2147483647 + 1) = -2147483648 < 0`, whereas `addExact32` traps
with `ArithmeticException` whenever `a + b` leaves `[-2^31, 2^31 - 1]`. -/
theorem java_int32_overflow_wrap_counterexample_vs_addExact :
    wrapInt32 (2147483647 + 1) = -2147483648 /\
    wrapInt32 (2147483647 + 1) < 0 /\
    addExact32 2147483647 1 = Except.error JvmException.arithmeticException /\
    (forall a b : Int,
      (a + b < int32Min \/ a + b > int32Max) ->
      addExact32 a b = Except.error JvmException.arithmeticException) /\
    (forall a b : Int,
      (int32Min <= a + b /\ a + b <= int32Max) ->
      addExact32 a b = Except.ok (a + b)) := by
  refine And.intro (by decide) ?_
  refine And.intro (by decide) ?_
  refine And.intro rfl ?_
  constructor
  case left =>
    intro a b hout
    unfold addExact32 isInt32
    cases hout with
    | inl hlt =>
        have hf : decide (int32Min <= a + b) = false :=
          decide_eq_false (by omega)
        simp only [hf, Bool.false_and, Bool.false_eq_true, ite_false]
    | inr hgt =>
        have hf : decide (a + b <= int32Max) = false :=
          decide_eq_false (by omega)
        simp only [hf, Bool.and_false, Bool.false_eq_true, ite_false]
  case right =>
    intro a b hin
    unfold addExact32 isInt32
    have h1 : decide (int32Min <= a + b) = true := decide_eq_true hin.1
    have h2 : decide (a + b <= int32Max) = true := decide_eq_true hin.2
    simp only [h1, h2, Bool.and_self, ite_true]

/-! ## Java `idiv` / `irem` division by zero and truncated-toward-zero semantics -/

/-- Theorem 4: `idiv` and `irem` with divisor `0` fault with
`ArithmeticException`, while nonzero divisors match Java truncated-toward-zero
integer division (`-7 / 2 = -3`, `-7 % 2 = -1`). -/
theorem java_div_zero_throws_arithmetic_exception :
    (forall a : Int,
      javaIdiv a 0 = Except.error JvmException.arithmeticException /\
      javaIrem a 0 = Except.error JvmException.arithmeticException) /\
    (forall (st : JvmFrame) (a : Int) (rest : List Int),
      st.stack = 0 :: a :: rest ->
      stepInsn JvmInsn.idiv st =
        StepOutcome.fault JvmException.arithmeticException /\
      stepInsn JvmInsn.irem st =
        StepOutcome.fault JvmException.arithmeticException) /\
    (forall a b : Int,
      b != 0 ->
      javaIdiv a b = Except.ok (wrapInt32 (Int.tdiv a b)) /\
      javaIrem a b = Except.ok (wrapInt32 (Int.tmod a b))) /\
    javaIdiv (-7) 2 = Except.ok (-3) /\
    javaIrem (-7) 2 = Except.ok (-1) := by
  constructor
  case left =>
    intro a
    simp [javaIdiv, javaIrem]
  case right =>
    constructor
    case left =>
      intro st a rest hstack
      simp [stepInsn, hstack, javaIdiv, javaIrem]
    case right =>
      constructor
      case left =>
        intro a b hnz
        have hfalse : (b == 0) = false := by
          cases hb : (b == 0) with
          | false => rfl
          | true => simp [bne, hb] at hnz
        simp [javaIdiv, javaIrem, hfalse]
      case right =>
        exact And.intro rfl rfl

/-! ## Synchronized monitor lock-cycle deadlock vs ordered locking + AtomicLong -/

structure LockOrderPlan where
  t1First : Nat
  t1Second : Nat
  t2First : Nat
  t2Second : Nat
  deriving Repr, BEq, DecidableEq

structure WaitState where
  t1Holds : Option Nat
  t1Waits : Option Nat
  t2Holds : Option Nat
  t2Waits : Option Nat
  deriving Repr, BEq, DecidableEq

/-- Two threads acquire their first monitor if distinct, then request their
second monitor; if both target the same first monitor, thread 1 enters first
while thread 2 waits holding no lock. -/
def reachContention (plan : LockOrderPlan) : WaitState :=
  if plan.t1First != plan.t2First then
    { t1Holds := some plan.t1First,
      t1Waits := some plan.t1Second,
      t2Holds := some plan.t2First,
      t2Waits := some plan.t2Second }
  else
    { t1Holds := some plan.t1First,
      t1Waits := none,
      t2Holds := none,
      t2Waits := some plan.t2First }

/-- A 2-thread wait cycle exists iff each thread holds the monitor requested
by the other. -/
def hasWaitCycle (ws : WaitState) : Bool :=
  match ws.t1Holds, ws.t1Waits, ws.t2Holds, ws.t2Waits with
  | some h1, some w1, some h2, some w2 => (w1 == h2) && (w2 == h1)
  | _, _, _, _ => false

inductive LockVerdict where
  | safe
  | refuted
  deriving Repr, BEq, DecidableEq

def classifyLockPlan (plan : LockOrderPlan) : LockVerdict :=
  if hasWaitCycle (reachContention plan) then
    LockVerdict.refuted
  else
    LockVerdict.safe

def strictlyOrderedPlan (plan : LockOrderPlan) : Prop :=
  plan.t1First < plan.t1Second /\ plan.t2First < plan.t2Second

def invertedDeadlockPlan : LockOrderPlan :=
  { t1First := 0, t1Second := 1, t2First := 1, t2Second := 0 }

structure AtomicLedger where
  acctA : Int
  acctB : Int
  deriving Repr, BEq, DecidableEq

def atomicTransfer (l : AtomicLedger) (delta : Int) : AtomicLedger :=
  { acctA := l.acctA - delta, acctB := l.acctB + delta }

def applyAtomicTransfers : AtomicLedger -> List Int -> AtomicLedger
  | l, [] => l
  | l, d :: ds => applyAtomicTransfers (atomicTransfer l d) ds

def ledgerTotal (l : AtomicLedger) : Int :=
  l.acctA + l.acctB

private theorem applyAtomicTransfers_conserves
    (ds : List Int) (l : AtomicLedger) :
    ledgerTotal (applyAtomicTransfers l ds) = ledgerTotal l := by
  induction ds generalizing l with
  | nil => rfl
  | cons d rest ih =>
      simp only [applyAtomicTransfers]
      rw [ih (atomicTransfer l d)]
      dsimp only [ledgerTotal, atomicTransfer]
      omega

/-- Theorem 5: Inverted 2-thread `synchronized` monitor acquisition reaches a
wait-cycle deadlock (`refuted`), whereas strictly ordered monitor locking
prevents wait cycles and `AtomicLong` transfers preserve total balance. -/
theorem java_synchronized_lock_cycle_deadlock_vs_ordered_safe :
    hasWaitCycle (reachContention invertedDeadlockPlan) = true /\
    classifyLockPlan invertedDeadlockPlan = LockVerdict.refuted /\
    (forall plan : LockOrderPlan,
      strictlyOrderedPlan plan ->
      hasWaitCycle (reachContention plan) = false /\
      classifyLockPlan plan = LockVerdict.safe) /\
    (forall (l : AtomicLedger) (ds : List Int),
      ledgerTotal (applyAtomicTransfers l ds) = ledgerTotal l) := by
  refine And.intro (by decide) (And.intro (by decide) ?_)
  constructor
  case left =>
    intro plan hord
    have hcycle : hasWaitCycle (reachContention plan) = false := by
      unfold reachContention
      cases hne : (plan.t1First != plan.t2First) with
      | false => simp [hasWaitCycle]
      | true =>
          simp only [ite_true, hasWaitCycle]
          cases h1 : (plan.t1Second == plan.t2First) with
          | false => simp
          | true =>
              cases h2 : (plan.t2Second == plan.t1First) with
              | false => simp
              | true =>
                  have eq1 : plan.t1Second = plan.t2First := beq_iff_eq.mp h1
                  have eq2 : plan.t2Second = plan.t1First := beq_iff_eq.mp h2
                  have lt1 : plan.t1First < plan.t1Second := hord.1
                  have lt2 : plan.t2First < plan.t2Second := hord.2
                  omega
    refine And.intro hcycle ?_
    unfold classifyLockPlan
    simp [hcycle]
  case right =>
    intro l ds
    exact applyAtomicTransfers_conserves ds l

/-! ## Dynamic reflection (`Class.forName`/`Method.invoke`) & opaque JNI fail-closed -/

inductive JavaVerifyVerdict where
  | checked
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

structure JavaScopeQuery where
  usesClassForName : Bool
  usesMethodInvoke : Bool
  hasOpaqueJniNativeWithoutSource : Bool
  deriving Repr, BEq, DecidableEq

structure JavaVerificationDecision where
  verdict : JavaVerifyVerdict
  normativeApproved : Bool
  deriving Repr, BEq, DecidableEq

def classifyJavaScope (q : JavaScopeQuery) : JavaVerificationDecision :=
  if q.usesClassForName || q.usesMethodInvoke || q.hasOpaqueJniNativeWithoutSource then
    { verdict := JavaVerifyVerdict.unknown, normativeApproved := false }
  else
    { verdict := JavaVerifyVerdict.checked, normativeApproved := false }

/-- Theorem 6: Dynamic `Class.forName` / `Method.invoke` reflection or opaque
JNI native libraries without source fail closed to `unknown` and
`normativeApproved = false`. -/
theorem java_reflection_or_opaque_jni_fails_closed (q : JavaScopeQuery)
    (h : q.usesClassForName = true \/
         q.usesMethodInvoke = true \/
         q.hasOpaqueJniNativeWithoutSource = true) :
    (classifyJavaScope q).verdict = JavaVerifyVerdict.unknown /\
    (classifyJavaScope q).normativeApproved = false /\
    (classifyJavaScope q).verdict != JavaVerifyVerdict.checked /\
    (classifyJavaScope q).verdict != JavaVerifyVerdict.refuted := by
  have hcond :
      (q.usesClassForName || q.usesMethodInvoke || q.hasOpaqueJniNativeWithoutSource) = true := by
    cases h with
    | inl h1 => simp [h1]
    | inr h23 =>
        cases h23 with
        | inl h2 => simp [h2]
        | inr h3 => simp [h3]
  unfold classifyJavaScope
  simp only [hcond, ite_true]
  decide

end JavaDeepVerification
