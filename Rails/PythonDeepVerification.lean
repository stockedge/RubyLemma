import Std

/-!
W226: Python 3.12 Deep Verification Stack.

This module formalizes and proves core semantics for the Python 3.12
verification stack:

* CPython 3.12 bytecode execution (`RESUME`, `LOAD_FAST`, `STORE_FAST`,
  `LOAD_CONST`, `BINARY_OP` `+`/`-`/`*`/`//`/`%`, `COMPARE_OP`,
  `POP_JUMP_IF_FALSE`, `RETURN_VALUE`, `BUILD_LIST`, `BINARY_SUBSCR`)
  with exact stack-delta and arithmetic soundness.
* Lowering from Python AST conditional policy (`if cond: a else: b`) to
  CPython 3.12 bytecode with full refinement for all integer inputs.
* Python floor division (`//`) and modulo (`%`) satisfying
  `a = (a // b) * b + (a % b)` and clean `ZeroDivisionError` on divisor `0`.
* Runtime `setattr` monkey-patching behavioral divergence counterexample and
  fail-closed classification of dynamic `eval`/`exec`.
* Two-thread `threading.Lock` order-inversion deadlock cycle (`refuted`),
  ordered locking deadlock freedom, and atomic SQLite WAL balance invariant
  with negative-amount `CHECK` rejection.
* Fail-closed boundary for unmodeled CPython C-API / opaque DLL without C
  source and arbitrary `eval`/`exec`, with `normativeApproved = false`.

All syntax in this file is pure ASCII.
-/

namespace PythonDeepVerification

/-! ## Verification verdicts and errors -/

inductive VerifyStatus where
  | checked
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

inductive PyError where
  | zeroDivisionError
  | stackUnderflow
  | indexError
  | typeError
  | unboundLocal
  | invalidJump
  deriving Repr, BEq, DecidableEq

/-! ## Python floor division (`//`) and modulo (`%`) -/

/-- Python floor division `a // b` (rounds toward negative infinity). -/
def pyFloorDiv (a b : Int) : Except PyError Int :=
  if b == 0 then
    Except.error PyError.zeroDivisionError
  else
    Except.ok (Int.fdiv a b)

/-- Python floor modulo `a % b` (matches divisor sign when nonzero). -/
def pyFloorMod (a b : Int) : Except PyError Int :=
  if b == 0 then
    Except.error PyError.zeroDivisionError
  else
    Except.ok (Int.fmod a b)

/-- Theorem 3: Python floor division and modulo satisfy `a = (a // b) * b + (a % b)`
for every nonzero divisor `b`, agree on negative operands (`-7 // 2 = -4`,
`-7 % 2 = 1`), and raise `ZeroDivisionError` when `b = 0`. -/
theorem python_floor_div_mod_and_zero_div_fault_sound (a b : Int) :
    (b != 0 ->
      exists q r : Int,
        pyFloorDiv a b = Except.ok q /\
        pyFloorMod a b = Except.ok r /\
        a = q * b + r) /\
    pyFloorDiv (-7) 2 = Except.ok (-4) /\
    pyFloorMod (-7) 2 = Except.ok 1 /\
    pyFloorDiv 7 (-2) = Except.ok (-4) /\
    pyFloorMod 7 (-2) = Except.ok (-1) /\
    pyFloorDiv a 0 = Except.error PyError.zeroDivisionError /\
    pyFloorMod a 0 = Except.error PyError.zeroDivisionError := by
  have hgen : b != 0 ->
      exists q r : Int,
        pyFloorDiv a b = Except.ok q /\
        pyFloorMod a b = Except.ok r /\
        a = q * b + r := by
    intro hne
    have hbeq : (b == 0) = false := by
      cases h : (b == 0) with
      | false => rfl
      | true =>
          simp [bne, h] at hne
    refine Exists.intro (Int.fdiv a b) (Exists.intro (Int.fmod a b) ?_)
    have hdiv : pyFloorDiv a b = Except.ok (Int.fdiv a b) := by
      unfold pyFloorDiv
      simp [hbeq]
    have hmod : pyFloorMod a b = Except.ok (Int.fmod a b) := by
      unfold pyFloorMod
      simp [hbeq]
    have hlaw : a = Int.fdiv a b * b + Int.fmod a b := by
      have h1 : b * Int.fdiv a b + Int.fmod a b = a := Int.mul_fdiv_add_fmod a b
      have hcomm : Int.fdiv a b * b = b * Int.fdiv a b := Int.mul_comm (Int.fdiv a b) b
      omega
    exact And.intro hdiv (And.intro hmod hlaw)
  have h1 : pyFloorDiv (-7) 2 = Except.ok (-4) := rfl
  have h2 : pyFloorMod (-7) 2 = Except.ok 1 := rfl
  have h3 : pyFloorDiv 7 (-2) = Except.ok (-4) := rfl
  have h4 : pyFloorMod 7 (-2) = Except.ok (-1) := rfl
  have h5 : pyFloorDiv a 0 = Except.error PyError.zeroDivisionError := by simp [pyFloorDiv]
  have h6 : pyFloorMod a 0 = Except.error PyError.zeroDivisionError := by simp [pyFloorMod]
  exact And.intro hgen (And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h5 h6)))))

/-! ## CPython 3.12 bytecode instructions and VM semantics -/

inductive PyVal where
  | int (n : Int)
  | bool (b : Bool)
  | list (xs : List Int)
  deriving Repr, BEq, DecidableEq

inductive PyBinOp where
  | add
  | sub
  | mul
  | floorDiv
  | mod
  deriving Repr, BEq, DecidableEq

inductive PyCmpOp where
  | lt
  | le
  | eq
  | ne
  | gt
  | ge
  deriving Repr, BEq, DecidableEq

inductive CPythonOp where
  | resume (arg : Nat)
  | loadFast (slot : Nat)
  | storeFast (slot : Nat)
  | loadConst (val : PyVal)
  | binaryOp (op : PyBinOp)
  | compareOp (op : PyCmpOp)
  | popJumpIfFalse (target : Nat)
  | returnValue
  | buildList (count : Nat)
  | binarySubscr
  deriving Repr, BEq, DecidableEq

/-- Exact stack-height delta of each modeled CPython 3.12 instruction. -/
def stackDelta (op : CPythonOp) : Int :=
  match op with
  | CPythonOp.resume _ => 0
  | CPythonOp.loadFast _ => 1
  | CPythonOp.storeFast _ => -1
  | CPythonOp.loadConst _ => 1
  | CPythonOp.binaryOp _ => -1
  | CPythonOp.compareOp _ => -1
  | CPythonOp.popJumpIfFalse _ => -1
  | CPythonOp.returnValue => -1
  | CPythonOp.buildList count => 1 - Int.ofNat count
  | CPythonOp.binarySubscr => -1

def evalBinOp (op : PyBinOp) (a b : Int) : Except PyError Int :=
  match op with
  | PyBinOp.add => Except.ok (a + b)
  | PyBinOp.sub => Except.ok (a - b)
  | PyBinOp.mul => Except.ok (a * b)
  | PyBinOp.floorDiv => pyFloorDiv a b
  | PyBinOp.mod => pyFloorMod a b

def evalCmpOp (op : PyCmpOp) (a b : Int) : Bool :=
  match op with
  | PyCmpOp.lt => decide (a < b)
  | PyCmpOp.le => decide (a <= b)
  | PyCmpOp.eq => decide (a = b)
  | PyCmpOp.ne => decide (a != b)
  | PyCmpOp.gt => decide (a > b)
  | PyCmpOp.ge => decide (a >= b)

def pyTruthy (v : PyVal) : Bool :=
  match v with
  | PyVal.int n => decide (n != 0)
  | PyVal.bool b => b
  | PyVal.list xs => !xs.isEmpty

def setLocalAt : List PyVal -> Nat -> PyVal -> List PyVal
  | [], 0, v => [v]
  | [], n + 1, v => PyVal.int 0 :: setLocalAt [] n v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: setLocalAt xs n v

def popInts : Nat -> List PyVal -> List Int -> Except PyError (Prod (List Int) (List PyVal))
  | 0, stk, acc => Except.ok (acc, stk)
  | n + 1, PyVal.int x :: rest, acc => popInts n rest (x :: acc)
  | _ + 1, _ :: _, _ => Except.error PyError.typeError
  | _ + 1, [], _ => Except.error PyError.stackUnderflow

private theorem popInts_length (n : Nat) (stk : List PyVal) (acc xs : List Int)
    (rest : List PyVal) (h : popInts n stk acc = Except.ok (xs, rest)) :
    stk.length = n + rest.length := by
  induction n generalizing stk acc with
  | zero =>
      simp [popInts] at h
      cases h.2
      simp
  | succ k ih =>
      cases stk with
      | nil =>
          simp [popInts] at h
      | cons head tail =>
          cases head with
          | int x =>
              simp only [popInts] at h
              have hlen := ih tail (x :: acc) h
              simp only [List.length_cons]
              omega
          | bool b =>
              simp [popInts] at h
          | list ls =>
              simp [popInts] at h

def pyListSubscr (xs : List Int) (idx : Int) : Except PyError Int :=
  let resolved : Int := if idx < 0 then Int.ofNat xs.length + idx else idx
  if 0 <= resolved then
    match xs[resolved.toNat]? with
    | some v => Except.ok v
    | none => Except.error PyError.indexError
  else
    Except.error PyError.indexError

structure VmState where
  pc : Nat
  stack : List PyVal
  locals : List PyVal
  returned : Option PyVal
  deriving Repr, BEq, DecidableEq

/-- Single-step operational semantics of a CPython 3.12 instruction. -/
def stepOp (op : CPythonOp) (st : VmState) : Except PyError VmState :=
  match op with
  | CPythonOp.resume _ =>
      Except.ok { st with pc := st.pc + 1 }
  | CPythonOp.loadFast slot =>
      match st.locals[slot]? with
      | some v => Except.ok { st with pc := st.pc + 1, stack := v :: st.stack }
      | none => Except.error PyError.unboundLocal
  | CPythonOp.storeFast slot =>
      match st.stack with
      | v :: rest =>
          Except.ok {
            st with
            pc := st.pc + 1
            stack := rest
            locals := setLocalAt st.locals slot v
          }
      | [] => Except.error PyError.stackUnderflow
  | CPythonOp.loadConst val =>
      Except.ok { st with pc := st.pc + 1, stack := val :: st.stack }
  | CPythonOp.binaryOp bop =>
      match st.stack with
      | PyVal.int rhs :: PyVal.int lhs :: rest =>
          match evalBinOp bop lhs rhs with
          | Except.ok r =>
              Except.ok { st with pc := st.pc + 1, stack := PyVal.int r :: rest }
          | Except.error err => Except.error err
      | _ :: _ :: _ => Except.error PyError.typeError
      | _ => Except.error PyError.stackUnderflow
  | CPythonOp.compareOp cop =>
      match st.stack with
      | PyVal.int rhs :: PyVal.int lhs :: rest =>
          Except.ok {
            st with
            pc := st.pc + 1
            stack := PyVal.bool (evalCmpOp cop lhs rhs) :: rest
          }
      | _ :: _ :: _ => Except.error PyError.typeError
      | _ => Except.error PyError.stackUnderflow
  | CPythonOp.popJumpIfFalse target =>
      match st.stack with
      | v :: rest =>
          let nextPc := if pyTruthy v then st.pc + 1 else target
          Except.ok { st with pc := nextPc, stack := rest }
      | [] => Except.error PyError.stackUnderflow
  | CPythonOp.returnValue =>
      match st.stack with
      | v :: rest =>
          Except.ok { st with pc := st.pc + 1, stack := rest, returned := some v }
      | [] => Except.error PyError.stackUnderflow
  | CPythonOp.buildList count =>
      match popInts count st.stack [] with
      | Except.ok (elems, rest) =>
          Except.ok { st with pc := st.pc + 1, stack := PyVal.list elems :: rest }
      | Except.error err => Except.error err
  | CPythonOp.binarySubscr =>
      match st.stack with
      | PyVal.int idx :: PyVal.list xs :: rest =>
          match pyListSubscr xs idx with
          | Except.ok v =>
              Except.ok { st with pc := st.pc + 1, stack := PyVal.int v :: rest }
          | Except.error err => Except.error err
      | _ :: _ :: _ => Except.error PyError.typeError
      | _ => Except.error PyError.stackUnderflow

/-- Fuel-bounded CPython 3.12 bytecode execution loop. -/
def runCode : Nat -> List CPythonOp -> VmState -> Except PyError VmState
  | 0, _, st => Except.ok st
  | fuel + 1, code, st =>
      match st.returned with
      | some _ => Except.ok st
      | none =>
          match code[st.pc]? with
          | none => Except.error PyError.invalidJump
          | some op =>
              match stepOp op st with
              | Except.ok st' => runCode fuel code st'
              | Except.error err => Except.error err

/-- Theorem 1: Every modeled CPython 3.12 instruction preserves exact stack-height
delta, and binary arithmetic bytecode execution matches `evalBinOp`. -/
theorem cpython_bytecode_stack_delta_and_arith_sound :
    (forall (op : CPythonOp) (st st' : VmState),
      stepOp op st = Except.ok st' ->
      Int.ofNat st'.stack.length = Int.ofNat st.stack.length + stackDelta op) /\
    (forall (bop : PyBinOp) (a b : Int),
      let code : List CPythonOp := [
        CPythonOp.loadConst (PyVal.int a),
        CPythonOp.loadConst (PyVal.int b),
        CPythonOp.binaryOp bop,
        CPythonOp.returnValue
      ]
      let init : VmState := { pc := 0, stack := [], locals := [], returned := none }
      match evalBinOp bop a b with
      | Except.ok res =>
          runCode 4 code init =
            Except.ok { pc := 4, stack := [], locals := [], returned := some (PyVal.int res) }
      | Except.error err =>
          runCode 4 code init = Except.error err) := by
  constructor
  case left =>
    intro op st st' hstep
    cases op with
    | resume arg =>
        simp [stepOp, stackDelta] at hstep |-
        cases hstep
        rfl
    | loadFast slot =>
        simp only [stepOp, stackDelta] at hstep |-
        cases hloc : st.locals[slot]? with
        | none =>
            simp [hloc] at hstep
        | some v =>
            simp [hloc] at hstep
            cases hstep
            simp [List.length_cons]
    | storeFast slot =>
        simp only [stepOp, stackDelta] at hstep |-
        cases hstk : st.stack with
        | nil =>
            simp [hstk] at hstep
        | cons v rest =>
            simp [hstk] at hstep
            cases hstep
            simp [List.length_cons]
            omega
    | loadConst val =>
        simp [stepOp, stackDelta] at hstep |-
        cases hstep
        simp [List.length_cons]
    | binaryOp bop =>
        simp only [stepOp, stackDelta] at hstep |-
        cases hstk : st.stack with
        | nil =>
            simp [hstk] at hstep
        | cons v1 t1 =>
            cases v1 with
            | int rhs =>
                cases t1 with
                | nil =>
                    simp [hstk] at hstep
                | cons v2 rest =>
                    cases v2 with
                    | int lhs =>
                        simp [hstk] at hstep
                        cases heval : evalBinOp bop lhs rhs with
                        | error err =>
                            simp [heval] at hstep
                        | ok r =>
                            simp [heval] at hstep
                            cases hstep
                            simp [List.length_cons]
                            omega
                    | bool _ => simp [hstk] at hstep
                    | list _ => simp [hstk] at hstep
            | bool _ =>
                cases t1 <;> simp [hstk] at hstep
            | list _ =>
                cases t1 <;> simp [hstk] at hstep
    | compareOp cop =>
        simp only [stepOp, stackDelta] at hstep |-
        cases hstk : st.stack with
        | nil =>
            simp [hstk] at hstep
        | cons v1 t1 =>
            cases v1 with
            | int rhs =>
                cases t1 with
                | nil =>
                    simp [hstk] at hstep
                | cons v2 rest =>
                    cases v2 with
                    | int lhs =>
                        simp [hstk] at hstep
                        cases hstep
                        simp [List.length_cons]
                        omega
                    | bool _ => simp [hstk] at hstep
                    | list _ => simp [hstk] at hstep
            | bool _ =>
                cases t1 <;> simp [hstk] at hstep
            | list _ =>
                cases t1 <;> simp [hstk] at hstep
    | popJumpIfFalse target =>
        simp only [stepOp, stackDelta] at hstep |-
        cases hstk : st.stack with
        | nil =>
            simp [hstk] at hstep
        | cons v rest =>
            simp [hstk] at hstep
            cases hstep
            simp [List.length_cons]
            omega
    | returnValue =>
        simp only [stepOp, stackDelta] at hstep |-
        cases hstk : st.stack with
        | nil =>
            simp [hstk] at hstep
        | cons v rest =>
            simp [hstk] at hstep
            cases hstep
            simp [List.length_cons]
            omega
    | buildList count =>
        simp only [stepOp, stackDelta] at hstep |-
        cases hpop : popInts count st.stack [] with
        | error err =>
            simp [hpop] at hstep
        | ok pair =>
            cases pair with
            | mk elems rest =>
                simp [hpop] at hstep
                cases hstep
                have hlen := popInts_length count st.stack [] elems rest hpop
                simp only [List.length_cons, hlen, Int.ofNat_eq_natCast]
                omega
    | binarySubscr =>
        simp only [stepOp, stackDelta] at hstep |-
        cases hstk : st.stack with
        | nil =>
            simp [hstk] at hstep
        | cons v1 t1 =>
            cases v1 with
            | int idx =>
                cases t1 with
                | nil =>
                    simp [hstk] at hstep
                | cons v2 rest =>
                    cases v2 with
                    | list xs =>
                        simp [hstk] at hstep
                        cases hsub : pyListSubscr xs idx with
                        | error err =>
                            simp [hsub] at hstep
                        | ok v =>
                            simp [hsub] at hstep
                            cases hstep
                            simp [List.length_cons]
                            omega
                    | int _ => simp [hstk] at hstep
                    | bool _ => simp [hstk] at hstep
            | bool _ =>
                cases t1 <;> simp [hstk] at hstep
            | list _ =>
                cases t1 <;> simp [hstk] at hstep
  case right =>
    intro bop a b
    dsimp only
    cases heval : evalBinOp bop a b with
    | ok res =>
        simp [runCode, stepOp, heval]
    | error err =>
        simp [runCode, stepOp, heval]

/-! ## Python AST conditional policy lowered to CPython 3.12 bytecode -/

inductive PyExpr where
  | var (slot : Nat)
  | constInt (n : Int)
  | bin (op : PyBinOp) (lhs rhs : PyExpr)
  deriving Repr, BEq, DecidableEq

structure PyCondPolicy where
  cmpOp : PyCmpOp
  lhs : PyExpr
  rhs : PyExpr
  thenBranch : PyExpr
  elseBranch : PyExpr
  deriving Repr, BEq, DecidableEq

def evalPyExpr (env : List Int) : PyExpr -> Except PyError Int
  | PyExpr.var slot =>
      match env[slot]? with
      | some n => Except.ok n
      | none => Except.error PyError.unboundLocal
  | PyExpr.constInt n => Except.ok n
  | PyExpr.bin op l r =>
      match evalPyExpr env l with
      | Except.error err => Except.error err
      | Except.ok lv =>
          match evalPyExpr env r with
          | Except.error err => Except.error err
          | Except.ok rv => evalBinOp op lv rv

def evalPyCondPolicy (env : List Int) (p : PyCondPolicy) : Except PyError Int :=
  match evalPyExpr env p.lhs with
  | Except.error err => Except.error err
  | Except.ok lv =>
      match evalPyExpr env p.rhs with
      | Except.error err => Except.error err
      | Except.ok rv =>
          if evalCmpOp p.cmpOp lv rv then
            evalPyExpr env p.thenBranch
          else
            evalPyExpr env p.elseBranch

def compileExpr : PyExpr -> List CPythonOp
  | PyExpr.var slot => [CPythonOp.loadFast slot]
  | PyExpr.constInt n => [CPythonOp.loadConst (PyVal.int n)]
  | PyExpr.bin op l r => compileExpr l ++ compileExpr r ++ [CPythonOp.binaryOp op]

def compileCondPolicy (p : PyCondPolicy) : List CPythonOp :=
  let condCode := compileExpr p.lhs ++ compileExpr p.rhs ++ [CPythonOp.compareOp p.cmpOp]
  let thenCode := compileExpr p.thenBranch ++ [CPythonOp.returnValue]
  let elseCode := compileExpr p.elseBranch ++ [CPythonOp.returnValue]
  let elseTarget := 1 + condCode.length + 1 + thenCode.length
  [CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget] ++ thenCode ++ elseCode

private theorem runCode_add (f1 f2 : Nat) (code : List CPythonOp) (st st1 : VmState)
    (h1 : runCode f1 code st = Except.ok st1) :
    runCode (f1 + f2) code st = runCode f2 code st1 := by
  induction f1 generalizing st with
  | zero =>
      simp [runCode] at h1 |-
      cases h1
      rfl
  | succ k ih =>
      have hsucc : k + 1 + f2 = (k + f2) + 1 := by omega
      rw [hsucc]
      simp only [runCode] at h1 |-
      cases hret : st.returned with
      | some v =>
          simp [hret] at h1 |-
          cases h1
          cases f2 <;> simp [runCode, hret]
      | none =>
          simp [hret] at h1 |-
          cases hpc : code[st.pc]? with
          | none =>
              simp [hpc] at h1
          | some op =>
              simp [hpc] at h1 |-
              cases hstep : stepOp op st with
              | error err =>
                  simp [hstep] at h1
              | ok stMid =>
                  simp [hstep] at h1 |-
                  exact ih stMid h1

private theorem runCode_returned (fuel : Nat) (code : List CPythonOp) (st : VmState)
    (v : PyVal) (hret : st.returned = some v) :
    runCode fuel code st = Except.ok st := by
  cases fuel with
  | zero => simp [runCode]
  | succ k => simp [runCode, hret]

private theorem getElem?_append_singleton {alpha : Type} (pre : List alpha) (x : alpha)
    (suf : List alpha) :
    (pre ++ [x] ++ suf)[pre.length]? = some x := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem runCode_compileExpr (e : PyExpr) (env : List Int) (pre suf : List CPythonOp)
    (stk : List PyVal) (v : Int) (heval : evalPyExpr env e = Except.ok v) :
    runCode (compileExpr e).length (pre ++ compileExpr e ++ suf)
      { pc := pre.length, stack := stk, locals := env.map PyVal.int, returned := none } =
    Except.ok {
      pc := pre.length + (compileExpr e).length
      stack := PyVal.int v :: stk
      locals := env.map PyVal.int
      returned := none
    } := by
  induction e generalizing pre suf stk v with
  | var slot =>
      simp only [evalPyExpr] at heval
      cases hget : env[slot]? with
      | none =>
          simp [hget] at heval
      | some n =>
          simp [hget] at heval
          cases heval
          have hloc : (env.map PyVal.int)[slot]? = some (PyVal.int v) := by
            rw [List.getElem?_map, hget]
            rfl
          simp [compileExpr, runCode, stepOp, hloc]
  | constInt n =>
      simp only [evalPyExpr] at heval
      cases heval
      simp [compileExpr, runCode, stepOp]
  | bin op l r ihl ihr =>
      simp only [evalPyExpr] at heval
      cases hl : evalPyExpr env l with
      | error err =>
          simp [hl] at heval
      | ok lv =>
          simp [hl] at heval
          cases hr : evalPyExpr env r with
          | error err =>
              simp [hr] at heval
          | ok rv =>
              simp [hr] at heval
              let code := pre ++ compileExpr (PyExpr.bin op l r) ++ suf
              have hcode1 : code = pre ++ compileExpr l ++ (compileExpr r ++ [CPythonOp.binaryOp op] ++ suf) := by
                simp only [code, compileExpr, List.append_assoc]
              have hcode2 : code = (pre ++ compileExpr l) ++ compileExpr r ++ ([CPythonOp.binaryOp op] ++ suf) := by
                simp only [code, compileExpr, List.append_assoc]
              have hcode3 : code = (pre ++ compileExpr l ++ compileExpr r) ++ [CPythonOp.binaryOp op] ++ suf := by
                simp only [code, compileExpr, List.append_assoc]
              have hstep1 := ihl pre (compileExpr r ++ [CPythonOp.binaryOp op] ++ suf) stk lv hl
              rw [<- hcode1] at hstep1
              have hstep2 := ihr (pre ++ compileExpr l) ([CPythonOp.binaryOp op] ++ suf) (PyVal.int lv :: stk) rv hr
              rw [<- hcode2, List.length_append] at hstep2
              have hlen : (compileExpr (PyExpr.bin op l r)).length =
                  (compileExpr l).length + (compileExpr r).length + 1 := by
                simp [compileExpr]
                omega
              rw [hlen]
              have hrun12 :
                  runCode ((compileExpr l).length + (compileExpr r).length) code
                    { pc := pre.length, stack := stk, locals := env.map PyVal.int, returned := none } =
                  Except.ok {
                    pc := pre.length + (compileExpr l).length + (compileExpr r).length
                    stack := PyVal.int rv :: PyVal.int lv :: stk
                    locals := env.map PyVal.int
                    returned := none
                  } := by
                rw [runCode_add (compileExpr l).length (compileExpr r).length code _ _ hstep1]
                exact hstep2
              rw [runCode_add ((compileExpr l).length + (compileExpr r).length) 1 code _ _ hrun12]
              have hop : code[pre.length + (compileExpr l).length + (compileExpr r).length]? =
                  some (CPythonOp.binaryOp op) := by
                rw [hcode3]
                have hidx : (pre ++ compileExpr l ++ compileExpr r).length =
                    pre.length + (compileExpr l).length + (compileExpr r).length := by
                  simp [List.length_append]
                  omega
                rw [<- hidx]
                exact getElem?_append_singleton (pre ++ compileExpr l ++ compileExpr r)
                  (CPythonOp.binaryOp op) suf
              unfold runCode
              simp only [hop, stepOp, heval]
              have hpcEq : pre.length + (compileExpr l).length + (compileExpr r).length + 1 =
                  pre.length + ((compileExpr l).length + (compileExpr r).length + 1) := by
                omega
              rw [hpcEq]
              rfl

/-- Theorem 2: Lowered Python AST conditional policy (`if cond: a else: b`)
refines CPython 3.12 bytecode evaluation for all integer environments. -/
theorem python_ast_to_cpython_dis_branch_refines (p : PyCondPolicy) (env : List Int) (v : Int)
    (heval : evalPyCondPolicy env p = Except.ok v) :
    exists stFinal : VmState,
      runCode (compileCondPolicy p).length (compileCondPolicy p)
        { pc := 0, stack := [], locals := env.map PyVal.int, returned := none } =
        Except.ok stFinal /\
      stFinal.returned = some (PyVal.int v) /\
      stFinal.stack = [] := by
  simp only [evalPyCondPolicy] at heval
  cases hl : evalPyExpr env p.lhs with
  | error err =>
      simp [hl] at heval
  | ok lv =>
      simp [hl] at heval
      cases hr : evalPyExpr env p.rhs with
      | error err =>
          simp [hr] at heval
      | ok rv =>
          simp [hr] at heval
          let condCode := compileExpr p.lhs ++ compileExpr p.rhs ++ [CPythonOp.compareOp p.cmpOp]
          let thenCode := compileExpr p.thenBranch ++ [CPythonOp.returnValue]
          let elseCode := compileExpr p.elseBranch ++ [CPythonOp.returnValue]
          let elseTarget := 1 + condCode.length + 1 + thenCode.length
          let code := compileCondPolicy p
          have hcodeDef : code =
              [CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget] ++
              thenCode ++ elseCode := rfl
          have hcode0 : code[0]? = some (CPythonOp.resume 0) := by
            simp [hcodeDef]
          have hres :
              runCode 1 code
                { pc := 0, stack := [], locals := env.map PyVal.int, returned := none } =
              Except.ok { pc := 1, stack := [], locals := env.map PyVal.int, returned := none } := by
            simp [runCode, hcode0, stepOp]
          have hcodeL : code =
              [CPythonOp.resume 0] ++ compileExpr p.lhs ++
              (compileExpr p.rhs ++ [CPythonOp.compareOp p.cmpOp] ++
               [CPythonOp.popJumpIfFalse elseTarget] ++ thenCode ++ elseCode) := by
            simp only [hcodeDef, condCode, List.append_assoc]
          have hlRun := runCode_compileExpr p.lhs env [CPythonOp.resume 0]
            (compileExpr p.rhs ++ [CPythonOp.compareOp p.cmpOp] ++
             [CPythonOp.popJumpIfFalse elseTarget] ++ thenCode ++ elseCode)
            [] lv hl
          rw [<- hcodeL] at hlRun
          simp only [List.length_singleton] at hlRun
          have hcodeR : code =
              ([CPythonOp.resume 0] ++ compileExpr p.lhs) ++ compileExpr p.rhs ++
              ([CPythonOp.compareOp p.cmpOp] ++ [CPythonOp.popJumpIfFalse elseTarget] ++
               thenCode ++ elseCode) := by
            simp only [hcodeDef, condCode, List.append_assoc]
          have hrRun := runCode_compileExpr p.rhs env
            ([CPythonOp.resume 0] ++ compileExpr p.lhs)
            ([CPythonOp.compareOp p.cmpOp] ++ [CPythonOp.popJumpIfFalse elseTarget] ++
             thenCode ++ elseCode)
            [PyVal.int lv] rv hr
          rw [<- hcodeR] at hrRun
          simp only [List.length_append, List.length_singleton] at hrRun
          have hcodeCmp : code =
              ([CPythonOp.resume 0] ++ compileExpr p.lhs ++ compileExpr p.rhs) ++
              [CPythonOp.compareOp p.cmpOp] ++
              ([CPythonOp.popJumpIfFalse elseTarget] ++ thenCode ++ elseCode) := by
            simp only [hcodeDef, condCode, List.append_assoc]
          have hcmpAt : code[1 + (compileExpr p.lhs).length + (compileExpr p.rhs).length]? =
              some (CPythonOp.compareOp p.cmpOp) := by
            rw [hcodeCmp]
            have hidx : ([CPythonOp.resume 0] ++ compileExpr p.lhs ++ compileExpr p.rhs).length =
                1 + (compileExpr p.lhs).length + (compileExpr p.rhs).length := by
              simp [List.length_append]
              omega
            rw [<- hidx]
            exact getElem?_append_singleton
              ([CPythonOp.resume 0] ++ compileExpr p.lhs ++ compileExpr p.rhs)
              (CPythonOp.compareOp p.cmpOp)
              ([CPythonOp.popJumpIfFalse elseTarget] ++ thenCode ++ elseCode)
          have hcmpRun :
              runCode 1 code
                { pc := 1 + (compileExpr p.lhs).length + (compileExpr p.rhs).length
                  stack := [PyVal.int rv, PyVal.int lv]
                  locals := env.map PyVal.int
                  returned := none } =
              Except.ok {
                pc := 1 + condCode.length
                stack := [PyVal.bool (evalCmpOp p.cmpOp lv rv)]
                locals := env.map PyVal.int
                returned := none
              } := by
            have hlenCond : condCode.length =
                (compileExpr p.lhs).length + (compileExpr p.rhs).length + 1 := by
              simp [condCode]
              omega
            unfold runCode
            simp only [hcmpAt, stepOp]
            have hpcEq : 1 + (compileExpr p.lhs).length + (compileExpr p.rhs).length + 1 =
                1 + condCode.length := by
              omega
            rw [hpcEq]
            rfl
          have hcodeJmp : code =
              ([CPythonOp.resume 0] ++ condCode) ++
              [CPythonOp.popJumpIfFalse elseTarget] ++
              (thenCode ++ elseCode) := by
            simp only [hcodeDef, List.append_assoc]
          have hjmpAt : code[1 + condCode.length]? = some (CPythonOp.popJumpIfFalse elseTarget) := by
            rw [hcodeJmp]
            have hidx : ([CPythonOp.resume 0] ++ condCode).length = 1 + condCode.length := by
              simp
              omega
            rw [<- hidx]
            exact getElem?_append_singleton
              ([CPythonOp.resume 0] ++ condCode)
              (CPythonOp.popJumpIfFalse elseTarget)
              (thenCode ++ elseCode)
          let prefixFuel := 1 + (compileExpr p.lhs).length + (compileExpr p.rhs).length + 1 + 1
          have hprefixRun :
              runCode prefixFuel code
                { pc := 0, stack := [], locals := env.map PyVal.int, returned := none } =
              Except.ok {
                pc := if evalCmpOp p.cmpOp lv rv then 1 + condCode.length + 1 else elseTarget
                stack := []
                locals := env.map PyVal.int
                returned := none
              } := by
            have h1 := runCode_add 1 (compileExpr p.lhs).length code _ _ hres
            rw [hlRun] at h1
            have h2 := runCode_add (1 + (compileExpr p.lhs).length) (compileExpr p.rhs).length code _ _ h1
            rw [hrRun] at h2
            have h3 := runCode_add (1 + (compileExpr p.lhs).length + (compileExpr p.rhs).length) 1 code _ _ h2
            rw [hcmpRun] at h3
            have h4 := runCode_add (1 + (compileExpr p.lhs).length + (compileExpr p.rhs).length + 1) 1 code _ _ h3
            rw [h4]
            simp [runCode, hjmpAt, stepOp, pyTruthy]
            rfl
          have hlenCode : code.length = prefixFuel + thenCode.length + elseCode.length := by
            have hcond : condCode.length =
                (compileExpr p.lhs).length + (compileExpr p.rhs).length + 1 := by
              simp [condCode]
              omega
            simp [hcodeDef, prefixFuel, hcond]
            omega
          cases hcondVal : evalCmpOp p.cmpOp lv rv with
          | true =>
              simp [hcondVal] at heval hprefixRun
              have hcodeThen : code =
                  ([CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget]) ++
                  compileExpr p.thenBranch ++
                  ([CPythonOp.returnValue] ++ elseCode) := by
                simp only [hcodeDef, thenCode, List.append_assoc]
              have hthenExpr := runCode_compileExpr p.thenBranch env
                ([CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget])
                ([CPythonOp.returnValue] ++ elseCode)
                [] v heval
              rw [<- hcodeThen] at hthenExpr
              simp only [List.length_append, List.length_singleton] at hthenExpr
              have hcodeThenRet : code =
                  ([CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget] ++
                   compileExpr p.thenBranch) ++
                  [CPythonOp.returnValue] ++ elseCode := by
                simp only [hcodeDef, thenCode, List.append_assoc]
              have hretAt :
                  code[1 + condCode.length + 1 + (compileExpr p.thenBranch).length]? =
                    some CPythonOp.returnValue := by
                rw [hcodeThenRet]
                have hidx :
                    ([CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget] ++
                     compileExpr p.thenBranch).length =
                    1 + condCode.length + 1 + (compileExpr p.thenBranch).length := by
                  simp [List.length_append]
                  omega
                rw [<- hidx]
                exact getElem?_append_singleton
                  ([CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget] ++
                   compileExpr p.thenBranch)
                  CPythonOp.returnValue elseCode
              have hthenRun :
                  runCode thenCode.length code
                    { pc := 1 + condCode.length + 1
                      stack := []
                      locals := env.map PyVal.int
                      returned := none } =
                  Except.ok {
                    pc := 1 + condCode.length + 1 + (compileExpr p.thenBranch).length + 1
                    stack := []
                    locals := env.map PyVal.int
                    returned := some (PyVal.int v)
                  } := by
                have hlenThen : thenCode.length = (compileExpr p.thenBranch).length + 1 := by
                  simp [thenCode]
                rw [hlenThen, runCode_add (compileExpr p.thenBranch).length 1 code _ _ hthenExpr]
                simp [runCode, hretAt, stepOp]
              refine Exists.intro {
                pc := 1 + condCode.length + 1 + (compileExpr p.thenBranch).length + 1
                stack := []
                locals := env.map PyVal.int
                returned := some (PyVal.int v)
              } ?_
              refine And.intro ?_ (And.intro rfl rfl)
              have hfuel : code.length = (prefixFuel + thenCode.length) + elseCode.length := by
                omega
              rw [hfuel]
              have hpt := runCode_add prefixFuel thenCode.length code _ _ hprefixRun
              rw [hthenRun] at hpt
              rw [runCode_add (prefixFuel + thenCode.length) elseCode.length code _ _ hpt]
              exact runCode_returned elseCode.length code _ (PyVal.int v) rfl
          | false =>
              simp [hcondVal] at heval hprefixRun
              have hcodeElse : code =
                  ([CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget] ++
                   thenCode) ++
                  compileExpr p.elseBranch ++ [CPythonOp.returnValue] := by
                simp only [hcodeDef, elseCode, List.append_assoc]
              have helseExpr := runCode_compileExpr p.elseBranch env
                ([CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget] ++
                 thenCode)
                [CPythonOp.returnValue]
                [] v heval
              rw [<- hcodeElse] at helseExpr
              have hpreLen :
                  ([CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget] ++
                   thenCode).length = elseTarget := by
                simp [elseTarget, List.length_append]
                omega
              rw [hpreLen] at helseExpr
              have hcodeElseRet : code =
                  ([CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget] ++
                   thenCode ++ compileExpr p.elseBranch) ++
                  [CPythonOp.returnValue] ++ [] := by
                simp only [hcodeDef, elseCode, List.append_assoc, List.append_nil]
              have hretAt :
                  code[elseTarget + (compileExpr p.elseBranch).length]? =
                    some CPythonOp.returnValue := by
                rw [hcodeElseRet]
                have hidx :
                    ([CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget] ++
                     thenCode ++ compileExpr p.elseBranch).length =
                    elseTarget + (compileExpr p.elseBranch).length := by
                  simp [elseTarget, List.length_append]
                  omega
                rw [<- hidx]
                exact getElem?_append_singleton
                  ([CPythonOp.resume 0] ++ condCode ++ [CPythonOp.popJumpIfFalse elseTarget] ++
                   thenCode ++ compileExpr p.elseBranch)
                  CPythonOp.returnValue []
              have helseRun :
                  runCode elseCode.length code
                    { pc := elseTarget
                      stack := []
                      locals := env.map PyVal.int
                      returned := none } =
                  Except.ok {
                    pc := elseTarget + (compileExpr p.elseBranch).length + 1
                    stack := []
                    locals := env.map PyVal.int
                    returned := some (PyVal.int v)
                  } := by
                have hlenElse : elseCode.length = (compileExpr p.elseBranch).length + 1 := by
                  simp [elseCode]
                rw [hlenElse, runCode_add (compileExpr p.elseBranch).length 1 code _ _ helseExpr]
                simp [runCode, hretAt, stepOp]
              refine Exists.intro {
                pc := elseTarget + (compileExpr p.elseBranch).length + 1
                stack := []
                locals := env.map PyVal.int
                returned := some (PyVal.int v)
              } ?_
              refine And.intro ?_ (And.intro rfl rfl)
              have hfuel : code.length = (prefixFuel + elseCode.length) + thenCode.length := by
                omega
              rw [hfuel]
              have hpe := runCode_add prefixFuel elseCode.length code _ _ hprefixRun
              rw [helseRun] at hpe
              rw [runCode_add (prefixFuel + elseCode.length) thenCode.length code _ _ hpe]
              exact runCode_returned thenCode.length code _ (PyVal.int v) rfl

/-! ## Runtime `setattr` monkey-patching and dynamic `eval`/`exec` boundaries -/

inductive MethodImpl where
  | addConst (delta : Int)
  | mulConst (factor : Int)
  | constInt (value : Int)
  deriving Repr, BEq, DecidableEq

def evalMethodImpl (impl : MethodImpl) (arg : Int) : Int :=
  match impl with
  | MethodImpl.addConst delta => arg + delta
  | MethodImpl.mulConst factor => arg * factor
  | MethodImpl.constInt value => value

structure PyClassTable where
  entries : List (Prod String MethodImpl)
  deriving Repr, BEq, DecidableEq

def lookupMethod (tbl : PyClassTable) (name : String) : Option MethodImpl :=
  match tbl.entries.find? (fun entry => entry.1 == name) with
  | some (_, impl) => some impl
  | none => none

/-- Runtime `setattr(cls, name, fn)` overrides class method dispatch. -/
def pySetAttr (tbl : PyClassTable) (name : String) (impl : MethodImpl) : PyClassTable :=
  { entries := (name, impl) :: tbl.entries }

def invokeClassMethod (tbl : PyClassTable) (name : String) (arg : Int) : Option Int :=
  match lookupMethod tbl name with
  | some impl => some (evalMethodImpl impl arg)
  | none => none

def basePolicyClass : PyClassTable :=
  { entries := [("fee", MethodImpl.addConst 10)] }

def monkeyPatchedPolicyClass : PyClassTable :=
  pySetAttr basePolicyClass "fee" (MethodImpl.addConst 99)

inductive DynamicCodeSite where
  | staticPolicy
  | dynamicEval (expr : String)
  | dynamicExec (code : String)
  deriving Repr, BEq, DecidableEq

def classifyDynamicCode (site : DynamicCodeSite) : VerifyStatus :=
  match site with
  | DynamicCodeSite.staticPolicy => VerifyStatus.checked
  | DynamicCodeSite.dynamicEval _ => VerifyStatus.unknown
  | DynamicCodeSite.dynamicExec _ => VerifyStatus.unknown

/-- Theorem 4: Runtime `setattr` monkey-patching alters a class method's return
value (concrete counterexample), and dynamic `eval`/`exec` fail closed to
`unknown`. -/
theorem python_monkey_patch_and_eval_counterexample_or_unknown :
    invokeClassMethod basePolicyClass "fee" 5 = some 15 /\
    invokeClassMethod monkeyPatchedPolicyClass "fee" 5 = some 104 /\
    invokeClassMethod basePolicyClass "fee" 5 !=
      invokeClassMethod monkeyPatchedPolicyClass "fee" 5 /\
    (forall expr : String,
      classifyDynamicCode (DynamicCodeSite.dynamicEval expr) = VerifyStatus.unknown /\
      classifyDynamicCode (DynamicCodeSite.dynamicEval expr) != VerifyStatus.checked) /\
    (forall code : String,
      classifyDynamicCode (DynamicCodeSite.dynamicExec code) = VerifyStatus.unknown /\
      classifyDynamicCode (DynamicCodeSite.dynamicExec code) != VerifyStatus.checked) := by
  have h1 : invokeClassMethod basePolicyClass "fee" 5 = some 15 := by decide
  have h2 : invokeClassMethod monkeyPatchedPolicyClass "fee" 5 = some 104 := by decide
  have h3 : invokeClassMethod basePolicyClass "fee" 5 !=
      invokeClassMethod monkeyPatchedPolicyClass "fee" 5 := by decide
  have h4 : forall expr : String,
      classifyDynamicCode (DynamicCodeSite.dynamicEval expr) = VerifyStatus.unknown /\
      classifyDynamicCode (DynamicCodeSite.dynamicEval expr) != VerifyStatus.checked := by
    intro expr
    exact And.intro rfl rfl
  have h5 : forall code : String,
      classifyDynamicCode (DynamicCodeSite.dynamicExec code) = VerifyStatus.unknown /\
      classifyDynamicCode (DynamicCodeSite.dynamicExec code) != VerifyStatus.checked := by
    intro code
    exact And.intro rfl rfl
  exact And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h5)))

/-! ## `threading.Lock` deadlock vs ordered locking and SQLite WAL invariant -/

inductive LockId where
  | lockA
  | lockB
  deriving Repr, BEq, DecidableEq

def lockRank (l : LockId) : Nat :=
  match l with
  | LockId.lockA => 0
  | LockId.lockB => 1

structure TwoThreadLockState where
  t1Holds : Option LockId
  t1Wants : Option LockId
  t2Holds : Option LockId
  t2Wants : Option LockId
  deriving Repr, BEq, DecidableEq

def hasLockCycle (st : TwoThreadLockState) : Bool :=
  match st.t1Holds, st.t1Wants, st.t2Holds, st.t2Wants with
  | some h1, some w1, some h2, some w2 => (w1 == h2) && (w2 == h1) && (h1 != h2)
  | _, _, _, _ => false

def lockCycleVerdict (st : TwoThreadLockState) : VerifyStatus :=
  if hasLockCycle st then VerifyStatus.refuted else VerifyStatus.checked

def invertedLockDeadlockState : TwoThreadLockState :=
  {
    t1Holds := some LockId.lockA
    t1Wants := some LockId.lockB
    t2Holds := some LockId.lockB
    t2Wants := some LockId.lockA
  }

/-- Canonical lock ordering: a thread holding lock `h` only waits on lock `w`
with strictly higher rank (`lockRank h < lockRank w`). -/
def orderedLockRespect (st : TwoThreadLockState) : Prop :=
  (forall h1 w1 : LockId,
    st.t1Holds = some h1 -> st.t1Wants = some w1 -> lockRank h1 < lockRank w1) /\
  (forall h2 w2 : LockId,
    st.t2Holds = some h2 -> st.t2Wants = some w2 -> lockRank h2 < lockRank w2)

structure SqliteWalAccounts where
  alice : Int
  bob : Int
  deriving Repr, BEq, DecidableEq

def walTotalBalance (acc : SqliteWalAccounts) : Int :=
  acc.alice + acc.bob

/-- Atomic SQLite WAL transfer enforcing positive-amount and non-negative-balance
`CHECK` constraints. -/
def sqliteWalTransfer (acc : SqliteWalAccounts) (amount : Int) :
    Except String SqliteWalAccounts :=
  if amount <= 0 then
    Except.error "CHECK constraint failed: amount > 0"
  else if acc.alice < amount then
    Except.error "CHECK constraint failed: balance >= 0"
  else
    Except.ok { alice := acc.alice - amount, bob := acc.bob + amount }

/-- Theorem 5: Lock-order inversion between two threads reaches a deadlock cycle
(`refuted`), canonical lock ordering prevents any 2-thread deadlock cycle, and
atomic SQLite WAL transfer preserves total balance while rejecting non-positive
amounts. -/
theorem python_lock_cycle_deadlock_and_sqlite_tx_invariant :
    (hasLockCycle invertedLockDeadlockState = true /\
     lockCycleVerdict invertedLockDeadlockState = VerifyStatus.refuted) /\
    (forall st : TwoThreadLockState,
      orderedLockRespect st ->
      hasLockCycle st = false /\ lockCycleVerdict st = VerifyStatus.checked) /\
    (forall (acc acc' : SqliteWalAccounts) (amount : Int),
      sqliteWalTransfer acc amount = Except.ok acc' ->
      walTotalBalance acc' = walTotalBalance acc /\ amount > 0) /\
    (forall (acc : SqliteWalAccounts) (amount : Int),
      amount <= 0 ->
      sqliteWalTransfer acc amount = Except.error "CHECK constraint failed: amount > 0") := by
  have hdead : hasLockCycle invertedLockDeadlockState = true /\
      lockCycleVerdict invertedLockDeadlockState = VerifyStatus.refuted :=
    And.intro (by decide) (by decide)
  have hordSafe : forall st : TwoThreadLockState,
      orderedLockRespect st ->
      hasLockCycle st = false /\ lockCycleVerdict st = VerifyStatus.checked := by
    intro st hord
    have hno : hasLockCycle st = false := by
      unfold hasLockCycle
      cases h1 : st.t1Holds with
      | none => rfl
      | some l1 =>
          cases w1 : st.t1Wants with
          | none => rfl
          | some wl1 =>
              cases h2 : st.t2Holds with
              | none => rfl
              | some l2 =>
                  cases w2 : st.t2Wants with
                  | none => rfl
                  | some wl2 =>
                      have hr1 : lockRank l1 < lockRank wl1 := hord.1 l1 wl1 h1 w1
                      have hr2 : lockRank l2 < lockRank wl2 := hord.2 l2 wl2 h2 w2
                      cases l1 <;> cases wl1 <;> cases l2 <;> cases wl2 <;>
                        simp [lockRank] at hr1 hr2 |- <;> decide
    exact And.intro hno (by simp [lockCycleVerdict, hno])
  have hwal : forall (acc acc' : SqliteWalAccounts) (amount : Int),
      sqliteWalTransfer acc amount = Except.ok acc' ->
      walTotalBalance acc' = walTotalBalance acc /\ amount > 0 := by
    intro acc acc' amount htx
    unfold sqliteWalTransfer at htx
    by_cases hle : amount <= 0
    case pos =>
      simp [hle] at htx
    case neg =>
      simp [hle] at htx
      by_cases hbal : acc.alice < amount
      case pos =>
        simp [hbal] at htx
      case neg =>
        simp [hbal] at htx
        cases htx
        simp [walTotalBalance]
        omega
  have hneg : forall (acc : SqliteWalAccounts) (amount : Int),
      amount <= 0 ->
      sqliteWalTransfer acc amount = Except.error "CHECK constraint failed: amount > 0" := by
    intro acc amount hle
    unfold sqliteWalTransfer
    simp [hle]
  exact And.intro hdead (And.intro hordSafe (And.intro hwal hneg))

/-! ## Fail-closed boundaries for unmodeled C-API / opaque DLL / arbitrary eval -/

inductive PythonBoundaryTarget where
  | sourceVerifiedCExt
  | opaqueCExtWithoutSource
  | unmodeledCPythonCApi (symbol : String)
  | arbitraryEvalOrExec (snippet : String)
  deriving Repr, BEq, DecidableEq

structure PythonBoundaryDecision where
  status : VerifyStatus
  normativeApproved : Bool
  deriving Repr, BEq, DecidableEq

def evaluateBoundary (target : PythonBoundaryTarget) : PythonBoundaryDecision :=
  match target with
  | PythonBoundaryTarget.sourceVerifiedCExt =>
      { status := VerifyStatus.checked, normativeApproved := false }
  | PythonBoundaryTarget.opaqueCExtWithoutSource =>
      { status := VerifyStatus.unknown, normativeApproved := false }
  | PythonBoundaryTarget.unmodeledCPythonCApi _ =>
      { status := VerifyStatus.unknown, normativeApproved := false }
  | PythonBoundaryTarget.arbitraryEvalOrExec _ =>
      { status := VerifyStatus.unknown, normativeApproved := false }

/-- Theorem 6: Unmodeled CPython C-API, opaque DLLs without C source, and
arbitrary `eval`/`exec` strictly fail closed to `unknown` with
`normativeApproved = false`. -/
theorem python_unmodeled_c_ext_or_arbitrary_eval_fails_closed :
    evaluateBoundary PythonBoundaryTarget.opaqueCExtWithoutSource =
      { status := VerifyStatus.unknown, normativeApproved := false } /\
    (forall sym : String,
      evaluateBoundary (PythonBoundaryTarget.unmodeledCPythonCApi sym) =
        { status := VerifyStatus.unknown, normativeApproved := false }) /\
    (forall snippet : String,
      evaluateBoundary (PythonBoundaryTarget.arbitraryEvalOrExec snippet) =
        { status := VerifyStatus.unknown, normativeApproved := false }) /\
    (forall target : PythonBoundaryTarget,
      (evaluateBoundary target).normativeApproved = false) := by
  have h1 : evaluateBoundary PythonBoundaryTarget.opaqueCExtWithoutSource =
      { status := VerifyStatus.unknown, normativeApproved := false } := rfl
  have h2 : forall sym : String,
      evaluateBoundary (PythonBoundaryTarget.unmodeledCPythonCApi sym) =
        { status := VerifyStatus.unknown, normativeApproved := false } := by
    intro sym
    rfl
  have h3 : forall snippet : String,
      evaluateBoundary (PythonBoundaryTarget.arbitraryEvalOrExec snippet) =
        { status := VerifyStatus.unknown, normativeApproved := false } := by
    intro snippet
    rfl
  have h4 : forall target : PythonBoundaryTarget,
      (evaluateBoundary target).normativeApproved = false := by
    intro target
    cases target <;> rfl
  exact And.intro h1 (And.intro h2 (And.intro h3 h4))

end PythonDeepVerification
