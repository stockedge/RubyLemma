import Std
namespace GenEvalInstanceHier

abbrev EnvTable := String → Option Int

structure InstanceState where
  ivars : EnvTable
  constants : EnvTable

/-- Constant lookup for a string `instance_eval`: the receiver class first,
then the lexical constant table. -/
def resolveConst (inst : InstanceState) (lexical : EnvTable) (name : String) :
    Option Int :=
  match inst.constants name with
  | some v => some v
  | none => lexical name

inductive Expr where
  | lit (n : Int)
  | ivar (name : String)
  | local (name : String)
  | const (name : String)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  deriving Repr

def evalWith (ivars locals constants : String → Option Int) : Expr → Option Int
  | .lit n => some n
  | .ivar name => ivars name
  | .local name => locals name
  | .const name => constants name
  | .add a b =>
      match evalWith ivars locals constants a, evalWith ivars locals constants b with
      | some x, some y => some (x + y)
      | _, _ => none
  | .sub a b =>
      match evalWith ivars locals constants a, evalWith ivars locals constants b with
      | some x, some y => some (x - y)
      | _, _ => none
  | .mul a b =>
      match evalWith ivars locals constants a, evalWith ivars locals constants b with
      | some x, some y => some (x * y)
      | _, _ => none

/-- String `instance_eval`: receiver ivars, outer locals, and receiver-first
constant lookup. -/
def evalInstanceString (inst : InstanceState) (locals lexical : EnvTable)
    (expr : Expr) : Option Int :=
  evalWith inst.ivars locals (resolveConst inst lexical) expr

/-- Block `instance_eval`: receiver ivars, captured outer locals, and lexical
constant lookup from the block definition site. -/
def evalInstanceBlock (inst : InstanceState) (outer lexical : EnvTable)
    (expr : Expr) : Option Int :=
  evalWith inst.ivars outer lexical expr

/-- `binding.eval`: reads the captured local binding table. -/
def evalBindingExpr (captured : EnvTable) (expr : Expr) : Option Int :=
  evalWith (fun _ => none) captured (fun _ => none) expr

theorem instance_eval_string_reads_receiver_ivar
    (inst : InstanceState) (locals lexical : EnvTable)
    (ivar constName : String) (a b : Int)
    (hIvar : inst.ivars ivar = some a)
    (hConst : resolveConst inst lexical constName = some b) :
    evalInstanceString inst locals lexical
      (.add (.ivar ivar) (.const constName)) = some (a + b) := by
  simp [evalInstanceString, evalWith, hIvar, hConst]

theorem instance_eval_block_captures_outer_local
    (inst : InstanceState) (outer lexical : EnvTable)
    (ivar localName : String) (a b : Int)
    (hIvar : inst.ivars ivar = some a)
    (hOuter : outer localName = some b) :
    evalInstanceBlock inst outer lexical
      (.add (.ivar ivar) (.local localName)) = some (a + b) := by
  simp [evalInstanceBlock, evalWith, hIvar, hOuter]

theorem binding_eval_reads_captured_local
    (captured : EnvTable) (name : String) (v : Int)
    (h : captured name = some v) :
    evalBindingExpr captured (.local name) = some v := by
  simp [evalBindingExpr, evalWith, h]

inductive ExceptionClass where
  | exception
  | standardError
  | runtimeError
  | nameError
  | noMethodError
  | indexError
  | keyError
  | argumentError
  | zeroDivisionError
  | typeError
  | ioError
  | rangeError
  | frozenError
  deriving DecidableEq

def isSubclass (sub sup : ExceptionClass) : Bool :=
  if sub = sup then true
  else
    match sup with
    | .exception => true
    | .standardError =>
        match sub with
        | .exception => false
        | _ => true
    | .nameError => sub = .noMethodError
    | .indexError => sub = .keyError
    | _ => false

structure Handler where
  cls : ExceptionClass
  result : Int

def dispatch : List Handler → ExceptionClass → Option Int
  | [], _ => none
  | h :: rest, ex =>
      if isSubclass ex h.cls then some h.result else dispatch rest ex

def reachedClause : List Handler → Nat → ExceptionClass → Bool
  | [], _, _ => false
  | h :: _, 0, ex => isSubclass ex h.cls
  | h :: rest, n + 1, ex =>
      if isSubclass ex h.cls then false else reachedClause rest n ex

theorem subclass_caught_by_superclass :
    isSubclass .noMethodError .nameError = true ∧
    isSubclass .noMethodError .standardError = true ∧
    isSubclass .keyError .indexError = true ∧
    isSubclass .keyError .standardError = true := by
  decide

theorem specific_rescue_precedes_superclass
    (v1 v2 v3 : Int) (ex : ExceptionClass)
    (h : isSubclass ex .noMethodError = true) :
    dispatch
      [{ cls := .noMethodError, result := v1 },
       { cls := .nameError, result := v2 },
       { cls := .standardError, result := v3 }] ex = some v1 := by
  simp [dispatch, h]

theorem shadowed_rescue_clause_unreachable
    (v1 v2 : Int) (ex : ExceptionClass)
    (h : isSubclass ex .standardError = true) :
    dispatch
      [{ cls := .standardError, result := v1 },
       { cls := .zeroDivisionError, result := v2 }] ex = some v1 ∧
    reachedClause
      [{ cls := .standardError, result := v1 },
       { cls := .zeroDivisionError, result := v2 }] 1 ex = false := by
  simp [dispatch, reachedClause, h]

end GenEvalInstanceHier
