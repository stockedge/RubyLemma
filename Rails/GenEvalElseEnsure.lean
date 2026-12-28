import Std
namespace GenEvalElseEnsure

inductive Op where
  | add | sub | mul | quot | rem

def applyOp : Op -> Int -> Int -> Option Int
  | .add, x, y => some (x+y)
  | .sub, x, y => some (x-y)
  | .mul, x, y => some (x*y)
  | .quot, x, y => if y = 0 then none else some (if y < 0 then (-x)/(-y) else x/y)
  | .rem, x, y => if y = 0 then none else some (if y < 0 then -((-x)%(-y)) else x%y)

theorem zeroExactly (op : Op) (x y : Int) :
    applyOp op x y = none <-> (op = .quot \/ op = .rem) /\ y = 0 := by
  cases op <;> by_cases h : y = 0 <;> simp [applyOp,h]

inductive Expr where
  | val (x : Int)
  | bin (op : Op) (left right : Expr)

def eval : Expr -> Option Int
  | .val x => some x
  | .bin op l r => (eval l).bind fun x => (eval r).bind fun y => applyOp op x y

inductive Ins where
  | push (x : Int)
  | calc (op : Op)

def emit : Expr -> List Ins
  | .val x => [.push x]
  | .bin op l r => emit l ++ emit r ++ [.calc op]

inductive Result where
  | zeroDivision | invalid | stack (xs : List Int)

def run : List Ins -> List Int -> Result
  | [], s => .stack s
  | .push x :: rest, s => run rest (x::s)
  | .calc op :: rest, y::x::s =>
    match applyOp op x y with
    | none => .zeroDivision
    | some z => run rest (z::s)
  | .calc _ :: _, _ => .invalid

theorem preserve (e : Expr) (tail : List Ins) (s : List Int) :
    run (emit e ++ tail) s =
      match eval e with
      | none => .zeroDivision
      | some n => run tail (n::s) := by
  induction e generalizing tail s with
  | val => rfl
  | bin op l r ihl ihr =>
    simp only [emit, List.append_assoc, ihl, eval]
    cases eval l with
    | none => rfl
    | some x =>
      simp only [ihr]
      cases eval r with
      | none => rfl
      | some y => rfl

inductive Rel where
  | lt | le | gt | ge | eq

def test : Rel -> Int -> Bool
  | .lt, x => decide (x < 0)
  | .le, x => decide (x <= 0)
  | .gt, x => decide (x > 0)
  | .ge, x => decide (x >= 0)
  | .eq, x => decide (x = 0)

abbrev Bytes := List UInt8
inductive Outcome where
  | zeroDivision | invalid | argument (bytes : Bytes)

inductive BranchExpr where
  | lit (bytes : Bytes)
  | cond (cond : Expr) (rel : Rel) (yes no : Bytes)

def evalBranch : BranchExpr -> Outcome
  | .lit bytes => .argument bytes
  | .cond e rel yes no =>
    match eval e with
    | none => .zeroDivision
    | some n => .argument (if test rel n then yes else no)

abbrev Handlers := List (Prod Bool Bytes)

def dispatch : Handlers -> Outcome
  | [] => .zeroDivision
  | (matchesZero, fallback) :: rest =>
    if matchesZero then .argument fallback else dispatch rest

theorem firstMatch (hs : Handlers) :
    dispatch hs = match hs.find? Prod.fst with
      | none => Outcome.zeroDivision
      | some entry => Outcome.argument entry.2 := by
  induction hs with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | mk b bytes => cases b <;> simp [dispatch,List.find?,ih]

/-- `begin` body + ordered rescue clauses + optional else. An exception raised
by the `else` clause is not routed back through `dispatch`; it escapes with
`.zeroDivision`. -/
def evalBlock (body : BranchExpr) (hs : Handlers) (elseClause : Option BranchExpr)
    (finalizer : Option Expr) : Outcome :=
  let afterBody : Outcome :=
    match evalBranch body with
    | .zeroDivision => dispatch hs
    | .argument b =>
      match elseClause with
      | none => .argument b
      | some ec => evalBranch ec
    | .invalid => .invalid
  match finalizer with
  | none => afterBody
  | some f =>
    match eval f with
    | none => .zeroDivision
    | some _ => afterBody

def EnsureNormal : Option Expr -> Prop
  | none => True
  | some f => exists n, eval f = some n

theorem elseOnlyOnNormal (body elseClause : BranchExpr) (hs : Handlers)
    (finalizer : Option Expr) (b : Bytes)
    (hBody : evalBranch body = .argument b)
    (hEnsure : EnsureNormal finalizer) :
    evalBlock body hs (some elseClause) finalizer = evalBranch elseClause := by
  cases finalizer with
  | none => simp [evalBlock, hBody]
  | some f =>
    simp only [EnsureNormal] at hEnsure
    rcases hEnsure with ⟨n, hn⟩
    simp [evalBlock, hBody, hn]

theorem elseExceptionNotRescued (body elseClause : BranchExpr) (fallback : Bytes)
    (rest : Handlers) (finalizer : Option Expr) (b : Bytes)
    (hBody : evalBranch body = .argument b)
    (hElse : evalBranch elseClause = .zeroDivision)
    (hEnsure : EnsureNormal finalizer) :
    evalBlock body ((true, fallback) :: rest) (some elseClause) finalizer =
      .zeroDivision := by
  cases finalizer with
  | none => simp [evalBlock, hBody, hElse]
  | some f =>
    simp only [EnsureNormal] at hEnsure
    rcases hEnsure with ⟨n, hn⟩
    simp [evalBlock, hBody, hElse, hn]

theorem rescueSkipsElse (body elseClause : BranchExpr) (fallback : Bytes)
    (rest : Handlers) (finalizer : Option Expr)
    (hBody : evalBranch body = .zeroDivision)
    (hEnsure : EnsureNormal finalizer) :
    evalBlock body ((true, fallback) :: rest) (some elseClause) finalizer =
      .argument fallback := by
  cases finalizer with
  | none => simp [evalBlock, hBody, dispatch]
  | some f =>
    simp only [EnsureNormal] at hEnsure
    rcases hEnsure with ⟨n, hn⟩
    simp [evalBlock, hBody, dispatch, hn]

theorem ensureOverridesAll (body : BranchExpr) (hs : Handlers)
    (elseClause : Option BranchExpr) (f : Expr)
    (hFinal : eval f = none) :
    evalBlock body hs elseClause (some f) = .zeroDivision := by
  simp [evalBlock, hFinal]

structure Kernel where
  code : List Ins
  rel : Rel
  yes : Bytes
  no : Bytes

def compileKernel (e : Expr) (rel : Rel) (yes no : Bytes) : Kernel :=
  { code := emit e, rel := rel, yes := yes, no := no }

def execKernel (k : Kernel) : Outcome :=
  match run k.code [] with
  | .zeroDivision => .zeroDivision
  | .stack [n] => .argument (if test k.rel n then k.yes else k.no)
  | _ => .invalid

inductive CompiledBranch where
  | literal (bytes : Bytes)
  | conditional (k : Kernel)

def compileBranch : BranchExpr -> CompiledBranch
  | .lit bytes => .literal bytes
  | .cond e rel yes no => .conditional (compileKernel e rel yes no)

def execBranch : CompiledBranch -> Outcome
  | .literal bytes => .argument bytes
  | .conditional k => execKernel k

theorem branchCorrespondence (b : BranchExpr) :
    execBranch (compileBranch b) = evalBranch b := by
  cases b with
  | lit bytes => rfl
  | cond e rel yes no =>
    simp only [compileBranch, execBranch, compileKernel, execKernel, evalBranch]
    have h := preserve e [] []
    rw [List.append_nil] at h
    rw [h]
    cases eval e <;> rfl

structure CatchBlock where
  body : CompiledBranch
  rescueEntries : Handlers
  elseClause : Option CompiledBranch
  ensureCode : Option (List Ins)

def compileElse : Option BranchExpr -> Option CompiledBranch
  | none => none
  | some e => some (compileBranch e)

def compileEnsure : Option Expr -> Option (List Ins)
  | none => none
  | some f => some (emit f)

def compileBlock (body : BranchExpr) (hs : Handlers) (elseClause : Option BranchExpr)
    (finalizer : Option Expr) : CatchBlock :=
  { body := compileBranch body
    rescueEntries := hs
    elseClause := compileElse elseClause
    ensureCode := compileEnsure finalizer }

def cleanupCode : Option (List Ins) -> Outcome -> Outcome
  | none, prior => prior
  | some code, prior =>
    match run code [] with
    | .stack [_] => prior
    | .zeroDivision => .zeroDivision
    | _ => .invalid

def execBlock (p : CatchBlock) : Outcome :=
  cleanupCode p.ensureCode <|
    match execBranch p.body with
    | .zeroDivision => dispatch p.rescueEntries
    | .argument b =>
      match p.elseClause with
      | none => .argument b
      | some ec => execBranch ec
    | .invalid => .invalid

@[simp] theorem cleanupCode_none (prior : Outcome) :
    cleanupCode none prior = prior := rfl

@[simp] theorem cleanupEffect (f : Expr) (prior : Outcome) :
    cleanupCode (some (emit f)) prior =
      match eval f with
      | none => .zeroDivision
      | some _ => prior := by
  simp only [cleanupCode]
  have h := preserve f [] []
  rw [List.append_nil] at h
  rw [h]
  cases eval f <;> rfl

@[simp] theorem branchCorrespondence_simp (b : BranchExpr) :
    execBranch (compileBranch b) = evalBranch b := branchCorrespondence b

theorem correspondence (body : BranchExpr) (hs : Handlers)
    (elseClause : Option BranchExpr) (finalizer : Option Expr) :
    execBlock (compileBlock body hs elseClause finalizer) =
      evalBlock body hs elseClause finalizer := by
  cases elseClause with
  | none =>
    cases finalizer with
    | none => simp [execBlock, evalBlock, compileBlock, compileElse, compileEnsure]
    | some f =>
      simp [execBlock, evalBlock, compileBlock, compileElse, compileEnsure, cleanupEffect]
  | some ec =>
    cases finalizer with
    | none => simp [execBlock, evalBlock, compileBlock, compileElse, compileEnsure]
    | some f =>
      simp [execBlock, evalBlock, compileBlock, compileElse, compileEnsure, cleanupEffect]

end GenEvalElseEnsure
