import Std
namespace GuardException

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

structure Program where
  code : List Ins
  rel : Rel
  yes : Bytes
  no : Bytes

def execute (p : Program) : Outcome :=
  match run p.code [] with
  | .zeroDivision => .zeroDivision
  | .stack [n] => .argument (if test p.rel n then p.yes else p.no)
  | _ => .invalid

def source (e : Expr) (rel : Rel) (yes no : Bytes) : Outcome :=
  match eval e with
  | none => .zeroDivision
  | some n => .argument (if test rel n then yes else no)

theorem correspondence (e : Expr) (rel : Rel) (yes no : Bytes) :
    execute (Program.mk (emit e) rel yes no) = source e rel yes no := by
  have h := preserve e [] []
  rw [List.append_nil] at h
  unfold execute source
  simp only [h]
  cases eval e <;> rfl

theorem exceptionExactly (e : Expr) (rel : Rel) (yes no : Bytes) :
    execute (Program.mk (emit e) rel yes no) = .zeroDivision <-> eval e = none := by
  rw [correspondence]
  unfold source
  cases eval e <;> simp

def recover (fallback : Bytes) : Outcome -> Outcome
  | .zeroDivision => .argument fallback
  | other => other

theorem recover_preserves (fallback bytes : Bytes) :
    recover fallback (.argument bytes) = .argument bytes /\
    recover fallback .invalid = .invalid := by
  exact And.intro rfl rfl

theorem rescued (e : Expr) (rel : Rel) (yes no fallback : Bytes) :
    recover fallback (execute (Program.mk (emit e) rel yes no)) =
      match eval e with
      | none => Outcome.argument fallback
      | some n => Outcome.argument (if test rel n then yes else no) := by
  rw [correspondence]
  unfold source
  cases eval e <;> rfl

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

def handle (hs : Handlers) : Outcome -> Outcome
  | .zeroDivision => dispatch hs
  | other => other

def cleanup (body : List Ins) (prior : Outcome) : Outcome :=
  match run body [] with
  | .stack [_] => prior
  | .zeroDivision => .zeroDivision
  | _ => .invalid

theorem cleanupEffect (e : Expr) (prior : Outcome) :
    cleanup (emit e) prior =
      match eval e with
      | none => Outcome.zeroDivision
      | some _ => prior := by
  have h := preserve e [] []
  rw [List.append_nil] at h
  unfold cleanup
  rw [h]
  cases eval e <;> rfl

theorem orderedRecovery (e finalizer : Expr) (rel : Rel) (yes no : Bytes) (hs : Handlers) :
    cleanup (emit finalizer) (handle hs (execute (Program.mk (emit e) rel yes no))) =
      match eval finalizer with
      | none => Outcome.zeroDivision
      | some _ =>
        match eval e with
        | some n => Outcome.argument (if test rel n then yes else no)
        | none =>
          match hs.find? Prod.fst with
          | none => Outcome.zeroDivision
          | some entry => Outcome.argument entry.2 := by
  rw [cleanupEffect, correspondence]
  unfold source
  cases eval finalizer <;> cases eval e <;> simp [handle,firstMatch]

end GuardException
