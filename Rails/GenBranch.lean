import Rails.GenRuby

namespace GenBranch
open GenRuby

inductive Cmp where
  | lt | le | gt | ge | eq | ne

def test (op : Cmp) (a b : Int) : Bool :=
  match op with
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .gt => decide (a > b)
  | .ge => decide (a ≥ b)
  | .eq => decide (a = b)
  | .ne => !decide (a = b)

-- In this typed fragment only false is falsey. Integer zero is truthy.
def rubyNot : Sum Int (Sum Bool (List Nat)) -> Sum Int (Sum Bool (List Nat))
  | .inr (.inl b) => .inr (.inl (!b))
  | _ => .inr (.inl false)

def covers (lo hi : Option Int) (exclusive : Bool) (v : Int) : Bool :=
  lo.all (fun n => decide (n ≤ v)) &&
  hi.all (fun n => if exclusive then decide (v < n) else decide (v ≤ n))

theorem covers_iff (lo hi : Option Int) (exclusive : Bool) (v : Int) :
    covers lo hi exclusive v = true ↔
      (∀ l ∈ lo, l ≤ v) ∧ (∀ h ∈ hi, if exclusive then v < h else v ≤ h) := by
  cases lo <;> cases hi <;> cases exclusive <;> simp [covers]
def runBound (x : Int) : Option (List Op) → Option (Option Int)
  | none => some none
  | some code =>
    match run x code [] with
    | some [n] => some (some n)
    | _ => none

theorem bound_preserves (x : Int) (bound : Option Expr) :
    runBound x (bound.map (fun e => emit true e [])) = some (bound.map (fun e => compile e x)) := by
  cases bound <;> simp [runBound, bytecode_correct]
inductive Source where
  | interval (lo hi : Option Expr) (exclusive : Bool) (v : Expr) (yes no : Source)
  | logicalNot (body : Source)
  | value (e : Expr)
  | boolean (b : Bool)
  | symbol (bytes : List Nat)
  | ite (op : Cmp) (a b : Expr) (yes no : Source)

inductive Code where
  | rangeTest (lo hi : Option (List Op)) (exclusive : Bool) (v : List Op) (yes no : Code)
  | optNot (body : Code)
  | ret (ops : List Op)
  | retBool (b : Bool)
  | retSymbol (bytes : List Nat)
  | branchUnless (ops : List Op) (op : Cmp) (yes no : Code)

def denote (x : Int) : Source → Sum Int (Sum Bool (List Nat))
  | .interval lo hi exclusive v yes no =>
    if covers (lo.map (fun e => compile e x)) (hi.map (fun e => compile e x)) exclusive (compile v x)
    then denote x yes else denote x no
  | .logicalNot body => rubyNot (denote x body)
  | .value e => .inl (compile e x)
  | .boolean b => .inr (.inl b)
  | .symbol bytes => .inr (.inr bytes)
  | .ite op a b yes no =>
    if test op (compile a x) (compile b x) then denote x yes else denote x no

def execute (x : Int) : Code → Option (Sum Int (Sum Bool (List Nat)))
  | .rangeTest lo hi exclusive v yes no =>
    match runBound x lo, runBound x hi, run x v [] with
    | some l, some h, some [n] => if covers l h exclusive n then execute x yes else execute x no
    | _, _, _ => none
  | .optNot body => (execute x body).map rubyNot
  | .retBool b => some (.inr (.inl b))
  | .retSymbol bytes => some (.inr (.inr bytes))
  | .ret ops =>
    match run x ops [] with
    | some [v] => some (.inl v)
    | _ => none
  | .branchUnless ops op yes no =>
    match run x ops [] with
    | some [b,a] => if test op a b then execute x yes else execute x no
    | _ => none

def lower : Source → Code
  | .interval lo hi exclusive v yes no =>
    .rangeTest (lo.map (fun e => emit true e [])) (hi.map (fun e => emit true e []))
      exclusive (emit true v []) (lower yes) (lower no)
  | .logicalNot body => .optNot (lower body)
  | .boolean b => .retBool b
  | .symbol bytes => .retSymbol bytes
  | .value e => .ret (emit true e [])
  | .ite op a b yes no =>
    .branchUnless (emit true a (emit true b [])) op (lower yes) (lower no)

theorem preserves (e : Source) (x : Int) :
    execute x (lower e) = some (denote x e) := by
  induction e with
  | interval lo hi exclusive v yes no hy hn =>
    simp only [lower, execute, bound_preserves, bytecode_correct, denote, hy, hn]
    split <;> rfl
  | logicalNot body ih => simp [execute, lower, denote, ih]
  | boolean b | symbol b => rfl
  | value v => simp [execute, lower, bytecode_correct, denote]
  | ite op a b yes no hy hn =>
    simp only [lower, execute, stack_preservation, compiler_correct, run, denote]
    split <;> simp_all

/-- Short-circuit expansion of literal integer array membership. -/
def membership (needle : Expr) (yes no : Source) : List Int → Source
  | [] => no
  | n :: ns => .ite .eq needle (.lit n) yes (membership needle yes no ns)

theorem membership_correct (x : Int) (needle : Expr) (yes no : Source) (ns : List Int) :
    denote x (membership needle yes no ns) =
      if compile needle x ∈ ns then denote x yes else denote x no := by
  induction ns with
  | nil => simp [membership]
  | cons n ns ih =>
    by_cases h : compile needle x = n <;>
      simp [membership, denote, test, compile, ih, h]

end GenBranch
