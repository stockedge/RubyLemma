import ML50.ExtendedIR

namespace ML50.ExtendedIR.CFG

/-- Scalar locals only. No references, heaps or aliases inhabit this language. -/
inductive Local where
  | x | y
  deriving DecidableEq, Repr

abbrev State := Local → Int

def pair (x y : Int) : State
  | .x => x
  | .y => y

theorem snapshot (s : State) : pair (s .x) (s .y) = s := by
  funext l
  cases l <;> rfl

inductive Arith (V : Type) where
  | ref (v : V)
  | lit (i : Int)
  | add (a b : Arith V)
  | sub (a b : Arith V)
  deriving Repr

inductive Test (V : Type) where
  | lt (a b : Arith V)
  | eq (a b : Arith V)
  | always
  deriving Repr

def value (env : V → Int) : Arith V → Int
  | .ref v => env v
  | .lit i => i
  | .add a b => value env a + value env b
  | .sub a b => value env a - value env b

def holds (env : V → Int) : Test V → Bool
  | .lt a b => decide (value env a < value env b)
  | .eq a b => value env a == value env b
  | .always => true

/-- A structured loop body with explicit fallthrough, break and method return. -/
inductive Body where
  | set (l : Local) (rhs : Arith Local) (rest : Body)
  | branch (test : Test Local) (yes no : Body)
  | back
  | stop
  | ret (v : Arith Local)
  deriving Repr

inductive Edge where
  | back (s : State)
  | stop (s : State)
  | ret (v : Int)

def update (s : State) (l : Local) (v : Int) (i : Local) : Int :=
  if i = l then v else s i

def step (s : State) : Body → Edge
  | .set l rhs rest => step (update s l (value s rhs)) rest
  | .branch t yes no => if holds s t then step s yes else step s no
  | .back => .back s
  | .stop => .stop s
  | .ret a => .ret (value s a)

/-- Each binder extends the dominating scope only in its continuation.
    Register zero denotes the fresh definition. Header arguments merge the
    initial values and the values supplied on each back edge. -/
inductive Block : Nat → Type where
  | bind (rhs : Arith (Fin n)) (rest : Block (n+1)) : Block n
  | branch (test : Test (Fin n)) (yes no : Block n) : Block n
  | back (args : Local → Fin n) : Block n
  | stop (args : Local → Fin n) : Block n
  | ret (v : Arith (Fin n)) : Block n

def execute (env : Fin n → Int) : Block n → Edge
  | .bind a rest => execute (Fin.cases (value env a) env) rest
  | .branch t yes no => if holds env t then execute env yes else execute env no
  | .back args => .back (env ∘ args)
  | .stop args => .stop (env ∘ args)
  | .ret a => .ret (value env a)

def rename (r : Local → Fin n) : Arith Local → Arith (Fin n)
  | .ref v => .ref (r v)
  | .lit i => .lit i
  | .add a b => .add (rename r a) (rename r b)
  | .sub a b => .sub (rename r a) (rename r b)

def renameTest (r : Local → Fin n) : Test Local → Test (Fin n)
  | .lt a b => .lt (rename r a) (rename r b)
  | .eq a b => .eq (rename r a) (rename r b)
  | .always => .always

def fresh (r : Local → Fin n) (target : Local) (l : Local) : Fin (n+1) :=
  if l = target then 0 else (r l).succ

def compile (r : Local → Fin n) : Body → Block n
  | .set l rhs rest => .bind (rename r rhs) (compile (fresh r l) rest)
  | .branch t yes no => .branch (renameTest r t) (compile r yes) (compile r no)
  | .back => .back r
  | .stop => .stop r
  | .ret a => .ret (rename r a)

theorem value_rename (env : Fin n → Int) (r : Local → Fin n) (a : Arith Local) :
    value env (rename r a) = value (env ∘ r) a := by
  induction a <;> simp_all [rename, value]

theorem holds_rename (env : Fin n → Int) (r : Local → Fin n) (t : Test Local) :
    holds env (renameTest r t) = holds (env ∘ r) t := by
  cases t <;> simp [renameTest, holds, value_rename]

theorem update_fresh (env : Fin n → Int) (r : Local → Fin n) (l : Local) (v : Int) :
    (Fin.cases v env : Fin (n+1) → Int) ∘ fresh r l = update (env ∘ r) l v := by
  funext i
  by_cases h : i = l <;> simp [fresh, update, h]

theorem compile_step (body : Body) (env : Fin n → Int) (r : Local → Fin n) :
    execute env (compile r body) = step (env ∘ r) body := by
  induction body generalizing n with
  | set l a rest ih => simp only [compile, execute, ih, update_fresh, value_rename, step]
  | branch t yes no hy hn => simp only [compile, execute, holds_rename, hy, hn, step]
  | back | stop => rfl
  | ret a => simp [execute, compile, value_rename, step]

def header : Local → Fin 2
  | .x => 0
  | .y => 1

def registers (s : State) (i : Fin 2) : Int :=
  if i = 0 then s .x else s .y

theorem header_eq (s : State) : registers s ∘ header = s := by
  funext i
  cases i <;> rfl

theorem compile_header (body : Body) (s : State) :
    execute (registers s) (compile header body) = step s body := by
  rw [compile_step, header_eq]

inductive Result where
  | done (v : Int)
  | unknown
  deriving Repr, DecidableEq

/-- Fuel counts executed loop iterations. A false guard needs no fuel.
    Exhaustion alone never establishes nontermination. -/
def run (guard : Test Local) (body : State → Edge) (post : Arith Local) :
    Nat → State → Result
  | 0, s => if holds s guard then .unknown else .done (value s post)
  | fuel+1, s =>
    if holds s guard then
      match body s with
      | .back next => run guard body post fuel (pair (next .x) (next .y))
      | .stop last => .done (value last post)
      | .ret v => .done v
    else .done (value s post)

structure Loop where
  guard : Test (Fin 2)
  body : Block 2
  post : Arith (Fin 2)

def lower (guard : Test Local) (body : Body) (post : Arith Local) : Loop :=
  ⟨renameTest header guard, compile header body, rename header post⟩

def Loop.eval (loop : Loop) : Nat → State → Result
  | 0, s =>
    if holds (registers s) loop.guard then .unknown
    else .done (value (registers s) loop.post)
  | fuel+1, s =>
    if holds (registers s) loop.guard then
      match execute (registers s) loop.body with
      | .back next => loop.eval fuel (pair (next .x) (next .y))
      | .stop last => .done (value (registers last) loop.post)
      | .ret v => .done v
    else .done (value (registers s) loop.post)

def runSSA (guard : Test Local) (body : Body) (post : Arith Local) :=
  (lower guard body post).eval

theorem compile_loop (guard : Test Local) (body : Body) (post : Arith Local) :
    runSSA guard body post = run guard (fun s => step s body) post := by
  funext fuel s
  induction fuel generalizing s with
  | zero => simp only [runSSA, Loop.eval, lower, holds_rename, value_rename, header_eq, run]
  | succ fuel ih =>
    unfold runSSA lower at *
    simp only [Loop.eval, holds_rename, value_rename, header_eq, compile_header, ih, run]

theorem spin_unknown (fuel : Nat) (s : State) (post : Arith Local) :
    runSSA .always .back post fuel s = .unknown := by
  rw [compile_loop]
  induction fuel generalizing s <;> simp_all [run, holds, step]

namespace Transfer

def guard : Test Local := .lt (.lit 0) (.ref .x)
def body : Body :=
  .set .x (.sub (.ref .x) (.lit 1))
    (.set .y (.add (.ref .y) (.lit 2)) .back)
def post : Arith Local := .ref .y

def invariant (initial : Int) (s : State) : Prop :=
  0 ≤ s .x ∧ s .y + 2 * s .x = 2 * initial

theorem init (n : Nat) : invariant n (pair n 0) := by
  simp [invariant, pair]

theorem body_step (s : State) :
    step s body = .back (pair (s .x - 1) (s .y + 2)) := by
  unfold body
  simp only [step, value]
  congr 1
  funext l
  cases l <;> rfl

theorem preserve (n : Int) (s t : State) (h : invariant n s)
    (g : holds s guard = true) (edge : step s body = .back t) :
    invariant n t ∧ t .x < s .x := by
  rw [body_step] at edge
  cases edge
  have positive : 0 < s .x := of_decide_eq_true g
  simp [invariant, pair] at *
  omega

theorem exit_value (n : Int) (s : State) (h : invariant n s)
    (g : holds s guard = false) : value s post = 2 * n := by
  have nonpositive : Not (0 < s .x) := of_decide_eq_false g
  simp [invariant, post, value] at *
  omega

theorem terminates (fuel : Nat) (n : Int) (s : State)
    (h : invariant n s) (enough : s .x ≤ fuel) :
    runSSA guard body post fuel s = .done (2 * n) := by
  rw [compile_loop]
  induction fuel generalizing s with
  | zero =>
    have g : holds s guard = false := by exact decide_eq_false (show Not (0 < s .x) by omega)
    simp [run, g, exit_value n s h g]
  | succ fuel ih =>
    cases g : holds s guard with
    | false => simp [run, g, exit_value n s h g]
    | true =>
      have next := preserve n s _ h g (body_step s)
      simp only [run, g, ite_true]
      rw [body_step]
      simp only [snapshot]
      exact ih _ next.1 (by omega)

theorem total (n : Nat) :
    runSSA guard body post n (pair n 0) = .done (2 * (n : Int)) :=
  terminates n n _ (init n) (by simp [pair])

end Transfer
end ML50.ExtendedIR.CFG
