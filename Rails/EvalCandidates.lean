namespace EvalCandidates

abbrev Bytes := List Nat

inductive Expr where
  | literal (bytes : Bytes)
  | branch (guard : Nat) (yes no : Expr)
  | concat (left right : Expr)

def render (env : Nat → Bool) : Expr → Bytes
  | .literal bs => bs
  | .branch g yes no => if env g then render env yes else render env no
  | .concat left right => render env left ++ render env right

def traced (env : Nat → Bool × List Nat) : Expr → Bytes × List Nat
  | .literal bs => (bs,[])
  | .branch key yes no =>
    let g := env key
    let child := if g.1 then traced env yes else traced env no
    (child.1,g.2 ++ child.2)
  | .concat left right =>
    let l := traced env left
    let r := traced env right
    (l.1 ++ r.1,l.2 ++ r.2)

theorem tracedRender (env : Nat → Bool × List Nat) (e : Expr) :
    (traced env e).1 = render (fun key => (env key).1) e := by
  induction e with
  | literal => rfl
  | branch key yes no hy hn =>
    cases h : (env key).1 <;> simp [traced,render,h,hy,hn]
  | concat left right hl hr => simp [traced,render,hl,hr]

def enumerate : Expr → List Bytes
  | .literal bs => [bs]
  | .branch _ yes no => enumerate yes ++ enumerate no
  | .concat left right =>
    (enumerate left).flatMap fun a => (enumerate right).map fun b => a ++ b

theorem covers (env : Nat → Bool) (e : Expr) : render env e ∈ enumerate e := by
  induction e with
  | literal bs => simp [render,enumerate]
  | branch g yes no hy hn =>
    cases h : env g <;> simp [render,enumerate,h,hy,hn]
  | concat left right hl hr =>
    simp only [render,enumerate,List.mem_flatMap,List.mem_map]
    exact ⟨render env left, hl, render env right, hr, rfl⟩

end EvalCandidates

namespace EvalCandidates

structure Obligation where
  source : Bytes
  agreement : Prop

def valid : List Obligation → Prop
  | [] => True
  | c :: rest => c.agreement ∧ valid rest

theorem memberValid (cs : List Obligation) (h : valid cs) (c : Obligation)
    (mem : c ∈ cs) : c.agreement := by
  induction cs with
  | nil => contradiction
  | cons a tail ih =>
    rw [valid] at h
    rcases List.mem_cons.mp mem with eq | later
    · subst c; exact h.1
    · exact ih h.2 later

theorem selectValid (expr : Expr) (cs : List Obligation)
    (aligned : cs.map Obligation.source = enumerate expr) (ok : valid cs)
    (env : Nat → Bool) :
    ∃ c ∈ cs, c.source = render env expr ∧ c.agreement := by
  have mem := covers env expr
  rw [← aligned] at mem
  obtain ⟨c,h,eq⟩ := List.mem_map.mp mem
  exact ⟨c,h,eq,memberValid cs ok c h⟩

end EvalCandidates
