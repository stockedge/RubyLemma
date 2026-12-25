import ML50.ExtendedIR

namespace ML50.ExtendedIR.CamlLight

inductive Tree where
  | leaf (amount : Int)
  | invalid (code : Int)
  | fork (left right : Tree)
  deriving Repr

def hi : Int := 1073741823
def lo : Int := -1073741824
def fits (x : Int) : Prop := lo ≤ x ∧ x ≤ hi
instance (x : Int) : Decidable (fits x) := by unfold fits; infer_instance

def valid : Tree → Prop
  | .leaf n => fits n
  | .invalid n => fits n
  | .fork a b => valid a ∧ valid b

def wrap (n : Int) : Int := (n - lo) % 2147483648 + lo

theorem bounded (n : Int) : fits (wrap n) := by
  unfold fits wrap lo hi
  omega

theorem exactIfFits (n : Int) (h : fits n) : wrap n = n := by
  unfold fits lo hi at h
  unfold wrap lo
  omega

abbrev Answer := Except Int Int × List String

def eval : Tree → Answer
  | .leaf n => (.ok n, ["L"])
  | .invalid n => (.error n, ["E"])
  | .fork a b =>
    let (x, xs) := eval a
    match x with
    | .error e => (.error e, "F" :: xs)
    | .ok i =>
      let (y, ys) := eval b
      let trace := "F" :: (xs ++ ys)
      match y with
      | .error e => (.error e, trace)
      | .ok j => (.ok (wrap (i + j)), trace)

/-- Continuations distinguish normal return and exception propagation. -/
def visit (t : Tree) (k fail : Int → Answer) (path : List String) : Answer :=
  match t with
  | .leaf n => let (v, rest) := k n; (v, path ++ ["L"] ++ rest)
  | .invalid n => let (v, rest) := fail n; (v, path ++ ["E"] ++ rest)
  | .fork a b =>
    visit a (fun i => visit b (fun j => k (wrap (i + j))) fail []) fail (path ++ ["F"])

theorem simulate (t : Tree) (k fail : Int → Answer) (p : List String) :
    visit t k fail p =
      let (x, xs) := eval t
      let (v, rest) := match x with | .ok n => k n | .error n => fail n
      (v, p ++ xs ++ rest) := by
  induction t generalizing k fail p with
  | leaf n | invalid n => rfl
  | fork a b ih jh =>
    simp only [visit, ih, jh, eval]
    generalize eval a = x
    generalize eval b = y
    obtain ⟨u,xs⟩ := x
    obtain ⟨v,ys⟩ := y
    cases u <;> cases v <;> simp [List.append_assoc]

theorem firstError (e : Int) (b : Tree) :
    eval (.fork (.invalid e) b) = (.error e, ["F","E"]) := rfl

theorem overflow : wrap (hi + 1) = lo := by decide
theorem underflow : wrap (lo - 1) = hi := by decide

theorem reduceOnce (a b : Int) :
    wrap (wrap a + wrap b) = wrap (a + b) := by
  unfold wrap lo
  omega

theorem inRange (t : Tree) (h : valid t) (n : Int) (ok : (eval t).1 = .ok n) :
    fits n := by
  cases t with
  | leaf x =>
    simp [eval] at ok
    subst n
    exact h
  | invalid x => simp [eval] at ok
  | fork a b =>
    simp only [eval] at ok
    generalize eval a = x at ok
    generalize eval b = y at ok
    obtain ⟨u,xs⟩ := x
    obtain ⟨v,ys⟩ := y
    cases u <;> cases v <;> simp at ok
    subst n
    exact bounded _

def classify (n : Int) : String :=
  if n < 0 then "negative" else if n = 0 then "zero" else "positive"

end ML50.ExtendedIR.CamlLight
