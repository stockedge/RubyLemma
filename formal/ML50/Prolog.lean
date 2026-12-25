import ML50.ExtendedIR

namespace ML50.ExtendedIR.Prolog

inductive Atom where
  | ann | ben | cy | dan | doc | log | own | group | audit | team | unknown
  deriving DecidableEq, Repr

open Atom

abbrev Answer := Atom × Atom × Atom
abbrev Query := Option Atom × Option Atom × Option Atom

def people := [ann, ben, cy, dan]
def owners := [(ann,ann),(ann,doc),(ben,doc)]
def memberships := [(ann,team),(ben,team),(cy,team),(cy,audit),(dan,audit)]
def grants := [(team,doc),(team,log),(audit,log),(audit,cy)]
def deny := [(ben,doc),(cy,cy)]

def unify (arg : Option Atom) (v : Atom) : Bool :=
  match arg with
  | none => true
  | some a => a == v

def candidates (u : Atom) : List Answer :=
  (owners.filterMap fun (p,r) => if u == p then some (p,r,own) else none) ++
  memberships.flatMap fun (p,g) =>
    if u == p then grants.filterMap fun (h,r) =>
      if g == h then some (p,r,group) else none
    else []

def matchesQuery (q : Query) (a : Answer) : Bool :=
  unify q.1 a.1 && unify q.2.1 a.2.1 && unify q.2.2 a.2.2

def permit (q : Query) : List Answer :=
  (people.flatMap candidates).filter fun a =>
    matchesQuery q a && !deny.contains (a.1,a.2.1)

def cut (q : Query) := (permit q).take 1

theorem sound (q : Query) (a : Answer) (h : a ∈ permit q) :
    matchesQuery q a = true ∧ (a.1,a.2.1) ∉ deny := by
  simpa using (List.mem_filter.mp h).2

theorem complete (q : Query) (a : Answer)
    (h : a ∈ people.flatMap candidates) (m : matchesQuery q a = true)
    (d : (a.1,a.2.1) ∉ deny) : a ∈ permit q := by
  exact List.mem_filter.mpr ⟨h, by simp [m,d]⟩

theorem firstOnly (q : Query) : cut q = (permit q).head?.toList := by
  unfold cut
  cases permit q <;> rfl

theorem duplicate :
    permit (some cy,some log,none) = [(cy,log,group),(cy,log,group)] := by decide

theorem deniedBoth : permit (some ben,some doc,none) = [] := by decide

theorem cutAfterBinding :
    cut (some ben,none,none) = [(ben,log,group)] := by decide

def atomName : Atom → String
  | .ann => "ann"
  | .ben => "ben"
  | .cy => "cy"
  | .dan => "dan"
  | .doc => "doc"
  | .log => "log"
  | .own => "own"
  | .group => "group"
  | .audit => "audit"
  | .team => "team"
  | .unknown => "unknown"

def binaryFacts (name : String) (xs : List (Atom × Atom)) : List String :=
  xs.map fun (a,b) => name ++ "(" ++ atomName a ++ "," ++ atomName b ++ ")."

def emit : String := String.intercalate "\n" (
  (people.map fun p => "person(" ++ atomName p ++ ").") ++
  binaryFacts "owner" owners ++ binaryFacts "member_of" memberships ++
  binaryFacts "grant" grants ++ binaryFacts "denied" deny ++
  ["candidate(U,R,own) :- owner(U,R).",
   "candidate(U,R,group) :- member_of(U,G), grant(G,R).",
   "permit(U,R,P) :- person(U), candidate(U,R,P), \\+ denied(U,R).",
   "first(U,R,P) :- permit(U,R,P), !."])

end ML50.ExtendedIR.Prolog
