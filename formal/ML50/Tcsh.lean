import ML50.ExtendedIR

namespace ML50.ExtendedIR.Tcsh

inductive Name where
  | base | space | hidden | literalStar | note | extra | absent
  deriving DecidableEq, Repr

def render : Name → String
  | .base => "base.txt"
  | .space => "two words.txt"
  | .hidden => ".private.txt"
  | .literalStar => "*.txt"
  | .note => "note.bin"
  | .extra => "extra.txt"
  | .absent => "absent.txt"

def glob : Name → Bool
  | .base | .space | .literalStar | .extra => true
  | _ => false

def names (space star extra : Bool) : List Name :=
  [.base, .hidden, .note] ++ (if space then [.space] else []) ++
    (if star then [.literalStar] else []) ++ (if extra then [.extra] else [])

structure Observation where
  target : Name
  count : Nat
  status : Nat
  score : Int
  exitCode : Nat
  deriving DecidableEq, Repr

def run (files : List Name) (target : Name) (n bound : Int) : Observation :=
  let hits := (files.filter glob).length
  let rc : Nat := if files.contains target then 0 else 1
  let score := n * 3 + hits
  let code := if rc != 0 then 4 else if score ≥ bound then 0 else 2
  ⟨target,hits,rc,score,code⟩

theorem authorized (files : List Name) (target : Name) (n bound : Int) :
    (run files target n bound).exitCode = 0 ↔
      target ∈ files ∧ bound ≤ 3*n + (files.filter glob).length := by
  by_cases h : target ∈ files <;> simp [run,h,Int.mul_comm]

theorem globCount (a b c : Bool) :
    ((names a b c).filter glob).length = 1 + a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem quoted (a b c : Bool) (n t : Int) :
    (run (names a b c) .literalStar n t).status = if b then 0 else 1 := by
  cases a <;> cases b <;> cases c <;> rfl

theorem scoreRange (a b c : Bool) (n t : Int)
    (h : -100000 ≤ n ∧ n ≤ 100000) (target : Name) :
    let score := (run (names a b c) target n t).score;
    -2147483648 ≤ score ∧ score ≤ 2147483647 := by
  simp only [run,globCount]
  cases a <;> cases b <;> cases c <;> simp <;> omega

def emit (t : Nat) : String := String.intercalate "\n" [
  "set target = \"$argv[1]\"",
  "set hits = ( *.txt )",
  "/usr/bin/test -f \"$target\"",
  "set rc = $status",
  "@ score = ( $argv[2] * 3 ) + $#hits",
  "echo \"$target\" \"$#hits\" \"$rc\" \"$score\"",
  "if ( $rc != 0 ) then",
  "    exit 4",
  "endif",
  "if ( " ++ toString t ++ " <= $score ) then",
  "    exit 0",
  "endif",
  "exit 2"]

end ML50.ExtendedIR.Tcsh
