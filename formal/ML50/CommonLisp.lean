import ML50.ExtendedIR

namespace ML50.ExtendedIR.CommonLisp

inductive Role where
  | nil | zero | member
  deriving DecidableEq, Repr

def truth : Role → Bool
  | .nil => false
  | _ => true

abbrev Amount := Option Int
abbrev Values := Bool × Int

def walk (role : Role) (bound : Int) : List Amount → Int → Values
  | [], acc => (truth role && decide (bound ≤ acc), acc)
  | x :: xs, acc => walk role bound xs (acc + x.getD 0)

def sum : List Amount → Int
  | [] => 0
  | x :: xs => x.getD 0 + sum xs

theorem recursive (r : Role) (b : Int) (xs : List Amount) (acc : Int) :
    walk r b xs acc = (truth r && decide (b ≤ acc + sum xs), acc + sum xs) := by
  induction xs generalizing acc with
  | nil => simp [walk,sum]
  | cons x xs ih => simp only [walk, ih, sum, Int.add_assoc] <;> rfl

def authorize (r : Role) (outer : Int) (xs : List Amount) : Values :=
  let closure := walk r outer
  let inner : Int := -1
  closure xs (inner + 1)

theorem result (r : Role) (b : Int) (xs : List Amount) :
    authorize r b xs = (truth r && decide (b ≤ sum xs), sum xs) := by
  simp [authorize, recursive]

theorem nilDenied (b : Int) (xs : List Amount) :
    (authorize .nil b xs).1 = false := by simp [result,truth]

theorem zeroTruthy (b : Int) (xs : List Amount) :
    (authorize .zero b xs).1 = true ↔ b ≤ sum xs := by simp [result,truth]

theorem lexical :
    authorize .member 10 [some 1] ≠ authorize .member (-1) [some 1] := by decide

theorem huge :
    authorize .member 10 [some (2^100), none, some 1] = (true,2^100+1) := by decide

def emit (n : Nat) : String := String.intercalate "\n" [
  "(defun authorize (role amounts)",
  "  (let ((limit " ++ toString n ++ "))",
  "    (labels ((walk (xs total)",
  "               (if (null xs)",
  "                   (values (and role (>= total limit)) total)",
  "                   (walk (cdr xs) (+ total (or (car xs) 0))))))",
  "      (let ((seed -1))",
  "        (walk amounts (1+ seed))))))"]

end ML50.ExtendedIR.CommonLisp
