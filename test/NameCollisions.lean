import Examples.Payroll

namespace Examples.Payroll

def calculatePaySlip__local_1 (a b c d : Nat) : Nat :=
  a + b + c + d

end Examples.Payroll

namespace NameCollisions

axiom assumedTruth : True

theorem assumedTheorem : True := assumedTruth
theorem provedTheorem : True := True.intro

structure Pair where
  fooBar : Nat
  foo_bar : Nat

inductive Entry where
  | pair (fooBar foo_bar : Nat)

def pairDifference (pair : Pair) : Nat :=
  pair.foo_bar - pair.fooBar

def entryDifference (entry : Entry) : Nat :=
  match entry with
  | .pair a b => b - a

end NameCollisions
