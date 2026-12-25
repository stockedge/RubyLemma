namespace Examples.Shadowing

/-- Regression: generated temporaries must never collide with user binders such as `x_2`. -/
def shadow (x x_2 : Nat) : Nat :=
  let x := x + 1
  let y := x_2 * 2
  let x := x * y
  x + x_2

end Examples.Shadowing
