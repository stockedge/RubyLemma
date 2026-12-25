import ML50.ExtendedIR

namespace ML50.ExtendedIR.Matlab

abbrev Scalar := Option Int

structure Matrix where
  a11 : Scalar
  a21 : Scalar
  a12 : Scalar
  a22 : Scalar
  deriving DecidableEq, Repr

def add (x y : Scalar) : Scalar := do return (← x) + (← y)
def mul (x y : Scalar) : Scalar := do return (← x) * (← y)
def dot (a b x y : Scalar) := add (mul a x) (mul b y)

def product (a b : Matrix) : Matrix :=
  ⟨dot a.a11 a.a12 b.a11 b.a21, dot a.a21 a.a22 b.a11 b.a21,
   dot a.a11 a.a12 b.a12 b.a22, dot a.a21 a.a22 b.a12 b.a22⟩

def elementwise (a b : Matrix) : Matrix :=
  ⟨mul a.a11 b.a11, mul a.a21 b.a21, mul a.a12 b.a12, mul a.a22 b.a22⟩

def columnOrder (a : Matrix) := [a.a11, a.a21, a.a12, a.a22]

def atIndex (a : Matrix) (k : Int) : Option Scalar :=
  if k < 1 then none else (columnOrder a)[(k-1).toNat]?

def total (a : Matrix) := add (add a.a11 a.a21) (add a.a12 a.a22)

def aggregate (a b : Matrix) (k : Int) : Option (List Scalar) := do
  let c := product a b
  let d := elementwise a b
  return [← atIndex c k, ← atIndex d k, total c, total d]

theorem valid_index (a : Matrix) (k : Int) :
    (atIndex a k).isSome = true ↔ 1 ≤ k ∧ k ≤ 4 := by
  unfold atIndex
  split <;> simp [columnOrder] <;> omega

theorem column_major (a : Matrix) :
    atIndex a 1 = some a.a11 ∧ atIndex a 2 = some a.a21 ∧
    atIndex a 3 = some a.a12 ∧ atIndex a 4 = some a.a22 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem nan_dot (a b c : Scalar) :
    dot none a b c = none ∧ dot a none b c = none ∧
    dot a b none c = none ∧ dot a b c none = none := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem nan_total (a : Matrix) :
    total a = none ↔ a.a11 = none ∨ a.a21 = none ∨ a.a12 = none ∨ a.a22 = none := by
  obtain ⟨x,y,z,w⟩ := a
  cases x <;> cases y <;> cases z <;> cases w <;> simp [total, add]

theorem multiplication_entry (a b c d : Int) :
    dot (some a) (some b) (some c) (some d) = some (a*c + b*d) := rfl

theorem distinct_products :
    let m : Matrix := ⟨some 1, some 2, some 3, some 4⟩
    aggregate m m 2 = some [some 10, some 4, some 54, some 30] := by decide

theorem exact_product_range (x y : Int) (hx : x.natAbs ≤ 1000) (hy : y.natAbs ≤ 1000) :
    (x * y).natAbs ≤ 1000000 := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hx hy

theorem exact_sum_range (x y : Int) (hx : x.natAbs ≤ 1000000) (hy : y.natAbs ≤ 1000000) :
    (x + y).natAbs ≤ 2000000 := by omega

def emit (count : Nat) (_ : count = 4) : String :=
  "function result = aggregate(A, B, k)\n" ++
  "    if k < 1 || k > " ++ toString count ++ "\n" ++
  "        result = \"bounds\";\n" ++
  "        return\n" ++
  "    end\n" ++
  "    C = A * B;\n" ++
  "    D = A .* B;\n" ++
  "    result = compose('%.0f', [C(k), D(k), sum(C, \"all\"), sum(D, \"all\")]);\n" ++
  "end\n"

end ML50.ExtendedIR.Matlab
