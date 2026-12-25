import ML50.ExtendedIR

namespace ML50.ExtendedIR.Fortran

structure Plan where
  rows : Nat
  cols : Nat
  divisor : Int
  limit : Int
  deriving DecidableEq

def checked : Plan := ⟨2,3,6,10⟩

def offset (p : Plan) (i j : Nat) := (j-1)*p.rows + (i-1)

theorem offset_bound (i j : Nat) (hi : 1 ≤ i ∧ i ≤ 2) (hj : 1 ≤ j ∧ j ≤ 3) :
    offset checked i j < 6 := by
  simp [offset, checked]
  omega

theorem distinct_cells (i j k l : Nat) (hi : 1 ≤ i ∧ i ≤ 2) (hj : 1 ≤ j ∧ j ≤ 3)
    (hk : 1 ≤ k ∧ k ≤ 2) (hl : 1 ≤ l ∧ l ≤ 3) :
    offset checked i j = offset checked k l ↔ i = k ∧ j = l := by
  simp [offset, checked]
  omega

theorem column_step (i j : Nat) (h : 1 ≤ j) :
    offset checked i (j+1) = offset checked i j + 2 := by
  simp [offset, checked]
  omega

def int32 (x : Int) : Prop := -2147483648 ≤ x ∧ x ≤ 2147483647

theorem widening (a b c d e f : Int) (ha : int32 a) (hb : int32 b) (hc : int32 c)
    (hd : int32 d) (he : int32 e) (hf : int32 f) :
    let s := [a,b,c,d,e,f].sum
    (-12884901888 ≤ s ∧ s ≤ 12884901882) := by
  simp [int32] at *
  omega

theorem truncating_division (n : Int) :
    6 * n.tdiv 6 + n.tmod 6 = n := Int.mul_tdiv_add_tmod n 6

def accepted (p : Plan) (total : Int) : Bool := decide
  (-p.limit * p.divisor ≤ total ∧ total ≤ p.limit * p.divisor)

theorem inclusive_limits (n : Int) :
    accepted checked n = true ↔ -60 ≤ n ∧ n ≤ 60 := by
  unfold accepted
  rw [decide_eq_true_eq]
  rfl

def signedBits (n half : Nat) : Int :=
  if n < half then Int.ofNat n else Int.ofNat n - 2 * Int.ofNat half

def observe (p : Plan) (xs : List Int) (i j : Nat) : List Int :=
  let cell := fun r => xs[offset p r j]?.getD 0
  let n := xs.sum
  let s := Float32.ofInt n / Float32.ofInt p.divisor
  let d := Float.ofInt n / Float.ofInt p.divisor
  [n, cell i, cell 1 + cell 2, n.tdiv p.divisor,
   signedBits s.toBits.toNat 2147483648, signedBits d.toBits.toNat 9223372036854775808,
   Int.ofNat (accepted p n).toNat]

def emit (p : Plan) (_ : p = checked) : String :=
  let div := toString p.divisor
  "pure logical function valid(x)\n integer(int64),intent(in)::x(8)\n" ++
  " valid=all(x(1:6)>=-2147483648_int64).and.all(x(1:6)<=2147483647_int64) &\n" ++
  " .and.x(7)>=1.and.x(7)<=" ++ toString p.rows ++ ".and.x(8)>=1.and.x(8)<=" ++ toString p.cols ++ "\nend function\n" ++
  "pure subroutine aggregate(a,i,j,t,v,c,q,s,d,ok)\n implicit none\n" ++
  " integer(int32),intent(in)::a(2,3),i,j\n integer(int64),intent(out)::t,v,c,q\n" ++
  " real(real32),intent(out)::s\n real(real64),intent(out)::d\n logical,intent(out)::ok\n" ++
  " integer(int64)::wide(6)\n wide=reshape(int(a,int64),[6])\n t=sum(wide)\n" ++
  " v=wide(2*(j-1)+i)\n c=wide(2*j-1)+wide(2*j)\n q=t/" ++ div ++ "_int64\n" ++
  " s=real(t,real32)/" ++ div ++ ".0_real32\n d=real(t,real64)/" ++ div ++ ".0_real64\n" ++
  " ok=abs(t)<=" ++ toString (p.limit*p.divisor) ++ "_int64\nend subroutine\n"

end ML50.ExtendedIR.Fortran
