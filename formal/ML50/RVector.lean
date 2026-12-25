import ML50.ExtendedIR

namespace ML50.ExtendedIR.RVector

abbrev Cell := Option Int
inductive RealKind where | finite | na | nan deriving DecidableEq, Inhabited
inductive Field where | total | missing | atIndex | absent | nans deriving DecidableEq

def checked : List Field := [.total, .missing, .atIndex, .absent, .nans]

def add : Cell → Cell → Cell × Bool
  | some a, some b =>
    if -2147483647 ≤ a+b ∧ a+b ≤ 2147483647 then (some (a+b), false)
    else (none, true)
  | _, _ => (none, false)

theorem overflow_iff (a b : Int) :
    (add (some a) (some b)).2 = true ↔ a+b < -2147483647 ∨ 2147483647 < a+b := by
  simp only [add]
  split <;> simp <;> omega

theorem add_value (a b n : Int) :
    (add (some a) (some b)).1 = some n ↔
      n = a+b ∧ -2147483647 ≤ n ∧ n ≤ 2147483647 := by
  simp only [add]
  split <;> simp <;> omega

theorem propagate_na (a : Cell) : add none a = (none, false) ∧ add a none = (none, false) := by
  cases a <;> simp [add]

def cycleCell (v : List Cell) (i : Nat) : Cell := v[i % v.length]?.join

theorem recycle_period (v : List Cell) (i : Nat) :
    cycleCell v (i + v.length) = cycleCell v i := by simp [cycleCell]

def pairs (x y : List Cell) : List (Cell × Bool) :=
  if x.isEmpty || y.isEmpty then []
  else (List.range (max x.length y.length)).map fun i => add (cycleCell x i) (cycleCell y i)

theorem recycle_size (x y : List Cell) (hx : x ≠ []) (hy : y ≠ []) :
    (pairs x y).length = max x.length y.length := by simp [pairs, hx, hy]

def partialCycle (m n : Nat) : Bool :=
  min m n != 0 && max m n % min m n != 0

theorem warns_iff (m n : Nat) : partialCycle m n = true ↔
    0 < min m n ∧ ¬ min m n ∣ max m n := by
  simp [partialCycle, Nat.dvd_iff_mod_eq_zero, Nat.pos_iff_ne_zero]

def lookup (v : List Cell) (k : Nat) : Cell := v[k-1]?.join

theorem one_based (v : List Cell) (i : Nat) : lookup v (i+1) = v[i]?.join := by
  simp [lookup]

theorem beyond_end (v : List Cell) (k : Nat) (h : v.length < k) :
    lookup v k = none := by
  simp [lookup, List.getElem?_eq_none (show v.length ≤ k-1 by omega)]

def missingReal (x : RealKind) : Bool := x != .finite
theorem missing_iff (x : RealKind) : missingReal x = true ↔ x = .na ∨ x = .nan := by
  cases x <;> decide

def total (v : List Cell) : Int := (v.filterMap id).sum

theorem sum_step (a : Cell) (v : List Cell) :
    total (a :: v) = a.getD 0 + total v := by cases a <;> simp [total]

def observe (plan : List Field) (x y : List Cell) (k : Nat) (z : List RealKind) : List Cell :=
  let ps := pairs x y
  let v := ps.map Prod.fst
  let outputs := plan.map fun field => match field with
    | .total => some (total v)
    | .missing => some (Int.ofNat (v.countP Option.isNone))
    | .atIndex => lookup v k
    | .absent => some (Int.ofNat (z.countP missingReal))
    | .nans => some (Int.ofNat (z.countP (· == RealKind.nan)))
  outputs ++ [some (Int.ofNat (partialCycle x.length y.length).toNat), some (Int.ofNat (ps.any Prod.snd).toNat)]

def fieldSource : Field → String
  | .total => "sum(w, na.rm=TRUE)"
  | .missing => "sum(is.na(w))"
  | .atIndex => "w[k]"
  | .absent => "sum(is.na(z))"
  | .nans => "sum(is.nan(z))"

def emit (plan : List Field) (_ : plan = checked) : String :=
  "function(x,y,k,z) { stopifnot(is.integer(x),is.integer(y),is.integer(k),length(k)==1L,!is.na(k),k>0L,is.double(z),length(x)<=8L,length(y)<=8L,length(z)<=8L); w <- x+y; list(" ++
  String.intercalate "," (plan.map fieldSource) ++ ") }"

end ML50.ExtendedIR.RVector
