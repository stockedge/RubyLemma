namespace Examples.ListAndOption

def sumList (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => x + sumList rest

def incrementAll (xs : List Nat) : List Nat :=
  xs.map (fun x => x + 1)

def filterPositive (xs : List Int) : List Int :=
  xs.filter (fun x => x > 0)

def optionAdd (x : Option Nat) (y : Nat) : Nat :=
  match x with
  | none => y
  | some v => v + y

def intDivModSum (a b : Int) : Int :=
  (a / b) + (a % b)

/-- `x / 0 = 0` and `x % 0 = x` for `Nat`: the Ruby runtime must reproduce these instead of raising `ZeroDivisionError`. -/
def natDivModSum (a b : Nat) : Nat :=
  a / b + a % b

def natShiftRight (a b : Nat) : Nat :=
  a >>> b

/-- `String.length` counts Unicode scalar values, `utf8ByteSize` counts bytes: they differ for non-ASCII text. -/
def stringLength (s : String) : Nat :=
  s.length

def stringByteSize (s : String) : Nat :=
  s.utf8ByteSize

def safeDivideOpt (a b : Nat) : Option Nat :=
  if b == 0 then none else some (a / b)

def greetUser (name : String) (isVip : Bool) : String :=
  if isVip && !name.isEmpty then "VIP:" ++ name else name

theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp [sumList, ih, Nat.add_assoc]

theorem incrementAll_length (xs : List Nat) :
    (incrementAll xs).length = xs.length := by
  simp [incrementAll]

theorem safeDivideOpt_zero (a : Nat) :
    safeDivideOpt a 0 = none := by
  rfl

end Examples.ListAndOption
