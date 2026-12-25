import ML50.ExtendedIR

namespace ML50.ExtendedIR.Julia

def half : Int := 9223372036854775808
def modulus : Int := 18446744073709551616

def wrap (x : Int) : Int := (x + half) % modulus - half

inductive Delta where
  | i32 (n : Int)
  | i64 (n : Int)
  deriving DecidableEq, Repr

def valid64 (x : Int) : Bool := decide (-half ≤ x ∧ x < half)
def validDelta : Delta → Bool
  | .i32 n => decide (-2147483648 ≤ n ∧ n < 2147483648)
  | .i64 n => valid64 n

def adjust (d : Delta) (v : Option Int) : Option Int :=
  v.map fun x => match d with
    | .i32 n => wrap (x-n)
    | .i64 n => wrap (x+n)

def broadcast (d : Delta) (vs : List (Option Int)) := vs.map (adjust d)

def lookup (vs : List (Option Int)) (i : Int) : Option (Option Int) :=
  if i < 1 then none else vs[(i-1).toNat]?

theorem wrap_range (x : Int) : -half ≤ wrap x ∧ wrap x < half := by
  unfold wrap modulus half
  omega

theorem wrap_preserves (x : Int) (lo : -half ≤ x) (hi : x < half) : wrap x = x := by
  unfold wrap modulus half at *
  omega

theorem wrap_edges :
    adjust (.i64 1) (some (half-1)) = some (-half) ∧
    adjust (.i32 1) (some (-half)) = some (half-1) := by decide

theorem missing_propagates (d : Delta) : adjust d none = none := rfl

theorem dispatch_distinct :
    adjust (.i32 3) (some 10) = some 7 ∧ adjust (.i64 3) (some 10) = some 13 := by decide

theorem broadcast_length (d : Delta) (vs : List (Option Int)) :
    (broadcast d vs).length = vs.length := by simp [broadcast]

theorem one_based (vs : List (Option Int)) (i : Int) :
    (lookup vs i).isSome = true ↔ 1 ≤ i ∧ i ≤ vs.length := by
  unfold lookup
  split <;> simp <;> omega

theorem lookup_broadcast (d : Delta) (vs : List (Option Int)) (i : Int) :
    lookup (broadcast d vs) i = (lookup vs i).map (adjust d) := by
  simp [lookup, broadcast]
  split <;> simp

def emit (narrow : Nat) (_ : narrow = 32) : String :=
  "module TypedAmounts\n" ++
  "\n" ++
  "adjust(::Missing, delta::Union{Int32,Int64}) = missing\n" ++
  "adjust(value::Int64, delta::Int" ++ toString narrow ++ ") = value - Int64(delta)\n" ++
  "adjust(value::Int64, delta::Int64) = value + delta\n" ++
  "\n" ++
  "function quote_at(values::Vector{Union{Missing,Int64}}, delta::Union{Int32,Int64}, index::Int)\n" ++
  "    adjusted = broadcast(adjust, values, delta)\n" ++
  "    return adjusted, adjusted[index]\n" ++
  "end\n" ++
  "\n" ++
  "end\n"

end ML50.ExtendedIR.Julia
