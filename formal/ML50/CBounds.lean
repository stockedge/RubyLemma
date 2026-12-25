import ML50.Memory

namespace ML50.CBounds

structure Plan where
  lower : Int
  upper : Int
  maximum : Int
  boundsError : Int
  overflowError : Int
  deriving DecidableEq

def checked : Plan := ⟨0, 4, 2147483647, 4294967296, 4294967297⟩

def run (p : Plan) (data : List Nat) (i : Int) (delta : Nat) (offset seed : Int) : Int :=
  if i < p.lower ∨ i ≥ p.upper then p.boundsError
  else
    let total := (data[i.toNat]?.getD 0 : Int) + delta
    if offset > p.maximum - total then p.overflowError
    else (seed + ((offset + total) % 4294967296)) % 4294967296

theorem bounds_first (data : List Nat) (i : Int) (delta : Nat) (offset seed : Int)
    (bad : i < 0 ∨ i ≥ 4) : run checked data i delta offset seed = 4294967296 := by
  simp [run, checked, bad]

theorem index_live (data : List Nat) (i : Int) (size : data.length = 4)
    (inside : ¬ (i < 0 ∨ i ≥ 4)) : i.toNat < data.length := by omega

theorem promoted_sum (a b : Nat) (ha : a ≤ 255) (hb : b ≤ 255) :
    (a : Int) + b ≤ 510 := by omega

theorem safe_add (offset : Int) (total : Nat)
    (lo : -2147483648 ≤ offset) (guard : offset ≤ 2147483647 - total) :
    -2147483648 ≤ offset + total ∧ offset + total ≤ 2147483647 := by omega

theorem lookup_correct (data : List Nat) (i : Int) (delta : Nat) (offset seed : Int)
    (size : data.length = 4) (inside : ¬ (i < 0 ∨ i ≥ 4)) :
    run checked data i delta offset seed =
      let sum := offset + (data[i.toNat]'(index_live data i size inside) : Int) + delta
      if sum > 2147483647 then 4294967297 else (seed + sum) % 4294967296 := by
  have valid := index_live data i size inside
  simp [run, checked, inside, List.getElem?_eq_getElem valid]
  split <;> split <;> omega

def emit (p : Plan) (_ : p = checked) : String :=
  "struct Packet { unsigned char bytes[4]; };\n" ++
  "unsigned long long lookup(struct Packet data, int i, unsigned char delta, int offset, unsigned seed) {\n" ++
  s!"    if (i < {p.lower} || i >= {p.upper}) return {p.boundsError}ULL;\n" ++
  "    int sum = data.bytes[i] + delta;\n" ++
  s!"    if (offset > {p.maximum} - sum) return {p.overflowError}ULL;\n" ++
  "    return seed + (unsigned)(offset + sum);\n}\n" ++
  "unsigned long long guarded(const long long *a, long long n, long long i, long long d, long long o, long long s) {\n" ++
  "    if (!a || n != 4 || i < -2147483648LL || i > 2147483647 || d < 0 || d > 255 ||\n" ++
  "        o < -2147483648LL || o > 2147483647 || s < 0 || s > 4294967295LL) return 4294967298ULL;\n" ++
  "    struct Packet p;\n" ++
  "    for (int k = 0; k < 4; ++k) {\n" ++
  "        if (a[k] < 0 || a[k] > 255) return 4294967298ULL;\n" ++
  "        p.bytes[k] = (unsigned char)a[k];\n    }\n" ++
  "    return lookup(p, (int)i, (unsigned char)d, (int)o, (unsigned)s);\n}\n"

end ML50.CBounds
