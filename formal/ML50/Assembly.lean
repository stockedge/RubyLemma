import ML50.ExtendedIR

namespace ML50.ExtendedIR.Assembly

abbrev Byte := BitVec 8

structure Plan where
  low : Byte
  high : Byte
  deriving DecidableEq

def checked : Plan := ⟨224, 100⟩

def signed (a : Byte) : Int :=
  if a.toNat < 128 then a.toNat else (a.toNat : Int) - 256

def sign (a : Byte) : Bool := decide (a.toNat ≥ 128)
def carry (a b : Byte) : Bool := decide ((a + b).toNat < a.toNat)
def auxiliary (a b : Byte) : Bool := decide ((a + b).toNat % 16 < a.toNat % 16)
def parity (r : Byte) : Bool :=
  (List.range 8).foldl (fun even i => even != r.getLsbD i) true

theorem auxiliary_spec (a b : Byte) :
    auxiliary a b = true ↔ a.toNat % 16 + b.toNat % 16 ≥ 16 := by
  simp [auxiliary]
  omega

theorem parity_spec (r : Byte) :
    parity r = true ↔ ((List.range 8).filter r.getLsbD).length % 2 = 0 := by
  suffices ∀ x : BitVec 8,
      parity x = true ↔ ((List.range 8).filter x.getLsbD).length % 2 = 0 from this r
  decide +kernel

def overflow (a b : Byte) : Bool :=
  sign a == sign b && sign (a + b) != sign a

-- JL tests SF != OF after CMP. JA tests !CF && !ZF.
def jl (x y : Byte) : Bool :=
  let sf := sign (x - y)
  let ofl := sign x != sign y && sf != sign x
  sf != ofl

def ja (x y : Byte) : Bool :=
  !(decide (x.toNat < y.toNat)) && (x - y != 0)

def branch (p : Plan) (r : Byte) : Nat :=
  if jl r p.low then 1 else if ja r p.high then 2 else 0

def step (p : Plan) (a b : Byte) : Nat × List Byte :=
  let r := a + b
  let status := branch p r
  (status, [if status == 0 then r else a, b, (carry a b).toNat, (overflow a b).toNat,
    (r == 0).toNat, (sign r).toNat])

def run (p : Plan) (mem : List Byte) : Option (Nat × List Byte) :=
  match mem with
  | [a,b,_,_,_,_] => some (step p a b)
  | _ => none

theorem wrapping (a b : Byte) : (a + b).toNat = (a.toNat + b.toNat) % 256 := by
  rfl

theorem carry_spec (a b : Byte) : carry a b = true ↔ a.toNat + b.toNat ≥ 256 := by
  have ha := a.isLt
  have hb := b.isLt
  simp [carry]
  omega

theorem overflow_spec (a b : Byte) : overflow a b = true ↔
    signed a + signed b < -128 ∨ signed a + signed b > 127 := by
  have ha := a.isLt
  have hb := b.isLt
  simp [overflow, sign, signed]
  split <;> split <;> omega

theorem jl_spec (x y : Byte) : jl x y = true ↔ signed x < signed y := by
  have hx := x.isLt
  have hy := y.isLt
  by_cases a : x.toNat ≥ 128 <;> by_cases b : y.toNat ≥ 128 <;>
    by_cases c : (x - y).toNat ≥ 128 <;> simp [jl, sign, a, b, signed] <;>
    simp [BitVec.toNat_sub] at c <;> omega

theorem ja_spec (x y : Byte) : ja x y = true ↔ x.toNat > y.toNat := by
  simp [ja, ← BitVec.toNat_inj]
  omega

theorem range_spec (r : Byte) : branch checked r =
    (if signed r < -32 then 1 else if r.toNat > 100 then 2 else 0) := by
  simp [branch, jl_spec, ja_spec, checked, signed]

theorem write_policy (p : Plan) (a b : Byte) :
    (step p a b).2.take 2 = [if (step p a b).1 = 0 then a + b else a, b] := by
  simp [step]

theorem memory_guard (p : Plan) (m : List Byte) :
    (run p m).isSome = true ↔ m.length = 6 := by
  cases m with
  | nil => simp [run]
  | cons a l =>
    cases l with
    | nil => simp [run]
    | cons b l =>
      cases l with
      | nil => simp [run]
      | cons c l =>
        cases l with
        | nil => simp [run]
        | cons d l =>
          cases l with
          | nil => simp [run]
          | cons e l =>
            cases l with
            | nil => simp [run]
            | cons f l => cases l <;> simp [run]

def emit (p : Plan) (_ : p = checked) : String :=
  ".intel_syntax noprefix\n" ++
  ".text\n" ++
  ".globl range_step\n" ++
  ".type range_step, @function\n" ++
  "range_step:\n" ++
  "    movzx eax, BYTE PTR [rdi]\n" ++
  "    add al, BYTE PTR [rdi+1]\n" ++
  "    setb BYTE PTR [rdi+2]\n" ++
  "    seto BYTE PTR [rdi+3]\n" ++
  "    sete BYTE PTR [rdi+4]\n" ++
  "    sets BYTE PTR [rdi+5]\n" ++
  "    cmp al, " ++ toString (signed p.low) ++ "\n" ++
  "    jl .Lbelow\n" ++
  "    cmp al, " ++ toString p.high.toNat ++ "\n" ++
  "    ja .Labove\n" ++
  "    mov BYTE PTR [rdi], al\n" ++
  "    xor eax, eax\n" ++
  "    ret\n" ++
  ".Lbelow:\n" ++
  "    mov eax, 1\n" ++
  "    ret\n" ++
  ".Labove:\n" ++
  "    mov eax, 2\n" ++
  "    ret\n" ++
  ".size range_step, .-range_step\n" ++
  ".section .note.GNU-stack,\"\",@progbits\n"

end ML50.ExtendedIR.Assembly
