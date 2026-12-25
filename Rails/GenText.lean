import Rails.GenBranch

namespace GenText

structure Metrics where
  chars : Nat
  bytes : Nat

def measure (s : String) : Metrics := ⟨s.length, s.utf8ByteSize⟩

def assemble (input : Metrics) : List (Option Metrics) -> Metrics
  | [] => { chars := 0, bytes := 0 }
  | item :: rest =>
    let a := item.getD input
    let b := assemble input rest
    { chars := a.chars + b.chars, bytes := a.bytes + b.bytes }

def joinParts (input : String) : List (Option String) -> String
  | [] => ""
  | item :: rest => item.getD input ++ joinParts input rest

theorem measure_join (s : String) (parts : List (Option String)) :
    measure (joinParts s parts) = assemble (measure s) (parts.map (Option.map measure)) := by
  induction parts with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.map, assemble, <- ih]
    cases item <;> simp [joinParts, measure]

inductive Field where

  | length | size | bytes

inductive Source where
  | build (parts : List (Option Metrics)) (body : Source)
  | empty
  | compare (field : Field) (cmp : GenBranch.Cmp) (limit : Int)

inductive Op where
  | build (parts : List (Option Metrics))
  | readText | length | size | bytes | empty | push (n : Int) | test (cmp : GenBranch.Cmp)

def denote (m : Metrics) : Source → Bool
  | .build parts body => denote (assemble m parts) body
  | .empty => decide (m.chars = 0)
  | .compare f cmp n =>
    let k := match f with
      | .length | .size => m.chars
      | .bytes => m.bytes
    GenBranch.test cmp k n

def lower : Source → List Op
  | .build parts body => .build parts :: lower body
  | .empty => [.readText, .empty]
  | .compare f cmp n =>
    let op := match f with
      | .length => Op.length
      | .size => Op.size
      | .bytes => Op.bytes
    [.readText, op, .push n, .test cmp]

def run (m : Metrics) : List Op → Option Bool
  | .build parts :: rest => run (assemble m parts) rest
  | [.readText, .empty] => some (decide (m.chars = 0))
  | [.readText, .length, .push n, .test cmp]
  | [.readText, .size, .push n, .test cmp] => some (GenBranch.test cmp m.chars n)
  | [.readText, .bytes, .push n, .test cmp] => some (GenBranch.test cmp m.bytes n)
  | _ => none

theorem preserves (m : Metrics) (p : Source) : run m (lower p) = some (denote m p) := by
  induction p generalizing m with
  | build parts body ih => exact ih (assemble m parts)
  | empty => rfl
  | compare f cmp n => cases f <;> rfl

theorem string_preserves (s : String) (p : Source) :
    run (measure s) (lower p) = some (denote (measure s) p) := preserves _ _

-- Array cardinality has no UTF-8 interpretation. Reject byte queries and
-- string builders even if their observed outputs happen to coincide.
def cardinality (n : Nat) : Source -> Option Bool
  | .empty => some (decide (n = 0))
  | .compare .length cmp k | .compare .size cmp k => some (GenBranch.test cmp n k)
  | _ => none

def arrayField : Source -> Bool
  | .empty | .compare .length _ _ | .compare .size _ _ => true
  | _ => false

theorem array_preserves {A : Type} (xs : List A) (p : Source) (h : arrayField p = true) :
    run (Metrics.mk xs.length 0) (lower p) = cardinality xs.length p := by
  cases p with
  | empty => rfl
  | compare f cmp k => cases f <;> first | rfl | contradiction
  | build parts body => contradiction

/-- Value semantics only. Literal freezing and deduplication do not
    expose object identity to a comparison of UTF-8 bytes. -/
inductive LiteralKind where
  | plain | freeze | dedup

structure ValueTest where
  literal : List UInt8
  kind : LiteralKind
  reversed : Bool
  negate : Bool

inductive ValueOp where
  | input
  | literal (kind : LiteralKind) (bytes : List UInt8)
  | compare (negate : Bool)

def valueDenote (s : String) (t : ValueTest) : Bool :=
  (s.toUTF8.data.toList == t.literal) != t.negate

def valueOnEquality (same : Bool) (t : ValueTest) : Bool := same != t.negate

theorem value_observation (s : String) (t : ValueTest) :
    valueOnEquality (s.toUTF8.data.toList == t.literal) t = valueDenote s t := rfl

def valueLower (t : ValueTest) : List ValueOp :=
  let lit := ValueOp.literal t.kind t.literal
  if t.reversed then [lit, .input, .compare t.negate]
  else [.input, lit, .compare t.negate]

def valueRun (s : String) : List ValueOp → List (List UInt8) → Option Bool
  | .input :: rest, st => valueRun s rest (s.toUTF8.data.toList :: st)
  | .literal _ bytes :: rest, st => valueRun s rest (bytes :: st)
  | [.compare neg], b :: a :: [] => some ((a == b) != neg)
  | _, _ => none

theorem value_preserves (s : String) (t : ValueTest) :
    valueRun s (valueLower t) [] = some (valueDenote s t) := by
  cases h : t.reversed <;> simp [valueLower, h, valueRun, valueDenote]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, eq_comm]

end GenText
