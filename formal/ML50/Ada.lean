import ML50.ExtendedIR

namespace ML50.ExtendedIR.Ada

structure Plan where
  lo : Int
  hi : Int
  modulus : Int
  threshold : Int
  increment : Int
  deriving DecidableEq

def checked : Plan := ⟨0, 1000, 256, 0, 1⟩

inductive Result where
  | constraintError
  | assertionError
  | decision (allowed : Bool) (ticket : Int)
  deriving DecidableEq, Repr

def valid (p : Plan) (a b c : Int) : Prop :=
  p.lo ≤ a ∧ a ≤ p.hi ∧ p.lo ≤ b ∧ b ≤ p.hi ∧ 0 ≤ c ∧ c < p.modulus

instance (p : Plan) (a b c : Int) : Decidable (valid p a b c) := by
  unfold valid
  infer_instance

def post (a b id : Int) (answer : Bool) : Result :=
  if answer == decide (a ≤ b ∧ id ≠ 0) then .decision answer id else .assertionError

def approve (p : Plan) (a b c : Int) : Result :=
  if valid p a b c then
    let id := (c + p.increment) % p.modulus
    if b > p.threshold then post a b id (decide (a ≤ b) && id != 0) else .assertionError
  else .constraintError

theorem post_preserved (a b id : Int) :
    post a b id (decide (a ≤ b) && id != 0) =
      .decision (decide (a ≤ b ∧ id ≠ 0)) id := by
  by_cases h : id = 0 <;> simp [post, h]

theorem wrong_answer_rejected (a b id : Int) :
    post a b id (!decide (a ≤ b ∧ id ≠ 0)) = .assertionError := by
  unfold post
  cases decide (a ≤ b ∧ id ≠ 0) <;> rfl

theorem subtype_failure (a b c : Int) :
    approve checked a b c = .constraintError ↔ ¬ valid checked a b c := by
  simp [approve, post_preserved]
  split <;> simp_all

theorem precondition_failure (a b c : Int) :
    approve checked a b c = .assertionError ↔ valid checked a b c ∧ b = 0 := by
  by_cases h : valid checked a b c
  · have hb : b ≥ 0 := h.2.2.1
    have ht : checked.threshold = 0 := rfl
    simp [approve, h, post_preserved, ht]
    omega
  · simp [approve, h]

theorem next_ticket (c : Int) (lo : 0 ≤ c) (hi : c < 256) :
    (c + 1) % 256 = if c = 255 then 0 else c + 1 := by
  split <;> omega

theorem decision_spec (a b c : Int) (h : valid checked a b c) (hb : 0 < b) :
    approve checked a b c =
      .decision (decide (a ≤ b ∧ c ≠ 255)) (if c = 255 then 0 else c + 1) := by
  have hc : 0 ≤ c := h.2.2.2.2.1
  have hm : c < 256 := h.2.2.2.2.2
  have ht : b > checked.threshold := hb
  simp only [approve, h, ht, ↓reduceIte, post_preserved]
  change Result.decision (decide (a ≤ b ∧ (c + 1) % 256 ≠ 0)) ((c + 1) % 256) = _
  rw [next_ticket c hc hm]
  split <;> simp_all <;> omega

theorem reverse_predicate (a b id : Int) :
    (id != 0 && decide (a ≤ b)) = (decide (a ≤ b) && id != 0) := by
  exact Bool.and_comm _ _

def emit (p : Plan) (_ : p = checked) : String :=
  "with Ada.Assertions;\n" ++
  "with Ada.Text_IO; use Ada.Text_IO;\n" ++
  "with Ada.Integer_Text_IO;\n" ++
  "\n" ++
  "procedure Approval is\n" ++
  "   subtype Amount is Integer range " ++ toString p.lo ++ " .. " ++ toString p.hi ++ ";\n" ++
  "   type Ticket is mod " ++ toString p.modulus ++ ";\n" ++
  "\n" ++
  "   function Approve (Requested, Limit : Amount; Id : Ticket) return Boolean\n" ++
  "     with Pre  => Limit > " ++ toString p.threshold ++ ",\n" ++
  "          Post => Approve'Result = (Requested <= Limit and then Id /= 0)\n" ++
  "   is\n" ++
  "   begin\n" ++
  "      return Id /= 0 and then Requested <= Limit;\n" ++
  "   end Approve;\n" ++
  "\n" ++
  "   A, B, C : Integer;\n" ++
  "begin\n" ++
  "   while not End_Of_File loop\n" ++
  "      Ada.Integer_Text_IO.Get (A);\n" ++
  "      Ada.Integer_Text_IO.Get (B);\n" ++
  "      Ada.Integer_Text_IO.Get (C);\n" ++
  "      Skip_Line;\n" ++
  "      begin\n" ++
  "         declare\n" ++
  "            Requested : constant Amount := Amount (A);\n" ++
  "            Limit     : constant Amount := Amount (B);\n" ++
  "            Next_Id   : constant Ticket := Ticket (C) + " ++ toString p.increment ++ ";\n" ++
  "            Allowed   : constant Boolean := Approve (Requested, Limit, Next_Id);\n" ++
  "         begin\n" ++
  "            Put_Line (Boolean'Image (Allowed) & Ticket'Image (Next_Id));\n" ++
  "         end;\n" ++
  "      exception\n" ++
  "         when Constraint_Error => Put_Line (\"Constraint_Error\");\n" ++
  "         when Ada.Assertions.Assertion_Error => Put_Line (\"Assertion_Error\");\n" ++
  "      end;\n" ++
  "   end loop;\n" ++
  "end Approval;\n"

end ML50.ExtendedIR.Ada
