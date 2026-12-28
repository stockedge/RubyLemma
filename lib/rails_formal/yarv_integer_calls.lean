open Rails.CrubyYarvSemantics

-- Only used after the source bridge checks integer receivers.
def expandIntegerCall : ExpressionInsn → List ExpressionInsn
  | .send "opt_send_without_block" [("eql?",16,1)]
  | .send "opt_send_without_block" [("===",16,1)] =>
    [.send "opt_eq" [("==",16,1)]]
  | .send "opt_send_without_block" [("div",16,1)] =>
    [.send "opt_div" [("/",16,1)]]
  | .send "opt_send_without_block" [("modulo",16,1)] =>
    [.send "opt_mod" [("%",16,1)]]
  | .send "opt_send_without_block" [("zero?",16,0)] =>
    [.putobject (.int 0), .send "opt_eq" [("==",16,1)]]
  | .send "opt_send_without_block" [("negative?",16,0)] =>
    [.putobject (.int 0), .send "opt_lt" [("<",16,1)]]
  | .send "opt_send_without_block" [("positive?",16,0)] =>
    [.putobject (.int 0), .send "opt_gt" [(">",16,1)]]
  | .send "opt_send_without_block" [("even?",16,0)] =>
    [.putobject (.int 2), .send "opt_mod" [("%",16,1)],
     .putobject (.int 0), .send "opt_eq" [("==",16,1)]]
  | .send "opt_send_without_block" [("odd?",16,0)] =>
    [.putobject (.int 2), .send "opt_mod" [("%",16,1)],
     .putobject (.int 1), .send "opt_eq" [("==",16,1)]]
  | .send "opt_succ" [("succ",16,0)]
  | .send "opt_send_without_block" [("next",16,0)] =>
    [.putobject (.int 1), .send "opt_plus" [("+",16,1)]]
  | .send "opt_send_without_block" [("pred",16,0)] =>
    [.putobject (.int 1), .send "opt_minus" [("-",16,1)]]
  | .send "opt_send_without_block" [("+@",16,0)] =>
    [.putobject (.int 0), .send "opt_plus" [("+",16,1)]]
  | .send "opt_send_without_block" [("-@",16,0)] =>
    [.putobject (.int (-1)), .send "opt_mult" [("*",16,1)]]
  | .send "opt_send_without_block" [("~",16,0)] =>
    [.putobject (.int (-1)), .send "opt_mult" [("*",16,1)], .putobject (.int 1), .send "opt_minus" [("-",16,1)]]
  | x => [x]

def decodeIntegerBlock (arity : Nat) (raw : List ExpressionInsn) : Option (List YarvInstr) :=
  (raw.flatMap expandIntegerCall).mapM (decodeExpressionInsn arity)

theorem signedParityLaws (x : Int) :
    (Int.fmod x 2 = 0 ↔ ∃ k : Int, x = 2*k) ∧
    (Int.fmod x 2 = 1 ↔ ∃ k : Int, x = 2*k+1) := by
  rw [Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 2)]
  constructor <;> constructor
  · intro h; exact ⟨x / 2, by omega⟩
  · rintro ⟨k,h⟩; omega
  · intro h; exact ⟨x / 2, by omega⟩
  · rintro ⟨k,h⟩; omega

theorem unaryIntegerLaws (x : Int) :
    x * (-1) = -x ∧ x * (-1) - 1 = ~~~x ∧ x + 0 = x := by
  have complement : ~~~x = -x - 1 := by
    change Int.not x = _
    cases x <;> simp [Int.not] <;> omega
  rw [complement]
  omega
