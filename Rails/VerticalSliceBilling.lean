/-!
# Section 22 Vertical Slice: Billing Authorization, Pricing, and State Transitions

Formal Lean 4 reference model and universal soundness/equivalence theorems for
the Ruby/Rails Vertical Slice (`lib/rails_formal/ruby_vertical_slice.rb`):
1. Authorization (`canApprove`): role check, no self-approval, positive amount within limit.
2. Pricing/Fee calculation (`computeTotalCents`): exact integer basis-points fee.
3. Approval state transition (`approveInvoice`): `pending -> approved`, no double
   approval, budget invariant preservation (`usedCents ≤ budgetCents`).
4. Concrete buggy-implementation counterexample (`buggyApprove_violates_budget_and_no_double_approval`)
   materialized and replayed against real ActiveRecord in Ruby.
5. Universal Ruby AST operational semantics equivalence for `canApprove` over all inputs.
-/

namespace Rails.VerticalSliceBilling

inductive Role where
  | member
  | approver
  | admin
  deriving DecidableEq, Repr, Inhabited

inductive InvoiceStatus where
  | draft
  | pending
  | approved
  | rejected
  deriving DecidableEq, Repr, Inhabited

structure ApprovalRequest where
  actorRole : Role
  actorId : Nat
  ownerId : Nat
  amountCents : Nat
  limitCents : Nat
  feeBps : Nat
  deriving DecidableEq, Repr, Inhabited

structure AccountState where
  status : InvoiceStatus
  budgetCents : Nat
  usedCents : Nat
  deriving DecidableEq, Repr, Inhabited

inductive TransitionResult where
  | ok (next : AccountState)
  | error (reason : String)
  deriving DecidableEq, Repr, Inhabited

def isAuthorizedRole : Role → Bool
  | .approver => true
  | .admin => true
  | .member => false

def canApprove (req : ApprovalRequest) : Bool :=
  isAuthorizedRole req.actorRole &&
  (req.actorId != req.ownerId) &&
  decide (0 < req.amountCents) &&
  decide (req.amountCents ≤ req.limitCents)

def computeFeeCents (amountCents feeBps : Nat) : Nat :=
  (amountCents * feeBps) / 10000

def computeTotalCents (amountCents feeBps : Nat) : Nat :=
  amountCents + computeFeeCents amountCents feeBps

/-- Fixed, verified approval transition. -/
def approveInvoice (st : AccountState) (req : ApprovalRequest) : TransitionResult :=
  if st.status != .pending then
    .error "invalid_status_transition"
  else if !canApprove req then
    .error "unauthorized_or_invalid_amount"
  else
    let total := computeTotalCents req.amountCents req.feeBps
    if st.usedCents + total ≤ st.budgetCents then
      .ok { st with status := .approved, usedCents := st.usedCents + total }
    else
      .error "budget_exceeded"

/-- Intentionally buggy transition (missing `status == pending` and `used + total <= budget` guard on re-approval). -/
def buggyApproveInvoice (st : AccountState) (req : ApprovalRequest) : TransitionResult :=
  if !canApprove req then
    .error "unauthorized_or_invalid_amount"
  else
    let total := computeTotalCents req.amountCents req.feeBps
    .ok { st with status := .approved, usedCents := st.usedCents + total }

/-! ## Universal Domain Soundness Theorems -/

theorem canApprove_no_self_approval (req : ApprovalRequest) (h : canApprove req = true) :
    req.actorId ≠ req.ownerId := by
  unfold canApprove at h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  exact h.1.1.2

theorem canApprove_within_limit (req : ApprovalRequest) (h : canApprove req = true) :
    0 < req.amountCents ∧ req.amountCents ≤ req.limitCents := by
  unfold canApprove at h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2⟩

theorem canApprove_authorized_role (req : ApprovalRequest) (h : canApprove req = true) :
    req.actorRole = .approver ∨ req.actorRole = .admin := by
  unfold canApprove at h
  simp only [Bool.and_eq_true] at h
  have hr : isAuthorizedRole req.actorRole = true := h.1.1.1
  cases hrole : req.actorRole <;> simp [isAuthorizedRole, hrole] at hr ⊢

theorem computeTotalCents_ge_amount (amountCents feeBps : Nat) :
    amountCents ≤ computeTotalCents amountCents feeBps := by
  unfold computeTotalCents
  exact Nat.le_add_right amountCents (computeFeeCents amountCents feeBps)

theorem approveInvoice_preserves_budget (st st' : AccountState) (req : ApprovalRequest)
    (h : approveInvoice st req = .ok st') :
    st'.usedCents ≤ st'.budgetCents ∧ st'.status = .approved := by
  unfold approveInvoice at h
  by_cases hst : (st.status != .pending) = true
  · simp [hst] at h
  · by_cases hauth : (!canApprove req) = true
    · simp [hst, hauth] at h
    · by_cases hbud : st.usedCents + computeTotalCents req.amountCents req.feeBps ≤ st.budgetCents
      · simp [hst, hauth, hbud] at h
        subst h
        exact ⟨hbud, rfl⟩
      · simp [hst, hauth, hbud] at h

theorem approveInvoice_no_double_approval (st : AccountState) (req : ApprovalRequest)
    (halready : st.status = .approved) :
    approveInvoice st req = .error "invalid_status_transition" := by
  unfold approveInvoice
  simp [halready]

/-! ## Concrete Counterexample Witness (Materialized in Real ActiveRecord) -/

def ceInitialState : AccountState :=
  { status := .pending, budgetCents := 15000, usedCents := 0 }

def ceRequest : ApprovalRequest :=
  { actorRole := .approver
    actorId := 2
    ownerId := 1
    amountCents := 10000
    limitCents := 20000
    feeBps := 500 }

theorem ce_fixed_first_ok_second_rejected :
    ∃ st1,
      approveInvoice ceInitialState ceRequest = .ok st1 ∧
      st1.usedCents = 10500 ∧
      st1.usedCents ≤ st1.budgetCents ∧
      approveInvoice st1 ceRequest = .error "invalid_status_transition" := by
  refine ⟨{ status := .approved, budgetCents := 15000, usedCents := 10500 }, ?_, rfl, by decide, ?_⟩
  · decide
  · decide

theorem ce_buggy_double_approval_exceeds_budget :
    ∃ st1 st2,
      buggyApproveInvoice ceInitialState ceRequest = .ok st1 ∧
      buggyApproveInvoice st1 ceRequest = .ok st2 ∧
      st2.budgetCents < st2.usedCents := by
  refine ⟨{ status := .approved, budgetCents := 15000, usedCents := 10500 },
          { status := .approved, budgetCents := 15000, usedCents := 21000 },
          by decide, by decide, by decide⟩

/-! ## Universal Ruby AST Equivalence for `canApprove` (`∀ req : ApprovalRequest`) -/

inductive BillingRubyVal where
  | str (s : String)
  | int (n : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr, Inhabited

def encodeRoleStr : Role → String
  | .member => "member"
  | .approver => "approver"
  | .admin => "admin"

abbrev BillingRubyEnv := String → BillingRubyVal

def encodeBillingEnv (req : ApprovalRequest) : BillingRubyEnv
  | "actor_role" => .str (encodeRoleStr req.actorRole)
  | "actor_id" => .int (Int.ofNat req.actorId)
  | "owner_id" => .int (Int.ofNat req.ownerId)
  | "amount_cents" => .int (Int.ofNat req.amountCents)
  | "limit_cents" => .int (Int.ofNat req.limitCents)
  | _ => .bool false

inductive BillingRubyExpr where
  | field (k : String)
  | litStr (s : String)
  | litInt (n : Int)
  | eq (a b : BillingRubyExpr)
  | neq (a b : BillingRubyExpr)
  | lt (a b : BillingRubyExpr)
  | le (a b : BillingRubyExpr)
  | andShort (a b : BillingRubyExpr)
  | orShort (a b : BillingRubyExpr)
  deriving DecidableEq, Repr, Inhabited

def evalBillingRuby (env : BillingRubyEnv) : BillingRubyExpr → Option BillingRubyVal
  | .field k => some (env k)
  | .litStr s => some (.str s)
  | .litInt n => some (.int n)
  | .eq a b =>
    match evalBillingRuby env a, evalBillingRuby env b with
    | some va, some vb => some (.bool (va == vb))
    | _, _ => none
  | .neq a b =>
    match evalBillingRuby env a, evalBillingRuby env b with
    | some va, some vb => some (.bool (va != vb))
    | _, _ => none
  | .lt a b =>
    match evalBillingRuby env a, evalBillingRuby env b with
    | some (.int x), some (.int y) => some (.bool (decide (x < y)))
    | _, _ => none
  | .le a b =>
    match evalBillingRuby env a, evalBillingRuby env b with
    | some (.int x), some (.int y) => some (.bool (decide (x ≤ y)))
    | _, _ => none
  | .andShort a b =>
    match evalBillingRuby env a with
    | some (.bool false) => some (.bool false)
    | some (.bool true) => evalBillingRuby env b
    | _ => none
  | .orShort a b =>
    match evalBillingRuby env a with
    | some (.bool true) => some (.bool true)
    | some (.bool false) => evalBillingRuby env b
    | _ => none

def rubyCanApproveAst : BillingRubyExpr :=
  .andShort
    (.andShort
      (.andShort
        (.orShort (.eq (.field "actor_role") (.litStr "approver"))
                  (.eq (.field "actor_role") (.litStr "admin")))
        (.neq (.field "actor_id") (.field "owner_id")))
      (.lt (.litInt 0) (.field "amount_cents")))
    (.le (.field "amount_cents") (.field "limit_cents"))

theorem evalBillingRuby_andShort (env : BillingRubyEnv) (a b : BillingRubyExpr) (b1 b2 : Bool)
    (h1 : evalBillingRuby env a = some (.bool b1))
    (h2 : evalBillingRuby env b = some (.bool b2)) :
    evalBillingRuby env (.andShort a b) = some (.bool (b1 && b2)) := by
  cases b1 <;> simp [evalBillingRuby, h1, h2]

theorem evalBillingRuby_orShort (env : BillingRubyEnv) (a b : BillingRubyExpr) (b1 b2 : Bool)
    (h1 : evalBillingRuby env a = some (.bool b1))
    (h2 : evalBillingRuby env b = some (.bool b2)) :
    evalBillingRuby env (.orShort a b) = some (.bool (b1 || b2)) := by
  cases b1 <;> simp [evalBillingRuby, h1, h2]

theorem rubyCanApproveAst_equiv_all_inputs (req : ApprovalRequest) :
    evalBillingRuby (encodeBillingEnv req) rubyCanApproveAst =
      some (.bool (canApprove req)) := by
  unfold rubyCanApproveAst canApprove
  have hrole :
      evalBillingRuby (encodeBillingEnv req)
        (.orShort (.eq (.field "actor_role") (.litStr "approver"))
                  (.eq (.field "actor_role") (.litStr "admin"))) =
      some (.bool (isAuthorizedRole req.actorRole)) := by
    cases h : req.actorRole <;>
      simp [evalBillingRuby, encodeBillingEnv, encodeRoleStr, isAuthorizedRole, h] <;> decide
  have hneq :
      evalBillingRuby (encodeBillingEnv req) (.neq (.field "actor_id") (.field "owner_id")) =
      some (.bool (req.actorId != req.ownerId)) := by
    simp only [evalBillingRuby, encodeBillingEnv]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne, Int.ofNat_inj]
  have hpos :
      evalBillingRuby (encodeBillingEnv req) (.lt (.litInt 0) (.field "amount_cents")) =
      some (.bool (decide (0 < req.amountCents))) := by
    simp only [evalBillingRuby, encodeBillingEnv]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp [decide_eq_true_eq]
  have hlim :
      evalBillingRuby (encodeBillingEnv req) (.le (.field "amount_cents") (.field "limit_cents")) =
      some (.bool (decide (req.amountCents ≤ req.limitCents))) := by
    simp only [evalBillingRuby, encodeBillingEnv]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp [decide_eq_true_eq, Int.ofNat_le]
  exact evalBillingRuby_andShort _ _ _ _ _
    (evalBillingRuby_andShort _ _ _ _ _
      (evalBillingRuby_andShort _ _ _ _ _ hrole hneq)
      hpos)
    hlim

end Rails.VerticalSliceBilling
