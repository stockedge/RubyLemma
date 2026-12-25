/-!
W-RF03.3 / Issue #200: semantic preservation for the neutral Rails domain
extraction candidates produced by W-RF03.2.

The scope of these theorems is deliberately narrow:

* authorization: field flattening of `actor.role`, `actor.department`, and
  `owner.department` into a pure typed function under the non-nil record
  assumption declared by the independent contract;
* calculation (`fee_within_limit` and `balance_sufficient`): preservation of
  the exact integer comparison/addition expression, including the finite
  declared domains and independently authored boundary counts;
* approval (`approval_open`): preservation of `approved_by_id == 0` on the
  declared integer domain.

Out of scope and therefore not claimed by these Lean theorems: arbitrary Ruby
dynamic dispatch, reflection/metaprogramming, nil/wrong-type values outside the
declared assumptions (covered as negative/outside-domain replay cases), and
DB/callback/transaction/lazy-evaluation ordering (checked by the W-RF03.2
contract and W-RF03.3 isolated Rails replay). Intended specification changes
are proved distinguishable, never equated with the original behavior.
-/

namespace Rails.ExtractionEquivalence

structure Actor where
  role : String
  department : String
  deriving Repr, BEq, DecidableEq

structure Owner where
  department : String
  deriving Repr, BEq, DecidableEq

-- ---------------------------------------------------------------------------
-- Source descriptive guards (as written in the scattered site expressions)
-- ---------------------------------------------------------------------------

def sourceAuthorize (actor : Actor) (owner : Owner) : Bool :=
  actor.role == "manager" && actor.department == owner.department

def sourceFeeWithinLimit (amount : Int) : Bool :=
  amount <= 250

def sourceBalanceSufficient (used requestedDays total : Int) : Bool :=
  used + requestedDays <= total

def sourceApprovalOpen (approvedById : Int) : Bool :=
  approvedById == 0

-- ---------------------------------------------------------------------------
-- Extracted pure typed domain functions (matching the Ruby extraction)
-- ---------------------------------------------------------------------------

def extractedAuthorize (actorRole actorDepartment ownerDepartment : String) : Bool :=
  actorRole == "manager" && actorDepartment == ownerDepartment

def extractedFeeWithinLimit (amount : Int) : Bool :=
  amount <= 250

def extractedBalanceSufficient (used requestedDays total : Int) : Bool :=
  used + requestedDays <= total

def extractedApprovalOpen (approvedById : Int) : Bool :=
  approvedById == 0

-- ---------------------------------------------------------------------------
-- Conditional refinement / equivalence theorems
-- ---------------------------------------------------------------------------

/-- Authorization rewrite is conditionally equivalent: the flattened pure
function equals the original record-field expression for every non-nil
`Actor`/`Owner` value. The non-nil record arguments are explicit hypotheses
of the typed model. -/
theorem authorize_refinement_eq (actor : Actor) (owner : Owner) :
    sourceAuthorize actor owner =
      extractedAuthorize actor.role actor.department owner.department := by
  rfl

theorem feeWithinLimit_refinement_eq (amount : Int) :
    sourceFeeWithinLimit amount = extractedFeeWithinLimit amount := by
  rfl

theorem balanceSufficient_refinement_eq (used requestedDays total : Int) :
    sourceBalanceSufficient used requestedDays total =
      extractedBalanceSufficient used requestedDays total := by
  rfl

theorem approvalOpen_refinement_eq (approvedById : Int) :
    sourceApprovalOpen approvedById = extractedApprovalOpen approvedById := by
  rfl

-- ---------------------------------------------------------------------------
-- Finite contract domains from formal/extraction_contract.json
-- ---------------------------------------------------------------------------

def authRoles : List String := ["manager", "member", "admin", "other"]
def authActorDepartments : List String := ["sales", "ops", "other"]
def authOwnerDepartments : List String := ["sales", "ops", "other"]
def feeAmounts : List Int := [0, 1, 10, 249, 250, 251, 374, 375, 750, 751]
def balanceUsed : List Int := [0, 1, 4, 5]
def balanceRequested : List Int := [0, 1, 5, 6]
def balanceTotal : List Int := [0, 5, 10]
def approvalIds : List Int := [0, 1, 7]

def authDomain : List (String × String × String) :=
  authRoles.flatMap fun role =>
    authActorDepartments.flatMap fun actorDepartment =>
      authOwnerDepartments.map fun ownerDepartment =>
        (role, actorDepartment, ownerDepartment)

def feeDomain : List Int := feeAmounts

def balanceDomain : List (Int × Int × Int) :=
  balanceUsed.flatMap fun used =>
    balanceRequested.flatMap fun requestedDays =>
      balanceTotal.map fun total => (used, requestedDays, total)

def approvalDomain : List Int := approvalIds

theorem authorization_domain_equivalent :
    authDomain.all (fun (role, actorDepartment, ownerDepartment) =>
      sourceAuthorize ⟨role, actorDepartment⟩ ⟨ownerDepartment⟩ ==
        extractedAuthorize role actorDepartment ownerDepartment) = true := by
  decide

theorem authorization_domain_true_count :
    (authDomain.filter (fun (role, actorDepartment, ownerDepartment) =>
      extractedAuthorize role actorDepartment ownerDepartment)).length = 3 := by
  decide

theorem fee_domain_equivalent :
    feeDomain.all (fun amount =>
      sourceFeeWithinLimit amount == extractedFeeWithinLimit amount) = true := by
  decide

theorem fee_domain_true_count :
    (feeDomain.filter extractedFeeWithinLimit).length = 5 := by
  decide

theorem balance_domain_equivalent :
    balanceDomain.all (fun (used, requestedDays, total) =>
      sourceBalanceSufficient used requestedDays total ==
        extractedBalanceSufficient used requestedDays total) = true := by
  decide

theorem balance_domain_true_count :
    (balanceDomain.filter (fun (used, requestedDays, total) =>
      extractedBalanceSufficient used requestedDays total)).length = 24 := by
  decide

theorem approval_domain_equivalent :
    approvalDomain.all (fun approvedById =>
      sourceApprovalOpen approvedById == extractedApprovalOpen approvedById) = true := by
  decide

theorem approval_domain_true_count :
    (approvalDomain.filter extractedApprovalOpen).length = 1 := by
  decide

-- Boundary rows from the independent contract.
theorem authorization_boundary_rows :
    extractedAuthorize "manager" "sales" "sales" = true ∧
    extractedAuthorize "manager" "sales" "ops" = false ∧
    extractedAuthorize "member" "sales" "sales" = false ∧
    extractedAuthorize "admin" "ops" "ops" = false := by
  decide

theorem fee_boundary_rows :
    extractedFeeWithinLimit 0 = true ∧
    extractedFeeWithinLimit 250 = true ∧
    extractedFeeWithinLimit 251 = false ∧
    extractedFeeWithinLimit 750 = false := by
  decide

theorem balance_boundary_rows :
    extractedBalanceSufficient 0 0 0 = true ∧
    extractedBalanceSufficient 0 5 5 = true ∧
    extractedBalanceSufficient 1 5 5 = false ∧
    extractedBalanceSufficient 4 6 10 = true ∧
    extractedBalanceSufficient 5 6 10 = false ∧
    extractedBalanceSufficient 1 1 5 = true := by
  decide

theorem approval_boundary_rows :
    extractedApprovalOpen 0 = true ∧
    extractedApprovalOpen 1 = false ∧
    extractedApprovalOpen 7 = false := by
  decide

-- ---------------------------------------------------------------------------
-- Intended bug fixes / semantic changes are distinguishable, not equivalent
-- ---------------------------------------------------------------------------

def mutatedFeeWithinLimitStrict (amount : Int) : Bool :=
  amount < 250

def mutatedApprovalOpenNotZero (approvedById : Int) : Bool :=
  approvedById != 0

def mutatedBalanceStrict (used requestedDays total : Int) : Bool :=
  used + requestedDays < total

def mutatedAuthorizeWithoutRole (actor : Actor) (owner : Owner) : Bool :=
  actor.department == owner.department

theorem fee_semantic_change_not_equivalent :
    ∃ amount : Int, extractedFeeWithinLimit amount ≠ mutatedFeeWithinLimitStrict amount :=
  ⟨250, by decide⟩

theorem approval_semantic_change_not_equivalent :
    ∃ approvedById : Int,
      extractedApprovalOpen approvedById ≠ mutatedApprovalOpenNotZero approvedById :=
  ⟨0, by decide⟩

theorem balance_semantic_change_not_equivalent :
    ∃ used requestedDays total : Int,
      extractedBalanceSufficient used requestedDays total ≠
        mutatedBalanceStrict used requestedDays total :=
  ⟨0, 0, 0, by decide⟩

theorem authorization_semantic_change_not_equivalent :
    ∃ actor : Actor, ∃ owner : Owner,
      extractedAuthorize actor.role actor.department owner.department ≠
        mutatedAuthorizeWithoutRole actor owner :=
  ⟨⟨"member", "sales"⟩, ⟨"sales"⟩, by decide⟩

end Rails.ExtractionEquivalence
