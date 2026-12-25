# frozen_string_literal: true

# Hand-authored independent oracle for W-RF03.3. It is intentionally kept
# separate from the extraction candidate generator and from the scanned Rails
# source. Boundary expectations and true/false counts live in the independent
# extraction_contract.json; this module provides an independent executable
# statement of the four neutral rules for exhaustive and randomized PBT.
module IndependentExtractionOracle
  module_function

  def leave_authorized(actor_role, actor_department, owner_department)
    authorized =
      if actor_role == "manager"
        actor_department == owner_department
      else
        false
      end
    authorized == true
  end

  def fee_within_limit(amount)
    250 >= amount
  end

  def balance_sufficient(used, requested_days, total)
    total >= used + requested_days
  end

  def approval_open(approved_by_id)
    approved_by_id == 0
  end
end
