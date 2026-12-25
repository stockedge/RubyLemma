# frozen_string_literal: true

# AUTO-GENERATED FROM Rails/SoundnessGap178.lean (emitRubyClaimCheckerFile).
# Do not hand-edit. Universal AST equivalence proved in Lean 4:
#   Rails.SoundnessGap178.ruby_claim_checker_equiv_all_inputs
#   Rails.SoundnessGap178.ruby_claim_checker_iff_guarantee
module RailsFormal
  module Gap178ClaimChecker
    module_function

    def accepted?(claim)
      ((claim["proposition_name"] == claim["expected_proposition_name"]) && ((claim["proposition_digest"] == claim["expected_proposition_digest"]) && ((claim["premise_satisfiable"] == true) && (([true, false].include?(claim["left_observation"]) && (claim["left_observation"] == claim["right_observation"])) && ((claim["observation_map_complete"] == true) && ((claim["certificate_present"] == true) && ((claim["certificate_checked"] == true) && ((claim["certificate_proposition_digest"] == claim["certificate_expected_digest"]) && ((claim["dependency_digest"] == claim["expected_dependency_digest"]) && ((claim["assumptions_closed"] == true) && ((claim["derivation_rule_matches"] == true) && ((claim["kernel_proof_basis"] == true) && ((claim["equivalence_claim_justified"] == true) && ((claim["domain_size"].is_a?(Integer) && (claim["domain_size"] > 0)) && ((claim["evidence_count"].is_a?(Integer) && (claim["evidence_count"] > 0)) && (claim["status"] == "verified"))))))))))))))))
    end
  end
end
