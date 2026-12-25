# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "fileutils"
require "tmpdir"
require_relative "../lib/rails_formal/runtime_source_manifest"
require_relative "../lib/rails_formal/spec_answerability_gate"
require_relative "../lib/rails_formal/spec_candidate_generator"
require_relative "../lib/rails_formal/trusted_approval"

class SpecAnswerabilityGateTest < Minitest::Test
  G = RailsFormal::SpecAnswerabilityGate
  APPROVAL_KEY = "ruby_lemma-qa-test-review-key-2026"
  APPROVAL_TIME = Time.iso8601("2026-12-21T00:00:00Z")
  REPO_ROOT = File.expand_path("..", __dir__)
  MINITEST_EVIDENCE_FIXTURE = File.expand_path(
    "fixtures/rspec_expectation_extractor/ledger_account_minitest.rb", __dir__
  )

  class << self
    def fresh_minitest_evidence_template
      require_relative "../lib/rails_formal/rspec_expectation_extractor"
      @fresh_minitest_evidence_template ||= RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: MINITEST_EVIDENCE_FIXTURE, repo_root: REPO_ROOT
      )
    end
  end

  def fresh_minitest_evidence_doc
    JSON.parse(JSON.generate(self.class.fresh_minitest_evidence_template))
  end

  def answer_query(**arguments)
    G.answer_query(**arguments, reviewer_keys: {
      "reviewer" => { "key" => APPROVAL_KEY, "authority" => ["normative_requirement_approval"],
                      "scope" => ["approval_decision"], "active" => true }
    }, trusted_reviewers: ["reviewer"], now: APPROVAL_TIME)
  end

  def base_bundle(overrides = {})
    bundle = {
      "covered_observed_targets" => ["approval_decision"],
      "out_of_scope" => ["notification_count", "email_delivery"],
      "evidence_ids" => ["Rails.ImplSpecCorrespondence.impl_spec_bidirectional_equiv"],
      "normative_approved" => true,
      "impl_correspondence_verified" => true,
      "output_unique_proved" => true,
      "precondition_fn" => ->(x) { x.is_a?(Integer) },
      "candidates" => [
        { "id" => "closed_0_100000", "eval" => ->(x) { x >= 0 && x <= 100_000 } }
      ],
      "artifact_digests" => {
        "source_sha256" => Digest::SHA256.hexdigest("amount_yen >= 0 && amount_yen <= 100_000"),
        "spec_sha256" => Digest::SHA256.hexdigest("spec_v1")
      },
      "tcb" => ["Prism AST extractor", "CRuby runtime"]
    }.merge(overrides)
    if bundle["normative_approved"] == true && bundle.fetch("candidates").all? { |candidate| candidate.is_a?(Hash) }
      entry = { "id" => "approval_decision", "target" => "approval_decision", "version" => "1.0.0",
                "formal" => { "expression" => "candidate_set_semantics" },
                "natural_language" => { "text" => "Use the approved candidate specification." } }
      approval = {
        "kind" => "normative_spec", "approval_id" => "qa-approval-1", "reviewer" => "reviewer",
        "requirement_id" => entry.fetch("id"), "requirement_version" => entry.fetch("version"),
        "formal_sha256" => Digest::SHA256.hexdigest(JSON.generate(entry.fetch("formal"))),
        "natural_language_sha256" => Digest::SHA256.hexdigest(entry.dig("natural_language", "text")),
        "candidate_set_sha256" => G.candidate_set_digest(bundle.fetch("candidates")),
        "reason" => "approved fixture specification", "issued_at" => "2026-12-01T00:00:00Z",
        "expires_at" => "2030-01-01T00:00:00Z", "revoked" => false
      }
      bundle["normative_spec"] = entry
      bundle["normative_approval"] = RailsFormal::TrustedApproval.sign(approval, key: APPROVAL_KEY)
    end
    bundle
  end

  def test_allows_guaranteed_question_and_rejects_out_of_scope_notification_question
    bundle = base_bundle
    fresh_digests = bundle["artifact_digests"].dup

    # 1. Guaranteed question: can 50_000 JPY be approved?
    r_ok = answer_query(
      query: { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle,
      current_digests: fresh_digests
    )
    assert_equal "answerable_from_spec", r_ok["status"]
    assert_equal "仕様から回答可", r_ok["status_label_ja"]
    assert_equal true, r_ok["answer"]

    # 2. Out-of-scope question: notification_count MUST be refused even though approval is guaranteed
    r_oob = answer_query(
      query: { "question_kind" => "current_implementation", "observed_target" => "notification_count", "input" => 50_000 },
      spec_bundle: bundle,
      current_digests: fresh_digests
    )
    assert_equal "unsupported", r_oob["status"]
    assert_nil r_oob["answer"]
  end

  def test_rejects_colliding_string_and_symbol_keys_at_the_qa_boundary
    query = {
      "question_kind" => "business_norm", :question_kind => "current_implementation",
      "observed_target" => "approval_decision", "input" => 50_000
    }
    bundle = base_bundle
    query_response = answer_query(
      query: query, spec_bundle: bundle, current_digests: bundle.fetch("artifact_digests")
    )
    assert_equal "unsupported", query_response.fetch("status")
    assert_includes query_response.fetch("out_of_scope"), "malformed_question_key_collision"

    bundle = base_bundle.merge(:covered_observed_targets => ["notification_count"])
    bundle_response = answer_query(
      query: { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle
    )
    assert_equal "unsupported", bundle_response.fetch("status")
    assert_includes bundle_response.fetch("out_of_scope"), "malformed_spec_bundle_key_collision"

    evaluated = false
    nested_collision = base_bundle
    nested_collision["candidates"] = [
      { "id" => "candidate", :id => "shadow", "eval" => ->(_input) { evaluated = true; true } }
    ]
    nested_response = answer_query(
      query: { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: nested_collision, current_digests: nested_collision.fetch("artifact_digests")
    )
    assert_equal "unsupported", nested_response.fetch("status")
    assert_includes nested_response.fetch("out_of_scope"), "malformed_spec_bundle_key_collision"
    assert_equal false, evaluated
  end

  def test_known_ruby_nil_is_an_answer_when_answer_status_is_answerable
    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 7 },
      spec_bundle: base_bundle(
        "candidates" => [{ "id" => "returns_nil", "eval" => ->(_input) { nil } }]
      )
    )

    assert_equal "answerable_from_spec", response.fetch("status")
    assert response.key?("answer")
    assert_nil response.fetch("answer")
    assert G.answerable_response?(response)
    refute G.answerable_response?(response.reject { |key, _value| key == "answer" })
  end

  def test_business_norm_rejects_bare_approval_flag_without_signed_candidate_bound_record
    bundle = base_bundle
    bundle.delete("normative_approval")
    bundle.delete("normative_spec")

    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle
    )

    assert_equal "underspecified", response.fetch("status")
    assert_equal true, response.fetch("answer")
    assert_includes response.fetch("out_of_scope"), "signed_normative_approval_missing"
    refute G.answerable_response?(response)
  end

  def test_business_norm_approval_is_invalidated_when_candidate_semantics_change
    bundle = base_bundle
    bundle.fetch("candidates").first["postcondition_expr"] = "x >= 1"

    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle
    )

    assert_equal "underspecified", response.fetch("status")
    assert_includes response.fetch("out_of_scope"), "unapproved_business_norm"
    refute G.answerable_response?(response)
  end

  def test_business_norm_approval_is_invalidated_when_normative_text_changes
    bundle = base_bundle
    bundle.fetch("normative_spec").fetch("formal")["expression"] = "different_requirement"

    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle
    )

    assert_equal "underspecified", response.fetch("status")
    assert_includes response.fetch("out_of_scope"), "unapproved_business_norm"
    refute G.answerable_response?(response)
  end

  def test_business_norm_approval_requires_trusted_active_reviewer_key
    bundle = base_bundle
    response = G.answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle,
      reviewer_keys: { "reviewer" => { "key" => "wrong-key-that-is-long-enough", "authority" => ["normative_requirement_approval"],
                                        "scope" => ["approval_decision"], "active" => true } },
      trusted_reviewers: ["reviewer"], now: APPROVAL_TIME
    )

    assert_equal "underspecified", response.fetch("status")
    assert_includes response.fetch("out_of_scope"), "unapproved_business_norm"
    refute G.answerable_response?(response)
  end

  def test_candidate_approval_digest_rejects_ambiguous_symbol_and_string_keys
    candidate = { "id" => "candidate", :id => "other" }

    assert_raises(G::InvalidSpec) { G.candidate_set_digest([candidate]) }
  end

  def test_business_norm_answer_rejects_agreement_at_one_input_when_candidate_set_is_ambiguous
    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: base_bundle(
        "candidates" => [
          { "id" => "bounded", "eval" => ->(x) { x >= 0 && x <= 100_000 } },
          { "id" => "lower_bound", "eval" => ->(x) { x >= 0 } }
        ],
        "ambiguity" => {
          "status" => "ambiguous", "scope" => "generated_candidate_set", "witness_input" => 100_001,
          "candidate_outputs" => { "bounded" => false, "lower_bound" => true },
          "global_equivalence_proved" => true
        }
      )
    )

    assert_equal "underspecified", response.fetch("status")
    assert_nil response.fetch("answer")
    assert_equal "ambiguous", response.dig("candidate_ambiguity", "status")
    refute G.answerable_response?(response)
  end

  def test_business_norm_answer_rejects_multiple_candidates_without_ambiguity_evidence
    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: base_bundle(
        "candidates" => [
          { "id" => "bounded", "eval" => ->(x) { x >= 0 && x <= 100_000 } },
          { "id" => "lower_bound", "eval" => ->(x) { x >= 0 } }
        ]
      )
    )

    assert_equal "underspecified", response.fetch("status")
    assert_nil response.fetch("answer")
    assert_includes response.fetch("out_of_scope"), "candidate_ambiguity_evidence_missing"
    refute G.answerable_response?(response)
  end

  def test_business_norm_rejects_single_candidate_when_holdout_is_inconclusive_even_with_signed_approval
    bundle = base_bundle(
      "status" => "holdout_inconclusive",
      "holdout_inconclusive_candidate_ids" => ["closed_0_100000"],
      "holdout_evaluation" => { "status" => "unknown", "reason" => "runtime_observation_unknown" }
    )

    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle
    )

    assert_equal "proof_search_unknown", response.fetch("status")
    assert_nil response.fetch("answer")
    assert_includes response.fetch("out_of_scope"), "candidate_holdout_inconclusive"
    assert_equal "unknown", response.dig("holdout_evaluation_status")
    refute G.answerable_response?(response)
  end

  def test_finite_holdout_match_does_not_approve_a_business_norm
    bundle = base_bundle(
      "normative_approved" => false,
      "holdout_evaluation" => {
        "status" => "matched_on_holdout", "scope" => "finite_holdout_examples_only",
        "candidate_results" => [{ "candidate_id" => "closed_0_100000", "status" => "matched_on_holdout" }],
        "normative_approved" => false
      }
    )

    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle
    )

    assert_equal "underspecified", response.fetch("status")
    assert_equal true, response.dig("common_candidate_conclusion")
    assert_equal true, response.fetch("answer")
    assert_includes response.fetch("out_of_scope"), "unapproved_business_norm"
    refute G.answerable_response?(response)
  end

  def test_business_norm_accepts_candidates_with_a_checked_all_integer_equivalence_proof
    source_candidates = [
      { "candidate_id" => "lower_ten_a", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "x >= 10", "evidence_ids" => ["eq-a"] },
      { "candidate_id" => "lower_ten_b", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "x >= 10", "evidence_ids" => ["eq-b"] }
    ]
    ambiguity = RailsFormal::SpecCandidateGenerator.candidate_set_ambiguity(source_candidates)
    assert_equal "no_critical_point_disagreement", ambiguity.fetch("status")
    assert_equal "lean_checked", ambiguity.dig("lean_verification", "status")
    candidates = source_candidates.map do |candidate|
      candidate.merge("id" => candidate.fetch("candidate_id"),
                      "eval" => ->(x) { x >= 10 && (x % 1).zero? })
    end

    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 12 },
      spec_bundle: base_bundle("candidates" => candidates, "ambiguity" => ambiguity)
    )

    assert_equal "answerable_from_spec", response.fetch("status")
    assert_equal true, response.fetch("answer")
    assert_equal true, response.dig("candidate_ambiguity", "global_equivalence_proved")
  end

  def test_business_norm_accepts_typed_predicates_with_checked_global_equivalence
    trees = [
      { "candidate_id" => "inclusive-zero", "tree" => { "index" => 0, "cut" => 0,
        "yes" => true, "no" => false } },
      { "candidate_id" => "redundant-cut", "tree" => { "index" => 0, "cut" => 0,
        "yes" => { "index" => 0, "cut" => 1, "yes" => true, "no" => true }, "no" => false } }
    ]
    ambiguity = RailsFormal::PredicateRules.ambiguity(trees, ["integer"],
                                                       repo_root: File.expand_path("..", __dir__))
    assert_equal "no_critical_point_disagreement", ambiguity.fetch("status")
    candidates = trees.map do |candidate|
      candidate.merge("id" => candidate.fetch("candidate_id"), "evidence_ids" => ["typed-evidence"],
                      "eval" => ->(input) { RailsFormal::PredicateRules.evaluate(candidate.fetch("tree"), [input]) })
    end

    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 0 },
      spec_bundle: base_bundle("candidates" => candidates, "ambiguity" => ambiguity)
    )

    assert_equal "answerable_from_spec", response.fetch("status")
    assert_equal true, response.fetch("answer")

    forged = ambiguity.merge("candidate_trees" => ambiguity.fetch("candidate_trees").reverse)
    rejected = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 0 },
      spec_bundle: base_bundle("candidates" => candidates, "ambiguity" => forged)
    )
    assert_equal "unsupported", rejected.fetch("status")
    assert_equal "typed_candidate_binding_missing", rejected.fetch("candidate_ambiguity_error")

    malformed = ambiguity.merge("argument_types" => ["record"])
    malformed_response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 0 },
      spec_bundle: base_bundle("candidates" => candidates, "ambiguity" => malformed)
    )
    assert_equal "unsupported", malformed_response.fetch("status")
    assert_equal "typed_candidate_binding_missing", malformed_response.fetch("candidate_ambiguity_error")
  end

  def test_equivalence_proof_cannot_be_reused_for_different_candidate_constraints
    source_candidates = [
      { "candidate_id" => "same_a", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "x >= 10", "evidence_ids" => ["eq-a"] },
      { "candidate_id" => "same_b", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "x >= 10", "evidence_ids" => ["eq-b"] }
    ]
    ambiguity = RailsFormal::SpecCandidateGenerator.candidate_set_ambiguity(source_candidates)
    mismatched_candidates = [source_candidates[0], source_candidates[1].merge("postcondition_expr" => "x >= 11")].map do |candidate|
      candidate.merge("id" => candidate.fetch("candidate_id"), "eval" => ->(x) { x >= 10 })
    end

    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 12 },
      spec_bundle: base_bundle("candidates" => mismatched_candidates, "ambiguity" => ambiguity)
    )

    assert_equal "unsupported", response.fetch("status")
    assert_equal "proof_does_not_match_candidate_semantics", response.fetch("candidate_ambiguity_error")
  end

  def test_business_norm_rejects_equivalence_claim_without_lean_proof_evidence
    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 12 },
      spec_bundle: base_bundle(
        "candidates" => [
          { "id" => "same_a", "eval" => ->(x) { x >= 10 } },
          { "id" => "same_b", "eval" => ->(x) { x >= 10 } }
        ],
        "ambiguity" => {
          "status" => "no_critical_point_disagreement", "decision_method" => "exact_integer_interval_congruence",
          "decision_scope" => "all_integers", "decision_complete" => true, "global_equivalence_proved" => true
        }
      )
    )

    assert_equal "unsupported", response.fetch("status")
    assert_includes response.fetch("out_of_scope"), "invalid_candidate_ambiguity_evidence"
  end

  def test_candidate_ambiguity_witness_must_match_the_evaluators
    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: base_bundle(
        "candidates" => [
          { "id" => "bounded", "eval" => ->(x) { x >= 0 && x <= 100_000 } },
          { "id" => "lower_bound", "eval" => ->(x) { x >= 0 } }
        ],
        "ambiguity" => {
          "status" => "ambiguous", "scope" => "generated_candidate_set", "witness_input" => 100_001,
          "candidate_outputs" => { "bounded" => true, "lower_bound" => true }
        }
      )
    )

    assert_equal "unsupported", response.fetch("status")
    assert_nil response.fetch("answer")
    assert_equal "witness_does_not_match_candidates", response.fetch("candidate_ambiguity_error")
  end

  def test_string_candidate_ambiguity_witness_is_replayed_for_string_inputs
    candidates = [
      { "id" => "constant_alpha", "eval" => ->(_input) { "alpha" } },
      { "id" => "constant_beta", "eval" => ->(_input) { "beta" } }
    ]
    response = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => ["recorded"] },
      spec_bundle: base_bundle(
        "precondition_fn" => ->(input) { input.is_a?(Array) && input.all?(String) },
        "candidates" => candidates,
        "ambiguity" => {
          "status" => "ambiguous", "scope" => "recorded_inputs_only", "witness_input" => ["recorded"],
          "candidate_outputs" => { "constant_alpha" => "alpha", "constant_beta" => "beta" }
        }
      )
    )

    assert_equal "underspecified", response.fetch("status")
    assert_equal "ambiguous", response.dig("candidate_ambiguity", "status")
    assert_equal ["recorded"], response.dig("candidate_ambiguity", "witness_input")
    refute G.answerable_response?(response)
  end

  def test_malformed_question_and_spec_envelopes_fail_closed_without_raising
    malformed_inputs = [
      [nil, base_bundle],
      [[], base_bundle],
      [{ "observed_target" => "approval_decision", "input" => 1 }, base_bundle],
      [{ "question_kind" => "current_implementation", "observed_target" => " " }, base_bundle],
      [{ "question_kind" => 7, "observed_target" => "approval_decision" }, base_bundle],
      [{ "question_kind" => "current_implementation", "observed_target" => "approval_decision" }, nil]
    ]

    malformed_inputs.each do |query, bundle|
      response = answer_query(query: query, spec_bundle: bundle)
      assert_equal "unsupported", response.fetch("status")
      assert_nil response.fetch("answer")
      refute G.answerable_response?(response)
    end
  end

  def test_negative_changing_only_upper_bound_equality_invalidates_evidence
    bundle = base_bundle
    mutated_digests = bundle["artifact_digests"].merge(
      "source_sha256" => Digest::SHA256.hexdigest("amount_yen >= 0 && amount_yen < 100_000")
    )

    r_stale = answer_query(
      query: { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 100_000 },
      spec_bundle: bundle,
      current_digests: mutated_digests
    )
    assert_equal "evidence_stale", r_stale["status"]
    assert_equal "証拠失効", r_stale["status_label_ja"]
    assert_nil r_stale["answer"]
    assert_equal ["source_sha256"], r_stale["stale_artifacts"]
  end

  def test_freshness_rejects_malformed_maps_and_matching_non_digest_values
    recorded = { "source_sha256" => "not-a-digest" }
    result = G.check_freshness(recorded_digests: recorded, current_digests: recorded.dup)
    assert_equal false, result.fetch("fresh")
    assert_equal ["source_sha256"], result.fetch("invalid_artifacts")

    unsupported_key = G.check_freshness(
      recorded_digests: { "source_sha256" => Digest::SHA256.hexdigest("source"), "custom" => "x" },
      current_digests: { "source_sha256" => Digest::SHA256.hexdigest("source"), "custom" => "x" }
    )
    assert_equal false, unsupported_key.fetch("fresh")
    assert_equal ["unsupported_digest_key:custom"], unsupported_key.fetch("invalid_artifacts")

    malformed_map = G.check_freshness(recorded_digests: [], current_digests: {})
    assert_equal false, malformed_map.fetch("fresh")
    assert_equal ["recorded_digests"], malformed_map.fetch("invalid_artifacts")

    duplicate_key = G.check_freshness(
      recorded_digests: { "source_sha256" => Digest::SHA256.hexdigest("a"),
                          source_sha256: Digest::SHA256.hexdigest("b") },
      current_digests: { "source_sha256" => Digest::SHA256.hexdigest("a") }
    )
    assert_equal false, duplicate_key.fetch("fresh")
    assert_includes duplicate_key.fetch("invalid_artifacts"), "duplicate_recorded_digest_key"
  end

  def test_current_implementation_requires_a_current_digest_snapshot
    query = { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 50_000 }
    bundle = base_bundle

    missing_snapshot = answer_query(query: query, spec_bundle: bundle)
    assert_equal "evidence_freshness_unknown", missing_snapshot.fetch("status")
    assert_nil missing_snapshot.fetch("answer")
    refute G.answerable_response?(missing_snapshot)

    missing_current_artifact = answer_query(query: query, spec_bundle: bundle, current_digests: {})
    assert_equal "evidence_stale", missing_current_artifact.fetch("status")
    assert_nil missing_current_artifact.fetch("answer")

    %w[source_sha256 spec_sha256].each do |required_key|
      incomplete_snapshot = bundle.fetch("artifact_digests").reject { |key, _value| key == required_key }
      missing_artifact = answer_query(query: query,
                                      spec_bundle: bundle.merge("artifact_digests" => incomplete_snapshot),
                                      current_digests: incomplete_snapshot)
      assert_equal "evidence_freshness_unknown", missing_artifact.fetch("status")
      assert_nil missing_artifact.fetch("answer")
      assert_equal [required_key], missing_artifact.fetch("missing_required_artifacts")
    end
  end

  def test_underspecified_candidates_return_distinguishing_example_and_pr_diff_detects_change
    discount_bundle = base_bundle(
      "covered_observed_targets" => ["discounted_price"],
      "precondition_fn" => ->(inp) { inp.is_a?(Hash) && inp["price"] >= 0 },
      "candidates" => [
        { "id" => "A", "eval" => ->(inp) { (inp["price"] * (100 - inp["rate"])) / 100 } },
        { "id" => "B", "eval" => ->(inp) { inp["price"] - ((inp["price"] * inp["rate"]) / 100) } }
      ]
    )

    # Disagreement on (101, 10) -> underspecified with distinguishing example
    r_und = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "discounted_price", "input" => { "price" => 101, "rate" => 10 } },
      spec_bundle: discount_bundle
    )
    assert_equal "underspecified", r_und["status"]
    assert_nil r_und["answer"]
    assert_equal 90, r_und.dig("distinguishing_example", "candidate_outputs", 0, "output")
    assert_equal 91, r_und.dig("distinguishing_example", "candidate_outputs", 1, "output")

    # PR diff between <= 100_000 and < 100_000 at 100_000
    diff_bundle = base_bundle(
      "base_eval_fn" => ->(x) { x >= 0 && x <= 100_000 },
      "head_eval_fn" => ->(x) { x >= 0 && x < 100_000 },
      "base_correspondence_verified" => true,
      "head_correspondence_verified" => true
    )
    r_diff = answer_query(
      query: { "question_kind" => "pr_diff", "observed_target" => "approval_decision", "input" => 100_000 },
      spec_bundle: diff_bundle
    )
    assert_equal "answerable_from_spec", r_diff["status"]
    assert_equal({ "base" => true, "head" => false, "changed" => true }, r_diff["answer"])
  end

  def test_decision_table_correspondence_and_inverted_wording_rejection_and_composition
    spec_fn = ->(x) { x >= 0 && x <= 100_000 }
    rendered = G.render_decision_table_and_json(spec_id: "SPEC-AMT-1", min_inclusive: 0, max_inclusive: 100_000)
    chk = G.verify_table_correspondence(rendered_doc: rendered, spec_fn: spec_fn, min_inclusive: 0, max_inclusive: 100_000)
    assert_equal true, chk["valid"]

    # Negative: invert wording on R2 ("reject_within_limit" while result is true)
    tampered = Marshal.load(Marshal.dump(rendered))
    tampered["rows"][1]["label"] = "reject_within_limit"
    chk_bad = G.verify_table_correspondence(rendered_doc: tampered, spec_fn: spec_fn, min_inclusive: 0, max_inclusive: 100_000)
    assert_equal false, chk_bad["valid"]
    assert_includes chk_bad["errors"], "inverted_wording:R2"

    # Contract composition preserves unresolved dependencies
    comp_ok = G.compose_contracts(caller_precond_implies_callee: true, callee_postcond_implies_caller_need: true)
    assert_equal true, comp_ok["composed_verified"]
    comp_dep = G.compose_contracts(caller_precond_implies_callee: true, callee_postcond_implies_caller_need: true, unresolved_dependencies: ["external_mailer"])
    assert_equal false, comp_dep["composed_verified"]
    assert_equal ["external_mailer"], comp_dep["unresolved_dependencies"]
  end

  def unified_spec(overrides = {})
    {
      "schema_version" => G::UNIFIED_SPEC_SCHEMA_VERSION,
      "kind" => G::UNIFIED_SPEC_KIND,
      "spec_id" => "SPEC-COUNTER-01",
      "version" => "1.2.0",
      "provenance" => {
        "kind" => "human_requirement",
        "source_id" => "REQ-COUNTER-01",
        "source_sha256" => "a" * 64
      },
      "applicability" => {
        "precondition" => "state is Integer and delta is Integer",
        "input_domain" => {
          "state" => { "type" => "integer", "min" => 0 },
          "delta" => { "type" => "integer" }
        }
      },
      "exceptions" => ["negative_result_is_outside_declared_domain"],
      "inputs" => {
        "state" => { "type" => "integer" },
        "delta" => { "type" => "integer" }
      },
      "outputs" => {
        "next_state" => { "type" => "integer" }
      },
      "db_changes" => [],
      "external_side_effects" => [],
      "underspecified_regions" => [],
      "approval" => { "status" => "approved", "approver" => "domain_owner", "signature_verified" => true },
      "proof" => { "status" => "proved", "scope" => ["counter transition invariant"] },
      "execution" => { "status" => "observed", "scope" => ["finite CRuby transition probes"] },
      "decision_rows" => [
        { "row_id" => "R1", "condition" => "delta > 0", "result" => "increment", "label" => "positive_delta" },
        { "row_id" => "R2", "condition" => "delta == 0", "result" => "unchanged", "label" => "zero_delta" },
        { "row_id" => "R3", "condition" => "delta < 0", "result" => "decrement", "label" => "negative_delta" }
      ],
      "state_transitions" => [
        { "id" => "T1", "from" => "stable", "event" => "apply_positive", "guard" => "delta > 0",
          "to" => "stable", "effects" => ["counter_increment"] },
        { "id" => "T2", "from" => "stable", "event" => "apply_negative", "guard" => "delta < 0",
          "to" => "stable", "effects" => ["counter_decrement"] }
      ]
    }.merge(overrides)
  end

  def test_unified_versioned_spec_schema_requires_every_field_and_rejects_unknown_approval
    spec = unified_spec
    assert_equal true, G.validate_unified_spec(spec)["valid"]

    normalized = G.normalize_unified_spec(spec)
    assert_equal "SPEC-COUNTER-01", normalized["spec_id"]
    assert_equal "1.2.0", normalized["version"]
    %w[provenance applicability exceptions inputs outputs db_changes external_side_effects
       underspecified_regions approval proof execution].each do |key|
      assert normalized.key?(key), "normalized unified spec must keep #{key}"
    end

    missing_db = unified_spec.reject { |key, _value| key == "db_changes" }
    db_check = G.validate_unified_spec(missing_db)
    assert_equal false, db_check["valid"]
    assert db_check["errors"].any? { |error| error.include?("db_changes") }

    missing_side_effects = unified_spec.reject { |key, _value| key == "external_side_effects" }
    side_check = G.validate_unified_spec(missing_side_effects)
    assert_equal false, side_check["valid"]
    assert side_check["errors"].any? { |error| error.include?("external_side_effects") }

    missing_version = unified_spec("version" => "")
    assert_equal false, G.validate_unified_spec(missing_version)["valid"]

    missing_provenance = unified_spec("provenance" => {})
    assert_equal false, G.validate_unified_spec(missing_provenance)["valid"]

    bad_version = unified_spec("schema_version" => 99)
    assert_equal false, G.validate_unified_spec(bad_version)["valid"]

    # Unknown proof-search status is never allowed to be approved.
    unknown_proof = unified_spec(
      "approval" => { "status" => "approved" },
      "proof" => { "status" => "unknown", "scope" => ["unresolved proof search"] }
    )
    unknown_check = G.validate_unified_spec(unknown_proof)
    assert_equal false, unknown_check["valid"]
    assert unknown_check["errors"].any? { |error| error.include?("approved_spec_with_unacceptable_proof_status") }
    assert_equal "unknown_proof_search", G.unified_spec_approval_status(unknown_proof)
    assert_raises(G::InvalidSpec) { G.normalize_unified_spec(unknown_proof) }

    unknown_unapproved = unified_spec(
      "approval" => { "status" => "unapproved" },
      "proof" => { "status" => "proof_search_unknown", "scope" => ["unresolved proof search"] }
    )
    assert_equal true, G.validate_unified_spec(unknown_unapproved)["valid"]
    assert_equal "unapproved", G.unified_spec_approval_status(unknown_unapproved)

    approved_with_null_search = unified_spec(
      "approval" => { "status" => "approved" },
      "proof" => { "status" => "proved", "scope" => ["bounded theorem"], "proof_search_status" => nil }
    )
    assert_equal false, G.validate_unified_spec(approved_with_null_search)["valid"]
    assert_equal "unknown_proof_search", G.unified_spec_approval_status(approved_with_null_search)
  end

  def test_unified_spec_validates_and_binds_structured_runtime_validation_requests
    runtime = {
      "kind" => "rails_formal_version_space_request",
      "expressions" => ["admin", "admin and active"],
      "rows" => [
        { "values" => { "admin" => false, "active" => true }, "result" => false },
        { "values" => { "admin" => true, "active" => true }, "result" => true }
      ],
      "runtime_arguments" => %w[admin active],
      "witness_adapter" => {
        "kind" => "active_record_create", "model" => "ApprovalRequest",
        "attribute_map" => {},
        "attributes" => { "tenant_key" => "one", "requester_id" => 1, "amount" => 10, "status" => "pending" }
      }
    }
    spec = unified_spec("runtime_validation" => runtime)

    assert_equal true, G.validate_unified_spec(spec)["valid"], G.validate_unified_spec(spec)["errors"].inspect
    normalized = G.normalize_unified_spec(spec)
    assert_equal runtime, normalized.fetch("runtime_validation")
    assert_equal G.unified_spec_digest(spec), Digest::SHA256.hexdigest(JSON.generate(normalized))
    assert_equal true, G.verify_unified_render(spec: spec, rendered: G.render_unified_spec(spec))["valid"]

    malformed = Marshal.load(Marshal.dump(spec))
    malformed["runtime_validation"]["witness_adapter"]["attribute_map"] = { "amount" => "missing" }
    invalid = G.validate_unified_spec(malformed)
    assert_equal false, invalid["valid"]
    assert invalid["errors"].any? { |error| error.include?("attribute_map") }
  end

  def test_unified_spec_deterministically_renders_human_short_text_decision_table_state_transitions_and_machine_json
    spec = unified_spec
    first = G.render_unified_spec(spec)
    second = G.render_unified_spec(spec)
    assert_equal first, second
    assert_equal G::UNIFIED_RENDER_SCHEMA_VERSION, first["schema_version"]
    assert_equal "SPEC-COUNTER-01", first["spec_id"]
    assert_equal "1.2.0", first["spec_version"]
    assert_includes first["human_short_text"], "SPEC-COUNTER-01 v1.2.0"
    assert_includes first["human_short_text"], "state is Integer and delta is Integer"
    assert_includes first["human_short_text"], "DB changes: none"
    assert_includes first["human_short_text"], "external side effects: none"
    assert_includes first["human_short_text"], "State transitions: stable --apply_positive--> stable"
    assert_equal 3, first.dig("decision_table", "row_count")
    assert_includes first.dig("decision_table", "markdown"), "| R1 | `delta > 0` | `increment` | positive_delta |"
    assert_equal 2, first.dig("state_transition", "transition_count")
    assert_includes first.dig("state_transition", "markdown"), "apply_negative"
    assert_includes first.dig("state_transition", "mermaid"), "stable --> stable: apply_positive [delta > 0]"
    assert_equal G.normalize_unified_spec(spec), first["machine_json"]
    assert_equal G.unified_spec_digest(spec), first["input_spec_sha256"]

    check = G.verify_unified_render(spec: spec, rendered: first)
    assert_equal true, check["valid"], check["errors"].inspect

    # Changing the typed specification deterministically changes every rendered form.
    changed_spec = unified_spec("applicability" => {
      "precondition" => "state is Integer and delta is Integer with state >= 10",
      "input_domain" => { "state" => { "type" => "integer", "min" => 10 } }
    })
    changed = G.render_unified_spec(changed_spec)
    refute_equal first["render_sha256"], changed["render_sha256"]
    refute_equal first["human_short_text"], changed["human_short_text"]
    refute_equal first["machine_json"], changed["machine_json"]

    # Negative: reversed/tampered human wording is rejected against the typed spec.
    tampered_text = Marshal.load(Marshal.dump(first))
    tampered_text["human_short_text_ja"] = "反転した説明: 外部副作用を送信する。"
    tampered_text["human_short_text"] = "Reversed explanation that claims external side effects are sent."
    bad_text_check = G.verify_unified_render(spec: spec, rendered: tampered_text)
    assert_equal false, bad_text_check["valid"]
    assert_includes bad_text_check["errors"], "human_short_text_mismatch"
    assert_includes bad_text_check["errors"], "human_short_text_reversal_or_tamper_rejected"

    tampered_row = Marshal.load(Marshal.dump(first))
    tampered_row["decision_table"]["rows"][0]["label"] = "negative_delta"
    bad_row_check = G.verify_unified_render(spec: spec, rendered: tampered_row)
    assert_equal false, bad_row_check["valid"]
    assert_includes bad_row_check["errors"], "decision_table_mismatch"
  end

  def test_unknown_proof_search_status_is_distinct_from_false_true_and_never_answerable
    bundle = base_bundle

    r_unknown = answer_query(
      query: { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle.merge("proof_search_status" => "unknown"),
      current_digests: bundle["artifact_digests"]
    )
    assert_equal "proof_search_unknown", r_unknown["status"]
    assert_equal G::STATUS_LABELS_JA.fetch("proof_search_unknown"), r_unknown["status_label_ja"]
    assert_nil r_unknown["answer"]
    assert_equal true, r_unknown["distinct_from_boolean"]
    assert_equal false, G.answerable_response?(r_unknown)

    r_false = answer_query(
      query: { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => -1 },
      spec_bundle: bundle,
      current_digests: bundle["artifact_digests"]
    )
    assert_equal "answerable_from_spec", r_false["status"]
    assert_equal false, r_false["answer"]
    refute_equal r_false["status"], r_unknown["status"]

    r_true = answer_query(
      query: { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle,
      current_digests: bundle["artifact_digests"]
    )
    assert_equal true, r_true["answer"]
    refute_equal r_unknown["answer"], r_true["answer"]

    r_timeout = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle.merge("proof_search_status" => "timeout")
    )
    assert_equal "proof_search_unknown", r_timeout["status"]
    assert_nil r_timeout["answer"]

    [nil, "  "].each do |malformed_status|
      malformed = answer_query(
        query: { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 50_000 },
        spec_bundle: bundle.merge("proof_search_status" => malformed_status)
      )
      assert_equal "proof_search_unknown", malformed["status"]
      assert_nil malformed["answer"]
    end
    contradictory_bundle = answer_query(
      query: { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle.merge("proof_search_status" => "proved", "proof_search" => "refuted")
    )
    assert_equal "proof_search_unknown", contradictory_bundle["status"]
    assert_equal true, contradictory_bundle["conflicting_proof_search_statuses"]
    assert_nil contradictory_bundle["answer"]

    candidate_unknown = bundle.merge(
      "candidates" => [{ "id" => "unknown_candidate", "proof_status" => "unknown", "eval" => ->(_x) { false } }]
    )
    r_candidate = answer_query(
      query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: candidate_unknown
    )
    assert_equal "proof_search_unknown", r_candidate["status"]
    assert_nil r_candidate["answer"]
    assert_equal ["unknown_candidate"], r_candidate["unknown_candidate_ids"]

    [
      { "id" => "null_status", "proof_status" => nil, "eval" => ->(_x) { true } },
      { "id" => "null_nested_status", "proof_search_status" => { "status" => nil }, "eval" => ->(_x) { true } },
      { "id" => "blank_nested_status", "proof_search_status" => { "status" => " " }, "eval" => ->(_x) { true } },
      { "id" => "conflicting_status", "proof_status" => "proved", "proof_search_status" => "unknown",
        "eval" => ->(_x) { true } },
      { "id" => "opposed_status", "proof_status" => "proved", "proof_search_status" => "refuted",
        "eval" => ->(_x) { true } }
    ].each do |candidate|
      malformed = answer_query(
        query: { "question_kind" => "business_norm", "observed_target" => "approval_decision", "input" => 50_000 },
        spec_bundle: bundle.merge("candidates" => [candidate])
      )
      assert_equal "proof_search_unknown", malformed["status"]
      assert_nil malformed["answer"]
      assert_equal [candidate.fetch("id")], malformed["unknown_candidate_ids"]
      expected_conflicts = candidate.fetch("id") == "opposed_status" ? ["opposed_status"] : []
      assert_equal expected_conflicts, malformed["conflicting_candidate_ids"]
    end

    r_proved = answer_query(
      query: { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 50_000 },
      spec_bundle: bundle.merge("proof_search_status" => "proved"),
      current_digests: bundle["artifact_digests"]
    )
    assert_equal "answerable_from_spec", r_proved["status"]
    assert_equal true, r_proved["answer"]
  end

  def test_refuted_candidates_are_not_evaluated_or_used_for_answers
    evaluated = false
    refuted = { "id" => "refuted_candidate", "proof_status" => false, "eval" => ->(_input) { evaluated = true; true } }
    query = { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 1 }

    no_candidate = answer_query(query: query, spec_bundle: base_bundle("candidates" => [refuted]))
    assert_equal "unsupported", no_candidate.fetch("status")
    assert_nil no_candidate.fetch("answer")
    assert_equal ["refuted_candidate"], no_candidate.fetch("refuted_candidate_ids")
    assert_equal false, evaluated

    surviving = { "id" => "surviving_candidate", "eval" => ->(_input) { false } }
    bundle = base_bundle("candidates" => [refuted, surviving])
    answer = answer_query(query: query, spec_bundle: bundle, current_digests: bundle.fetch("artifact_digests"))
    assert_equal "answerable_from_spec", answer.fetch("status")
    assert_equal false, answer.fetch("answer")
    assert_equal false, evaluated

    %w[refuted disproved unsat false].each do |proof_status|
      rejected = answer_query(
        query: query,
        spec_bundle: base_bundle("candidates" => [
          { "id" => proof_status, "proof_status" => proof_status, "eval" => ->(_input) { evaluated = true; true } }
        ])
      )
      assert_equal "unsupported", rejected.fetch("status"), proof_status
      assert_nil rejected.fetch("answer")
      assert_equal false, evaluated
    end

    refuted_bundle = answer_query(query: query, spec_bundle: base_bundle("proof_search_status" => false))
    assert_equal "unsupported", refuted_bundle.fetch("status")
    assert_nil refuted_bundle.fetch("answer")
    assert_equal "refuted", refuted_bundle.fetch("proof_search_status")
  end

  def test_malformed_candidates_are_rejected_without_execution
    query = { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 1 }
    malformed = answer_query(query: query, spec_bundle: base_bundle("candidates" => ["invalid row"]))

    assert_equal "unsupported", malformed.fetch("status")
    assert_nil malformed.fetch("answer")
    assert_equal 1, malformed.fetch("malformed_candidate_count")
    assert_includes malformed.fetch("out_of_scope"), "malformed_candidate_artifact"
  end

  def test_precondition_and_candidate_evaluation_exceptions_fail_closed
    query = { "question_kind" => "current_implementation", "observed_target" => "approval_decision", "input" => 1 }
    precondition_calls = 0
    precondition_failure = answer_query(
      query: query,
      spec_bundle: base_bundle("precondition_fn" => ->(_input) { precondition_calls += 1; raise "private detail" })
    )
    assert_equal "unsupported", precondition_failure.fetch("status")
    assert_nil precondition_failure.fetch("answer")
    assert_equal "RuntimeError", precondition_failure.fetch("precondition_error_class")
    assert_equal 1, precondition_calls
    refute_includes precondition_failure.to_json, "private detail"

    candidate_failure = answer_query(
      query: query,
      spec_bundle: base_bundle("candidates" => [
        { "id" => "throws", "eval" => ->(_input) { raise "private detail" } }
      ])
    )
    assert_equal "unsupported", candidate_failure.fetch("status")
    assert_nil candidate_failure.fetch("answer")
    assert_equal "RuntimeError", candidate_failure.fetch("candidate_evaluation_error_class")
    refute_includes candidate_failure.to_json, "private detail"

    candidate_called = false
    malformed_precondition = answer_query(
      query: query,
      spec_bundle: base_bundle(
        "precondition_fn" => ->(_input) { "yes" },
        "candidates" => [{ "id" => "must_not_run", "eval" => ->(_input) { candidate_called = true; true } }]
      )
    )
    assert_equal "unsupported", malformed_precondition.fetch("status")
    assert_nil malformed_precondition.fetch("answer")
    assert_includes malformed_precondition.fetch("out_of_scope"), "malformed_precondition_result"
    assert_equal false, candidate_called
  end

  def test_pr_diff_evaluator_exceptions_fail_closed_without_exposing_messages
    query = { "question_kind" => "pr_diff", "observed_target" => "approval_decision", "input" => 1 }
    ["base", "head"].each do |failing_side|
      bundle = base_bundle(
        "base_eval_fn" => failing_side == "base" ? ->(_input) { raise "private base detail" } : ->(_input) { true },
        "head_eval_fn" => failing_side == "head" ? ->(_input) { raise "private head detail" } : ->(_input) { false },
        "base_correspondence_verified" => true,
        "head_correspondence_verified" => true
      )

      response = answer_query(query: query, spec_bundle: bundle)
      assert_equal "unsupported", response.fetch("status")
      assert_nil response.fetch("answer")
      assert_equal "RuntimeError", response.fetch("pr_diff_evaluation_error_class")
      assert_includes response.fetch("out_of_scope"), "pr_diff_evaluation_failed"
      refute_includes response.to_json, "private #{failing_side} detail"
    end
  end

  def test_pr_diff_requires_strict_correspondence_flags_callable_evaluators_and_non_nil_outputs
    query = { "question_kind" => "pr_diff", "observed_target" => "approval_decision", "input" => 1 }
    valid = {
      "base_eval_fn" => ->(_input) { true },
      "head_eval_fn" => ->(_input) { false },
      "base_correspondence_verified" => true,
      "head_correspondence_verified" => true
    }

    ["yes", 1].each do |flag|
      response = answer_query(query: query, spec_bundle: base_bundle(valid.merge("head_correspondence_verified" => flag)))
      assert_equal "unsupported", response.fetch("status")
      assert_nil response.fetch("answer")
      assert_includes response.fetch("out_of_scope"), "missing_base_or_head_correspondence"
    end

    not_callable = answer_query(query: query, spec_bundle: base_bundle(valid.merge("base_eval_fn" => true)))
    assert_equal "unsupported", not_callable.fetch("status")
    assert_nil not_callable.fetch("answer")

    nil_output = answer_query(query: query, spec_bundle: base_bundle(valid.merge("head_eval_fn" => ->(_input) { nil })))
    assert_equal "unsupported", nil_output.fetch("status")
    assert_nil nil_output.fetch("answer")
    assert_equal "TypeError", nil_output.fetch("pr_diff_evaluation_error_class")
  end

  def test_pr_diff_stale_source_or_spec_digest_blocks_both_revision_evaluators
    base_calls = 0
    head_calls = 0
    bundle = base_bundle(
      "base_eval_fn" => ->(_input) { base_calls += 1; true },
      "head_eval_fn" => ->(_input) { head_calls += 1; false },
      "base_correspondence_verified" => true,
      "head_correspondence_verified" => true
    )
    query = { "question_kind" => "pr_diff", "observed_target" => "approval_decision", "input" => 1 }

    %w[source_sha256 spec_sha256].each do |digest_key|
      changed_digests = bundle.fetch("artifact_digests").merge(digest_key => Digest::SHA256.hexdigest("mutated #{digest_key}"))
      response = answer_query(query: query, spec_bundle: bundle, current_digests: changed_digests)

      assert_equal "evidence_stale", response.fetch("status")
      assert_nil response.fetch("answer")
      assert_equal [digest_key], response.fetch("stale_artifacts")
      assert_equal 0, base_calls
      assert_equal 0, head_calls
    end
  end

  def test_point_observations_answer_only_the_exact_recorded_input
    bundle = base_bundle(
      "precondition_fn" => nil,
      "point_observations" => [{ "observation_id" => "runtime-1", "input" => { "amount" => 5 }, "output" => true }]
    )
    exact_query = { "question_kind" => "point_observation", "observed_target" => "approval_decision", "input" => { "amount" => 5 } }
    exact = answer_query(query: exact_query, spec_bundle: bundle, current_digests: bundle.fetch("artifact_digests"))
    assert_equal "observed_for_this_input_only", exact.fetch("status")
    assert_equal true, exact.fetch("answer")
    assert_equal ["runtime-1"], exact.fetch("evidence")

    nearby = answer_query(
      query: exact_query.merge("input" => { "amount" => 6 }),
      spec_bundle: bundle,
      current_digests: bundle.fetch("artifact_digests")
    )
    assert_equal "unsupported", nearby.fetch("status")
    assert_nil nearby.fetch("answer")
    assert_includes nearby.fetch("out_of_scope"), "unrecorded_input"
  end

  def test_point_observation_evidence_must_have_complete_unique_identity
    valid = { "observation_id" => "runtime-1", "input" => 5, "output" => true }
    malformed_rows = [
      [nil],
      [valid.reject { |key, _value| key == "output" }],
      [valid.reject { |key, _value| key == "observation_id" }],
      [valid, valid.dup]
    ]

    malformed_rows.each do |observations|
      response = answer_query(
        query: { "question_kind" => "point_observation", "observed_target" => "approval_decision", "input" => 5 },
        spec_bundle: base_bundle("precondition_fn" => nil, "point_observations" => observations)
      )
      assert_equal "unsupported", response.fetch("status")
      assert_nil response.fetch("answer")
      assert_includes response.fetch("out_of_scope"), "malformed_point_observation_evidence"
      refute G.answerable_response?(response)
    end

    contradictory = answer_query(
      query: { "question_kind" => "point_observation", "observed_target" => "approval_decision", "input" => 5 },
      spec_bundle: base_bundle(
        "precondition_fn" => nil,
        "point_observations" => [valid, valid.merge("observation_id" => "runtime-2", "output" => false)]
      )
    )
    assert_equal "contradictory", contradictory.fetch("status")
    assert_nil contradictory.fetch("answer")
    assert_equal %w[runtime-1 runtime-2], contradictory.fetch("evidence")
    refute G.answerable_response?(contradictory)
  end

  def contract(id, overrides = {})
    {
      "id" => id,
      "version" => "1.0.0",
      "precondition" => "(x >= 0)",
      "guarantee" => "(x >= 0)",
      "conclusion" => "(x >= 0)",
      "formal" => {
        "precondition" => { "ge" => [{ "var" => "x" }, { "int" => 0 }] },
        "guarantee" => { "ge" => [{ "var" => "x" }, { "int" => 0 }] },
        "conclusion" => { "ge" => [{ "var" => "x" }, { "int" => 0 }] }
      },
      "db_changes" => ["db:read"],
      "external_side_effects" => []
    }.merge(overrides)
  end

  def contract_graph(overrides = {})
    child = contract("child")
    parent = contract("parent")
    edge = {
      "id" => "E1",
      "parent" => "parent",
      "child" => "child",
      "parent_precondition_implies_child_requirement" => true,
      "child_guarantee_implies_parent_conclusion" => true,
      "child_contract_sha256" => G.contract_sha256(child),
      "unresolved_dependencies" => []
    }
    {
      "schema_version" => G::CONTRACT_GRAPH_SCHEMA_VERSION,
      "kind" => G::CONTRACT_GRAPH_KIND,
      "root_id" => "parent",
      "formal_context" => { "variables" => { "x" => "Int" } },
      "contracts" => [parent, child],
      "edges" => [edge]
    }.merge(overrides)
  end

  def prepare_model_replay_app(dir)
    app = File.join(dir, "app")
    FileUtils.mkdir_p(File.join(app, "config"))
    example = File.join(REPO_ROOT, "rails_example")
    %w[Gemfile Gemfile.lock].each { |name| FileUtils.cp(File.join(example, name), app) }
    File.write(File.join(app, "config", "environment.rb"), "class Shipment; end\n")
    app
  end

  def build_model_replay_report(app)
    manifest = RailsFormal::RuntimeSourceManifest.build(app)
    tool = File.join(REPO_ROOT, "tools", "replay_model_rules.rb")
    library = File.join(REPO_ROOT, "lib", "rails_formal", "active_record_rule_replay.rb")
    report = {
      "kind" => "active_record_application_replay",
      "status" => "matched_on_probes",
      "application_verification" => "incomplete",
      "models" => [],
      "runtime_evidence_provenance" => {
        "tracked_source_scope" => ["Gemfile", "Gemfile.lock"] + RailsFormal::RuntimeSourceManifest::TRACKED_PATTERNS,
        "application_source_manifest" => manifest,
        "application_source_manifest_sha256" => Digest::SHA256.hexdigest(JSON.generate(manifest)),
        "runtime_dependency_manifest" => RailsFormal::RuntimeSourceManifest.dependency_manifest(app),
        "replay_tool_sha256" => Digest::SHA256.file(tool).hexdigest,
        "replay_library_sha256" => Digest::SHA256.file(library).hexdigest,
        "ruby_version" => RUBY_VERSION,
        "gemfile_lock_present" => true,
        "gemfile_lock_sha256" => Digest::SHA256.file(File.join(app, "Gemfile.lock")).hexdigest,
        "toolchain_reproducibility" => "lockfile_bound"
      }
    }
    report.fetch("runtime_evidence_provenance")["replay_report_payload_sha256"] =
      RailsFormal::RuntimeSourceManifest.report_payload_sha256(report)
    report
  end

  def test_parent_child_contract_graph_positive_negative_side_effects_and_child_change_invalidation
    graph = contract_graph
    report = G.verify_contract_graph(graph)
    assert_equal "verified", report["status"], report.inspect
    assert_equal true, report["valid"]
    assert_equal true, report["schema_valid"]
    assert_equal "declared_contract_implications_only", report.fetch("proof_scope")
    assert_equal "unknown", report.fetch("runtime_semantic_binding")
    assert_equal "lean_checked", report.dig("edges", 0, "implication_verification", "status")
    assert_equal "unknown", report.dig("edges", 0, "runtime_semantic_binding")
    finite_execution = contract_graph
    finite_execution.fetch("contracts").last["execution"] = { "status" => "passed", "scope" => "finite_runtime_probes" }
    finite_execution.fetch("edges").first["child_contract_sha256"] = G.contract_sha256(finite_execution.fetch("contracts").last)
    finite_execution_report = G.verify_contract_graph(finite_execution)
    assert_equal "verified", finite_execution_report.fetch("status")
    assert_equal "lean_checked", finite_execution_report.dig("edges", 0, "implication_verification", "status")
    assert_equal [{ "contract_id" => "child", "declared_status" => "passed",
                    "verification_status" => "not_revalidated", "formal_binding" => "unknown" }],
                 finite_execution_report.fetch("execution_evidence")
    assert_equal "unknown", finite_execution_report.fetch("runtime_semantic_binding")
    assert_equal [[], []], report.dig("edges", 0, "implication_verification", "axiom_dependencies").values
    assert_empty report["unlisted_side_effects"]
    assert_empty report["invalidated_parents"]
    assert_empty report["unresolved_dependencies"]
    assert_includes report["reachable_paths"], %w[parent child]

    malformed_schema = contract_graph
    malformed_schema.fetch("contracts").first.delete("formal")
    malformed_schema_report = G.verify_contract_graph(malformed_schema)
    assert_equal false, malformed_schema_report["schema_valid"]
    assert_equal "invalid", malformed_schema_report["status"]
    assert_match(/formal must contain/, malformed_schema_report.fetch("schema_errors").join(" "))

    extra_field = contract_graph
    extra_field["proof_claim"] = true
    extra_field_report = G.verify_contract_graph(extra_field)
    assert_equal false, extra_field_report.fetch("schema_valid")
    assert_includes extra_field_report.fetch("schema_errors"), "unexpected contract graph field proof_claim"

    division_ast = contract_graph
    division = { "ge" => [{ "div" => [{ "var" => "x" }, { "int" => 2 }] }, { "int" => 0 }] }
    division_ast.fetch("contracts").each do |item|
      item["formal"]["precondition"] = division
      item["precondition"] = "((x / 2) >= 0)"
    end
    division_ast.fetch("edges").first["child_contract_sha256"] = G.contract_sha256(division_ast.fetch("contracts").last)
    division_report = G.verify_contract_graph(division_ast)
    assert_equal true, division_report.fetch("schema_valid")
    assert_equal "verified", division_report.fetch("status"), division_report.inspect
    assert_equal "lean_checked", division_report.dig("edges", 0, "implication_verification", "status")

    [-2, 0].each do |divisor|
      unsupported_divisor = Marshal.load(Marshal.dump(division_ast))
      expression = { "ge" => [{ "div" => [{ "var" => "x" }, { "int" => divisor }] }, { "int" => 0 }] }
      unsupported_divisor.fetch("contracts").each do |item|
        item["formal"]["precondition"] = expression
        item["precondition"] = "((x / #{divisor}) >= 0)"
      end
      unsupported_divisor.fetch("edges").first["child_contract_sha256"] = G.contract_sha256(unsupported_divisor.fetch("contracts").last)
      unsupported_report = G.verify_contract_graph(unsupported_divisor)
      assert_equal true, unsupported_report.fetch("schema_valid")
      assert_equal "proof_search_unknown", unsupported_report.fetch("status")
      assert_equal "formal_obligation_ast_unsupported",
                   unsupported_report.dig("edges", 0, "implication_verification", "reason")
    end

    variable_divisor = Marshal.load(Marshal.dump(division_ast))
    variable_division = { "ge" => [{ "div" => [{ "var" => "x" }, { "var" => "y" }] }, { "int" => 0 }] }
    variable_divisor["formal_context"]["variables"]["y"] = "Int"
    variable_divisor.fetch("contracts").each do |item|
      item["formal"]["precondition"] = variable_division
      item["precondition"] = "((x / y) >= 0)"
    end
    variable_divisor.fetch("edges").first["child_contract_sha256"] = G.contract_sha256(variable_divisor.fetch("contracts").last)
    variable_report = G.verify_contract_graph(variable_divisor)
    assert_equal "proof_search_unknown", variable_report.fetch("status")

    undeclared = Marshal.load(Marshal.dump(division_ast))
    undeclared_formula = { "ge" => [{ "var" => "z" }, { "int" => 0 }] }
    undeclared.fetch("contracts").each do |item|
      item["formal"]["precondition"] = undeclared_formula
      item["precondition"] = "(z >= 0)"
    end
    undeclared.fetch("edges").first["child_contract_sha256"] = G.contract_sha256(undeclared.fetch("contracts").last)
    undeclared_report = G.verify_contract_graph(undeclared)
    assert_equal true, undeclared_report.fetch("schema_valid")
    assert_equal "proof_search_unknown", undeclared_report.fetch("status")

    wrong_types = Marshal.load(Marshal.dump(division_ast))
    ill_typed_formula = { "and" => [{ "int" => 1 }, { "int" => 2 }] }
    wrong_types.fetch("contracts").each do |item|
      item["formal"]["precondition"] = ill_typed_formula
      item["precondition"] = "(1 and 2)"
    end
    wrong_types.fetch("edges").first["child_contract_sha256"] = G.contract_sha256(wrong_types.fetch("contracts").last)
    wrong_types_report = G.verify_contract_graph(wrong_types)
    assert_equal true, wrong_types_report.fetch("schema_valid")
    assert_equal "proof_search_unknown", wrong_types_report.fetch("status")

    cyclic = contract_graph
    cyclic["edges"] << {
      "id" => "E2", "parent" => "child", "child" => "parent",
      "parent_precondition_implies_child_requirement" => true,
      "child_guarantee_implies_parent_conclusion" => true,
      "child_contract_sha256" => G.contract_sha256(cyclic.fetch("contracts").first),
      "unresolved_dependencies" => []
    }
    cyclic_report = G.verify_contract_graph(cyclic)
    assert_equal "invalid", cyclic_report.fetch("status")
    assert_equal true, cyclic_report.fetch("cycle_detected")
    assert_includes cyclic_report.fetch("hard_errors"), "contract graph contains a cycle"
    assert_includes cyclic_report.fetch("hard_errors"), "contract_graph_cycle_detected:parent->child->parent"

    unknown_root_report = G.verify_contract_graph(contract_graph("root_id" => "missing"))
    assert_equal "invalid", unknown_root_report.fetch("status")
    assert_includes unknown_root_report.fetch("hard_errors"), "contract graph root is unknown"

    disconnected = contract_graph.merge("contracts" => contract_graph.fetch("contracts") + [contract("orphan")])
    disconnected_report = G.verify_contract_graph(disconnected)
    assert_equal "invalid", disconnected_report.fetch("status")
    assert_equal ["orphan"], disconnected_report.fetch("unreachable_contract_ids")
    assert disconnected_report.fetch("hard_errors").any? { |error| error.include?("unreachable from root") }

    prose_mismatch = contract_graph
    prose_mismatch["contracts"][0]["conclusion"] = "x > 100"
    prose_mismatch_report = G.verify_contract_graph(prose_mismatch)
    assert_equal "proof_search_unknown", prose_mismatch_report.fetch("status")
    assert_equal "formal_contract_text_binding_mismatch",
                 prose_mismatch_report.dig("edges", 0, "implication_verification", "reason")

    subtree = G.contracts_under_root(graph, root_id: "parent", max_depth: 1)
    assert_equal %w[parent child], subtree["contracts"].map { |item| item["id"] }
    assert_equal false, subtree["truncated"]
    leaf = G.contracts_under_root(graph, root_id: "child", max_depth: 0)
    assert_equal ["child"], leaf["contracts"].map { |item| item["id"] }

    bad_precond = contract_graph
    bad_precond["contracts"][1].dig("formal", "precondition")["ge"][1]["int"] = 1
    bad_precond["contracts"][1]["precondition"] = "(x >= 1)"
    bad_precond["edges"][0]["child_contract_sha256"] = G.contract_sha256(bad_precond.fetch("contracts")[1])
    precond_report = G.verify_contract_graph(bad_precond)
    assert_equal "proof_search_unknown", precond_report["status"]
    assert_equal false, precond_report["valid"]
    assert precond_report["unknown_proof_search"].any? { |error| error.include?("proof_search_unknown_parent_precondition_implies_child_requirement") }

    bad_post = contract_graph
    bad_post["contracts"][0].dig("formal", "conclusion")["ge"][1]["int"] = 1
    bad_post["contracts"][0]["conclusion"] = "(x >= 1)"
    post_report = G.verify_contract_graph(bad_post)
    assert_equal "proof_search_unknown", post_report["status"]
    assert_equal false, post_report["valid"]
    assert post_report["unknown_proof_search"].any? { |error| error.include?("proof_search_unknown_child_guarantee_implies_parent_conclusion") }

    unknown = contract_graph
    unknown["edges"][0]["child_guarantee_implies_parent_conclusion"] = "unknown"
    unknown_report = G.verify_contract_graph(unknown)
    assert_equal "verified", unknown_report["status"]
    assert_equal true, unknown_report["valid"]
    assert_equal "lean_checked", unknown_report.dig("edges", 0, "implication_verification", "status")

    unlisted_graph = contract_graph
    unlisted_graph["contracts"][1]["external_side_effects"] = ["email:send"]
    unlisted_graph["edges"][0]["child_contract_sha256"] = G.contract_sha256(unlisted_graph["contracts"][1])
    unlisted_report = G.verify_contract_graph(unlisted_graph)
    assert_equal "invalid", unlisted_report["status"]
    assert_equal false, unlisted_report["valid"]
    assert unlisted_report["errors"].any? { |error| error.include?("unlisted_side_effect:parent->child:email:send") }
    assert_equal [{ "parent" => "parent", "child" => "child", "effect" => "email:send" }], unlisted_report["unlisted_side_effects"]

    unresolved_graph = contract_graph
    unresolved_graph["edges"][0]["unresolved_dependencies"] = ["external_mailer"]
    unresolved_report = G.verify_contract_graph(unresolved_graph)
    assert_equal false, unresolved_report["valid"]
    assert_equal [{ "parent" => "parent", "child" => "child", "dependency" => "external_mailer" }],
                 unresolved_report["unresolved_dependencies"]

    # Child change: mutate child contract while retaining the old child digest.
    changed_child = contract_graph
    changed_child["contracts"][1]["guarantee"] = "child guarantee changed after parent composition"
    changed_report = G.verify_contract_graph(changed_child)
    assert_equal "evidence_stale", changed_report["status"], changed_report.inspect
    assert_equal false, changed_report["valid"]
    assert_includes changed_report["invalidated_parents"], "parent"
    assert changed_report["stale_children"].any? { |row| row["child"] == "child" }
    assert changed_report["errors"].any? { |error| error.include?("child_contract_changed:child") }

    # External current digest change also invalidates the parent without editing the graph.
    external_digest_report = G.verify_contract_graph(graph, current_digests: { "child" => "f" * 64 })
    assert_equal "evidence_stale", external_digest_report["status"]
    assert_includes external_digest_report["invalidated_parents"], "parent"

    malformed_digest_report = G.verify_contract_graph(graph, current_digests: { "child" => "not-a-digest" })
    assert_equal "invalid", malformed_digest_report.fetch("status")
    assert_includes malformed_digest_report.fetch("hard_errors"),
                    'current digest for "child" must be a lowercase SHA-256'
    unknown_digest_report = G.verify_contract_graph(graph, current_digests: { "orphan" => "f" * 64 })
    assert_equal "invalid", unknown_digest_report.fetch("status")
    assert_includes unknown_digest_report.fetch("hard_errors"), "current digests reference unknown contracts: orphan"
    collision_digest_report = G.verify_contract_graph(graph, current_digests: { "child" => "a" * 64, child: "a" * 64 })
    assert_equal "invalid", collision_digest_report.fetch("status")
    assert_includes collision_digest_report.fetch("hard_errors"),
                    "current digest keys collide after string normalization: child"
    wrong_digest_container_report = G.verify_contract_graph(graph, current_digests: ["f" * 64])
    assert_equal "invalid", wrong_digest_container_report.fetch("status")
    assert_includes wrong_digest_container_report.fetch("hard_errors"), "current_digests must be an object"

    execution_changed = contract_graph
    execution_changed.fetch("contracts").last["execution"] = { "status" => "passed" }
    execution_changed_report = G.verify_contract_graph(execution_changed)
    assert_equal "evidence_stale", execution_changed_report.fetch("status")
    assert_includes execution_changed_report.fetch("invalidated_parents"), "parent"
  end

  def test_contract_graph_lean_implications_support_typed_proposition_variables
    graph = contract_graph
    graph["formal_context"]["variables"]["active"] = "Prop"
    proposition = { "var" => "active" }
    proposition_reflexivity = { "eq" => [proposition, proposition] }
    nonnegative = { "ge" => [{ "var" => "x" }, { "int" => 0 }] }
    graph.fetch("contracts")[0].merge!(
      "formal" => {
        "precondition" => { "and" => [proposition_reflexivity, nonnegative] },
        "guarantee" => proposition,
        "conclusion" => proposition
      },
      "precondition" => "((active == active) and (x >= 0))",
      "guarantee" => "active",
      "conclusion" => "active"
    )
    graph.fetch("contracts")[1].merge!(graph.fetch("contracts")[0].slice(
      "formal", "precondition", "guarantee", "conclusion"
    ))
    graph.fetch("edges").first["child_contract_sha256"] = G.contract_sha256(graph.fetch("contracts").last)

    report = G.verify_contract_graph(graph)

    assert_equal true, report.fetch("schema_valid"), report.inspect
    assert_equal "verified", report.fetch("status"), report.inspect
    proof = report.dig("edges", 0, "implication_verification")
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect
    assert_includes proof.fetch("lean_source"), "∀ (x : Int) (active : Prop)"
    assert_includes proof.fetch("lean_source"), "active = active"
    assert_includes proof.fetch("lean_source"), "intro x active h"

    unsupported = contract_graph
    unsupported.fetch("formal_context")["variables"]["active"] = "Float"
    unsupported_report = G.verify_contract_graph(unsupported)
    assert_equal false, unsupported_report.fetch("schema_valid")
    assert_includes unsupported_report.fetch("schema_errors"),
                    "formal_context.variables must map valid identifiers to Int, Prop, Bool, or String"

    boolean_graph = contract_graph
    boolean_graph.fetch("formal_context")["variables"]["enabled"] = "Bool"
    boolean_condition = { "eq" => [{ "var" => "enabled" }, { "bool_value" => false }] }
    boolean_graph.fetch("contracts").each do |item|
      item["formal"] = { "precondition" => boolean_condition, "guarantee" => boolean_condition,
                         "conclusion" => boolean_condition }
      item["precondition"] = "(enabled == false)"
      item["guarantee"] = "(enabled == false)"
      item["conclusion"] = "(enabled == false)"
    end
    boolean_graph.fetch("edges").first["child_contract_sha256"] =
      G.contract_sha256(boolean_graph.fetch("contracts").last)
    boolean_report = G.verify_contract_graph(boolean_graph)
    assert_equal "verified", boolean_report.fetch("status"), boolean_report.inspect
    boolean_proof = boolean_report.dig("edges", 0, "implication_verification")
    assert_equal "lean_checked", boolean_proof.fetch("status"), boolean_proof.inspect
    assert_includes boolean_proof.fetch("lean_source"), "enabled = false"

    mixed_boolean_graph = Marshal.load(Marshal.dump(boolean_graph))
    mixed_boolean_condition = { "and" => [
      { "var" => "enabled" }, { "not" => { "var" => "enabled" } }
    ] }
    mixed_boolean_graph.fetch("contracts").each do |item|
      item["formal"] = { "precondition" => mixed_boolean_condition, "guarantee" => mixed_boolean_condition,
                         "conclusion" => mixed_boolean_condition }
      item["precondition"] = "(enabled and not (enabled))"
      item["guarantee"] = "(enabled and not (enabled))"
      item["conclusion"] = "(enabled and not (enabled))"
    end
    mixed_boolean_graph.fetch("edges").first["child_contract_sha256"] =
      G.contract_sha256(mixed_boolean_graph.fetch("contracts").last)
    mixed_boolean_report = G.verify_contract_graph(mixed_boolean_graph)
    assert_equal "verified", mixed_boolean_report.fetch("status"), mixed_boolean_report.inspect
    mixed_boolean_source = mixed_boolean_report.dig("edges", 0, "implication_verification", "lean_source")
    assert_includes mixed_boolean_source, "(enabled = true) ∧ ¬ ((enabled = true))"

    bare_boolean = Marshal.load(Marshal.dump(boolean_graph))
    bare_boolean.fetch("contracts").each do |item|
      item["formal"] = { "precondition" => { "var" => "enabled" },
                         "guarantee" => { "var" => "enabled" },
                         "conclusion" => { "var" => "enabled" } }
      item["precondition"] = "enabled"
      item["guarantee"] = "enabled"
      item["conclusion"] = "enabled"
    end
    bare_boolean.fetch("edges").first["child_contract_sha256"] =
      G.contract_sha256(bare_boolean.fetch("contracts").last)
    bare_boolean_report = G.verify_contract_graph(bare_boolean)
    assert_equal "proof_search_unknown", bare_boolean_report.fetch("status")
    assert_equal "formal_obligation_ast_unsupported",
                 bare_boolean_report.dig("edges", 0, "implication_verification", "reason")
  end

  def test_contract_graph_typed_string_predicates_and_multi_hop_chain_provenance
    make_contract = lambda do |id, formal|
      {
        "id" => id, "version" => "1.0.0",
        "precondition" => G.render_contract_formula(formal.fetch("precondition")),
        "guarantee" => G.render_contract_formula(formal.fetch("guarantee")),
        "conclusion" => G.render_contract_formula(formal.fetch("conclusion")),
        "formal" => formal, "db_changes" => [], "external_side_effects" => []
      }
    end
    starts_ab = { "starts_with" => [{ "var" => "s" }, { "str" => "ab" }] }
    starts_a = { "starts_with" => [{ "var" => "s" }, { "str" => "a" }] }
    ends_xy = { "ends_with" => [{ "var" => "s" }, { "str" => "xy" }] }
    contains_xy = { "contains" => [{ "var" => "s" }, { "str" => "xy" }] }
    parent = make_contract.call("parent", {
      "precondition" => starts_ab, "guarantee" => starts_a, "conclusion" => contains_xy
    })
    child = make_contract.call("child", {
      "precondition" => starts_a, "guarantee" => ends_xy, "conclusion" => starts_a
    })
    graph = {
      "schema_version" => G::CONTRACT_GRAPH_SCHEMA_VERSION, "kind" => G::CONTRACT_GRAPH_KIND,
      "root_id" => "parent", "formal_context" => { "variables" => { "s" => "String" } },
      "contracts" => [parent, child],
      "edges" => [{
        "id" => "E_string", "parent" => "parent", "child" => "child",
        "child_contract_sha256" => G.contract_sha256(child), "unresolved_dependencies" => []
      }]
    }

    report = G.verify_contract_graph(graph)
    assert_equal true, report.fetch("schema_valid"), report.inspect
    assert_equal "verified", report.fetch("status"), report.inspect
    proof = report.dig("edges", 0, "implication_verification")
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect
    assert_includes proof.fetch("lean_source"), "import Rails.StringAmbiguity"
    assert_includes proof.fetch("lean_source"), "String.startsWith"
    assert_includes proof.fetch("lean_source"), "String.endsWith"
    assert_includes proof.fetch("lean_source"), "String.contains"
    assert_equal [["parent", "child"]], report.fetch("chain_paths")
    assert_equal ["E_string"], report.fetch("verified_chain_edge_ids")

    assert_equal "((2 * x) + 1) > 5",
                 G.render_contract_formula(
                   { "gt" => [{ "add" => [{ "mul" => [{ "int" => 2 }, { "var" => "x" }] }, { "int" => 1 }] },
                              { "int" => 5 }] }
                 )
    linear_parent = contract("root", "formal" => {
      "precondition" => { "gt" => [{ "add" => [{ "mul" => [{ "int" => 2 }, { "var" => "x" }] }, { "int" => 1 }] },
                                  { "int" => 5 }] },
      "guarantee" => { "ge" => [{ "var" => "x" }, { "int" => 2 }] },
      "conclusion" => { "ge" => [{ "var" => "x" }, { "int" => 0 }] }
    })
    linear_mid = contract("mid", "formal" => {
      "precondition" => { "ge" => [{ "var" => "x" }, { "int" => 2 }] },
      "guarantee" => { "ge" => [{ "var" => "x" }, { "int" => 2 }] },
      "conclusion" => { "ge" => [{ "var" => "x" }, { "int" => 0 }] }
    })
    linear_leaf = contract("leaf", "formal" => {
      "precondition" => { "ge" => [{ "var" => "x" }, { "int" => 0 }] },
      "guarantee" => { "ge" => [{ "var" => "x" }, { "int" => 0 }] },
      "conclusion" => { "ge" => [{ "var" => "x" }, { "int" => 0 }] }
    })
    [linear_parent, linear_mid, linear_leaf].each do |item|
      %w[precondition guarantee conclusion].each do |field|
        item[field] = G.render_contract_formula(item.fetch("formal").fetch(field))
      end
    end
    chain_graph = {
      "schema_version" => G::CONTRACT_GRAPH_SCHEMA_VERSION, "kind" => G::CONTRACT_GRAPH_KIND,
      "root_id" => "root", "formal_context" => { "variables" => { "x" => "Int" } },
      "contracts" => [linear_parent, linear_mid, linear_leaf],
      "edges" => [
        { "id" => "E_root_mid", "parent" => "root", "child" => "mid",
          "child_contract_sha256" => G.contract_sha256(linear_mid), "unresolved_dependencies" => [] },
        { "id" => "E_mid_leaf", "parent" => "mid", "child" => "leaf",
          "child_contract_sha256" => G.contract_sha256(linear_leaf), "unresolved_dependencies" => [] }
      ]
    }
    chain_report = G.verify_contract_graph(chain_graph)
    assert_equal "verified", chain_report.fetch("status"), chain_report.inspect
    assert_equal "lean_checked", chain_report.dig("edges", 0, "implication_verification", "status")
    assert_equal "lean_checked", chain_report.dig("edges", 1, "implication_verification", "status")
    assert_includes chain_report.dig("edges", 0, "implication_verification", "lean_source"), "omega"
    assert_equal [%w[root mid leaf]], chain_report.fetch("chain_paths")
    assert_equal %w[E_root_mid E_mid_leaf], chain_report.fetch("verified_chain_edge_ids")

    unknown_chain = Marshal.load(Marshal.dump(chain_graph))
    unknown_leaf = unknown_chain.fetch("contracts").find { |item| item["id"] == "leaf" }
    unknown_leaf["formal"]["precondition"] = { "ge" => [{ "var" => "x" }, { "int" => 3 }] }
    unknown_leaf["precondition"] = "(x >= 3)"
    unknown_chain.fetch("edges").find { |edge| edge["id"] == "E_mid_leaf" }["child_contract_sha256"] =
      G.contract_sha256(unknown_leaf)
    unknown_chain_report = G.verify_contract_graph(unknown_chain)
    assert_equal "proof_search_unknown", unknown_chain_report.fetch("status")
    assert_empty unknown_chain_report.fetch("chain_paths")
    assert_empty unknown_chain_report.fetch("verified_chain_edge_ids")

    stale_chain = Marshal.load(Marshal.dump(chain_graph))
    stale_chain.fetch("contracts").find { |item| item["id"] == "mid" }["version"] = "1.0.1"
    stale_chain_report = G.verify_contract_graph(stale_chain)
    assert_equal "evidence_stale", stale_chain_report.fetch("status")
    assert_empty stale_chain_report.fetch("chain_paths")
    assert_empty stale_chain_report.fetch("verified_chain_edge_ids")
  end

  def test_contract_graph_string_type_mismatches_control_bytes_and_unprovable_implication_fail_closed
    variables = { "s" => "String", "x" => "Int" }
    assert_equal [nil, nil], G.compile_contract_formula({ "str" => "a\u0000b" }, variables)
    assert_equal [nil, nil], G.compile_contract_formula({ "str" => "a\u0007b" }, variables)
    assert_equal ["\"a\\nb\\rc\\td\\\\e\\\"f\"", :str],
                 G.compile_contract_formula({ "str" => "a\nb\rc\td\\e\"f" }, variables)

    make_graph = lambda do |left_ast, right_ast|
      trivial = { "eq" => [{ "var" => "s" }, { "var" => "s" }] }
      formal_for = lambda do |pre|
        formal = { "precondition" => pre, "guarantee" => trivial, "conclusion" => trivial }
        {
          "precondition" => G.render_contract_formula(pre) || "unsafe_control_string",
          "guarantee" => G.render_contract_formula(trivial),
          "conclusion" => G.render_contract_formula(trivial),
          "formal" => formal
        }
      end
      parent = contract("parent", formal_for.call(left_ast))
      child = contract("child", formal_for.call(right_ast))
      {
        "schema_version" => G::CONTRACT_GRAPH_SCHEMA_VERSION, "kind" => G::CONTRACT_GRAPH_KIND,
        "root_id" => "parent", "formal_context" => { "variables" => variables },
        "contracts" => [parent, child],
        "edges" => [{
          "id" => "E", "parent" => "parent", "child" => "child",
          "child_contract_sha256" => G.contract_sha256(child), "unresolved_dependencies" => []
        }]
      }
    end

    [
      ["String compared with Int", { "eq" => [{ "var" => "s" }, { "var" => "x" }] }, { "var" => "s" }],
      ["starts_with on Int", { "starts_with" => [{ "var" => "x" }, { "var" => "x" }] }, { "var" => "s" }],
      ["bare String as proposition", { "var" => "s" }, { "var" => "s" }],
      ["null control byte", { "starts_with" => [{ "var" => "s" }, { "str" => "a\u0000" }] }, { "var" => "s" }]
    ].each do |label, left_ast, right_ast|
      graph = make_graph.call(left_ast, right_ast)
      report = G.verify_contract_graph(graph)
      assert_equal "proof_search_unknown", report.fetch("status"), label
      assert_equal false, report.fetch("valid"), label
      assert_includes %w[formal_obligation_ast_unsupported formal_contract_text_binding_mismatch],
                      report.dig("edges", 0, "implication_verification", "reason"), label
    end

    unprovable = make_graph.call(
      { "contains" => [{ "var" => "s" }, { "str" => "a" }] },
      { "starts_with" => [{ "var" => "s" }, { "str" => "a" }] }
    )
    unprovable_report = G.verify_contract_graph(unprovable)
    assert_equal "proof_search_unknown", unprovable_report.fetch("status")
    assert_equal "formal_obligation_not_proved",
                 unprovable_report.dig("edges", 0, "implication_verification", "reason")
    assert_empty unprovable_report.fetch("chain_paths")
    assert_empty unprovable_report.fetch("verified_chain_edge_ids")
  end

  def test_contract_graph_str_length_starts_with_implication_proves_in_multi_hop_chain
    formal_for = lambda do
      starts = { "starts_with" => [{ "var" => "code" }, { "str" => "INV-" }] }
      len_ge4 = { "ge" => [{ "op" => "str_length", "arg" => { "var" => "code" } }, { "int" => 4 }] }
      { "precondition" => starts, "guarantee" => starts, "conclusion" => len_ge4 }
    end
    make_contract = lambda do |id|
      formal = formal_for.call
      {
        "id" => id, "version" => "1.0.0",
        "precondition" => G.render_contract_formula(formal.fetch("precondition")),
        "guarantee" => G.render_contract_formula(formal.fetch("guarantee")),
        "conclusion" => G.render_contract_formula(formal.fetch("conclusion")),
        "formal" => formal, "db_changes" => [], "external_side_effects" => []
      }
    end
    root = make_contract.call("root")
    mid = make_contract.call("mid")
    leaf = make_contract.call("leaf")
    graph = {
      "schema_version" => G::CONTRACT_GRAPH_SCHEMA_VERSION, "kind" => G::CONTRACT_GRAPH_KIND,
      "root_id" => "root", "formal_context" => { "variables" => { "code" => "String" } },
      "contracts" => [root, mid, leaf],
      "edges" => [
        { "id" => "E_root_mid", "parent" => "root", "child" => "mid",
          "child_contract_sha256" => G.contract_sha256(mid), "unresolved_dependencies" => [] },
        { "id" => "E_mid_leaf", "parent" => "mid", "child" => "leaf",
          "child_contract_sha256" => G.contract_sha256(leaf), "unresolved_dependencies" => [] }
      ]
    }

    report = G.verify_contract_graph(graph)

    assert_equal true, report.fetch("schema_valid"), report.inspect
    assert_equal "verified", report.fetch("status"), report.inspect
    assert_equal true, report.fetch("valid")
    proof = report.dig("edges", 0, "implication_verification")
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect
    assert_includes proof.fetch("lean_source"), "import Rails.CollectionAmbiguity"
    assert_includes proof.fetch("lean_source"), "String.startsWith"
    assert_includes proof.fetch("lean_source"), "(code).length"
    refute_includes proof.fetch("lean_source"), "native_decide"
    assert_equal "lean_checked", report.dig("edges", 1, "implication_verification", "status")
    assert_equal [%w[root mid leaf]], report.fetch("chain_paths")
    assert_equal %w[E_root_mid E_mid_leaf], report.fetch("verified_chain_edge_ids")
    assert_equal "unbound_declared_ast_only", report.fetch("evidence_binding_status")
    assert_equal "unknown", report.fetch("runtime_semantic_binding")
  end

  def test_contract_graph_boolean_not_or_full_graph_with_bool_int_and_string_types
    not_flag_false = { "op" => "not", "arg" => { "eq" => [{ "var" => "flag" }, { "bool" => false }] } }
    flag_true = { "eq" => [{ "var" => "flag" }, { "bool" => true }] }
    flag_true_or_length = {
      "op" => "or",
      "left" => flag_true,
      "right" => { "ge" => [{ "op" => "str_length", "arg" => { "var" => "code" } }, { "int" => 4 }] }
    }
    active_true = { "eq" => [{ "var" => "active" }, { "bool" => true }] }
    active_or_amount = {
      "op" => "or",
      "left" => active_true,
      "right" => { "ge" => [{ "var" => "amount" }, { "int" => 10 }] }
    }
    make_contract = lambda do |id, formal|
      {
        "id" => id, "version" => "1.0.0",
        "precondition" => G.render_contract_formula(formal.fetch("precondition")),
        "guarantee" => G.render_contract_formula(formal.fetch("guarantee")),
        "conclusion" => G.render_contract_formula(formal.fetch("conclusion")),
        "formal" => formal, "db_changes" => [], "external_side_effects" => []
      }
    end
    parent = make_contract.call("parent", {
      "precondition" => not_flag_false, "guarantee" => flag_true, "conclusion" => active_or_amount
    })
    child = make_contract.call("child", {
      "precondition" => flag_true_or_length, "guarantee" => active_true, "conclusion" => active_or_amount
    })
    graph = {
      "schema_version" => G::CONTRACT_GRAPH_SCHEMA_VERSION, "kind" => G::CONTRACT_GRAPH_KIND,
      "root_id" => "parent",
      "formal_context" => {
        "variables" => { "active" => "Bool", "flag" => "Bool", "amount" => "Int", "code" => "String" }
      },
      "contracts" => [parent, child],
      "edges" => [{
        "id" => "E_bool_int_string", "parent" => "parent", "child" => "child",
        "child_contract_sha256" => G.contract_sha256(child), "unresolved_dependencies" => []
      }]
    }

    report = G.verify_contract_graph(graph)

    assert_equal true, report.fetch("schema_valid"), report.inspect
    assert_equal "verified", report.fetch("status"), report.inspect
    assert_equal true, report.fetch("valid")
    proof = report.dig("edges", 0, "implication_verification")
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect
    source = proof.fetch("lean_source")
    assert_includes source, "flag = false"
    assert_includes source, "¬"
    assert_includes source, "∨"
    assert_includes source, "active = true"
    assert_includes source, "(code).length"
    refute_includes source, "native_decide"
    assert_equal %w[parent_precondition_implies_child_requirement child_guarantee_implies_parent_conclusion],
                 proof.fetch("theorem_names")
  end

  def test_contract_graph_fresh_evidence_bindings_are_all_nodes_digest_bound
    Dir.mktmpdir("contract-evidence") do |dir|
      File.write(File.join(dir, "parent_spec.rb"), "RSpec.describe('parent') { it { expect(true).to be true } }\n")
      File.write(File.join(dir, "child_spec.rb"), "RSpec.describe('child') { it { expect(true).to be true } }\n")
      graph = contract_graph
      graph.fetch("contracts").each do |item|
        filename = "#{item.fetch('id')}_spec.rb"
        item["evidence_binding"] = {
          "evidence_path" => filename,
          "evidence_sha256" => Digest::SHA256.file(File.join(dir, filename)).hexdigest,
          "framework" => "rspec",
          "source_sha256" => "a" * 64
        }
      end
      graph.fetch("edges").first["child_contract_sha256"] =
        G.contract_sha256(graph.fetch("contracts").last)

      report = G.verify_contract_graph(graph, repo_root: dir)

      assert_equal true, report.fetch("schema_valid"), report.inspect
      assert_equal "verified", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("valid")
      assert_equal "all_nodes_digest_bound", report.fetch("evidence_binding_status")
      assert_equal "digest_bound_evidence_checked_not_semantically_proved",
                   report.fetch("runtime_semantic_binding")
      assert_empty report.fetch("stale_evidence_nodes")

      supplied = graph.fetch("contracts").to_h do |item|
        [item.fetch("id"), item.dig("evidence_binding", "evidence_sha256")]
      end
      supplied_report = G.verify_contract_graph(graph, evidence_digests: supplied)
      assert_equal "verified", supplied_report.fetch("status"), supplied_report.inspect
      assert_equal "all_nodes_digest_bound", supplied_report.fetch("evidence_binding_status")
    end
  end

  def test_contract_graph_str_length_too_strong_implication_fails_closed
    make_contract = lambda do |id|
      formal = {
        "precondition" => { "starts_with" => [{ "var" => "code" }, { "str" => "INV-" }] },
        "guarantee" => { "starts_with" => [{ "var" => "code" }, { "str" => "INV-" }] },
        "conclusion" => { "ge" => [{ "op" => "str_length", "arg" => { "var" => "code" } }, { "int" => 5 }] }
      }
      {
        "id" => id, "version" => "1.0.0",
        "precondition" => G.render_contract_formula(formal.fetch("precondition")),
        "guarantee" => G.render_contract_formula(formal.fetch("guarantee")),
        "conclusion" => G.render_contract_formula(formal.fetch("conclusion")),
        "formal" => formal, "db_changes" => [], "external_side_effects" => []
      }
    end
    parent = make_contract.call("parent")
    child = make_contract.call("child")
    graph = {
      "schema_version" => G::CONTRACT_GRAPH_SCHEMA_VERSION, "kind" => G::CONTRACT_GRAPH_KIND,
      "root_id" => "parent", "formal_context" => { "variables" => { "code" => "String" } },
      "contracts" => [parent, child],
      "edges" => [{
        "id" => "E_len5", "parent" => "parent", "child" => "child",
        "child_contract_sha256" => G.contract_sha256(child), "unresolved_dependencies" => []
      }]
    }

    report = G.verify_contract_graph(graph)

    assert_equal true, report.fetch("schema_valid"), report.inspect
    assert_equal "proof_search_unknown", report.fetch("status"), report.inspect
    assert_equal false, report.fetch("valid")
    proof = report.dig("edges", 0, "implication_verification")
    assert_equal "unknown", proof.fetch("status")
    assert_equal "formal_obligation_not_proved", proof.fetch("reason")
    assert report.fetch("unknown_proof_search").any? { |error|
      error.include?("proof_search_unknown_child_guarantee_implies_parent_conclusion")
    }
  end

  def test_contract_graph_tampered_evidence_binding_sha_is_stale_and_invalidates_parents
    Dir.mktmpdir("contract-evidence-stale") do |dir|
      File.write(File.join(dir, "parent_spec.rb"), "parent evidence v1\n")
      File.write(File.join(dir, "child_spec.rb"), "child evidence v1\n")
      graph = contract_graph
      graph.fetch("contracts").each do |item|
        filename = "#{item.fetch('id')}_spec.rb"
        item["evidence_binding"] = {
          "evidence_path" => filename,
          "evidence_sha256" => Digest::SHA256.file(File.join(dir, filename)).hexdigest,
          "framework" => "rspec"
        }
      end
      graph.fetch("edges").first["child_contract_sha256"] =
        G.contract_sha256(graph.fetch("contracts").last)
      File.write(File.join(dir, "child_spec.rb"), "child evidence tampered after binding\n")

      report = G.verify_contract_graph(graph, repo_root: dir)

      assert_equal true, report.fetch("schema_valid"), report.inspect
      assert_equal "evidence_stale", report.fetch("status"), report.inspect
      assert_equal false, report.fetch("valid")
      assert_includes report.fetch("stale_evidence_nodes"), "child"
      assert_includes report.fetch("invalidated_parents"), "parent"
      assert_includes report.fetch("errors"), "evidence_binding_stale:child"
      assert_equal "stale", report.fetch("evidence_binding_status")
      assert_equal "unknown", report.fetch("runtime_semantic_binding")
    end
  end

  def test_contract_graph_missing_evidence_file_is_stale
    Dir.mktmpdir("contract-evidence-missing") do |dir|
      graph = contract_graph
      graph.fetch("contracts").last["evidence_binding"] = {
        "evidence_path" => "missing_spec.rb",
        "evidence_sha256" => "b" * 64,
        "framework" => "minitest"
      }
      graph.fetch("edges").first["child_contract_sha256"] =
        G.contract_sha256(graph.fetch("contracts").last)

      report = G.verify_contract_graph(graph, repo_root: dir)

      assert_equal true, report.fetch("schema_valid"), report.inspect
      assert_equal "evidence_stale", report.fetch("status"), report.inspect
      assert_equal false, report.fetch("valid")
      assert_includes report.fetch("stale_evidence_nodes"), "child"
      assert_includes report.fetch("invalidated_parents"), "parent"
      assert_includes report.fetch("errors"), "evidence_binding_stale:child"
      assert_equal "stale", report.fetch("evidence_binding_status")
    end
  end

  def test_contract_graph_verifier_checked_minitest_evidence_marks_all_nodes_verifier_checked
    Dir.mktmpdir("contract-evidence-minitest-fresh", REPO_ROOT) do |dir|
      doc = fresh_minitest_evidence_doc
      graph = contract_graph
      graph.fetch("contracts").each do |item|
        filename = "#{item.fetch('id')}_minitest_evidence.json"
        path = File.join(dir, filename)
        File.write(path, JSON.pretty_generate(doc), encoding: "utf-8")
        item["evidence_binding"] = {
          "evidence_path" => filename,
          "evidence_sha256" => Digest::SHA256.file(path).hexdigest,
          "framework" => "minitest"
        }
      end
      graph.fetch("edges").first["child_contract_sha256"] =
        G.contract_sha256(graph.fetch("contracts").last)

      report = G.verify_contract_graph(graph, repo_root: dir, verify_evidence_integrity: true)

      assert_equal true, report.fetch("schema_valid"), report.inspect
      assert_equal "verified", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("valid")
      assert_equal "all_nodes_verifier_checked", report.fetch("evidence_binding_status")
      assert_equal "verifier_checked_evidence_not_full_semantic_proof",
                   report.fetch("runtime_semantic_binding")
      assert_empty report.fetch("stale_evidence_nodes")
      %w[parent child].each do |node|
        assert_equal true, report.dig("evidence_verifier_results", node, "valid"), report.inspect
        assert_equal "minitest", report.dig("evidence_verifier_results", node, "framework")
      end
    end
  end

  def test_contract_graph_verifier_integrity_rejects_tampered_evidence_even_with_fresh_sha256
    Dir.mktmpdir("contract-evidence-minitest-tampered", REPO_ROOT) do |dir|
      parent_doc = fresh_minitest_evidence_doc
      child_doc = fresh_minitest_evidence_doc
      target = child_doc.fetch("expectations").find do |exp|
        exp["execution_status"] == "passed" && exp["extraction_status"] == "extracted"
      end
      refute_nil target
      event = target.fetch("runtime_evidence").first
      event["observed_value"] = 999_999

      graph = contract_graph
      graph.fetch("contracts").each do |item|
        doc = item.fetch("id") == "parent" ? parent_doc : child_doc
        filename = "#{item.fetch('id')}_minitest_evidence.json"
        path = File.join(dir, filename)
        File.write(path, JSON.pretty_generate(doc), encoding: "utf-8")
        item["evidence_binding"] = {
          "evidence_path" => filename,
          "evidence_sha256" => Digest::SHA256.file(path).hexdigest,
          "framework" => "minitest"
        }
      end
      graph.fetch("edges").first["child_contract_sha256"] =
        G.contract_sha256(graph.fetch("contracts").last)

      report = G.verify_contract_graph(graph, repo_root: dir, verify_evidence_integrity: true)

      assert_equal true, report.fetch("schema_valid"), report.inspect
      assert_equal false, report.fetch("valid")
      assert_equal "evidence_stale", report.fetch("status"), report.inspect
      assert_includes report.fetch("errors"), "evidence_integrity_failed:child"
      refute_includes report.fetch("errors"), "evidence_binding_stale:child"
      assert_includes report.fetch("stale_evidence_nodes"), "child"
      assert_includes report.fetch("invalidated_parents"), "parent"
      assert_equal false, report.dig("evidence_verifier_results", "child", "valid")
      assert_equal true, report.dig("evidence_verifier_results", "parent", "valid")
      assert_equal "stale", report.fetch("evidence_binding_status")
    end
  end

  def test_contract_graph_model_replay_evidence_binding_verified
    Dir.mktmpdir("contract-model-replay-verified") do |dir|
      app = prepare_model_replay_app(dir)
      report_doc = build_model_replay_report(app)
      report_path = File.join(dir, "model_replay_report.json")
      File.write(report_path, JSON.pretty_generate(report_doc), encoding: "utf-8")
      evidence_sha256 = Digest::SHA256.file(report_path).hexdigest
      source_sha256 = report_doc.dig("runtime_evidence_provenance", "application_source_manifest_sha256")
      graph = contract_graph
      graph.fetch("contracts").each do |item|
        item["evidence_binding"] = {
          "evidence_path" => "model_replay_report.json",
          "evidence_sha256" => evidence_sha256,
          "framework" => "model_replay",
          "source_root" => "app",
          "source_sha256" => source_sha256
        }
      end
      graph.fetch("edges").first["child_contract_sha256"] =
        G.contract_sha256(graph.fetch("contracts").last)

      report = G.verify_contract_graph(graph, repo_root: dir, verify_evidence_integrity: true)

      assert_equal true, report.fetch("schema_valid"), report.inspect
      assert_equal "verified", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("valid")
      assert_equal "all_nodes_verifier_checked", report.fetch("evidence_binding_status")
      assert_equal "verifier_checked_evidence_not_full_semantic_proof",
                   report.fetch("runtime_semantic_binding")
      assert_empty report.fetch("stale_evidence_nodes")
      %w[parent child].each do |node|
        assert_equal true, report.dig("evidence_verifier_results", node, "valid"), report.inspect
        assert_equal "model_replay", report.dig("evidence_verifier_results", node, "framework")
      end
    end
  end

  def test_contract_graph_model_replay_rejects_source_root_traversal
    Dir.mktmpdir("contract-model-replay-traversal") do |dir|
      report_path = File.join(dir, "model_replay_report.json")
      File.write(
        report_path,
        JSON.pretty_generate(
          "kind" => "active_record_application_replay",
          "status" => "incomplete",
          "application_verification" => "incomplete"
        ),
        encoding: "utf-8"
      )
      evidence_sha256 = Digest::SHA256.file(report_path).hexdigest

      Dir.mktmpdir("contract-model-replay-outside") do |outside_dir|
        ["../outside", outside_dir].each do |source_root|
          graph = contract_graph
          child = graph.fetch("contracts").find { |item| item["id"] == "child" }
          child["evidence_binding"] = {
            "evidence_path" => "model_replay_report.json",
            "evidence_sha256" => evidence_sha256,
            "framework" => "model_replay",
            "source_root" => source_root,
            "source_sha256" => "a" * 64
          }
          graph.fetch("edges").first["child_contract_sha256"] = G.contract_sha256(child)

          report = G.verify_contract_graph(graph, repo_root: dir, verify_evidence_integrity: true)

          assert_equal false, report.fetch("valid"), "#{source_root}: #{report.inspect}"
          assert_equal "evidence_stale", report.fetch("status"), "#{source_root}: #{report.inspect}"
          assert_includes report.fetch("errors"), "evidence_integrity_failed:child"
          assert_includes report.fetch("stale_evidence_nodes"), "child"
          assert_includes report.fetch("invalidated_parents"), "parent"
          assert_includes report.dig("evidence_verifier_results", "child", "errors"),
                          "source_root_outside_repo_root"
        end
      end
    end
  end

  def test_contract_graph_model_replay_rejects_source_sha256_mismatch
    Dir.mktmpdir("contract-model-replay-sha-mismatch") do |dir|
      app = prepare_model_replay_app(dir)
      report_doc = build_model_replay_report(app)
      report_path = File.join(dir, "model_replay_report.json")
      File.write(report_path, JSON.pretty_generate(report_doc), encoding: "utf-8")

      mismatched_reports = [
        ["mismatched_source_sha256", report_doc],
        ["missing_manifest_sha256", begin
          changed = Marshal.load(Marshal.dump(report_doc))
          changed.fetch("runtime_evidence_provenance").delete("application_source_manifest_sha256")
          changed.fetch("runtime_evidence_provenance")["replay_report_payload_sha256"] =
            RailsFormal::RuntimeSourceManifest.report_payload_sha256(changed)
          changed
        end]
      ]
      mismatched_reports.each do |label, document|
        File.write(report_path, JSON.pretty_generate(document), encoding: "utf-8")
        graph = contract_graph
        child = graph.fetch("contracts").find { |item| item["id"] == "child" }
        child["evidence_binding"] = {
          "evidence_path" => "model_replay_report.json",
          "evidence_sha256" => Digest::SHA256.file(report_path).hexdigest,
          "framework" => "model_replay",
          "source_root" => "app",
          "source_sha256" => "f" * 64
        }
        graph.fetch("edges").first["child_contract_sha256"] = G.contract_sha256(child)

        report = G.verify_contract_graph(graph, repo_root: dir, verify_evidence_integrity: true)

        assert_equal false, report.fetch("valid"), "#{label}: #{report.inspect}"
        assert_equal "evidence_stale", report.fetch("status"), "#{label}: #{report.inspect}"
        assert_includes report.fetch("errors"), "evidence_integrity_failed:child"
        assert_includes report.fetch("stale_evidence_nodes"), "child"
        assert_includes report.dig("evidence_verifier_results", "child", "errors"),
                        "source_sha256_mismatch", label
      end
    end
  end

  def test_contract_graph_three_hop_model_replay_staleness_propagates
    Dir.mktmpdir("contract-model-replay-three-hop") do |dir|
      app = prepare_model_replay_app(dir)
      report_doc = build_model_replay_report(app)
      report_path = File.join(dir, "model_replay_report.json")
      File.write(report_path, JSON.pretty_generate(report_doc), encoding: "utf-8")
      evidence_sha256 = Digest::SHA256.file(report_path).hexdigest
      source_sha256 = report_doc.dig("runtime_evidence_provenance", "application_source_manifest_sha256")
      root = contract("root")
      mid = contract("mid")
      leaf = contract("leaf")
      leaf["evidence_binding"] = {
        "evidence_path" => "model_replay_report.json",
        "evidence_sha256" => evidence_sha256,
        "framework" => "model_replay",
        "source_root" => "app",
        "source_sha256" => source_sha256
      }
      graph = {
        "schema_version" => G::CONTRACT_GRAPH_SCHEMA_VERSION,
        "kind" => G::CONTRACT_GRAPH_KIND,
        "root_id" => "root",
        "formal_context" => { "variables" => { "x" => "Int" } },
        "contracts" => [root, mid, leaf],
        "edges" => [
          { "id" => "E_root_mid", "parent" => "root", "child" => "mid",
            "child_contract_sha256" => G.contract_sha256(mid), "unresolved_dependencies" => [] },
          { "id" => "E_mid_leaf", "parent" => "mid", "child" => "leaf",
            "child_contract_sha256" => G.contract_sha256(leaf), "unresolved_dependencies" => [] }
        ]
      }

      baseline = G.verify_contract_graph(graph, repo_root: dir, verify_evidence_integrity: true)
      assert_equal "verified", baseline.fetch("status"), baseline.inspect
      assert_equal %w[E_root_mid E_mid_leaf], baseline.fetch("verified_chain_edge_ids")

      File.write(File.join(app, "config", "environment.rb"), "class Shipment; end # modified after replay\n")
      report = G.verify_contract_graph(graph, repo_root: dir, verify_evidence_integrity: true)

      assert_equal false, report.fetch("valid"), report.inspect
      assert_equal "evidence_stale", report.fetch("status"), report.inspect
      assert_includes report.fetch("stale_evidence_nodes"), "leaf"
      assert_includes report.fetch("invalidated_parents"), "mid"
      assert_includes report.fetch("invalidated_parents"), "root"
      assert_empty report.fetch("verified_chain_edge_ids")
    end
  end

  def test_gate_zero_hallucination_boundaries_match_lean_model
    lean_gate = lambda do |fresh:, contradictory:, proof_status:, normative_query:, approved:, ambiguous:, supported:|
      return "unsupported" unless supported
      return "evidence_stale" unless fresh
      return "contradictory" if contradictory
      return "proof_search_unknown" unless proof_status == "proved"
      return "underspecified" if ambiguous
      return "underspecified" if normative_query && !approved

      "answerable_from_spec"
    end

    bundle = base_bundle
    fresh_digests = bundle.fetch("artifact_digests").dup
    stale_digests = fresh_digests.merge("source_sha256" => "b" * 64)
    query = lambda do |kind, target = "approval_decision", input = 50_000|
      { "question_kind" => kind, "observed_target" => target, "input" => input }
    end
    ambiguous_candidates = [
      { "id" => "nonneg", "eval" => ->(x) { x >= 0 } },
      { "id" => "positive", "eval" => ->(x) { x > 0 } }
    ]

    cases = [
      ["stale_digest", bundle, query.call("current_implementation"), stale_digests,
       { fresh: false, contradictory: false, proof_status: "proved", normative_query: false, approved: true, ambiguous: false, supported: true },
       "evidence_stale"],
      ["unapproved_normative_query", base_bundle("normative_approved" => false),
       query.call("business_norm"), fresh_digests,
       { fresh: true, contradictory: false, proof_status: "proved", normative_query: true, approved: false, ambiguous: false, supported: true },
       "underspecified"],
      ["unknown_proof_status", base_bundle("proof_search_status" => "unknown"),
       query.call("business_norm"), fresh_digests,
       { fresh: true, contradictory: false, proof_status: "unknown", normative_query: true, approved: true, ambiguous: false, supported: true },
       "proof_search_unknown"],
      ["ambiguous_candidates", base_bundle("candidates" => ambiguous_candidates),
       query.call("business_norm", "approval_decision", 0), fresh_digests,
       { fresh: true, contradictory: false, proof_status: "proved", normative_query: true, approved: true, ambiguous: true, supported: true },
       "underspecified"],
      ["unsupported_query", bundle, query.call("current_implementation", "notification_count"), fresh_digests,
       { fresh: true, contradictory: false, proof_status: "proved", normative_query: false, approved: true, ambiguous: false, supported: false },
       "unsupported"],
      ["contradictory_bundle", base_bundle("contradictory" => true), query.call("business_norm"), fresh_digests,
       { fresh: true, contradictory: true, proof_status: "proved", normative_query: true, approved: true, ambiguous: false, supported: true },
       "contradictory"],
      ["valid_approved_proved_fresh", bundle, query.call("business_norm"), fresh_digests,
       { fresh: true, contradictory: false, proof_status: "proved", normative_query: true, approved: true, ambiguous: false, supported: true },
       "answerable_from_spec"]
    ]

    cases.each do |label, spec_bundle, question, digests, model_input, expected_status|
      response = answer_query(query: question, spec_bundle: spec_bundle, current_digests: digests)
      assert_equal expected_status, lean_gate.call(**model_input), label
      assert_equal lean_gate.call(**model_input), response.fetch("status"), "#{label}: #{response.inspect}"
    end
  end

end
