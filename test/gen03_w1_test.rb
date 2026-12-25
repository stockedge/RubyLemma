# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/gen02"
require_relative "../lib/rails_formal/gen03"

class Gen03W1Test < Minitest::Test
  def evidence
    {
      "expectations" => [
        { "id" => "train-001", "target" => "neutral_threshold", "input" => [9], "expected" => false, "positive" => false },
        { "id" => "train-002", "target" => "neutral_threshold", "input" => [10], "expected" => true, "positive" => true }
      ],
      "exclusions" => []
    }
  end

  def group
    RailsFormal::Gen02.group(evidence)["groups"].first
  end

  def candidate(overrides = {})
    {
      "id" => "cand-1",
      "target" => "neutral_threshold",
      "input_type" => "Int",
      "output_type" => "Bool",
      "pre" => { "op" => "const", "value" => true },
      "body" => {
        "op" => "le",
        "args" => [{ "op" => "const", "value" => 9 }, { "op" => "var", "name" => "x" }]
      },
      "evidence_ids" => ["train-001"]
    }.merge(overrides)
  end

  def test_validates_gen02_group_and_retains_unapproved_digest_binding
    result = RailsFormal::Gen03.validate(group, candidate)
    assert_equal "cand-1", result["id"]
    assert_equal "unapproved", result["approval_status"]
    assert_match(/\A[0-9a-f]{64}\z/, result["payload_sha256"])
    assert(result.keys.all? { |key| key.is_a?(String) })
    refute result.key?("approved")
  end

  def test_rejects_required_negative_classes
    cases = {
      "unknown_source_id" => candidate("evidence_ids" => ["source-fictitious-999"]),
      "unbound_variable" => candidate("body" => { "op" => "le", "args" => [
        { "op" => "const", "value" => 9 }, { "op" => "var", "name" => "y" }
      ] }),
      "type_mismatch" => candidate("body" => { "op" => "and", "args" => [
        { "op" => "const", "value" => true }, { "op" => "var", "name" => "x" }
      ] }),
      "unknown_operation" => candidate("body" => { "op" => "exec_ruby", "args" => [] }),
      "forbidden_payload_or_type" => candidate("pre" => { "op" => "const", "value" => "__import__('os')" }),
      "evaluation_id_not_allowed" => candidate("evidence_ids" => ["eval-gen03-001"])
    }
    cases.each do |reason, bad|
      error = assert_raises(ArgumentError) { RailsFormal::Gen03.validate(group, bad) }
      assert_includes error.message, reason
    end
  end

  def test_div_requires_nonzero_literal_denominator
    bad = candidate("body" => { "op" => "eq", "args" => [
      { "op" => "div", "args" => [{ "op" => "var", "name" => "x" }, { "op" => "const", "value" => 0 }] },
      { "op" => "const", "value" => 0 }
    ] })
    assert_raises(ArgumentError) { RailsFormal::Gen03.validate(group, bad) }
    good = bad.merge("body" => { "op" => "eq", "args" => [
      { "op" => "div", "args" => [{ "op" => "var", "name" => "x" }, { "op" => "const", "value" => 2 }] },
      { "op" => "const", "value" => 0 }
    ] })
    assert_equal "Bool", RailsFormal::Gen03.validate(group, good)["output_type"]
  end

  def test_recorded_json_and_callable_and_proposed_provider
    payload = { "status" => "candidate", "approval_status" => "approved", "candidate" => candidate }
    json = JSON.generate(payload)
    assert_equal "unapproved", RailsFormal::Gen03.propose(group, recorded_json: json)["approval_status"]

    callable = ->(request) { JSON.generate(payload.merge("candidate" => candidate("id" => request["target"]))) }
    assert_equal "neutral_threshold", RailsFormal::Gen03.propose(group, callable)["id"]

    provider = Object.new
    def provider.propose(_group)
      JSON.generate("candidate" => {
        "id" => "cand-provider", "target" => "neutral_threshold", "input_type" => "Int",
        "output_type" => "Bool", "pre" => { "op" => "const", "value" => true },
        "body" => { "op" => "le", "args" => [
          { "op" => "const", "value" => 9 }, { "op" => "var", "name" => "x" }
        ] }, "evidence_ids" => ["train-001"]
      })
    end
    assert_equal "cand-provider", RailsFormal::Gen03.propose(group, provider)["id"]
  end

  def test_gemini_and_openai_adapters_reuse_existing_providers_with_recording
    candidate_json = JSON.generate(candidate.merge("target" => "rule", "evidence_ids" => ["e0"]))
    gemini = RailsFormal::GeminiHypothesisProvider.new(
      project: "testproject", transport: lambda { |_payload|
        { "candidates" => [{ "finishReason" => "STOP", "content" => { "parts" => [{ "text" => candidate_json }] } }] }
      }
    )
    assert_equal "cand-1", RailsFormal::Gen03.propose(group, gemini)["id"]

    openai = RailsFormal::OpenAIHypothesisProvider.new(
      api_key: "test", model: "test-model", transport: lambda { |_payload|
        {
          "id" => "resp-1", "status" => "completed", "model" => "test-model",
          "output" => [{ "type" => "message", "content" => [{ "type" => "output_text", "text" => candidate_json }] }]
        }
      }
    )
    assert_equal "cand-1", RailsFormal::Gen03.propose(group, openai)["id"]
  end

  def test_provider_request_contains_only_training_ids
    seen = nil
    provider = ->(request) { seen = request; "{\"candidate\":#{JSON.generate(candidate)}}" }
    RailsFormal::Gen03.propose(group, provider)
    assert_equal %w[train-001 train-002], seen["allowed_evidence_ids"].sort
    assert_equal %w[train-001 train-002], seen["expectations"].map { |row| row["id"] }.sort
  end
end
