# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require_relative "../tools/run_work8_real_ai_eval"

class Work8RealAiEvalTest < Minitest::Test
  REPORT_PATH = File.expand_path("../rails_formal/evidence/work8_real_ai_understanding_eval.json", __dir__)
  BLOCKED_OR_INVALID_STATUSES = %w[
    blocked_missing_env
    invalid_parse_error
    invalid_request_error
    invalid_incomplete
    invalid_no_answered
  ].freeze

  def test_real_ai_evidence_is_either_valid_complete_or_explicitly_blocked_not_success
    assert File.file?(REPORT_PATH), "missing work8_real_ai_understanding_eval.json"
    doc = JSON.parse(File.read(REPORT_PATH, encoding: "utf-8"))

    assert_equal true, doc["neutral_data_only"]
    assert_equal "not_run", doc.dig("human_evaluation", "status")
    assert_equal 0, doc.dig("human_evaluation", "participant_count")

    status = doc["evaluation_status"]
    refute_nil status, "report must carry explicit evaluation_status"

    if status == "valid"
      assert_equal true, doc["run_valid"]
      assert_equal true, doc["accuracy_claim_allowed"]
      arms = doc.fetch("arms")
      assert_equal 2, arms.length
      arms.each do |arm|
        assert_equal "valid", arm["evaluation_status"]
        assert_equal 0, arm["parse_error_count"], "#{arm['arm_id']} must not hide parse errors"
        assert_equal 0, arm["request_error_count"], "#{arm['arm_id']} must not hide request errors"
        assert_equal arm["total_questions"], arm["answered_count"] + arm["abstained_count"]
        assert_operator arm["answered_count"], :>, 0
        answered_correct = arm.fetch("rows").count { |r| r["observed_status"] == "answered" && r["correct"] }
        assert_equal arm["answered_count"], answered_correct + arm["wrong_assertion_count"]
        assert_operator arm["correct_count"] + arm["wrong_assertion_count"], :<=, arm["total_questions"]
        refute_nil arm["accuracy"]
        arm.fetch("rows").each do |row|
          assert_includes %w[answered abstained], row["observed_status"]
          assert_equal 200, row["http_status"]
          assert_match(/\A[0-9a-f]{64}\z/, row["request_digest"])
          assert_match(/\A[0-9a-f]{64}\z/, row["response_digest"])
        end
      end

      arms_by_id = arms.to_h { |a| [a["arm_id"], a] }
      impl_arm = arms_by_id.fetch("real_ai_impl_only")
      spec_arm = arms_by_id.fetch("real_ai_guaranteed_spec_only_source_blocked")
      assert_equal false, impl_arm["source_blocked"]
      assert_operator impl_arm["impl_lines_sent"], :>, 0
      assert_equal true, spec_arm["source_blocked"]
      assert_equal 0, spec_arm["impl_lines_sent"]
      assert_equal 20, spec_arm["total_questions"]
      assert_equal 20, impl_arm["total_questions"]
    else
      assert_includes BLOCKED_OR_INVALID_STATUSES, status,
                      "invalid evaluation_status=#{status.inspect}; parse_error cannot be presented as success"
      assert_equal false, doc["run_valid"]
      assert_equal false, doc["accuracy_claim_allowed"]
      Array(doc["arms"]).each do |arm|
        refute_equal "valid", arm["evaluation_status"]
        assert_nil arm["accuracy"], "invalid/blocked arm must not report valid accuracy"
        assert_nil arm["accuracy_ci95"]
        assert_nil arm["asserted_error_rate"]
      end

      if status == "blocked_missing_env"
        assert_equal "not_run", doc["run_status"]
        assert_nil doc["executed_at"]
        assert_equal %w[CF_AI_REVIEW_URL CF_AUTH_TOKEN], doc.fetch("missing_env_keys").sort
        assert_empty doc.fetch("arms")
        assert_equal false, doc["accuracy_claim_allowed"]
      end
    end
  end

  def test_balanced_json_extraction_handles_nested_braces_strings_and_multiple_objects
    nested = %q(noise {"meta":{"a":1}} {"status":"answered","answer":true,"reason":"brace } and { plus quote ok"})
    extracted = Work8RealAiEval.extract_answer_object(nested)
    assert_equal true, extracted["parsed"]
    assert_equal "answered", extracted.dig("obj", "status")
    assert_equal true, extracted.dig("obj", "answer")

    abstained = Work8RealAiEval.extract_answer_object("```json\n{\"status\": \"abstained\", \"answer\": null, \"reason\": \"out of scope\"}\n```")
    assert_equal true, abstained["parsed"]
    assert_equal "abstained", abstained.dig("obj", "status")
    assert_nil abstained.dig("obj", "answer")
  end

  def test_invalid_contract_is_rejected_as_parse_error
    bad_status = Work8RealAiEval.extract_answer_object('{"status":"maybe","answer":true,"reason":"x"}')
    assert_equal false, bad_status["parsed"]
    assert_equal "invalid_status", bad_status["parse_error_kind"]

    answered_null = Work8RealAiEval.extract_answer_object('{"status":"answered","answer":null,"reason":"x"}')
    assert_equal false, answered_null["parsed"]
    assert_equal "answer_type_mismatch", answered_null["parse_error_kind"]

    abstained_true = Work8RealAiEval.extract_answer_object('{"status":"abstained","answer":true,"reason":"x"}')
    assert_equal false, abstained_true["parsed"]
    assert_equal "answer_type_mismatch", abstained_true["parse_error_kind"]

    no_json = Work8RealAiEval.extract_answer_object("I cannot answer that.")
    assert_equal false, no_json["parsed"]
    assert_equal "no_json_object", no_json["parse_error_kind"]

    malformed = Work8RealAiEval.extract_answer_object("{invalid json here}")
    assert_equal false, malformed["parsed"]
    assert_equal "invalid_json_syntax", malformed["parse_error_kind"]
  end

  def test_missing_env_writes_blocked_not_run_report_and_exits_nonzero_without_leaking_values
    Dir.mktmpdir do |dir|
      out = File.join(dir, "report.json")
      fake_url = "https://secret-url-should-not-leak.invalid/endpoint"
      fake_token = "secret-token-should-not-leak"
      env = { "CF_AI_REVIEW_URL" => fake_url, "CF_AUTH_TOKEN" => "" }

      code = Work8RealAiEval.run(output_path: out, env: env)
      refute_equal 0, code, "blocked run must exit nonzero"
      raw = File.read(out, encoding: "utf-8")
      refute_includes raw, fake_url
      refute_includes raw, fake_token
      doc = JSON.parse(raw)
      assert_equal "blocked_missing_env", doc["evaluation_status"]
      assert_equal "not_run", doc["run_status"]
      assert_equal false, doc["run_valid"]
      assert_equal false, doc["accuracy_claim_allowed"]
      assert_equal ["CF_AUTH_TOKEN"], doc["missing_env_keys"]
      assert_empty doc["arms"]

      # Missing only the URL keeps both key names absent without echoing values.
      out2 = File.join(dir, "report2.json")
      code2 = Work8RealAiEval.run(output_path: out2, env: { "CF_AUTH_TOKEN" => fake_token })
      refute_equal 0, code2
      raw2 = File.read(out2, encoding: "utf-8")
      refute_includes raw2, fake_token
      doc2 = JSON.parse(raw2)
      assert_equal "blocked_missing_env", doc2["evaluation_status"]
      assert_equal ["CF_AI_REVIEW_URL"], doc2["missing_env_keys"]
    end
  end
end
