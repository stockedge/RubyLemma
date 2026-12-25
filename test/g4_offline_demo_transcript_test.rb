# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/understanding_debt_eval"
require_relative "../lib/rails_formal/g4_release_readiness"

class G4OfflineDemoTranscriptTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  E = RailsFormal::UnderstandingDebtEval
  G = RailsFormal::G4ReleaseReadiness
  TRANSCRIPT_PATH = File.join(ROOT, "rails_formal", "evidence", "g4_offline_demo_transcript.json")

  def test_checked_in_transcript_has_explicit_scope_labels_and_verifiable_digest
    transcript = JSON.parse(File.read(TRANSCRIPT_PATH, encoding: "utf-8"))

    assert_equal G::TRANSCRIPT_KIND, transcript["kind"]
    labels = transcript.fetch("scope_labels")
    assert_equal true, labels["internal_neutral_fixture_only"]
    assert_equal true, labels["saved_candidate_replay"]
    assert_equal false, labels["real_ai_inference"]
    assert_equal false, labels["external_api_keys_required"]
    assert_equal false, labels["external_network_required"]
    assert_equal false, labels["general_human_debt_reduction_claim"]
    assert_equal false, labels["measured"]
    assert_equal false, labels["measured_line_reduction"]
    assert_equal "not_run", labels["human_evaluation"]
    assert_equal 0, labels["external_unseen_rails_apps_evaluated"]

    env = transcript.fetch("environment")
    assert_equal G::API_KEY_ENV_KEYS.sort, env.fetch("api_key_env_keys_checked").sort
    assert_empty env.fetch("api_key_env_keys_present")
    assert_equal true, env["api_key_free_environment_observed"]
    assert_equal false, env["external_api_keys_required"]

    replay = transcript.fetch("saved_candidate_replay_vs_real_ai")
    assert_equal true, replay["saved_candidate_replay"]
    assert_equal false, replay["real_ai_inference"]
    assert_equal false, replay["external_api_keys_required"]
    assert_includes replay["statement"], "not real AI inference"
    assert_equal "ruby tools/run_spec_only_demo.rb", transcript["reproduce_command"]

    expected_digest = RailsFormal::Gap212Distribution.digest_json(transcript.reject { |key, _| key == "semantic_digest" })
    assert_equal expected_digest, transcript["semantic_digest"]
  end

  def test_transcript_is_deterministic_and_only_records_key_names
    demo = E.run_end_to_end_demo(repo_root: ROOT)
    evaluation = E.evaluate_50_questions
    first = G.build_offline_demo_transcript(demo: demo, evaluation: evaluation, env: {})
    second = G.build_offline_demo_transcript(demo: demo, evaluation: evaluation, env: {})
    assert_equal first, second
    assert_equal first["output_lines"], G.demo_stdout_lines(demo, evaluation)

    checked_in = JSON.parse(File.read(TRANSCRIPT_PATH, encoding: "utf-8"))
    assert_equal first, checked_in,
                 "checked-in transcript must be reproducible from the current neutral demo/evaluation"

    fake_url = "https://example.invalid/should-not-leak"
    fake_token = "super-secret-token-value-should-not-leak"
    with_keys = G.build_offline_demo_transcript(
      demo: demo, evaluation: evaluation,
      env: { "CF_AI_REVIEW_URL" => fake_url, "CF_AUTH_TOKEN" => fake_token, "CF_AI_MODEL" => "neutral-model" }
    )
    assert_equal false, with_keys.dig("environment", "api_key_free_environment_observed")
    assert_equal %w[CF_AI_REVIEW_URL CF_AUTH_TOKEN CF_AI_MODEL].sort,
                 with_keys.dig("environment", "api_key_env_keys_present").sort
    serialized = JSON.generate(with_keys)
    refute_includes serialized, fake_url
    refute_includes serialized, fake_token
    refute_includes serialized, "neutral-model"
  end

  def test_work8_demo_and_50q_reports_carry_scope_labels_and_honest_measurement_status
    demo = JSON.parse(File.read(File.join(ROOT, "rails_formal/evidence/work8_end_to_end_demo.json"), encoding: "utf-8"))
    report = JSON.parse(File.read(File.join(ROOT, "rails_formal/evidence/work8_understanding_50q_report.json"), encoding: "utf-8"))

    [demo, report].each do |document|
      labels = document.fetch("scope_labels")
      assert_equal true, labels["internal_neutral_fixture_only"]
      assert_equal true, labels["saved_candidate_replay"]
      assert_equal false, labels["real_ai_inference"]
      assert_equal false, labels["general_human_debt_reduction_claim"]
      assert_equal false, labels["measured_line_reduction"]
    end
    assert_equal false, demo["source_opened_for_spec_only_answers"]
    assert_equal "modeled_estimate_only_not_measured",
                 report.dig("impl_line_reference_comparison_deterministic_model", "reduction_percent_status")
    assert_equal false, report.dig("impl_line_reference_comparison_deterministic_model", "measured")
    assert_equal "not_run", report.dig("g4_measurement_status", "external_evaluation")
    assert_equal "not_measured", report.dig("g4_measurement_status", "measured_line_reduction")
  end

  def test_bilingual_readme_top_places_release_preview_summary_and_scope_disclosure
    en = File.read(File.join(ROOT, "README.md"), encoding: "utf-8")
    ja = File.read(File.join(ROOT, "README.ja.md"), encoding: "utf-8")
    en_top = en[0, 8000].downcase
    ja_top = ja[0, 8000].downcase

    G::README_EN_TOP_MARKERS.each do |marker|
      assert_includes en_top, marker.downcase, "README.md top missing #{marker.inspect}"
    end
    G::README_JA_TOP_MARKERS.each do |marker|
      assert_includes ja_top, marker.downcase, "README.ja.md top missing #{marker.inspect}"
    end
    assert_includes en, "saved candidate replay, not real AI inference"
    assert_includes en, "measured=false"
    assert_includes ja, "保存済み候補の再生"
    assert_includes ja, "measured=false"
  end
end
