# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "fileutils"
require "tmpdir"
require_relative "../lib/rails_formal/phase1_corpus_repro"

class Phase1CorpusReproTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)

  def test_all_six_remaining_phase1_defects_confirmed_with_executable_regression
    RailsFormal::Phase1CorpusRepro::CASE_IDS.each do |cid|
      ev_path = File.join(REPO_ROOT, "external_evaluations", "phase1_repro", cid, "evidence.json")
      assert File.file?(ev_path), "missing evidence.json for #{cid}"
      ev = JSON.parse(File.read(ev_path, encoding: "utf-8"))

      assert_equal "ConfirmedDefect", ev["classification"], "#{cid} must be ConfirmedDefect: #{ev['conditions']}"
      assert_equal "known_historical_defect_reproduction", ev["reproduction_category"]
      assert_equal false, ev["counted_as_unknown_auto_discovery"]
      assert_equal true, ev.dig("conditions", "source_authenticity_verified")
      assert_equal true, ev.dig("conditions", "before_violates_spec")
      assert_equal true, ev.dig("conditions", "after_resolves_same_counterexample")
      assert_equal true, ev.dig("conditions", "before_normal_control_passes")
      assert_equal true, ev.dig("conditions", "after_normal_control_passes")
      assert_equal true, ev.dig("generated_regression_verification", "fails_before_and_passes_after")
      assert_equal false, ev.dig("generated_regression_verification", "before_run", "passed")
      assert_equal true, ev.dig("generated_regression_verification", "after_run", "passed")
    end
  end

  def test_live_repro_and_tamper_detection_on_sample_case
    ev = RailsFormal::Phase1CorpusRepro.run_case(
      case_id: "chatwoot_defect_20",
      repo_root: REPO_ROOT,
      write_evidence: false
    )
    assert_equal "ConfirmedDefect", ev["classification"]
    assert_equal true, ev.dig("generated_regression_verification", "fails_before_and_passes_after")

    Dir.mktmpdir("phase1-tamper") do |dir|
      src_case = File.join(REPO_ROOT, "external_evaluations", "phase1_repro", "chatwoot_defect_20")
      dst_case = File.join(dir, "external_evaluations", "phase1_repro", "chatwoot_defect_20")
      FileUtils.mkdir_p(File.dirname(dst_case))
      FileUtils.cp_r(src_case, dst_case)
      bf = File.join(dst_case, "upstream", "portal_article_markdown_renderer_before.rb")
      File.write(bf, File.read(bf) + "\n# tampered\n")

      tampered = RailsFormal::Phase1CorpusRepro.run_case(
        case_id: "chatwoot_defect_20",
        repo_root: dir,
        write_evidence: false
      )
      assert_equal "SourceAuthenticityFailed", tampered["classification"]
    end
  end
end
