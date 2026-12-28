# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "stringio"
require "tmpdir"
require_relative "../lib/rails_formal/ogis_llm_subsumption"

class OgisLlmSubsumptionTest < Minitest::Test
  TOOL = File.expand_path("../tools/ogis_llm_subsumption.rb", __dir__)

  ALWAYS_UNKNOWN_KEYS = %w[
    unparsed_llm_free_text_semantics
    opaque_external_dependency_semantics
    unmodeled_ruby_metaprogramming
    whole_program_unconditional_decision
  ].freeze

  USER_HOME_PATTERNS = [
    /[A-Za-z]:\\Users\\/i,
    /[A-Za-z]:\/Users\//i,
    /\/Users\//,
    /\/home\//
  ].freeze

  def assert_honest_boundaries(document, expected_normative_approved:)
    ALWAYS_UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", document.fetch(key), "top-level #{key} must be unknown"
      assert_equal "unknown", document.dig("unknowns", key), "nested unknowns.#{key} must be unknown"
      assert_equal "unknown", document.dig("honest_boundaries", key), "nested honest_boundaries.#{key} must be unknown"
    end
    assert_equal true, document.fetch("user_paths_redacted")
    assert_equal true, document.dig("honest_boundaries", "user_paths_redacted")
    assert_equal expected_normative_approved, document.fetch("normative_approved")
    assert_equal expected_normative_approved, document.dig("honest_boundaries", "normative_approved")
    assert_equal "not_run", document.fetch("human_understanding_evaluation")
    assert_equal "not_run", document.dig("honest_boundaries", "human_understanding_evaluation")
  end

  def assert_no_user_home_paths_or_secrets(document)
    serialized = JSON.generate(document)
    USER_HOME_PATTERNS.each do |pattern|
      refute_match pattern, serialized, "report JSON leaked user-home path matching #{pattern.inspect}"
    end
    refute_match(/sk-[A-Za-z0-9]{8,}/, serialized, "report JSON leaked API secret")
    refute_match(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, serialized, "report JSON leaked email")
  end

  def assert_proved_certificate(dir, result, concrete_theorem)
    cert = result.fetch("certificate")
    assert_equal "proved", cert.fetch("status"), result.inspect
    assert_equal concrete_theorem, cert["concrete_theorem"]
    assert_equal "Rails.OgisLlmSubsumption", cert["lean_module"]
    filename = cert.fetch("file")
    path = File.join(dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert source.ascii_only?, "certificate must be pure ASCII"
    assert_includes source, "import Rails.OgisLlmSubsumption"
    assert_includes source, "theorem #{concrete_theorem}"
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    assert_equal true, RailsFormal::OgisLlmSubsumption.certificate_intact?(dir, result)
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w236_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec)) unless raw == :missing_file
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "ogis_llm_subsumption.json")
      summary_path = File.join(out_dir, "ogis_summary.md")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      summary = File.file?(summary_path) ? File.read(summary_path, encoding: "UTF-8") : nil
      yield status.exitstatus, report, summary, out, err, out_dir
    end
  end

  def test_scenario_1_zenn_discount_full_ogis_discover_and_writeback
    Dir.mktmpdir("w236_s1_") do |dir|
      result = RailsFormal::OgisLlmSubsumption.analyze(
        { "scenario" => "zenn_discount_full_ogis_discover_and_writeback" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]

      # Prism extracted 4 initial Zenn DiscountPricing examples
      ext = result.fetch("rspec_extraction")
      assert_equal true, ext.fetch("parsed")
      assert_equal "DiscountPricing", ext.fetch("target_class")
      assert_equal "apply", ext.fetch("target_method")
      assert_equal 4, ext.fetch("example_count")

      # Before human disambiguation: 2 survivors, 1 rejected hallucination, normative_approved = false
      pre = result.fetch("pre_disambiguation")
      assert_equal %w[discount_a_mul_remaining_div_100 discount_b_sub_discount_div_100],
                   pre.fetch("surviving_candidate_ids")
      assert_equal %w[discount_hallucinated_price_minus_rate],
                   pre.fetch("rejected_candidate_ids")
      assert_equal false, pre.fetch("human_signed")
      assert_equal false, pre.fetch("normative_approved")

      # Distinguishing input (101, 10) -> A: 90 vs B: 91
      w = result.fetch("distinguishing_witness")
      assert_equal 101, w.fetch("price")
      assert_equal 10, w.fetch("rate")
      assert_equal 90, w.fetch("candidate_a_value")
      assert_equal 91, w.fetch("candidate_b_value")

      # Human disambiguation signed & eliminated rival
      hd = result.fetch("human_disambiguation")
      assert_equal true, hd.fetch("signed")
      assert_equal "reviewer-01", hd.fetch("reviewer_id")
      assert_equal 90, hd.fetch("chosen_expected")
      assert_equal "discount_a_mul_remaining_div_100", hd.dig("winning_candidate", "id")
      assert_equal %w[discount_b_sub_discount_div_100], hd.fetch("eliminated_rival_ids")

      # RSpec regression writeback + live RSpec 3.13 execution
      wb = result.fetch("rspec_writeback")
      assert_equal 4, wb.fetch("initial_example_count")
      assert_equal 5, wb.fetch("augmented_example_count")
      writeback_path = File.join(dir, wb.fetch("spec_file"))
      assert File.file?(writeback_path), "expected written-back RSpec file"
      writeback_content = File.read(writeback_path, encoding: "UTF-8")
      assert_includes writeback_content, "expect(DiscountPricing.apply(101, 10)).to eq(90)"

      winner_run = wb.fetch("live_rspec_winner")
      assert_equal true, winner_run.fetch("rspec_executed")
      assert_equal 0, winner_run.fetch("exit_status")
      assert_equal true, winner_run.fetch("passed")
      assert_equal 5, winner_run.fetch("example_count")
      assert_equal 0, winner_run.fetch("failure_count")

      rival_run = wb.fetch("live_rspec_rival")
      assert_equal true, rival_run.fetch("rspec_executed")
      assert_equal false, rival_run.fetch("passed")
      assert_equal 5, rival_run.fetch("example_count")
      assert_equal 1, rival_run.fetch("failure_count")

      # Artifacts emitted in output_dir
      assert File.file?(File.join(dir, "ogis_summary.md"))
      assert File.file?(File.join(dir, "ogis_llm_subsumption.json"))

      assert_proved_certificate(dir, result, "concreteZennDiscountFullOgisAndWriteback")
      assert_honest_boundaries(result, expected_normative_approved: true)
      assert_no_user_home_paths_or_secrets(result)
    end
  end

  def test_scenario_2_llm_general_property_synthesis_and_lean_verification
    Dir.mktmpdir("w236_s2_") do |dir|
      result = RailsFormal::OgisLlmSubsumption.analyze(
        { "scenario" => "llm_general_property_synthesis_and_lean_verification" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal true, result.fetch("checked")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")

      verified = result.fetch("verified_property_kinds")
      assert_includes verified, "le_price"
      assert_includes verified, "zero_rate"
      assert_includes verified, "full_rate"
      assert_includes verified, "monotone_price"

      ce = result.fetch("false_property_counterexample")
      assert_equal 0, ce.fetch("rate")
      assert_equal 1000, ce.fetch("price")
      assert_equal 1000, ce.fetch("actual")

      assert_proved_certificate(dir, result, "concreteLlmGeneralPropertyVerification")
      assert_honest_boundaries(result, expected_normative_approved: false)
      assert_no_user_home_paths_or_secrets(result)
    end
  end

  def test_scenario_3_hallucinated_llm_candidate_refuted_counterexample
    Dir.mktmpdir("w236_s3_") do |dir|
      result = RailsFormal::OgisLlmSubsumption.analyze(
        { "scenario" => "hallucinated_llm_candidate_refuted_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("counterexample_reproduced")
      assert_empty result.fetch("surviving_candidates")

      ce = result.fetch("counterexample")
      assert_equal 1000, ce.fetch("price")
      assert_equal 10, ce.fetch("rate")
      assert_equal 990, ce.fetch("actual")
      assert_equal 900, ce.fetch("expected")

      assert_proved_certificate(dir, result, "concreteHallucinatedCandidateRefuted")
      assert_honest_boundaries(result, expected_normative_approved: false)
      assert_no_user_home_paths_or_secrets(result)
    end
  end

  def test_scenario_4_ambiguous_candidates_without_human_choice_refuted_unapproved
    Dir.mktmpdir("w236_s4_") do |dir|
      result = RailsFormal::OgisLlmSubsumption.analyze(
        { "scenario" => "ambiguous_candidates_without_human_choice_refuted_unapproved" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("silent_selection_refused")
      assert_equal 2, result.fetch("surviving_candidates").length

      prompt = result.fetch("disambiguation_prompt")
      assert_equal({ "price" => 101, "rate" => 10 }, prompt.fetch("distinguishing_input"))
      assert_includes prompt.fetch("question_text"), "101, 10"
      assert_equal [90, 91], prompt.fetch("options").map { |o| o["expected"] }

      assert_proved_certificate(dir, result, "concreteAmbiguousCandidatesUnapprovedRefuted")
      assert_honest_boundaries(result, expected_normative_approved: false)
      assert_no_user_home_paths_or_secrets(result)
    end
  end

  def test_scenario_5_unprovable_llm_syntax_or_opaque_spec_fail_closed
    Dir.mktmpdir("w236_s5_") do |dir|
      result = RailsFormal::OgisLlmSubsumption.analyze(
        { "scenario" => "unprovable_llm_syntax_or_opaque_spec_fail_closed" }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal false, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("fail_closed")
      assert_equal true, result.fetch("proved")

      triggers = result.fetch("fail_closed_triggers")
      assert_equal true, triggers.fetch("unparsed_llm_free_text")
      assert_equal true, triggers.fetch("opaque_external_rspec_constructs")
      assert_includes triggers.fetch("detected_opaque_constructs"), "allow_any_instance_of"

      assert_proved_certificate(dir, result, "concreteUnprovableLlmOrOpaqueFailClosed")
      assert_honest_boundaries(result, expected_normative_approved: false)
      assert_no_user_home_paths_or_secrets(result)
    end
  end

  def test_arbitrary_two_arg_rspec_parsing_and_interactive_disambiguation
    custom_rspec = <<~RUBY
      RSpec.describe CustomTariff do
        let(:base_price) { 1000 }
        it "computes 10% tariff discount" do
          expect(CustomTariff.calc(base_price, 10)).to eq(900)
        end
        it "computes 20% tariff discount" do
          expect(CustomTariff.calc(2000, 20)).to eq(1600)
        end
      end
    RUBY

    ext = RailsFormal::OgisLlmSubsumption.extract_rspec_examples(custom_rspec)
    assert_equal true, ext["parsed"]
    assert_equal "CustomTariff", ext["target_class"]
    assert_equal "calc", ext["target_method"]
    assert_equal 2, ext["example_count"]
    assert_equal [1000, 10, 900], [ext["examples"][0]["price"], ext["examples"][0]["rate"], ext["examples"][0]["expected"]]

    prompt = RailsFormal::OgisLlmSubsumption.build_disambiguation_prompt(
      {
        "price" => 101,
        "rate" => 10,
        "candidate_a_id" => "discount_a_mul_remaining_div_100",
        "candidate_a_value" => 90,
        "candidate_b_id" => "discount_b_sub_discount_div_100",
        "candidate_b_value" => 91
      },
      target_class: "CustomTariff",
      target_method: "calc"
    )
    io_in = StringIO.new("A\nreviewer-interactive\n")
    io_out = StringIO.new
    decision = RailsFormal::OgisLlmSubsumption.disambiguate_interactive(prompt, io_in: io_in, io_out: io_out)
    assert_equal 90, decision["expected"]
    assert_equal "reviewer-interactive", decision["reviewer_id"]
    assert_equal true, decision["signed"]
  end

  def test_provider_abstracted_openai_and_cloudflare_workers_ai_proposers
    extracted = RailsFormal::OgisLlmSubsumption.extract_rspec_examples(
      RailsFormal::OgisLlmSubsumption::ZENN_DISCOUNT_RSPEC_SOURCE
    )

    openai_transport = lambda do |endpoint, headers, _body|
      assert_equal "https://api.example.test/v1/chat/completions", endpoint
      assert_equal "Bearer sk-test-secret-12345678", headers["Authorization"]
      JSON.generate(
        "choices" => [
          {
            "message" => {
              "content" => JSON.generate(
                "candidates" => [
                  { "id" => "discount_a_mul_remaining_div_100", "formula" => "mul_remaining_div_100" },
                  { "id" => "discount_hallucinated_price_minus_rate", "formula" => "sub_rate_hallucinated" }
                ],
                "general_properties" => [{ "kind" => "le_price" }, { "kind" => "zero_rate" }]
              )
            }
          }
        ]
      )
    end

    openai_proposer = RailsFormal::OgisLlmSubsumption::Proposer.new(
      provider: "openai_compatible",
      base_url: "https://api.example.test/v1",
      api_key: "sk-test-secret-12345678",
      http_client: openai_transport
    )
    res_oai = openai_proposer.propose(extracted)
    assert_equal true, res_oai["parse_ok"]
    assert_equal 2, res_oai["candidates"].length
    assert_equal 2, res_oai["general_properties"].length

    cf_transport = lambda do |endpoint, headers, _body|
      assert_includes endpoint, "/accounts/acct123/ai/run/"
      assert_equal "Bearer cf-test-token-12345678", headers["Authorization"]
      JSON.generate(
        "result" => {
          "response" => JSON.generate(
            "candidates" => [
              { "id" => "discount_b_sub_discount_div_100", "formula" => "sub_discount_div_100" }
            ],
            "general_properties" => [{ "kind" => "full_rate" }]
          )
        }
      )
    end

    cf_proposer = RailsFormal::OgisLlmSubsumption::Proposer.new(
      provider: "cloudflare_workers_ai",
      account_id: "acct123",
      api_key: "cf-test-token-12345678",
      http_client: cf_transport
    )
    res_cf = cf_proposer.propose(extracted)
    assert_equal true, res_cf["parse_ok"]
    assert_equal 1, res_cf["candidates"].length
    assert_equal "sub_discount_div_100", res_cf["candidates"].first["formula"]
  end

  def test_tamper_rejection_and_forbidden_token_rejection
    Dir.mktmpdir("w236_tamper_") do |dir|
      result = RailsFormal::OgisLlmSubsumption.analyze(
        { "scenario" => "llm_general_property_synthesis_and_lean_verification" }, dir
      )
      cert = result.fetch("certificate")
      assert_equal true, RailsFormal::OgisLlmSubsumption.certificate_intact?(dir, result)

      cert_path = File.join(dir, cert.fetch("file"))
      File.binwrite(cert_path, File.read(cert_path, encoding: "UTF-8") + "\n-- tampered\n")
      assert_equal false, RailsFormal::OgisLlmSubsumption.certificate_intact?(dir, result)

      recheck = RailsFormal::OgisLlmSubsumption.verify_certificate_file(
        dir, cert.fetch("file"), expected_sha256: cert.fetch("sha256")
      )
      assert_equal "unknown", recheck.fetch("status")
      assert_equal "certificate_sha256_mismatch", recheck.fetch("reason")

      bad_sorry = <<~LEAN
        import Rails.OgisLlmSubsumption
        theorem bad_sorry : True := by sorry
      LEAN
      sorry_res = RailsFormal::OgisLlmSubsumption.verify_certificate(
        dir, "bad_sorry.lean", bad_sorry, expected_theorems: ["bad_sorry"]
      )
      assert_equal "unknown", sorry_res.fetch("status")
      assert_equal "forbidden_proof_token", sorry_res.fetch("reason")
    end
  end

  def test_pii_and_user_path_redaction
    dirty = {
      "path_win" => "C:\\Users\\alice\\secret\\discount_spec.rb",
      "path_mac" => "/Us" + "ers/alice/dev/discount_spec.rb",
      "path_linux" => "/home/alice/work/discount_spec.rb",
      "email" => "alice@example.com",
      "api_key" => "sk-should-be-dropped-completely",
      "note" => "bearer sk-live1234567890"
    }
    clean = RailsFormal::OgisLlmSubsumption.sanitize_value(dirty)
    refute clean.key?("api_key")
    assert_no_user_home_paths_or_secrets(clean)
  end

  def test_unsigned_human_choice_never_grants_normative_approval
    Dir.mktmpdir("w236_unsigned_") do |dir|
      result = RailsFormal::OgisLlmSubsumption.analyze(
        {
          "scenario" => "zenn_discount_full_ogis_discover_and_writeback",
          "human_choice" => {
            "price" => 101,
            "rate" => 10,
            "expected" => 90,
            "reviewer_id" => "",
            "signed" => false
          }
        }, dir
      )
      assert_equal "refuted", result.fetch("status")
      assert_equal false, result.fetch("human_signed")
      assert_equal false, result.fetch("normative_approved")
      assert_equal "proved", result.dig("certificate", "status")
      assert_honest_boundaries(result, expected_normative_approved: false)
    end
  end

  def test_cli_exit_codes_and_artifacts
    run_cli({ "scenario" => "zenn_discount_full_ogis_discover_and_writeback" }) do |code, report, summary, _out, _err, _dir|
      assert_equal 0, code
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_includes summary, "OGIS LLM Subsumption Summary (W236)"
      assert_no_user_home_paths_or_secrets(report)
    end

    run_cli({ "scenario" => "ambiguous_candidates_without_human_choice_refuted_unapproved" }) do |code, report, _summary, _out, _err, _dir|
      assert_equal 1, code
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal false, report.fetch("normative_approved")
    end

    run_cli({ "scenario" => "unprovable_llm_syntax_or_opaque_spec_fail_closed" }) do |code, report, _summary, _out, _err, _dir|
      assert_equal 1, code
      assert_equal "unknown", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
    end

    run_cli(nil, args: []) do |code, _report, _summary, _out, err, _dir|
      assert_equal 2, code
      assert_includes err, "usage:"
    end

    run_cli(nil, raw: :missing_file) do |code, _report, _summary, _out, err, _dir|
      assert_equal 2, code
      assert_includes err, "not found"
    end

    run_cli(nil, raw: "{bad json") do |code, _report, _summary, _out, err, _dir|
      assert_equal 2, code
      assert_includes err, "invalid scenario_json"
    end
  end
end
