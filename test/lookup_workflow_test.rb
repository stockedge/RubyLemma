# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/prefix_rules"
require_relative "../lib/rails_formal/exclude_prefix_rules"
require_relative "../lib/rails_formal/substring_rules"
require_relative "../lib/rails_formal/exclude_substring_rules"

class LookupWorkflowTest < Minitest::Test
  CLI = File.expand_path("../tools/spec_workflow.rb", __dir__)
  ROOT = File.expand_path("..", __dir__)
  LEAVE_TEST = File.join(ROOT, "rails_example", "test", "leave_effects_test.rb")
  LEAVE_IMPL = File.join(ROOT, "rails_example", "app", "effects", "leave_effects.rb")

  def test_string_rules_accept_typed_scalar_inputs_and_emit_matching_lean_parameter_types
    cases = [
      [RailsFormal::PrefixRules, { "affix" => "start", "needle" => "al" }, "alpha",
       { "affix" => "start", "needle" => "a" }, "apple"],
      [RailsFormal::ExcludePrefixRules, { "affix" => "start", "needle" => "zz" }, "alpha",
       { "affix" => "end", "needle" => "qq" }, "omega"],
      [RailsFormal::SubstringRules, { "needle" => "ph" }, "alpha", { "needle" => "a" }, "apple"],
      [RailsFormal::ExcludeSubstringRules, { "needle" => "zz" }, "alpha", { "needle" => "qq" }, "omega"]
    ]

    cases.each do |rules, constraint, observed, second_constraint, second_observed|
      row = constraint.merge("input" => ["plan λ\n\"quoted\"", true, 3], "observed" => observed,
                             "polarity" => "to", "evidence_id" => "typed-input")
      second_row = second_constraint.merge("input" => ["another", false, 9], "observed" => second_observed,
                                           "polarity" => "to", "evidence_id" => "second-typed-input")
      target = { "class" => "Label", "method" => "of" }
      domain = rules.name.split("::").last
      artifact = rules.synthesize([row, second_row], domain, target)
      assert_equal "candidates_generated", artifact["status"], rules.name
      assert_equal "recorded_input_lookup_plus_constant_output_hypotheses", artifact.fetch("search_scope"), rules.name
      assert_equal false, artifact.fetch("candidate_space_complete"), rules.name
      assert rules.applicable?(artifact, row.fetch("input")), rules.name
      unseen = ["unseen", true, 4]
      assert rules.applicable?(artifact, unseen), rules.name
      constant_candidate = artifact.fetch("candidates").find { |candidate| candidate["output_mode"] == "constant_output" }
      refute_nil constant_candidate, rules.name
      expected_id = Digest::SHA256.hexdigest(JSON.generate([
        target, domain,
        artifact.fetch("constraints"), constant_candidate.fetch("outputs"), "constant_output"
      ]))
      assert_equal expected_id, constant_candidate.fetch("candidate_id"), rules.name
      artifact.fetch("constraints").each do |constraint_row|
        assert rules.holds?(constraint_row, constant_candidate.fetch("outputs").first), rules.name
      end
      constant_evaluator = rules.evaluators(artifact).find { |candidate| candidate["id"] == constant_candidate.fetch("candidate_id") }
      assert_equal constant_candidate.fetch("outputs").first, constant_evaluator.fetch("eval").call(unseen), rules.name
      assert_match(/candidate_\d+_total/, rules.lean_source(artifact), rules.name)
      source = rules.lean_source(artifact)
      assert_match(/\(x0 : String\).*\(x1 : Bool\).*\(x2 : Int\)/, source, rules.name)
      stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: source, chdir: ROOT)
      assert status.success?, "#{rules.name}: #{stderr}\n#{stdout}"
      refute_match(/sorryAx|admitted/i, "#{stderr}\n#{stdout}", rules.name)
      assert_equal "unsupported_input", rules.synthesize([row.merge("input" => [nil])], "domain", {}).fetch("status")
      assert_equal "unsupported_input", rules.synthesize([row, row.merge("input" => ["plan λ\n\"quoted\"", 3, true])], "domain", {}).fetch("status")
    end
  end

  def run_cli(*args, expect_success: true)
    out, err, status = Open3.capture3(RbConfig.ruby, CLI, *args, "--state", @state)
    assert status.success?, err if expect_success
    JSON.parse(out)
  end

  def test_classify_lookup_answers_observed_inputs_and_keeps_unseen_inputs_unknown
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      extract = run_cli("extract", "--minitest", LEAVE_TEST, "--class", "LeaveEffects", "--method", "classify")
      assert_operator extract.dig("counts", "success").to_i, :>=, 1
      gen = run_cli("generalize")
      assert_equal "lookup", gen["domain"]
      assert_equal "candidates_generated", gen["status"]
      assert_equal false, gen["normative_approved"]
      dist = run_cli("distinguish")
      assert_equal "ambiguity_witness_found", dist["status"]
      assert_equal "lean_checked", dist.dig("proof", "status")
      assert_equal false, dist["candidate_space_complete"]
      observed = run_cli("ask", "--input", '["BEGIN"]')
      assert_equal ["transaction_begin", nil, "begin"], observed["answer"]
      unseen = run_cli("ask", "--input", '["DELETE FROM leave_requests"]')
      refute_equal "candidates_generated", unseen["status"]
      assert_nil unseen["answer"]
      refute_equal ["transaction_begin", nil, "begin"], unseen["answer"]

      correspond = run_cli("correspond", "--impl-file", LEAVE_IMPL, "--impl-class", "LeaveEffects", "--impl-method", "classify")
      assert_equal "matched_on_probes", correspond["status"]
      assert_equal "recorded_inputs_only", correspond["scope"]
      assert_equal false, correspond["impl_correspondence_verified"]

      %w[rails_effect_contract.rb lean_contract.json].each do |name|
        FileUtils.cp(File.join(ROOT, "rails_example", "app", "effects", name), dir)
      end
      mutated = File.join(dir, "mutated_leave_effects.rb")
      FileUtils.cp(LEAVE_IMPL, mutated)
      File.write(mutated, File.read(mutated).sub('return ["transaction_begin", nil, "begin"]',
                                                 'return ["transaction_commit", nil, "begin"]'))
      bad = run_cli("correspond", "--impl-file", mutated, "--impl-class", "LeaveEffects", "--impl-method", "classify")
      assert_equal "counterexample", bad["status"]
      refute_equal "matched_on_probes", bad["status"]
    end
  end

  def test_string_be_eq_pins_the_specified_string_without_using_a_failed_claim
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "cost.rb")
      File.write(impl, 'class Cost; def self.price(n) = "x"; end')
      path = File.join(dir, "str_eq_spec.rb")
      File.write(path, <<~SPEC)
        require_relative "cost"
        RSpec.describe Cost do
          it "pins the string" do
            expect(Cost.price(3)).to be == "x"
          end

          it "rejects the wrong string" do
            expect(Cost.price(3)).to be == "y"
          end
        end
      SPEC
      assert_equal true, "x" == "x"
      refute_equal true, "x" == "y"
      extracted = run_cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
      pinned = extracted["expectations"].find { |row| row["expected_value"] == "x" }
      wrong = extracted["expectations"].find { |row| row["expected_value"] == "y" }
      assert_equal "extracted", pinned["extraction_status"]
      assert_equal "passed", pinned["execution_status"]
      assert_equal "==", pinned.dig("matcher", "name")
      refute_equal "passed", wrong["execution_status"]

      doc = run_cli("generalize")
      assert_equal "candidates_generated", doc["status"]
      refute_equal "missing_example", doc["status"]
      assert_equal "lookup", doc["domain"]
      refute_equal "bounds", doc["domain"]
      assert_equal ["x"], doc["training_examples_checked"].map { |row| row["output"] }
      refute_equal ["y"], doc["training_examples_checked"].map { |row| row["output"] }
      observed = run_cli("ask", "--input", "[3]")
      assert_equal "x", observed["answer"]
      refute_equal "y", observed["answer"]
      unseen = run_cli("ask", "--input", "[9]")
      assert_nil unseen["answer"]
      refute_equal "x", unseen["answer"]
      assert_equal false, doc["normative_approved"]
    end
  end

  def test_not_to_string_be_eq_does_not_treat_the_observed_string_as_specified
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "cost.rb")
      File.write(impl, 'class Cost; def self.price(n) = "y"; end')
      path = File.join(dir, "not_str_eq_spec.rb")
      File.write(path, <<~SPEC)
        require_relative "cost"
        RSpec.describe Cost do
          it "rejects x" do
            expect(Cost.price(3)).not_to be == "x"
          end
        end
      SPEC
      assert_equal true, !("y" == "x")
      refute_equal true, "y" == "x"
      run_cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
      doc = run_cli("generalize")
      refute_equal "candidates_generated", doc["status"]
      refute_equal "lookup", doc["domain"]
      assert_equal "missing_example", doc["status"]
      refute_equal ["y"], Array(doc["training_examples_checked"]).map { |row| row["output"] }
      assert_equal false, doc["normative_approved"]
    end
  end

  def test_start_with_generates_prefix_candidates_without_treating_alpha_as_specified
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "label.rb")
      File.write(impl, 'class Label; def self.of(n) = "alpha"; end')
      path = File.join(dir, "prefix_spec.rb")
      File.write(path, <<~SPEC)
        require_relative "label"
        RSpec.describe Label do
          it "starts with al" do
            expect(Label.of(1)).to start_with("al")
          end

          it "rejects a missing prefix" do
            expect(Label.of(1)).to start_with("zz")
          end
        end
      SPEC
      assert_equal true, "alpha".start_with?("al")
      refute_equal true, "alpha".start_with?("zz")
      refute_equal "al", "alpha"
      extracted = run_cli("extract", "--spec", path, "--class", "Label", "--method", "of")
      prefix = extracted["expectations"].find { |row| row["expected_value"] == "al" }
      wrong = extracted["expectations"].find { |row| row["expected_value"] == "zz" }
      assert_equal "extracted", prefix["extraction_status"]
      assert_equal "passed", prefix["execution_status"]
      assert_equal "alpha", prefix["observed_value"]
      refute_equal "passed", wrong["execution_status"]

      doc = run_cli("generalize")
      assert_equal "candidates_generated", doc["status"]
      refute_equal "missing_example", doc["status"]
      assert_equal "prefix", doc["domain"]
      refute_equal "lookup", doc["domain"]
      assert_equal ["al"], doc["training_examples_checked"].map { |row| row["needle"] }
      assert_equal ["start"], doc["training_examples_checked"].map { |row| row["affix"] }
      assert_equal ["alpha"], doc["training_examples_checked"].map { |row| row["observed"] }
      refute_equal ["alpha"], doc["training_examples_checked"].map { |row| row["needle"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal "alpha", query["answer"]
      refute_equal "al", query["answer"]
      observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal "alpha", observed["answer"]
      witness = run_cli("distinguish")
      assert_equal [1], witness["distinguishing_input"]
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal true, witness["output_a"].start_with?("al")
      assert_equal true, witness["output_b"].start_with?("al")
      subsumption = run_cli("subsumption", "--check")
      assert_equal "lean_checked", subsumption["status"], subsumption.inspect
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_operator replay.fetch("checked_output_probes"), :>, 0
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, 'class Label; def self.of(n) = "zeta"; end')
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal "zeta", bad.dig("counterexample", "observed")
      assert_equal false, doc["normative_approved"]
      unseen = run_cli("ask", "--input", "[9]")
      assert_equal "underspecified", unseen["status"]
      assert_nil unseen["answer"]
    end
  end

  def test_end_with_generates_suffix_candidates_and_regexp_or_negation_stay_unspecified
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "label.rb")
      File.write(impl, 'class Label; def self.of(n) = "alpha"; end')
      path = File.join(dir, "suffix_spec.rb")
      File.write(path, <<~SPEC)
        require_relative "label"
        RSpec.describe Label do
          it "ends with ha" do
            expect(Label.of(1)).to end_with("ha")
          end
        end
      SPEC
      assert_equal true, "alpha".end_with?("ha")
      refute_equal true, "alpha".end_with?("zz")
      refute_equal "ha", "alpha"
      run_cli("extract", "--spec", path, "--class", "Label", "--method", "of")
      doc = run_cli("generalize")
      assert_equal "candidates_generated", doc["status"]
      assert_equal "prefix", doc["domain"]
      refute_equal "lookup", doc["domain"]
      assert_equal ["ha"], doc["training_examples_checked"].map { |row| row["needle"] }
      assert_equal ["end"], doc["training_examples_checked"].map { |row| row["affix"] }
      refute_equal ["alpha"], doc["training_examples_checked"].map { |row| row["needle"] }
      assert_nil run_cli("ask", "--input", "[1]")["answer"]
      suffix_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", suffix_replay["status"], suffix_replay.inspect
      assert_equal "verified_on_probes", suffix_replay["translation"]
      assert_operator suffix_replay.fetch("checked_output_probes"), :>, 0
      assert_equal false, doc["normative_approved"]

      regexp_path = File.join(dir, "regexp_prefix_spec.rb")
      File.write(regexp_path, <<~SPEC)
        require_relative "label"
        RSpec.describe Label do
          it "starts with a regexp" do
            expect(Label.of(1)).to start_with(/al/)
          end
        end
      SPEC
      assert_equal true, "alpha".start_with?(/al/)
      refute_equal "al", "alpha"
      regexp_extract = run_cli("extract", "--extended", "--spec", regexp_path, "--class", "Label", "--method", "of")
      regexp_row = regexp_extract["expectations"].find { |row| row.dig("matcher", "name") == "start_with" }
      refute_equal "passed", regexp_row["execution_status"]
      regexp = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", regexp["status"]
      refute_equal "lookup", regexp["domain"]
      assert_equal "missing_example", regexp["status"]
      assert_equal false, regexp["normative_approved"]

      negated_path = File.join(dir, "not_prefix_spec.rb")
      File.write(negated_path, <<~SPEC)
        require_relative "label"
        RSpec.describe Label do
          it "does not start with zz" do
            expect(Label.of(1)).not_to start_with("zz")
          end
        end
      SPEC
      assert_equal true, !"alpha".start_with?("zz")
      negated_extract = run_cli("extract", "--spec", negated_path, "--class", "Label", "--method", "of")
      assert_equal "passed", negated_extract["expectations"].first["execution_status"]
      assert_equal "alpha", negated_extract["expectations"].first["observed_value"]
      negated = run_cli("generalize")
      assert_equal "candidates_generated", negated["status"]
      refute_equal "missing_example", negated["status"]
      assert_equal "exclude_prefix", negated["domain"]
      refute_equal "prefix", negated["domain"]
      refute_equal "lookup", negated["domain"]
      assert_equal ["zz"], negated["training_examples_checked"].map { |row| row["needle"] }
      assert_equal ["start"], negated["training_examples_checked"].map { |row| row["affix"] }
      assert_equal ["alpha"], negated["training_examples_checked"].map { |row| row["observed"] }
      refute_equal ["alpha"], negated["training_examples_checked"].map { |row| row["needle"] }
      negated_query = run_cli("ask", "--input", "[1]")
      assert_nil negated_query["answer"]
      refute_equal "alpha", negated_query["answer"]
      negated_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal "alpha", negated_observed["answer"]
      negated_witness = run_cli("distinguish")
      assert_equal [1], negated_witness["distinguishing_input"]
      refute_equal negated_witness["output_a"], negated_witness["output_b"]
      refute negated_witness["output_a"].start_with?("zz")
      refute negated_witness["output_b"].start_with?("zz")
      subsumption = run_cli("subsumption", "--check")
      assert_equal "lean_checked", subsumption["status"], subsumption.inspect
      negated_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", negated_replay["status"], negated_replay.inspect
      assert_equal "verified_on_probes", negated_replay["translation"]
      assert_operator negated_replay.fetch("checked_output_probes"), :>, 0
      assert_equal false, negated_replay["impl_correspondence_verified"]
      File.write(impl, 'class Label; def self.of(n) = "zzebra"; end')
      negated_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", negated_bad["status"], negated_bad.inspect
      assert_equal "zzebra", negated_bad.dig("counterexample", "observed")
      assert_equal false, negated["normative_approved"]

      File.write(impl, 'class Label; def self.of(n) = "alpha"; end')
      failed_prefix_path = File.join(dir, "failed_not_prefix_spec.rb")
      File.write(failed_prefix_path, <<~SPEC)
        require_relative "label"
        RSpec.describe Label do
          it "claims al is not a prefix" do
            expect(Label.of(1)).not_to start_with("al")
          end
        end
      SPEC
      assert_equal true, "alpha".start_with?("al")
      failed_prefix_extract = run_cli("extract", "--spec", failed_prefix_path, "--class", "Label", "--method", "of")
      refute_equal "passed", failed_prefix_extract["expectations"].first["execution_status"]
      failed_prefix = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_prefix["status"]
      assert_equal "missing_example", failed_prefix["status"]
      assert_equal false, failed_prefix["normative_approved"]

      File.write(impl, 'class Label; def self.of(n) = "alpha"; end')
      not_suffix_path = File.join(dir, "not_suffix_spec.rb")
      File.write(not_suffix_path, <<~SPEC)
        require_relative "label"
        RSpec.describe Label do
          it "does not end with zz" do
            expect(Label.of(1)).not_to end_with("zz")
          end
        end
      SPEC
      refute_equal true, "alpha".end_with?("zz")
      not_suffix_extract = run_cli("extract", "--spec", not_suffix_path, "--class", "Label", "--method", "of")
      assert_equal "passed", not_suffix_extract["expectations"].first["execution_status"]
      not_suffix = run_cli("generalize")
      assert_equal "candidates_generated", not_suffix["status"]
      assert_equal "exclude_prefix", not_suffix["domain"]
      assert_equal ["zz"], not_suffix["training_examples_checked"].map { |row| row["needle"] }
      assert_equal ["end"], not_suffix["training_examples_checked"].map { |row| row["affix"] }
      refute_equal ["alpha"], not_suffix["training_examples_checked"].map { |row| row["needle"] }
      File.write(impl, 'class Label; def self.of(n) = "jazz"; end')
      not_suffix_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_suffix_bad["status"], not_suffix_bad.inspect
      assert_equal false, not_suffix["normative_approved"]

      File.write(impl, 'class Label; def self.of(n) = "alpha"; end')
      regexp_not_path = File.join(dir, "regexp_not_prefix_spec.rb")
      File.write(regexp_not_path, <<~SPEC)
        require_relative "label"
        RSpec.describe Label do
          it "does not start with a regexp" do
            expect(Label.of(1)).not_to start_with(/zz/)
          end
        end
      SPEC
      regexp_not_extract = run_cli("extract", "--extended", "--spec", regexp_not_path, "--class", "Label", "--method", "of")
      assert_equal "passed", regexp_not_extract["expectations"].first["execution_status"]
      regexp_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", regexp_not["status"]
      refute_equal "exclude_prefix", regexp_not["domain"]
      assert_equal "missing_example", regexp_not["status"]
      assert_equal false, regexp_not["normative_approved"]
    end
  end

  def test_string_include_generates_substring_candidates_without_treating_alpha_as_specified
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "label.rb")
      File.write(impl, 'class Label; def self.of(n) = "alpha"; end')
      path = File.join(dir, "substr_spec.rb")
      File.write(path, <<~SPEC)
        require_relative "label"
        RSpec.describe Label do
          it "includes al" do
            expect(Label.of(1)).to include("al")
          end

          it "rejects a missing substring" do
            expect(Label.of(1)).to include("zz")
          end
        end
      SPEC
      assert_equal true, "alpha".include?("al")
      refute_equal true, "alpha".include?("zz")
      refute_equal "al", "alpha"
      extracted = run_cli("extract", "--spec", path, "--class", "Label", "--method", "of")
      present = extracted["expectations"].find { |row| row["expected_value"] == "al" }
      missing = extracted["expectations"].find { |row| row["expected_value"] == "zz" }
      assert_equal "extracted", present["extraction_status"]
      assert_equal "passed", present["execution_status"]
      assert_equal "alpha", present["observed_value"]
      refute_equal "passed", missing["execution_status"]

      doc = run_cli("generalize")
      assert_equal "candidates_generated", doc["status"]
      refute_equal "missing_example", doc["status"]
      assert_equal "substring", doc["domain"]
      refute_equal "lookup", doc["domain"]
      refute_equal "prefix", doc["domain"]
      assert_equal ["al"], doc["training_examples_checked"].map { |row| row["needle"] }
      assert_equal ["alpha"], doc["training_examples_checked"].map { |row| row["observed"] }
      refute_equal ["alpha"], doc["training_examples_checked"].map { |row| row["needle"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal "alpha", query["answer"]
      refute_equal "al", query["answer"]
      observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal "alpha", observed["answer"]
      witness = run_cli("distinguish")
      assert_equal [1], witness["distinguishing_input"]
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal true, witness["output_a"].include?("al")
      assert_equal true, witness["output_b"].include?("al")
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_operator replay.fetch("checked_output_probes"), :>, 0
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, 'class Label; def self.of(n) = "zeta"; end')
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal "zeta", bad.dig("counterexample", "observed")
      assert_equal false, doc["normative_approved"]
      unseen = run_cli("ask", "--input", "[9]")
      assert_equal "underspecified", unseen["status"]
      assert_nil unseen["answer"]

      File.write(impl, 'class Label; def self.of(n) = "alpha"; end')
      match_path = File.join(dir, "match_spec.rb")
      File.write(match_path, <<~SPEC)
        require_relative "label"
        RSpec.describe Label do
          it "matches al" do
            expect(Label.of(1)).to match("al")
          end
        end
      SPEC
      assert_equal true, "alpha".match?("al")
      refute_equal true, "axb".include?("a.b")
      assert_equal true, "axb".match?("a.b")
      run_cli("extract", "--spec", match_path, "--class", "Label", "--method", "of")
      matched = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", matched["status"]
      refute_equal "substring", matched["domain"]
      assert_equal "missing_example", matched["status"]
      assert_equal false, matched["normative_approved"]

      File.write(impl, 'class Label; def self.of(n) = "alpha"; end')
      not_substr_path = File.join(dir, "not_substr_spec.rb")
      File.write(not_substr_path, <<~SPEC)
        require_relative "label"
        RSpec.describe Label do
          it "rejects zz" do
            expect(Label.of(1)).not_to include("zz")
          end
        end
      SPEC
      refute_equal true, "alpha".include?("zz")
      refute_equal "zz", "alpha"
      not_extracted = run_cli("extract", "--spec", not_substr_path, "--class", "Label", "--method", "of")
      assert_equal "passed", not_extracted["expectations"].first["execution_status"]
      assert_equal "alpha", not_extracted["expectations"].first["observed_value"]
      not_doc = run_cli("generalize")
      assert_equal "candidates_generated", not_doc["status"]
      refute_equal "missing_example", not_doc["status"]
      assert_equal "exclude_substring", not_doc["domain"]
      refute_equal "substring", not_doc["domain"]
      refute_equal "lookup", not_doc["domain"]
      assert_equal ["zz"], not_doc["training_examples_checked"].map { |row| row["needle"] }
      assert_equal ["alpha"], not_doc["training_examples_checked"].map { |row| row["observed"] }
      refute_equal ["alpha"], not_doc["training_examples_checked"].map { |row| row["needle"] }
      not_query = run_cli("ask", "--input", "[1]")
      assert_nil not_query["answer"]
      refute_equal "alpha", not_query["answer"]
      not_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal "alpha", not_observed["answer"]
      not_witness = run_cli("distinguish")
      assert_equal [1], not_witness["distinguishing_input"]
      refute_equal not_witness["output_a"], not_witness["output_b"]
      refute not_witness["output_a"].include?("zz")
      refute not_witness["output_b"].include?("zz")
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_replay["status"], not_replay.inspect
      assert_equal "verified_on_probes", not_replay["translation"]
      assert_operator not_replay.fetch("checked_output_probes"), :>, 0
      assert_equal false, not_replay["impl_correspondence_verified"]
      File.write(impl, 'class Label; def self.of(n) = "pizza"; end')
      not_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_bad["status"], not_bad.inspect
      assert_equal "pizza", not_bad.dig("counterexample", "observed")
      assert_equal false, not_doc["normative_approved"]

      File.write(impl, 'class Label; def self.of(n) = "alpha"; end')
      failed_not_substr_path = File.join(dir, "failed_not_substr_spec.rb")
      File.write(failed_not_substr_path, <<~SPEC)
        require_relative "label"
        RSpec.describe Label do
          it "claims al is absent" do
            expect(Label.of(1)).not_to include("al")
          end
        end
      SPEC
      assert_equal true, "alpha".include?("al")
      failed_not = run_cli("extract", "--spec", failed_not_substr_path, "--class", "Label", "--method", "of")
      refute_equal "passed", failed_not["expectations"].first["execution_status"]
      failed_not_doc = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_not_doc["status"]
      assert_equal "missing_example", failed_not_doc["status"]
      assert_equal false, failed_not_doc["normative_approved"]
    end
  end
end
