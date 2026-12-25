# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/generated_rule_replay"
require_relative "../lib/rails_formal/contain_nil_be_nil_rules"
require_relative "../lib/rails_formal/contain_be_nil_be_nil_rules"
require_relative "../lib/rails_formal/contain_literal_nil_rules"
require_relative "../lib/rails_formal/falsey_rules"
require_relative "../lib/rails_formal/contain_literal_falsey_rules"
require_relative "../lib/rails_formal/contain_false_falsey_rules"
require_relative "../lib/rails_formal/contain_false_nil_rules"
require_relative "../lib/rails_formal/contain_true_nil_rules"
require_relative "../lib/rails_formal/contain_true_falsey_rules"
require_relative "../lib/rails_formal/include_false_nil_rules"
require_relative "../lib/rails_formal/include_false_nil_literals_rules"
require_relative "../lib/rails_formal/include_true_nil_rules"
require_relative "../lib/rails_formal/include_true_nil_literals_rules"
require_relative "../lib/rails_formal/include_true_false_rules"
require_relative "../lib/rails_formal/include_true_falsey_rules"
require_relative "../lib/rails_formal/contain_nil_falsey_rules"
require_relative "../lib/rails_formal/contain_be_nil_falsey_rules"
require_relative "../lib/rails_formal/contain_falsey_falsey_rules"
require_relative "../lib/rails_formal/contain_literal_truthy_rules"
require_relative "../lib/rails_formal/contain_true_truthy_rules"
require_relative "../lib/rails_formal/contain_nil_truthy_rules"
require_relative "../lib/rails_formal/contain_false_truthy_rules"
require_relative "../lib/rails_formal/contain_truthy_falsey_rules"
require_relative "../lib/rails_formal/contain_truthy_truthy_rules"
require_relative "../lib/rails_formal/contain_be_nil_truthy_rules"
require_relative "../lib/rails_formal/include_nil_truthy_rules"
require_relative "../lib/rails_formal/include_false_truthy_rules"
require_relative "../lib/rails_formal/include_truthy_falsey_rules"
require_relative "../lib/rails_formal/include_be_nil_truthy_rules"
require_relative "../lib/rails_formal/include_literal_nil_rules"
require_relative "../lib/rails_formal/include_literal_falsey_rules"
require_relative "../lib/rails_formal/include_literal_nil_literals_rules"
require_relative "../lib/rails_formal/include_literal_false_literals_rules"
require_relative "../lib/rails_formal/include_literal_true_literals_rules"
require_relative "../lib/rails_formal/exclude_odd_even_rules"
require_relative "../lib/rails_formal/nil_rules"
require_relative "../lib/rails_formal/non_nil_rules"
require_relative "../lib/rails_formal/empty_rules"
require_relative "../lib/rails_formal/frozen_rules"
require_relative "../lib/rails_formal/exist_rules"
require_relative "../lib/rails_formal/truthy_rules"
require_relative "../lib/rails_formal/cover_rules"
require_relative "../lib/rails_formal/have_attributes_rules"
require_relative "../lib/rails_formal/prefix_rules"
require_relative "../lib/rails_formal/exclude_prefix_rules"
require_relative "../lib/rails_formal/substring_rules"
require_relative "../lib/rails_formal/exclude_substring_rules"

class GeneratedRuleReplayNilOptionTest < Minitest::Test
  FAMILIES = {
    "contain_nil_be_nil" => RailsFormal::ContainNilBeNilRules,
    "contain_be_nil_be_nil" => RailsFormal::ContainBeNilBeNilRules,
    "contain_literal_nil" => RailsFormal::ContainLiteralNilRules,
    "falsey" => RailsFormal::FalseyRules,
    "contain_literal_falsey" => RailsFormal::ContainLiteralFalseyRules,
    "contain_false_falsey" => RailsFormal::ContainFalseFalseyRules,
    "contain_false_nil" => RailsFormal::ContainFalseNilRules,
    "contain_true_nil" => RailsFormal::ContainTrueNilRules,
    "contain_true_falsey" => RailsFormal::ContainTrueFalseyRules,
    "include_false_nil" => RailsFormal::IncludeFalseNilRules,
    "include_false_nil_literals" => RailsFormal::IncludeFalseNilLiteralsRules,
    "include_true_nil" => RailsFormal::IncludeTrueNilRules,
    "include_true_nil_literals" => RailsFormal::IncludeTrueNilLiteralsRules,
    "include_true_false" => RailsFormal::IncludeTrueFalseRules,
    "include_true_falsey" => RailsFormal::IncludeTrueFalseyRules,
    "contain_nil_falsey" => RailsFormal::ContainNilFalseyRules,
    "contain_be_nil_falsey" => RailsFormal::ContainBeNilFalseyRules,
    "contain_falsey_falsey" => RailsFormal::ContainFalseyFalseyRules,
    "contain_literal_truthy" => RailsFormal::ContainLiteralTruthyRules,
    "contain_true_truthy" => RailsFormal::ContainTrueTruthyRules,
    "contain_nil_truthy" => RailsFormal::ContainNilTruthyRules,
    "contain_false_truthy" => RailsFormal::ContainFalseTruthyRules,
    "contain_truthy_falsey" => RailsFormal::ContainTruthyFalseyRules,
    "contain_truthy_truthy" => RailsFormal::ContainTruthyTruthyRules,
    "contain_be_nil_truthy" => RailsFormal::ContainBeNilTruthyRules,
    "include_nil_truthy" => RailsFormal::IncludeNilTruthyRules,
    "include_false_truthy" => RailsFormal::IncludeFalseTruthyRules,
    "include_truthy_falsey" => RailsFormal::IncludeTruthyFalseyRules,
    "include_be_nil_truthy" => RailsFormal::IncludeBeNilTruthyRules,
    "include_literal_nil" => RailsFormal::IncludeLiteralNilRules,
    "include_literal_falsey" => RailsFormal::IncludeLiteralFalseyRules,
    "include_literal_nil_literals" => RailsFormal::IncludeLiteralNilLiteralsRules,
    "include_literal_false_literals" => RailsFormal::IncludeLiteralFalseLiteralsRules,
    "include_literal_true_literals" => RailsFormal::IncludeLiteralTrueLiteralsRules,
    "exclude_odd_even" => RailsFormal::ExcludeOddEvenRules

  }.freeze
  OPTION_INT_LIST_DOMAINS = %w[
    exclude_odd_even exclude_positive_negative exclude_even_zero exclude_odd_zero exclude_positive_zero
    exclude_negative_zero exclude_odd_positive exclude_odd_negative exclude_even_positive exclude_even_negative
    include_positive_negative include_odd_zero include_positive_zero include_negative_zero
    include_positive_negative_zero include_odd_even_zero include_odd_positive_zero include_odd_negative_zero
    include_even_positive_zero include_even_negative_zero include_odd_even_positive include_odd_even_negative
    include_odd_positive_negative include_even_positive_negative
  ].freeze

  def test_generated_option_checker_matches_nil_pair_and_rejects_wrong_output
    FAMILIES.each do |domain, family|
      Dir.mktmpdir("nil-option-replay") do |dir|
        impl = File.join(dir, "tags.rb")
        artifact = artifact_for(domain)
        expected = case domain
                   when "contain_literal_nil" then [1, nil]
                   when "falsey" then false
                   when "contain_literal_falsey" then [1, false]
                   when "contain_false_falsey" then [false, nil]
                   when "contain_false_nil" then [false, nil]
                   when "contain_true_nil" then [true, nil]
                   when "contain_true_falsey" then [true, false]
                   when "include_false_nil" then [false, nil]
                   when "include_false_nil_literals" then [false, nil]
                   when "include_true_nil" then [true, nil]
                   when "include_true_nil_literals" then [true, nil]
                   when "include_true_false" then [true, false]
                   when "include_true_falsey" then [true, false]
                   when "contain_nil_falsey" then [false, nil]
                   when "contain_be_nil_falsey" then [nil, false]
                   when "contain_falsey_falsey" then [false, nil]
                   when "contain_literal_truthy" then [1, 0]
                   when "contain_true_truthy" then [true, 1]
                   when "contain_nil_truthy" then [nil, 1]
                   when "contain_false_truthy" then [false, 1]
                   when "contain_truthy_falsey" then [1, false]
                   when "contain_truthy_truthy" then [1, 0]
                   when "contain_be_nil_truthy" then [1, nil]
                   when "include_nil_truthy" then [nil, 1]
                   when "include_false_truthy" then [false, 1]
                   when "include_truthy_falsey" then [1, false]
                   when "include_be_nil_truthy" then [1, nil]
                   when "include_literal_nil" then [1, nil]
                   when "include_literal_falsey" then [1, false]
                   when "include_literal_nil_literals" then [1, nil]
                   when "include_literal_false_literals" then [1, false]
                   when "include_literal_true_literals" then [1, true]
                   when "exclude_odd_even" then []
                   else [nil, nil]
                   end
        File.write(impl, "class Tags; def self.for(code) = #{expected.inspect}; end\n")

        matched = replay(artifact, impl, family)
        assert_equal "matched_on_probes", matched["status"], matched.inspect
        assert_equal "verified_on_probes", matched["translation"]
        assert_operator matched["checked_output_probes"], :>=, (domain == "falsey" ? 3 : 5)

        wrong = case domain
                when "contain_literal_nil" then [1, 1]
                when "falsey" then true
                when "contain_literal_falsey" then [1, 0]
                when "contain_false_falsey" then [nil, nil]
                when "contain_false_nil" then [false, false]
                when "contain_true_nil" then [true, true]
                when "contain_true_falsey" then [true, true]
                when "include_false_nil" then [false]
                when "include_false_nil_literals" then [false]
                when "include_true_nil" then [true]
                when "include_true_nil_literals" then [true]
                when "include_true_false" then [true]
                when "include_true_falsey" then [true]
                when "contain_nil_falsey" then [false, false]
                when "contain_be_nil_falsey" then [false, false]
                when "contain_falsey_falsey" then [false, 0]
                when "contain_literal_truthy" then [1, false]
                when "contain_true_truthy" then [true, false]
                when "contain_nil_truthy" then [nil, false]
                when "contain_false_truthy" then [false, false]
                when "contain_truthy_falsey" then [1, 0]
                when "contain_truthy_truthy" then [1, false]
                when "contain_be_nil_truthy" then [1, false]
                when "include_nil_truthy" then [nil]
                when "include_false_truthy" then [false]
                when "include_truthy_falsey" then [1]
                when "include_be_nil_truthy" then [nil]
                when "include_literal_nil" then [1]
                when "include_literal_falsey" then [1]
                when "include_literal_nil_literals" then [1]
                when "include_literal_false_literals" then [1]
                when "include_literal_true_literals" then [1]
                when "exclude_odd_even" then [1]
                else [nil, 1]
                end
        File.write(impl, "class Tags; def self.for(code) = #{wrong.inspect}; end\n")
        counterexample = replay(artifact, impl, family)
        assert_equal "counterexample", counterexample["status"], counterexample.inspect
        assert_equal wrong, counterexample.dig("counterexample", "observed")
        assert_equal "verified_on_probes", counterexample["translation"]
      end
    end
  end

  def test_generated_option_unit_checker_matches_nil_and_non_nil_with_negative_runtime_outputs
    { "nil" => RailsFormal::NilRules, "non_nil" => RailsFormal::NonNilRules }.each do |domain, family|
      artifact = {
        "domain" => domain,
        "status" => "candidates_generated",
        "target" => { "class" => "Tags", "method" => "for" },
        "training_examples_checked" => [{ "input" => [1] }],
        "constraints" => [{ "input" => [1], "predicate" => "non_nil",
                             "observed" => domain == "nil" ? nil : "value" }],
        "candidates" => [{ "candidate_id" => domain, "outputs" => [domain == "nil" ? nil : "value"] }]
      }
      Dir.mktmpdir("option-unit-replay") do |dir|
        impl = File.join(dir, "tags.rb")
        expected = domain == "nil" ? "nil" : "'value'"
        File.write(impl, "class Tags; def self.for(_code) = #{expected}; end\n")
        matched = replay(artifact, impl, family)
        assert_equal "matched_on_probes", matched["status"], matched.inspect
        assert_equal "verified_on_probes", matched["translation"]
        assert_equal 6, matched["checked_output_probes"]

        wrong = domain == "nil" ? "'value'" : "nil"
        File.write(impl, "class Tags; def self.for(_code) = #{wrong}; end\n")
        counterexample = replay(artifact, impl, family)
        assert_equal "counterexample", counterexample["status"], counterexample.inspect
        assert_equal "verified_on_probes", counterexample["translation"]
      end
    end
  end

  def test_generated_empty_checker_covers_empty_and_nonempty_value_classes
    artifact = {
      "domain" => "empty",
      "status" => "candidates_generated",
      "target" => { "class" => "Tags", "method" => "for" },
      "training_examples_checked" => [{ "input" => [1] }],
      "constraints" => [{ "input" => [1], "predicate" => "empty", "observed" => [] }],
      "candidates" => [{ "candidate_id" => "empty", "outputs" => [true] }]
    }
    Dir.mktmpdir("observed-empty-replay") do |dir|
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(_code) = []; end\n")
      matched = replay(artifact, impl, RailsFormal::EmptyRules)
      assert_equal "matched_on_probes", matched["status"], matched.inspect
      assert_equal "verified_on_probes", matched["translation"]
      assert_equal 8, matched["checked_output_probes"]

      File.write(impl, "class Tags; def self.for(_code) = [1]; end\n")
      counterexample = replay(artifact, impl, RailsFormal::EmptyRules)
      assert_equal "counterexample", counterexample["status"], counterexample.inspect
      assert_equal "verified_on_probes", counterexample["translation"]
    end
  end

  def test_generated_frozen_and_exist_checkers_cover_positive_and_negative_probes
    {
      "frozen" => [RailsFormal::FrozenRules, "[].freeze", "[]"],
      "exist" => [RailsFormal::ExistRules,
                  "Class.new { def exist? = true }.new", "Object.new"]
    }.each do |domain, (family, positive, negative)|
      artifact = {
        "domain" => domain,
        "status" => "candidates_generated",
        "target" => { "class" => "Tags", "method" => "for" },
        "training_examples_checked" => [{ "input" => [1] }],
        "constraints" => [{ "input" => [1], "predicate" => domain, "observed" => true }],
        "candidates" => [{ "candidate_id" => domain, "outputs" => [true] }]
      }
      Dir.mktmpdir("predicate-adt-replay") do |dir|
        impl = File.join(dir, "tags.rb")
        File.write(impl, "class Tags; def self.for(_code) = #{positive}; end\n")
        matched = replay(artifact, impl, family)
        assert_equal "matched_on_probes", matched["status"], matched.inspect
        assert_equal "verified_on_probes", matched["translation"]
        assert_equal 2, matched["checked_output_probes"]

        File.write(impl, "class Tags; def self.for(_code) = #{negative}; end\n")
        counterexample = replay(artifact, impl, family)
        assert_equal "counterexample", counterexample["status"], counterexample.inspect
        assert_equal "verified_on_probes", counterexample["translation"]
      end
    end
  end

  def test_generated_truthy_checker_covers_nil_false_and_ruby_truthy_values
    artifact = {
      "domain" => "truthy",
      "status" => "candidates_generated",
      "target" => { "class" => "Tags", "method" => "for" },
      "training_examples_checked" => [{ "input" => [1] }],
      "constraints" => [{ "input" => [1], "predicate" => "truthy", "observed_values" => [0] }],
      "candidates" => [{ "candidate_id" => "truthy", "outputs" => [true] }]
    }
    Dir.mktmpdir("truthy-adt-replay") do |dir|
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(_code) = 0; end\n")
      matched = replay(artifact, impl, RailsFormal::TruthyRules)
      assert_equal "matched_on_probes", matched["status"], matched.inspect
      assert_equal "verified_on_probes", matched["translation"]
      assert_equal 6, matched["checked_output_probes"]

      File.write(impl, "class Tags; def self.for(_code) = false; end\n")
      counterexample = replay(artifact, impl, RailsFormal::TruthyRules)
      assert_equal "counterexample", counterexample["status"], counterexample.inspect
      assert_equal "verified_on_probes", counterexample["translation"]
    end
  end

  def test_generated_cover_checker_handles_inclusive_and_exclusive_integer_ranges
    family = RailsFormal::CoverRules
    artifact = {
      "domain" => "cover",
      "status" => "candidates_generated",
      "target" => { "class" => "Ranges", "method" => "span" },
      "training_examples_checked" => [{ "input" => [1] }],
      "constraints" => [{ "input" => [1], "covered" => 2, "observed" => family.range_hash(1, 3) }],
      "candidates" => [{ "candidate_id" => "cover", "outputs" => [family.range_hash(1, 3)] }]
    }
    Dir.mktmpdir("integer-cover-replay") do |dir|
      impl = File.join(dir, "ranges.rb")
      File.write(impl, "class Ranges; def self.span(_code) = (1..3); end\n")
      matched = replay(artifact, impl, family)
      assert_equal "matched_on_probes", matched["status"], matched.inspect
      assert_equal "verified_on_probes", matched["translation"]
      assert_equal 4, matched["checked_output_probes"]

      File.write(impl, "class Ranges; def self.span(_code) = (3...4); end\n")
      counterexample = replay(artifact, impl, family)
      assert_equal "counterexample", counterexample["status"], counterexample.inspect
      assert_equal "verified_on_probes", counterexample["translation"]
    end
  end

  def test_generated_have_attributes_checker_covers_required_missing_and_wrong_pairs
    family = RailsFormal::HaveAttributesRules
    artifact = {
      "domain" => "have_attributes",
      "status" => "candidates_generated",
      "target" => { "class" => "Tags", "method" => "for" },
      "training_examples_checked" => [{ "input" => [1] }],
      "constraints" => [{ "input" => [1], "attributes" => { "status" => 2 } }],
      "candidates" => [{ "candidate_id" => "attrs", "outputs" => [{ "status" => 2 }] }]
    }
    Dir.mktmpdir("attributes-replay") do |dir|
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; Item = Struct.new(:status); def self.for(_code) = Item.new(2); end\n")
      matched = replay(artifact, impl, family)
      assert_equal "matched_on_probes", matched["status"], matched.inspect
      assert_equal "verified_on_probes", matched["translation"]
      assert_equal 3, matched["checked_output_probes"]

      File.write(impl, "class Tags; Item = Struct.new(:status); def self.for(_code) = Item.new(3); end\n")
      counterexample = replay(artifact, impl, family)
      assert_equal "counterexample", counterexample["status"], counterexample.inspect
      assert_equal "verified_on_probes", counterexample["translation"]
    end
  end

  def test_generated_string_prefix_and_substring_checkers_cover_positive_and_negative_probes
    families = {
      "prefix" => [RailsFormal::PrefixRules, { "constraints" => [{ "affix" => "start", "needle" => "al" }] }],
      "exclude_prefix" => [RailsFormal::ExcludePrefixRules, { "constraints" => [{ "affix" => "start", "needle" => "zz" }] }],
      "substring" => [RailsFormal::SubstringRules, { "needles" => ["al"] }],
      "exclude_substring" => [RailsFormal::ExcludeSubstringRules, { "needles" => ["zz"] }]
    }
    families.each do |domain, (family, shape)|
      observed = "alpha"
      artifact = {
        "domain" => domain,
        "status" => "candidates_generated",
        "target" => { "class" => "Tags", "method" => "label" },
        "training_examples_checked" => [{ "input" => [1] }],
        "constraints" => [{ "input" => [1], "observed" => observed }.merge(shape)],
        "candidates" => [{ "candidate_id" => domain, "outputs" => [observed] }]
      }
      Dir.mktmpdir("string-checker-replay") do |dir|
        impl = File.join(dir, "tags.rb")
        File.write(impl, "class Tags; def self.label(_code) = 'alpha'; end\n")
        matched = replay(artifact, impl, family)
        assert_equal "matched_on_probes", matched["status"], matched.inspect
        assert_equal "verified_on_probes", matched["translation"]
        assert_equal "finite_generated_checker_output_probes", matched["translation_scope"]
        assert_equal false, matched["universal_translation_verified"]
        assert_equal true, matched["lean_checker_universal_on_recorded_inputs"]
        assert_equal "recorded_input_dispatch_to_generated_lean_family_expression", matched["lean_checker_universal_scope"]
        assert_equal false, matched["lean_checker_predicate_independent"]
        assert_equal "String", matched["lean_checker_universal_output_type"]
        assert_operator matched.fetch("lean_checker_universal_theorems").length, :>, 0
        assert_operator matched.fetch("checked_output_probes"), :>=, 2
        assert_operator matched.fetch("proof_theorems").length, :>, 0
        assert_empty matched.fetch("proof_axioms") - RailsFormal::GeneratedRuleReplay::APPROVED_LEAN_AXIOMS

        bad = domain.start_with?("exclude_") ? "zz" : "omega"
        File.write(impl, "class Tags; def self.label(_code) = #{bad.inspect}; end\n")
        counterexample = replay(artifact, impl, family)
        assert_equal "counterexample", counterexample["status"], counterexample.inspect
        assert_equal "verified_on_probes", counterexample["translation"]
        assert_empty counterexample.fetch("proof_axioms") - RailsFormal::GeneratedRuleReplay::APPROVED_LEAN_AXIOMS
      end
    end
  end

  def test_generated_string_checkers_replay_unicode_prefix_and_substring_probes
    families = {
      "prefix" => [RailsFormal::PrefixRules, { "constraints" => [{ "affix" => "start", "needle" => "λ" }] }],
      "substring" => [RailsFormal::SubstringRules, { "needles" => ["雪"] }]
    }
    families.each do |domain, (family, shape)|
      observed = domain == "prefix" ? "λ雪" : "氷雪"
      artifact = {
        "domain" => domain,
        "status" => "candidates_generated",
        "target" => { "class" => "Tags", "method" => "label" },
        "training_examples_checked" => [{ "input" => [1] }],
        "constraints" => [{ "input" => [1], "observed" => observed }.merge(shape)],
        "candidates" => [{ "candidate_id" => domain, "outputs" => [observed] }]
      }
      Dir.mktmpdir("unicode-string-replay") do |dir|
        impl = File.join(dir, "tags.rb")
        File.write(impl, "class Tags; def self.label(_code) = #{observed.inspect}; end\n")
        matched = replay(artifact, impl, family)
        assert_equal "matched_on_probes", matched["status"], matched.inspect
        assert_equal "verified_on_probes", matched["translation"]
        assert_operator matched.fetch("accepted_output_probes"), :>, 0
        assert_operator matched.fetch("rejected_output_probes"), :>, 0

        wrong = domain == "prefix" ? "猫λ" : "氷猫"
        File.write(impl, "class Tags; def self.label(_code) = #{wrong.inspect}; end\n")
        counterexample = replay(artifact, impl, family)
        assert_equal "counterexample", counterexample["status"], counterexample.inspect
        assert_equal "verified_on_probes", counterexample["translation"]
      end
    end
  end

  def test_option_integer_list_checkers_match_family_predicates_on_positive_and_negative_probes
    OPTION_INT_LIST_DOMAINS.each do |domain|
      require_relative "../lib/rails_formal/#{domain}_rules"
      family = RailsFormal.const_get(domain.split("_").map(&:capitalize).join + "Rules")
      constraint = { "input" => [1], "observed" => [] }
      output = family.witnesses(constraint).first
      constraint["observed"] = output
      (family.witnesses(constraint) + RailsFormal::GeneratedRuleReplay::OPTION_INT_LIST_OUTPUT_PROBES).uniq.each do |probe_output|
        assert_equal reference_accepts?(domain, probe_output), family.holds?(constraint, probe_output),
                     "#{domain}: family predicate disagrees for #{probe_output.inspect}"
      end
      artifact = {
        "domain" => domain,
        "status" => "candidates_generated",
        "target" => { "class" => "Tags", "method" => "for" },
        "training_examples_checked" => [{ "input" => [1] }],
        "constraints" => [constraint],
        "candidates" => [{ "candidate_id" => domain, "outputs" => [output] }]
      }
      Dir.mktmpdir("option-list-replay") do |dir|
        impl = File.join(dir, "tags.rb")
        File.write(impl, "class Tags; def self.for(code) = #{output.inspect}; end\n")
        result = replay(artifact, impl, family)
        assert_equal "matched_on_probes", result["status"], "#{domain}: #{result.inspect}"
        assert_equal "verified_on_probes", result["translation"], domain
        assert_equal "finite_generated_checker_output_probes", result["translation_scope"], domain
        assert_equal false, result["universal_translation_verified"], domain
        assert_equal true, result["lean_checker_universal_on_recorded_inputs"], "#{domain}: #{result.inspect}"
        assert_equal "recorded_input_dispatch_to_generated_lean_family_expression", result["lean_checker_universal_scope"], domain
        assert_equal false, result["lean_checker_predicate_independent"], domain
        assert_equal "List (Option Int)", result["lean_checker_universal_output_type"], domain
        assert_equal ["accepts_output_row_0"], result["lean_checker_universal_theorems"], domain
        assert_operator result["checked_output_probes"], :>=, 12, domain
        assert_equal 0x5EED95, result["differential_probe_seed"], domain
        assert_operator result["generated_differential_probes"], :>, 0, domain
        assert_match(/\A[0-9a-f]{64}\z/, result["differential_oracle_sha256"], domain)
        assert_operator result["accepted_output_probes"], :>, 0, domain
        assert_operator result["rejected_output_probes"], :>, 0, domain
      end
    end
  end

  private

  def artifact_for(domain)
    literal = domain.start_with?("contain_literal_")
    output = case domain
             when "contain_literal_nil" then [1, nil]
             when "falsey" then false
             when "contain_literal_falsey" then [1, false]
             when "contain_false_falsey" then [false, nil]
             when "contain_false_nil" then [false, nil]
             when "contain_true_nil" then [true, nil]
             when "contain_true_falsey" then [true, false]
             when "include_false_nil" then [false, nil]
             when "include_false_nil_literals" then [false, nil]
             when "include_true_nil" then [true, nil]
             when "include_true_nil_literals" then [true, nil]
             when "include_true_false" then [true, false]
             when "include_true_falsey" then [true, false]
             when "contain_nil_falsey" then [false, nil]
             when "contain_be_nil_falsey" then [nil, false]
             when "contain_falsey_falsey" then [false, nil]
             when "contain_literal_truthy" then [1, 0]
             when "contain_true_truthy" then [true, 1]
             when "contain_nil_truthy" then [nil, 1]
             when "contain_false_truthy" then [false, 1]
             when "contain_truthy_falsey" then [1, false]
             when "contain_truthy_truthy" then [1, 0]
             when "contain_be_nil_truthy" then [1, nil]
             when "include_nil_truthy" then [nil, 1]
             when "include_false_truthy" then [false, 1]
             when "include_truthy_falsey" then [1, false]
             when "include_be_nil_truthy" then [1, nil]
             when "include_literal_nil" then [1, nil]
             when "include_literal_falsey" then [1, false]
             when "include_literal_nil_literals" then [1, nil]
             when "include_literal_false_literals" then [1, false]
             when "include_literal_true_literals" then [1, true]
             when "exclude_odd_even" then []
             else [nil, nil]
             end
    constraint = { "input" => [1], "observed" => output }
    constraint["literal"] = 1 if literal || domain.start_with?("contain_literal_") || domain == "include_literal_nil" || domain == "include_literal_falsey" || domain == "include_literal_nil_literals" || domain == "include_literal_false_literals" || domain == "include_literal_true_literals"
    {
      "domain" => domain,
      "status" => "candidates_generated",
      "target" => { "class" => "Tags", "method" => "for" },
      "training_examples_checked" => [{ "input" => [1] }],
      "constraints" => [constraint],
      "candidates" => [{ "candidate_id" => domain, "outputs" => [output] }]
    }
  end

  def replay(artifact, impl, family)
    RailsFormal::GeneratedRuleReplay.run(
      artifact,
      { impl_file: impl, impl_class: artifact.fetch("target").fetch("class"),
        impl_method: artifact.fetch("target").fetch("method"), seed: 7, trials: 5 },
      family
    )
  end

  def reference_accepts?(domain, values)
    integers = values.grep(Integer)
    any = ->(&predicate) { integers.any?(&predicate) }
    all = ->(&predicate) { integers.all?(&predicate) && values.all? { |value| value.nil? || value.is_a?(Integer) } }
    case domain
    when "exclude_odd_even" then integers.empty?
    when "exclude_positive_negative" then all.call { |value| value.zero? }
    when "exclude_even_zero" then all.call(&:odd?)
    when "exclude_odd_zero" then all.call { |value| value.even? && !value.zero? }
    when "exclude_positive_zero" then all.call(&:negative?)
    when "exclude_negative_zero" then all.call(&:positive?)
    when "exclude_odd_positive" then all.call { |value| value.even? && !value.positive? }
    when "exclude_odd_negative" then all.call { |value| value.even? && !value.negative? }
    when "exclude_even_positive" then all.call { |value| value.odd? && value.negative? }
    when "exclude_even_negative" then all.call { |value| value.odd? && value.positive? }
    when "include_positive_negative" then any.call(&:positive?) && any.call(&:negative?)
    when "include_odd_zero" then any.call(&:odd?) && any.call(&:zero?)
    when "include_positive_zero" then any.call(&:positive?) && any.call(&:zero?)
    when "include_negative_zero" then any.call(&:negative?) && any.call(&:zero?)
    when "include_positive_negative_zero" then any.call(&:positive?) && any.call(&:negative?) && any.call(&:zero?)
    when "include_odd_even_zero" then any.call(&:odd?) && any.call(&:even?) && any.call(&:zero?)
    when "include_odd_positive_zero" then any.call(&:odd?) && any.call(&:positive?) && any.call(&:zero?)
    when "include_odd_negative_zero" then any.call(&:odd?) && any.call(&:negative?) && any.call(&:zero?)
    when "include_even_positive_zero" then any.call(&:even?) && any.call(&:positive?) && any.call(&:zero?)
    when "include_even_negative_zero" then any.call(&:even?) && any.call(&:negative?) && any.call(&:zero?)
    when "include_odd_even_positive" then any.call(&:odd?) && any.call(&:even?) && any.call(&:positive?)
    when "include_odd_even_negative" then any.call(&:odd?) && any.call(&:even?) && any.call(&:negative?)
    when "include_odd_positive_negative" then any.call(&:odd?) && any.call(&:positive?) && any.call(&:negative?)
    when "include_even_positive_negative" then any.call(&:even?) && any.call(&:positive?) && any.call(&:negative?)
    else raise ArgumentError, "missing independent reference for #{domain}"
    end
  end
end
