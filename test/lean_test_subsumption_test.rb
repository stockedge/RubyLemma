# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require_relative "../lib/rails_formal/contain_nil_be_nil_rules"
require_relative "../lib/rails_formal/contain_be_nil_be_nil_rules"

class LeanTestSubsumptionTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  LEAN_PATH = File.join(REPO_ROOT, "Rails", "TestSubsumption.lean")

  def test_nil_collection_families_generate_complete_lean_characterizations
    families = {
      RailsFormal::ContainNilBeNilRules => "contain_nil_be_nil",
      RailsFormal::ContainBeNilBeNilRules => "contain_be_nil_be_nil"
    }
    families.each do |family, domain|
      artifact = family.synthesize(
        [{ "input" => [1], "parity" => domain, "observed" => [nil, nil], "polarity" => "to", "evidence_id" => "e1" }],
        domain,
        { "class" => "Tags", "method" => "for" }
      )
      assert_equal "candidates_generated", artifact.fetch("status")
      source = family.lean_source(artifact)
      assert_includes source, "characterization (xs : List (Option Int))"
      stdout, stderr, process = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: source, chdir: REPO_ROOT)
      assert process.success?, "#{domain} generated Lean failed:\n#{stdout}\n#{stderr}"
    end
  end

  def test_lean_subsumption_module_has_zero_sorry_admit_axiom_and_all_required_theorems
    src = File.read(LEAN_PATH, encoding: "utf-8")
    code_lines = src.lines.reject { |l| l.strip.start_with?("--") || l.strip.start_with?("/-") || l.include?("Zero `sorry`") }.join
    refute_match(/\bsorry\b/, code_lines, "sorry is strictly forbidden")
    refute_match(/\badmit\b/, code_lines, "admit is strictly forbidden")
    refute_match(/\baxiom\b/, code_lines, "unapproved axiom is strictly forbidden")

    assert_includes src, "formalized_expectation_subsumption_only"

    required_theorems = %w[
      closedInterval_satisfiable
      closedInterval_applicable
      closedInterval_subsumes_all
      closedInterval_certificate
      step1000_certificate
      candidate_A_and_B_distinct_at_1
      neg_contradictory_not_satisfiable
      neg_empty_pre_not_applicable
      neg_always_true_does_not_subsume
      neg_off_by_one_does_not_subsume
      neg_mutated_expectation_not_subsumed
      amountInterval_disagreement_iff
    ]
    model = File.read(File.join(REPO_ROOT, "Rails", "ModelValidation.lean"), encoding: "utf-8")
    %w[unique_duplicate_rejected unique_fresh_accepted three_probes_suffice comparison_rejection].each do |thm|
      assert_match(/\btheorem\s+#{Regexp.escape(thm)}\b/, model, "missing Lean theorem #{thm}")
    end
    lookup = File.read(File.join(REPO_ROOT, "Rails", "LookupRules.lean"), encoding: "utf-8")
    %w[lookup_hit lookup_miss mutated_output_differs].each do |thm|
      assert_match(/\btheorem\s+#{Regexp.escape(thm)}\b/, lookup, "missing Lean theorem #{thm}")
    end
    collection = File.read(File.join(REPO_ROOT, "Rails", "CollectionRules.lean"), encoding: "utf-8")
    %w[ordered_eq_implies_same_counts permutation_keeps_counts_without_order extra_member_breaks_counts].each do |thm|
      assert_match(/\btheorem\s+#{Regexp.escape(thm)}\b/, collection, "missing Lean theorem #{thm}")
    end
    refute_match(/\bsorry\b/, collection)
    refute_match(/\badmit\b/, collection)
    faithful = File.read(File.join(REPO_ROOT, "Rails", "ExtractionFaithfulness.lean"), encoding: "utf-8")
    %w[eq_faithful_iff inverted_expected_unfaithful array_eq_faithful_iff mutated_array_unfaithful
       positive_eq_faithful_iff negative_eq_faithful_iff inverted_expected_fails_positive
       overwritten_expected_hides_counterexample unless_truthy_faithful_iff
       falsy_unless_unfaithful nil_unless_unfaithful
       extract_preserves_expected extract_preserves_polarity extract_preserves_arg
       extracted_pass_iff_source inverted_extracted_expected_unfaithful
       include_faithful_iff missing_include_unfaithful
       multi_include_faithful_iff missing_second_include_unfaithful
       partial_negative_include_unfaithful
       hash_include_faithful_iff string_key_not_symbol_key
       missing_hash_key_unfaithful
       hash_pair_include_faithful_iff wrong_hash_pair_value_unfaithful
       have_attributes_faithful_iff wrong_attribute_unfaithful extra_attribute_keeps_match
       array_include_faithful_iff string_member_not_symbol_member
       symbol_eq_faithful_iff string_eq_not_symbol_eq
       symbol_sample_faithful_iff string_sample_not_symbol_sample
       unless_symbol_faithful_iff string_unless_not_symbol_unless
       class_faithful_iff wrong_class_unfaithful
       prefix_faithful_iff missing_prefix_unfaithful
       empty_faithful_iff nonempty_unfaithful
       match_faithful_iff missing_match_unfaithful
       contain_exactly_faithful_iff extra_member_unfaithful
       permutation_counts_agree
       be_within_faithful_iff outside_delta_unfaithful inside_delta_keeps_match
       percent_within_faithful_iff outside_percent_unfaithful inside_percent_keeps_match
       thrown_symbol_faithful_iff wrong_thrown_symbol_unfaithful
       yield_control_faithful_iff missing_yield_unfaithful
       yield_args_faithful_iff wrong_yield_args_unfaithful
       stdout_faithful_iff wrong_stdout_unfaithful
       stderr_faithful_iff wrong_stderr_unfaithful
       yield_once_faithful_iff two_yields_unfaithful
       raise_message_faithful_iff wrong_raise_message_unfaithful
       change_at_least_faithful_iff unchanged_at_least_unfaithful
       yield_twice_faithful_iff one_yield_unfaithful_for_twice
       yield_at_least_faithful_iff missing_at_least_unfaithful
       yield_at_most_faithful_iff extra_at_most_unfaithful
       change_at_most_faithful_iff excess_at_most_unfaithful signed_decrease_at_most_holds
       change_to_faithful_iff unchanged_to_unfaithful
       change_from_faithful_iff wrong_from_unfaithful
       exclusive_between_faithful_iff exclusive_endpoint_unfaithful
       string_match_faithful_iff missing_substring_unfaithful present_substring_holds
       yield_exactly_faithful_iff two_yields_unfaithful_for_exactly
       include_odd_nil include_odd_cons no_odd_member_unfaithful odd_member_holds
       attr_eq_faithful_iff wrong_attr_eq_unfaithful
       be_positive_faithful_iff zero_not_positive_unfaithful
       be_zero_faithful_iff one_not_zero_unfaithful
       literal_eq_keeps_expected rewritten_literal_eq_unfaithful
       integer_kind_faithful_iff string_not_integer_kind_unfaithful
       contain_odd_even_pair_holds two_odds_unfaithful_for_odd_even
       contain_odd_positive_pair_holds unassigned_odd_positive_unfaithful
       contain_nil_be_nil_pair_holds mixed_int_unfaithful_for_nil_be_nil
       contain_nil_be_nil_characterization
       contain_be_nil_be_nil_pair_holds mixed_int_unfaithful_for_be_nil_be_nil
       contain_be_nil_be_nil_characterization
       contain_false_falsey_pair_holds both_nil_unfaithful_for_false_falsey
       contain_false_falsey_characterization
       contain_false_nil_pair_holds both_nil_unfaithful_for_false_nil
       contain_false_nil_characterization
       contain_true_nil_pair_holds both_true_unfaithful_for_true_nil
       contain_true_nil_characterization
       contain_true_falsey_false_pair_holds both_true_unfaithful_for_true_falsey
       contain_true_falsey_characterization
       include_true_nil_pair_holds true_only_unfaithful_for_include_true_nil
       include_true_nil_with_extra_holds include_true_nil_characterization
       include_true_nil_literals_pair_holds true_only_unfaithful_for_include_true_nil_literals
       include_true_nil_literals_characterization
       include_true_false_pair_holds true_only_unfaithful_for_include_true_false
       include_true_false_with_extra_holds include_true_false_characterization
       include_true_falsey_false_pair_holds true_only_unfaithful_for_include_true_falsey
       include_true_falsey_with_extra_holds include_true_falsey_characterization
       contain_true_truthy_int_pair_holds true_only_unfaithful_for_true_truthy
       contain_true_truthy_both_true_holds contain_true_truthy_characterization
       contain_nil_truthy_int_pair_holds both_nil_unfaithful_for_nil_truthy
       contain_nil_truthy_characterization
       include_nil_truthy_int_pair_holds nil_only_unfaithful_for_include_nil_truthy
       include_nil_truthy_with_extra_holds include_nil_truthy_characterization
       contain_false_truthy_int_pair_holds both_false_unfaithful_for_false_truthy
       contain_false_truthy_characterization
       include_false_truthy_int_pair_holds false_only_unfaithful_for_include_false_truthy
       include_false_truthy_with_extra_holds include_false_truthy_characterization
       contain_truthy_falsey_int_pair_holds both_truthy_unfaithful_for_truthy_falsey
       contain_truthy_falsey_characterization
       include_truthy_falsey_int_pair_holds truthy_only_unfaithful_for_include_truthy_falsey
       include_truthy_falsey_with_extra_holds include_truthy_falsey_characterization
       contain_truthy_truthy_int_pair_holds missing_second_unfaithful_for_truthy_truthy
       contain_truthy_truthy_characterization
       contain_be_nil_truthy_int_pair_holds both_nil_unfaithful_for_be_nil_truthy
       contain_be_nil_truthy_characterization
       include_be_nil_truthy_int_pair_holds nil_only_unfaithful_for_include_be_nil_truthy
       include_be_nil_truthy_with_extra_holds include_be_nil_truthy_characterization
       include_literal_nil_pair_holds nil_only_unfaithful_for_include_literal_nil
       include_literal_nil_with_extra_holds include_literal_nil_characterization
       include_literal_falsey_false_pair_holds falsey_only_unfaithful_for_include_literal_falsey
       include_literal_falsey_with_extra_holds include_literal_falsey_characterization
       include_literal_nil_literals_pair_holds nil_only_unfaithful_for_include_literal_nil_literals
       include_literal_nil_literals_with_extra_holds include_literal_nil_literals_characterization
       include_literal_false_literals_pair_holds false_only_unfaithful_for_include_literal_false_literals
       include_literal_false_literals_with_extra_holds include_literal_false_literals_characterization
       include_literal_true_literals_pair_holds true_only_unfaithful_for_include_literal_true_literals
       include_literal_true_literals_with_extra_holds include_literal_true_literals_characterization
       include_literal_string_singleton_holds missing_needle_unfaithful_for_include_literal_string
       include_literal_string_with_extra_holds include_literal_string_characterization
       include_literal_strings_pair_holds first_only_unfaithful_for_include_literal_strings
       include_literal_strings_with_extra_holds include_literal_strings_characterization
       anyFirstNeedle_characterization anySecondNeedle_characterization
       include_literal_int_string_pair_holds integer_only_unfaithful_for_include_literal_int_string
       include_literal_int_string_with_extra_holds include_literal_int_string_characterization
       include_literal_symbol_singleton_holds missing_needle_unfaithful_for_include_literal_symbol
       include_literal_symbol_with_extra_holds include_literal_symbol_characterization
       include_literal_symbols_pair_holds first_only_unfaithful_for_include_literal_symbols
       include_literal_symbols_with_extra_holds include_literal_symbols_characterization
       include_literal_int_symbol_pair_holds integer_only_unfaithful_for_include_literal_int_symbol
       include_literal_int_symbol_with_extra_holds include_literal_int_symbol_characterization
       include_literal_str_symbol_pair_holds string_only_unfaithful_for_include_literal_str_symbol
       include_literal_str_symbol_with_extra_holds include_literal_str_symbol_characterization
       include_literal_true_string_pair_holds true_only_unfaithful_for_include_literal_true_string
       include_literal_true_string_with_extra_holds include_literal_true_string_characterization
       include_literal_false_string_pair_holds false_only_unfaithful_for_include_literal_false_string
       include_literal_false_string_with_extra_holds include_literal_false_string_characterization
       include_literal_nil_string_pair_holds nil_only_unfaithful_for_include_literal_nil_string
       include_literal_nil_string_with_extra_holds include_literal_nil_string_characterization
       include_literal_true_symbol_pair_holds true_only_unfaithful_for_include_literal_true_symbol
       include_literal_true_symbol_with_extra_holds include_literal_true_symbol_characterization
       include_literal_false_symbol_pair_holds false_only_unfaithful_for_include_literal_false_symbol
       include_literal_false_symbol_with_extra_holds include_literal_false_symbol_characterization
       include_literal_nil_symbol_pair_holds nil_only_unfaithful_for_include_literal_nil_symbol
       include_literal_nil_symbol_with_extra_holds include_literal_nil_symbol_characterization
       include_literal_true_singleton_holds missing_needle_unfaithful_for_include_literal_true
       include_literal_true_with_extra_holds include_literal_true_characterization
       include_literal_false_singleton_holds missing_needle_unfaithful_for_include_literal_false
       include_literal_false_with_extra_holds include_literal_false_characterization
       include_nil_literal_singleton_holds missing_needle_unfaithful_for_include_nil_literal
       include_nil_literal_with_extra_holds include_nil_literal_characterization
       include_false_nil_pair_holds false_only_unfaithful_for_include_false_nil
       include_false_nil_with_extra_holds include_false_nil_characterization
       include_false_nil_literals_pair_holds false_only_unfaithful_for_include_false_nil_literals
       include_false_nil_literals_characterization
       contain_nil_falsey_pair_holds both_false_unfaithful_for_nil_falsey
       contain_nil_falsey_characterization
       contain_be_nil_falsey_pair_holds both_false_unfaithful_for_be_nil_falsey
       contain_be_nil_falsey_characterization
       contain_falsey_falsey_pair_holds zero_other_unfaithful_for_falsey_falsey
       contain_falsey_falsey_characterization
       yield_no_args_faithful_iff yielded_arg_unfaithful_for_no_args
       be_truthy_faithful_iff false_not_truthy_unfaithful
       be_nil_faithful_iff false_not_nil_unfaithful
       change_by_faithful_iff unchanged_by_unfaithful
       change_from_to_faithful_iff wrong_to_unfaithful
       and_eq_faithful_iff failing_and_side_unfaithful
       or_eq_faithful_iff both_or_sides_unfaithful
       be_odd_faithful_iff even_as_odd_unfaithful
       all_odd_faithful_iff even_member_all_unfaithful
       be_between_faithful_iff outside_between_unfaithful
       cover_faithful_iff uncovered_integer_unfaithful exclusive_end_unfaithful
       greater_than_faithful_iff smaller_greater_unfaithful
       missing_symbol_key_unfaithful present_symbol_key_holds
       missing_hash_value_unfaithful present_hash_value_holds
       wrong_array_size_unfaithful matching_array_size_holds
       be_eq_faithful_iff wrong_be_eq_unfaithful
       exact_instance_faithful_iff wrong_exact_instance_unfaithful
       kind_class_faithful_iff missing_kind_unfaithful].each do |thm|
      assert_match(/\btheorem\s+#{Regexp.escape(thm)}\b/, faithful, "missing Lean theorem #{thm}")
    end
    [model, lookup, faithful].each do |src|
      refute_match(/\bsorry\b/, src)
      refute_match(/\badmit\b/, src)
    end
    required_theorems.each do |thm|
      assert_match(/\btheorem\s+#{Regexp.escape(thm)}\b/, src, "missing Lean theorem #{thm}")
    end
  end
end
