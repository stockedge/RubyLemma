# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "timeout"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen01"
require_relative "../lib/rails_formal/gen02"
require_relative "fixtures/gen02/neutral_rules"

class Gen02W1Test < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  DIR = File.join(__dir__, "fixtures", "gen02")
  PASS_SPEC = File.join(DIR, "neutral_grouping_spec.rb")
  CONFLICT_SPEC = File.join(DIR, "neutral_conflict_spec.rb")

  module RealRSpec
    extend RSpec::Matchers

    def self.passes?(actual, expected, positive)
      if positive
        expect(actual).to eq(expected)
      else
        expect(actual).not_to eq(expected)
      end
      true
    rescue RSpec::Expectations::ExpectationNotMetError
      false
    end
  end

  def extract(path)
    relative = "test/fixtures/gen02/#{File.basename(path)}"
    RailsFormal::Gen01.extract(source: File.read(path, encoding: "utf-8"), path: relative)
  end

  def grouped(path)
    RailsFormal::Gen02.group(extract(path))
  end

  def run_rspec(path)
    Timeout.timeout(120) do
      Open3.capture3("rspec", "-O", "NUL", path, "--format", "progress", chdir: ROOT)
    end
  end

  def test_groups_actual_gen01_output_by_target_and_single_argument_types
    evidence = extract(PASS_SPEC)
    result = RailsFormal::Gen02.group(evidence)
    assert_equal %w[conflicts exclusions groups], result.keys.sort
    assert result.keys.all? { |key| key.is_a?(String) }

    groups = result.fetch("groups")
    assert_equal 7, groups.length
    assert_empty result.fetch("conflicts")
    groups.each do |group|
      assert_equal %w[context expectations id input_type output_type target], group.keys.sort
      assert_equal({}, group.fetch("context"))
      assert_match(/\A[0-9a-f]{64}\z/, group.fetch("id"))
      assert_includes %w[Int Bool], group.fetch("input_type")
      assert_includes %w[Int Bool], group.fetch("output_type")
      refute_empty group.fetch("expectations")
      group.fetch("expectations").each do |row|
        original = evidence.fetch("expectations").find { |item| item.fetch("id") == row.fetch("id") }
        assert_equal original, row
        assert_kind_of Array, row.fetch("input")
        assert_equal row.fetch("target"), group.fetch("target")
      end
    end

    amount = groups.find { |group| group["target"] == "NeutralAmountRule.approve?" }
    assert_equal "Int", amount["input_type"]
    assert_equal "Bool", amount["output_type"]
    duplicates = amount["expectations"].select { |row| row["input"] == [100] }
    assert_equal 2, duplicates.length
    assert_equal 2, duplicates.map { |row| row["id"] }.uniq.length
    assert_equal [7, 8], duplicates.map { |row| row["line"] }.sort

    fee = groups.find { |group| group["target"] == "NeutralAmountRule.fee?" }
    assert_equal "Int", fee["input_type"]
    assert_equal "Int", fee["output_type"]
    assert_equal 2, fee["expectations"].length
    assert_equal [0, 25], fee["expectations"].map { |row| row["expected"] }.sort

    leave = groups.find { |group| group["target"] == "NeutralLeaveRule.approve?" }
    refute_equal amount["id"], leave["id"]
    assert_equal [3], leave["expectations"].first["input"]

    submitted = groups.find { |group| group["target"] == "NeutralStateRule.new(:submitted).approve?" }
    draft = groups.find { |group| group["target"] == "NeutralStateRule.new(:draft).approve?" }
    refute_nil submitted
    refute_nil draft
    refute_equal submitted["id"], draft["id"]
    assert_equal [400], submitted["expectations"].first["input"]
    assert_equal [400], draft["expectations"].first["input"]

    sign_groups = groups.select { |group| group["target"] == "NeutralTypeRule.sign?" }
    assert_equal %w[Bool Int], sign_groups.map { |group| group["input_type"] }.sort
    assert sign_groups.all? { |group| group["output_type"] == "Bool" }

    source_ids = evidence.fetch("expectations").map { |row| row["id"] }
    excluded_ids = result.fetch("exclusions").filter_map do |row|
      row["id"] if source_ids.include?(row["id"])
    end
    accounted_ids = groups.flat_map { |group| group["expectations"].map { |row| row["id"] } } + excluded_ids
    assert_equal source_ids.sort, accounted_ids.sort
    pair_exclusion = result.fetch("exclusions").find { |row| row["reason"] == "unsupported_input_arity" }
    refute_nil pair_exclusion
    assert_equal [1, 2], pair_exclusion["input"]
    assert result.fetch("exclusions").any? { |row| row["kind"] == "not_executed" }
  end

  def test_order_shuffle_is_invariant_and_duplicates_keep_all_sources
    evidence = extract(PASS_SPEC)
    expected = RailsFormal::Gen02.group(evidence)
    reversed = evidence.merge(
      "expectations" => evidence.fetch("expectations").reverse,
      "exclusions" => evidence.fetch("exclusions").reverse
    )
    assert_equal expected, RailsFormal::Gen02.group(reversed)
    source_ids = evidence.fetch("expectations").map { |row| row["id"] }
    group_rows = expected.fetch("groups").flat_map { |group| group["expectations"] }
    exclusion_ids = expected.fetch("exclusions").filter_map do |row|
      row["id"] if source_ids.include?(row["id"])
    end
    assert_equal source_ids.sort, (group_rows.map { |row| row["id"] } + exclusion_ids).sort
  end

  def test_conflicts_keep_both_sources_and_separate_classes_pre_states_and_types
    result = grouped(CONFLICT_SPEC)
    conflicts = result.fetch("conflicts")
    assert_equal 3, conflicts.length
    by_target = conflicts.to_h { |item| [item.fetch("target"), item] }

    amount = by_target.fetch("NeutralAmountRule.approve?")
    assert_equal [500], amount.fetch("input")
    assert_equal "Int", amount.fetch("input_type")
    assert_equal "Bool", amount.fetch("output_type")
    assert_equal "contradictory_expectations_for_same_input", amount.fetch("reason")
    assert_equal [7, 8], amount.fetch("expectations").map { |row| row["line"] }.sort
    assert_equal 2, amount.fetch("source_ids").length

    leave = by_target.fetch("NeutralLeaveRule.approve?")
    assert_equal [3], leave.fetch("input")
    assert_equal [12, 13], leave.fetch("expectations").map { |row| row["line"] }.sort
    assert_equal %w[not_to to], leave.fetch("expectations").map { |row| row["polarity"] }.sort

    bool = by_target.fetch("NeutralTypeRule.sign?")
    assert_equal "Bool", bool.fetch("input_type")
    assert_equal [true], bool.fetch("input")
    assert_equal [17, 18], bool.fetch("expectations").map { |row| row["line"] }.sort

    pass = grouped(PASS_SPEC)
    assert_empty pass.fetch("conflicts")
    pass_groups = pass.fetch("groups")
    state_targets = %w[
      NeutralStateRule.new(:submitted).approve?
      NeutralStateRule.new(:draft).approve?
    ]
    assert_equal 2, pass_groups.count { |group| state_targets.include?(group["target"]) }
    assert_equal 2, pass_groups.count { |group| group["target"] == "NeutralTypeRule.sign?" }
  end

  def test_real_rspec_runtime_matches_extracted_rows_and_exposes_conflicts
    pass_out, pass_err, pass_status = run_rspec(PASS_SPEC)
    assert pass_status.success?, "passing fixture failed:\n#{pass_out}\n#{pass_err}"
    assert_includes pass_out, "0 failures"

    evidence = extract(PASS_SPEC)
    oracles = {
      "NeutralAmountRule.approve?" => ->(args) { NeutralAmountRule.approve?(*args) },
      "NeutralAmountRule.fee?" => ->(args) { NeutralAmountRule.fee?(*args) },
      "NeutralLeaveRule.approve?" => ->(args) { NeutralLeaveRule.approve?(*args) },
      "NeutralStateRule.new(:submitted).approve?" => ->(args) { NeutralStateRule.new(:submitted).approve?(*args) },
      "NeutralStateRule.new(:draft).approve?" => ->(args) { NeutralStateRule.new(:draft).approve?(*args) },
      "NeutralTypeRule.sign?" => ->(args) { NeutralTypeRule.sign?(*args) }
    }
    evidence.fetch("expectations").each do |row|
      oracle = oracles[row["target"]]
      next if oracle.nil?

      actual = oracle.call(row["input"])
      assert_equal true, RealRSpec.passes?(actual, row["expected"], row["positive"]),
                   "runtime mismatch for #{row["id"]}"
    end

    conflict_out, conflict_err, conflict_status = run_rspec(CONFLICT_SPEC)
    refute conflict_status.success?, "conflicting fixture unexpectedly passed:\n#{conflict_out}\n#{conflict_err}"
    assert_includes conflict_out, "3 failures"

    grouped(CONFLICT_SPEC).fetch("conflicts").each do |conflict|
      outcomes = conflict.fetch("expectations").map do |row|
        actual = oracles.fetch(row["target"]).call(row["input"])
        RealRSpec.passes?(actual, row["expected"], row["positive"])
      end
      assert_equal [1, 1], [outcomes.count(false), outcomes.count(true)],
                   "conflict should split runtime outcomes for #{conflict["target"]}"
    end
  end

  def test_rejects_unsupported_evidence_shape
    assert_raises(ArgumentError) { RailsFormal::Gen02.group(nil) }
    assert_raises(ArgumentError) do
      RailsFormal::Gen02.group({ "expectations" => [], "exclusions" => {} })
    end
  end
end
