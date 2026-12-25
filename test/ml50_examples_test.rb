# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/examples"

class ML50ExamplesTest < Minitest::Test
  def setup
    @examples = ML50::Examples.new
    @languages = JSON.parse(File.read("#{ML50::Examples::DATA}/snapshot.json")).fetch("languages")
    @ruby = @languages.fetch(15).fetch("toolchain")
  end

  def test_reviewed_examples_have_one_boundary_mutation
    plans = JSON.parse(File.read("#{ML50::Examples::DATA}/examples/examples.json"))
    assert_equal 38, plans.size
    plans.each do |id, plan|
      assert_match Regexp.new(format("\\AL%02d/[^/]+\\z", Integer(id))), plan.fetch("source")
      source = File.read("#{ML50::Examples::DATA}/examples/#{plan.fetch('source')}")
      assert_equal 1, source.scan(plan.fetch("from")).size, id
      refute_equal plan.fetch("from"), plan.fetch("to")
    end
  end

  def test_boundary_and_actual_mutant
    r = @examples.check(16, @ruby)
    assert_equal "passed", r["status"]
    assert_equal "1", r.dig("quickstart", "observed")
    assert_equal "0", r.dig("counterexample", "observed")
    refute_equal r.dig("quickstart", "source_sha256"), r.dig("counterexample", "source_sha256")
  end

  def test_no_promotion_for_missing_or_identical_behavior
    assert_equal "unsupported", @examples.check(12, {})["status"]
    assert_equal "blocked", @examples.check(16, @ruby.merge("minimum_version" => "999.0"))["status"]
    @examples.instance_variable_get(:@plans)["16"]["to"] = "=="
    assert_equal "failed", @examples.check(16, @ruby)["status"]
  end
end
