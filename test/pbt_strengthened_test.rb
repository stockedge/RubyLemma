# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"

require_relative "../lib/rails_formal/verification_portfolio"

# Strengthened acceptance tests for #34, #54, and #63: well-founded shrinking,
# no vacuous pass, no UNSAT claim from zero samples, replayable minimized
# witnesses with hash/seed/spec binding, and mutations that must be killed.
class PbtStrengthenedTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  P = RailsFormal::VerificationPortfolio

  def integer(name, min, max, extra = {})
    { "name" => name, "type" => "integer", "min" => min, "max" => max }.merge(extra)
  end

  def contract(property:, arguments:, postconditions: ["result == :good"], preconditions: ["true"], **extra)
    {
      "property" => property,
      "target" => { "require" => "./target", "module" => "PbtTarget", "method" => "check" },
      "seed" => 1,
      "trials" => 1,
      "min_tested" => 1,
      "arguments" => arguments,
      "preconditions" => preconditions,
      "postconditions" => postconditions
    }.merge(extra.transform_keys(&:to_s))
  end

  # Build an ordered-array schema with a fixed width at every nesting level.
  def nested_array(name, widths, min: 0, max: 9)
    schema = { "name" => name, "type" => "integer", "min" => min, "max" => max }
    widths.reverse_each do |width|
      schema = { "name" => name, "type" => "array", "min_items" => width,
                 "max_items" => width, "items" => schema }
    end
    schema
  end

  def run_generated(contract, target_source, timeout_seconds: 30)
    source = P.generate_property_test(contract)
    Dir.mktmpdir("pbt-strengthened") do |directory|
      File.write(File.join(directory, "target.rb"), target_source)
      File.write(File.join(directory, "generated_test.rb"), source)
      out, err, status = run_ruby_with_timeout(["generated_test.rb"], directory, timeout_seconds)
      return [:timeout, nil, err] if status.nil?

      [JSON.parse(out), status, err, source, directory]
    end
  end

  def run_source(source, target_source, timeout_seconds: 30)
    Dir.mktmpdir("pbt-mutant") do |directory|
      File.write(File.join(directory, "target.rb"), target_source)
      File.write(File.join(directory, "generated_test.rb"), source)
      out, err, status = run_ruby_with_timeout(["generated_test.rb"], directory, timeout_seconds)
      return [:timeout, nil, err] if status.nil?

      [JSON.parse(out), status, err]
    end
  end

  def run_ruby_with_timeout(arguments, directory, seconds)
    Open3.popen3(RbConfig.ruby, *arguments, chdir: directory) do |stdin, stdout, stderr, wait|
      stdin.close
      out = +""
      err = +""
      readers = [Thread.new { out << stdout.read }, Thread.new { err << stderr.read }]
      unless wait.join(seconds)
        Process.kill("KILL", wait.pid)
        readers.each { |reader| reader.join(1) }
        return [out, err, nil]
      end
      readers.each(&:join)
      [out, err, wait.value]
    end
  rescue Errno::ESRCH
    [out, err, nil]
  end

  def target_always_bad
    "module PbtTarget\n  module_function\n  def check(**)\n    :bad\n  end\nend\n"
  end

  # ------------------------------------------------------------------
  # 34.R1/R3, 63.R1/R2/R3: well-founded measure, 0/-1, negatives, huge
  # integers, containers/strings, DB constraints, finite termination.
  # ------------------------------------------------------------------

  def test_zero_and_minus_one_initial_inputs_terminate_and_converge_without_a_cycle
    c = contract(
      property: "zero_minus_one_cycle",
      arguments: [integer("n", -1, 1, "boundaries" => [0])],
      postconditions: ["result == :good"]
    )
    # seed 3 picks the 0 boundary, seed 2 picks -1; both must stop at 0.
    { 3 => 0, 2 => -1 }.each do |seed, initial|
      c["seed"] = seed
      report, status, error = run_generated(c, target_always_bad, timeout_seconds: 20)
      refute_equal :timeout, report, "shrink must terminate for initial #{initial}: #{error}"
      refute status.success?, "a constant postcondition violation must fail"
      failure = report.fetch("failures").first
      assert_equal initial, failure.dig("original_args", "n")
      assert_equal 0, failure.dig("args", "n"), "the adopted measure must stop at zero"
      assert_equal true, failure.fetch("reproduced")
      assert_equal "local_minimum", failure.dig("shrink", "stop_reason")
      assert_equal true, failure.dig("shrink", "strictly_decreasing")
      assert_equal 0, failure.dig("shrink", "measure_trace").last
      assert_operator failure.dig("shrink", "measure_trace").length, :<=, 2
      assert_operator failure.dig("shrink", "reexecuted"), :<=,
                      failure.dig("shrink", "budget") + 1
      assert_equal failure.fetch("args"), failure.dig("replay", "args")
    end
  end

  def test_negative_floor_division_and_huge_integers_use_the_same_measure
    negative = contract(
      property: "negative_floor_division",
      arguments: [integer("n", -2, -1, "boundaries" => [-2])],
      postconditions: ["result == :good"]
    )
    negative["seed"] = 2
    report, status, = run_generated(negative, target_always_bad)
    refute status.success?
    failure = report.fetch("failures").first
    assert_equal(-2, failure.dig("original_args", "n"))
    assert_equal(-1, failure.dig("args", "n"))
    assert_equal [3, 1], failure.dig("shrink", "measure_trace")
    assert_equal true, failure.dig("shrink", "strictly_decreasing")

    huge_min = 1_000_000_000_000
    huge = contract(
      property: "huge_integer_boundary",
      arguments: [integer("n", huge_min, huge_min + 5)],
      postconditions: ["result == :good"]
    )
    report, status, = run_generated(huge, target_always_bad)
    refute status.success?
    failure = report.fetch("failures").first
    assert_equal huge_min + 5, failure.dig("original_args", "n")
    assert_equal huge_min, failure.dig("args", "n")
    assert_equal true, failure.dig("shrink", "strictly_decreasing")
    assert_operator failure.dig("replay", "result"), :==, "bad"
  end

  def test_set_string_and_db_constrained_shrinking_preserves_domain_and_preconditions
    c = contract(
      property: "container_string_db_shrink",
      arguments: [
        integer("owner_id", 1, 3),
        { "name" => "tags", "type" => "integer_set", "min" => 0, "max" => 5,
          "min_items" => 0, "max_items" => 3, "unique" => true },
        { "name" => "note", "type" => "string", "min_length" => 0, "max_length" => 8 }
      ],
      preconditions: ["args[:owner_id] >= 1"],
      constraints: ["args[:tags].length >= 1"],
      db_constraints: {
        "not_null" => ["owner_id"],
        "foreign_keys" => { "owner_id" => [1, 2, 3] },
        "checks" => ["args[:note].length <= 8"]
      },
      trials: 5
    )
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    failure = report.fetch("failures").first
    assert_operator failure.dig("args", "tags").length, :>=, 1,
                    "the DB/PRE constraint must be preserved during shrink"
    assert_includes [1, 2, 3], failure.dig("args", "owner_id")
    assert_operator failure.dig("args", "note").length, :<=, 8
    assert_operator failure.dig("args", "tags").length, :<=, 3
    assert_equal true, failure.fetch("reproduced")
    assert_equal true, failure.dig("shrink", "strictly_decreasing")
    assert_operator failure.dig("shrink", "accepted"), :>, 0
    assert_equal 0, failure.dig("args", "note").length,
                 "a valid string should shrink to the empty string"
  end

  def test_target_cannot_erase_the_nested_input_used_for_shrinking
    c = contract(property: "mutating_target", arguments: [nested_array("tags", [2, 1])],
                 postconditions: ["result == args[:tags]"])
    report, status, = run_generated(c, <<~RUBY)
      module PbtTarget
        def self.check(tags:)
          tags.first.clear
          tags
        end
      end
    RUBY
    refute status.success?
    failure = report.fetch("failures").fetch(0)
    assert_equal [[0], [0]], failure.dig("args", "tags")
    assert_equal [[], [0]], failure.fetch("result")
    assert_equal true, failure.fetch("reproduced")
    assert_equal failure.fetch("args"), failure.dig("replay", "args")
  end

  def test_ordered_array_shrinks_by_removing_elements_and_then_narrowing_items
    c = contract(
      property: "ordered_array_shrink",
      arguments: [
        { "name" => "tags", "type" => "array", "min_items" => 2, "max_items" => 4,
          "items" => { "name" => "tag", "type" => "integer", "min" => 0, "max" => 9,
                       "boundaries" => [1, 9, 2] } }
      ],
      constraints: ["args[:tags].length >= 2"],
      db_constraints: { "not_null" => ["tags"], "checks" => ["args[:tags].is_a?(Array)"] },
      postconditions: ["result == :good"]
    )
    c["seed"] = 5
    target = <<~RUBY
      module PbtTarget
        module_function
        def check(tags:)
          raise ArgumentError, "non-empty ordered array" unless tags.empty?
          :good
        end
      end
    RUBY
    report, status, = run_generated(c, target)
    refute status.success?
    failure = report.fetch("failures").first
    original = failure.dig("original_args", "tags")
    final = failure.dig("args", "tags")
    assert_operator original.length, :>=, 2
    assert_equal [0, 0], final,
                 "the ordered array must shrink to the minimum length and smallest items"
    assert_equal "error:ArgumentError", failure.fetch("violation")
    assert_equal true, failure.fetch("reproduced")
    assert_equal failure.fetch("args"), failure.dig("replay", "args")
    assert_equal "local_minimum", failure.dig("shrink", "stop_reason")
    assert_equal true, failure.dig("shrink", "strictly_decreasing")
    assert_equal 2, failure.dig("shrink", "measure_trace").last,
                 "length 2 plus two zero-measure items is the smallest admissible measure"
    assert_operator failure.dig("shrink", "accepted"), :>, 0
    assert_operator failure.dig("shrink", "rejected_domain"), :>, 0,
                    "deleting below min_items must be rejected as out of domain"
  end

  def test_nested_array_and_object_arguments_shrink_with_a_strict_measure
    rows_schema = {
      "name" => "rows", "type" => "array", "min_items" => 1, "max_items" => 3,
      "items" => {
        "name" => "row", "type" => "object",
        "properties" => [
          { "name" => "id", "type" => "integer", "min" => -1, "max" => 9 },
          { "name" => "flags", "type" => "array", "min_items" => 1, "max_items" => 2,
            "items" => { "name" => "flag", "type" => "integer", "min" => -1, "max" => 5 } },
          { "name" => "code", "type" => "string", "min_length" => 0, "max_length" => 4 },
          { "name" => "note", "type" => "string", "min_length" => 0, "max_length" => 4,
            "required" => false }
        ]
      }
    }
    c = contract(
      property: "nested_rows_shrink",
      arguments: [rows_schema],
      preconditions: ["args[:rows].length >= 1"],
      constraints: ["args[:rows].all? { |row| row[:flags].length >= 1 }"],
      db_constraints: { "not_null" => ["rows"],
                        "checks" => ["args[:rows].is_a?(Array)"] },
      postconditions: ["result == :good"],
      trials: 6
    )
    c["seed"] = 11
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    failures = report.fetch("failures")
    refute_empty failures
    shrinking = failures.find { |failure| failure.dig("shrink", "accepted").to_i.positive? }
    refute_nil shrinking, "at least one nested input must have accepted a smaller candidate"
    failures.each do |failure|
      rows = failure.dig("args", "rows")
      assert_equal 1, rows.length, "the outer ordered array must shrink to min_items"
      row = rows.first
      assert_equal 0, row.fetch("id")
      assert_equal [0], row.fetch("flags"), "nested array items must shrink to zero"
      assert_equal "", row.fetch("code")
      assert_includes [nil, ""], row["note"]
      assert_equal true, failure.fetch("reproduced")
      assert_equal failure.fetch("args"), failure.dig("replay", "args")
      assert_equal true, failure.dig("shrink", "strictly_decreasing")
      assert_equal 2, failure.dig("shrink", "measure_trace").last,
                   "outer length 1 + id 0 + flags (1) + code 0 + optional note 0"
    end
    assert_operator shrinking.dig("shrink", "measure_trace").first, :>, 2
    assert_operator shrinking.dig("shrink", "rejected_measure"), :>, 0,
                    "removing an optional zero-measure object field is not a strict decrease"
  end

  def test_nested_ordered_array_of_arrays_shrinks_to_the_minimal_grid
    c = contract(
      property: "nested_grid_shrink",
      arguments: [{
        "name" => "grid", "type" => "array", "min_items" => 1, "max_items" => 3,
        "items" => { "name" => "row", "type" => "array", "min_items" => 1, "max_items" => 3,
                     "items" => { "name" => "cell", "type" => "integer", "min" => -2, "max" => 5 } }
      }],
      preconditions: ["args[:grid].length >= 1"],
      postconditions: ["result == :good"],
      trials: 6
    )
    c["seed"] = 3
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    failures = report.fetch("failures")
    refute_empty failures
    failures.each do |failure|
      assert_equal [[0]], failure.dig("args", "grid")
      assert_equal true, failure.fetch("reproduced")
      assert_equal failure.fetch("args"), failure.dig("replay", "args")
      assert_equal "local_minimum", failure.dig("shrink", "stop_reason")
      assert_equal true, failure.dig("shrink", "strictly_decreasing")
      assert_operator failure.dig("shrink", "measure_trace").length, :>=, 2,
                      "the grid must have shrunk from a larger nested structure"
    end
  end

  def test_array_and_object_contracts_reject_malformed_nested_schemas
    base = contract(
      property: "nested_validation",
      arguments: [{ "name" => "items", "type" => "array", "min_items" => 0, "max_items" => 2,
                    "items" => { "name" => "item", "type" => "integer", "min" => 0, "max" => 2 } }]
    )
    missing_items = JSON.parse(JSON.generate(base))
    missing_items["arguments"][0].delete("items")
    assert_raises(P::InvalidContract) { P.generate_property_test(missing_items) }

    bad_bounds = JSON.parse(JSON.generate(base))
    bad_bounds["arguments"][0]["min_items"] = 3
    assert_raises(P::InvalidContract) { P.generate_property_test(bad_bounds) }

    unknown_item = JSON.parse(JSON.generate(base))
    unknown_item["arguments"][0]["items"]["type"] = "float"
    assert_raises(P::InvalidContract) { P.generate_property_test(unknown_item) }

    empty_properties = JSON.parse(JSON.generate(base))
    empty_properties["arguments"] = [{ "name" => "payload", "type" => "object", "properties" => [] }]
    assert_raises(P::InvalidContract) { P.generate_property_test(empty_properties) }

    duplicate_properties = JSON.parse(JSON.generate(base))
    duplicate_properties["arguments"] = [{
      "name" => "payload", "type" => "object",
      "properties" => [
        { "name" => "id", "type" => "integer", "min" => 0, "max" => 1 },
        { "name" => "id", "type" => "integer", "min" => 0, "max" => 1 }
      ]
    }]
    assert_raises(P::InvalidContract) { P.generate_property_test(duplicate_properties) }

    too_deep = JSON.parse(JSON.generate(base))
    nested = { "name" => "leaf", "type" => "integer", "min" => 0, "max" => 1 }
    10.times do
      nested = { "name" => "level", "type" => "array", "min_items" => 1, "max_items" => 1,
                 "items" => nested }
    end
    too_deep["arguments"] = [nested]
    assert_raises(P::InvalidContract) { P.generate_property_test(too_deep) }
  end

  def test_original_min_ten_max_twenty_case_uses_the_domain_floor
    c = contract(
      property: "min_ten_max_twenty",
      arguments: [integer("n", 10, 20, "boundaries" => [20])],
      postconditions: ["result == :good"]
    )
    c["seed"] = 1
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    failure = report.fetch("failures").first
    assert_equal 20, failure.dig("original_args", "n")
    assert_equal 10, failure.dig("args", "n")
    assert_equal [40, 20], failure.dig("shrink", "measure_trace")
    assert_equal true, failure.fetch("reproduced")
    assert_operator failure.dig("shrink", "rejected_domain"), :>, 0
  end

  def test_equal_and_worse_candidates_are_rejected_by_the_measure_gate
    c = contract(
      property: "equal_worse_candidates",
      arguments: [integer("n", -2, -1, "boundaries" => [-1])],
      postconditions: ["result == :good"]
    )
    c["seed"] = 1
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    failure = report.fetch("failures").first
    assert_equal(-1, failure.dig("original_args", "n"))
    assert_equal(-1, failure.dig("args", "n"),
                 "0 and -2 are not valid strict decreases from -1 in the [-2, -1] domain")
    assert_operator failure.dig("shrink", "rejected_domain"), :>, 0
    assert_operator failure.dig("shrink", "rejected_measure"), :>, 0,
                    "-2 is worse and the floor-division candidate -1 is equal; both must be rejected"
    assert_equal true, failure.dig("shrink", "strictly_decreasing")
  end

  def test_shrink_candidates_below_the_precondition_are_rejected_and_counted
    c = contract(
      property: "pre_shrink",
      arguments: [integer("n", 10, 20, "boundaries" => [20])],
      preconditions: ["args[:n] >= 15"],
      postconditions: ["result == :good"]
    )
    c["seed"] = 1
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    failure = report.fetch("failures").first
    assert_equal 15, failure.dig("args", "n")
    assert_operator failure.dig("shrink", "rejected_pre"), :>, 0
    assert_equal true, failure.dig("shrink", "strictly_decreasing")
    assert_equal true, failure.fetch("reproduced")
  end

  def test_pbt_budget_exhaustion_is_incomplete_and_not_claimed_minimal
    c = contract(
      property: "budget_exhausted",
      arguments: [integer("n", 10, 20, "boundaries" => [20])],
      postconditions: ["result == :good"],
      shrink_budget: 1,
      enum_limit: 1
    )
    c["seed"] = 1
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    assert_equal "incomplete", report.fetch("status")
    assert_equal "confirmed_incomplete", report.fetch("counterexample_status")
    failure = report.fetch("failures").first
    assert_equal "incomplete", failure.fetch("failure_status")
    assert_equal true, failure.fetch("reproduced")
    assert_equal "candidate_budget_exhausted", failure.dig("shrink", "stop_reason")
    assert_equal "budget_exhausted_not_known_local_minimum", failure.dig("shrink", "minimality")
    spec = P.generate_regression_spec(c, [failure])
    assert_includes spec, "budget_exhausted"
    assert_includes spec, "candidate_budget_exhausted"
  end

  # ------------------------------------------------------------------
  # 34.R1: lazy/bounded candidate generation, candidate and wall-clock
  # budgets. Large nested arrays must return promptly with an explicit
  # incomplete/budget status, and an exhausted search is never reported as
  # a reduced local minimum.
  # ------------------------------------------------------------------

  def test_nested_candidate_generation_is_lazy_and_bounded_before_materialization
    c = contract(
      property: "lazy_nested_candidates",
      arguments: [nested_array("grid", [2, 200, 200])],
      postconditions: ["result == :good"],
      target: { "require" => "./target", "module" => "LazyNestedTarget", "method" => "check" }
    )
    source = P.generate_property_test(c)
    Dir.mktmpdir("pbt-lazy") do |directory|
      File.write(File.join(directory, "target.rb"),
                 "module LazyNestedTarget\n  module_function\n  def check(**)\n    :bad\n  end\nend\n")
      generated = File.join(directory, "generated_test.rb")
      File.write(generated, source)
      require generated
      mod = Object.const_get(:GeneratedProperty_lazy_nested_candidates)
      schema = mod::DOMAIN.fetch(0)
      value = Array.new(2) { Array.new(200) { Array.new(200) { 5 } } }
      args = { grid: value }

      assert_includes source, "Enumerator.new",
                      "recursive candidate generation must be a lazy enumerator"
      assert_instance_of Enumerator, mod.value_candidates(schema, value)
      assert_instance_of Enumerator, mod.shrink_candidates(args, limit: 2)

      stream = mod.shrink_candidates(args, limit: 2)
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      first = stream.first(2)
      elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
      assert_equal 2, first.length
      assert_operator elapsed, :<, 1.0,
                      "pulling two candidates from 2x200x200 must not materialize the full list"
      assert_equal 3, mod.shrink_candidates(args, limit: 3).to_a.length
      assert_equal 1, mod.shrink_candidates(args, limit: 1).to_a.length
    end
  end

  def test_large_nested_ordered_arrays_return_promptly_with_explicit_budget_status
    [["3x30x30", [3, 30, 30]], ["2x200x200", [2, 200, 200]]].each do |label, widths|
      c = contract(
        property: "large_nested_#{label.tr('x', '_')}",
        arguments: [nested_array("grid", widths)],
        postconditions: ["result == :good"]
      )
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      report, status, error = run_generated(c, target_always_bad, timeout_seconds: 20)
      elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
      refute_equal :timeout, report, "#{label} must terminate before the external timeout: #{error}"
      assert_operator elapsed, :<, 5.0, "#{label} shrink must be bounded by the wall clock"
      refute status.success?
      assert_equal "incomplete", report.fetch("status")
      assert_equal "confirmed_incomplete", report.fetch("counterexample_status")
      failure = report.fetch("failures").first
      shrink = failure.fetch("shrink")
      assert_equal true, failure.fetch("reproduced")
      assert_equal failure.fetch("violation"), failure.fetch("final_violation")
      assert_equal failure.fetch("args"), failure.dig("replay", "args")
      assert_equal "incomplete", failure.fetch("failure_status")
      assert_equal "budget_exhausted_not_known_local_minimum", shrink.fetch("minimality")
      assert_includes %w[wall_clock_timeout candidate_limit_reached candidate_budget_exhausted],
                      shrink.fetch("stop_reason")
      assert(shrink.fetch("timed_out") || shrink.fetch("candidate_limit_exhausted") ||
             shrink.fetch("budget_exhausted"), "an explicit budget/limit flag must be set")
      assert_operator shrink.fetch("elapsed_seconds"), :<, 5.0
    end
  end

  def test_nested_candidate_and_execution_budgets_are_enforced_before_enumeration
    c = contract(
      property: "bounded_nested_budget",
      arguments: [nested_array("grid", [3, 30, 30])],
      postconditions: ["result == :good"],
      shrink_budget: 1,
      shrink_candidate_limit: 1,
      shrink_timeout_seconds: 10
    )
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    report, status, error = run_generated(c, target_always_bad, timeout_seconds: 15)
    elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
    refute_equal :timeout, report, "budget=1/candidate_limit=1 must terminate: #{error}"
    assert_operator elapsed, :<, 5.0
    refute status.success?
    assert_equal "incomplete", report.fetch("status")
    failure = report.fetch("failures").first
    shrink = failure.fetch("shrink")
    assert_equal 1, shrink.fetch("candidate_limit")
    assert_equal 1, shrink.fetch("budget")
    assert_operator shrink.fetch("candidates"), :<=, 1,
                    "candidate_limit=1 must cap enumeration before the recursive list is built"
    assert_operator shrink.fetch("reexecuted"), :<=, 2,
                    "execution budget=1 plus the final replay"
    assert_equal true, shrink.fetch("candidate_limit_exhausted")
    assert_equal true, shrink.fetch("budget_exhausted")
    assert_equal "candidate_limit_reached", shrink.fetch("stop_reason")
    assert_equal "incomplete", failure.fetch("failure_status")
    assert_equal "budget_exhausted_not_known_local_minimum", shrink.fetch("minimality")
    assert_equal true, failure.fetch("reproduced")
  end

  def test_wall_clock_timeout_is_explicit_and_never_reported_as_reduced_minimum
    c = contract(
      property: "wall_clock_nested_timeout",
      arguments: [nested_array("grid", [3, 30, 30])],
      postconditions: ["result == :good"],
      shrink_timeout_seconds: 0.001
    )
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    report, status, error = run_generated(c, target_always_bad, timeout_seconds: 15)
    elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
    refute_equal :timeout, report, "the wall-clock budget must terminate the shrinker: #{error}"
    assert_operator elapsed, :<, 5.0
    refute status.success?
    assert_equal "incomplete", report.fetch("status")
    failure = report.fetch("failures").first
    shrink = failure.fetch("shrink")
    assert_equal "wall_clock_timeout", shrink.fetch("stop_reason")
    assert_equal true, shrink.fetch("timed_out")
    assert_equal true, shrink.fetch("budget_exhausted")
    assert_equal "budget_exhausted_not_known_local_minimum", shrink.fetch("minimality")
    assert_equal "incomplete", failure.fetch("failure_status")
    assert_equal true, failure.fetch("reproduced")
    assert_equal failure.fetch("violation"), failure.fetch("final_violation")
    assert_equal failure.fetch("args"), failure.dig("replay", "args")
    trace = shrink.fetch("measure_trace")
    assert_equal trace.length - 1, shrink.fetch("accepted")
    assert trace.each_cons(2).all? { |left, right| right < left }
    assert_operator shrink.fetch("elapsed_seconds"), :<, 2.0
  end

  def test_wall_clock_timeout_after_a_rejected_last_candidate_is_not_local_minimum
    c = contract(
      property: "wall_clock_after_rejected_candidate",
      arguments: [{ "name" => "mode", "type" => "enum", "values" => %w[a b] }],
      postconditions: ["result == :good"],
      shrink_timeout_seconds: 0.1
    )
    target = <<~RUBY
      module PbtTarget
        module_function
        def check(mode:)
          if mode == "a"
            sleep 0.2
            raise "slow rejected candidate"
          end
          :bad
        end
      end
    RUBY
    report, status, error = run_generated(c, target, timeout_seconds: 10)
    refute_equal :timeout, report, "the wall clock must terminate the shrinker: #{error}"
    refute status.success?
    failure = report.fetch("failures").first
    shrink = failure.fetch("shrink")
    assert_equal "incomplete", failure.fetch("failure_status")
    assert_equal "wall_clock_timeout", shrink.fetch("stop_reason")
    assert_equal true, shrink.fetch("timed_out")
    assert_equal true, shrink.fetch("budget_exhausted")
    assert_equal "budget_exhausted_not_known_local_minimum", shrink.fetch("minimality")
  end

  def test_small_ordered_array_and_nested_object_shrink_keep_local_minimum_and_replay
    rows_schema = {
      "name" => "rows", "type" => "array", "min_items" => 1, "max_items" => 2,
      "items" => {
        "name" => "row", "type" => "object",
        "properties" => [
          { "name" => "id", "type" => "integer", "min" => 0, "max" => 9 },
          { "name" => "flags", "type" => "array", "min_items" => 1, "max_items" => 2,
            "items" => { "name" => "flag", "type" => "bool" } }
        ]
      }
    }
    c = contract(
      property: "small_nested_budget",
      arguments: [rows_schema],
      postconditions: ["result == :good"],
      trials: 3,
      shrink_timeout_seconds: 5
    )
    c["seed"] = 3
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    failures = report.fetch("failures")
    refute_empty failures
    assert_operator failures.count { |failure| failure.dig("shrink", "accepted").to_i.positive? }, :>, 0,
                    "at least one small nested input must shrink"
    failures.each do |failure|
      shrink = failure.fetch("shrink")
      assert_equal true, failure.fetch("reproduced")
      assert_equal failure.fetch("violation"), failure.fetch("final_violation")
      assert_equal failure.fetch("args"), failure.dig("replay", "args")
      assert_equal "local_minimum", shrink.fetch("stop_reason")
      assert_equal "1-minimal_under_measure_order_and_candidates", shrink.fetch("minimality")
      assert_equal "reproduced", failure.fetch("failure_status")
      assert_equal false, shrink.fetch("timed_out")
      assert_equal false, shrink.fetch("candidate_limit_exhausted")
      assert_equal true, shrink.fetch("strictly_decreasing")
      rows = failure.dig("args", "rows")
      assert_equal 1, rows.length
      assert_equal 0, rows.first.fetch("id")
      assert_equal [false], rows.first.fetch("flags")
    end
    assert_equal 5, report.dig("shrinker", "timeout_seconds")
  end

  # ------------------------------------------------------------------
  # 34.R4, 63.R3/R4: metadata binding, non-reproduction rejection.
  # ------------------------------------------------------------------

  def test_report_and_regression_spec_bind_seed_hashes_expected_and_shrink_process
    c = contract(
      property: "binding_metadata",
      arguments: [integer("n", 10, 20, "boundaries" => [20])],
      postconditions: ["result >= 10"]
    )
    c["seed"] = 99
    report, status, = run_generated(c, "module PbtTarget\n  module_function\n  def check(n:)\n    0\n  end\nend\n")
    refute status.success?
    failure = report.fetch("failures").first
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("generator_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("spec_sha256"))
    assert_match(/\A[0-9a-f]{40,64}\z/, report.fetch("generator_commit"))
    assert_match(/\A[0-9a-f]{64}\z/, failure.dig("replay", "target_sha256"))
    assert_equal report.fetch("generator_sha256"), failure.dig("replay", "generator_sha256")
    assert_equal report.fetch("spec_sha256"), failure.dig("replay", "spec_sha256")
    assert_equal 99, failure.dig("replay", "seed")
    assert_equal failure.fetch("violation"), failure.dig("replay", "violation")
    assert_equal failure.fetch("original_args"), failure.dig("replay", "original_args")
    assert_equal failure.dig("shrink", "stop_reason"), failure.dig("replay", "shrink", "stop_reason")
    assert_equal failure.dig("shrink", "budget"), failure.dig("replay", "shrink", "budget")

    tampered_elapsed = JSON.parse(JSON.generate(failure))
    tampered_elapsed.dig("replay", "shrink")["elapsed_seconds"] += 0.000001
    assert_raises(P::InvalidContract) { P.generate_regression_spec(c, [tampered_elapsed]) }

    spec = P.generate_regression_spec(c, report.fetch("failures"))
    %w[GENERATOR_SHA256 GENERATOR_COMMIT SPEC_SHA256 TARGET_SHA256 VIOLATIONS ORIGINAL_INPUTS SHRINK_PROCESS SEED].each do |name|
      assert_includes spec, name
    end
    assert_includes spec, "recorded actual"
    assert_includes spec, "stop local_minimum"

    non_reproduced = JSON.parse(JSON.generate(failure)).merge("reproduced" => false)
    assert_raises(P::InvalidContract) { P.generate_regression_spec(c, [non_reproduced]) }
    %w[reproduced replay args shrink].each do |field|
      assert_raises(P::InvalidContract) { P.generate_regression_spec(c, [failure.except(field)]) }
    end
    %w[generator_source_sha256 spec_sha256 generator_sha256 target_sha256 args result final_violation].each do |field|
      corrupt = JSON.parse(JSON.generate(failure))
      corrupt.fetch("replay")[field] = "tampered"
      assert_raises(P::InvalidContract) { P.generate_regression_spec(c, [corrupt]) }
      corrupt["replay_sha256"] = Digest::SHA256.hexdigest(JSON.generate(P.canonical_pbt_hash(corrupt["replay"])))
      assert_raises(P::InvalidContract) { P.generate_regression_spec(c, [corrupt]) }
    end
  end

  def test_pbt_replay_digest_is_stable_across_json_versions_without_losing_float_bits
    digest_for = lambda do |json_version, replay_json|
      script = <<~'RUBY'
        gem "json", ARGV.fetch(0) unless ARGV.fetch(0) == "default"
        require "json"
        require "digest"
        require_relative "lib/rails_formal/verification_portfolio"
        replay = JSON.parse(STDIN.read)
        puts Digest::SHA256.hexdigest(JSON.generate(RailsFormal::VerificationPortfolio.canonical_pbt_replay(replay)))
      RUBY
      stdout, stderr, status = Open3.capture3(
        { "GEM_PATH" => Gem.path.join(File::PATH_SEPARATOR) }, RbConfig.ruby, "-e", script, json_version,
        stdin_data: replay_json, chdir: ROOT
      )
      assert status.success?, stderr
      stdout.strip
    end

    wire_forms = [
      '{"shrink":{"elapsed_seconds":1.0e-06}}',
      '{"shrink":{"elapsed_seconds":0.000001}}'
    ]
    available_versions = Gem::Specification.find_all_by_name("json").map { |spec| spec.version.to_s }.uniq
    versions = (["default"] + available_versions).uniq
    digests = versions.product(wire_forms).map { |version, wire| digest_for.call(version, wire) }
    assert_equal 1, digests.uniq.length, "JSON version and float spelling must not affect replay binding"
    refute_equal digests.first, Digest::SHA256.hexdigest(
      JSON.generate(P.canonical_pbt_replay("shrink" => { "elapsed_seconds" => 0.000002 }))
    )
    assert_raises(ArgumentError) { P.canonical_pbt_replay("elapsed_seconds" => 1.0, elapsed_seconds: 1.0) }
  end

  def test_rehashed_shrink_history_must_agree_with_the_accepted_execution
    c = contract(property: "shrink_history", arguments: [integer("n", 10, 20, "boundaries" => [20])],
                 postconditions: ["result >= 10"])
    report, status, = run_generated(c, "module PbtTarget; def self.check(n:); 0; end; end")
    refute status.success?
    original = report.fetch("failures").first
    assert_includes P.generate_regression_spec(c, [original]), "SHRINK_PROCESS"
    mutations = [
      ->(f) { f["shrink"]["measure_trace"] << f["final_measure"] },
      ->(f) { f["shrink"]["budget"] = 0 },
      ->(f) { f["shrink"]["budget_exhausted"] = true },
      ->(f) { f["shrink"]["minimality"] = "global_minimum" },
      ->(f) { f["shrink"]["candidate_limit_exhausted"] = true },
      ->(f) { f["shrink"]["stop_reason"] = "final_replay_mismatch" },
      ->(f) { f["shrink"]["accepted_actual_sha256"] = "f" * 64 },
      ->(f) { f["result"] = 0.0 },
      ->(f) { f["failed"] = [99] },
      ->(f) { f["failure_status"] = "non_reproducible" }
    ]
    mutations.each do |mutation|
      failure = JSON.parse(JSON.generate(original))
      mutation.call(failure)
      failure["replay"].merge!(failure.slice("shrink", "result", "failed", "failure_status"))
      failure["replay_sha256"] = Digest::SHA256.hexdigest(JSON.generate(P.canonical_pbt_hash(failure["replay"])))
      assert_raises(P::InvalidContract) { P.generate_regression_spec(c, [failure]) }
    end
  end

  def test_final_replay_requires_the_same_actual_even_if_the_same_postcondition_fails
    c = contract(property: "unstable_result", arguments: [integer("n", 10, 10)], postconditions: ["false"])
    ["@calls", "@calls == 1 ? 1 : 1.0", "(@shared ||= []).replace([@calls])",
     '@calls == 1 ? {k: 1} : {"k" => 1}'].each do |expression|
      target = <<~RUBY
        module PbtTarget
          def self.check(n:)
            @calls = (@calls || 0) + 1
            #{expression}
          end
        end
      RUBY
      report, status, = run_generated(c, target)
      refute status.success?
      failure = report.fetch("failures").first
      assert_equal failure["violation"], failure["final_violation"]
      assert_equal false, failure["reproduced"], expression
      assert_equal "non_reproducible", failure["failure_status"]
      assert_equal "final_replay_mismatch", failure.dig("shrink", "stop_reason")
      assert_equal "incomplete", report["status"]
      assert_raises(P::InvalidContract) { P.generate_regression_spec(c, [failure]) }
    end
  end

  def test_non_reproducible_generated_counterexample_is_incomplete_and_not_saved
    c = contract(
      property: "flaky_non_reproducible",
      arguments: [integer("n", 10, 10)],
      postconditions: ["result >= 10"]
    )
    flaky = <<~RUBY
      module PbtTarget
        @calls = 0
        class << self
          attr_accessor :calls
        end
        module_function
        def check(n:)
          self.calls += 1
          self.calls == 1 ? 0 : n
        end
      end
    RUBY
    report, status, = run_generated(c, flaky)
    refute status.success?, "a non-reproducible result must not exit successfully"
    failure = report.fetch("failures").first
    assert_equal "incomplete", report.fetch("status")
    assert_equal "non_reproducible", report.fetch("counterexample_status")
    assert_equal false, failure.fetch("reproduced")
    assert_equal "non_reproducible", failure.fetch("failure_status")
    assert_equal "final_replay_mismatch", failure.dig("shrink", "stop_reason")
    assert_equal false, failure.dig("replay", "reproduced")
    assert_raises(P::InvalidContract) { P.generate_regression_spec(c, [failure]) }
  end

  # ------------------------------------------------------------------
  # 54.R1-R4: diagnosis vocabulary, UNSAT evidence, SAT witness, timeout.
  # ------------------------------------------------------------------

  def test_rare_precondition_with_zero_samples_is_not_unsatisfiable
    c = contract(
      property: "rare_precondition",
      arguments: [integer("n", 0, 999_999)],
      preconditions: ["args[:n] == 543210"],
      postconditions: ["false"],
      trials: 20
    )
    c["seed"] = 1234
    report, status, = run_generated(c, target_always_bad, timeout_seconds: 30)
    refute status.success?
    assert_equal "incomplete", report.fetch("status")
    assert_equal 0, report.fetch("tested")
    assert_equal "no_valid_sample_found", report.fetch("diagnosis")
    assert_equal "unknown", report.dig("satisfiability", "status")
    assert_equal 1_000_000, report.dig("satisfiability", "domain_cardinality")
    assert_equal false, report.dig("satisfiability", "verified")
    assert_operator report.fetch("rejected"), :>, 0
    assert_equal report.fetch("attempted"), report.fetch("tested") + report.fetch("rejected")
    assert_operator report.fetch("discard_rate"), :>, 0
  end

  def test_finite_evidence_cannot_contradict_its_recheck_or_actual_generation
    { "== 1" => ["witness_recheck_failed", 0],
      "<= 2" => ["witness_rejected_during_generation", 0],
      "> 1" => ["unsat_contradicted_by_accepted_input", 1] }.each do |condition, (reason, tested)|
      c = contract(property: "unstable_pre", arguments: [integer("n", 1, 1)],
                   preconditions: ["((@calls = @calls.to_i + 1) #{condition})"], postconditions: ["true"])
      report, status, = run_generated(c, target_always_bad)
      refute status.success?, reason
      assert_equal "incomplete", report.fetch("status")
      assert_equal "invalid_satisfiability_evidence", report.fetch("diagnosis")
      assert_equal tested, report.fetch("tested")
      evidence = report.fetch("satisfiability")
      assert_equal ["invalid_evidence", false, reason], evidence.values_at("status", "verified", "reason")
    end
  end

  def test_recorded_sat_witness_must_have_exactly_the_declared_arguments
    c = contract(property: "extra_key", arguments: [integer("n", 0, 999_999)],
                 preconditions: ["args[:n] == 543210"], postconditions: ["true"])
    c["satisfiability_evidence"] = {
      "method" => "smt", "solver" => "z3", "status" => "sat", "verified" => true,
      "constraint_sha256" => P.pbt_satisfiability_sha256(c),
      "witness" => { "n" => 543210, "other" => "undeclared" }
    }
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    assert_equal "invalid_evidence", report.dig("satisfiability", "status")
    assert_equal 0, report.fetch("tested")
  end

  def test_precondition_timeout_stops_enumeration_and_sampling_without_claiming_unsat
    [3, 1_000_000].each do |max|
      c = contract(property: "slow_pre", arguments: [integer("n", 1, max)], preconditions: ["(sleep; true)"],
                   trials: 10, evaluation_timeout_seconds: 0.1)
      report, status, = run_generated(c, target_always_bad, timeout_seconds: 4)
      refute_equal :timeout, report
      refute status.success?
      assert_equal "incomplete", report["status"]
      assert_equal "constraint_evaluation_timeout", report["diagnosis"]
      assert_equal 1, report.dig("generation", "constraint_timeouts")
      refute report.dig("satisfiability", "verified")
      refute report.dig("satisfiability", "exhausted")
      assert_equal 0, report["tested"]
      assert_equal(max == 3 ? 0 : 1, report["attempted"])
    end
  end

  def test_empty_set_does_not_expand_its_integer_domain
    set = { "type" => "integer_set", "name" => "xs", "min" => 0, "max" => 10**30,
            "min_items" => 0, "max_items" => 0 }
    c = contract(property: "empty_set", arguments: [set], postconditions: ["args[:xs].empty?"])
    report, status, = run_generated(c, target_always_bad, timeout_seconds: 4)
    refute_equal :timeout, report
    assert status.success?
    assert_equal 1, report.dig("satisfiability", "domain_cardinality")
    assert_equal [], report.dig("satisfiability", "witness", "xs")
  end

  def test_unique_integer_set_counts_each_order_that_ruby_can_observe
    set = { "type" => "integer_set", "name" => "xs", "min" => 1, "max" => 3,
            "min_items" => 3, "max_items" => 3 }
    c = contract(property: "ordered_set", arguments: [set], preconditions: ["false"])
    report, = run_generated(c, target_always_bad)
    assert_equal "unsatisfiable_preconditions", report["diagnosis"]
    assert_equal [6, 6, true], report.fetch("satisfiability").values_at("domain_cardinality", "enumerated", "exhausted")

    c["preconditions"] = ["args[:xs] == [3, 2, 1]"]
    report, = run_generated(c, target_always_bad)
    assert_equal "sat", report.dig("satisfiability", "status")
    assert_equal [3, 2, 1], report.dig("satisfiability", "witness", "xs")

    c["enum_limit"] = 5
    c["preconditions"] = ["false"]
    report, = run_generated(c, target_always_bad)
    assert_equal "no_valid_sample_found", report["diagnosis"]
    assert_equal [6, 0, false], report.fetch("satisfiability").values_at("domain_cardinality", "enumerated", "exhausted")
  end

  def test_mutating_constraints_cannot_certify_or_execute_a_changed_witness
    c = contract(property: "mutable_pre", arguments: [integer("n", 1, 1)],
                 preconditions: ["(args[:n] = 99; true)"], postconditions: ["true"])
    nested = contract(property: "mutable_db", arguments: [nested_array("xs", [1, 1], min: 1, max: 1)],
                      db_constraints: { "checks" => ["(args[:xs].first.clear; true)"] }, postconditions: ["true"])
    [c, nested].each do |input|
      report, status, = run_generated(input, target_always_bad)
      refute status.success?
      assert_equal "constraint_evaluation_error", report["diagnosis"]
      assert_equal "unknown", report.dig("satisfiability", "status")
      assert_nil report.dig("satisfiability", "witness")
      assert_equal 0, report["tested"]
    end
  end

  def test_true_contradiction_requires_finite_enumeration_result
    c = contract(
      property: "true_contradiction",
      arguments: [integer("n", 10, 20)],
      preconditions: ["args[:n] > args[:n]"],
      postconditions: ["false"],
      trials: 5
    )
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    assert_equal "incomplete", report.fetch("status")
    assert_equal "unsatisfiable_preconditions", report.fetch("diagnosis")
    assert_equal "unsat", report.dig("satisfiability", "status")
    assert_equal true, report.dig("satisfiability", "verified")
    assert_equal "finite_enumeration", report.dig("satisfiability", "method")
    assert_equal true, report.dig("satisfiability", "exhausted")
    assert_equal 11, report.dig("satisfiability", "enumerated")
  end

  def test_partial_constraint_errors_are_not_ordinary_discards
    expression = "1 / args[:n] > 0"
    [{ preconditions: [expression] }, { db_constraints: { "checks" => [expression] } }].each do |options|
      c = contract(property: "partial_constraint", arguments: [integer("n", 0, 1)],
                   trials: 20, postconditions: ["result == :bad"], **options)
      report, status, = run_generated(c, target_always_bad)
      assert_operator report.fetch("tested"), :>, 0
      assert_operator report.fetch("discarded"), :>, 0
      refute status.success?
      assert_equal "sat", report.dig("satisfiability", "status")
      assert_equal "incomplete", report.fetch("status")
      assert_equal "constraint_evaluation_error", report.fetch("diagnosis")
      assert_equal report.fetch("discarded"), report.dig("generation", "constraint_errors")
      assert_operator report.dig("satisfiability", "constraint_errors"), :>, 0
    end
  end

  def test_slow_final_replay_prevents_a_local_minimum_claim
    c = contract(property: "slow_final", arguments: [integer("n", 0, 0)], shrink_timeout_seconds: 0.05)
    target = <<~RUBY
      module PbtTarget
        def self.check(**)
          sleep 0.12 if @called
          @called = true
          :bad
        end
      end
    RUBY
    report, status, = run_generated(c, target)
    refute status.success?
    failure = report.fetch("failures").first
    assert_equal true, failure.fetch("reproduced")
    assert_equal "incomplete", failure.fetch("failure_status")
    assert_equal "wall_clock_timeout", failure.dig("shrink", "stop_reason")
    assert_equal true, failure.dig("shrink", "timed_out")
  end

  def test_hanging_final_replay_is_incomplete_and_cannot_be_exported
    c = contract(property: "hanging_replay", arguments: [integer("n", 0, 0)],
                 evaluation_timeout_seconds: 0.15)
    target = <<~RUBY
      module PbtTarget
        def self.check(**)
          sleep if @called
          @called = true
          :bad
        end
      end
    RUBY
    report, status, = run_generated(c, target, timeout_seconds: 4)
    refute_equal :timeout, report
    refute status.success?
    assert_equal "incomplete", report.fetch("status")
    failure = report.fetch("failures").first
    assert_equal false, failure.fetch("reproduced")
    assert_equal "final_replay_timeout", failure.dig("shrink", "stop_reason")
    assert_equal "final_replay_timeout", report.fetch("diagnosis")
    assert_equal "incomplete", report.fetch("counterexample_status")
    assert_equal "incomplete", failure.fetch("failure_status")
    refute failure.key?("result")
    refute failure.key?("error_class")
    assert_raises(P::InvalidContract) { P.generate_regression_spec(c, [failure]) }
  end

  def test_hanging_candidate_preserves_the_last_confirmed_input
    c = contract(property: "hanging_candidate",
                 arguments: [{ "name" => "mode", "type" => "enum", "values" => %w[a b] }],
                 shrink_timeout_seconds: 0.1, trials: 5)
    target = 'module PbtTarget; def self.check(mode:); sleep if mode == "a"; :bad; end; end'
    report, status, = run_generated(c, target, timeout_seconds: 4)
    refute_equal :timeout, report
    refute status.success?
    failure = report.fetch("failures").first
    assert_equal 1, report.fetch("attempted")
    assert_equal({ "mode" => "b" }, failure.fetch("args"))
    assert_equal true, failure.fetch("reproduced")
    assert_equal "wall_clock_timeout", failure.dig("shrink", "stop_reason")
    assert_equal "incomplete", failure.fetch("failure_status")
    assert_equal "postcondition:0", failure.fetch("final_violation")
  end

  def test_hanging_initial_call_does_not_count_as_tested_or_falsified
    c = contract(property: "hanging_target", arguments: [integer("n", 0, 0)], trials: 5,
                 evaluation_timeout_seconds: 0.15)
    report, status, = run_generated(c, 'module PbtTarget; def self.check(**); sleep; end; end', timeout_seconds: 4)
    refute_equal :timeout, report
    refute status.success?
    assert_equal "incomplete", report.fetch("status")
    assert_equal "evaluation_timeout", report.fetch("diagnosis")
    assert_equal 1, report.fetch("attempted")
    assert_equal 0, report.fetch("tested")
    assert_empty report.fetch("failures")
    assert_equal 1, report.dig("generation", "evaluation_timeouts")
  end

  def test_an_explicit_target_timeout_exception_is_not_a_watchdog_interrupt
    c = contract(property: "target_timeout_error", arguments: [integer("n", 0, 0)])
    source = 'module PbtTarget; def self.check(**); raise Timeout::Error, "target timeout"; end; end'
    report, status, = run_generated(c, source)
    refute status.success?
    assert_equal "failed", report.fetch("status")
    failure = report.fetch("failures").first
    assert_equal "Timeout::Error", failure.fetch("error_class")
    assert_equal true, failure.fetch("reproduced")
    assert_equal false, failure.dig("shrink", "timed_out")
  end

  def test_undefined_smaller_candidate_is_not_a_proof_of_local_minimality
    c = contract(property: "unknown_smaller", arguments: [integer("n", 0, 1)],
                 preconditions: ["1 / args[:n] == 1"])
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    assert_equal "incomplete", report.fetch("status")
    failure = report.fetch("failures").first
    assert_equal({ "n" => 1 }, failure.fetch("args"))
    assert_equal true, failure.fetch("reproduced")
    assert_equal "incomplete", failure.fetch("failure_status")
    assert_operator failure.dig("shrink", "constraint_errors"), :>, 0
    assert_equal "constraint_evaluation_error", failure.dig("shrink", "stop_reason")
    assert_equal "not_claimed_constraint_evaluation_error", failure.dig("shrink", "minimality")
  end

  def test_constraint_exception_is_not_a_proof_of_unsatisfiability
    c = contract(property: "undefined_pre", arguments: [integer("n", 0, 2)],
                 preconditions: ["1 / args[:n] > 3"])
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    assert_equal "incomplete", report.fetch("status")
    assert_equal "unknown", report.dig("satisfiability", "status")
    assert_equal "constraint_evaluation_error", report.dig("satisfiability", "reason")
    refute report.dig("satisfiability", "verified")
  end

  def test_one_trial_witness_does_not_exceed_the_generation_budget
    c = contract(property: "single_witness", arguments: [integer("n", 10, 20)],
                 preconditions: ["args[:n] == 15"], trials: 1)
    report, = run_generated(c, target_always_bad)
    assert_equal 1, report.dig("generation", "attempted")
    assert_equal 1, report.fetch("tested")
    assert report.dig("satisfiability", "witness_generated")
  end

  def test_sat_witness_is_rechecked_and_generated_before_random_sampling
    c = contract(
      property: "sat_witness",
      arguments: [integer("n", 10, 20)],
      preconditions: ["args[:n] == 15"],
      postconditions: ["result == :good"],
      trials: 2
    )
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    assert_equal "sat", report.dig("satisfiability", "status")
    assert_equal 15, report.dig("satisfiability", "witness", "n")
    assert_equal true, report.dig("satisfiability", "witness_rechecked")
    assert_equal true, report.dig("satisfiability", "witness_generated")
    failure = report.fetch("failures").first
    assert_equal 15, failure.dig("args", "n")
    assert_equal true, failure.fetch("reproduced")
  end

  def test_solver_timeout_and_unsupported_status_are_not_unsatisfiable
    %w[timeout unsupported unknown].each do |status|
      c = contract(
        property: "solver_#{status}",
        arguments: [integer("n", 0, 999_999)],
        preconditions: ["args[:n] == 543210"],
        postconditions: ["false"],
        trials: 5
      )
      c["satisfiability_evidence"] = {
        "method" => "smt",
        "solver" => "z3",
        "status" => status,
        "verified" => false,
        "constraint_sha256" => P.pbt_satisfiability_sha256(c),
        "command" => "z3 -smt2 probe.smt2",
        "exit_status" => status == "unsat" ? 0 : 1,
        "stdout" => status
      }
      report, run_status, = run_generated(c, target_always_bad)
      refute run_status.success?
      assert_equal "incomplete", report.fetch("status")
      assert_equal "no_valid_sample_found", report.fetch("diagnosis")
      assert_equal status, report.dig("satisfiability", "status")
      assert_equal false, report.dig("satisfiability", "verified")
    end
  end

  def test_low_acceptance_is_incomplete_and_never_passed
    c = contract(
      property: "low_acceptance",
      arguments: [integer("n", 0, 1000)],
      preconditions: ["args[:n] < 2"],
      postconditions: ["true"],
      trials: 100,
      min_tested: 50
    )
    c["seed"] = 7
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    assert_equal "incomplete", report.fetch("status")
    assert_equal "low_acceptance", report.fetch("diagnosis")
    assert_operator report.fetch("tested"), :<, report.fetch("min_tested")
    assert_equal report.fetch("tested"), report.fetch("accepted")
    assert_equal report.fetch("attempted"), report.fetch("tested") + report.fetch("rejected")
  end

  def test_recorded_smt_unsat_is_accepted_only_with_bound_evidence
    c = contract(
      property: "recorded_smt_unsat",
      arguments: [integer("n", 0, 999_999)],
      preconditions: ["args[:n] < 0"],
      postconditions: ["false"],
      trials: 5
    )
    c["satisfiability_evidence"] = {
      "method" => "smt",
      "solver" => "z3",
      "status" => "unsat",
      "verified" => true,
      "constraint_sha256" => P.pbt_satisfiability_sha256(c),
      "command" => "z3 -smt2 constraints.smt2",
      "exit_status" => 0,
      "stdout" => "unsat\n"
    }
    report, status, = run_generated(c, target_always_bad)
    refute status.success?
    assert_equal "unsatisfiable_preconditions", report.fetch("diagnosis")
    assert_equal "smt", report.dig("satisfiability", "method")
    assert_equal true, report.dig("satisfiability", "verified")

    invalid = JSON.parse(JSON.generate(c))
    invalid["satisfiability_evidence"]["constraint_sha256"] = "0" * 64
    invalid_report, invalid_status, = run_generated(invalid, target_always_bad)
    refute invalid_status.success?
    refute_equal "unsatisfiable_preconditions", invalid_report.fetch("diagnosis")
    assert_equal "invalid_satisfiability_evidence", invalid_report.fetch("diagnosis")
    assert_equal false, invalid_report.dig("satisfiability", "verified")
  end

  def test_self_declared_unsat_does_not_hide_a_rare_valid_input
    c = contract(property: "rare_forged", arguments: [integer("n", 0, 999_999)],
                 preconditions: ["args[:n] == 543210"], seed: 1234, trials: 20)
    claim = { "status" => "unsat", "verified" => true,
              "constraint_sha256" => P.pbt_satisfiability_sha256(c) }
    [
      claim.merge("method" => "smt", "solver" => "z3", "command" => "z3 constraints.smt2",
                  "exit_status" => 0, "stdout" => "unsat\n"),
      claim.merge("method" => "finite_enumeration", "exhausted" => true,
                  "domain_cardinality" => 1_000_000, "enumerated" => 1_000_000)
    ].each do |evidence|
      c["satisfiability_evidence"] = evidence
      report, status, = run_generated(c, target_always_bad)
      refute status.success?
      assert_equal 0, report.fetch("tested")
      assert_equal "incomplete", report.fetch("status")
      refute_equal "unsatisfiable_preconditions", report.fetch("diagnosis")
      refute report.dig("satisfiability", "verified")
    end
  end

  def test_generated_rspec_wrapper_checks_status_trials_and_diagnosis
    c = contract(
      property: "wrapper_checks",
      arguments: [integer("n", 0, 1)],
      postconditions: ["true"]
    )
    source = P.generate_property_test(c)
    assert_includes source, 'expect(report.fetch("status")).to eq("passed")'
    assert_includes source, 'expect(report.fetch("tested")).to be >= report.fetch("min_tested")'
    assert_includes source, 'expect(report.fetch("accepted")).to eq(report.fetch("tested"))'
    assert_includes source, 'expect(report.fetch("failures")).to be_empty'
    assert_includes source, 'expect(report.fetch("generation").fetch("diagnosis")).to eq("ok")'
    assert_includes source, 'expect(report.fetch("satisfiability").fetch("status")).not_to eq("unsat")'
  end

  def test_empty_domains_and_invalid_budgets_are_contract_errors
    c = contract(property: "empty_domain", arguments: [integer("n", 20, 10)])
    assert_raises(P::InvalidContract) { P.generate_property_test(c) }

    c = contract(property: "empty_enum", arguments: [{ "name" => "e", "type" => "enum", "values" => [] }])
    assert_raises(P::InvalidContract) { P.generate_property_test(c) }

    c = contract(property: "bad_budget", arguments: [integer("n", 0, 1)], shrink_budget: 0)
    assert_raises(P::InvalidContract) { P.generate_property_test(c) }

    [0, -1, "1", Float::NAN, Float::INFINITY].each do |bad_timeout|
      c = contract(property: "bad_timeout", arguments: [integer("n", 0, 1)],
                   shrink_timeout_seconds: bad_timeout)
      assert_raises(P::InvalidContract) { P.generate_property_test(c) }
      c = contract(property: "bad_evaluation_timeout", arguments: [integer("n", 0, 1)],
                   evaluation_timeout_seconds: bad_timeout)
      assert_raises(P::InvalidContract) { P.generate_property_test(c) }
    end
  end

  # ------------------------------------------------------------------
  # 34.R5, 54.R5, 63.R5: mutations that must be killed by these tests.
  # ------------------------------------------------------------------

  def test_removing_the_strict_measure_gate_changes_the_minimized_witness
    c = contract(
      property: "measure_gate_mutation",
      arguments: [integer("n", -1, 1, "boundaries" => [0])],
      postconditions: ["result == :good"]
    )
    c["seed"] = 3
    source = P.generate_property_test(c)
    assert_includes source, "candidate_measure < current_measure"

    normal = JSON.parse(run_source(source, target_always_bad).first.to_json)
    assert_equal 0, normal.dig("failures", 0, "args", "n")

    mutant_source = source.sub("unless candidate_measure < current_measure", "if false")
    refute_equal source, mutant_source
    mutant, mutant_status, = run_source(mutant_source, target_always_bad)
    refute mutant_status.success?
    assert_equal(-1, mutant.dig("failures", 0, "args", "n"),
                 "without the gate the 0 -> -1 step is accepted; a test expecting 0 kills the mutation")
    assert_equal false, mutant.dig("failures", 0, "shrink", "strictly_decreasing")
  end

  def test_zero_tested_only_unsat_mutation_is_killed_by_the_rare_precondition_test
    c = contract(
      property: "unsat_mutation",
      arguments: [integer("n", 0, 999_999)],
      preconditions: ["args[:n] == 543210"],
      postconditions: ["false"],
      trials: 10
    )
    c["seed"] = 1234
    source = P.generate_property_test(c)
    mutant_source = source.sub(
      %Q{"no_valid_sample_found"},
      %Q{"unsatisfiable_preconditions"}
    )
    refute_equal source, mutant_source, "the generated diagnosis block must contain the tested.zero? branch"
    mutant, mutant_status, = run_source(mutant_source, target_always_bad)
    refute mutant_status.success?
    assert_equal "unsatisfiable_preconditions", mutant.fetch("diagnosis")
    canonical, = run_source(source, target_always_bad)
    assert_equal "no_valid_sample_found", canonical.fetch("diagnosis")
  end

  # ------------------------------------------------------------------
  # 34.R2, 63.R2: Lean theorem + Ruby/Lean measure translation validation.
  # ------------------------------------------------------------------

  def test_lean_termination_proof_checks
    path = File.join(ROOT, "Rails/PbtShrinkTermination.lean")
    out, err, status = run_command_with_timeout(["lake", "env", "lean", path], ROOT, 300)
    refute_nil status, "Lean check timed out\n#{out}\n#{err}"
    assert status.success?, "#{out}\n#{err}"
    text = File.read(path)
    assert_includes text, "theorem no_infinite_decreasing"
    assert_includes text, "theorem decreasing_sequence_bounded"
    assert_includes text, "theorem runFuel_measure_bound"
    assert_includes text, "theorem removed_array_element_decreases"
    assert_includes text, "theorem shrunk_array_item_decreases"
    assert_includes text, "theorem shrunk_object_field_decreases"
    refute_includes text, "sorry"
    refute_includes text, "admit"
  end

  def test_ruby_measure_agrees_with_the_lean_scalar_measure_table
    c = contract(
      property: "measure_probe",
      arguments: [
        integer("n", -10, 10),
        { "name" => "flag", "type" => "bool" },
        { "name" => "mode", "type" => "enum", "values" => %w[a b c] }
      ],
      postconditions: ["true"]
    )
    source = P.generate_property_test(c)
    Dir.mktmpdir("pbt-measure") do |directory|
      File.write(File.join(directory, "target.rb"), target_always_bad)
      path = File.join(directory, "measure_probe.rb")
      File.write(path, source)
      require path
      mod = Object.const_get(:GeneratedProperty_measure_probe)
      expected_ints = { -3 => 5, -2 => 3, -1 => 1, 0 => 0, 1 => 2, 2 => 4, 3 => 6 }
      expected_ints.each { |value, measure| assert_equal measure, mod.integer_measure(value) }
      int_arg = c.fetch("arguments").first
      assert_equal 5, mod.value_measure(int_arg, -3)
      bool_arg = c.fetch("arguments")[1]
      assert_equal 0, mod.value_measure(bool_arg, false)
      assert_equal 1, mod.value_measure(bool_arg, true)
      enum_arg = c.fetch("arguments")[2]
      assert_equal 2, mod.value_measure(enum_arg, "c")
      set_arg = { "name" => "tags", "type" => "integer_set", "min" => 0, "max" => 5 }
      assert_equal 2 + 2 + 4, mod.value_measure(set_arg, [1, 2])
      string_arg = { "name" => "s", "type" => "string", "min_length" => 0, "max_length" => 8 }
      assert_equal 3, mod.value_measure(string_arg, "abc")
      array_arg = { "name" => "items", "type" => "array", "min_items" => 0, "max_items" => 3,
                    "items" => { "name" => "item", "type" => "integer", "min" => 0, "max" => 5 } }
      assert_equal 2 + 2 + 4, mod.value_measure(array_arg, [1, 2])
      object_arg = {
        "name" => "payload", "type" => "object",
        "properties" => [
          { "name" => "ids", "type" => "array", "min_items" => 0, "max_items" => 2,
            "items" => { "name" => "id", "type" => "integer", "min" => 0, "max" => 5 } },
          { "name" => "label", "type" => "string", "min_length" => 0, "max_length" => 5 },
          { "name" => "note", "type" => "string", "min_length" => 0, "max_length" => 5,
            "required" => false }
        ]
      }
      assert_equal 1 + 2 + 3, mod.value_measure(object_arg, { ids: [1], label: "abc" })
      assert_equal 0, mod.value_measure(object_arg, { ids: [], label: "" })
      # Check the generated Ruby results against the actual Lean definitions.
      # The finite trace stops at zero and then stays there.
      probe = File.join(directory, "MeasureProbe.lean")
      source = File.read(File.join(ROOT, "Rails/PbtShrinkTermination.lean"))
      source << <<~LEAN

        open RailsFormal.PbtShrink
        example : 4 <= (fun i : Nat => 4 - i) 0 :=
          accepted_steps_bounded (fun i => 4 - i) 4 (by intro i h; omega)
        example (n : Nat) : (fun i => if i = 0 then none else some (i - 1))
            (runFuel n (fun i => if i = 0 then none else some (i - 1)) n) = none := by
          refine runFuel_terminal (fun i => if i = 0 then none else some (i - 1)) ?_ n n (Nat.le_refl _)
          intro i next h
          cases i <;> simp_all <;> omega
      LEAN
      values = [-(2**100), *(-16..16), 2**100]
      checks = values.map { |v| [".int (#{v})", mod.integer_measure(v)] }
      checks.concat([
        [".bool true", mod.value_measure(bool_arg, true)],
        [".bool false", mod.value_measure(bool_arg, false)],
        [".enum 2", mod.value_measure(enum_arg, "c")],
        [".string 3", mod.value_measure(string_arg, "abc")],
        [".set 2 (intMeasure 1 + intMeasure 2)", mod.value_measure(set_arg, [1, 2])],
        [".array 2 (intMeasure 1 + intMeasure 2)", mod.value_measure(array_arg, [1, 2])],
        [".object (measure (.array 1 (intMeasure 1)) + measure (.string 3))",
         mod.value_measure(object_arg, { ids: [1], label: "abc" })]
      ])
      checks.each { |term, result| source << "example : measure (#{term}) = #{result} := by decide\n" }
      File.write(probe, source)
      out, err, status = run_command_with_timeout(["lake", "env", "lean", probe], ROOT, 300)
      assert status&.success?, "Lean rejected the generated Ruby measure results\n#{out}\n#{err}"
      assert_equal true, mod.strictly_smaller?({ n: 0, flag: false, mode: "a" },
                                              { n: -1, flag: false, mode: "a" })
      assert_equal false, mod.strictly_smaller?({ n: -1, flag: false, mode: "a" },
                                                { n: 0, flag: false, mode: "a" })
      nested_arg = {
        "name" => "rows", "type" => "array", "min_items" => 0, "max_items" => 2,
        "items" => { "name" => "row", "type" => "object",
                     "properties" => [object_arg["properties"][0]] }
      }
      assert_equal 1 + 1 + 2, mod.value_measure(nested_arg, [{ ids: [1] }])
    end
  end

  def run_command_with_timeout(command, directory, seconds)
    Open3.popen3(*command, chdir: directory) do |stdin, stdout, stderr, wait|
      stdin.close
      out = +""
      err = +""
      readers = [Thread.new { out << stdout.read }, Thread.new { err << stderr.read }]
      unless wait.join(seconds)
        Process.kill("KILL", wait.pid)
        readers.each { |reader| reader.join(1) }
        return [out, err, nil]
      end
      readers.each(&:join)
      [out, err, wait.value]
    end
  rescue Errno::ENOENT => error
    [ "", error.message, nil ]
  end
end
