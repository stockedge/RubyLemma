# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"

# Direct real-Ruby regressions for the two RF36.R4 mutations. The raw probe
# executes a temporary source copy; expected values remain in the independent
# fixture and are never derived from the mutated implementation.
class Rf36RegressionTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test", "fixtures", "rf36")
  SOURCE = File.join(FIXTURE, "neutral_policy.rb")
  PROBE = File.join(FIXTURE, "policy_probe.rb")
  EXPECTATION = File.join(FIXTURE, "independent_expectation.json")
  RUBY = RbConfig.ruby

  def observe(target, cases = EXPECTATION)
    stdout, stderr, status = Open3.capture3(
      RUBY, PROBE, target, cases, chdir: ROOT
    )
    assert_predicate status, :success?, "probe failed: #{stderr}"
    JSON.parse(stdout).fetch("value")
  end

  def copy_source(directory, mutation, replacement)
    source = File.read(SOURCE, encoding: "utf-8")
    mutated = source.sub(mutation, replacement)
    refute_equal source, mutated, "mutation did not match the source"
    target = File.join(directory, "neutral_policy.rb")
    File.write(target, mutated, encoding: "utf-8")
    target
  end

  def expected
    JSON.parse(File.read(EXPECTATION, encoding: "utf-8"), symbolize_names: false)
      .fetch("expectation")
  end

  def test_real_condition_inversion_disagrees_with_independent_boundary_cases
    Dir.mktmpdir("rf36-condition-") do |directory|
      target = copy_source(
        directory,
        "requested <= total - used",
        "requested > total - used"
      )
      actual = observe(target).fetch("policy_cases")
      oracle = expected.fetch("policy_cases")

      %w[manager_same_tenant_exact_balance manager_same_tenant_over_balance].each do |case_id|
        refute_equal oracle.fetch(case_id).fetch("expected"), actual.fetch(case_id), case_id
      end
      assert_equal({ "allowed" => false }, actual.fetch("manager_same_tenant_exact_balance"))
      assert_equal({ "allowed" => true }, actual.fetch("manager_same_tenant_over_balance"))
    end
  end

  def test_unmodified_real_ruby_matches_independent_expectations
    actual = observe(SOURCE)
    oracle = expected
    expected_cases = oracle.fetch("policy_cases").transform_values { |row| row.fetch("expected") }

    assert_equal expected_cases, actual.fetch("policy_cases")
    assert_equal oracle.fetch("effects"), actual.fetch("effects")
    assert_equal oracle.fetch("converter").fetch("expected"), actual.fetch("converter")
  end

  def test_changed_expectation_does_not_change_the_observation
    Dir.mktmpdir do |directory|
      path = File.join(directory, "mutant.json")
      document = JSON.parse(File.read(EXPECTATION))
      id = "manager_same_tenant_exact_balance"
      row = document.fetch("expectation").fetch("policy_cases").fetch(id)
      assert_equal true, row.fetch("expected").fetch("allowed")
      row["expected"]["allowed"] = false
      File.write(path, JSON.generate(document))
      observed = observe(SOURCE, path)
      assert_equal observe(SOURCE), observed
      refute_equal row.fetch("expected"), observed.fetch("policy_cases").fetch(id)
    end
  end

  def test_reordered_reads_are_detected_even_when_the_effect_set_is_unchanged
    Dir.mktmpdir do |directory|
      target = copy_source(directory, '["request_read", "employee_read"]', '["employee_read", "request_read"]')
      observed = observe(target).fetch("effects")
      expected.fetch("effects").each do |state, sequence|
        assert_equal sequence.sort, observed.fetch(state).sort
        refute_equal sequence, observed.fetch(state)
      end
    end
  end

  def test_real_converter_argument_swap_disagrees_with_independent_values
    Dir.mktmpdir("rf36-converter-") do |directory|
      target = copy_source(
        directory,
        "{ actor: actor_id, request: request_id }",
        "{ actor: request_id, request: actor_id }"
      )
      actual = observe(target).fetch("converter")
      oracle = expected.fetch("converter").fetch("expected")

      refute_equal oracle, actual
      assert_equal({ "actor" => 7, "request" => 11 }, actual)
      assert_equal({ "actor" => 11, "request" => 7 }, oracle)
    end
  end
end
