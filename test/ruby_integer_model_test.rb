# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "open3"
require "json"
require "digest"

class RubyIntegerModelTest < Minitest::Test
  CLI = File.expand_path("../tools/spec_workflow.rb", __dir__)

  def setup
    @dir = Dir.mktmpdir
    @state = File.join(@dir, "state.json")
    @path = File.join(@dir, "cost.rb")
    rows = [{ input: [0], output: -3 }, { input: [3], operator: ">", output: 7 },
            { input: [3], operator: "<=", output: 11 }]
    cli("generalize", "--domain", "affine_bounds", "--training-examples", rows.to_json)
  end

  def teardown
    FileUtils.remove_entry(@dir)
  end

  def cli(*args)
    out, err, status = Open3.capture3(RbConfig.ruby, CLI, *args, "--state", @state)
    assert status.success?, err
    JSON.parse(out)
  end

  def replay(source)
    File.write(@path, source)
    cli("correspond", "--impl-file", @path, "--impl-class", "Cost", "--impl-method", "compute", "--trials", "10")
  end

  def test_universal_model_proof_for_equivalent_branches_and_local_bindings
    report = replay(<<~APP)
      class Cost
        def self.compute(units)
          twice = units + units
          if 2 * units < -81
            twice * 2 - 3
          else
            units * 4 + (-3)
          end
        end
      end
    APP
    assert_equal "matched_on_probes", report["status"]
    proof = report.fetch("implementation_model")
    assert_equal "lean_model_proved", proof["status"], proof.inspect
    assert_equal Digest::SHA256.file(@path).hexdigest, proof["source_sha256"]
    assert_equal report["candidate_id"], proof["candidate_id"]
    assert_equal false, report["impl_correspondence_verified"]
    assert_includes proof["tcb_unproved_stages"], "Prism extraction"
    assert_includes proof["lean_source"], "theorem implementation_agrees"
    assert_equal 0, proof["exit_code"]
    refute_includes proof["diagnostic"], "sorryAx"
    out, status = Open3.capture2e("lean", "--stdin", stdin_data: proof["lean_source"].sub(" * (2)", " * (3)"))
    refute status.success?, out
  end

  def test_hidden_branch_generates_real_counterexample
    doc = replay("class Cost; def self.compute(n) = 4*n - 3 + (7*n + 2 == 7000023 ? 1 : 0); end")
    assert_equal "counterexample", doc["status"]
    assert_equal [1_000_003], doc.dig("counterexample", "input")
    assert_equal 4_000_010, doc.dig("counterexample", "observed")
    refute_equal "lean_model_proved", doc.dig("implementation_model", "status")
  end

  def test_matching_probes_cannot_certify_dynamic_dispatch_or_redefinitions
    [
      "class Cost; def self.compute(n) = n.public_send(:*, 4) - 3; end",
      "class Cost; def self.compute(n) = n*4 - 3; end; class Cost; def self.compute(n) = n*4 - 3; end",
      "class Cost; def self.compute(n); @calls = 1; 4*n - 3; end; end"
    ].each do |source|
      doc = replay(source)
      assert_equal "matched_on_probes", doc["status"]
      assert_equal "unsupported", doc.dig("implementation_model", "status")
      assert_equal false, doc["impl_correspondence_verified"]
    end
  end

  def test_two_variable_boundary_that_neither_axis_can_reach
    rows = [[0, 0], [0, 1], [1, 0]].map { |x, y| { input: [x, y], output: x + y } }
    cli("generalize", "--domain", "affine", "--training-examples", rows.to_json)
    doc = replay("class Cost; def self.compute(x,y) = x + y + (6*x + 10*y == 1000004 ? 1 : 0); end")
    assert_equal "counterexample", doc["status"]
    x, y = doc.fetch("counterexample").fetch("input")
    assert_equal 1_000_004, 6*x + 10*y
    assert_equal x + y + 1, doc.dig("counterexample", "observed")
  end

  def test_positive_divisor_rounding_is_checked_against_lean_for_negative_inputs
    doc = replay("class Cost; def self.compute(n) = (n / 3) * 12 + 4 * (n % 3) - 3; end")
    assert_equal "matched_on_probes", doc["status"]
    proof = doc.fetch("implementation_model")
    assert_equal "lean_model_proved", proof["status"], proof["diagnostic"]
    assert_empty proof.fetch("unapproved_axioms")
    assert_equal doc["checked_inputs"], proof["checked_runtime_outputs"]
    bad = replay("class Cost; def self.compute(n) = (n / -1) * -4 - 3; end")
    assert_equal "unsupported", bad.dig("implementation_model", "status")
  end

  def test_quadratic_branch_probes_include_integer_roots
    doc = replay("class Cost; def self.compute(n) = 4*n - 3 + (n*n == 1000006000009 ? 1 : 0); end")
    assert_equal "counterexample", doc["status"]
    assert_equal 1_000_003, doc.dig("counterexample", "input").first.abs
    assert_includes doc.dig("implementation_model", "boundary_inputs"), [1_000_003]
    assert_includes doc.dig("implementation_model", "boundary_inputs"), [-1_000_003]
  end

  def test_nonlinear_exception_outside_probes_cannot_be_certified
    doc = replay("class Cost; def self.compute(n) = 4*n - 3 + (n*n*n == 1000009000027000027 ? 1 : 0); end")
    assert_equal "matched_on_probes", doc["status"]
    assert_equal "unknown", doc.dig("implementation_model", "status")
    refute_equal 0, doc.dig("implementation_model", "exit_code")
    assert_equal false, doc["impl_correspondence_verified"]
    value, status = Open3.capture2e(RbConfig.ruby, "-r", @path, "-e", "puts Cost.compute(1000003)")
    assert status.success?, value
    assert_equal 4_000_010, Integer(value)
  end

  def test_two_argument_polynomial_model
    examples = [0, 1, 2].product([0, 1, 2]).map { |x, y| { input: [x, y], output: x*y + x - y } }
    cli("generalize", "--domain", "polynomial", "--training-examples", examples.to_json)
    doc = replay("class Cost; def self.compute(a,b) = (a - 1) * b + a; end")
    assert_equal "matched_on_probes", doc["status"]
    assert_equal "lean_model_proved", doc.dig("implementation_model", "status"), doc.dig("implementation_model", "diagnostic")
    assert_equal doc["checked_inputs"], doc.dig("implementation_model", "checked_runtime_outputs")
  end
end
