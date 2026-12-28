# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/policy_expression_backends"

class Rf36SharedErrorTest < Minitest::Test
  FIXTURE = File.join(__dir__, "fixtures/rf36")
  PE = RailsFormal::PolicyExpression
  BACKENDS = RailsFormal::PolicyExpressionBackends

  def setup
    @cases = JSON.parse(File.read(File.join(FIXTURE, "independent_expectation.json")))
                 .fetch("expectation").fetch("policy_cases")
    @valid = @cases.select { |_, row| row.fetch("expected").key?("allowed") }
    assert_equal 13, @cases.length
    assert_equal 8, @valid.length
  end

  def observe(target, model, mismatches)
    calls = @cases.transform_values { |row| row.fetch("call") }
    out, err, status = Open3.capture3(RbConfig.ruby, File.join(FIXTURE, "rails_probe.rb"), target,
                                     stdin_data: JSON.generate(calls))
    assert status.success?, err
    probe = JSON.parse(out)
    assert_equal Digest::SHA256.file(target).hexdigest, probe.fetch("target_sha256")
    observed = probe.fetch("responses")
    assert_equal calls.keys, observed.keys
    @cases.each do |id, row|
      next if @valid.key?(id)

      assert_equal [422, row.fetch("expected")], observed.fetch(id), id
    end

    environments = @valid.values.map do |row|
      call = row.fetch("call")
      call.except("total", "used").merge("remaining" => call.fetch("total") - call.fetch("used"))
    end
    node = PE.parse(File.read(model).strip)
    decisions = environments.map { |env| PE.evaluate(node, env) }
    rails = @valid.keys.map do |id|
      code, body = observed.fetch(id)
      assert_equal 200, code, id
      body.fetch("allowed")
    end
    expected = @valid.values.map { |row| row.dig("expected", "allowed") }
    smt = BACKENDS.to_smt(node)
    executable = ENV.fetch("Z3_BIN", "z3")
    solver = BACKENDS::Z3.run(smt, environments, expected, executable: executable)
    assert_equal mismatches.empty? ? "consistent" : "disagree", solver.fetch("status"), solver.inspect
    assert_equal environments.length, solver.fetch("executed_rows")
    # Obtain actual ground decisions without handing Z3 the expected answers.
    script = environments.map do |env|
      bindings = env.map { |key, value| "(#{key} #{BACKENDS::Z3.literal(value)})" }.join(" ")
      "(simplify (let (#{bindings}) #{smt}))"
    end.join("\n")
    raw, errors, process = Open3.capture3(executable, "-in", "-smt2", stdin_data: script)
    assert process.success?, errors
    assert_equal decisions.map(&:to_s), raw.lines.map(&:strip)
    assert_equal decisions, solver.fetch("results")
    assert_equal decisions, rails
    assert_equal mismatches, solver.fetch("disagreements").map { |index| @valid.keys.fetch(index) }
    assert_equal mismatches, @valid.keys.select { |id| observed.fetch(id).last != @valid.dig(id, "expected") }
    {
      ruby_sha256: probe.fetch("target_sha256"), policy_sha256: Digest::SHA256.file(model).hexdigest,
      responses: observed, ir: @valid.keys.zip(decisions).to_h,
      smt_script: script, z3_stdout: raw, z3_exit: process.exitstatus, comparison: solver,
      differences: @valid.keys.select { |id| observed.fetch(id).last != @valid.dig(id, "expected") }
    }
  end

  def test_shared_errors_survive_pairwise_agreement_but_fail_independent_controls
    ruby = File.join(FIXTURE, "neutral_policy.rb")
    model = File.join(FIXTURE, "approval.policy")
    runs = [observe(ruby, model, [])]
    mutations = [
      ["requested <=", "requested <", "requested <=", "requested <", "manager_same_tenant_exact_balance"],
      ["return false unless actor_tenant == request_tenant", "", "actor_tenant == request_tenant and ", "",
       "other_tenant_manager_denied"]
    ]
    mutations.each do |from, to, ir_from, ir_to, witness|
      Dir.mktmpdir do |dir|
        paths = [[ruby, from, to], [model, ir_from, ir_to]].map do |path, old, replacement|
          source = File.read(path)
          assert_equal 1, source.scan(old).length
          copy = File.join(dir, File.basename(path))
          File.write(copy, source.sub(old, replacement))
          copy
        end
        runs << observe(*paths, [witness])
      end
    end
    return unless (output = ENV["RF36_SHARED_REPORT"])

    report = { ruby: RUBY_DESCRIPTION, normative_approved: false, controls: @cases, runs: runs,
               expectation_sha256: Digest::SHA256.file(File.join(FIXTURE, "independent_expectation.json")).hexdigest }
    File.open(output, "wbx") { |file| file.write(JSON.pretty_generate(report)) }
  end
end
