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
    observe_capture(target, model, mismatches, calls, out, err, status)
  end

  def observe_capture(target, model, mismatches, calls, out, err, status)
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
      ["requested <=", "requested <", "requested <=", "requested <", %w[manager_same_tenant_exact_balance]],
      ["return false unless actor_tenant == request_tenant", "", "actor_tenant == request_tenant and ", "",
       %w[other_tenant_manager_denied]],
      ['return false unless role == "manager"', "", 'role == "manager" and ', "",
       %w[member_same_tenant_denied unknown_role_denied]],
      ["return false if actor_id == requester_id", "", "actor_id != requester_id and ", "",
       %w[self_approval_denied]]
    ]
    Dir.mktmpdir do |parent|
      prepared = mutations.each_with_index.map do |(from, to, ir_from, ir_to, witnesses), index|
        dir = File.join(parent, index.to_s)
        Dir.mkdir(dir)
        paths = [[ruby, from, to], [model, ir_from, ir_to]].map do |path, old, replacement|
          source = File.read(path)
          assert_equal 1, source.scan(old).length
          copy = File.join(dir, File.basename(path))
          File.binwrite(copy, source.sub(old, replacement))
          copy
        end
        [*paths, witnesses, @cases.transform_values { |row| row.fetch("call") }]
      end

      batches = prepared.each_slice(2).to_a
      workers = batches.map do |batch|
        Thread.new(batch) do |items|
          items.map do |target, _policy, _witnesses, calls|
            Open3.capture3(RbConfig.ruby, File.join(FIXTURE, "rails_probe.rb"), target,
                           stdin_data: JSON.generate(calls))
          end
        end
      end

      captures = []
      failures = []
      workers.each do |worker|
        begin
          captures.concat(worker.value)
        rescue StandardError => error
          failures << error
        end
      end
      raise failures.first unless failures.empty?

      prepared.zip(captures).each do |(target, policy, witnesses, calls), (out, err, status)|
        runs << observe_capture(target, policy, witnesses, calls, out, err, status)
      end
    end
    return unless (output = ENV["RF36_SHARED_REPORT"])

    report = { ruby: RUBY_DESCRIPTION, normative_approved: false, controls: @cases, runs: runs,
               expectation_sha256: Digest::SHA256.file(File.join(FIXTURE, "independent_expectation.json")).hexdigest }
    File.open(output, "wbx") { |file| file.write(JSON.pretty_generate(report)) }
  end
end
