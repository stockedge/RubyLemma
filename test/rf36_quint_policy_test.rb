# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "open3"
require "json"
require "digest"
require_relative "../tools/rails_formal"
require_relative "fixtures/rf36/neutral_policy"

class Rf36QuintPolicyTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(__dir__, "fixtures/rf36")
  MODEL = File.join(FIXTURE, "leave_policy.qnt")

  def setup
    @rows = JSON.parse(File.read(File.join(FIXTURE, "independent_expectation.json")))
                .fetch("expectation").fetch("policy_cases")
    assert_equal 13, @rows.size
  end

  # Pass only arguments into the model. The independent answers stay in Ruby.
  def call_source(input)
    labels = %w[role actor_tenant request_tenant].map do |key|
      value = input.fetch(key)
      raise "invalid policy label" unless value.match?(/\A[a-zA-Z0-9_-]+\z/)

      value.inspect
    end
    numbers = %w[actor_id requester_id total used requested].map { |key| input.fetch(key) }
    valid = numbers.all?(Integer)
    "decideLeave(#{(labels + [valid] + numbers.map { |n| n.is_a?(Integer) ? n : 0 }).join(', ')})"
  end

  def run_model(source, rows = @rows)
    calls = rows.values.map { |row| call_source(row.fetch("call")) }
    assert_equal 1, source.scan("/* inputs */").size
    Dir.mktmpdir("rf36-controls") do |dir|
      model = File.join(dir, "leave_policy.qnt")
      File.write(model, source.sub("/* inputs */", calls.join(",\n")))
      quint = ENV.fetch("QUINT_BIN", File.join(ROOT, "tools/quint/node_modules/.bin/quint"))
      out, err, code = RailsFormalCLI.capture(
        [quint, "run", model, "--backend=typescript", "--seed=36", "--max-samples=1",
         "--max-steps=1", "--out-itf", File.join(dir, "controls-{seq}.itf.json")],
        chdir: ROOT, timeout: 30
      )
      assert_equal 0, code, "#{out}\n#{err}"
      traces = Dir.children(dir).grep(/\Acontrols-\d+\.itf\.json\z/)
      assert_equal 1, traces.length
      trace = JSON.parse(File.read(File.join(dir, traces.first)))
      results = trace.fetch("states").fetch(0).fetch("outcomes")
      assert_equal rows.size, results.size
      rows.keys.zip(results).to_h
    end
  end

  def evaluate_calls(source, rows)
    Dir.mktmpdir("rf36-evaluator") do |dir|
      model = File.join(dir, "leave_policy.qnt")
      assert_equal 1, source.scan("/* inputs */").size
      File.write(model, source.sub("/* inputs */", ""))
      inputs = File.join(dir, "inputs.json")
      File.write(inputs, JSON.generate(rows.values.map { |row| call_source(row.fetch("call")) }))
      evaluator = File.join(ROOT, "tools/rf36_quint_evaluator.cjs")
      quint = ENV.fetch("QUINT_BIN", File.join(ROOT, "tools/quint/node_modules/.bin/quint"))
      out, err, code = RailsFormalCLI.capture(
        ["node", evaluator, quint, model, inputs], chdir: ROOT, timeout: 30
      )
      assert_equal 0, code, "#{out}\n#{err}"
      outcomes = JSON.parse(out)
      assert_equal rows.size, outcomes.size
      rows.keys.zip(outcomes).to_h
    end
  end

  def generated_calls(dir)
    target = File.join(dir, "observed.rb")
    trace = File.join(dir, "calls.jsonl")
    File.write(target, File.read(File.join(FIXTURE, "neutral_policy.rb")) + <<~'RUBY')

      module CapturePolicyCalls
        def approve?(**args)
          result = super
          File.open(ENV.fetch("RF36_TRACE"), "a") do |file|
            file.puts JSON.generate("call" => args, "result" => result)
          end
          result
        end
      end
      Rf36NeutralPolicy.singleton_class.prepend(CapturePolicyCalls)
    RUBY
    out, err, status = Open3.capture3({ "RF36_TRACE" => trace }, RbConfig.ruby,
                                      File.join(FIXTURE, "run_pbt.rb"), target)
    assert status.success?, "#{out}\n#{err}"
    report = JSON.parse(out)
    assert_equal "passed", report.fetch("status")
    assert_equal 36, report.fetch("seed")
    assert_equal 4096, report.fetch("attempted")
    assert_empty report.fetch("failures")
    rows = File.readlines(trace).map { |line| JSON.parse(line) }
    assert_equal report.fetch("tested"), rows.size
    assert_equal report.fetch("attempted"), rows.size + report.fetch("discarded")
    assert_operator rows.size, :>=, 1800
    [rows, report]
  end

  def rspec_decisions(rows)
    inputs = JSON.generate(rows.map { |row| row.fetch("call") })
    argv = [RbConfig.ruby, "run_rspec.rb"]
    out, err, status = Open3.capture3({ "SPEC_OPTS" => nil }, *argv, chdir: FIXTURE, stdin_data: inputs)
    assert status.success?, "#{out}\n#{err}"
    summary = JSON.parse(out, allow_duplicate_key: false)
    assert_equal true, summary.fetch("execution_complete")
    decisions = summary.delete("decisions")
    assert_equal Digest::SHA256.hexdigest(inputs), summary.fetch("input_sha256")
    assert_equal Digest::SHA256.file(File.join(FIXTURE, "neutral_policy.rb")).hexdigest, summary.fetch("target_sha256")
    assert_equal rows.length, summary.fetch("example_count")
    assert_equal rows.length, decisions.length
    assert_equal 0, summary.fetch("failure_count")
    assert_equal 0, summary.fetch("pending_count")
    assert_empty summary.fetch("failed_indices")
    [decisions, summary.merge("argv" => argv, "exit" => status.exitstatus)]
  end

  def lean_decisions(dir, rows)
    script = File.join(dir, "Replay.lean")
    inputs = File.join(dir, "inputs.tsv")
    fields = %w[role actor_tenant request_tenant actor_id requester_id total used requested]
    File.open(inputs, "wb") do |file|
      rows.each { |row| file.puts row.fetch("call").fetch_values(*fields).join("\t") }
    end
    File.write(script, File.read(File.join(FIXTURE, "NeutralPolicy.lean")) + <<~'LEAN')

      def main (args : List String) : IO Unit := do
        let [path] := args | throw (IO.userError "expected input path")
        for line in ← IO.FS.lines path do
          let [role, x, y, a, r, t, u, q] := line.splitOn "\t"
            | throw (IO.userError "invalid policy input")
          let decision := Rf36NeutralPolicy.decideLeave role x y a.toInt? r.toInt? t.toInt?
            u.toInt? q.toInt?
          IO.println (match decision with
            | some true => "allow"
            | some false => "deny"
            | none => "invalid")
    LEAN
    out, err, status = Open3.capture3(ENV.fetch("LEAN_BIN", "lean"), "--run", script, inputs)
    assert status.success?, "#{out}\n#{err}"
    decisions = out.lines(chomp: true).reject { |line| line.start_with?("'Rf36NeutralPolicy.") }
    assert_equal rows.size, decisions.size
    decisions
  end

  def test_generated_policy_calls_match_quint_and_lean_in_execution_order
    Dir.mktmpdir("rf36-generated") do |dir|
      rows, report = generated_calls(dir)
      rspec, examples = rspec_decisions(rows)
      lean = lean_decisions(dir, rows)
      source = File.read(MODEL)
      calls = rows.map { |row| call_source(row.fetch("call")) }
      assert_equal 2213, calls.size
      quint_dir = File.join(dir, "quint")
      Dir.mkdir(quint_dir)
      quint_model = File.join(quint_dir, "leave_policy.qnt")
      assert_equal 1, source.scan("/* inputs */").size
      File.write(quint_model, source.sub("/* inputs */", ""))
      quint_inputs = File.join(quint_dir, "inputs.json")
      File.write(quint_inputs, JSON.generate(calls))
      evaluator = File.join(ROOT, "tools/rf36_quint_evaluator.cjs")
      quint_bin = ENV.fetch("QUINT_BIN", File.join(ROOT, "tools/quint/node_modules/.bin/quint"))
      out, err, code = RailsFormalCLI.capture(
        ["node", evaluator, quint_bin, quint_model, quint_inputs], chdir: ROOT, timeout: 30
      )
      assert_equal 0, code, "#{out}\n#{err}"
      quint = JSON.parse(out)
      assert_equal rows.size, quint.size
      if (path = ENV["RF36_OBSERVATIONS"])
        observations = rows.each_with_index.map do |row, i|
          row.merge("index" => i, "rspec" => rspec.fetch(i), "lean" => lean.fetch(i), "quint" => quint.fetch(i))
        end
        File.open(path, "wx") do |file|
          file.puts JSON.generate("pbt" => report, "rspec" => examples, "observations" => observations)
        end
      end
      rows.each_with_index do |row, i|
        decision = { true => "allow", false => "deny" }.fetch(row.fetch("result"))
        assert_equal row.fetch("result"), rspec.fetch(i), "RSpec case #{i}: #{row.fetch('call')}"
        assert_equal decision, lean.fetch(i), "Lean case #{i}: #{row.fetch('call')}"
        assert_equal decision, quint.fetch(i), "Quint case #{i}: #{row.fetch('call')}"
      end
    end
  end

  def test_each_quint_observation_matches_the_independent_control_and_ruby
    results = run_model(File.read(MODEL))
    @rows.each do |id, row|
      expected = row.fetch("expected")
      observed = begin
        { "allowed" => Rf36NeutralPolicy.approve?(**row.fetch("call").transform_keys(&:to_sym)) }
      rescue ArgumentError
        { "error_class" => "ArgumentError" }
      end
      assert_equal expected, observed, id
      assert_equal expected, { "allow" => { "allowed" => true }, "deny" => { "allowed" => false },
                               "invalid" => { "error_class" => "ArgumentError" } }.fetch(results.fetch(id)), id
    end
  end

  def test_strict_quint_balance_mutation_changes_only_the_exact_boundary
    source = File.read(MODEL)
    assert_equal 1, source.scan("used + requested <= total").size
    original = run_model(source)
    original_evaluator = evaluate_calls(source, @rows)
    mutant_source = source.sub("used + requested <= total", "used + requested < total")
    mutant = run_model(mutant_source)
    mutant_evaluator = evaluate_calls(mutant_source, @rows)
    assert_equal original, original_evaluator
    assert_equal mutant, mutant_evaluator
    changed = original.keys.select { |id| original.fetch(id) != mutant.fetch(id) }
    evaluator_changed = original_evaluator.keys.select do |id|
      original_evaluator.fetch(id) != mutant_evaluator.fetch(id)
    end
    assert_equal ["manager_same_tenant_exact_balance"], changed
    assert_equal changed, evaluator_changed
    assert_equal "allow", original.fetch(changed.first)
    assert_equal "deny", mutant.fetch(changed.first)
  end
end
