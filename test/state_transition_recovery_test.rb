# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require "open3"
require "digest"
require_relative "../lib/rails_formal/app_rule_recovery"

class StateTransitionRecoveryTest < Minitest::Test
  Recovery = RailsFormal::AppRuleRecovery
  CLI = File.expand_path("../tools/spec_workflow.rb", __dir__)

  def observe(dir, framework, body, setup: "@balance = 10", steps: [[2, 8], [2, 6], [1, 5]])
    klass = <<~APP
      class Wallet
        #{setup}
        @unrelated = "private-value"
        def self.debit(n)
          #{body}
        end
      end
    APP
    rspec = framework == "rspec"
    path = File.join(dir, rspec ? "wallet_spec.rb" : "wallet_test.rb")
    lines = steps.map do |arg, expected|
      rspec ? "expect(Wallet.debit(#{arg.inspect})).to eq(#{expected.inspect})" :
        "assert_equal #{expected.inspect}, Wallet.debit(#{arg.inspect})"
    end
    header = rspec ? "RSpec.describe Wallet do\nit('debits') do" :
      "require 'minitest/autorun'\nclass WalletTest < Minitest::Test\ndef test_debits"
    File.write(path, [klass, header, *lines, "end", "end"].join("\n"))
    Recovery.recover_target(dir, path, framework, "Wallet", "debit")
  end

  def test_state_before_each_call_disambiguates_equal_arguments
    Dir.mktmpdir do |dir|
      %w[rspec minitest].each do |framework|
        rule = observe(dir, framework, "@balance -= n")
        assert_equal "candidates_generated", rule["status"], framework
        assert_equal "transition", rule["domain"]
        assert_equal "lean_checked", rule["lean_status"]
        assert_equal ["@balance"], rule["state_fields"]
        rows = rule.fetch("training_examples")
        assert_equal [[10, 2, 8], [8, 2, 6], [6, 1, 5]], rows.map { |r|
          [r.dig("input", 0, "@balance"), r["input"][1], r.dig("output", "return_value")]
        }
        assert_equal [8, 6, 5], rows.map { |r| r.dig("output", "next_state", "@balance") }
        refute_includes rule.to_json, "private-value"
        assert_equal false, rule["normative_approved"]
      end
    end
  end

  def test_transition_table_is_independently_checked_against_every_observed_step
    Dir.mktmpdir do |dir|
      rule = observe(dir, "minitest", "@balance -= n")
      artifact = RailsFormal::TransitionRules.synthesize(rule.fetch("training_examples"), "transition",
        { "class" => "Wallet", "method" => "debit" })

      verified = RailsFormal::TransitionRules.verify_recorded_steps(artifact)
      assert_equal "lean_checked", verified["status"]
      assert_equal 3, verified["checked"]
      assert_empty verified["failures"]

      components = RailsFormal::TransitionRules.verify_component_evaluators(artifact)
      assert_equal "lean_checked", components["status"]
      components.fetch("components").each_value do |component|
        assert_equal "lean_checked", component["status"]
        assert_operator component["probe_count"], :>, 3
        assert_equal 20_260_619, component["seed"]
      end

      balance = artifact.fetch("components").fetch("@balance")
      balance["terms"] = [[], [1], [0]]
      mismatched = RailsFormal::TransitionRules.verify_component_evaluators(artifact)
      assert_equal "unknown", mismatched["status"]
      assert_equal "unknown", mismatched.dig("components", "@balance", "status")

      artifact.fetch("table").first["output"] = Marshal.load(Marshal.dump(artifact.fetch("table").first.fetch("output")))
      artifact.fetch("table").first.fetch("output").fetch("next_state")["@balance"] = -99
      contradicted = RailsFormal::TransitionRules.verify_recorded_steps(artifact)
      assert_equal "unknown", contradicted["status"]
      assert_equal [0], contradicted.fetch("failures").map { |failure| failure.fetch("index") }
    end
  end

  def ask(dir, rule, input, kind = "point_observation")
    report = { "kind" => "ruby_lemma_app_rule_recovery", "status" => "recovered_hypotheses",
               "normative_approved" => false, "cross_file_targets" => [],
               "tests" => [{ "path" => "wallet_spec.rb", "targets" => [rule] }] }
    path = File.join(dir, "saved.json")
    source_root = File.join(dir, "app")
    FileUtils.mkdir_p(source_root)
    source = "# wallet evidence source\n"
    File.binwrite(File.join(source_root, "wallet_spec.rb"), source)
    digest = Digest::SHA256.hexdigest(source)
    report.fetch("tests").first["source_digest"] = digest
    rule["source_digest"] = digest
    File.write(path, JSON.generate(report))
    out, err, status = Open3.capture3(RbConfig.ruby, CLI, "ask", "--app-report", path, "--class", "Wallet",
      "--method", "debit", "--input", JSON.generate(input), "--question-kind", kind,
      "--source-root", source_root, chdir: dir)
    assert status.success?, err
    JSON.parse(out)
  end

  def test_spec_only_trace_uses_state_instead_of_observation_order
    Dir.mktmpdir do |dir|
      rule = observe(dir, "rspec", "@balance -= n")
      File.unlink(File.join(dir, "wallet_spec.rb"))
      assert_equal [0, 1, -1], rule.dig("components", "@balance", "candidates", 0, "coefficients")
      input = { "state" => { "@balance" => 10 }, "calls" => [[2], [2], [1]] }
      answer = ask(dir, rule, input)
      assert_equal "replayed_recorded_transitions", answer["status"]
      assert_equal "lean_checked", answer.dig("trace_proof", "status")
      assert_includes answer.dig("trace_proof", "lean_source"), "theorem recorded_trace"
      flunk answer.inspect unless answer.dig("answer", "returns") == [8, 6, 5]
      assert_equal({ "@balance" => 5 }, answer.dig("answer", "final_state"))
      assert_equal 3, answer.fetch("evidence").uniq.size
      assert_nil ask(dir, rule, input, "business_norm")["answer"]
      missing = ask(dir, rule, input.merge("calls" => [[2], [1]]))
      assert_equal "unobserved_transition", missing["status"]
      assert_equal "lean_checked", missing.dig("trace_proof", "status")
      assert_equal 1, missing["step_index"]
      assert_nil missing["answer"]
      assert_nil ask(dir, rule, input.merge("state" => { "@balance" => 10.0 }))["answer"]
      assert_nil ask(dir, rule, input.merge("calls" => [[2.0]]))["answer"]
      rule["components"]["@balance"]["candidates"][0]["coefficients"][0] = 99
      assert_equal "evidence_stale", ask(dir, rule, input)["status"]
    end
  end

  def test_an_unobserved_state_cannot_be_filled_in_by_the_affine_candidate
    Dir.mktmpdir do |dir|
      rule = observe(dir, "minitest", "@balance -= n", steps: [[2, 8]])
      diff = rule.fetch("distinction")
      assert_equal "distinguishing_input_found", diff["status"]
      refute_equal diff["output_a"], diff["output_b"]
      answer = ask(dir, rule, diff.fetch("distinguishing_input"))
      assert_nil answer["answer"]
      assert_equal "unobserved_transition", answer["status"]
    end
  end

  def test_mixed_state_order_and_false_results_survive_query_and_lean_check
    Dir.mktmpdir do |dir|
      body = "@locked = !@locked; @balance -= n unless @locked; !@locked"
      rule = observe(dir, "rspec", body, setup: "@balance = 10; @locked = false",
                     steps: [[2, false], [2, true], [2, false]])
      assert_equal "lean_checked", rule["lean_status"], rule.inspect
      assert_equal %w[@balance @locked], rule["state_fields"]
      lock_model = rule.dig("components", "@locked")
      assert_equal "predicate", lock_model&.fetch("domain")
      return_model = rule.dig("components", "return_value")
      [true, false].each do |locked|
        args = [99, locked, 17]
        assert_equal !locked, RailsFormal::PredicateRules.evaluate(lock_model["candidates"].first["tree"], args)
        assert_equal locked, RailsFormal::PredicateRules.evaluate(return_model["candidates"].first["tree"], args)
      end
      state = { "@locked" => false, "@balance" => 10 }
      point = ask(dir, rule, [state, 2])
      assert_equal false, point["answer"]
      assert_equal({ "@locked" => true, "@balance" => 10 }, point["next_state"])
      trace = ask(dir, rule, { "state" => state, "calls" => [[2], [2], [2]] })
      assert_equal [false, true, false], trace.dig("answer", "returns")
      assert_equal({ "@locked" => true, "@balance" => 8 }, trace.dig("answer", "final_state"))
      assert_equal "lean_checked", trace.dig("trace_proof", "status")
    end
  end

  def test_predicate_component_has_universal_lean_ast_semantics_for_string_conditions
    Dir.mktmpdir do |dir|
      rule = observe(dir, "minitest", '@locked = n == "secure"; @locked', setup: "@locked = false",
                     steps: [["secure", true], ["open", false]])

      assert_equal "lean_checked", rule["lean_status"], rule.inspect
      verification = rule.fetch("component_evaluator_verification")
      assert_equal "lean_checked", verification["status"]
      ["@locked", "return_value"].each do |name|
        component = verification.dig("components", name)
        assert_equal "lean_checked", component["status"]
        assert_match(/all typed inputs.*decision-tree evaluator/, component["semantic_claim"])
      end
      predicate = rule.dig("components", "@locked")
      assert_equal %w[boolean string], predicate.fetch("argument_types")
      string_candidate = predicate.fetch("candidates").find { |candidate| candidate.fetch("postcondition_expr").include?("secure") }
      refute_nil string_candidate
      assert_equal false, RailsFormal::PredicateRules.evaluate(string_candidate.fetch("tree"), [true, "other"])
    end
  end

  def test_predicate_ast_semantics_proves_integer_argument_comparison
    examples = [[1, 2, true], [2, 1, false], [3, 4, true], [5, 1, false]].map.with_index do |(left, right, output), index|
      { "input" => [left, right], "output" => output, "polarity" => "to", "evidence_id" => "cmp-#{index}" }
    end
    model = RailsFormal::PredicateRules.synthesize(examples, "predicate", { "class" => "Pair", "method" => "ordered?" })

    assert_equal "candidates_generated", model["status"]
    assert model.fetch("candidates").any? { |candidate| JSON.generate(candidate.fetch("tree")).include?("argument") }
    evaluators = RailsFormal::PredicateRules.evaluators(model)
    inputs = examples.map { |row| row.fetch("input") } + [[0, 1], [1, 0], [100, -100]]
    proof = RailsFormal::TransitionRules.component_probe_proof(RailsFormal::PredicateRules, model, evaluators, inputs)

    assert_equal "lean_checked", proof["status"], proof["diagnostic"]
  end

  def test_unsupported_fields_do_not_fall_back_to_a_stateless_success
    Dir.mktmpdir do |dir|
      rule = observe(dir, "rspec", "@code.size + n", setup: '@code = "hidden"', steps: [[2, 8]])
      assert_equal "unsupported_input", rule["status"]
      refute_includes rule.to_json, "hidden"
      refute_equal "lean_checked", rule["lean_status"]
    end
  end

  def test_a_mutated_final_state_fails_the_lean_trace_proof
    Dir.mktmpdir do |dir|
      rule = observe(dir, "minitest", "@balance -= n")
      family = RailsFormal::TransitionRules
      artifact = family.synthesize(rule["training_examples"], "transition", { "class" => "Wallet", "method" => "debit" })
      proof = family.trace_proof(artifact, { "@balance" => 10 }, [[2], [2]], [[8, 6], { "@balance" => 7 }])
      assert_equal "unknown", proof["status"]
      refute_equal 0, proof["exit_code"]
    end
  end

  def test_rails_recovery_composes_steps_from_separate_frameworks_after_removing_the_app
    Dir.mktmpdir do |dir|
      root = File.join(dir, "app_root")
      %w[config db test spec].each { |name| FileUtils.mkdir_p(File.join(root, name)) }
      %w[Gemfile Gemfile.lock].each { |name| FileUtils.cp(File.expand_path("../rails_example/#{name}", __dir__), root) }
      File.write(File.join(root, "config/environment.rb"), <<~APP)
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Account < ActiveRecord::Base
          validates :code, uniqueness: true
        end
      APP
      File.write(File.join(root, "db/schema.rb"), <<~SCHEMA)
        ActiveRecord::Schema.define { create_table(:accounts) { |t| t.string :code, null: false } }
      SCHEMA
      File.write(File.join(root, "wallet.rb"), <<~APP)
        class Wallet
          def self.reset(n) = @balance = n
          def self.debit(n) = @balance -= n
        end
      APP
      File.write(File.join(root, "spec/wallet_spec.rb"), <<~SPEC)
        require_relative "../wallet"
        RSpec.describe Wallet do
          it "debits two payments" do
            Wallet.reset(10)
            expect(Wallet.debit(2)).to eq(8)
            expect(Wallet.debit(2)).to eq(6)
          end
        end
      SPEC
      File.write(File.join(root, "test/wallet_test.rb"), <<~TEST)
        require "minitest/autorun"
        require_relative "../wallet"
        class WalletTest < Minitest::Test
          def test_debit
            Wallet.reset(6)
            assert_equal 5, Wallet.debit(1)
          end
        end
      TEST
      cli = File.expand_path("../tools/recover_app_rules.rb", __dir__)
      out, err, status = Open3.capture3(RbConfig.ruby, cli, "--allow-execution", "--root", root)
      assert status.success?, err
      report = JSON.parse(out)
      assert_equal "matched_on_probes", report.dig("model_replay", "status")
      joint = report.fetch("cross_file_targets").fetch(0)
      assert_equal "transition", joint["domain"]
      assert_equal [0, 1, -1], joint.dig("components", "@balance", "candidates", 0, "coefficients")
      assert_equal "lean_checked", joint["lean_status"]
      path = File.join(dir, "saved.json")
      File.write(path, out)
      input = { "state" => { "@balance" => 10 }, "calls" => [[2], [2], [1]] }
      out, err, status = Open3.capture3(RbConfig.ruby, CLI, "ask", "--app-report", path, "--class", "Wallet",
        "--method", "debit", "--input", JSON.generate(input), "--question-kind", "point_observation",
        "--source-root", root, chdir: dir)
      assert status.success?, err
      answer = JSON.parse(out)
      flunk answer.inspect unless answer.dig("answer", "returns") == [8, 6, 5]
      assert_equal "lean_checked", answer.dig("trace_proof", "status")
      assert_equal false, answer["normative_approved"]
      assert_equal false, answer["impl_correspondence_verified"]
    end
  end

  def test_unobserved_external_changes_are_not_explained_by_iteration_number
    Dir.mktmpdir do |dir|
      rule = observe(dir, "rspec", "$remaining -= n", setup: "$remaining = 10")
      assert_equal "contradictory_expectations", rule["status"]
      refute_equal "lean_checked", rule["lean_status"]
    end
  end

  def test_same_prestate_with_different_effects_is_a_conflict_even_when_results_agree
    Dir.mktmpdir do |dir|
      first = observe(dir, "rspec", "@balance -= n; true", steps: [[2, true]])
      second = observe(dir, "minitest", "@balance -= 2*n; true", steps: [[2, true]])
      tests = [first, second].map.with_index do |rule, i|
        path = File.join(dir, i.zero? ? "wallet_spec.rb" : "wallet_test.rb")
        digest = Digest::SHA256.file(path).hexdigest
        { "path" => "file#{i}", "source_digest" => digest,
          "targets" => [rule.merge("source_digest" => digest)] }
      end
      joint = Recovery.cross_file_targets(tests).fetch(0)
      assert_equal "contradictory_expectations", joint["status"]
      assert_equal [6, 8], joint["contradiction_subset"].map { |r| r.dig("output", "next_state", "@balance") }.sort
    end
  end
end
