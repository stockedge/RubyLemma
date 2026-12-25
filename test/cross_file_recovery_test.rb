# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/app_rule_recovery"

class CrossFileRecoveryTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def test_each_execution_supplies_its_own_value_across_frameworks
    Dir.mktmpdir do |dir|
      implementation = "class Fees; def self.charge(n) = 3 * n + 2; end"
      rspec = File.join(dir, "fees_spec.rb")
      File.write(rspec, <<~SPEC)
        #{implementation}
        RSpec.describe Fees do
          it "charges by quantity" do
            [[0, 2], [1, 5], [2, 8]].each do |n, expected|
              expect(Fees.charge(n)).to eq(expected)
            end
          end
        end
      SPEC
      minitest = File.join(dir, "fees_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        #{implementation}
        class FeesTest < Minitest::Test
          def test_prices
            [[0, 2], [1, 5], [2, 8]].each do |n, expected|
              assert_equal expected, Fees.charge(n)
            end
          end
        end
      TEST
      [[rspec, "rspec"], [minitest, "minitest"]].each do |path, framework|
        result = RailsFormal::AppRuleRecovery.recover_target(dir, path, framework, "Fees", "charge")
        rows = result.fetch("training_examples")
        assert_equal [[[0], 2], [[1], 5], [[2], 8]], rows.map { |r| r.values_at("input", "output") }, framework
        assert_equal 3, rows.map { |r| r["evidence_id"] }.uniq.size
        assert_equal "lean_checked", result["lean_status"]
      end
    end
  end

  def test_truthy_and_negated_checks_do_not_specify_exact_outputs
    Dir.mktmpdir do |dir|
      path = File.join(dir, "fees_test.rb")
      File.write(path, <<~TEST)
        require "minitest/autorun"
        class Fees
          def self.charge(n) = n + 2
        end
        class FeesTest < Minitest::Test
          def test_partial_information
            assert Fees.charge(0)
            refute_nil Fees.charge(1)
            refute_equal 17, Fees.charge(2)
            refute_operator Fees.charge(3), :<, 4
          end
        end
      TEST
      result = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "Fees", "charge")
      assert_equal "bounds", result["domain"]
      assert_equal [[[2], "!=", 17], [[3], ">=", 4]],
        result.fetch("training_examples").map { |row| row.values_at("input", "operator", "output") }
      excluded = result.fetch("excluded_training_examples")
      assert_equal [[[1], true]], excluded.map { |row| row.values_at("input", "output") }
      assert_equal "not_an_integer_comparison_observation", excluded.first.fetch("exclusion_reason")
      assert_equal Digest::SHA256.hexdigest(JSON.generate(excluded)), result.fetch("excluded_training_examples_sha256")
      assert_equal "lean_checked", result["lean_status"]
      assert_equal %w[constraint_0 constraint_1 bound_0_0 bound_0_1 bound_1_0 bound_1_1 candidates_differ],
        result.dig("lean_check", "theorem_names")
      FileUtils.mkdir_p(File.join(dir, "test"))
      source = File.read(path)
      File.binwrite(File.join(dir, "test/fees_test.rb"), source)
      digest = Digest::SHA256.hexdigest(source)
      report = { "kind" => "ruby_lemma_app_rule_recovery", "status" => "recovered_hypotheses",
                 "normative_approved" => false, "tests" => [{ "path" => "test/fees_test.rb",
                   "source_digest" => digest, "targets" => [result.merge("source_digest" => digest)] }],
                 "cross_file_targets" => [] }
      point = ask_report(report, 1, klass: "Fees", method: "charge", source_root: dir)
      assert_equal "unsupported", point.fetch("status")
      assert_nil point.fetch("answer")
      tampered = JSON.parse(JSON.generate(report))
      tampered.dig("tests", 0, "targets", 0, "excluded_training_examples", 0)["output"] = false
      tampered_response = ask_report(tampered, 1, klass: "Fees", method: "charge", source_root: dir)
      assert_equal "evidence_stale", tampered_response.fetch("status"), tampered_response.inspect
      joint_excluded = RailsFormal::AppRuleRecovery.joint_excluded_rows(
        [["spec/fees_spec.rb", result], ["test/fees_test.rb", result]]
      )
      assert_equal 2, joint_excluded.length
      assert_equal %w[spec/fees_spec.rb test/fees_test.rb], joint_excluded.map { |row| row.fetch("source_path") }.sort
      assert_equal 2, joint_excluded.map { |row| row.fetch("evidence_id") }.uniq.length
    end
  end

  def test_negated_table_rows_keep_each_exclusion_and_actual_output
    Dir.mktmpdir do |dir|
      path = File.join(dir, "fees_spec.rb")
      File.write(path, <<~SPEC)
        class Fees
          def self.charge(n) = n + 2
        end
        RSpec.describe Fees do
          it "excludes the wrong fees" do
            [[0, 7], [1, 11]].each do |n, wrong|
              expect(Fees.charge(n)).not_to eq(wrong)
            end
            expect(Fees.charge(2)).not_to eq(false)
          end
        end
      SPEC
      result = RailsFormal::AppRuleRecovery.recover_target(dir, path, "rspec", "Fees", "charge")
      assert_equal [[[0], "!=", 7, 2], [[1], "!=", 11, 3]],
        result.fetch("training_examples").map { |r| r.values_at("input", "operator", "output", "observed") }
      assert_equal "lean_checked", result["lean_status"]
    end
  end

  def application(second_price)
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(ROOT, "rails_example", file), dir) }
      %w[config db spec test].each { |folder| FileUtils.mkdir_p(File.join(dir, folder)) }
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Product < ActiveRecord::Base
          validates :code, uniqueness: true
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define { create_table(:products) { |t| t.string :code, null: false } }
      SCHEMA
      File.write(File.join(dir, "spec/price_spec.rb"), <<~'SPEC')
        class Price
          def self.cents(n) = n * 4 - 3
        end
        RSpec.describe Price do
          it "prices small orders" do
            expect(Price.cents(0)).to eq(-3)
            expect(Price.cents(1)).to eq(1)
          end
        end
      SPEC
      File.write(File.join(dir, "test/price_test.rb"), <<~TEST)
        require "minitest/autorun"
        class Price
          def self.cents(n) = n == 1 ? #{second_price} : n * 4 - 3
        end
        class PriceTest < Minitest::Test
          def test_pricing
            assert_equal #{second_price}, Price.cents(1)
            assert_equal 9, Price.cents(3)
          end
        end
      TEST
      out, err, status = Open3.capture3(RbConfig.ruby, File.join(ROOT, "tools/recover_app_rules.rb"),
        "--allow-execution", "--root", dir)
      refute_empty out, err
      report = JSON.parse(out)
      assert_equal ["lean_checked", "lean_checked"], report["tests"].flat_map { |file| file["targets"].map { |t| t["lean_status"] } }
      yield report, status.exitstatus, dir
    end
  end

  def ask_report(report, n, kind = "point_observation", klass: "Price", method: "cents", source_root: nil)
    Dir.mktmpdir do |dir|
      path = File.join(dir, "report.json")
      File.write(path, JSON.generate(report))
      args = [RbConfig.ruby, File.join(ROOT, "tools/spec_workflow.rb"), "ask",
        "--app-report", path, "--class", klass, "--method", method, "--input", [n].to_json,
        "--question-kind", kind]
      args.concat(["--source-root", source_root]) if source_root
      out, err, status = Open3.capture3(*args, chdir: dir)
      assert status.success?, err
      JSON.parse(out)
    end
  end

  def test_separately_passing_tests_must_not_hide_conflicts
    application(8) do |report, code, root|
      assert_equal "incomplete", report["status"]
      assert_equal 1, code
      joint = report.fetch("cross_file_targets").fetch(0)
      assert_equal "contradictory_expectations", joint["status"]
      assert_equal "contradictory", ask_report(report, 1, source_root: Dir.tmpdir).then { |answer| answer["status"] } if false
      assert_equal "contradictory", ask_report(report, 1, source_root: root)["status"]
      conflict = joint.fetch("contradiction_subset")
      assert_equal [[1]], conflict.map { |r| r["input"] }.uniq
      assert_equal [1, 8], conflict.map { |r| r["output"] }.sort
      assert_equal %w[spec/price_spec.rb test/price_test.rb], conflict.map { |r| r["source_path"] }.sort
      refute_equal "lean_checked", joint["lean_status"]
      assert_equal "lean_refuted", joint.dig("conflict_proof", "status")
      source = joint.dig("conflict_proof", "lean_source")
      assert_includes source, "theorem no_joint_output"
      _, _, bad = Open3.capture3("lean", "--stdin", stdin_data: source.sub("= (8)", "= (1)"))
      refute bad.success?, "a satisfiable set must fail the contradiction proof"
    end
  end

  def test_saved_constraint_answers_with_the_observed_value_and_rejects_edited_evidence
    rows = [{ "input" => [3], "operator" => ">=", "output" => 4, "observed" => 9,
              "polarity" => "to", "evidence_id" => "sample-3" }]
    target = { "class" => "Price", "method" => "cents", "normative_approved" => false }
    rule = RailsFormal::AppRuleRecovery.synthesize_target(target, rows)
    Dir.mktmpdir do |root|
      FileUtils.mkdir_p(File.join(root, "test"))
      source = "# saved test source\n"
      File.binwrite(File.join(root, "test/price_test.rb"), source)
      digest = Digest::SHA256.hexdigest(source)
      rule["source_digest"] = digest
      report = { "kind" => "ruby_lemma_app_rule_recovery", "status" => "recovered_hypotheses",
                 "normative_approved" => false, "cross_file_targets" => [],
                 "tests" => [{ "path" => "test/price_test.rb", "source_digest" => digest, "targets" => [rule] }] }
      result = ask_report(report, 3, source_root: root)
      assert_equal 9, result["answer"]
      assert_equal ["sample-3"], result["evidence"]
      assert_nil ask_report(report, 4, source_root: root)["answer"]
      rule.fetch("training_examples").first["observed"] = 99
      assert_equal "evidence_stale", ask_report(report, 3, source_root: root)["status"]
    end
  end

  def test_app_report_source_root_rehashes_test_sources
    Dir.mktmpdir do |dir|
      root = File.join(dir, "app")
      FileUtils.mkdir_p(root)
      FileUtils.mkdir_p(File.join(root, "test"))
      source_path = File.join(root, "test/price_test.rb")
      source = "# source revision one\n"
      File.binwrite(source_path, source)
      digest = Digest::SHA256.hexdigest(source)
      rows = [{ "input" => [3], "operator" => ">=", "output" => 4, "observed" => 9,
                "polarity" => "to", "evidence_id" => "sample-3" }]
      rule = RailsFormal::AppRuleRecovery.synthesize_target(
        { "class" => "Price", "method" => "cents", "normative_approved" => false }, rows
      ).merge("source_digest" => digest)
      report = { "kind" => "ruby_lemma_app_rule_recovery", "status" => "recovered_hypotheses",
                 "normative_approved" => false, "cross_file_targets" => [],
                 "tests" => [{ "path" => "test/price_test.rb", "source_digest" => digest, "targets" => [rule] }] }
      assert_equal 9, ask_report(report, 3, source_root: root).fetch("answer")
      assert_equal "evidence_stale", ask_report(report, 3).fetch("status")
      File.write(source_path, "# source revision two\n")
      assert_equal "evidence_stale", ask_report(report, 3, source_root: root).fetch("status")

      outside_path = File.join(dir, "outside_test.rb")
      outside_source = "# outside source\n"
      File.binwrite(outside_path, outside_source)
      outside_digest = Digest::SHA256.hexdigest(outside_source)
      report.fetch("tests").first["path"] = "../outside_test.rb"
      report.fetch("tests").first["source_digest"] = outside_digest
      report.fetch("tests").first.fetch("targets").first["source_digest"] = outside_digest
      assert_equal "evidence_stale", ask_report(report, 3, source_root: root).fetch("status")
    end
  end

  def test_incompatible_bounds_require_a_shared_input
    rows = [["<", 4], [">=", 4]].map.with_index do |(op, value), i|
      { "input" => [5], "operator" => op, "output" => value, "polarity" => "to", "evidence_id" => i.to_s }
    end
    target = { "class" => "Price", "method" => "cents" }
    conflict = RailsFormal::AppRuleRecovery.synthesize_target(target, rows)
    assert_equal "lean_refuted", conflict.dig("conflict_proof", "status")
    rows.last["input"] = [6]
    independent = RailsFormal::AppRuleRecovery.synthesize_target(target, rows)
    assert_equal "lean_checked", independent["lean_status"]
    refute independent.key?("conflict_proof")
  end

  def test_joint_hypothesis_has_all_rows_and_a_checked_proof
    application(1) do |report, code, root|
      assert_equal 0, code
      assert_equal "recovered_hypotheses", report["status"]
      joint = report.fetch("cross_file_targets").fetch(0)
      assert_equal "lean_checked", joint["lean_status"]
      assert_equal "cents", joint["method"]
      assert_equal 4, joint["training_examples"].map { |r| r["evidence_id"] }.uniq.size
      assert_equal 1, joint["surviving_candidate_ids"].size
      assert_equal false, joint["normative_approved"]
      observed = ask_report(report, 3, source_root: root)
      assert_equal "observed_for_this_input_only", observed["status"]
      assert_equal 9, observed["answer"]
      assert_nil ask_report(report, 100, source_root: root)["answer"]
      norm = ask_report(report, 3, "business_norm", source_root: root)
      assert_nil norm["answer"]
      assert_equal "underspecified", norm["status"]
      assert_equal 9, norm["hypothetical_output"]
      assert_equal false, norm["normative_approved"]
      assert_nil ask_report(report, 3, "current_implementation")["answer"]
      joint["training_examples"].last["output"] = 99
      assert_equal "evidence_stale", ask_report(report, 3)["status"]
    end
  end
end
