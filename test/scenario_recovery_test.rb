# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/lookup_rules"
require_relative "../lib/rails_formal/rspec_expectation_extractor"

class ScenarioRecoveryTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "recover_app_rules.rb")
  EXAMPLE = File.join(ROOT, "rails_example")
  SPEC = File.join(EXAMPLE, "spec", "leave_approval_spec.rb")

  def recover(root)
    Open3.capture3(RbConfig.ruby, CLI, "--allow-execution", "--root", root)
  end

  def test_scenario_prefix_includes_later_actions_and_runtime_values_match
    extracted = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: SPEC, repo_root: ROOT)
    rows = extracted.fetch("expectations")
    first = rows.find { |exp| exp.dig("operation", "raw") == "status" && exp["expected_value"] == 200 }
    later = rows.find { |exp| exp.dig("operation", "raw") == "status" && exp["expected_value"] == 422 }
    refute_nil first
    refute_nil later
    assert_equal 200, first["observed_value"]
    assert_equal 422, later["observed_value"]
    assert_equal "passed", first["execution_status"]
    first_prefix = first.fetch("scenario_prefix").map { |entry| entry["excerpt"] }
    later_prefix = later.fetch("scenario_prefix").map { |entry| entry["excerpt"] }
    assert_includes first_prefix, "approve 10, 1"
    refute_includes first_prefix, "approve 10, 2"
    assert_includes later_prefix, "approve 10, 2"
    assert later_prefix.length > first_prefix.length
  end

  def test_bundled_scenario_helpers_recover_lookup_hypotheses_without_normative_approval
    out, err, status = recover(EXAMPLE)
    refute_empty out, err
    report = JSON.parse(out)
    spec = report.fetch("tests").find { |row| row["path"] == "spec/leave_approval_spec.rb" }
    refute_nil spec, report.inspect
    helpers = spec.fetch("targets").map { |row| row["helper"] }
    assert_includes helpers, "status"
    assert_includes helpers, "used"
    spec.fetch("targets").each do |target|
      assert_equal "lookup", target["domain"]
      assert_equal "candidates_generated", target["status"]
      assert_equal "lean_checked", target["lean_status"]
      assert_equal false, target["normative_approved"]
      unseen = RailsFormal::LookupRules.evaluate(
        { "table" => target.fetch("training_examples").map { |row| { "input" => row["input"], "output" => row["output"] } } },
        ["unobserved", target["helper"]]
      )
      assert_nil unseen
    end
    assert_equal 0, status.exitstatus
    assert_equal "recovered_hypotheses", report["status"]
    assert_equal false, report["normative_approved"]
    refute_equal true, report["normative_approved"]
  end

  def test_independent_helper_scenario_recovers_and_mutated_status_is_not_success
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      %w[config db spec].each { |folder| FileUtils.mkdir_p(File.join(dir, folder)) }
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Item < ActiveRecord::Base
          validates :sku, uniqueness: true
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define { create_table(:items) { |t| t.string :sku, null: false } }
      SCHEMA
      File.write(File.join(dir, "spec/meter_spec.rb"), <<~'SPEC')
        def reset_meter
          $meter = 0
        end
        def tick
          $meter += 1
        end
        def value
          $meter
        end
        RSpec.describe "meter" do
          it "counts ticks" do
            reset_meter
            expect(value).to eq(0)
            tick
            expect(value).to eq(1)
          end
        end
      SPEC
      out, err, status = recover(dir)
      refute_empty out, err
      report = JSON.parse(out)
      target = report.fetch("tests").flat_map { |row| row.fetch("targets") }.find { |row| row["helper"] == "value" }
      refute_nil target, report.inspect
      assert_equal "candidates_generated", target["status"]
      assert_equal "lean_checked", target["lean_status"]
      assert_equal "recovered_hypotheses", report["status"]
      assert_equal 0, status.exitstatus
      table = target.fetch("training_examples")
      assert_equal [0, 1], table.map { |row| row["output"] }
      refute_equal table[0]["input"], table[1]["input"]

      File.write(File.join(dir, "spec/meter_spec.rb"), <<~'SPEC')
        def reset_meter
          $meter = 0
        end
        def tick
          $meter += 1
        end
        def value
          $meter
        end
        RSpec.describe "meter" do
          it "counts ticks" do
            reset_meter
            expect(value).to eq(0)
            tick
            expect(value).to eq(9)
          end
        end
      SPEC
      bad_out, _bad_err, bad_status = recover(dir)
      bad = JSON.parse(bad_out)
      assert_equal 1, bad_status.exitstatus
      assert_equal "incomplete", bad["status"]
      refute_equal "recovered_hypotheses", bad["status"]
    end
  end

  def test_compound_unless_checks_observe_each_equality_and_reject_a_false_expected_value
    Dir.mktmpdir do |dir|
      path = File.join(dir, "compound_unless_test.rb")
      File.write(path, <<~'RUBY')
        status = 400
        body = { "error" => "invalid requested_days" }
        unless status == 400 && body["error"] == "invalid requested_days"
          raise "invalid requested_days was accepted"
        end
        used = 2
        unless used == 2
          raise "used mismatch"
        end
      RUBY
      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      rows = extracted.fetch("expectations").select { |exp| exp.dig("matcher", "name") == "unless_equal" }
      assert_equal [400, "invalid requested_days", 2], rows.map { |row| row["expected_value"] }
      assert_equal [400, "invalid requested_days", 2], rows.map { |row| row["observed_value"] }
      assert rows.all? { |row| row["execution_status"] == "passed" }
      assert rows.all? { |row| row["observation_kind"] == "line_locals" }

      File.write(path, <<~'RUBY')
        status = 400
        body = { "error" => "invalid requested_days" }
        unless status == 201 && body["error"] == "invalid requested_days"
          raise "invalid requested_days was accepted"
        end
      RUBY
      mutated = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      bad = mutated.fetch("expectations").find { |exp| exp.dig("matcher", "name") == "unless_equal" }
      refute_nil bad, mutated.inspect
      assert_equal 201, bad["expected_value"]
      assert_equal 400, bad["observed_value"]
      assert_equal "failed", bad["execution_status"]
    end
  end

  def test_unless_truthy_predicates_are_observed_and_a_falsy_value_is_not_success
    Dir.mktmpdir do |dir|
      path = File.join(dir, "unless_truthy_test.rb")
      File.write(path, <<~'RUBY')
        used = 0
        unless used.zero?
          raise "used was not zero"
        end
        approved_by_id = nil
        unless approved_by_id.nil?
          raise "approved_by_id was present"
        end
        replayed = { "replayed" => true }
        unless replayed["replayed"]
          raise "replay flag was missing"
        end
        raised_failure = false
        response_status = 500
        unless raised_failure || response_status.to_i >= 500
          raise "failure was not observed"
        end
        unless replayed["replayed"] && used == 0
          raise "compound replay check failed"
        end
      RUBY
      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      truthy = extracted.fetch("expectations").select { |exp| exp.dig("matcher", "name") == "unless_truthy" }
      equal = extracted.fetch("expectations").select { |exp| exp.dig("matcher", "name") == "unless_equal" }
      assert_equal ["used.zero?", "approved_by_id.nil?", "replayed[\"replayed\"]",
                    "raised_failure || response_status.to_i >= 500", "replayed[\"replayed\"]"],
                   truthy.map { |row| row.dig("operation", "raw") }
      assert truthy.all? { |row| row["expected_value"] == true }
      assert truthy.all? { |row| row["observed_value"] == true }
      assert truthy.all? { |row| row["execution_status"] == "passed" }
      assert truthy.all? { |row| row["observation_kind"] == "line_locals" }
      assert_equal [0], equal.map { |row| row["expected_value"] }
      assert_equal "passed", equal.first["execution_status"]

      File.write(path, <<~'RUBY')
        used = 2
        unless used.zero?
          raise "used was not zero"
        end
      RUBY
      mutated = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      bad = mutated.fetch("expectations").find { |exp| exp.dig("matcher", "name") == "unless_truthy" }
      refute_nil bad, mutated.inspect
      assert_equal true, bad["expected_value"]
      assert_equal false, bad["observed_value"]
      assert_equal "failed", bad["execution_status"]
      refute_equal "passed", bad["execution_status"]
    end
  end

  def test_block_unless_predicate_stays_unknown_instead_of_a_false_failure
    Dir.mktmpdir do |dir|
      path = File.join(dir, "block_unless_test.rb")
      File.write(path, <<~'RUBY')
        effect = Struct.new(:kind).new("requested")
        effects = [effect]
        unless effects.map(&:kind) == ["requested"]
          raise "effect kinds mismatch"
        end
      RUBY
      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      row = extracted.fetch("expectations").find { |exp| exp.dig("matcher", "name") == "unless_equal" }
      refute_nil row, extracted.inspect
      assert_equal ["requested"], row["expected_value"]
      assert_equal "effects.map(&:kind)", row.dig("operation", "raw")
      assert_equal "passed", row["execution_status"]
      assert_equal ["requested"], row["observed_value"]
      assert_equal "line_locals", row["observation_kind"]

      File.write(path, <<~'RUBY')
        effect = Struct.new(:kind).new("requested")
        effects = [effect]
        unless effects.all? { |item| item.kind == "requested" }
          raise "effect kinds mismatch"
        end
      RUBY
      blocked = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      observed = blocked.fetch("expectations").find { |exp| exp.dig("matcher", "name") == "unless_truthy" }
      refute_nil observed, blocked.inspect
      assert_equal "passed", observed["execution_status"]
      assert_equal true, observed["observed_value"]
      assert_equal "line_locals", observed["observation_kind"]

      File.write(path, <<~'RUBY')
        effect = Struct.new(:kind).new("requested")
        effects = [effect]
        unless effects.all? { |item| item.kind == "approved" }
          raise "effect kinds mismatch"
        end
      RUBY
      mutated = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      bad = mutated.fetch("expectations").find { |exp| exp.dig("matcher", "name") == "unless_truthy" }
      refute_nil bad, mutated.inspect
      assert_equal false, bad["observed_value"]
      assert_equal "failed", bad["execution_status"]
      refute_equal "passed", bad["execution_status"]
    end
  end

  def test_assert_raises_recovers_the_observed_exception_and_rejects_the_wrong_class
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      %w[config db test].each { |folder| FileUtils.mkdir_p(File.join(dir, folder)) }
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Item < ActiveRecord::Base
          validates :sku, uniqueness: true
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define { create_table(:items) { |t| t.string :sku, null: false } }
      SCHEMA
      File.write(File.join(dir, "test/boom_test.rb"), <<~'RUBY')
        require "minitest/autorun"
        class BoomTest < Minitest::Test
          def boom
            raise RuntimeError, "unsupported sql"
          end

          def test_classify_rejects_unsupported_sql
            assert_raises(RuntimeError) { boom }
          end
        end
      RUBY
      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: File.join(dir, "test/boom_test.rb"), repo_root: ROOT
      )
      row = extracted.fetch("expectations").find { |exp| exp.dig("matcher", "name") == "assert_raises" }
      refute_nil row, extracted.inspect
      assert_equal "RuntimeError", row["expected_value"]
      assert_equal "RuntimeError", row["observed_value"]
      assert_equal "passed", row["execution_status"]

      out, err, status = recover(dir)
      refute_empty out, err
      report = JSON.parse(out)
      target = report.fetch("tests").flat_map { |item| item.fetch("targets") }.find { |item| item["helper"] == "assert_raises" }
      refute_nil target, report.inspect
      assert_equal "candidates_generated", target["status"]
      assert_equal "lean_checked", target["lean_status"]
      assert_equal ["RuntimeError"], target.fetch("training_examples").map { |example| example["output"] }
      assert_equal "recovered_hypotheses", report["status"]
      assert_equal 0, status.exitstatus

      File.write(File.join(dir, "test/boom_test.rb"), <<~'RUBY')
        require "minitest/autorun"
        class BoomTest < Minitest::Test
          def boom
            raise RuntimeError, "unsupported sql"
          end

          def test_classify_rejects_unsupported_sql
            assert_raises(ArgumentError) { boom }
          end
        end
      RUBY
      bad_out, _bad_err, bad_status = recover(dir)
      bad = JSON.parse(bad_out)
      assert_equal 1, bad_status.exitstatus
      assert_equal "incomplete", bad["status"]
      refute_equal "recovered_hypotheses", bad["status"]
    end
  end

  def test_top_level_assert_equal_extracts_runtime_values_and_rejects_a_false_expected_value
    Dir.mktmpdir do |dir|
      path = File.join(dir, "script_test.rb")
      File.write(path, <<~'RUBY')
        def assert_equal(expected, actual, _label = nil)
          raise "expected #{expected.inspect}, got #{actual.inspect}" unless expected == actual
        end
        total = 2
        used = 0
        used += total
        assert_equal 2, used, "consumed"
      RUBY
      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      row = extracted.fetch("expectations").find { |exp| exp.dig("matcher", "name") == "assert_equal" }
      refute_nil row, extracted.inspect
      assert_equal 2, row["expected_value"]
      assert_equal 2, row["observed_value"]
      assert_equal "passed", row["execution_status"]
      assert_includes row.fetch("scenario_prefix").map { |entry| entry["excerpt"] }, "used += total"

      File.write(path, <<~'RUBY')
        def assert_equal(expected, actual, _label = nil)
          raise "expected #{expected.inspect}, got #{actual.inspect}" unless expected == actual
        end
        used = 2
        assert_equal 0, used, "consumed"
      RUBY
      mutated = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      bad = mutated.fetch("expectations").find { |exp| exp.dig("matcher", "name") == "assert_equal" }
      refute_nil bad, mutated.inspect
      assert_equal 0, bad["expected_value"]
      assert_equal 2, bad["observed_value"]
      assert_equal "failed", bad["execution_status"]
    end
  end

  def test_request_script_rescue_check_is_observed_from_runtime_and_is_not_treated_as_unknown
    path = File.join(EXAMPLE, "test/active_record_request_test.rb")
    source = File.read(path)
    rescue_line = source.lines.index { |line| line.include?('raise unless error.message == "forced failure after audit insert"') }
    later_line = source.lines.index { |line| line.include?("unless raised_failure || response_status.to_i >= 500") }
    refute_nil rescue_line
    refute_nil later_line
    rescue_line += 1
    later_line += 1

    ok = system(RbConfig.ruby, path, chdir: ROOT, out: File::NULL, err: File::NULL)
    assert ok

    extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
    row = extracted.fetch("expectations").find { |exp| exp.dig("source_location", "line") == rescue_line }
    refute_nil row, extracted.inspect
    assert_equal "unless_equal", row.dig("matcher", "name")
    assert_equal "forced failure after audit insert", row["expected_value"]
    assert_equal "forced failure after audit insert", row["observed_value"]
    assert_equal false, row["hypothesis_only"]
    assert_equal "passed", row["execution_status"]
    refute_includes %w[unknown not_reached], row["execution_status"]

    later = extracted.fetch("expectations").find { |exp| exp.dig("source_location", "line") == later_line }
    refute_nil later
    assert_equal "passed", later["execution_status"]
    assert_equal true, later["observed_value"]
  end

  def test_unless_symbol_call_is_not_observed_as_a_string
    Dir.mktmpdir do |dir|
      path = File.join(dir, "unless_symbol_call_test.rb")
      File.write(path, <<~'RUBY')
        class Status
          def self.kind(value) = value
        end
        unless Status.kind(:ok) == :ok
          raise "symbol call should match"
        end
      RUBY
      tagged = { "type" => "symbol", "name" => "ok" }
      independent = Class.new { def self.kind(value) = value }
      assert_equal :ok, independent.kind(:ok)
      refute_equal "ok", independent.kind(:ok)

      row = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
                 .fetch("expectations").find { |exp| exp.dig("matcher", "name") == "unless_equal" }
      refute_nil row
      assert_equal tagged, row["expected_value"]
      assert_equal tagged, row["observed_value"]
      refute_equal "ok", row["observed_value"]
      assert_equal "passed", row["execution_status"]
      refute_equal "failed", row["execution_status"]
    end
  end
end
