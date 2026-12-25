# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"

class ParameterizedWorkflowTest < Minitest::Test
  CLI = File.expand_path("../tools/spec_workflow.rb", __dir__)
  PRICING = <<~RUBY_SOURCE
    class Price
      def self.net(price, rate) = price * (100 - rate) / 100
      def self.other(price, rate) = price - price * rate / 100
    end
  RUBY_SOURCE

  def workflow(framework, body, domain: "discount", method: "net")
    Dir.mktmpdir do |dir|
      path = File.join(dir, "price_#{framework}.rb")
      state = File.join(dir, "state.json")
      File.write(path, PRICING + body)
      run = lambda do |*args|
        out, err, status = Open3.capture3(RbConfig.ruby, CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end
      extracted = run.call("extract", "--#{framework}", path, "--domain", domain, "--class", "Price", "--method", method)
      yield extracted, run.call("generalize")
    end
  end

  def check_iterations(extracted, result)
    rows = result.fetch("training_examples_checked")
    assert_equal [[100, 10, 90], [101, 10, 90]], rows.map { |row| row.values_at("price", "rate", "output") }
    assert_equal ["discount_A_floor_after"], result["surviving_candidate_ids"]
    evidence = extracted.fetch("expectations").first.fetch("runtime_evidence")
    assert_equal [1, 2], evidence.map { |event| event["iteration"] }
    assert_equal evidence.map { |event| event["execution_id"] }, rows.flat_map { |row| row["evidence_ids"] }
    assert_equal [[100, 10], [101, 10]], evidence.map { |event| event.dig("sample", "args") }
    assert_equal [90, 90], evidence.map { |event| event.dig("sample", "expected") }
  end

  def test_rspec_binds_each_input_to_its_own_expectation
    workflow("spec", <<~SPEC) { |extracted, result| check_iterations(extracted, result) }
      RSpec.describe Price do
        it "uses each row" do
          [[100, 10, 90], [101, 10, 90]].each do |price, rate, expected|
            expect(Price.net(price, rate)).to eq(expected)
          end
          expect(Price.other(101, 10)).to eq(91)
          expect(Price.net(101, 10)).to eq(91)
        end
      end
    SPEC
  end

  def test_minitest_binds_each_input_to_its_own_expectation
    workflow("minitest", <<~TEST) { |extracted, result| check_iterations(extracted, result) }
      require "minitest/autorun"
      class PriceTest < Minitest::Test
        def test_rows
          [[100, 10, 90], [101, 10, 90]].each do |price, rate, expected|
            assert_equal expected, Price.net(price, rate)
          end
          assert_equal 91, Price.other(101, 10)
          assert_equal 91, Price.net(101, 10)
        end
      end
    TEST
  end

  def test_boolean_predicate_examples_do_not_turn_truthy_integers_into_boolean_outputs
    source = <<~TEST
      require "minitest/autorun"
      class Price
        def self.allowed?(amount)
          return 0 if amount == 30
          amount.between?(0, 20)
        end
      end
      class ApprovalTest < Minitest::Test
        def test_boundary
          [0, 20].each do |amount|
            assert Price.allowed?(amount)
          end
          refute Price.allowed?(21)
          assert Price.allowed?(30)
        end
      end
    TEST
    workflow("minitest", source, domain: "amount", method: "allowed?") do |extracted, result|
      assert_equal 3, extracted.dig("counts", "success")
      assert_equal "candidates_generated", result["status"]
      candidate = result["candidates"].find { |c| c["candidate_id"] == "cand_closed_interval" }
      assert_equal "0 <= amount_yen && amount_yen <= 20", candidate["postcondition_expr"]
      assert_equal 3, candidate.fetch("evidence_ids").uniq.size
      refute_includes candidate["evidence_ids"], extracted["expectations"].last["expectation_id"]
    end
  end

  def test_matching_call_count_is_not_enough_to_reconcile_a_loop_and_a_skipped_assertion
    source = <<~TEST
      require "minitest/autorun"
      class PriceTest < Minitest::Test
        def test_rows
          2.times { assert_equal 90, Price.net(100, 10) }; assert_equal 91, Price.net(101, 10) if false
        end
      end
    TEST
    workflow("minitest", source) do |extracted, result|
      assert_equal "missing_example", result["status"]
      assert_equal 0, extracted.dig("counts", "success")
      assert_equal 2, extracted.dig("counts", "ambiguous_correspondence")
    end
  end

  def test_distinct_static_calls_on_one_line_can_be_matched_by_arguments
    source = <<~SPEC
      RSpec.describe Price do
        it "calls twice" do
          expect(Price.net(100, 10)).to eq(90); expect(Price.net(101, 10)).to eq(90)
        end
      end
    SPEC
    workflow("spec", source) do |extracted, result|
      assert_equal [100, 101], result["training_examples_checked"].map { |row| row["price"] }
      assert_equal 2, extracted.dig("counts", "success")
    end
  end

  def test_unrelated_failed_and_self_referential_examples_cannot_supply_training_data
    workflow("spec", <<~SPEC) { |_, result| assert_equal "missing_example", result["status"] }
      RSpec.describe Price do
        it "calls another method" do
          expect(Price.other(101, 10)).to eq(91)
        end
        it "uses itself as the oracle" do
          n = 101
          expect(Price.net(n, 10)).to eq(Price.net(n, 10))
        end
        it "fails" do
          expect(Price.net(101, 10)).to eq(91)
        end
      end
    SPEC
  end

  def test_mutating_nested_arguments_keeps_the_original_training_input
    Dir.mktmpdir do |dir|
      path = File.join(dir, "rewrite_spec.rb")
      File.write(path, <<~'SPEC')
        class Rewrite
          def self.apply(rows)
            rows.first.first.replace("changed")
            rows << ["extra"]
            rows.size
          end
        end
        RSpec.describe Rewrite do
          it "changes the caller's data" do
            rows = [[+"original"]]
            expect(Rewrite.apply(rows)).to eq(2)
            expect(rows).to eq([["changed"], ["extra"]])
          end
        end
      SPEC
      output, err, status = Open3.capture3(RbConfig.ruby, CLI, "extract", "--spec", path,
        "--class", "Rewrite", "--method", "apply", "--state", File.join(dir, "state.json"))
      assert status.success?, err
      event = JSON.parse(output).dig("expectations", 0, "runtime_evidence", 0)
      assert_equal "passed", event.fetch("outcome")
      assert_equal [[["original"]]], event.dig("sample", "args")
      assert_equal 2, event.dig("sample", "expected")
    end
  end

  def test_table_driven_symbol_rows_are_not_trained_as_strings
    Dir.mktmpdir do |dir|
      path = File.join(dir, "status_spec.rb")
      state = File.join(dir, "state.json")
      File.write(path, <<~'SPEC')
        class Status
          def self.kind(value) = value
        end
        RSpec.describe Status do
          it "uses each row" do
            [[:ok, :ok], ["ok", "ok"]].each do |input, expected|
              expect(Status.kind(input)).to eq(expected)
            end
          end
        end
      SPEC
      tagged = { "type" => "symbol", "name" => "ok" }
      refute_equal :ok, "ok"
      run = lambda do |*args|
        out, err, status = Open3.capture3(RbConfig.ruby, CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end
      extracted = run.call("extract", "--spec", path, "--class", "Status", "--method", "kind")
      samples = Array(extracted.dig("expectations", 0, "runtime_evidence")).map { |event| event["sample"] }
      refute_includes samples, nil
      assert_equal tagged, samples.dig(0, "expected")
      refute_equal "ok", samples.dig(0, "expected")
      assert_equal "ok", samples.dig(1, "expected")
      result = run.call("generalize")
      assert_equal false, result["normative_approved"]
      outputs = Array(result["training_examples_checked"]).map { |row| row["output"] }
      refute_equal ["ok"], outputs
      refute_equal ["ok", "ok"], outputs
      if result["status"] == "candidates_generated"
        assert_includes outputs, tagged
        assert_includes outputs, "ok"
      else
        refute_equal "candidates_generated", result["status"]
      end
    end
  end
end
