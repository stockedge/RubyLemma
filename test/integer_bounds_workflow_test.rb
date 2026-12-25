# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "tmpdir"

class IntegerBoundsWorkflowTest < Minitest::Test
  CLI = File.expand_path("../tools/spec_workflow.rb", __dir__)

  def cli(*args)
    out, error, status = Open3.capture3(RbConfig.ruby, CLI, *args, "--state", @state)
    assert status.success?, error
    JSON.parse(out)
  end

  def setup
    @dir = Dir.mktmpdir
    @state = File.join(@dir, "state.json")
    @impl = File.join(@dir, "cost.rb")
    File.write(@impl, "class Cost; def self.price(n) = 3 * n + 1; end")
  end

  def teardown
    FileUtils.remove_entry(@dir)
  end

  def test_rspec_separates_observed_values_from_integer_constraints
    path = File.join(@dir, "cost_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "has a price band" do
          expect(Cost.price(3)).to be <= 12
          expect(Cost.price(3)).to be > 7
          expect(Cost.price(1)).to eq(4)
        end
      end
    SPEC
    doc = cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    assert_equal %w[<= >], doc["expectations"].take(2).map { |e| e.dig("matcher", "operator") }
    artifact = cli("generalize")
    assert_equal "bounds", artifact["domain"]
    assert_equal 3, artifact["training_examples_checked"].size
    assert_equal 2, artifact["candidates"].size
    query = cli("ask", "--input", "[3]")
    assert_nil query["answer"]
    assert_equal [8, 12], query.fetch("output_interval").values_at("lower", "upper")
    assert_equal 10, cli("ask", "--input", "[3]", "--question-kind", "point_observation")["answer"]
    assert_equal 4, cli("ask", "--input", "[1]")["answer"]
    assert_equal "unsupported", cli("ask", "--input", "[9]")["status"]
    witness = cli("distinguish")
    assert_equal [3], witness["distinguishing_input"]
    refute_equal witness["output_a"], witness["output_b"]
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
  end

  def test_minitest_table_negation_and_strict_bounds
    path = File.join(@dir, "cost_test.rb")
    File.write(path, <<~TEST)
      require_relative "cost"
      require "minitest/autorun"
      class CostTest < Minitest::Test
        def test_band
          [[-1, -2], [2, 7]].each do |n, price|
            assert_operator Cost.price(n), :>=, price
            refute_operator Cost.price(n), :>, price
          end
        end
      end
    TEST
    doc = cli("extract", "--minitest", path, "--class", "Cost", "--method", "price")
    assert_equal %w[assert_operator refute_operator], doc["expectations"].map { |e| e.dig("matcher", "name") }
    assert_equal %w[unsupported_expected_expression unsupported_expected_expression],
                 doc["expectations"].map { |e| e["extraction_status"] }
    refute doc["expectations"].any? { |e| e.dig("matcher", "supported") }
    artifact = cli("generalize")
    assert_equal "bounds", artifact["domain"]
    assert_equal 4, artifact["training_examples_checked"].size
    assert_equal 1, artifact["candidates"].size
    assert_equal false, artifact["normative_approved"]
    assert_equal(-2, cli("ask", "--input", "[-1]")["answer"])
    assert_equal 7, cli("ask", "--input", "[2]")["answer"]
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
    result = cli("correspond", "--impl-file", @impl)
    assert_equal "matched_on_probes", result["status"], result.inspect
    assert_equal 2, result["checked_inputs"]
    File.write(@impl, "class Cost; def self.price(n) = 3 * n; end")
    assert_equal "counterexample", cli("correspond", "--impl-file", @impl)["status"]
  end

  def test_minitest_dynamic_operator_string_expected_is_not_a_bound
    path = File.join(@dir, "cost_test.rb")
    File.write(path, <<~TEST)
      require_relative "cost"
      require "minitest/autorun"
      class CostTest < Minitest::Test
        def test_band
          bound = "7"
          assert_operator Cost.price(2), :>=, bound
        end
      end
    TEST
    doc = cli("extract", "--minitest", path, "--class", "Cost", "--method", "price")
    assert_equal "unsupported_expected_expression", doc["expectations"].first["extraction_status"]
    assert_equal "7", doc["expectations"].first["runtime_expected_value"]
    artifact = cli("generalize")
    refute_equal "bounds", artifact["domain"]
    refute_equal "candidates_generated", artifact["status"]
    assert_equal false, artifact["normative_approved"]
  end

  def test_minitest_dynamic_operator_without_sample_is_not_a_bound
    path = File.join(@dir, "cost_test.rb")
    File.write(path, <<~TEST)
      require_relative "cost"
      require "minitest/autorun"
      class CostTest < Minitest::Test
        def test_band
          price = 7
          assert_operator Cost.price([2].first), :>=, price
        end
      end
    TEST
    doc = cli("extract", "--minitest", path, "--class", "Cost", "--method", "price")
    assert_equal "unsupported_expected_expression", doc["expectations"].first["extraction_status"]
    assert_nil Array(doc["expectations"].first["runtime_evidence"]).first["sample"]
    artifact = cli("generalize")
    refute_equal "candidates_generated", artifact["status"]
    assert_equal false, artifact["normative_approved"]
  end

  def test_unbounded_witnesses_and_contradictory_refinement
    rows = [{ input: [3], operator: "<", output: -4 }, { input: [9], operator: ">=", output: 30 }]
    doc = cli("generalize", "--domain", "bounds", "--training-examples", rows.to_json)
    assert_equal 2, doc["candidates"].size
    assert_equal [nil, -5], cli("ask", "--input", "[3]").fetch("output_interval").values_at("lower", "upper")
    assert_equal [30, nil], cli("ask", "--input", "[9]").fetch("output_interval").values_at("lower", "upper")
    assert_nil cli("ask", "--input", "[3]")["answer"]
    assert_equal "unsupported", cli("ask", "--input", "[3]", "--question-kind", "point_observation")["status"]
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
    bad = cli("generalize", "--extra-example", '{"input":[3],"operator":">=","output":-4}')
    assert_equal "contradictory_expectations", bad["status"]
    assert_equal "contradictory", cli("ask", "--input", "[3]")["status"]
  end

  def test_operator_cannot_be_reinterpreted_as_an_equality
    rows = [{ input: [1], operator: ">=", output: 12 }]
    assert_equal "unsupported_input", cli("generalize", "--domain", "polynomial", "--training-examples", rows.to_json)["status"]
    rows[0][:operator] = "between"
    assert_equal "unsupported_input", cli("generalize", "--domain", "bounds", "--training-examples", rows.to_json)["status"]
  end

  def test_multiple_runtime_values_do_not_choose_the_first_observation
    path = File.join(@dir, "mutable_spec.rb")
    File.write(path, <<~SPEC)
      class Mutable
        def self.value(n) = @value = (@value || 0) + n
      end
      RSpec.describe Mutable do
        it "varies" do
          2.times do
            expect(Mutable.value(1)).to be < 8
          end
        end
      end
    SPEC
    cli("extract", "--spec", path, "--class", "Mutable", "--method", "value")
    doc = cli("generalize")
    assert_equal 2, doc["training_examples_checked"].size
    assert_equal "unsupported", cli("ask", "--input", "[1]", "--question-kind", "point_observation")["status"]
    assert_nil cli("ask", "--input", "[1]")["answer"]
  end

  def test_extended_rspec_keeps_expected_and_observed_values_on_failure
    require_relative "../lib/rails_formal/rspec_expectation_extractor"
    path = File.join(@dir, "broken_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "fails" do
          expect(Cost.price(3)).to be < 7
        end
      end
    SPEC
    extended = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: path)
    row = extended.fetch("expectations").first
    assert_equal "extracted", row["extraction_status"]
    assert_equal "<", row.dig("matcher", "operator")
    assert_equal [7, 10, "failed"], row.values_at("expected_value", "observed_value", "execution_status")
    cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    refute_equal "candidates_generated", cli("generalize")["status"]
  end

  def test_replays_interior_output_and_rejects_an_excluded_value
    path = File.join(@dir, "cost_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "permits several prices" do
          expect(Cost.price(3)).to be >= 8
          expect(Cost.price(3)).to be <= 12
          expect(Cost.price(3)).not_to eq(11)
        end
      end
    SPEC
    cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    assert_equal [11], doc["intervals"].first["excluded"]
    assert_equal doc["intervals"], cli("view")["intervals"]
    assert_equal [8, 12], doc["candidates"].map { |c| c["outputs"].first }
    assert_nil cli("ask", "--input", "[3]")["answer"]
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
    replay = cli("correspond", "--impl-file", @impl)
    assert_equal "matched_on_probes", replay["status"], replay.inspect
    assert_equal "integer_constraints", replay["comparison_mode"]
    assert_equal false, replay["impl_correspondence_verified"]
    assert_operator replay["checked_output_probes"], :>=, 7
    File.write(@impl, "class Cost; def self.price(n) = 11; end")
    bad = cli("correspond", "--impl-file", @impl)
    assert_equal "counterexample", bad["status"], bad.inspect
    assert_equal 11, bad.dig("counterexample", "observed")
    assert_equal [11], bad.dig("counterexample", "expected", "excluded")
    File.write(@impl, 'class Cost; def self.price(n) = raise("no price"); end')
    assert_equal "unknown", cli("correspond", "--impl-file", @impl)["status"]
  end

  def test_minitest_negative_equality_alone_does_not_imply_an_output
    path = File.join(@dir, "cost_test.rb")
    File.write(path, <<~TEST)
      require "minitest/autorun"
      require_relative "cost"
      class CostTest < Minitest::Test
        def test_excludes_zero
          refute_equal 0, Cost.price(2)
          refute_equal 1, Cost.price(2)
        end
      end
    TEST
    cli("extract", "--minitest", path, "--class", "Cost", "--method", "price")
    doc = cli("generalize")
    assert_equal "bounds", doc["domain"]
    assert_equal [0, 1], doc["intervals"].first["excluded"]
    point = cli("ask", "--question-kind", "point_observation", "--input", "[2]")
    assert_equal 7, point["answer"]
    witness = cli("distinguish")
    assert_equal [2], witness["distinguishing_input"]
    assert_empty [0, 1] & witness.values_at("output_a", "output_b")
    refute_equal witness["output_a"], witness["output_b"]
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
  end

  def test_excluded_endpoints_can_leave_one_or_zero_values
    rows = [[">=", -2], ["<=", 2], ["!=", -2], ["!=", -1], ["!=", 1], ["!=", 2]].map do |op, k|
      { input: [1], operator: op, output: k }
    end
    doc = cli("generalize", "--domain", "bounds", "--training-examples", rows.to_json)
    assert_equal 1, doc["candidates"].size
    assert_equal 0, cli("ask", "--input", "[1]")["answer"]
    bad = cli("generalize", "--extra-example", '{"input":[1],"operator":"!=","output":0}')
    assert_equal "contradictory_expectations", bad["status"]
  end

  def test_operator_equality_negation_and_duplicate_holes
    path = File.join(@dir, "cost_test.rb")
    File.write(path, <<~TEST)
      require "minitest/autorun"
      require_relative "cost"
      class CostTest < Minitest::Test
        def test_limits
          assert_operator Cost.price(3), :!=, 9
          refute_operator Cost.price(3), :==, 9
          refute_operator Cost.price(1), :!=, 4
        end
      end
    TEST
    cli("extract", "--minitest", path, "--class", "Cost", "--method", "price")
    doc = cli("generalize")
    assert_equal %w[!= != ==], doc["training_examples_checked"].map { |row| row["operator"] }
    assert_equal [9], doc["intervals"].first["excluded"]
    assert_equal 4, cli("ask", "--input", "[1]")["answer"]
    result = cli("subsumption", "--check")
    assert_equal "lean_checked", result["status"], result.inspect
    assert_equal 2, result["checked_relations"]
    assert_includes result["lean_source"], "theorem constraint_1 (y : Int)"
  end

  def test_be_positive_generates_bounds_without_treating_the_observed_return_as_specified
    path = File.join(@dir, "positive_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "requires a positive price" do
          expect(Cost.price(3)).to be_positive
        end

        it "rejects a negative claim on the observed price" do
          expect(Cost.price(3)).to be_negative
        end
      end
    SPEC
    assert_equal true, 10.positive?
    refute_equal true, 10.negative?
    extracted = cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    pos = extracted["expectations"].find { |row| row.dig("matcher", "name") == "be_positive" }
    neg = extracted["expectations"].find { |row| row.dig("matcher", "name") == "be_negative" }
    assert_equal "extracted", pos["extraction_status"]
    assert_equal "passed", pos["execution_status"]
    assert_equal 10, pos["observed_value"]
    refute_equal "passed", neg["execution_status"]

    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    refute_equal "missing_example", doc["status"]
    assert_equal "bounds", doc["domain"]
    refute_equal "lookup", doc["domain"]
    refute_equal "polynomial", doc["domain"]
    assert_equal [">"], doc["training_examples_checked"].map { |row| row["operator"] }
    assert_equal [0], doc["training_examples_checked"].map { |row| row["output"] }
    refute_equal [10], doc["training_examples_checked"].map { |row| row["output"] }
    assert_equal 1, doc["intervals"].first["lower"]
    assert_nil doc["intervals"].first["upper"]
    query = cli("ask", "--input", "[3]")
    assert_nil query["answer"]
    refute_equal 10, query["answer"]
    assert_equal 10, cli("ask", "--input", "[3]", "--question-kind", "point_observation")["answer"]
    witness = cli("distinguish")
    assert_equal [3], witness["distinguishing_input"]
    refute_equal witness["output_a"], witness["output_b"]
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
    replay = cli("correspond", "--impl-file", @impl)
    assert_equal "matched_on_probes", replay["status"], replay.inspect
    assert_equal false, replay["impl_correspondence_verified"]
    File.write(@impl, "class Cost; def self.price(n) = 0; end")
    bad = cli("correspond", "--impl-file", @impl)
    assert_equal "counterexample", bad["status"], bad.inspect
    assert_equal 0, bad.dig("counterexample", "observed")
    assert_equal false, doc["normative_approved"]
  end

  def test_be_zero_and_negated_positive_keep_integer_bounds
    File.write(@impl, "class Cost; def self.price(n) = 0; end")
    path = File.join(@dir, "zero_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "requires zero" do
          expect(Cost.price(3)).to be_zero
        end

        it "rejects positivity" do
          expect(Cost.price(3)).not_to be_positive
        end
      end
    SPEC
    assert_equal true, 0.zero?
    refute_equal true, 0.positive?
    cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    assert_equal "bounds", doc["domain"]
    assert_equal 0, cli("ask", "--input", "[3]")["answer"]
    refute_equal 1, cli("ask", "--input", "[3]")["answer"]
    File.write(@impl, "class Cost; def self.price(n) = 1; end")
    bad = cli("correspond", "--impl-file", @impl)
    assert_equal "counterexample", bad["status"], bad.inspect
    assert_equal 1, bad.dig("counterexample", "observed")
  end

  def test_be_between_generates_bounds_without_treating_two_as_specified
    File.write(@impl, "class Cost; def self.price(n) = 2; end")
    path = File.join(@dir, "between_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "keeps the price in band" do
          expect(Cost.price(3)).to be_between(1, 3)
        end

        it "rejects an out of band claim" do
          expect(Cost.price(3)).to be_between(4, 6)
        end
      end
    SPEC
    assert_equal true, 1 <= 2 && 2 <= 3
    refute_equal true, 4 <= 2 && 2 <= 6
    extracted = cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    inside = extracted["expectations"].find { |row| row.dig("expected_value", "min") == 1 }
    outside = extracted["expectations"].find { |row| row.dig("expected_value", "min") == 4 }
    assert_equal "extracted", inside["extraction_status"]
    assert_equal "passed", inside["execution_status"]
    assert_equal 2, inside["observed_value"]
    refute_equal "passed", outside["execution_status"]

    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    refute_equal "missing_example", doc["status"]
    assert_equal "bounds", doc["domain"]
    refute_equal "lookup", doc["domain"]
    refute_equal "polynomial", doc["domain"]
    assert_equal %w[>= <=], doc["training_examples_checked"].map { |row| row["operator"] }
    assert_equal [1, 3], doc["training_examples_checked"].map { |row| row["output"] }
    refute_equal [2, 2], doc["training_examples_checked"].map { |row| row["output"] }
    assert_equal [1, 3], doc["intervals"].first.values_at("lower", "upper")
    query = cli("ask", "--input", "[3]")
    assert_nil query["answer"]
    refute_equal 2, query["answer"]
    assert_equal 2, cli("ask", "--input", "[3]", "--question-kind", "point_observation")["answer"]
    witness = cli("distinguish")
    assert_equal [3], witness["distinguishing_input"]
    refute_equal witness["output_a"], witness["output_b"]
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
    replay = cli("correspond", "--impl-file", @impl)
    assert_equal "matched_on_probes", replay["status"], replay.inspect
    assert_equal false, replay["impl_correspondence_verified"]
    File.write(@impl, "class Cost; def self.price(n) = 4; end")
    bad = cli("correspond", "--impl-file", @impl)
    assert_equal "counterexample", bad["status"], bad.inspect
    assert_equal 4, bad.dig("counterexample", "observed")
    assert_equal false, doc["normative_approved"]
  end

  def test_exclusive_be_between_keeps_open_integer_bounds
    File.write(@impl, "class Cost; def self.price(n) = 2; end")
    path = File.join(@dir, "exclusive_between_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "keeps the price strictly inside" do
          expect(Cost.price(3)).to be_between(1, 3).exclusive
        end

        it "rejects an inclusive endpoint claim" do
          expect(1).to be_between(1, 3).exclusive
        end
      end
    SPEC
    assert_equal true, 1 < 2 && 2 < 3
    refute_equal true, 1 < 1 && 1 < 3
    extracted = cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    exclusive = extracted["expectations"].find { |row| row.dig("expected_value", "exclusive") == true && row["observed_value"] == 2 }
    endpoint = extracted["expectations"].find { |row| row["observed_value"] == 1 }
    assert_equal "passed", exclusive["execution_status"]
    refute_equal "passed", endpoint["execution_status"]

    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    assert_equal "bounds", doc["domain"]
    assert_equal %w[> <], doc["training_examples_checked"].map { |row| row["operator"] }
    assert_equal [1, 3], doc["training_examples_checked"].map { |row| row["output"] }
    refute_equal [2], doc["training_examples_checked"].map { |row| row["output"] }
    assert_equal [2, 2], doc["intervals"].first.values_at("lower", "upper")
    assert_equal 2, cli("ask", "--input", "[3]")["answer"]
    File.write(@impl, "class Cost; def self.price(n) = 1; end")
    bad = cli("correspond", "--impl-file", @impl)
    assert_equal "counterexample", bad["status"], bad.inspect
    assert_equal 1, bad.dig("counterexample", "observed")
  end

  def test_not_to_be_between_and_string_between_stay_unspecified
    File.write(@impl, "class Cost; def self.price(n) = 0; end")
    path = File.join(@dir, "negated_between_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "rejects the closed band" do
          expect(Cost.price(3)).not_to be_between(1, 3)
        end
      end
    SPEC
    assert_equal true, !(1 <= 0 && 0 <= 3)
    refute_equal true, 1 <= 0 && 0 <= 3
    cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    negated = cli("generalize")
    refute_equal "candidates_generated", negated["status"]
    refute_equal "lookup", negated["domain"]
    assert_equal "missing_example", negated["status"]
    refute_equal 0, negated.dig("training_examples_checked", 0, "output")
    assert_equal false, negated["normative_approved"]

    File.write(@impl, 'class Cost; def self.price(n) = "b"; end')
    string_path = File.join(@dir, "string_between_spec.rb")
    File.write(string_path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "keeps a string in band" do
          expect(Cost.price(3)).to be_between("a", "c")
        end
      end
    SPEC
    assert_equal true, "a" <= "b" && "b" <= "c"
    refute_equal true, "a" <= "d" && "d" <= "c"
    cli("extract", "--spec", string_path, "--class", "Cost", "--method", "price")
    strings = cli("generalize")
    refute_equal "candidates_generated", strings["status"]
    refute_equal "bounds", strings["domain"]
    refute_equal "lookup", strings["domain"]
    assert_equal false, strings["normative_approved"]
  end

  def test_integer_be_within_generates_bounds_without_treating_eleven_as_specified
    File.write(@impl, "class Cost; def self.price(n) = 11; end")
    path = File.join(@dir, "within_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "stays near ten" do
          expect(Cost.price(3)).to be_within(1).of(10)
        end

        it "rejects a farther claim" do
          expect(Cost.price(3)).to be_within(1).of(20)
        end
      end
    SPEC
    assert_equal true, (11 - 10).abs <= 1
    refute_equal true, (11 - 20).abs <= 1
    extracted = cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    near = extracted["expectations"].find { |row| row.dig("expected_value", "expected") == 10 }
    far = extracted["expectations"].find { |row| row.dig("expected_value", "expected") == 20 }
    assert_equal "extracted", near["extraction_status"]
    assert_equal "passed", near["execution_status"]
    assert_equal 11, near["observed_value"]
    refute_equal "passed", far["execution_status"]

    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    refute_equal "missing_example", doc["status"]
    assert_equal "bounds", doc["domain"]
    refute_equal "lookup", doc["domain"]
    refute_equal "polynomial", doc["domain"]
    assert_equal %w[>= <=], doc["training_examples_checked"].map { |row| row["operator"] }
    assert_equal [9, 11], doc["training_examples_checked"].map { |row| row["output"] }
    refute_equal [11, 11], doc["training_examples_checked"].map { |row| row["output"] }
    assert_equal [9, 11], doc["intervals"].first.values_at("lower", "upper")
    query = cli("ask", "--input", "[3]")
    assert_nil query["answer"]
    refute_equal 11, query["answer"]
    assert_equal 11, cli("ask", "--input", "[3]", "--question-kind", "point_observation")["answer"]
    witness = cli("distinguish")
    assert_equal [3], witness["distinguishing_input"]
    refute_equal witness["output_a"], witness["output_b"]
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
    replay = cli("correspond", "--impl-file", @impl)
    assert_equal "matched_on_probes", replay["status"], replay.inspect
    assert_equal false, replay["impl_correspondence_verified"]
    File.write(@impl, "class Cost; def self.price(n) = 12; end")
    bad = cli("correspond", "--impl-file", @impl)
    assert_equal "counterexample", bad["status"], bad.inspect
    assert_equal 12, bad.dig("counterexample", "observed")
    assert_equal false, doc["normative_approved"]
  end

  def test_be_eq_pins_the_specified_integer_without_using_a_failed_claim
    File.write(@impl, "class Cost; def self.price(n) = 1; end")
    path = File.join(@dir, "be_eq_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "pins the price" do
          expect(Cost.price(3)).to be == 1
        end

        it "rejects a wrong pin" do
          expect(Cost.price(3)).to be == 2
        end
      end
    SPEC
    assert_equal true, 1 == 1
    refute_equal true, 1 == 2
    extracted = cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    pinned = extracted["expectations"].find { |row| row["expected_value"] == 1 }
    wrong = extracted["expectations"].find { |row| row["expected_value"] == 2 }
    assert_equal "extracted", pinned["extraction_status"]
    assert_equal "passed", pinned["execution_status"]
    assert_equal "==", pinned.dig("matcher", "name")
    refute_equal "passed", wrong["execution_status"]

    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    refute_equal "missing_example", doc["status"]
    refute_equal "lookup", doc["domain"]
    assert_equal [1], doc["training_examples_checked"].map { |row| row["output"] }
    refute_equal [2], doc["training_examples_checked"].map { |row| row["output"] }
    assert_equal 1, cli("ask", "--input", "[3]")["answer"]
    refute_equal 2, cli("ask", "--input", "[3]")["answer"]
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
    assert_equal false, doc["normative_approved"]
  end

  def test_not_to_be_eq_excludes_the_rejected_integer
    File.write(@impl, "class Cost; def self.price(n) = 2; end")
    path = File.join(@dir, "not_be_eq_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "rejects one" do
          expect(Cost.price(3)).not_to be == 1
        end
      end
    SPEC
    assert_equal true, !(2 == 1)
    refute_equal true, 2 == 1
    cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    refute_equal "missing_example", doc["status"]
    assert_equal "bounds", doc["domain"]
    assert_equal ["!="], doc["training_examples_checked"].map { |row| row["operator"] }
    assert_equal [1], doc["training_examples_checked"].map { |row| row["output"] }
    refute_equal [2], doc["training_examples_checked"].map { |row| row["output"] }
    assert_nil cli("ask", "--input", "[3]")["answer"]
    refute_equal 2, cli("ask", "--input", "[3]")["answer"]
    assert_equal false, doc["normative_approved"]
  end

  def test_not_to_be_within_and_percent_within_stay_unspecified
    File.write(@impl, "class Cost; def self.price(n) = 12; end")
    path = File.join(@dir, "negated_within_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "rejects the nearby band" do
          expect(Cost.price(3)).not_to be_within(1).of(10)
        end
      end
    SPEC
    assert_equal true, (12 - 10).abs > 1
    refute_equal true, (12 - 10).abs <= 1
    cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    negated = cli("generalize")
    refute_equal "candidates_generated", negated["status"]
    refute_equal "lookup", negated["domain"]
    assert_equal "missing_example", negated["status"]
    refute_equal 12, negated.dig("training_examples_checked", 0, "output")
    assert_equal false, negated["normative_approved"]
  end

  def test_integer_percent_within_generates_bounds_without_treating_ten_as_specified
    File.write(@impl, "class Cost; def self.price(n) = 10; end")
    percent_path = File.join(@dir, "percent_within_spec.rb")
    File.write(percent_path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "stays within ten percent" do
          expect(Cost.price(3)).to be_within(10).percent_of(10)
        end
      end
    SPEC
    assert_equal true, (10 - 10).abs * 100 <= 10 * 10
    assert_equal true, (11 - 10).abs * 100 <= 10 * 10
    refute_equal true, (12 - 10).abs * 100 <= 10 * 10
    extracted = cli("extract", "--spec", percent_path, "--class", "Cost", "--method", "price")
    row = extracted.fetch("expectations").first
    assert_equal "percent_of", row.dig("matcher", "modifier")
    assert_equal "passed", row["execution_status"]
    assert_equal 10, row["observed_value"]
    percent = cli("generalize")
    assert_equal "candidates_generated", percent["status"]
    refute_equal "missing_example", percent["status"]
    assert_equal "bounds", percent["domain"]
    refute_equal "lookup", percent["domain"]
    assert_equal %w[>= <=], percent["training_examples_checked"].map { |item| item["operator"] }
    assert_equal [9, 11], percent["training_examples_checked"].map { |item| item["output"] }
    refute_equal [10, 10], percent["training_examples_checked"].map { |item| item["output"] }
    assert_equal [9, 11], percent["intervals"].first.values_at("lower", "upper")
    query = cli("ask", "--input", "[3]")
    assert_nil query["answer"]
    refute_equal 10, query["answer"]
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
    replay = cli("correspond", "--impl-file", @impl)
    assert_equal "matched_on_probes", replay["status"], replay.inspect
    File.write(@impl, "class Cost; def self.price(n) = 11; end")
    nearby = cli("correspond", "--impl-file", @impl)
    assert_equal "matched_on_probes", nearby["status"], nearby.inspect
    File.write(@impl, "class Cost; def self.price(n) = 12; end")
    bad = cli("correspond", "--impl-file", @impl)
    assert_equal "counterexample", bad["status"], bad.inspect
    assert_equal false, percent["normative_approved"]

    File.write(@impl, "class Cost; def self.price(n) = 10.0; end")
    float_path = File.join(@dir, "float_percent_spec.rb")
    File.write(float_path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "stays within ten percent" do
          expect(Cost.price(3)).to be_within(10).percent_of(10)
        end
      end
    SPEC
    cli("extract", "--spec", float_path, "--class", "Cost", "--method", "price")
    floated = cli("generalize")
    refute_equal "candidates_generated", floated["status"]
    refute_equal "bounds", floated["domain"]
    assert_equal "missing_example", floated["status"]

    File.write(@impl, "class Cost; def self.price(n) = 12; end")
    not_path = File.join(@dir, "not_percent_spec.rb")
    File.write(not_path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "is outside the percent band" do
          expect(Cost.price(3)).not_to be_within(10).percent_of(10)
        end
      end
    SPEC
    cli("extract", "--spec", not_path, "--class", "Cost", "--method", "price")
    negated_percent = cli("generalize")
    refute_equal "candidates_generated", negated_percent["status"]
    assert_equal "missing_example", negated_percent["status"]
  end
end
