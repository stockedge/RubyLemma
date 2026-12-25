# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "tmpdir"
require "fileutils"

class ParityWorkflowTest < Minitest::Test
  CLI = File.expand_path("../tools/spec_workflow.rb", __dir__)

  def setup
    @dir = Dir.mktmpdir
    @state = File.join(@dir, "state.json")
    @impl = File.join(@dir, "cost.rb")
    File.write(@impl, "class Cost; def self.price(n) = 9; end")
  end

  def teardown
    FileUtils.remove_entry(@dir)
  end

  def cli(*args)
    out, error, status = Open3.capture3(RbConfig.ruby, CLI, *args, "--state", @state)
    assert status.success?, error
    JSON.parse(out)
  end

  def test_be_odd_generates_parity_candidates_without_treating_nine_as_specified
    path = File.join(@dir, "odd_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "requires an odd price" do
          expect(Cost.price(3)).to be_odd
        end

        it "rejects an even claim on the observed price" do
          expect(Cost.price(3)).to be_even
        end
      end
    SPEC
    assert_equal true, 9.odd?
    refute_equal true, 9.even?
    extracted = cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    odd = extracted["expectations"].find { |row| row.dig("matcher", "name") == "be_odd" }
    even = extracted["expectations"].find { |row| row.dig("matcher", "name") == "be_even" }
    assert_equal "extracted", odd["extraction_status"]
    assert_equal "passed", odd["execution_status"]
    assert_equal 9, odd["observed_value"]
    refute_equal "passed", even["execution_status"]

    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    refute_equal "missing_example", doc["status"]
    assert_equal "parity", doc["domain"]
    refute_equal "lookup", doc["domain"]
    refute_equal "polynomial", doc["domain"]
    assert_equal ["odd"], doc["training_examples_checked"].map { |row| row["output"] }
    refute_equal [9], doc["training_examples_checked"].map { |row| row["output"] }
    query = cli("ask", "--input", "[3]")
    assert_nil query["answer"]
    refute_equal 9, query["answer"]
    assert_equal 9, cli("ask", "--input", "[3]", "--question-kind", "point_observation")["answer"]
    witness = cli("distinguish")
    assert_equal [3], witness["distinguishing_input"]
    refute_equal witness["output_a"], witness["output_b"]
    assert_equal true, witness["output_a"].odd?
    assert_equal true, witness["output_b"].odd?
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
    replay = cli("correspond", "--impl-file", @impl)
    assert_equal "matched_on_probes", replay["status"], replay.inspect
    assert_equal false, replay["impl_correspondence_verified"]
    File.write(@impl, "class Cost; def self.price(n) = 8; end")
    bad = cli("correspond", "--impl-file", @impl)
    assert_equal "counterexample", bad["status"], bad.inspect
    assert_equal 8, bad.dig("counterexample", "observed")
    assert_equal false, doc["normative_approved"]
    assert_equal "unsupported", cli("ask", "--input", "[4]")["status"]
  end

  def test_not_to_be_odd_keeps_even_constraint
    File.write(@impl, "class Cost; def self.price(n) = 8; end")
    path = File.join(@dir, "even_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "rejects odd prices" do
          expect(Cost.price(3)).not_to be_odd
        end
      end
    SPEC
    assert_equal true, 8.even?
    refute_equal true, 8.odd?
    cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    assert_equal "parity", doc["domain"]
    assert_equal ["even"], doc["training_examples_checked"].map { |row| row["output"] }
    assert_nil cli("ask", "--input", "[3]")["answer"]
    refute_equal 8, cli("ask", "--input", "[3]")["answer"]
    File.write(@impl, "class Cost; def self.price(n) = 9; end")
    bad = cli("correspond", "--impl-file", @impl)
    assert_equal "counterexample", bad["status"], bad.inspect
    assert_equal 9, bad.dig("counterexample", "observed")
  end

  def test_eq_and_be_odd_keep_the_pinned_odd_value
    path = File.join(@dir, "mixed_odd_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "pins an odd price" do
          expect(Cost.price(0)).to eq(9)
          expect(Cost.price(1)).to eq(9)
          expect(Cost.price(3)).to eq(9)
          expect(Cost.price(3)).to be_odd
        end

        it "rejects an even claim on the observed price" do
          expect(Cost.price(3)).to be_even
        end
      end
    SPEC
    assert_equal true, 9 == 9 && 9.odd?
    refute_equal true, 9.even?
    extracted = cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    eq = extracted["expectations"].find { |row| row.dig("matcher", "name") == "eq" }
    odd = extracted["expectations"].find { |row| row.dig("matcher", "name") == "be_odd" }
    even = extracted["expectations"].find { |row| row.dig("matcher", "name") == "be_even" }
    assert_equal "passed", eq["execution_status"]
    assert_equal "passed", odd["execution_status"]
    refute_equal "passed", even["execution_status"]

    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    refute_equal "contradictory_expectations", doc["status"]
    refute_equal "parity", doc["domain"]
    refute_equal "lookup", doc["domain"]
    assert_equal [9, 9, 9], doc["training_examples_checked"].map { |row| row["output"] }
    refute_includes doc["training_examples_checked"].map { |row| row["output"] }, "odd"
    refute_includes doc["training_examples_checked"].map { |row| row["output"] }, true
    assert_equal 9, cli("ask", "--input", "[3]")["answer"]
    refute_nil cli("ask", "--input", "[3]")["answer"]
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
    replay = cli("correspond", "--impl-file", @impl)
    assert_equal "matched_on_probes", replay["status"], replay.inspect
    assert_equal false, replay["impl_correspondence_verified"]
    File.write(@impl, "class Cost; def self.price(n) = 8; end")
    bad = cli("correspond", "--impl-file", @impl)
    assert_equal "counterexample", bad["status"], bad.inspect
    assert_equal 8, bad.dig("counterexample", "observed")
    assert_equal false, doc["normative_approved"]
  end

  def test_be_odd_and_finite_within_exclude_the_even_interior
    path = File.join(@dir, "odd_within_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "keeps an odd nearby price" do
          expect(Cost.price(3)).to be_odd
          expect(Cost.price(3)).to be_within(1).of(10)
        end
      end
    SPEC
    assert_equal true, 9.odd? && (9 - 10).abs <= 1
    refute_equal true, 10.odd?
    extracted = cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    odd = extracted["expectations"].find { |row| row.dig("matcher", "name") == "be_odd" }
    within = extracted["expectations"].find { |row| row.dig("matcher", "name") == "be_within" }
    assert_equal "passed", odd["execution_status"]
    assert_equal "passed", within["execution_status"]

    doc = cli("generalize")
    assert_equal "candidates_generated", doc["status"]
    refute_equal "unsupported_input", doc["status"]
    assert_equal "bounds", doc["domain"]
    refute_equal "parity", doc["domain"]
    refute_equal "lookup", doc["domain"]
    assert_equal [9, 11], doc["intervals"].first.values_at("lower", "upper")
    assert_equal [10], doc["intervals"].first["excluded"]
    query = cli("ask", "--input", "[3]")
    assert_nil query["answer"]
    refute_equal 9, query["answer"]
    assert_equal 9, cli("ask", "--input", "[3]", "--question-kind", "point_observation")["answer"]
    witness = cli("distinguish")
    assert_equal [9, 11].sort, [witness["output_a"], witness["output_b"]].sort
    assert_equal "lean_checked", cli("subsumption", "--check")["status"]
    replay = cli("correspond", "--impl-file", @impl)
    assert_equal "matched_on_probes", replay["status"], replay.inspect
    assert_equal false, replay["impl_correspondence_verified"]
    File.write(@impl, "class Cost; def self.price(n) = 10; end")
    bad = cli("correspond", "--impl-file", @impl)
    assert_equal "counterexample", bad["status"], bad.inspect
    assert_equal 10, bad.dig("counterexample", "observed")
    assert_equal false, doc["normative_approved"]
  end

  def test_be_odd_and_unbounded_positive_stay_unsupported
    path = File.join(@dir, "odd_positive_spec.rb")
    File.write(path, <<~SPEC)
      require_relative "cost"
      RSpec.describe Cost do
        it "keeps a positive odd price" do
          expect(Cost.price(3)).to be_odd
          expect(Cost.price(3)).to be_positive
        end
      end
    SPEC
    assert_equal true, 9.odd? && 9.positive?
    refute_equal true, 8.odd?
    cli("extract", "--spec", path, "--class", "Cost", "--method", "price")
    doc = cli("generalize")
    refute_equal "candidates_generated", doc["status"]
    assert_equal "unsupported_input", doc["status"]
    refute_equal "lookup", doc["domain"]
    assert_equal false, doc["normative_approved"]
  end
end
