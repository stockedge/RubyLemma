# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"

class PredicateWorkflowTest < Minitest::Test
  CLI = File.expand_path("../tools/spec_workflow.rb", __dir__)

  def with_state
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      yield dir
    end
  end

  def run_cli(*args)
    out, err, status = Open3.capture3(RbConfig.ruby, CLI, *args, "--state", @state)
    assert status.success?, err
    JSON.parse(out)
  end

  def examples(rows)
    inputs = rows.map { |input, output| { input: input, output: output } }
    run_cli("generalize", "--domain", "predicate", "--training-examples", inputs.to_json)
  end

  def ask(*args)
    run_cli("ask", "--input", args.to_json)
  end

  def test_infers_mixed_boolean_and_integer_policy_from_minitest_and_checks_native_replay
    with_state do |dir|
      impl = File.join(dir, "release.rb")
      File.write(impl, <<~APP)
        class Release
          def self.allowed?(blocked, owner, count)
            !blocked && (owner || count <= 5)
          end
        end
      APP
      path = File.join(dir, "release_test.rb")
      File.write(path, <<~TEST)
        require "minitest/autorun"
        require_relative "release"
        class ReleaseTest < Minitest::Test
          def test_decisions
            [[false,false,5,true], [false,false,6,false], [false,true,5,true], [false,true,6,true],
             [true,false,5,false], [true,false,6,false], [true,true,5,false], [true,true,6,false]].each do |blocked, owner, count, expected|
              assert_equal expected, Release.allowed?(blocked, owner, count)
            end
          end
        end
      TEST
      run_cli("extract", "--minitest", path, "--class", "Release", "--method", "allowed?")
      doc = run_cli("generalize")
      assert_equal "predicate", doc["domain"]
      assert_equal %w[boolean boolean integer], doc["argument_types"]
      assert_equal 8, doc.fetch("training_examples_checked").size
      assert_equal 1, doc["candidates"].size
      assert_equal true, ask(false, true, 200)["answer"]
      assert_equal false, ask(true, true, -10)["answer"]
      assert_equal "underspecified", ask(false, false, 3)["status"]
      assert_equal "unsupported", ask(0, false, 3)["status"]
      point = run_cli("ask", "--input", "[true,true,6]", "--question-kind", "point_observation")
      assert_equal "observed_for_this_input_only", point["status"]
      assert_equal false, point["answer"]
      proof = run_cli("subsumption", "--check")
      assert_equal "lean_checked", proof["status"], proof.inspect
      assert_equal 8, proof["checked_assertions"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "lean_model_proved", replay.dig("implementation_model", "status"), replay.dig("implementation_model", "diagnostic").to_s
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, File.read(impl).sub("count <= 5", "count <= 6"))
      mutation = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mutation["status"]
      assert_equal [false, false, 6], mutation.dig("counterexample", "input")
    end
  end

  def test_resolves_rspec_negation_without_confusing_false_and_missing
    with_state do |dir|
      path = File.join(dir, "pair_spec.rb")
      File.write(path, <<~SPEC)
        class Pair
          def self.valid?(a, b) = a != b
        end
        RSpec.describe Pair do
          it "compares two flags" do
            expect(Pair.valid?(false, false)).not_to eq(true)
            expect(Pair.valid?(true, false)).to eq(true)
            expect(Pair.valid?(false, true)).not_to eq(false)
            expect(Pair.valid?(true, true)).to eq(false)
          end
        end
      SPEC
      run_cli("extract", "--spec", path, "--class", "Pair", "--method", "valid?")
      result = run_cli("generalize")
      assert_equal "predicate", result["domain"]
      assert_equal [false, true, true, false], result["training_examples_checked"].map { |row| row["output"] }
      assert_equal true, ask(false, true)["answer"]
      assert_equal false, ask(true, true)["answer"]
    end
  end

  def test_detects_unobserved_threshold_and_correlated_features
    with_state do
      doc = examples([[[false, 10], true], [[false, 20], false], [[true, 10], false], [[true, 20], false]])
      assert_operator doc["candidates"].size, :>=, 2
      witness = run_cli("distinguish")
      assert_equal "distinguishing_input_found", witness["status"]
      flag, value = witness["distinguishing_input"]
      assert_equal false, flag
      assert_includes 11..19, value
      assert_nil ask(false, 15)["answer"]
      assert_equal false, ask(true, 15)["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      correlated = examples([[[false, false], false], [[true, true], true]])
      assert_equal 2, correlated["candidates"].size
      assert_nil ask(false, true)["answer"]
      refute_equal(*run_cli("distinguish")["distinguishing_input"])
    end
  end

  def test_missing_contradictory_or_mistyped_observations_never_default_to_the_amount_demo
    with_state do
      assert_equal "missing_example", examples([])["status"]
      assert_equal "unsupported_input", examples([[[true], false], [[1], true]])["status"]
      assert_equal "unsupported", ask(1)["status"]
      assert_equal "contradictory_expectations", examples([[[true], false], [[true], true]])["status"]
      assert_equal "contradictory", ask(true)["status"]
      assert_equal "insufficient_evidence", examples([[[true], false]])["status"]
      assert_equal "unsupported", ask(false)["status"]
    end
  end
  def test_non_boolean_truthiness_is_outside_the_typed_model
    require_relative "../lib/rails_formal/ruby_integer_model"
    source = "class Access; def self.allow(n, flag) = n && flag; end"
    model = RailsFormal::RubyIntegerModel.new(source, "Access", "allow", 2, "candidate", predicate_types: %w[integer boolean])
    assert_equal "unsupported", model.report["status"]
    assert_empty model.probes
  end

  def test_role_witness_and_string_literal_roundtrip
    with_state do |dir|
      role = '管理者"\#{raise}' + "\n"
      doc = examples([[[role], true], [["staff"], false]])
      assert_equal 2, doc["candidates"].size
      witness = run_cli("distinguish").fetch("distinguishing_input")
      refute_includes [role, "staff"], witness.first
      assert_nil ask(*witness)["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      impl = File.join(dir, "access.rb")
      File.write(impl, "class Access; def self.allow(role); role == #{role.dump}; end; end")
      path = File.join(dir, "access_spec.rb")
      File.write(path, <<~SPEC)
        require_relative "access"
        RSpec.describe Access do
          it "checks roles" do
            [[#{role.dump}, true], ["staff", false], ["guest", false]].each do |role, expected|
              expect(Access.allow(role)).to eq(expected)
            end
            expect(Access.allow(:staff)).to eq(false)
          end
        end
      SPEC
      run_cli("extract", "--spec", path, "--class", "Access", "--method", "allow")
      artifact = run_cli("generalize")
      assert_equal 1, artifact.fetch("excluded_symbol_evidence_ids").size
      assert_equal [[role], ["staff"], ["guest"]], artifact["training_examples_checked"].map { |r| r["input"] }
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "lean_model_proved", replay.dig("implementation_model", "status"), replay.dig("implementation_model", "diagnostic").to_s
      hidden = "特別許可-70861"
      File.write(impl, "class Access; def self.allow(role) = role == #{role.dump} || role == #{hidden.dump}; end")
      failed = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", failed["status"]
      assert_equal [hidden], failed.dig("counterexample", "input")
      assert_equal false, failed.dig("counterexample", "expected")
      assert_equal true, failed.dig("counterexample", "observed")
    end
  end

  def test_recovers_argument_comparison_instead_of_memorizing_the_limit
    with_state do |dir|
      impl = File.join(dir, "quota.rb")
      File.write(impl, "class Quota; def self.fits?(requested, available) = requested <= available; end")
      path = File.join(dir, "quota_test.rb")
      File.write(path, <<~APP)
        require "minitest/autorun"
        require_relative "quota"
        class QuotaTest < Minitest::Test
          def test_boundaries
            [[2, 1, false], [2, 2, true], [1, 2, true], [9, 8, false], [9, 9, true], [8, 9, true]].each do |a,b,expected|
              assert_equal expected, Quota.fits?(a,b)
            end
          end
        end
      APP
      run_cli("extract", "--minitest", path, "--class", "Quota", "--method", "fits?")
      doc = run_cli("generalize")
      assert_equal ["(if x1 <= x2 then true else false)"], doc["candidates"].map { |c| c["postcondition_expr"] }
      assert_equal false, ask(1_000_001, 1_000_000)["answer"]
      assert_equal true, ask(-8, -8)["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "lean_model_proved", replay.dig("implementation_model", "status"), replay.dig("implementation_model", "diagnostic").to_s
      File.write(impl, File.read(impl).sub("<=", "<"))
      mismatch = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mismatch["status"]
      assert_equal [2, 2], mismatch.dig("counterexample", "input")
    end
  end

  def test_fixed_threshold_and_argument_comparison_are_distinct_hypotheses
    with_state do
      doc = examples([[[4, 5], true], [[5, 5], true], [[6, 5], false]])
      assert_equal 2, doc["candidates"].size
      assert_nil ask(6, 7)["answer"]
      witness = run_cli("distinguish").fetch("distinguishing_input")
      x, y = witness
      refute_equal x <= 5, x <= y
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
    end
  end

  def test_enumerates_all_tied_one_comparison_rules
    with_state do
      doc = examples([[[4, 5, 5], true], [[5, 5, 5], true], [[6, 5, 5], false]])
      assert_equal 3, doc["candidates"].size
      assert_nil ask(6, 7, 5)["answer"]
      assert_nil ask(6, 5, 7)["answer"]
      assert_equal true, ask(4, 4, 5)["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
    end
  end

  def test_disambiguation_appends_examples_without_promoting_them_to_observations
    with_state do
      examples([[[4, 5], true], [[5, 5], true], [[6, 5], false]])
      row = { "input" => [6, 7], "output" => true }
      doc = run_cli("generalize", "--extra-example", row.to_json)
      assert_equal 4, doc["training_examples_checked"].size
      assert_equal 1, doc["candidates"].size
      assert_equal true, ask(9, 10)["answer"]
      point = run_cli("ask", "--question-kind", "point_observation", "--input", "[6,7]")
      assert_equal "unsupported", point["status"]
      invalid = run_cli("generalize", "--extra-example", row.merge("input" => [6, "seven"]).to_json)
      assert_equal "unsupported_input", invalid["status"]
      assert_equal true, ask(9, 10)["answer"]
      conflict = run_cli("generalize", "--extra-example", row.merge("output" => false).to_json)
      assert_equal "contradictory_expectations", conflict["status"]
      assert_equal 5, conflict["training_examples_checked"].map { |r| r["evidence_id"] }.uniq.size
    end
  end

  def test_rspec_pair_rejects_refinement_after_source_changes
    with_state do |dir|
      path = File.join(dir, "capacity_spec.rb")
      File.write(path, <<~SPEC)
        class Capacity
          def self.permits?(n, max) = n <= max
        end
        RSpec.describe Capacity do
          it "checks the bound" do
            expect(Capacity.permits?(4, 5)).to eq(true)
            expect(Capacity.permits?(5, 5)).to eq(true)
            expect(Capacity.permits?(6, 5)).to eq(false)
          end
        end
      SPEC
      run_cli("extract", "--spec", path, "--class", "Capacity", "--method", "permits?")
      assert_equal 2, run_cli("generalize")["candidates"].size
      assert_equal 4, run_cli("generalize", "--extra-example", '{"input":[6,7],"output":true}')["training_examples_checked"].size
      previous = JSON.parse(File.read(@state))
      File.open(path, "a") { |f| f.puts "# modified" }
      assert_equal "evidence_stale", run_cli("generalize", "--extra-example", '{"input":[8,7],"output":false}')["status"]
      assert_equal previous["stages"]["generalize"], JSON.parse(File.read(@state))["stages"]["generalize"]
    end
  end
end
