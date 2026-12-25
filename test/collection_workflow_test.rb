# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"

class CollectionWorkflowTest < Minitest::Test
  CLI = File.expand_path("../tools/spec_workflow.rb", __dir__)

  def run_cli(*args, expect_success: true)
    out, err, status = Open3.capture3(RbConfig.ruby, CLI, *args, "--state", @state)
    assert status.success?, err if expect_success
    JSON.parse(out)
  end

  def write_tags_app(dir, spec_body)
    impl = File.join(dir, "tags.rb")
    File.write(impl, <<~RUBY)
      class Tags
        def self.for(code) = code == 1 ? [2, 1] : [9]
      end
    RUBY
    spec = File.join(dir, "tags_spec.rb")
    File.write(spec, <<~RUBY)
      require_relative "tags"
      RSpec.describe Tags do
        it "records collection expectations" do
          #{spec_body}
        end
      end
    RUBY
    [impl, spec]
  end

  def test_contain_exactly_does_not_treat_observed_order_as_specified
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      _impl, spec = write_tags_app(dir, <<~SPEC)
        expect(Tags.for(1)).to contain_exactly(1, 2)
        expect(Tags.for(0)).to contain_exactly(9)
      SPEC
      extract = run_cli("extract", "--extended", "--spec", spec, "--class", "Tags", "--method", "for")
      rows = extract.fetch("expectations")
      perm = rows.find { |row| row.dig("operation", "args") == [1] }
      independent = [2, 1]
      assert_equal true, independent.tally == [1, 2].tally
      refute_equal [1, 2], independent
      assert_equal "extracted", perm["extraction_status"]
      assert_equal [1, 2], perm["expected_value"]
      assert_equal [2, 1], perm["observed_value"]
      assert_equal "passed", perm["execution_status"]

      gen = run_cli("generalize")
      assert_equal "collection", gen["domain"]
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal false, gen["normative_approved"]
      assert_operator gen.fetch("surviving_candidate_ids").size, :>=, 2

      dist = run_cli("distinguish")
      refute_equal "unique_on_observed_inputs", dist["status"]
      assert_equal "order_underspecified", dist["status"]

      observed = run_cli("ask", "--input", "[1]")
      assert_equal "underspecified", observed["status"]
      assert_nil observed["answer"]
      refute_equal [2, 1], observed["answer"]
      outputs = observed.fetch("candidate_outputs").map { |row| row["output"] }
      assert_includes outputs, [2, 1]
      assert_includes outputs, [1, 2]

      unseen = run_cli("ask", "--input", "[99]")
      refute_equal "underspecified", unseen["status"]
      assert_nil unseen["answer"]
      refute_equal [2, 1], unseen["answer"]

      correspond = run_cli("correspond", "--impl-file", _impl, "--impl-class", "Tags", "--impl-method", "for",
                           expect_success: false)
      refute_equal "matched_on_probes", correspond["status"]
      assert_equal "blocked_underspecified", correspond["status"]
    end
  end

  def test_ordered_equality_pins_order_and_rejects_a_failed_collection
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl, spec = write_tags_app(dir, <<~SPEC)
        expect(Tags.for(1)).to contain_exactly(1, 2)
        expect(Tags.for(1)).to eq([2, 1])
        expect(Tags.for(0)).to eq([9])
      SPEC
      run_cli("extract", "--extended", "--spec", spec, "--class", "Tags", "--method", "for")
      gen = run_cli("generalize")
      assert_equal "collection", gen["domain"]
      assert_equal "candidates_generated", gen["status"]
      assert_equal 1, gen.fetch("surviving_candidate_ids").size
      assert_equal false, gen["normative_approved"]

      observed = run_cli("ask", "--input", "[1]")
      assert_equal [2, 1], observed["answer"]
      refute_equal [1, 2], observed["answer"]

      correspond = run_cli("correspond", "--impl-file", impl, "--impl-class", "Tags", "--impl-method", "for")
      assert_equal "matched_on_probes", correspond["status"]
      assert_equal false, correspond["impl_correspondence_verified"]

      mutated = File.join(dir, "mutated_tags.rb")
      File.write(mutated, File.read(impl).sub("[2, 1]", "[1, 2, 3]"))
      bad = run_cli("correspond", "--impl-file", mutated, "--impl-class", "Tags", "--impl-method", "for",
                    expect_success: false)
      assert_equal "counterexample", bad["status"]
      refute_equal "matched_on_probes", bad["status"]
    end

    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      _impl, spec = write_tags_app(dir, "expect(Tags.for(1)).to contain_exactly(1, 2, 3)")
      extract = run_cli("extract", "--extended", "--spec", spec, "--class", "Tags", "--method", "for")
      row = extract.fetch("expectations").find { |item| item.dig("matcher", "name") == "contain_exactly" }
      independent = [2, 1]
      refute_equal true, independent.tally == [1, 2, 3].tally
      assert_equal [1, 2, 3], row["expected_value"]
      assert_equal [2, 1], row["observed_value"]
      assert_equal "failed", row["execution_status"]
      gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", gen["status"]
      assert_equal "missing_example", gen["status"]
    end
  end

  def test_include_does_not_treat_observed_array_as_specified_output
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      _impl, spec = write_tags_app(dir, "expect(Tags.for(1)).to include(2, 4)")
      extract = run_cli("extract", "--extended", "--spec", spec, "--class", "Tags", "--method", "for")
      row = extract.fetch("expectations").find { |item| item.dig("matcher", "name") == "include" }
      independent = [2, 1]
      assert_equal false, [2, 4].all? { |member| independent.include?(member) }
      assert_equal [2, 4], row["expected_members"]
      refute_equal 2, row["expected_members"]
      assert_equal [2, 1], row["observed_value"]
      assert_equal "failed", row["execution_status"]
      failed = run_cli("generalize", expect_success: false)
      refute_equal "lookup", failed["domain"]
      refute_equal "candidates_generated", failed["status"]
      assert_equal "missing_example", failed["status"]

      spec_ok = File.join(dir, "ok_tags_spec.rb")
      File.write(spec_ok, <<~RUBY)
        require_relative "tags"
        class Tags
          def self.for(code) = [1, 2, 4]
        end
        RSpec.describe Tags do
          it "requires both members" do
            expect(Tags.for(1)).to include(2, 4)
          end
        end
      RUBY
      extract_ok = run_cli("extract", "--extended", "--spec", spec_ok, "--class", "Tags", "--method", "for")
      present = extract_ok.fetch("expectations").find { |item| item.dig("matcher", "name") == "include" }
      independent_ok = [1, 2, 4]
      assert_equal true, [2, 4].all? { |member| independent_ok.include?(member) }
      refute_equal [2, 4], independent_ok
      assert_equal [2, 4], present["expected_members"]
      assert_equal [1, 2, 4], present["observed_value"]
      assert_equal "passed", present["execution_status"]

      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include", gen["domain"]
      refute_equal "lookup", gen["domain"]
      refute_equal "collection", gen["domain"]
      assert_equal [[2, 4]], gen["training_examples_checked"].map { |row| row["members"] }
      assert_equal [[1, 2, 4]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 2, 4]], gen["training_examples_checked"].map { |row| row["members"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal [1, 2, 4], query["answer"]
      refute_equal [2, 4], query["answer"]
      observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 2, 4], observed["answer"]
      witness = run_cli("distinguish")
      assert_equal [1], witness["distinguishing_input"]
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal true, [2, 4].all? { |member| Array(witness["output_a"]).include?(member) }
      assert_equal true, [2, 4].all? { |member| Array(witness["output_b"]).include?(member) }
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, 2, 4]; end")
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal [1, 2], bad.dig("counterexample", "observed")
      assert_equal false, gen["normative_approved"]
      assert_equal "unsupported", run_cli("ask", "--input", "[9]")["status"]
    end
  end

  def test_literal_nil_family_runs_generated_option_checker
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl, spec = write_tags_app(dir, "expect(Tags.for(1)).to contain_exactly(1, be_nil)")
      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end\n")
      extracted = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extracted.dig("expectations", 0, "execution_status")

      generated = run_cli("generalize")
      assert_equal "contain_literal_nil", generated["domain"]
      assert_equal "candidates_generated", generated["status"]

      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_operator replay["checked_output_probes"], :>=, 7

      File.write(impl, "class Tags; def self.for(code) = [1, 1]; end\n")
      counterexample = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", counterexample["status"], counterexample.inspect
      assert_equal [1, 1], counterexample.dig("counterexample", "observed")
    end
  end

  def test_falsey_family_runs_generated_option_bool_checker
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl, spec = write_tags_app(dir, "expect(Tags.for(1)).to be_falsey")
      File.write(impl, "class Tags; def self.for(code) = false; end\n")
      extracted = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extracted.dig("expectations", 0, "execution_status")
      generated = run_cli("generalize")
      assert_equal "falsey", generated["domain"]
      assert_equal "candidates_generated", generated["status"]

      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal 3, replay["checked_output_probes"]

      File.write(impl, "class Tags; def self.for(code) = true; end\n")
      counterexample = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", counterexample["status"], counterexample.inspect
      assert_equal true, counterexample.dig("counterexample", "observed")
    end
  end

  def test_literal_falsey_and_truthy_families_run_generated_adt_checkers
    cases = [
      { matcher: "be_falsey", expected: [1, false], wrong: [1, 0], domain: "contain_literal_falsey" },
      { matcher: "be_truthy", expected: [1, 0], wrong: [1, false], domain: "contain_literal_truthy" }
    ]
    Dir.mktmpdir do |root|
      cases.each_with_index do |row, index|
        dir = File.join(root, index.to_s)
        Dir.mkdir(dir)
        @state = File.join(dir, "state.json")
        impl, spec = write_tags_app(dir, "expect(Tags.for(1)).to contain_exactly(1, #{row.fetch(:matcher)})")
        File.write(impl, "class Tags; def self.for(code) = #{row.fetch(:expected).inspect}; end\n")
        extracted = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
        assert_equal "passed", extracted.dig("expectations", 0, "execution_status")
        generated = run_cli("generalize")
        assert_equal row.fetch(:domain), generated["domain"]
        assert_equal "candidates_generated", generated["status"]

        replay = run_cli("correspond", "--impl-file", impl)
        assert_equal "matched_on_probes", replay["status"], replay.inspect
        assert_equal "verified_on_probes", replay["translation"]
        assert_operator replay["checked_output_probes"], :>=, 7

        File.write(impl, "class Tags; def self.for(code) = #{row.fetch(:wrong).inspect}; end\n")
        counterexample = run_cli("correspond", "--impl-file", impl)
        assert_equal "counterexample", counterexample["status"], counterexample.inspect
        assert_equal row.fetch(:wrong), counterexample.dig("counterexample", "observed")
      end
    end
  end

  def test_not_to_include_hash_include_and_matcher_include_stay_unspecified
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      path = File.join(dir, "not_include_spec.rb")
      File.write(path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects two" do
            expect(Tags.for(1)).not_to include(2)
          end
        end
      SPEC
      assert_equal true, ![1, 3].include?(2)
      refute_equal true, [1, 3].include?(2)
      negated_extract = run_cli("extract", "--spec", path, "--class", "Tags", "--method", "for")
      present = negated_extract["expectations"].find { |row| row["expected_members"] == [2] || row["expected_value"] == 2 }
      assert_equal "passed", present["execution_status"]
      assert_equal [1, 3], present["observed_value"]
      negated = run_cli("generalize")
      assert_equal "candidates_generated", negated["status"]
      refute_equal "missing_example", negated["status"]
      assert_equal "exclude", negated["domain"]
      refute_equal "lookup", negated["domain"]
      refute_equal "include", negated["domain"]
      assert_equal [[2]], negated["training_examples_checked"].map { |row| row["excluded"] }
      assert_equal [[1, 3]], negated["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 3]], negated["training_examples_checked"].map { |row| row["excluded"] }
      exclude_query = run_cli("ask", "--input", "[1]")
      assert_nil exclude_query["answer"]
      refute_equal [1, 3], exclude_query["answer"]
      exclude_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 3], exclude_observed["answer"]
      exclude_witness = run_cli("distinguish")
      assert_equal [1], exclude_witness["distinguishing_input"]
      refute_equal exclude_witness["output_a"], exclude_witness["output_b"]
      refute exclude_witness["output_a"].include?(2)
      refute exclude_witness["output_b"].include?(2)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      exclude_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", exclude_replay["status"], exclude_replay.inspect
      assert_equal false, exclude_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      exclude_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", exclude_bad["status"], exclude_bad.inspect
      assert_equal [1, 2], exclude_bad.dig("counterexample", "observed")
      assert_equal false, negated["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      failed_path = File.join(dir, "not_include_failed_spec.rb")
      File.write(failed_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims one is absent" do
            expect(Tags.for(1)).not_to include(1)
          end
        end
      SPEC
      refute_equal true, ![1, 3].include?(1)
      failed_extract = run_cli("extract", "--spec", failed_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_extract["expectations"].first["execution_status"]
      failed = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed["status"]
      assert_equal "missing_example", failed["status"]
      assert_equal false, failed["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = { a: 1, b: 2 }; end")
      hash_not_path = File.join(dir, "hash_not_include_spec.rb")
      File.write(hash_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a missing key" do
            expect(Tags.for(1)).not_to include(:z)
          end
        end
      SPEC
      refute_equal true, { a: 1, b: 2 }.include?(:z)
      tagged_a = { "type" => "symbol", "name" => "a" }
      tagged_z = { "type" => "symbol", "name" => "z" }
      observed_hash = { "type" => "hash", "entries" => [
        { "key" => tagged_a, "value" => 1 },
        { "key" => { "type" => "symbol", "name" => "b" }, "value" => 2 }
      ] }
      hash_not_extract = run_cli("extract", "--spec", hash_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_not_extract["expectations"].first["execution_status"]
      assert_equal [tagged_z], hash_not_extract["expectations"].first["expected_members"]
      hash_not = run_cli("generalize")
      assert_equal "candidates_generated", hash_not["status"]
      refute_equal "missing_example", hash_not["status"]
      assert_equal "hash_keys", hash_not["domain"]
      refute_equal "exclude", hash_not["domain"]
      refute_equal "lookup", hash_not["domain"]
      assert_equal [[tagged_z]], hash_not["training_examples_checked"].map { |row| row["excluded_keys"] }
      assert_equal [observed_hash], hash_not["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed_hash], hash_not["training_examples_checked"].map { |row| row["excluded_keys"] }
      hash_not_query = run_cli("ask", "--input", "[1]")
      assert_nil hash_not_query["answer"]
      refute_equal observed_hash, hash_not_query["answer"]
      hash_not_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal observed_hash, hash_not_observed["answer"]
      hash_not_witness = run_cli("distinguish")
      assert_equal [1], hash_not_witness["distinguishing_input"]
      refute_equal hash_not_witness["output_a"], hash_not_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      hash_not_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", hash_not_replay["status"], hash_not_replay.inspect
      assert_equal "unsupported", hash_not_replay["translation"]
      assert_equal false, hash_not_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = { a: 1, z: 0 }; end")
      hash_not_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", hash_not_bad["status"], hash_not_bad.inspect
      assert_equal false, hash_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = { a: 1, b: 2 }; end")
      hash_not_failed_path = File.join(dir, "hash_not_include_failed_spec.rb")
      File.write(hash_not_failed_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims a is absent" do
            expect(Tags.for(1)).not_to include(:a)
          end
        end
      SPEC
      assert_equal true, { a: 1, b: 2 }.include?(:a)
      hash_not_failed_extract = run_cli("extract", "--spec", hash_not_failed_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", hash_not_failed_extract["expectations"].first["execution_status"]
      hash_not_failed = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", hash_not_failed["status"]
      assert_equal "missing_example", hash_not_failed["status"]
      assert_equal false, hash_not_failed["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = { a: 1, b: 2 }; end")
      hash_not_string_path = File.join(dir, "hash_not_string_key_spec.rb")
      File.write(hash_not_string_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a string key" do
            expect(Tags.for(1)).not_to include("a")
          end
        end
      SPEC
      refute_equal true, { a: 1, b: 2 }.include?("a")
      hash_not_string_extract = run_cli("extract", "--spec", hash_not_string_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_not_string_extract["expectations"].first["execution_status"]
      hash_not_string = run_cli("generalize")
      assert_equal "candidates_generated", hash_not_string["status"]
      assert_equal "hash_keys", hash_not_string["domain"]
      assert_equal [["a"]], hash_not_string["training_examples_checked"].map { |row| row["excluded_keys"] }
      refute_equal [[tagged_a]], hash_not_string["training_examples_checked"].map { |row| row["excluded_keys"] }
      assert_equal false, hash_not_string["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = { a: 1, b: 2 }; end")
      hash_not_key_path = File.join(dir, "hash_not_have_key_spec.rb")
      File.write(hash_not_key_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects have_key z" do
            expect(Tags.for(1)).not_to have_key(:z)
          end
        end
      SPEC
      refute_equal true, { a: 1, b: 2 }.key?(:z)
      hash_not_key_extract = run_cli("extract", "--spec", hash_not_key_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_not_key_extract["expectations"].first["execution_status"]
      hash_not_key = run_cli("generalize")
      assert_equal "candidates_generated", hash_not_key["status"]
      assert_equal "hash_keys", hash_not_key["domain"]
      assert_equal [[tagged_z]], hash_not_key["training_examples_checked"].map { |row| row["excluded_keys"] }
      refute_equal [observed_hash], hash_not_key["training_examples_checked"].map { |row| row["excluded_keys"] }
      assert_equal false, hash_not_key["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = { a: 2 }; end")
      hash_not_pair_path = File.join(dir, "hash_not_pair_spec.rb")
      File.write(hash_not_pair_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a pair" do
            expect(Tags.for(1)).not_to include(a: 1)
          end
        end
      SPEC
      assert_equal 2, { a: 2 }[:a]
      refute_equal 1, { a: 2 }[:a]
      hash_not_pair_extract = run_cli("extract", "--spec", hash_not_pair_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_not_pair_extract["expectations"].first["execution_status"]
      hash_not_pair = run_cli("generalize")
      excluded_pair = { "key" => tagged_a, "value" => 1 }
      observed_pair_hash = { "type" => "hash", "entries" => [{ "key" => tagged_a, "value" => 2 }] }
      assert_equal "candidates_generated", hash_not_pair["status"]
      assert_equal "hash_keys", hash_not_pair["domain"]
      refute_equal "exclude", hash_not_pair["domain"]
      assert_equal [[excluded_pair]], hash_not_pair["training_examples_checked"].map { |row| row["excluded_pairs"] }
      assert_equal [observed_pair_hash], hash_not_pair["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed_pair_hash], hash_not_pair["training_examples_checked"].map { |row| row["excluded_pairs"] }
      File.write(impl, "class Tags; def self.for(code) = { a: 1 }; end")
      hash_not_pair_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", hash_not_pair_bad["status"], hash_not_pair_bad.inspect
      assert_equal false, hash_not_pair["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = { a: 1, b: 2 }; end")
      hash_not_value_path = File.join(dir, "hash_not_value_spec.rb")
      File.write(hash_not_value_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a value" do
            expect(Tags.for(1)).not_to have_value(9)
          end
        end
      SPEC
      refute_equal true, { a: 1, b: 2 }.value?(9)
      hash_not_value_extract = run_cli("extract", "--spec", hash_not_value_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_not_value_extract["expectations"].first["execution_status"]
      hash_not_value = run_cli("generalize")
      assert_equal "candidates_generated", hash_not_value["status"]
      refute_equal "bounds", hash_not_value["domain"]
      assert_equal "hash_keys", hash_not_value["domain"]
      assert_equal [[9]], hash_not_value["training_examples_checked"].map { |row| row["excluded_values"] }
      assert_equal [observed_hash], hash_not_value["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed_hash], hash_not_value["training_examples_checked"].map { |row| row["excluded_values"] }
      File.write(impl, "class Tags; def self.for(code) = { a: 9 }; end")
      hash_not_value_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", hash_not_value_bad["status"], hash_not_value_bad.inspect
      assert_equal false, hash_not_value["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 4]; end")
      even_not_odd_path = File.join(dir, "not_include_odd_spec.rb")
      File.write(even_not_odd_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects odd members" do
            expect(Tags.for(1)).not_to include(be_odd)
          end
        end
      SPEC
      refute_equal true, [2, 4].any?(&:odd?)
      even_not_odd_extract = run_cli("extract", "--extended", "--spec", even_not_odd_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", even_not_odd_extract["expectations"].first["execution_status"]
      even_not_odd = run_cli("generalize")
      assert_equal "candidates_generated", even_not_odd["status"]
      refute_equal "missing_example", even_not_odd["status"]
      assert_equal "exclude_odd", even_not_odd["domain"]
      refute_equal "exclude", even_not_odd["domain"]
      refute_equal "include_odd", even_not_odd["domain"]
      refute_equal "lookup", even_not_odd["domain"]
      assert_equal ["no_odd"], even_not_odd["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[2, 4]], even_not_odd["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[2, 4]], even_not_odd["training_examples_checked"].map { |row| row["parity"] }
      even_not_odd_query = run_cli("ask", "--input", "[1]")
      assert_nil even_not_odd_query["answer"]
      refute_equal [2, 4], even_not_odd_query["answer"]
      even_not_odd_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [2, 4], even_not_odd_observed["answer"]
      even_not_odd_witness = run_cli("distinguish")
      assert_equal [1], even_not_odd_witness["distinguishing_input"]
      refute_equal even_not_odd_witness["output_a"], even_not_odd_witness["output_b"]
      refute even_not_odd_witness["output_a"].any?(&:odd?)
      refute even_not_odd_witness["output_b"].any?(&:odd?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      even_not_odd_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", even_not_odd_replay["status"], even_not_odd_replay.inspect
      assert_equal false, even_not_odd_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      even_not_odd_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", even_not_odd_bad["status"], even_not_odd_bad.inspect
      assert_equal [1, 3], even_not_odd_bad.dig("counterexample", "observed")
      assert_equal false, even_not_odd["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      failed_not_odd_path = File.join(dir, "failed_not_include_odd_spec.rb")
      File.write(failed_not_odd_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no odd members" do
            expect(Tags.for(1)).not_to include(be_odd)
          end
        end
      SPEC
      assert_equal true, [1, 3].any?(&:odd?)
      failed_not_odd_extract = run_cli("extract", "--extended", "--spec", failed_not_odd_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_not_odd_extract["expectations"].first["execution_status"]
      failed_not_odd = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_not_odd["status"]
      assert_equal "missing_example", failed_not_odd["status"]
      assert_equal false, failed_not_odd["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = { a: 1, b: 2 }; end")
      hash_path = File.join(dir, "hash_include_spec.rb")
      File.write(hash_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "requires a key" do
            expect(Tags.for(1)).to include(:a)
          end

          it "rejects a missing key" do
            expect(Tags.for(1)).to include(:z)
          end
        end
      SPEC
      tagged_a = { "type" => "symbol", "name" => "a" }
      observed_hash = { "type" => "hash", "entries" => [
        { "key" => tagged_a, "value" => 1 },
        { "key" => { "type" => "symbol", "name" => "b" }, "value" => 2 }
      ] }
      assert_equal true, { a: 1, b: 2 }.include?(:a)
      refute_equal true, { a: 1, b: 2 }.include?(:z)
      refute_equal({ a: 1 }, { a: 1, b: 2 })
      hash_extract = run_cli("extract", "--spec", hash_path, "--class", "Tags", "--method", "for")
      present_key = hash_extract["expectations"].find { |row| row["expected_members"] == [tagged_a] }
      missing_key = hash_extract["expectations"].find { |row| row["expected_value"] == { "type" => "symbol", "name" => "z" } }
      assert_equal "passed", present_key["execution_status"]
      assert_equal observed_hash, present_key["observed_value"]
      refute_equal "passed", missing_key["execution_status"]
      hashed = run_cli("generalize")
      assert_equal "candidates_generated", hashed["status"]
      refute_equal "missing_example", hashed["status"]
      assert_equal "hash_keys", hashed["domain"]
      refute_equal "lookup", hashed["domain"]
      refute_equal "include", hashed["domain"]
      assert_equal [[tagged_a]], hashed["training_examples_checked"].map { |row| row["keys"] }
      assert_equal [observed_hash], hashed["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed_hash], hashed["training_examples_checked"].map { |row| row["keys"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal observed_hash, query["answer"]
      observed_query = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal observed_hash, observed_query["answer"]
      witness = run_cli("distinguish")
      assert_equal [1], witness["distinguishing_input"]
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = { b: 2 }; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal false, hashed["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = { a: 1, b: 2 }; end")
      string_key_path = File.join(dir, "string_key_spec.rb")
      File.write(string_key_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "asks for a string key" do
            expect(Tags.for(1)).to include("a")
          end
        end
      SPEC
      refute_equal true, { a: 1, b: 2 }.include?("a")
      string_extract = run_cli("extract", "--spec", string_key_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", string_extract["expectations"].first["execution_status"]
      string_key = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", string_key["status"]
      assert_equal "missing_example", string_key["status"]
      assert_equal false, string_key["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = { a: 1, b: 2 }; end")
      pair_path = File.join(dir, "hash_pair_spec.rb")
      File.write(pair_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "requires a pair" do
            expect(Tags.for(1)).to include(a: 1)
          end

          it "rejects a wrong value" do
            expect(Tags.for(1)).to include(a: 2)
          end
        end
      SPEC
      pair = { "key" => tagged_a, "value" => 1 }
      assert_equal 1, { a: 1, b: 2 }[:a]
      refute_equal 2, { a: 1, b: 2 }[:a]
      refute_equal({ a: 1 }, { a: 1, b: 2 })
      pair_extract = run_cli("extract", "--spec", pair_path, "--class", "Tags", "--method", "for")
      present_pair = pair_extract["expectations"].find { |row| row["expected_value"] == { "type" => "hash", "entries" => [pair] } }
      wrong_pair = pair_extract["expectations"].find { |row| row["expected_value"] == { "type" => "hash", "entries" => [{ "key" => tagged_a, "value" => 2 }] } }
      assert_equal "passed", present_pair["execution_status"]
      refute_equal "passed", wrong_pair["execution_status"]
      paired = run_cli("generalize")
      assert_equal "candidates_generated", paired["status"]
      assert_equal "hash_keys", paired["domain"]
      refute_equal "lookup", paired["domain"]
      assert_equal [[pair]], paired["training_examples_checked"].map { |row| row["pairs"] }
      assert_equal [observed_hash], paired["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed_hash], paired["training_examples_checked"].map { |row| row["pairs"] }
      pair_query = run_cli("ask", "--input", "[1]")
      assert_nil pair_query["answer"]
      refute_equal observed_hash, pair_query["answer"]
      File.write(impl, "class Tags; def self.for(code) = { a: 2, b: 2 }; end")
      pair_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", pair_bad["status"], pair_bad.inspect
      assert_equal false, paired["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = { a: 1, b: 2 }; end")
      have_key_path = File.join(dir, "have_key_spec.rb")
      File.write(have_key_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "requires a key" do
            expect(Tags.for(1)).to have_key(:a)
          end

          it "asks for a string key" do
            expect(Tags.for(1)).to have_key("a")
          end
        end
      SPEC
      assert_equal true, { a: 1, b: 2 }.key?(:a)
      refute_equal true, { a: 1, b: 2 }.key?("a")
      have_key_extract = run_cli("extract", "--spec", have_key_path, "--class", "Tags", "--method", "for")
      present_have_key = have_key_extract["expectations"].find { |row| row["expected_value"] == tagged_a }
      string_have_key = have_key_extract["expectations"].find { |row| row["expected_value"] == "a" }
      assert_equal "passed", present_have_key["execution_status"]
      refute_equal "passed", string_have_key["execution_status"]
      keyed = run_cli("generalize")
      assert_equal "candidates_generated", keyed["status"]
      assert_equal "hash_keys", keyed["domain"]
      refute_equal "lookup", keyed["domain"]
      assert_equal [[tagged_a]], keyed["training_examples_checked"].map { |row| row["keys"] }
      refute_equal [observed_hash], keyed["training_examples_checked"].map { |row| row["keys"] }
      assert_equal false, keyed["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = { a: 1, b: 2 }; end")
      have_value_path = File.join(dir, "have_value_spec.rb")
      File.write(have_value_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "requires a value" do
            expect(Tags.for(1)).to have_value(1)
          end

          it "asks for a missing value" do
            expect(Tags.for(1)).to have_value(9)
          end

          it "asks for a string value" do
            expect(Tags.for(1)).to have_value("1")
          end
        end
      SPEC
      assert_equal true, { a: 1, b: 2 }.value?(1)
      refute_equal true, { a: 1, b: 2 }.value?(9)
      refute_equal true, { a: 1, b: 2 }.value?("1")
      have_value_extract = run_cli("extract", "--spec", have_value_path, "--class", "Tags", "--method", "for")
      present_value = have_value_extract["expectations"].find { |row| row["expected_value"] == 1 }
      missing_value = have_value_extract["expectations"].find { |row| row["expected_value"] == 9 }
      string_value = have_value_extract["expectations"].find { |row| row["expected_value"] == "1" }
      assert_equal "passed", present_value["execution_status"]
      refute_equal "passed", missing_value["execution_status"]
      refute_equal "passed", string_value["execution_status"]
      valued = run_cli("generalize")
      assert_equal "candidates_generated", valued["status"]
      refute_equal "missing_example", valued["status"]
      assert_equal "hash_keys", valued["domain"]
      refute_equal "lookup", valued["domain"]
      assert_equal [[1]], valued["training_examples_checked"].map { |row| row["values"] }
      assert_equal [observed_hash], valued["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed_hash], valued["training_examples_checked"].map { |row| row["values"] }
      value_query = run_cli("ask", "--input", "[1]")
      assert_nil value_query["answer"]
      refute_equal observed_hash, value_query["answer"]
      File.write(impl, "class Tags; def self.for(code) = { a: 2, b: 3 }; end")
      value_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", value_bad["status"], value_bad.inspect
      assert_equal false, valued["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      matcher_path = File.join(dir, "matcher_include_spec.rb")
      File.write(matcher_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "requires an odd member" do
            expect(Tags.for(1)).to include(be_odd)
          end
        end
      SPEC
      assert_equal true, [1, 2].any?(&:odd?)
      refute_equal true, [2, 4].any?(&:odd?)
      matcher_extract = run_cli("extract", "--extended", "--spec", matcher_path, "--class", "Tags", "--method", "for")
      odd_row = matcher_extract["expectations"].find { |row| row.dig("matcher", "name") == "include" }
      assert_equal "passed", odd_row["execution_status"]
      assert_equal [1, 2], odd_row["observed_value"]
      matcher = run_cli("generalize")
      assert_equal "candidates_generated", matcher["status"]
      refute_equal "missing_example", matcher["status"]
      assert_equal "include_odd", matcher["domain"]
      refute_equal "lookup", matcher["domain"]
      refute_equal "include", matcher["domain"]
      assert_equal ["odd"], matcher["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 2]], matcher["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 2]], matcher["training_examples_checked"].map { |row| row["parity"] }
      odd_query = run_cli("ask", "--input", "[1]")
      assert_nil odd_query["answer"]
      refute_equal [1, 2], odd_query["answer"]
      odd_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 2], odd_observed["answer"]
      odd_witness = run_cli("distinguish")
      assert_equal [1], odd_witness["distinguishing_input"]
      refute_equal odd_witness["output_a"], odd_witness["output_b"]
      assert_equal true, odd_witness["output_a"].any?(&:odd?)
      assert_equal true, odd_witness["output_b"].any?(&:odd?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      odd_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", odd_replay["status"], odd_replay.inspect
      assert_equal false, odd_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [2, 4]; end")
      odd_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", odd_bad["status"], odd_bad.inspect
      assert_equal [2, 4], odd_bad.dig("counterexample", "observed")
      assert_equal false, matcher["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      even_path = File.join(dir, "matcher_include_even_spec.rb")
      File.write(even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "requires an even member" do
            expect(Tags.for(1)).to include(be_even)
          end
        end
      SPEC
      assert_equal true, [1, 2].any?(&:even?)
      refute_equal true, [1, 3].any?(&:even?)
      even_extract = run_cli("extract", "--extended", "--spec", even_path, "--class", "Tags", "--method", "for")
      even_row = even_extract["expectations"].find { |row| row.dig("matcher", "name") == "include" }
      assert_equal "passed", even_row["execution_status"]
      assert_equal [1, 2], even_row["observed_value"]
      even = run_cli("generalize")
      assert_equal "candidates_generated", even["status"]
      refute_equal "missing_example", even["status"]
      assert_equal "include_even", even["domain"]
      refute_equal "include_odd", even["domain"]
      refute_equal "lookup", even["domain"]
      refute_equal "include", even["domain"]
      assert_equal ["even"], even["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 2]], even["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 2]], even["training_examples_checked"].map { |row| row["parity"] }
      even_query = run_cli("ask", "--input", "[1]")
      assert_nil even_query["answer"]
      refute_equal [1, 2], even_query["answer"]
      even_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 2], even_observed["answer"]
      even_witness = run_cli("distinguish")
      assert_equal [1], even_witness["distinguishing_input"]
      refute_equal even_witness["output_a"], even_witness["output_b"]
      assert_equal true, even_witness["output_a"].any?(&:even?)
      assert_equal true, even_witness["output_b"].any?(&:even?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      even_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", even_replay["status"], even_replay.inspect
      assert_equal false, even_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      even_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", even_bad["status"], even_bad.inspect
      assert_equal [1, 3], even_bad.dig("counterexample", "observed")
      assert_equal false, even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      failed_even_path = File.join(dir, "failed_include_even_spec.rb")
      File.write(failed_even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an even member is present" do
            expect(Tags.for(1)).to include(be_even)
          end
        end
      SPEC
      refute_equal true, [1, 3].any?(&:even?)
      failed_even_extract = run_cli("extract", "--spec", failed_even_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_even_extract["expectations"].first["execution_status"]
      failed_even = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_even["status"]
      assert_equal "missing_example", failed_even["status"]
      assert_equal false, failed_even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      not_even_path = File.join(dir, "not_include_even_spec.rb")
      File.write(not_even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes no even member" do
            expect(Tags.for(1)).not_to include(be_even)
          end
        end
      SPEC
      refute_equal true, [1, 3].any?(&:even?)
      not_even_extract = run_cli("extract", "--spec", not_even_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_even_extract["expectations"].first["execution_status"]
      not_even = run_cli("generalize")
      assert_equal "candidates_generated", not_even["status"]
      refute_equal "missing_example", not_even["status"]
      assert_equal "exclude_even", not_even["domain"]
      refute_equal "include_even", not_even["domain"]
      refute_equal "all_odd", not_even["domain"]
      refute_equal "lookup", not_even["domain"]
      assert_equal ["no_even"], not_even["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 3]], not_even["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 3]], not_even["training_examples_checked"].map { |row| row["parity"] }
      assert_equal false, not_even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      all_odd_path = File.join(dir, "all_odd_spec.rb")
      File.write(all_odd_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "requires every member to be odd" do
            expect(Tags.for(1)).to all(be_odd)
          end
        end
      SPEC
      assert_equal true, [1, 3].all?(&:odd?)
      refute_equal true, [1, 2].all?(&:odd?)
      all_odd_extract = run_cli("extract", "--spec", all_odd_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", all_odd_extract["expectations"].first["execution_status"]
      assert_equal [1, 3], all_odd_extract["expectations"].first["observed_value"]
      all_odd = run_cli("generalize")
      assert_equal "candidates_generated", all_odd["status"]
      refute_equal "missing_example", all_odd["status"]
      assert_equal "all_odd", all_odd["domain"]
      refute_equal "include_odd", all_odd["domain"]
      refute_equal "exclude_odd", all_odd["domain"]
      refute_equal "lookup", all_odd["domain"]
      assert_equal ["all_odd"], all_odd["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 3]], all_odd["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 3]], all_odd["training_examples_checked"].map { |row| row["parity"] }
      all_odd_query = run_cli("ask", "--input", "[1]")
      assert_nil all_odd_query["answer"]
      refute_equal [1, 3], all_odd_query["answer"]
      all_odd_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 3], all_odd_observed["answer"]
      all_odd_witness = run_cli("distinguish")
      assert_equal [1], all_odd_witness["distinguishing_input"]
      refute_equal all_odd_witness["output_a"], all_odd_witness["output_b"]
      assert_equal true, all_odd_witness["output_a"].all?(&:odd?)
      assert_equal true, all_odd_witness["output_b"].all?(&:odd?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      all_odd_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", all_odd_replay["status"], all_odd_replay.inspect
      assert_equal false, all_odd_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      all_odd_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", all_odd_bad["status"], all_odd_bad.inspect
      assert_equal [1, 2], all_odd_bad.dig("counterexample", "observed")
      assert_equal false, all_odd["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      failed_all_odd_path = File.join(dir, "failed_all_odd_spec.rb")
      File.write(failed_all_odd_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims every member is odd" do
            expect(Tags.for(1)).to all(be_odd)
          end
        end
      SPEC
      refute_equal true, [1, 2].all?(&:odd?)
      failed_all_odd_extract = run_cli("extract", "--spec", failed_all_odd_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_all_odd_extract["expectations"].first["execution_status"]
      failed_all_odd = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_all_odd["status"]
      assert_equal "missing_example", failed_all_odd["status"]
      assert_equal false, failed_all_odd["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 4]; end")
      all_even_path = File.join(dir, "all_even_spec.rb")
      File.write(all_even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "requires every member to be even" do
            expect(Tags.for(1)).to all(be_even)
          end
        end
      SPEC
      assert_equal true, [2, 4].all?(&:even?)
      all_even_extract = run_cli("extract", "--spec", all_even_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", all_even_extract["expectations"].first["execution_status"]
      all_even = run_cli("generalize")
      assert_equal "candidates_generated", all_even["status"]
      refute_equal "missing_example", all_even["status"]
      assert_equal "all_even", all_even["domain"]
      refute_equal "all_odd", all_even["domain"]
      refute_equal "exclude_odd", all_even["domain"]
      refute_equal "lookup", all_even["domain"]
      assert_equal ["all_even"], all_even["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[2, 4]], all_even["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[2, 4]], all_even["training_examples_checked"].map { |row| row["parity"] }
      all_even_query = run_cli("ask", "--input", "[1]")
      assert_nil all_even_query["answer"]
      refute_equal [2, 4], all_even_query["answer"]
      all_even_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [2, 4], all_even_observed["answer"]
      all_even_witness = run_cli("distinguish")
      assert_equal [1], all_even_witness["distinguishing_input"]
      refute_equal all_even_witness["output_a"], all_even_witness["output_b"]
      assert_equal true, all_even_witness["output_a"].all?(&:even?)
      assert_equal true, all_even_witness["output_b"].all?(&:even?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      all_even_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", all_even_replay["status"], all_even_replay.inspect
      assert_equal false, all_even_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      all_even_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", all_even_bad["status"], all_even_bad.inspect
      assert_equal [1, 2], all_even_bad.dig("counterexample", "observed")
      assert_equal false, all_even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      failed_all_even_path = File.join(dir, "failed_all_even_spec.rb")
      File.write(failed_all_even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims every member is even" do
            expect(Tags.for(1)).to all(be_even)
          end
        end
      SPEC
      refute_equal true, [1, 2].all?(&:even?)
      failed_all_even_extract = run_cli("extract", "--spec", failed_all_even_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_all_even_extract["expectations"].first["execution_status"]
      failed_all_even = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_all_even["status"]
      assert_equal "missing_example", failed_all_even["status"]
      assert_equal false, failed_all_even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      all_pos_path = File.join(dir, "all_positive_spec.rb")
      File.write(all_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "requires every member to be positive" do
            expect(Tags.for(1)).to all(be_positive)
          end
        end
      SPEC
      assert_equal true, [1, 3].all?(&:positive?)
      all_pos_extract = run_cli("extract", "--spec", all_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", all_pos_extract["expectations"].first["execution_status"]
      all_pos = run_cli("generalize")
      assert_equal "candidates_generated", all_pos["status"]
      refute_equal "missing_example", all_pos["status"]
      assert_equal "all_positive", all_pos["domain"]
      refute_equal "all_odd", all_pos["domain"]
      refute_equal "all_even", all_pos["domain"]
      refute_equal "lookup", all_pos["domain"]
      assert_equal ["all_positive"], all_pos["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 3]], all_pos["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 3]], all_pos["training_examples_checked"].map { |row| row["parity"] }
      all_pos_query = run_cli("ask", "--input", "[1]")
      assert_nil all_pos_query["answer"]
      refute_equal [1, 3], all_pos_query["answer"]
      all_pos_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 3], all_pos_observed["answer"]
      all_pos_witness = run_cli("distinguish")
      assert_equal [1], all_pos_witness["distinguishing_input"]
      refute_equal all_pos_witness["output_a"], all_pos_witness["output_b"]
      assert_equal true, all_pos_witness["output_a"].all?(&:positive?)
      assert_equal true, all_pos_witness["output_b"].all?(&:positive?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      all_pos_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", all_pos_replay["status"], all_pos_replay.inspect
      assert_equal false, all_pos_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      all_pos_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", all_pos_bad["status"], all_pos_bad.inspect
      assert_equal [0, 1], all_pos_bad.dig("counterexample", "observed")
      assert_equal false, all_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      failed_all_pos_path = File.join(dir, "failed_all_positive_spec.rb")
      File.write(failed_all_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims every member is positive" do
            expect(Tags.for(1)).to all(be_positive)
          end
        end
      SPEC
      refute_equal true, [0].all?(&:positive?)
      failed_all_pos_extract = run_cli("extract", "--spec", failed_all_pos_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_all_pos_extract["expectations"].first["execution_status"]
      failed_all_pos = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_all_pos["status"]
      assert_equal "missing_example", failed_all_pos["status"]
      assert_equal false, failed_all_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, -3]; end")
      all_neg_path = File.join(dir, "all_negative_spec.rb")
      File.write(all_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "requires every member to be negative" do
            expect(Tags.for(1)).to all(be_negative)
          end
        end
      SPEC
      assert_equal true, [-1, -3].all?(&:negative?)
      all_neg_extract = run_cli("extract", "--spec", all_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", all_neg_extract["expectations"].first["execution_status"]
      all_neg = run_cli("generalize")
      assert_equal "candidates_generated", all_neg["status"]
      refute_equal "missing_example", all_neg["status"]
      assert_equal "all_negative", all_neg["domain"]
      refute_equal "all_positive", all_neg["domain"]
      refute_equal "lookup", all_neg["domain"]
      assert_equal ["all_negative"], all_neg["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-1, -3]], all_neg["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[-1, -3]], all_neg["training_examples_checked"].map { |row| row["parity"] }
      all_neg_query = run_cli("ask", "--input", "[1]")
      assert_nil all_neg_query["answer"]
      refute_equal [-1, -3], all_neg_query["answer"]
      all_neg_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [-1, -3], all_neg_observed["answer"]
      all_neg_witness = run_cli("distinguish")
      assert_equal [1], all_neg_witness["distinguishing_input"]
      refute_equal all_neg_witness["output_a"], all_neg_witness["output_b"]
      assert_equal true, all_neg_witness["output_a"].all?(&:negative?)
      assert_equal true, all_neg_witness["output_b"].all?(&:negative?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      all_neg_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", all_neg_replay["status"], all_neg_replay.inspect
      assert_equal false, all_neg_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0, -1]; end")
      all_neg_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", all_neg_bad["status"], all_neg_bad.inspect
      assert_equal [0, -1], all_neg_bad.dig("counterexample", "observed")
      assert_equal false, all_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, -1]; end")
      failed_all_neg_path = File.join(dir, "failed_all_negative_spec.rb")
      File.write(failed_all_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims every member is negative" do
            expect(Tags.for(1)).to all(be_negative)
          end
        end
      SPEC
      refute_equal true, [0, -1].all?(&:negative?)
      failed_all_neg_extract = run_cli("extract", "--spec", failed_all_neg_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_all_neg_extract["expectations"].first["execution_status"]
      failed_all_neg = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_all_neg["status"]
      assert_equal "missing_example", failed_all_neg["status"]
      assert_equal false, failed_all_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, -2]; end")
      include_pos_path = File.join(dir, "include_positive_spec.rb")
      File.write(include_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a positive member" do
            expect(Tags.for(1)).to include(be_positive)
          end
        end
      SPEC
      assert_equal true, [1, -2].any?(&:positive?)
      include_pos_extract = run_cli("extract", "--spec", include_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_extract["expectations"].first["execution_status"]
      include_pos = run_cli("generalize")
      assert_equal "candidates_generated", include_pos["status"]
      refute_equal "missing_example", include_pos["status"]
      assert_equal "include_positive", include_pos["domain"]
      refute_equal "all_positive", include_pos["domain"]
      refute_equal "include_odd", include_pos["domain"]
      refute_equal "lookup", include_pos["domain"]
      assert_equal ["positive"], include_pos["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, -2]], include_pos["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, -2]], include_pos["training_examples_checked"].map { |row| row["parity"] }
      include_pos_query = run_cli("ask", "--input", "[1]")
      assert_nil include_pos_query["answer"]
      refute_equal [1, -2], include_pos_query["answer"]
      include_pos_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, -2], include_pos_observed["answer"]
      include_pos_witness = run_cli("distinguish")
      assert_equal [1], include_pos_witness["distinguishing_input"]
      refute_equal include_pos_witness["output_a"], include_pos_witness["output_b"]
      assert_equal true, include_pos_witness["output_a"].any?(&:positive?)
      assert_equal true, include_pos_witness["output_b"].any?(&:positive?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      include_pos_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_pos_replay["status"], include_pos_replay.inspect
      assert_equal false, include_pos_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0, -1]; end")
      include_pos_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_pos_bad["status"], include_pos_bad.inspect
      assert_equal [0, -1], include_pos_bad.dig("counterexample", "observed")
      assert_equal false, include_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, -3]; end")
      failed_include_pos_path = File.join(dir, "failed_include_positive_spec.rb")
      File.write(failed_include_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims a positive member is present" do
            expect(Tags.for(1)).to include(be_positive)
          end
        end
      SPEC
      refute_equal true, [-1, -3].any?(&:positive?)
      failed_include_pos_extract = run_cli("extract", "--spec", failed_include_pos_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_include_pos_extract["expectations"].first["execution_status"]
      failed_include_pos = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_include_pos["status"]
      assert_equal "missing_example", failed_include_pos["status"]
      assert_equal false, failed_include_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, -2]; end")
      include_neg_path = File.join(dir, "include_negative_spec.rb")
      File.write(include_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a negative member" do
            expect(Tags.for(1)).to include(be_negative)
          end
        end
      SPEC
      assert_equal true, [1, -2].any?(&:negative?)
      include_neg_extract = run_cli("extract", "--spec", include_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_neg_extract["expectations"].first["execution_status"]
      include_neg = run_cli("generalize")
      assert_equal "candidates_generated", include_neg["status"]
      refute_equal "missing_example", include_neg["status"]
      assert_equal "include_negative", include_neg["domain"]
      refute_equal "include_positive", include_neg["domain"]
      refute_equal "all_negative", include_neg["domain"]
      refute_equal "lookup", include_neg["domain"]
      assert_equal ["negative"], include_neg["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, -2]], include_neg["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, -2]], include_neg["training_examples_checked"].map { |row| row["parity"] }
      include_neg_query = run_cli("ask", "--input", "[1]")
      assert_nil include_neg_query["answer"]
      refute_equal [1, -2], include_neg_query["answer"]
      include_neg_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, -2], include_neg_observed["answer"]
      include_neg_witness = run_cli("distinguish")
      assert_equal [1], include_neg_witness["distinguishing_input"]
      refute_equal include_neg_witness["output_a"], include_neg_witness["output_b"]
      assert_equal true, include_neg_witness["output_a"].any?(&:negative?)
      assert_equal true, include_neg_witness["output_b"].any?(&:negative?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      include_neg_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_neg_replay["status"], include_neg_replay.inspect
      assert_equal false, include_neg_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      include_neg_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_neg_bad["status"], include_neg_bad.inspect
      assert_equal [0, 1], include_neg_bad.dig("counterexample", "observed")
      assert_equal false, include_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      failed_include_neg_path = File.join(dir, "failed_include_negative_spec.rb")
      File.write(failed_include_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims a negative member is present" do
            expect(Tags.for(1)).to include(be_negative)
          end
        end
      SPEC
      refute_equal true, [1, 3].any?(&:negative?)
      failed_include_neg_extract = run_cli("extract", "--spec", failed_include_neg_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_include_neg_extract["expectations"].first["execution_status"]
      failed_include_neg = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_include_neg["status"]
      assert_equal "missing_example", failed_include_neg["status"]
      assert_equal false, failed_include_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      include_zero_path = File.join(dir, "include_zero_spec.rb")
      File.write(include_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a zero member" do
            expect(Tags.for(1)).to include(be_zero)
          end
        end
      SPEC
      assert_equal true, [0, 1].any?(&:zero?)
      include_zero_extract = run_cli("extract", "--spec", include_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_zero_extract["expectations"].first["execution_status"]
      include_zero = run_cli("generalize")
      assert_equal "candidates_generated", include_zero["status"]
      refute_equal "missing_example", include_zero["status"]
      assert_equal "include_zero", include_zero["domain"]
      refute_equal "include_negative", include_zero["domain"]
      refute_equal "include_even", include_zero["domain"]
      refute_equal "lookup", include_zero["domain"]
      assert_equal ["zero"], include_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[0, 1]], include_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[0, 1]], include_zero["training_examples_checked"].map { |row| row["parity"] }
      include_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil include_zero_query["answer"]
      refute_equal [0, 1], include_zero_query["answer"]
      include_zero_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [0, 1], include_zero_observed["answer"]
      include_zero_witness = run_cli("distinguish")
      assert_equal [1], include_zero_witness["distinguishing_input"]
      refute_equal include_zero_witness["output_a"], include_zero_witness["output_b"]
      assert_equal true, include_zero_witness["output_a"].any?(&:zero?)
      assert_equal true, include_zero_witness["output_b"].any?(&:zero?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      include_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_zero_replay["status"], include_zero_replay.inspect
      assert_equal false, include_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      include_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_zero_bad["status"], include_zero_bad.inspect
      assert_equal [1, 2], include_zero_bad.dig("counterexample", "observed")
      assert_equal false, include_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      failed_include_zero_path = File.join(dir, "failed_include_zero_spec.rb")
      File.write(failed_include_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims a zero member is present" do
            expect(Tags.for(1)).to include(be_zero)
          end
        end
      SPEC
      refute_equal true, [1, 2].any?(&:zero?)
      failed_include_zero_extract = run_cli("extract", "--spec", failed_include_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_include_zero_extract["expectations"].first["execution_status"]
      failed_include_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_include_zero["status"]
      assert_equal "missing_example", failed_include_zero["status"]
      assert_equal false, failed_include_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      all_zero_path = File.join(dir, "all_zero_spec.rb")
      File.write(all_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "requires every member to be zero" do
            expect(Tags.for(1)).to all(be_zero)
          end
        end
      SPEC
      assert_equal true, [0].all?(&:zero?)
      all_zero_extract = run_cli("extract", "--spec", all_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", all_zero_extract["expectations"].first["execution_status"]
      all_zero = run_cli("generalize")
      assert_equal "candidates_generated", all_zero["status"]
      refute_equal "missing_example", all_zero["status"]
      assert_equal "all_zero", all_zero["domain"]
      refute_equal "include_zero", all_zero["domain"]
      refute_equal "all_even", all_zero["domain"]
      refute_equal "lookup", all_zero["domain"]
      assert_equal ["all_zero"], all_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[0]], all_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[0]], all_zero["training_examples_checked"].map { |row| row["parity"] }
      all_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil all_zero_query["answer"]
      refute_equal [0], all_zero_query["answer"]
      all_zero_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [0], all_zero_observed["answer"]
      all_zero_witness = run_cli("distinguish")
      assert_equal [1], all_zero_witness["distinguishing_input"]
      refute_equal all_zero_witness["output_a"], all_zero_witness["output_b"]
      assert_equal true, all_zero_witness["output_a"].all?(&:zero?)
      assert_equal true, all_zero_witness["output_b"].all?(&:zero?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      all_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", all_zero_replay["status"], all_zero_replay.inspect
      assert_equal false, all_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      all_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", all_zero_bad["status"], all_zero_bad.inspect
      assert_equal [0, 1], all_zero_bad.dig("counterexample", "observed")
      assert_equal false, all_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      empty_all_zero_path = File.join(dir, "empty_all_zero_spec.rb")
      File.write(empty_all_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "accepts an empty all-zero array" do
            expect(Tags.for(1)).to all(be_zero)
          end
        end
      SPEC
      assert_equal true, [].all?(&:zero?)
      empty_all_zero_extract = run_cli("extract", "--spec", empty_all_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", empty_all_zero_extract["expectations"].first["execution_status"]
      empty_all_zero = run_cli("generalize")
      assert_equal "candidates_generated", empty_all_zero["status"]
      assert_equal "all_zero", empty_all_zero["domain"]
      assert_equal [[]], empty_all_zero["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, empty_all_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      failed_all_zero_path = File.join(dir, "failed_all_zero_spec.rb")
      File.write(failed_all_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims every member is zero" do
            expect(Tags.for(1)).to all(be_zero)
          end
        end
      SPEC
      refute_equal true, [0, 1].all?(&:zero?)
      failed_all_zero_extract = run_cli("extract", "--spec", failed_all_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_all_zero_extract["expectations"].first["execution_status"]
      failed_all_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_all_zero["status"]
      assert_equal "missing_example", failed_all_zero["status"]
      assert_equal false, failed_all_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      not_neg_path = File.join(dir, "not_include_negative_spec.rb")
      File.write(not_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a negative member" do
            expect(Tags.for(1)).not_to include(be_negative)
          end
        end
      SPEC
      assert_equal true, [1].none?(&:negative?)
      not_neg_extract = run_cli("extract", "--spec", not_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_neg_extract["expectations"].first["execution_status"]
      not_neg = run_cli("generalize")
      assert_equal "candidates_generated", not_neg["status"]
      refute_equal "missing_example", not_neg["status"]
      assert_equal "exclude_negative", not_neg["domain"]
      refute_equal "include_negative", not_neg["domain"]
      refute_equal "all_zero", not_neg["domain"]
      refute_equal "exclude_odd", not_neg["domain"]
      refute_equal "lookup", not_neg["domain"]
      assert_equal ["no_negative"], not_neg["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1]], not_neg["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1]], not_neg["training_examples_checked"].map { |row| row["parity"] }
      not_neg_query = run_cli("ask", "--input", "[1]")
      assert_nil not_neg_query["answer"]
      refute_equal [1], not_neg_query["answer"]
      not_neg_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1], not_neg_observed["answer"]
      not_neg_witness = run_cli("distinguish")
      assert_equal [1], not_neg_witness["distinguishing_input"]
      refute_equal not_neg_witness["output_a"], not_neg_witness["output_b"]
      refute not_neg_witness["output_a"].any?(&:negative?)
      refute not_neg_witness["output_b"].any?(&:negative?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_neg_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_neg_replay["status"], not_neg_replay.inspect
      assert_equal false, not_neg_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      not_neg_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_neg_bad["status"], not_neg_bad.inspect
      assert_equal [-1], not_neg_bad.dig("counterexample", "observed")
      assert_equal false, not_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      empty_not_neg_path = File.join(dir, "empty_not_include_negative_spec.rb")
      File.write(empty_not_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "accepts an empty array with no negative member" do
            expect(Tags.for(1)).not_to include(be_negative)
          end
        end
      SPEC
      assert_equal true, [].none?(&:negative?)
      empty_not_neg_extract = run_cli("extract", "--spec", empty_not_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", empty_not_neg_extract["expectations"].first["execution_status"]
      empty_not_neg = run_cli("generalize")
      assert_equal "candidates_generated", empty_not_neg["status"]
      assert_equal "exclude_negative", empty_not_neg["domain"]
      assert_equal [[]], empty_not_neg["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, empty_not_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      failed_not_neg_path = File.join(dir, "failed_not_include_negative_spec.rb")
      File.write(failed_not_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no negative member" do
            expect(Tags.for(1)).not_to include(be_negative)
          end
        end
      SPEC
      refute_equal true, [-1].none?(&:negative?)
      failed_not_neg_extract = run_cli("extract", "--spec", failed_not_neg_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_not_neg_extract["expectations"].first["execution_status"]
      failed_not_neg = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_not_neg["status"]
      assert_equal "missing_example", failed_not_neg["status"]
      assert_equal false, failed_not_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, -3]; end")
      not_pos_path = File.join(dir, "not_include_positive_spec.rb")
      File.write(not_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a positive member" do
            expect(Tags.for(1)).not_to include(be_positive)
          end
        end
      SPEC
      assert_equal true, [-1, -3].none?(&:positive?)
      not_pos_extract = run_cli("extract", "--spec", not_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_pos_extract["expectations"].first["execution_status"]
      not_pos = run_cli("generalize")
      assert_equal "candidates_generated", not_pos["status"]
      refute_equal "missing_example", not_pos["status"]
      assert_equal "exclude_positive", not_pos["domain"]
      refute_equal "include_positive", not_pos["domain"]
      refute_equal "exclude_negative", not_pos["domain"]
      refute_equal "all_negative", not_pos["domain"]
      refute_equal "lookup", not_pos["domain"]
      assert_equal ["no_positive"], not_pos["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-1, -3]], not_pos["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[-1, -3]], not_pos["training_examples_checked"].map { |row| row["parity"] }
      not_pos_query = run_cli("ask", "--input", "[1]")
      assert_nil not_pos_query["answer"]
      refute_equal [-1, -3], not_pos_query["answer"]
      not_pos_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [-1, -3], not_pos_observed["answer"]
      not_pos_witness = run_cli("distinguish")
      assert_equal [1], not_pos_witness["distinguishing_input"]
      refute_equal not_pos_witness["output_a"], not_pos_witness["output_b"]
      refute not_pos_witness["output_a"].any?(&:positive?)
      refute not_pos_witness["output_b"].any?(&:positive?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_pos_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_pos_replay["status"], not_pos_replay.inspect
      assert_equal false, not_pos_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      not_pos_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_pos_bad["status"], not_pos_bad.inspect
      assert_equal [1], not_pos_bad.dig("counterexample", "observed")
      assert_equal false, not_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      empty_not_pos_path = File.join(dir, "empty_not_include_positive_spec.rb")
      File.write(empty_not_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "accepts an empty array with no positive member" do
            expect(Tags.for(1)).not_to include(be_positive)
          end
        end
      SPEC
      assert_equal true, [].none?(&:positive?)
      empty_not_pos_extract = run_cli("extract", "--spec", empty_not_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", empty_not_pos_extract["expectations"].first["execution_status"]
      empty_not_pos = run_cli("generalize")
      assert_equal "candidates_generated", empty_not_pos["status"]
      assert_equal "exclude_positive", empty_not_pos["domain"]
      assert_equal [[]], empty_not_pos["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, empty_not_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      failed_not_pos_path = File.join(dir, "failed_not_include_positive_spec.rb")
      File.write(failed_not_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no positive member" do
            expect(Tags.for(1)).not_to include(be_positive)
          end
        end
      SPEC
      refute_equal true, [1].none?(&:positive?)
      failed_not_pos_extract = run_cli("extract", "--spec", failed_not_pos_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_not_pos_extract["expectations"].first["execution_status"]
      failed_not_pos = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_not_pos["status"]
      assert_equal "missing_example", failed_not_pos["status"]
      assert_equal false, failed_not_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      not_even_path = File.join(dir, "later_not_include_even_spec.rb")
      File.write(not_even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects an even member" do
            expect(Tags.for(1)).not_to include(be_even)
          end
        end
      SPEC
      assert_equal true, [1, 3].none?(&:even?)
      not_even_extract = run_cli("extract", "--spec", not_even_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_even_extract["expectations"].first["execution_status"]
      not_even = run_cli("generalize")
      assert_equal "candidates_generated", not_even["status"]
      refute_equal "missing_example", not_even["status"]
      assert_equal "exclude_even", not_even["domain"]
      refute_equal "include_even", not_even["domain"]
      refute_equal "all_odd", not_even["domain"]
      refute_equal "exclude_positive", not_even["domain"]
      refute_equal "lookup", not_even["domain"]
      assert_equal ["no_even"], not_even["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 3]], not_even["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 3]], not_even["training_examples_checked"].map { |row| row["parity"] }
      not_even_query = run_cli("ask", "--input", "[1]")
      assert_nil not_even_query["answer"]
      refute_equal [1, 3], not_even_query["answer"]
      not_even_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 3], not_even_observed["answer"]
      not_even_witness = run_cli("distinguish")
      assert_equal [1], not_even_witness["distinguishing_input"]
      refute_equal not_even_witness["output_a"], not_even_witness["output_b"]
      refute not_even_witness["output_a"].any?(&:even?)
      refute not_even_witness["output_b"].any?(&:even?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_even_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_even_replay["status"], not_even_replay.inspect
      assert_equal false, not_even_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      not_even_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_even_bad["status"], not_even_bad.inspect
      assert_equal [1, 2], not_even_bad.dig("counterexample", "observed")
      assert_equal false, not_even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      empty_not_even_path = File.join(dir, "empty_not_include_even_spec.rb")
      File.write(empty_not_even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "accepts an empty array with no even member" do
            expect(Tags.for(1)).not_to include(be_even)
          end
        end
      SPEC
      assert_equal true, [].none?(&:even?)
      empty_not_even_extract = run_cli("extract", "--spec", empty_not_even_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", empty_not_even_extract["expectations"].first["execution_status"]
      empty_not_even = run_cli("generalize")
      assert_equal "candidates_generated", empty_not_even["status"]
      assert_equal "exclude_even", empty_not_even["domain"]
      assert_equal [[]], empty_not_even["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, empty_not_even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      failed_not_even_path = File.join(dir, "failed_not_include_even_spec.rb")
      File.write(failed_not_even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no even member" do
            expect(Tags.for(1)).not_to include(be_even)
          end
        end
      SPEC
      refute_equal true, [0].none?(&:even?)
      failed_not_even_extract = run_cli("extract", "--spec", failed_not_even_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_not_even_extract["expectations"].first["execution_status"]
      failed_not_even = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_not_even["status"]
      assert_equal "missing_example", failed_not_even["status"]
      assert_equal false, failed_not_even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      not_zero_path = File.join(dir, "later_not_include_zero_spec.rb")
      File.write(not_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a zero member" do
            expect(Tags.for(1)).not_to include(be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 3].none?(&:zero?)
      not_zero_extract = run_cli("extract", "--spec", not_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_zero_extract["expectations"].first["execution_status"]
      not_zero = run_cli("generalize")
      assert_equal "candidates_generated", not_zero["status"]
      refute_equal "missing_example", not_zero["status"]
      assert_equal "exclude_zero", not_zero["domain"]
      refute_equal "include_zero", not_zero["domain"]
      refute_equal "all_zero", not_zero["domain"]
      refute_equal "exclude_even", not_zero["domain"]
      refute_equal "lookup", not_zero["domain"]
      assert_equal ["no_zero"], not_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 3]], not_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 3]], not_zero["training_examples_checked"].map { |row| row["parity"] }
      not_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil not_zero_query["answer"]
      refute_equal [1, 3], not_zero_query["answer"]
      not_zero_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 3], not_zero_observed["answer"]
      not_zero_witness = run_cli("distinguish")
      assert_equal [1], not_zero_witness["distinguishing_input"]
      refute_equal not_zero_witness["output_a"], not_zero_witness["output_b"]
      refute not_zero_witness["output_a"].any?(&:zero?)
      refute not_zero_witness["output_b"].any?(&:zero?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_zero_replay["status"], not_zero_replay.inspect
      assert_equal false, not_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      not_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_zero_bad["status"], not_zero_bad.inspect
      assert_equal [1, 0], not_zero_bad.dig("counterexample", "observed")
      assert_equal false, not_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      empty_not_zero_path = File.join(dir, "empty_not_include_zero_spec.rb")
      File.write(empty_not_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "accepts an empty array with no zero member" do
            expect(Tags.for(1)).not_to include(be_zero)
          end
        end
      SPEC
      assert_equal true, [].none?(&:zero?)
      empty_not_zero_extract = run_cli("extract", "--spec", empty_not_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", empty_not_zero_extract["expectations"].first["execution_status"]
      empty_not_zero = run_cli("generalize")
      assert_equal "candidates_generated", empty_not_zero["status"]
      assert_equal "exclude_zero", empty_not_zero["domain"]
      assert_equal [[]], empty_not_zero["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, empty_not_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      failed_not_zero_path = File.join(dir, "failed_not_include_zero_spec.rb")
      File.write(failed_not_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no zero member" do
            expect(Tags.for(1)).not_to include(be_zero)
          end
        end
      SPEC
      refute_equal true, [0].none?(&:zero?)
      failed_not_zero_extract = run_cli("extract", "--spec", failed_not_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_not_zero_extract["expectations"].first["execution_status"]
      failed_not_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_not_zero["status"]
      assert_equal "missing_example", failed_not_zero["status"]
      assert_equal false, failed_not_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      odd_even_path = File.join(dir, "include_odd_even_spec.rb")
      File.write(odd_even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member and an even member" do
            expect(Tags.for(1)).to include(be_odd, be_even)
          end
        end
      SPEC
      assert_equal true, [1, 2].any?(&:odd?) && [1, 2].any?(&:even?)
      odd_even_extract = run_cli("extract", "--spec", odd_even_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", odd_even_extract["expectations"].first["execution_status"]
      odd_even = run_cli("generalize")
      assert_equal "candidates_generated", odd_even["status"]
      refute_equal "missing_example", odd_even["status"]
      assert_equal "include_odd_even", odd_even["domain"]
      refute_equal "include_odd", odd_even["domain"]
      refute_equal "include_even", odd_even["domain"]
      refute_equal "lookup", odd_even["domain"]
      assert_equal ["odd_even"], odd_even["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 2]], odd_even["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 2]], odd_even["training_examples_checked"].map { |row| row["parity"] }
      odd_even_query = run_cli("ask", "--input", "[1]")
      assert_nil odd_even_query["answer"]
      refute_equal [1, 2], odd_even_query["answer"]
      odd_even_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 2], odd_even_observed["answer"]
      odd_even_witness = run_cli("distinguish")
      assert_equal [1], odd_even_witness["distinguishing_input"]
      refute_equal odd_even_witness["output_a"], odd_even_witness["output_b"]
      assert_equal true, odd_even_witness["output_a"].any?(&:odd?) && odd_even_witness["output_a"].any?(&:even?)
      assert_equal true, odd_even_witness["output_b"].any?(&:odd?) && odd_even_witness["output_b"].any?(&:even?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      odd_even_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", odd_even_replay["status"], odd_even_replay.inspect
      assert_equal false, odd_even_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      odd_even_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", odd_even_bad["status"], odd_even_bad.inspect
      assert_equal [1, 3], odd_even_bad.dig("counterexample", "observed")
      assert_equal false, odd_even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      failed_odd_even_path = File.join(dir, "failed_include_odd_even_spec.rb")
      File.write(failed_odd_even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an odd member and an even member" do
            expect(Tags.for(1)).to include(be_odd, be_even)
          end
        end
      SPEC
      refute_equal true, [1, 3].any?(&:odd?) && [1, 3].any?(&:even?)
      failed_odd_even_extract = run_cli("extract", "--spec", failed_odd_even_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_odd_even_extract["expectations"].first["execution_status"]
      failed_odd_even = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_odd_even["status"]
      assert_equal "missing_example", failed_odd_even["status"]
      assert_equal false, failed_odd_even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      dup_odd_path = File.join(dir, "include_dup_odd_spec.rb")
      File.write(dup_odd_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes two odd matchers" do
            expect(Tags.for(1)).to include(be_odd, be_odd)
          end
        end
      SPEC
      assert_equal true, [1, 2].any?(&:odd?)
      dup_odd_extract = run_cli("extract", "--spec", dup_odd_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", dup_odd_extract["expectations"].first["execution_status"]
      dup_odd = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", dup_odd["status"]
      refute_equal "include_odd_even", dup_odd["domain"]
      refute_equal "include_odd", dup_odd["domain"]
      assert_equal "missing_example", dup_odd["status"]
      assert_equal false, dup_odd["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      contain_matcher_path = File.join(dir, "contain_exactly_matcher_spec.rb")
      File.write(contain_matcher_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one odd and one even matcher" do
            expect(Tags.for(1)).to contain_exactly(be_odd, be_even)
          end
        end
      SPEC
      assert_equal true, [1, 2].size == 2 && [1, 2].any?(&:odd?) && [1, 2].any?(&:even?)
      contain_matcher_extract = run_cli("extract", "--spec", contain_matcher_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", contain_matcher_extract["expectations"].first["execution_status"]
      contain_matcher = run_cli("generalize")
      assert_equal "candidates_generated", contain_matcher["status"]
      refute_equal "missing_example", contain_matcher["status"]
      assert_equal "contain_odd_even", contain_matcher["domain"]
      refute_equal "include_odd_even", contain_matcher["domain"]
      refute_equal "collection", contain_matcher["domain"]
      refute_equal "lookup", contain_matcher["domain"]
      assert_equal ["contain_odd_even"], contain_matcher["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 2]], contain_matcher["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 2]], contain_matcher["training_examples_checked"].map { |row| row["parity"] }
      contain_matcher_query = run_cli("ask", "--input", "[1]")
      assert_nil contain_matcher_query["answer"]
      refute_equal [1, 2], contain_matcher_query["answer"]
      contain_matcher_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 2], contain_matcher_observed["answer"]
      contain_matcher_witness = run_cli("distinguish")
      assert_equal [1], contain_matcher_witness["distinguishing_input"]
      refute_equal contain_matcher_witness["output_a"], contain_matcher_witness["output_b"]
      assert_equal 2, contain_matcher_witness["output_a"].size
      assert_equal 2, contain_matcher_witness["output_b"].size
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      contain_matcher_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", contain_matcher_replay["status"], contain_matcher_replay.inspect
      assert_equal false, contain_matcher_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      contain_matcher_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", contain_matcher_bad["status"], contain_matcher_bad.inspect
      assert_equal [1, 3], contain_matcher_bad.dig("counterexample", "observed")
      assert_equal false, contain_matcher["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2, 3]; end")
      extra_contain_path = File.join(dir, "extra_contain_exactly_matcher_spec.rb")
      File.write(extra_contain_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims one odd and one even matcher" do
            expect(Tags.for(1)).to contain_exactly(be_odd, be_even)
          end
        end
      SPEC
      refute_equal 2, [1, 2, 3].size
      extra_contain_extract = run_cli("extract", "--spec", extra_contain_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", extra_contain_extract["expectations"].first["execution_status"]
      extra_contain = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", extra_contain["status"]
      assert_equal "missing_example", extra_contain["status"]
      assert_equal false, extra_contain["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      two_odds_path = File.join(dir, "contain_exactly_two_odds_spec.rb")
      File.write(two_odds_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two odd matchers" do
            expect(Tags.for(1)).to contain_exactly(be_odd, be_odd)
          end
        end
      SPEC
      assert_equal true, [1, 3].all?(&:odd?)
      two_odds_extract = run_cli("extract", "--spec", two_odds_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_odds_extract["expectations"].first["execution_status"]
      two_odds = run_cli("generalize")
      assert_equal "candidates_generated", two_odds["status"]
      refute_equal "missing_example", two_odds["status"]
      assert_equal "contain_odd_odd", two_odds["domain"]
      refute_equal "contain_odd_even", two_odds["domain"]
      refute_equal "all_odd", two_odds["domain"]
      refute_equal "collection", two_odds["domain"]
      assert_equal ["contain_odd_odd"], two_odds["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 3]], two_odds["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 3]], two_odds["training_examples_checked"].map { |row| row["parity"] }
      two_odds_query = run_cli("ask", "--input", "[1]")
      assert_nil two_odds_query["answer"]
      refute_equal [1, 3], two_odds_query["answer"]
      two_odds_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 3], two_odds_observed["answer"]
      two_odds_witness = run_cli("distinguish")
      assert_equal [1], two_odds_witness["distinguishing_input"]
      refute_equal two_odds_witness["output_a"], two_odds_witness["output_b"]
      assert_equal 2, two_odds_witness["output_a"].size
      assert_equal 2, two_odds_witness["output_b"].size
      assert two_odds_witness["output_a"].all?(&:odd?)
      assert two_odds_witness["output_b"].all?(&:odd?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      two_odds_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", two_odds_replay["status"], two_odds_replay.inspect
      assert_equal false, two_odds_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      two_odds_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", two_odds_bad["status"], two_odds_bad.inspect
      assert_equal [1, 2], two_odds_bad.dig("counterexample", "observed")
      assert_equal false, two_odds["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3, 5]; end")
      extra_two_odds_path = File.join(dir, "extra_contain_exactly_two_odds_spec.rb")
      File.write(extra_two_odds_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims two odd matchers" do
            expect(Tags.for(1)).to contain_exactly(be_odd, be_odd)
          end
        end
      SPEC
      refute_equal 2, [1, 3, 5].size
      extra_two_odds_extract = run_cli("extract", "--spec", extra_two_odds_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", extra_two_odds_extract["expectations"].first["execution_status"]
      extra_two_odds = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", extra_two_odds["status"]
      assert_equal "missing_example", extra_two_odds["status"]
      assert_equal false, extra_two_odds["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 4]; end")
      two_evens_path = File.join(dir, "contain_exactly_two_evens_spec.rb")
      File.write(two_evens_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two even matchers" do
            expect(Tags.for(1)).to contain_exactly(be_even, be_even)
          end
        end
      SPEC
      assert_equal true, [2, 4].all?(&:even?)
      two_evens_extract = run_cli("extract", "--spec", two_evens_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_evens_extract["expectations"].first["execution_status"]
      two_evens = run_cli("generalize")
      assert_equal "candidates_generated", two_evens["status"]
      refute_equal "missing_example", two_evens["status"]
      assert_equal "contain_even_even", two_evens["domain"]
      refute_equal "contain_odd_odd", two_evens["domain"]
      refute_equal "contain_odd_even", two_evens["domain"]
      refute_equal "all_even", two_evens["domain"]
      refute_equal "collection", two_evens["domain"]
      assert_equal ["contain_even_even"], two_evens["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[2, 4]], two_evens["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[2, 4]], two_evens["training_examples_checked"].map { |row| row["parity"] }
      two_evens_query = run_cli("ask", "--input", "[1]")
      assert_nil two_evens_query["answer"]
      refute_equal [2, 4], two_evens_query["answer"]
      two_evens_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [2, 4], two_evens_observed["answer"]
      two_evens_witness = run_cli("distinguish")
      assert_equal [1], two_evens_witness["distinguishing_input"]
      refute_equal two_evens_witness["output_a"], two_evens_witness["output_b"]
      assert_equal 2, two_evens_witness["output_a"].size
      assert_equal 2, two_evens_witness["output_b"].size
      assert two_evens_witness["output_a"].all?(&:even?)
      assert two_evens_witness["output_b"].all?(&:even?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      two_evens_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", two_evens_replay["status"], two_evens_replay.inspect
      assert_equal false, two_evens_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      two_evens_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", two_evens_bad["status"], two_evens_bad.inspect
      assert_equal [1, 2], two_evens_bad.dig("counterexample", "observed")
      assert_equal false, two_evens["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 4, 6]; end")
      extra_two_evens_path = File.join(dir, "extra_contain_exactly_two_evens_spec.rb")
      File.write(extra_two_evens_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims two even matchers" do
            expect(Tags.for(1)).to contain_exactly(be_even, be_even)
          end
        end
      SPEC
      refute_equal 2, [2, 4, 6].size
      extra_two_evens_extract = run_cli("extract", "--spec", extra_two_evens_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", extra_two_evens_extract["expectations"].first["execution_status"]
      extra_two_evens = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", extra_two_evens["status"]
      assert_equal "missing_example", extra_two_evens["status"]
      assert_equal false, extra_two_evens["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      mixed_lit_path = File.join(dir, "contain_exactly_mixed_literal_spec.rb")
      File.write(mixed_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and an even matcher" do
            expect(Tags.for(1)).to contain_exactly(1, be_even)
          end
        end
      SPEC
      assert_equal true, [1, 2].include?(1) && [1, 2].any?(&:even?)
      mixed_lit_extract = run_cli("extract", "--spec", mixed_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_lit_extract["expectations"].first["execution_status"]
      mixed_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_lit["status"]
      refute_equal "missing_example", mixed_lit["status"]
      assert_equal "contain_literal_even", mixed_lit["domain"]
      refute_equal "contain_even_even", mixed_lit["domain"]
      refute_equal "collection", mixed_lit["domain"]
      assert_equal ["contain_literal_even"], mixed_lit["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], mixed_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, 2]], mixed_lit["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 2]], mixed_lit["training_examples_checked"].map { |row| row["parity"] }
      mixed_lit_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_lit_query["answer"]
      refute_equal [1, 2], mixed_lit_query["answer"]
      mixed_lit_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 2], mixed_lit_observed["answer"]
      mixed_lit_witness = run_cli("distinguish")
      assert_equal [1], mixed_lit_witness["distinguishing_input"]
      refute_equal mixed_lit_witness["output_a"], mixed_lit_witness["output_b"]
      assert_equal 2, mixed_lit_witness["output_a"].size
      assert_equal 2, mixed_lit_witness["output_b"].size
      assert mixed_lit_witness["output_a"].include?(1)
      assert mixed_lit_witness["output_b"].include?(1)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_lit_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_lit_replay["status"], mixed_lit_replay.inspect
      assert_equal false, mixed_lit_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      mixed_lit_other = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_lit_other["status"], mixed_lit_other.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      mixed_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_lit_bad["status"], mixed_lit_bad.inspect
      assert_equal [1, 3], mixed_lit_bad.dig("counterexample", "observed")
      assert_equal false, mixed_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      mixed_lit_not_path = File.join(dir, "not_contain_exactly_mixed_literal_spec.rb")
      File.write(mixed_lit_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and an even matcher" do
            expect(Tags.for(1)).not_to contain_exactly(1, be_even)
          end
        end
      SPEC
      assert_equal true, [1, 2].include?(1) && (1.even? == false) && 2.even?
      mixed_lit_not_extract = run_cli("extract", "--spec", mixed_lit_not_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", mixed_lit_not_extract["expectations"].first["execution_status"]
      mixed_lit_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_lit_not["status"]
      assert_equal "missing_example", mixed_lit_not["status"]
      assert_equal false, mixed_lit_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, -2]; end")
      pos_neg_path = File.join(dir, "contain_exactly_pos_neg_spec.rb")
      File.write(pos_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one positive and one negative matcher" do
            expect(Tags.for(1)).to contain_exactly(be_positive, be_negative)
          end
        end
      SPEC
      assert_equal true, [1, -2].size == 2 && [1, -2].any?(&:positive?) && [1, -2].any?(&:negative?)
      pos_neg_extract = run_cli("extract", "--spec", pos_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", pos_neg_extract["expectations"].first["execution_status"]
      pos_neg = run_cli("generalize")
      assert_equal "candidates_generated", pos_neg["status"]
      refute_equal "missing_example", pos_neg["status"]
      assert_equal "contain_positive_negative", pos_neg["domain"]
      refute_equal "contain_odd_even", pos_neg["domain"]
      refute_equal "collection", pos_neg["domain"]
      assert_equal ["contain_positive_negative"], pos_neg["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, -2]], pos_neg["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, -2]], pos_neg["training_examples_checked"].map { |row| row["parity"] }
      pos_neg_query = run_cli("ask", "--input", "[1]")
      assert_nil pos_neg_query["answer"]
      refute_equal [1, -2], pos_neg_query["answer"]
      pos_neg_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, -2], pos_neg_observed["answer"]
      pos_neg_witness = run_cli("distinguish")
      assert_equal [1], pos_neg_witness["distinguishing_input"]
      refute_equal pos_neg_witness["output_a"], pos_neg_witness["output_b"]
      assert_equal 2, pos_neg_witness["output_a"].size
      assert_equal 2, pos_neg_witness["output_b"].size
      assert pos_neg_witness["output_a"].any?(&:positive?)
      assert pos_neg_witness["output_a"].any?(&:negative?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      pos_neg_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", pos_neg_replay["status"], pos_neg_replay.inspect
      assert_equal false, pos_neg_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      pos_neg_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", pos_neg_bad["status"], pos_neg_bad.inspect
      assert_equal [1, 2], pos_neg_bad.dig("counterexample", "observed")
      assert_equal false, pos_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      zero_pos_neg_path = File.join(dir, "zero_contain_exactly_pos_neg_spec.rb")
      File.write(zero_pos_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims one positive and one negative matcher" do
            expect(Tags.for(1)).to contain_exactly(be_positive, be_negative)
          end
        end
      SPEC
      refute [0, 1].any?(&:negative?)
      zero_pos_neg_extract = run_cli("extract", "--spec", zero_pos_neg_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_pos_neg_extract["expectations"].first["execution_status"]
      zero_pos_neg = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_pos_neg["status"]
      assert_equal "missing_example", zero_pos_neg["status"]
      assert_equal false, zero_pos_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      two_pos_path = File.join(dir, "contain_exactly_two_positives_spec.rb")
      File.write(two_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two positive matchers" do
            expect(Tags.for(1)).to contain_exactly(be_positive, be_positive)
          end
        end
      SPEC
      assert_equal true, [1, 2].size == 2 && [1, 2].all?(&:positive?)
      refute [1, 2].all?(&:negative?)
      two_pos_extract = run_cli("extract", "--spec", two_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_pos_extract["expectations"].first["execution_status"]
      two_pos = run_cli("generalize")
      assert_equal "candidates_generated", two_pos["status"]
      refute_equal "missing_example", two_pos["status"]
      assert_equal "contain_positive_positive", two_pos["domain"]
      refute_equal "contain_positive_negative", two_pos["domain"]
      refute_equal "collection", two_pos["domain"]
      assert_equal ["contain_positive_positive"], two_pos["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 2]], two_pos["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 2]], two_pos["training_examples_checked"].map { |row| row["parity"] }
      two_pos_query = run_cli("ask", "--input", "[1]")
      assert_nil two_pos_query["answer"]
      refute_equal [1, 2], two_pos_query["answer"]
      two_pos_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 2], two_pos_observed["answer"]
      two_pos_witness = run_cli("distinguish")
      assert_equal [1], two_pos_witness["distinguishing_input"]
      refute_equal two_pos_witness["output_a"], two_pos_witness["output_b"]
      assert_equal 2, two_pos_witness["output_a"].size
      assert_equal 2, two_pos_witness["output_b"].size
      assert two_pos_witness["output_a"].all?(&:positive?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      two_pos_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", two_pos_replay["status"], two_pos_replay.inspect
      assert_equal false, two_pos_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, -2]; end")
      two_pos_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", two_pos_bad["status"], two_pos_bad.inspect
      assert_equal [1, -2], two_pos_bad.dig("counterexample", "observed")
      assert_equal false, two_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 1]; end")
      two_pos_rev_path = File.join(dir, "contain_exactly_two_positives_reversed_spec.rb")
      File.write(two_pos_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two positive matchers in reverse" do
            expect(Tags.for(1)).to contain_exactly(be_positive, be_positive)
          end
        end
      SPEC
      assert_equal true, [2, 1].all?(&:positive?)
      two_pos_rev_extract = run_cli("extract", "--spec", two_pos_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_pos_rev_extract["expectations"].first["execution_status"]
      two_pos_rev = run_cli("generalize")
      assert_equal "candidates_generated", two_pos_rev["status"]
      assert_equal "contain_positive_positive", two_pos_rev["domain"]
      assert_equal [[2, 1]], two_pos_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, two_pos_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      zero_two_pos_path = File.join(dir, "zero_contain_exactly_two_positives_spec.rb")
      File.write(zero_two_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims two positive matchers" do
            expect(Tags.for(1)).to contain_exactly(be_positive, be_positive)
          end
        end
      SPEC
      refute [0, 1].all?(&:positive?)
      zero_two_pos_extract = run_cli("extract", "--spec", zero_two_pos_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_two_pos_extract["expectations"].first["execution_status"]
      zero_two_pos = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_two_pos["status"]
      assert_equal "missing_example", zero_two_pos["status"]
      assert_equal false, zero_two_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2, 3]; end")
      extra_two_pos_path = File.join(dir, "extra_contain_exactly_two_positives_spec.rb")
      File.write(extra_two_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims two positive matchers with an extra member" do
            expect(Tags.for(1)).to contain_exactly(be_positive, be_positive)
          end
        end
      SPEC
      refute_equal 2, [1, 2, 3].size
      extra_two_pos_extract = run_cli("extract", "--spec", extra_two_pos_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", extra_two_pos_extract["expectations"].first["execution_status"]
      extra_two_pos = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", extra_two_pos["status"]
      assert_equal "missing_example", extra_two_pos["status"]
      assert_equal false, extra_two_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, -2]; end")
      two_neg_path = File.join(dir, "contain_exactly_two_negatives_spec.rb")
      File.write(two_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two negative matchers" do
            expect(Tags.for(1)).to contain_exactly(be_negative, be_negative)
          end
        end
      SPEC
      assert_equal true, [-1, -2].size == 2 && [-1, -2].all?(&:negative?)
      refute [-1, -2].all?(&:positive?)
      two_neg_extract = run_cli("extract", "--spec", two_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_neg_extract["expectations"].first["execution_status"]
      two_neg = run_cli("generalize")
      assert_equal "candidates_generated", two_neg["status"]
      refute_equal "missing_example", two_neg["status"]
      assert_equal "contain_negative_negative", two_neg["domain"]
      refute_equal "contain_positive_positive", two_neg["domain"]
      refute_equal "contain_positive_negative", two_neg["domain"]
      refute_equal "collection", two_neg["domain"]
      assert_equal ["contain_negative_negative"], two_neg["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-1, -2]], two_neg["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[-1, -2]], two_neg["training_examples_checked"].map { |row| row["parity"] }
      two_neg_query = run_cli("ask", "--input", "[1]")
      assert_nil two_neg_query["answer"]
      refute_equal [-1, -2], two_neg_query["answer"]
      two_neg_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [-1, -2], two_neg_observed["answer"]
      two_neg_witness = run_cli("distinguish")
      assert_equal [1], two_neg_witness["distinguishing_input"]
      refute_equal two_neg_witness["output_a"], two_neg_witness["output_b"]
      assert_equal 2, two_neg_witness["output_a"].size
      assert_equal 2, two_neg_witness["output_b"].size
      assert two_neg_witness["output_a"].all?(&:negative?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      two_neg_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", two_neg_replay["status"], two_neg_replay.inspect
      assert_equal false, two_neg_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, -2]; end")
      two_neg_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", two_neg_bad["status"], two_neg_bad.inspect
      assert_equal [1, -2], two_neg_bad.dig("counterexample", "observed")
      assert_equal false, two_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-2, -1]; end")
      two_neg_rev_path = File.join(dir, "contain_exactly_two_negatives_reversed_spec.rb")
      File.write(two_neg_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two negative matchers in reverse" do
            expect(Tags.for(1)).to contain_exactly(be_negative, be_negative)
          end
        end
      SPEC
      assert_equal true, [-2, -1].all?(&:negative?)
      two_neg_rev_extract = run_cli("extract", "--spec", two_neg_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_neg_rev_extract["expectations"].first["execution_status"]
      two_neg_rev = run_cli("generalize")
      assert_equal "candidates_generated", two_neg_rev["status"]
      assert_equal "contain_negative_negative", two_neg_rev["domain"]
      assert_equal [[-2, -1]], two_neg_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, two_neg_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, -1]; end")
      zero_two_neg_path = File.join(dir, "zero_contain_exactly_two_negatives_spec.rb")
      File.write(zero_two_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims two negative matchers" do
            expect(Tags.for(1)).to contain_exactly(be_negative, be_negative)
          end
        end
      SPEC
      refute [0, -1].all?(&:negative?)
      zero_two_neg_extract = run_cli("extract", "--spec", zero_two_neg_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_two_neg_extract["expectations"].first["execution_status"]
      zero_two_neg = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_two_neg["status"]
      assert_equal "missing_example", zero_two_neg["status"]
      assert_equal false, zero_two_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, -2, -3]; end")
      extra_two_neg_path = File.join(dir, "extra_contain_exactly_two_negatives_spec.rb")
      File.write(extra_two_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims two negative matchers with an extra member" do
            expect(Tags.for(1)).to contain_exactly(be_negative, be_negative)
          end
        end
      SPEC
      refute_equal 2, [-1, -2, -3].size
      extra_two_neg_extract = run_cli("extract", "--spec", extra_two_neg_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", extra_two_neg_extract["expectations"].first["execution_status"]
      extra_two_neg = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", extra_two_neg["status"]
      assert_equal "missing_example", extra_two_neg["status"]
      assert_equal false, extra_two_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, -2]; end")
      mixed_neg_lit_path = File.join(dir, "contain_exactly_mixed_negative_literal_spec.rb")
      File.write(mixed_neg_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a negative matcher" do
            expect(Tags.for(1)).to contain_exactly(-1, be_negative)
          end
        end
      SPEC
      assert_equal true, [-1, -2].include?(-1) && [-1, -2].any?(&:negative?)
      mixed_neg_lit_extract = run_cli("extract", "--spec", mixed_neg_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_neg_lit_extract["expectations"].first["execution_status"]
      mixed_neg_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_neg_lit["status"]
      refute_equal "missing_example", mixed_neg_lit["status"]
      assert_equal "contain_literal_negative", mixed_neg_lit["domain"]
      refute_equal "contain_negative_negative", mixed_neg_lit["domain"]
      refute_equal "collection", mixed_neg_lit["domain"]
      assert_equal ["contain_literal_negative"], mixed_neg_lit["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [-1], mixed_neg_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[-1, -2]], mixed_neg_lit["training_examples_checked"].map { |row| row["observed"] }
      mixed_neg_lit_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_neg_lit_query["answer"]
      refute_equal [-1, -2], mixed_neg_lit_query["answer"]
      mixed_neg_lit_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [-1, -2], mixed_neg_lit_observed["answer"]
      mixed_neg_lit_witness = run_cli("distinguish")
      assert_equal [1], mixed_neg_lit_witness["distinguishing_input"]
      refute_equal mixed_neg_lit_witness["output_a"], mixed_neg_lit_witness["output_b"]
      assert mixed_neg_lit_witness["output_a"].include?(-1)
      assert mixed_neg_lit_witness["output_b"].include?(-1)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_neg_lit_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_neg_lit_replay["status"], mixed_neg_lit_replay.inspect
      assert_equal false, mixed_neg_lit_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [-1, -1]; end")
      mixed_neg_lit_overlap = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_neg_lit_overlap["status"], mixed_neg_lit_overlap.inspect
      File.write(impl, "class Tags; def self.for(code) = [-2, -1]; end")
      mixed_neg_lit_other = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_neg_lit_other["status"], mixed_neg_lit_other.inspect
      File.write(impl, "class Tags; def self.for(code) = [-1, 0]; end")
      mixed_neg_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_neg_lit_bad["status"], mixed_neg_lit_bad.inspect
      assert_equal [-1, 0], mixed_neg_lit_bad.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [-1, -2.0]; end")
      mixed_neg_lit_float_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", mixed_neg_lit_float_replay["status"], mixed_neg_lit_float_replay.inspect
      refute_equal "counterexample", mixed_neg_lit_float_replay["status"]
      refute_equal "matched_on_probes", mixed_neg_lit_float_replay["status"]
      assert_equal false, mixed_neg_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, -2.0]; end")
      mixed_neg_float_path = File.join(dir, "contain_exactly_mixed_negative_float_spec.rb")
      File.write(mixed_neg_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a negative matcher with a float member" do
            expect(Tags.for(1)).to contain_exactly(-1, be_negative)
          end
        end
      SPEC
      mixed_neg_float_extract = run_cli("extract", "--spec", mixed_neg_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_neg_float_extract["expectations"].first["execution_status"]
      assert_equal [-1, -2.0], mixed_neg_float_extract["expectations"].first["observed_value"]
      mixed_neg_float = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_neg_float["status"]
      assert_equal "missing_example", mixed_neg_float["status"]
      assert_equal false, mixed_neg_float["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, 0]; end")
      mixed_neg_not_path = File.join(dir, "not_contain_exactly_mixed_negative_literal_spec.rb")
      File.write(mixed_neg_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and a negative matcher" do
            expect(Tags.for(1)).not_to contain_exactly(-1, be_negative)
          end
        end
      SPEC
      mixed_neg_not_extract = run_cli("extract", "--spec", mixed_neg_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_neg_not_extract["expectations"].first["execution_status"]
      mixed_neg_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_neg_not["status"]
      assert_equal "missing_example", mixed_neg_not["status"]
      assert_equal false, mixed_neg_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, -1]; end")
      mixed_zero_neg_lit_path = File.join(dir, "contain_exactly_mixed_zero_negative_literal_spec.rb")
      File.write(mixed_zero_neg_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a zero literal and a negative matcher" do
            expect(Tags.for(1)).to contain_exactly(0, be_negative)
          end
        end
      SPEC
      mixed_zero_neg_lit_extract = run_cli("extract", "--spec", mixed_zero_neg_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_zero_neg_lit_extract["expectations"].first["execution_status"]
      mixed_zero_neg_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_zero_neg_lit["status"]
      assert_equal "contain_literal_negative", mixed_zero_neg_lit["domain"]
      assert_equal [0], mixed_zero_neg_lit["training_examples_checked"].map { |row| row["literal"] }
      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      mixed_zero_neg_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_zero_neg_lit_bad["status"], mixed_zero_neg_lit_bad.inspect
      assert_equal false, mixed_zero_neg_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, -2]; end")
      mixed_pos_neg_lit_path = File.join(dir, "contain_exactly_mixed_positive_negative_literal_spec.rb")
      File.write(mixed_pos_neg_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a positive literal and a negative matcher" do
            expect(Tags.for(1)).to contain_exactly(1, be_negative)
          end
        end
      SPEC
      mixed_pos_neg_lit_extract = run_cli("extract", "--spec", mixed_pos_neg_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_pos_neg_lit_extract["expectations"].first["execution_status"]
      mixed_pos_neg_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_pos_neg_lit["status"]
      assert_equal "contain_literal_negative", mixed_pos_neg_lit["domain"]
      assert_equal [1], mixed_pos_neg_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      assert_equal false, mixed_pos_neg_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-2, -1]; end")
      match_array_neg_lit_path = File.join(dir, "match_array_mixed_negative_literal_spec.rb")
      File.write(match_array_neg_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a literal and a negative matcher" do
            expect(Tags.for(1)).to match_array([-1, be_negative])
          end
        end
      SPEC
      match_array_neg_lit_extract = run_cli("extract", "--spec", match_array_neg_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_neg_lit_extract["expectations"].first["execution_status"]
      match_array_neg_lit = run_cli("generalize")
      assert_equal "candidates_generated", match_array_neg_lit["status"]
      assert_equal "contain_literal_negative", match_array_neg_lit["domain"]
      assert_equal [[-2, -1]], match_array_neg_lit["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_neg_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end")
      mixed_nil_lit_path = File.join(dir, "contain_exactly_mixed_nil_literal_spec.rb")
      File.write(mixed_nil_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a nil matcher" do
            expect(Tags.for(1)).to contain_exactly(1, be_nil)
          end
        end
      SPEC
      assert_equal true, [1, nil].include?(1) && [1, nil].any?(&:nil?)
      refute [1, false].any?(&:nil?)
      mixed_nil_lit_extract = run_cli("extract", "--spec", mixed_nil_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_nil_lit_extract["expectations"].first["execution_status"]
      mixed_nil_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_nil_lit["status"]
      refute_equal "missing_example", mixed_nil_lit["status"]
      assert_equal "contain_literal_nil", mixed_nil_lit["domain"]
      refute_equal "contain_literal_negative", mixed_nil_lit["domain"]
      refute_equal "nil", mixed_nil_lit["domain"]
      refute_equal "collection", mixed_nil_lit["domain"]
      assert_equal ["contain_literal_nil"], mixed_nil_lit["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], mixed_nil_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, nil]], mixed_nil_lit["training_examples_checked"].map { |row| row["observed"] }
      mixed_nil_lit_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_nil_lit_query["answer"]
      refute_equal [1, nil], mixed_nil_lit_query["answer"]
      mixed_nil_lit_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, nil], mixed_nil_lit_observed["answer"]
      mixed_nil_lit_witness = run_cli("distinguish")
      assert_equal [1], mixed_nil_lit_witness["distinguishing_input"]
      refute_equal mixed_nil_lit_witness["output_a"], mixed_nil_lit_witness["output_b"]
      assert mixed_nil_lit_witness["output_a"].include?(1)
      assert mixed_nil_lit_witness["output_b"].include?(1)
      assert mixed_nil_lit_witness["output_a"].include?(nil)
      assert mixed_nil_lit_witness["output_b"].include?(nil)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_nil_lit_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_nil_lit_replay["status"], mixed_nil_lit_replay.inspect
      assert_equal "verified_on_probes", mixed_nil_lit_replay["translation"]
      assert_operator mixed_nil_lit_replay["checked_output_probes"], :>=, 7
      assert_equal false, mixed_nil_lit_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      mixed_nil_lit_reversed = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_nil_lit_reversed["status"], mixed_nil_lit_reversed.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      mixed_nil_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_nil_lit_bad["status"], mixed_nil_lit_bad.inspect
      assert_equal [1, false], mixed_nil_lit_bad.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [1.0, nil]; end")
      mixed_nil_lit_float_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", mixed_nil_lit_float_replay["status"], mixed_nil_lit_float_replay.inspect
      refute_equal "counterexample", mixed_nil_lit_float_replay["status"]
      refute_equal "matched_on_probes", mixed_nil_lit_float_replay["status"]
      assert_equal false, mixed_nil_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, nil]; end")
      mixed_nil_float_path = File.join(dir, "contain_exactly_mixed_nil_float_spec.rb")
      File.write(mixed_nil_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a nil matcher with a float member" do
            expect(Tags.for(1)).to contain_exactly(1, be_nil)
          end
        end
      SPEC
      mixed_nil_float_extract = run_cli("extract", "--spec", mixed_nil_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_nil_float_extract["expectations"].first["execution_status"]
      assert_equal [1.0, nil], mixed_nil_float_extract["expectations"].first["observed_value"]
      mixed_nil_float = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_nil_float["status"]
      assert_equal "missing_example", mixed_nil_float["status"]
      assert_equal false, mixed_nil_float["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      mixed_nil_not_path = File.join(dir, "not_contain_exactly_mixed_nil_literal_spec.rb")
      File.write(mixed_nil_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and a nil matcher" do
            expect(Tags.for(1)).not_to contain_exactly(1, be_nil)
          end
        end
      SPEC
      mixed_nil_not_extract = run_cli("extract", "--spec", mixed_nil_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_nil_not_extract["expectations"].first["execution_status"]
      mixed_nil_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_nil_not["status"]
      assert_equal "missing_example", mixed_nil_not["status"]
      assert_equal false, mixed_nil_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end")
      include_literal_nil_path = File.join(dir, "include_literal_nil_spec.rb")
      File.write(include_literal_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a literal and a nil matcher" do
            expect(Tags.for(1)).to include(1, be_nil)
          end
        end
      SPEC
      include_literal_nil_has_both = ->(values) { values.is_a?(Array) && values.include?(1) && values.any?(&:nil?) }
      assert_equal true, include_literal_nil_has_both.call([1, nil])
      assert_equal true, include_literal_nil_has_both.call([nil, 1])
      assert_equal true, include_literal_nil_has_both.call([1, nil, 0])
      assert_equal true, include_literal_nil_has_both.call([1, nil, []])
      refute include_literal_nil_has_both.call([1])
      refute include_literal_nil_has_both.call([nil])
      refute include_literal_nil_has_both.call([1, false])
      refute include_literal_nil_has_both.call([2, nil])
      include_literal_nil_extract = run_cli("extract", "--spec", include_literal_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_nil_extract["expectations"].first["execution_status"]
      include_literal_nil = run_cli("generalize")
      assert_equal "candidates_generated", include_literal_nil["status"]
      refute_equal "missing_example", include_literal_nil["status"]
      assert_equal "include_literal_nil", include_literal_nil["domain"]
      refute_equal "contain_literal_nil", include_literal_nil["domain"]
      refute_equal "include_be_nil_truthy", include_literal_nil["domain"]
      refute_equal "collection", include_literal_nil["domain"]
      assert_equal ["include_literal_nil"], include_literal_nil["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], include_literal_nil["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, nil]], include_literal_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_literal_nil.fetch("candidates").size
      include_literal_nil_outputs = include_literal_nil.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_literal_nil_outputs, [1, nil]
      assert_includes include_literal_nil_outputs, [nil, 1]
      refute_includes include_literal_nil_outputs, [1, false]
      include_literal_nil_query = run_cli("ask", "--input", "[1]")
      assert_nil include_literal_nil_query["answer"]
      refute_equal [1, nil], include_literal_nil_query["answer"]
      include_literal_nil_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_nil_replay["status"], include_literal_nil_replay.inspect
      assert_equal "verified_on_probes", include_literal_nil_replay["translation"]
      assert_equal false, include_literal_nil_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, nil, 0]; end")
      include_literal_nil_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_nil_extra["status"], include_literal_nil_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, nil, []]; end")
      include_literal_nil_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_nil_array["status"], include_literal_nil_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_literal_nil_literal_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_nil_literal_only["status"], include_literal_nil_literal_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil]; end")
      include_literal_nil_nil_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_nil_nil_only["status"], include_literal_nil_nil_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [1.0, nil]; end")
      include_literal_nil_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_literal_nil_float["status"], include_literal_nil_float.inspect
      refute_equal "matched_on_probes", include_literal_nil_float["status"]
      assert_equal false, include_literal_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1, 0]; end")
      include_literal_nil_rev_path = File.join(dir, "include_be_nil_literal_spec.rb")
      File.write(include_literal_nil_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_nil, 1)
          end
        end
      SPEC
      include_literal_nil_rev_extract = run_cli("extract", "--spec", include_literal_nil_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_nil_rev_extract["expectations"].first["execution_status"]
      include_literal_nil_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_literal_nil_rev["status"]
      assert_equal "include_literal_nil", include_literal_nil_rev["domain"]
      assert_equal [[nil, 1, 0]], include_literal_nil_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_literal_nil_rev.fetch("candidates").size
      assert_equal false, include_literal_nil_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, nil, []]; end")
      include_literal_nil_array_train_path = File.join(dir, "include_literal_nil_array_spec.rb")
      File.write(include_literal_nil_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a literal, a nil matcher, and an array extra" do
            expect(Tags.for(1)).to include(1, be_nil)
          end
        end
      SPEC
      include_literal_nil_array_train_extract = run_cli("extract", "--spec", include_literal_nil_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_nil_array_train_extract["expectations"].first["execution_status"]
      include_literal_nil_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_nil_array_train["status"]
      assert_equal "missing_example", include_literal_nil_array_train["status"]
      assert_equal false, include_literal_nil_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, nil]; end")
      include_literal_nil_float_train_path = File.join(dir, "include_literal_nil_float_spec.rb")
      File.write(include_literal_nil_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a float member and a nil matcher" do
            expect(Tags.for(1)).to include(1, be_nil)
          end
        end
      SPEC
      include_literal_nil_float_train_extract = run_cli("extract", "--spec", include_literal_nil_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_nil_float_train_extract["expectations"].first["execution_status"]
      include_literal_nil_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_nil_float_train["status"]
      assert_equal "missing_example", include_literal_nil_float_train["status"]
      assert_equal false, include_literal_nil_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      include_literal_nil_not_path = File.join(dir, "not_include_literal_nil_spec.rb")
      File.write(include_literal_nil_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and a nil matcher" do
            expect(Tags.for(1)).not_to include(1, be_nil)
          end
        end
      SPEC
      include_literal_nil_not_extract = run_cli("extract", "--spec", include_literal_nil_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_nil_not_extract["expectations"].first["execution_status"]
      include_literal_nil_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_nil_not["status"]
      assert_equal "missing_example", include_literal_nil_not["status"]
      assert_equal false, include_literal_nil_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      include_literal_falsey_path = File.join(dir, "include_literal_falsey_spec.rb")
      File.write(include_literal_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a literal and a falsey matcher" do
            expect(Tags.for(1)).to include(1, be_falsey)
          end
        end
      SPEC
      include_literal_falsey_has_both = ->(values) { values.is_a?(Array) && values.include?(1) && values.any? { |item| item == false || item.nil? } }
      assert_equal true, include_literal_falsey_has_both.call([1, false])
      assert_equal true, include_literal_falsey_has_both.call([false, 1])
      assert_equal true, include_literal_falsey_has_both.call([1, nil])
      assert_equal true, include_literal_falsey_has_both.call([1, false, 0])
      assert_equal true, include_literal_falsey_has_both.call([1, nil, []])
      refute include_literal_falsey_has_both.call([1])
      refute include_literal_falsey_has_both.call([false])
      refute include_literal_falsey_has_both.call([nil])
      refute include_literal_falsey_has_both.call([1, 0])
      refute include_literal_falsey_has_both.call([2, false])
      include_literal_falsey_extract = run_cli("extract", "--spec", include_literal_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_falsey_extract["expectations"].first["execution_status"]
      include_literal_falsey = run_cli("generalize")
      assert_equal "candidates_generated", include_literal_falsey["status"]
      refute_equal "missing_example", include_literal_falsey["status"]
      assert_equal "include_literal_falsey", include_literal_falsey["domain"]
      refute_equal "contain_literal_falsey", include_literal_falsey["domain"]
      refute_equal "include_literal_nil", include_literal_falsey["domain"]
      refute_equal "collection", include_literal_falsey["domain"]
      assert_equal ["include_literal_falsey"], include_literal_falsey["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], include_literal_falsey["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, false]], include_literal_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_literal_falsey.fetch("candidates").size
      include_literal_falsey_outputs = include_literal_falsey.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_literal_falsey_outputs, [1, false]
      assert_includes include_literal_falsey_outputs, [false, 1]
      refute_includes include_literal_falsey_outputs, [1, 0]
      include_literal_falsey_query = run_cli("ask", "--input", "[1]")
      assert_nil include_literal_falsey_query["answer"]
      refute_equal [1, false], include_literal_falsey_query["answer"]
      include_literal_falsey_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_falsey_replay["status"], include_literal_falsey_replay.inspect
      assert_equal "verified_on_probes", include_literal_falsey_replay["translation"]
      assert_equal false, include_literal_falsey_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, false, 0]; end")
      include_literal_falsey_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_falsey_extra["status"], include_literal_falsey_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, nil, []]; end")
      include_literal_falsey_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_falsey_array["status"], include_literal_falsey_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_literal_falsey_literal_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_falsey_literal_only["status"], include_literal_falsey_literal_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      include_literal_falsey_false_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_falsey_false_only["status"], include_literal_falsey_false_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      include_literal_falsey_zero = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_falsey_zero["status"], include_literal_falsey_zero.inspect
      File.write(impl, "class Tags; def self.for(code) = [1.0, false]; end")
      include_literal_falsey_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_literal_falsey_float["status"], include_literal_falsey_float.inspect
      refute_equal "matched_on_probes", include_literal_falsey_float["status"]
      assert_equal false, include_literal_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, 1, 0]; end")
      include_literal_falsey_rev_path = File.join(dir, "include_be_falsey_literal_spec.rb")
      File.write(include_literal_falsey_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_falsey, 1)
          end
        end
      SPEC
      include_literal_falsey_rev_extract = run_cli("extract", "--spec", include_literal_falsey_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_falsey_rev_extract["expectations"].first["execution_status"]
      include_literal_falsey_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_literal_falsey_rev["status"]
      assert_equal "include_literal_falsey", include_literal_falsey_rev["domain"]
      assert_equal [[false, 1, 0]], include_literal_falsey_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_literal_falsey_rev.fetch("candidates").size
      assert_equal false, include_literal_falsey_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false, []]; end")
      include_literal_falsey_array_train_path = File.join(dir, "include_literal_falsey_array_spec.rb")
      File.write(include_literal_falsey_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a literal, a falsey matcher, and an array extra" do
            expect(Tags.for(1)).to include(1, be_falsey)
          end
        end
      SPEC
      include_literal_falsey_array_train_extract = run_cli("extract", "--spec", include_literal_falsey_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_falsey_array_train_extract["expectations"].first["execution_status"]
      include_literal_falsey_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_falsey_array_train["status"]
      assert_equal "missing_example", include_literal_falsey_array_train["status"]
      assert_equal false, include_literal_falsey_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, false]; end")
      include_literal_falsey_float_train_path = File.join(dir, "include_literal_falsey_float_spec.rb")
      File.write(include_literal_falsey_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a float member and a falsey matcher" do
            expect(Tags.for(1)).to include(1, be_falsey)
          end
        end
      SPEC
      include_literal_falsey_float_train_extract = run_cli("extract", "--spec", include_literal_falsey_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_falsey_float_train_extract["expectations"].first["execution_status"]
      include_literal_falsey_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_falsey_float_train["status"]
      assert_equal "missing_example", include_literal_falsey_float_train["status"]
      assert_equal false, include_literal_falsey_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      include_literal_falsey_not_path = File.join(dir, "not_include_literal_falsey_spec.rb")
      File.write(include_literal_falsey_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and a falsey matcher" do
            expect(Tags.for(1)).not_to include(1, be_falsey)
          end
        end
      SPEC
      include_literal_falsey_not_extract = run_cli("extract", "--spec", include_literal_falsey_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_falsey_not_extract["expectations"].first["execution_status"]
      include_literal_falsey_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_falsey_not["status"]
      assert_equal "missing_example", include_literal_falsey_not["status"]
      assert_equal false, include_literal_falsey_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, nil, 0]; end")
      include_literal_literal_nil_path = File.join(dir, "include_literal_literal_nil_spec.rb")
      File.write(include_literal_literal_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a literal and a nil literal" do
            expect(Tags.for(1)).to include(1, nil)
          end
        end
      SPEC
      include_literal_literal_nil_extract = run_cli("extract", "--spec", include_literal_literal_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_literal_nil_extract["expectations"].first["execution_status"]
      include_literal_literal_nil = run_cli("generalize")
      assert_equal "candidates_generated", include_literal_literal_nil["status"]
      refute_equal "missing_example", include_literal_literal_nil["status"]
      assert_equal "include_literal_nil_literals", include_literal_literal_nil["domain"]
      refute_equal "include_literal_falsey", include_literal_literal_nil["domain"]
      refute_equal "include_literal_nil", include_literal_literal_nil["domain"]
      refute_equal "include", include_literal_literal_nil["domain"]
      refute_equal "collection", include_literal_literal_nil["domain"]
      assert_equal ["include_literal_nil_literals"], include_literal_literal_nil["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], include_literal_literal_nil["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, nil, 0]], include_literal_literal_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_literal_literal_nil.fetch("candidates").size
      include_literal_literal_nil_outputs = include_literal_literal_nil.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_literal_literal_nil_outputs, [1, nil, 0]
      assert_includes include_literal_literal_nil_outputs, [1, nil]
      refute_includes include_literal_literal_nil_outputs, [1, false]
      include_literal_literal_nil_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_literal_nil_replay["status"], include_literal_literal_nil_replay.inspect
      assert_equal "verified_on_probes", include_literal_literal_nil_replay["translation"]
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_literal_literal_nil_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_literal_nil_only["status"], include_literal_literal_nil_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [1.0, nil]; end")
      include_literal_literal_nil_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_literal_literal_nil_float["status"], include_literal_literal_nil_float.inspect
      assert_equal false, include_literal_literal_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      include_literal_nil_literals_not_path = File.join(dir, "not_include_literal_nil_literals_spec.rb")
      File.write(include_literal_nil_literals_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and a nil literal" do
            expect(Tags.for(1)).not_to include(1, nil)
          end
        end
      SPEC
      include_literal_nil_literals_not_extract = run_cli("extract", "--spec", include_literal_nil_literals_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_nil_literals_not_extract["expectations"].first["execution_status"]
      include_literal_nil_literals_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_nil_literals_not["status"]
      assert_equal "missing_example", include_literal_nil_literals_not["status"]
      assert_equal false, include_literal_nil_literals_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      include_literal_false_path = File.join(dir, "include_literal_false_spec.rb")
      File.write(include_literal_false_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a literal and a false literal" do
            expect(Tags.for(1)).to include(1, false)
          end
        end
      SPEC
      include_literal_false_has_both = ->(values) { values.is_a?(Array) && values.include?(1) && values.include?(false) }
      assert_equal true, include_literal_false_has_both.call([1, false])
      assert_equal true, include_literal_false_has_both.call([false, 1])
      assert_equal true, include_literal_false_has_both.call([1, false, 0])
      assert_equal true, include_literal_false_has_both.call([1, false, []])
      refute include_literal_false_has_both.call([1])
      refute include_literal_false_has_both.call([false])
      refute include_literal_false_has_both.call([1, nil])
      refute include_literal_false_has_both.call([2, false])
      refute include_literal_false_has_both.call([0, false])
      include_literal_false_extract = run_cli("extract", "--spec", include_literal_false_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_false_extract["expectations"].first["execution_status"]
      include_literal_false = run_cli("generalize")
      assert_equal "candidates_generated", include_literal_false["status"]
      refute_equal "missing_example", include_literal_false["status"]
      assert_equal "include_literal_false_literals", include_literal_false["domain"]
      refute_equal "include_literal_falsey", include_literal_false["domain"]
      refute_equal "include_literal_nil_literals", include_literal_false["domain"]
      refute_equal "include", include_literal_false["domain"]
      refute_equal "collection", include_literal_false["domain"]
      assert_equal ["include_literal_false_literals"], include_literal_false["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], include_literal_false["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, false]], include_literal_false["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_literal_false.fetch("candidates").size
      include_literal_false_outputs = include_literal_false.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_literal_false_outputs, [1, false]
      assert_includes include_literal_false_outputs, [false, 1]
      refute_includes include_literal_false_outputs, [1, nil]
      include_literal_false_query = run_cli("ask", "--input", "[1]")
      assert_nil include_literal_false_query["answer"]
      refute_equal [1, false], include_literal_false_query["answer"]
      include_literal_false_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_false_replay["status"], include_literal_false_replay.inspect
      assert_equal "verified_on_probes", include_literal_false_replay["translation"]
      assert_equal false, include_literal_false_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, false, 0]; end")
      include_literal_false_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_false_extra["status"], include_literal_false_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, false, []]; end")
      include_literal_false_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_false_array["status"], include_literal_false_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_literal_false_literal_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_false_literal_only["status"], include_literal_false_literal_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      include_literal_false_false_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_false_false_only["status"], include_literal_false_false_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end")
      include_literal_false_nil = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_false_nil["status"], include_literal_false_nil.inspect
      File.write(impl, "class Tags; def self.for(code) = [1.0, false]; end")
      include_literal_false_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_literal_false_float["status"], include_literal_false_float.inspect
      refute_equal "matched_on_probes", include_literal_false_float["status"]
      assert_equal false, include_literal_false["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, 1, 0]; end")
      include_literal_false_rev_path = File.join(dir, "include_false_literal_spec.rb")
      File.write(include_literal_false_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed literal order and extra members" do
            expect(Tags.for(1)).to include(false, 1)
          end
        end
      SPEC
      include_literal_false_rev_extract = run_cli("extract", "--spec", include_literal_false_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_false_rev_extract["expectations"].first["execution_status"]
      include_literal_false_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_literal_false_rev["status"]
      assert_equal "include_literal_false_literals", include_literal_false_rev["domain"]
      assert_equal [[false, 1, 0]], include_literal_false_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_literal_false_rev.fetch("candidates").size
      assert_equal false, include_literal_false_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false, []]; end")
      include_literal_false_array_train_path = File.join(dir, "include_literal_false_array_spec.rb")
      File.write(include_literal_false_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a literal, a false literal, and an array extra" do
            expect(Tags.for(1)).to include(1, false)
          end
        end
      SPEC
      include_literal_false_array_train_extract = run_cli("extract", "--spec", include_literal_false_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_false_array_train_extract["expectations"].first["execution_status"]
      include_literal_false_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_false_array_train["status"]
      assert_equal "missing_example", include_literal_false_array_train["status"]
      assert_equal false, include_literal_false_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, false]; end")
      include_literal_false_float_train_path = File.join(dir, "include_literal_false_float_spec.rb")
      File.write(include_literal_false_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a float member and a false literal" do
            expect(Tags.for(1)).to include(1, false)
          end
        end
      SPEC
      include_literal_false_float_train_extract = run_cli("extract", "--spec", include_literal_false_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_false_float_train_extract["expectations"].first["execution_status"]
      include_literal_false_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_false_float_train["status"]
      assert_equal "missing_example", include_literal_false_float_train["status"]
      assert_equal false, include_literal_false_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      include_literal_false_not_path = File.join(dir, "not_include_literal_false_spec.rb")
      File.write(include_literal_false_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and a false literal" do
            expect(Tags.for(1)).not_to include(1, false)
          end
        end
      SPEC
      include_literal_false_not_extract = run_cli("extract", "--spec", include_literal_false_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_false_not_extract["expectations"].first["execution_status"]
      include_literal_false_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_false_not["status"]
      assert_equal "missing_example", include_literal_false_not["status"]
      assert_equal false, include_literal_false_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true]; end")
      include_literal_true_path = File.join(dir, "include_literal_true_spec.rb")
      File.write(include_literal_true_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a literal and a true literal" do
            expect(Tags.for(1)).to include(1, true)
          end
        end
      SPEC
      include_literal_true_has_both = ->(values) { values.is_a?(Array) && values.include?(1) && values.include?(true) }
      assert_equal true, include_literal_true_has_both.call([1, true])
      assert_equal true, include_literal_true_has_both.call([true, 1])
      assert_equal true, include_literal_true_has_both.call([1, true, 0])
      assert_equal true, include_literal_true_has_both.call([1, true, []])
      refute include_literal_true_has_both.call([1])
      refute include_literal_true_has_both.call([true])
      refute include_literal_true_has_both.call([1, false])
      refute include_literal_true_has_both.call([2, true])
      refute include_literal_true_has_both.call([0, true])
      include_literal_true_extract = run_cli("extract", "--spec", include_literal_true_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_true_extract["expectations"].first["execution_status"]
      include_literal_true = run_cli("generalize")
      assert_equal "candidates_generated", include_literal_true["status"]
      refute_equal "missing_example", include_literal_true["status"]
      assert_equal "include_literal_true_literals", include_literal_true["domain"]
      refute_equal "include_true_false", include_literal_true["domain"]
      refute_equal "include_literal_false_literals", include_literal_true["domain"]
      refute_equal "include", include_literal_true["domain"]
      refute_equal "collection", include_literal_true["domain"]
      assert_equal ["include_literal_true_literals"], include_literal_true["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], include_literal_true["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, true]], include_literal_true["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_literal_true.fetch("candidates").size
      include_literal_true_outputs = include_literal_true.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_literal_true_outputs, [1, true]
      assert_includes include_literal_true_outputs, [true, 1]
      refute_includes include_literal_true_outputs, [1, false]
      include_literal_true_query = run_cli("ask", "--input", "[1]")
      assert_nil include_literal_true_query["answer"]
      refute_equal [1, true], include_literal_true_query["answer"]
      include_literal_true_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_true_replay["status"], include_literal_true_replay.inspect
      assert_equal "verified_on_probes", include_literal_true_replay["translation"]
      assert_equal false, include_literal_true_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, true, 0]; end")
      include_literal_true_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_true_extra["status"], include_literal_true_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, true, []]; end")
      include_literal_true_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_literal_true_array["status"], include_literal_true_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_literal_true_literal_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_true_literal_only["status"], include_literal_true_literal_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      include_literal_true_true_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_true_true_only["status"], include_literal_true_true_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      include_literal_true_false = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_literal_true_false["status"], include_literal_true_false.inspect
      File.write(impl, "class Tags; def self.for(code) = [1.0, true]; end")
      include_literal_true_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_literal_true_float["status"], include_literal_true_float.inspect
      refute_equal "matched_on_probes", include_literal_true_float["status"]
      assert_equal false, include_literal_true["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, 1, 0]; end")
      include_literal_true_rev_path = File.join(dir, "include_true_literal_spec.rb")
      File.write(include_literal_true_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed literal order and extra members" do
            expect(Tags.for(1)).to include(true, 1)
          end
        end
      SPEC
      include_literal_true_rev_extract = run_cli("extract", "--spec", include_literal_true_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_true_rev_extract["expectations"].first["execution_status"]
      include_literal_true_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_literal_true_rev["status"]
      assert_equal "include_literal_true_literals", include_literal_true_rev["domain"]
      assert_equal [[true, 1, 0]], include_literal_true_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_literal_true_rev.fetch("candidates").size
      assert_equal false, include_literal_true_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, []]; end")
      include_literal_true_array_train_path = File.join(dir, "include_literal_true_array_spec.rb")
      File.write(include_literal_true_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a literal, a true literal, and an array extra" do
            expect(Tags.for(1)).to include(1, true)
          end
        end
      SPEC
      include_literal_true_array_train_extract = run_cli("extract", "--spec", include_literal_true_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_true_array_train_extract["expectations"].first["execution_status"]
      include_literal_true_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_true_array_train["status"]
      assert_equal "missing_example", include_literal_true_array_train["status"]
      assert_equal false, include_literal_true_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, true]; end")
      include_literal_true_float_train_path = File.join(dir, "include_literal_true_float_spec.rb")
      File.write(include_literal_true_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a float member and a true literal" do
            expect(Tags.for(1)).to include(1, true)
          end
        end
      SPEC
      include_literal_true_float_train_extract = run_cli("extract", "--spec", include_literal_true_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_true_float_train_extract["expectations"].first["execution_status"]
      include_literal_true_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_true_float_train["status"]
      assert_equal "missing_example", include_literal_true_float_train["status"]
      assert_equal false, include_literal_true_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      include_literal_true_not_path = File.join(dir, "not_include_literal_true_spec.rb")
      File.write(include_literal_true_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and a true literal" do
            expect(Tags.for(1)).not_to include(1, true)
          end
        end
      SPEC
      include_literal_true_not_extract = run_cli("extract", "--spec", include_literal_true_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_true_not_extract["expectations"].first["execution_status"]
      include_literal_true_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_true_not["status"]
      assert_equal "missing_example", include_literal_true_not["status"]
      assert_equal false, include_literal_true_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_literal_truthy_unspecified_path = File.join(dir, "include_literal_truthy_unspecified_spec.rb")
      File.write(include_literal_truthy_unspecified_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a literal and a truthy matcher" do
            expect(Tags.for(1)).to include(1, be_truthy)
          end
        end
      SPEC
      include_literal_truthy_unspecified_extract = run_cli("extract", "--spec", include_literal_truthy_unspecified_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_literal_truthy_unspecified_extract["expectations"].first["execution_status"]
      include_literal_truthy_unspecified = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_literal_truthy_unspecified["status"]
      assert_equal "missing_example", include_literal_truthy_unspecified["status"]
      assert_equal false, include_literal_truthy_unspecified["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, nil]; end")
      mixed_zero_nil_lit_path = File.join(dir, "contain_exactly_mixed_zero_nil_literal_spec.rb")
      File.write(mixed_zero_nil_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a zero literal and a nil matcher" do
            expect(Tags.for(1)).to contain_exactly(0, be_nil)
          end
        end
      SPEC
      mixed_zero_nil_lit_extract = run_cli("extract", "--spec", mixed_zero_nil_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_zero_nil_lit_extract["expectations"].first["execution_status"]
      mixed_zero_nil_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_zero_nil_lit["status"]
      assert_equal "contain_literal_nil", mixed_zero_nil_lit["domain"]
      assert_equal [0], mixed_zero_nil_lit["training_examples_checked"].map { |row| row["literal"] }
      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      mixed_zero_nil_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_zero_nil_lit_bad["status"], mixed_zero_nil_lit_bad.inspect
      assert_equal false, mixed_zero_nil_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, nil]; end")
      mixed_neg_nil_lit_path = File.join(dir, "contain_exactly_mixed_negative_nil_literal_spec.rb")
      File.write(mixed_neg_nil_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a negative literal and a nil matcher" do
            expect(Tags.for(1)).to contain_exactly(-1, be_nil)
          end
        end
      SPEC
      mixed_neg_nil_lit_extract = run_cli("extract", "--spec", mixed_neg_nil_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_neg_nil_lit_extract["expectations"].first["execution_status"]
      mixed_neg_nil_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_neg_nil_lit["status"]
      assert_equal "contain_literal_nil", mixed_neg_nil_lit["domain"]
      assert_equal [-1], mixed_neg_nil_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      assert_equal false, mixed_neg_nil_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      match_array_nil_lit_path = File.join(dir, "match_array_mixed_nil_literal_spec.rb")
      File.write(match_array_nil_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a literal and a nil matcher" do
            expect(Tags.for(1)).to match_array([1, be_nil])
          end
        end
      SPEC
      match_array_nil_lit_extract = run_cli("extract", "--spec", match_array_nil_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_nil_lit_extract["expectations"].first["execution_status"]
      match_array_nil_lit = run_cli("generalize")
      assert_equal "candidates_generated", match_array_nil_lit["status"]
      assert_equal "contain_literal_nil", match_array_nil_lit["domain"]
      assert_equal [[nil, 1]], match_array_nil_lit["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_nil_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      mixed_falsey_lit_path = File.join(dir, "contain_exactly_mixed_falsey_literal_spec.rb")
      File.write(mixed_falsey_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a falsey matcher" do
            expect(Tags.for(1)).to contain_exactly(1, be_falsey)
          end
        end
      SPEC
      assert_equal true, [1, false].include?(1) && ([false, nil].include?([1, false][1]))
      refute [1, 0][1] == false || [1, 0][1].nil?
      mixed_falsey_lit_extract = run_cli("extract", "--spec", mixed_falsey_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_falsey_lit_extract["expectations"].first["execution_status"]
      mixed_falsey_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_falsey_lit["status"]
      refute_equal "missing_example", mixed_falsey_lit["status"]
      assert_equal "contain_literal_falsey", mixed_falsey_lit["domain"]
      refute_equal "contain_literal_nil", mixed_falsey_lit["domain"]
      refute_equal "falsey", mixed_falsey_lit["domain"]
      refute_equal "collection", mixed_falsey_lit["domain"]
      assert_equal ["contain_literal_falsey"], mixed_falsey_lit["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], mixed_falsey_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, false]], mixed_falsey_lit["training_examples_checked"].map { |row| row["observed"] }
      mixed_falsey_lit_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_falsey_lit_query["answer"]
      refute_equal [1, false], mixed_falsey_lit_query["answer"]
      mixed_falsey_lit_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, false], mixed_falsey_lit_observed["answer"]
      mixed_falsey_lit_witness = run_cli("distinguish")
      assert_equal [1], mixed_falsey_lit_witness["distinguishing_input"]
      refute_equal mixed_falsey_lit_witness["output_a"], mixed_falsey_lit_witness["output_b"]
      assert mixed_falsey_lit_witness["output_a"].include?(1)
      assert mixed_falsey_lit_witness["output_b"].include?(1)
      assert(mixed_falsey_lit_witness["output_a"].any? { |item| item == false || item.nil? })
      assert(mixed_falsey_lit_witness["output_b"].any? { |item| item == false || item.nil? })
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_falsey_lit_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_falsey_lit_replay["status"], mixed_falsey_lit_replay.inspect
      assert_equal "verified_on_probes", mixed_falsey_lit_replay["translation"]
      assert_equal false, mixed_falsey_lit_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      mixed_falsey_lit_nil = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_falsey_lit_nil["status"], mixed_falsey_lit_nil.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      mixed_falsey_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_falsey_lit_bad["status"], mixed_falsey_lit_bad.inspect
      assert_equal [1, 0], mixed_falsey_lit_bad.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [1.0, false]; end")
      mixed_falsey_lit_float_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", mixed_falsey_lit_float_replay["status"], mixed_falsey_lit_float_replay.inspect
      refute_equal "counterexample", mixed_falsey_lit_float_replay["status"]
      refute_equal "matched_on_probes", mixed_falsey_lit_float_replay["status"]
      assert_equal false, mixed_falsey_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, false]; end")
      mixed_falsey_float_path = File.join(dir, "contain_exactly_mixed_falsey_float_spec.rb")
      File.write(mixed_falsey_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a falsey matcher with a float member" do
            expect(Tags.for(1)).to contain_exactly(1, be_falsey)
          end
        end
      SPEC
      mixed_falsey_float_extract = run_cli("extract", "--spec", mixed_falsey_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_falsey_float_extract["expectations"].first["execution_status"]
      assert_equal [1.0, false], mixed_falsey_float_extract["expectations"].first["observed_value"]
      mixed_falsey_float = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_falsey_float["status"]
      assert_equal "missing_example", mixed_falsey_float["status"]
      assert_equal false, mixed_falsey_float["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      mixed_falsey_not_path = File.join(dir, "not_contain_exactly_mixed_falsey_literal_spec.rb")
      File.write(mixed_falsey_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and a falsey matcher" do
            expect(Tags.for(1)).not_to contain_exactly(1, be_falsey)
          end
        end
      SPEC
      mixed_falsey_not_extract = run_cli("extract", "--spec", mixed_falsey_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_falsey_not_extract["expectations"].first["execution_status"]
      mixed_falsey_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_falsey_not["status"]
      assert_equal "missing_example", mixed_falsey_not["status"]
      assert_equal false, mixed_falsey_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      mixed_falsey_bool_path = File.join(dir, "contain_exactly_boolean_falsey_literal_spec.rb")
      File.write(mixed_falsey_bool_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a false literal and a falsey matcher" do
            expect(Tags.for(1)).to contain_exactly(false, be_falsey)
          end
        end
      SPEC
      mixed_falsey_bool_extract = run_cli("extract", "--spec", mixed_falsey_bool_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_falsey_bool_extract["expectations"].first["execution_status"]
      mixed_falsey_bool = run_cli("generalize")
      assert_equal "candidates_generated", mixed_falsey_bool["status"]
      refute_equal "missing_example", mixed_falsey_bool["status"]
      assert_equal "contain_false_falsey", mixed_falsey_bool["domain"]
      refute_equal "contain_literal_falsey", mixed_falsey_bool["domain"]
      refute_equal "collection", mixed_falsey_bool["domain"]
      refute_equal "falsey", mixed_falsey_bool["domain"]
      assert_equal ["contain_false_falsey"], mixed_falsey_bool["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[false, nil]], mixed_falsey_bool["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 3, mixed_falsey_bool.fetch("candidates").size
      candidate_outputs = mixed_falsey_bool.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes candidate_outputs, [false, nil]
      assert_includes candidate_outputs, [false, false]
      assert_includes candidate_outputs, [nil, false]
      refute_includes candidate_outputs, [nil, nil]
      mixed_falsey_bool_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_falsey_bool_query["answer"]
      refute_equal [false, nil], mixed_falsey_bool_query["answer"]
      mixed_falsey_bool_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [false, nil], mixed_falsey_bool_observed["answer"]
      mixed_falsey_bool_witness = run_cli("distinguish")
      assert_equal [1], mixed_falsey_bool_witness["distinguishing_input"]
      refute_equal mixed_falsey_bool_witness["output_a"], mixed_falsey_bool_witness["output_b"]
      assert mixed_falsey_bool_witness["output_a"].any? { |item| item == false }
      assert mixed_falsey_bool_witness["output_b"].any? { |item| item == false }
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_falsey_bool_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_falsey_bool_replay["status"], mixed_falsey_bool_replay.inspect
      assert_equal "verified_on_probes", mixed_falsey_bool_replay["translation"]
      assert_equal false, mixed_falsey_bool_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      mixed_falsey_bool_pair = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_falsey_bool_pair["status"], mixed_falsey_bool_pair.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      mixed_falsey_bool_reversed = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_falsey_bool_reversed["status"], mixed_falsey_bool_reversed.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      mixed_falsey_bool_nils = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_falsey_bool_nils["status"], mixed_falsey_bool_nils.inspect
      assert_equal [nil, nil], mixed_falsey_bool_nils.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [false, 0]; end")
      mixed_falsey_bool_zero = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_falsey_bool_zero["status"], mixed_falsey_bool_zero.inspect
      assert_equal [false, 0], mixed_falsey_bool_zero.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [false, 1.0]; end")
      mixed_falsey_bool_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", mixed_falsey_bool_float["status"], mixed_falsey_bool_float.inspect
      refute_equal "counterexample", mixed_falsey_bool_float["status"]
      refute_equal "matched_on_probes", mixed_falsey_bool_float["status"]
      assert_equal false, mixed_falsey_bool["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      collection_false_path = File.join(dir, "contain_exactly_false_false_spec.rb")
      File.write(collection_false_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two false literals" do
            expect(Tags.for(1)).to contain_exactly(false, false)
          end
        end
      SPEC
      collection_false_extract = run_cli("extract", "--spec", collection_false_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", collection_false_extract["expectations"].first["execution_status"]
      collection_false = run_cli("generalize")
      assert_equal "candidates_generated", collection_false["status"]
      assert_equal "collection", collection_false["domain"]
      refute_equal "contain_false_falsey", collection_false["domain"]

      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      match_array_false_falsey_path = File.join(dir, "match_array_false_falsey_spec.rb")
      File.write(match_array_false_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a false literal and a falsey matcher" do
            expect(Tags.for(1)).to match_array([false, be_falsey])
          end
        end
      SPEC
      match_array_false_falsey_extract = run_cli("extract", "--spec", match_array_false_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_false_falsey_extract["expectations"].first["execution_status"]
      match_array_false_falsey = run_cli("generalize")
      assert_equal "candidates_generated", match_array_false_falsey["status"]
      assert_equal "contain_false_falsey", match_array_false_falsey["domain"]
      assert_equal [[nil, false]], match_array_false_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 3, match_array_false_falsey.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      mixed_falsey_bool_not_path = File.join(dir, "not_contain_exactly_false_falsey_spec.rb")
      File.write(mixed_falsey_bool_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a false literal and a falsey matcher" do
            expect(Tags.for(1)).not_to contain_exactly(false, be_falsey)
          end
        end
      SPEC
      mixed_falsey_bool_not_extract = run_cli("extract", "--spec", mixed_falsey_bool_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_falsey_bool_not_extract["expectations"].first["execution_status"]
      mixed_falsey_bool_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_falsey_bool_not["status"]
      assert_equal "missing_example", mixed_falsey_bool_not["status"]
      assert_equal false, mixed_falsey_bool_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      false_nil_path = File.join(dir, "contain_exactly_false_nil_spec.rb")
      File.write(false_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a false literal and a nil matcher" do
            expect(Tags.for(1)).to contain_exactly(false, be_nil)
          end
        end
      SPEC
      false_nil_extract = run_cli("extract", "--spec", false_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_nil_extract["expectations"].first["execution_status"]
      false_nil = run_cli("generalize")
      assert_equal "candidates_generated", false_nil["status"]
      refute_equal "missing_example", false_nil["status"]
      assert_equal "contain_false_nil", false_nil["domain"]
      refute_equal "contain_false_falsey", false_nil["domain"]
      refute_equal "contain_nil_falsey", false_nil["domain"]
      refute_equal "contain_nil_be_nil", false_nil["domain"]
      refute_equal "collection", false_nil["domain"]
      assert_equal ["contain_false_nil"], false_nil["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[false, nil]], false_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, false_nil.fetch("candidates").size
      false_nil_outputs = false_nil.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes false_nil_outputs, [false, nil]
      assert_includes false_nil_outputs, [nil, false]
      refute_includes false_nil_outputs, [false, false]
      refute_includes false_nil_outputs, [nil, nil]
      false_nil_query = run_cli("ask", "--input", "[1]")
      assert_nil false_nil_query["answer"]
      refute_equal [false, nil], false_nil_query["answer"]
      false_nil_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [false, nil], false_nil_observed["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      false_nil_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", false_nil_replay["status"], false_nil_replay.inspect
      assert_equal "verified_on_probes", false_nil_replay["translation"]
      assert_equal false, false_nil_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      false_nil_reversed = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", false_nil_reversed["status"], false_nil_reversed.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      false_nil_pair = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", false_nil_pair["status"], false_nil_pair.inspect
      assert_equal [false, false], false_nil_pair.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      false_nil_nils = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", false_nil_nils["status"], false_nil_nils.inspect
      assert_equal [nil, nil], false_nil_nils.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [false, 0]; end")
      false_nil_zero = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", false_nil_zero["status"], false_nil_zero.inspect
      assert_equal [false, 0], false_nil_zero.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [false, 1.0]; end")
      false_nil_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", false_nil_float["status"], false_nil_float.inspect
      refute_equal "counterexample", false_nil_float["status"]
      assert_equal false, false_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      reversed_false_nil_path = File.join(dir, "contain_exactly_be_nil_false_spec.rb")
      File.write(reversed_false_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a nil matcher and a false literal" do
            expect(Tags.for(1)).to contain_exactly(be_nil, false)
          end
        end
      SPEC
      reversed_false_nil_extract = run_cli("extract", "--spec", reversed_false_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_false_nil_extract["expectations"].first["execution_status"]
      reversed_false_nil = run_cli("generalize")
      assert_equal "candidates_generated", reversed_false_nil["status"]
      assert_equal "contain_false_nil", reversed_false_nil["domain"]
      assert_equal 2, reversed_false_nil.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      match_array_false_nil_path = File.join(dir, "match_array_false_nil_spec.rb")
      File.write(match_array_false_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a false literal and a nil matcher" do
            expect(Tags.for(1)).to match_array([false, be_nil])
          end
        end
      SPEC
      match_array_false_nil_extract = run_cli("extract", "--spec", match_array_false_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_false_nil_extract["expectations"].first["execution_status"]
      match_array_false_nil = run_cli("generalize")
      assert_equal "candidates_generated", match_array_false_nil["status"]
      assert_equal "contain_false_nil", match_array_false_nil["domain"]
      assert_equal 2, match_array_false_nil.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      false_nil_not_path = File.join(dir, "not_contain_exactly_false_nil_spec.rb")
      File.write(false_nil_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a false literal and a nil matcher" do
            expect(Tags.for(1)).not_to contain_exactly(false, be_nil)
          end
        end
      SPEC
      false_nil_not_extract = run_cli("extract", "--spec", false_nil_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_nil_not_extract["expectations"].first["execution_status"]
      false_nil_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", false_nil_not["status"]
      assert_equal "missing_example", false_nil_not["status"]
      assert_equal false, false_nil_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, nil]; end")
      true_nil_path = File.join(dir, "contain_exactly_true_nil_spec.rb")
      File.write(true_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a true literal and a nil matcher" do
            expect(Tags.for(1)).to contain_exactly(true, be_nil)
          end
        end
      SPEC
      true_nil_extract = run_cli("extract", "--spec", true_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_nil_extract["expectations"].first["execution_status"]
      true_nil = run_cli("generalize")
      assert_equal "candidates_generated", true_nil["status"]
      refute_equal "missing_example", true_nil["status"]
      assert_equal "contain_true_nil", true_nil["domain"]
      refute_equal "contain_false_nil", true_nil["domain"]
      refute_equal "contain_literal_truthy", true_nil["domain"]
      refute_equal "collection", true_nil["domain"]
      assert_equal ["contain_true_nil"], true_nil["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[true, nil]], true_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, true_nil.fetch("candidates").size
      true_nil_outputs = true_nil.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes true_nil_outputs, [true, nil]
      assert_includes true_nil_outputs, [nil, true]
      refute_includes true_nil_outputs, [true, true]
      refute_includes true_nil_outputs, [nil, nil]
      true_nil_query = run_cli("ask", "--input", "[1]")
      assert_nil true_nil_query["answer"]
      refute_equal [true, nil], true_nil_query["answer"]
      true_nil_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [true, nil], true_nil_observed["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      true_nil_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", true_nil_replay["status"], true_nil_replay.inspect
      assert_equal "verified_on_probes", true_nil_replay["translation"]
      assert_equal false, true_nil_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [nil, true]; end")
      true_nil_reversed_impl = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", true_nil_reversed_impl["status"], true_nil_reversed_impl.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, true]; end")
      true_nil_pair = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_nil_pair["status"], true_nil_pair.inspect
      assert_equal [true, true], true_nil_pair.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      true_nil_nils = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_nil_nils["status"], true_nil_nils.inspect
      assert_equal [nil, nil], true_nil_nils.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [true, false]; end")
      true_nil_false = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_nil_false["status"], true_nil_false.inspect
      assert_equal [true, false], true_nil_false.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [true, 1.0]; end")
      true_nil_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", true_nil_float["status"], true_nil_float.inspect
      refute_equal "counterexample", true_nil_float["status"]
      assert_equal false, true_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, true]; end")
      reversed_true_nil_path = File.join(dir, "contain_exactly_be_nil_true_spec.rb")
      File.write(reversed_true_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a nil matcher and a true literal" do
            expect(Tags.for(1)).to contain_exactly(be_nil, true)
          end
        end
      SPEC
      reversed_true_nil_extract = run_cli("extract", "--spec", reversed_true_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_true_nil_extract["expectations"].first["execution_status"]
      reversed_true_nil = run_cli("generalize")
      assert_equal "candidates_generated", reversed_true_nil["status"]
      assert_equal "contain_true_nil", reversed_true_nil["domain"]
      assert_equal 2, reversed_true_nil.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [true, nil]; end")
      match_array_true_nil_path = File.join(dir, "match_array_true_nil_spec.rb")
      File.write(match_array_true_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a true literal and a nil matcher" do
            expect(Tags.for(1)).to match_array([true, be_nil])
          end
        end
      SPEC
      match_array_true_nil_extract = run_cli("extract", "--spec", match_array_true_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_true_nil_extract["expectations"].first["execution_status"]
      match_array_true_nil = run_cli("generalize")
      assert_equal "candidates_generated", match_array_true_nil["status"]
      assert_equal "contain_true_nil", match_array_true_nil["domain"]
      assert_equal 2, match_array_true_nil.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [true, true]; end")
      true_nil_not_path = File.join(dir, "not_contain_exactly_true_nil_spec.rb")
      File.write(true_nil_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a true literal and a nil matcher" do
            expect(Tags.for(1)).not_to contain_exactly(true, be_nil)
          end
        end
      SPEC
      true_nil_not_extract = run_cli("extract", "--spec", true_nil_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_nil_not_extract["expectations"].first["execution_status"]
      true_nil_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", true_nil_not["status"]
      assert_equal "missing_example", true_nil_not["status"]
      assert_equal false, true_nil_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, false]; end")
      true_falsey_path = File.join(dir, "contain_exactly_true_falsey_spec.rb")
      File.write(true_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a true literal and a falsey matcher" do
            expect(Tags.for(1)).to contain_exactly(true, be_falsey)
          end
        end
      SPEC
      true_falsey_extract = run_cli("extract", "--spec", true_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_falsey_extract["expectations"].first["execution_status"]
      true_falsey = run_cli("generalize")
      assert_equal "candidates_generated", true_falsey["status"]
      refute_equal "missing_example", true_falsey["status"]
      assert_equal "contain_true_falsey", true_falsey["domain"]
      refute_equal "contain_true_nil", true_falsey["domain"]
      refute_equal "contain_false_falsey", true_falsey["domain"]
      refute_equal "collection", true_falsey["domain"]
      assert_equal ["contain_true_falsey"], true_falsey["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[true, false]], true_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 4, true_falsey.fetch("candidates").size
      true_falsey_outputs = true_falsey.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes true_falsey_outputs, [true, false]
      assert_includes true_falsey_outputs, [false, true]
      assert_includes true_falsey_outputs, [true, nil]
      assert_includes true_falsey_outputs, [nil, true]
      refute_includes true_falsey_outputs, [true, true]
      true_falsey_query = run_cli("ask", "--input", "[1]")
      assert_nil true_falsey_query["answer"]
      refute_equal [true, false], true_falsey_query["answer"]
      true_falsey_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [true, false], true_falsey_observed["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      true_falsey_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", true_falsey_replay["status"], true_falsey_replay.inspect
      assert_equal "verified_on_probes", true_falsey_replay["translation"]
      assert_equal false, true_falsey_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [nil, true]; end")
      true_falsey_nil_impl = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", true_falsey_nil_impl["status"], true_falsey_nil_impl.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, true]; end")
      true_falsey_pair = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_falsey_pair["status"], true_falsey_pair.inspect
      assert_equal [true, true], true_falsey_pair.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      true_falsey_false_nil = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_falsey_false_nil["status"], true_falsey_false_nil.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, false, 1]; end")
      true_falsey_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_falsey_extra["status"], true_falsey_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, 1.0]; end")
      true_falsey_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", true_falsey_float["status"], true_falsey_float.inspect
      refute_equal "counterexample", true_falsey_float["status"]
      assert_equal false, true_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, true]; end")
      reversed_true_falsey_path = File.join(dir, "contain_exactly_be_falsey_true_spec.rb")
      File.write(reversed_true_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a falsey matcher and a true literal" do
            expect(Tags.for(1)).to contain_exactly(be_falsey, true)
          end
        end
      SPEC
      reversed_true_falsey_extract = run_cli("extract", "--spec", reversed_true_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_true_falsey_extract["expectations"].first["execution_status"]
      reversed_true_falsey = run_cli("generalize")
      assert_equal "candidates_generated", reversed_true_falsey["status"]
      assert_equal "contain_true_falsey", reversed_true_falsey["domain"]
      assert_equal 4, reversed_true_falsey.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [true, nil]; end")
      match_array_true_falsey_path = File.join(dir, "match_array_true_falsey_spec.rb")
      File.write(match_array_true_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a true literal and a falsey matcher" do
            expect(Tags.for(1)).to match_array([true, be_falsey])
          end
        end
      SPEC
      match_array_true_falsey_extract = run_cli("extract", "--spec", match_array_true_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_true_falsey_extract["expectations"].first["execution_status"]
      match_array_true_falsey = run_cli("generalize")
      assert_equal "candidates_generated", match_array_true_falsey["status"]
      assert_equal "contain_true_falsey", match_array_true_falsey["domain"]
      assert_equal 4, match_array_true_falsey.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [true, true]; end")
      true_falsey_not_path = File.join(dir, "not_contain_exactly_true_falsey_spec.rb")
      File.write(true_falsey_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a true literal and a falsey matcher" do
            expect(Tags.for(1)).not_to contain_exactly(true, be_falsey)
          end
        end
      SPEC
      true_falsey_not_extract = run_cli("extract", "--spec", true_falsey_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_falsey_not_extract["expectations"].first["execution_status"]
      true_falsey_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", true_falsey_not["status"]
      assert_equal "missing_example", true_falsey_not["status"]
      assert_equal false, true_falsey_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, 1]; end")
      true_truthy_path = File.join(dir, "contain_exactly_true_truthy_spec.rb")
      File.write(true_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a true literal and a truthy matcher" do
            expect(Tags.for(1)).to contain_exactly(true, be_truthy)
          end
        end
      SPEC
      true_truthy_holds = ->(values) { values.is_a?(Array) && values.size == 2 && ((values[0] == true && values[1] != false && !values[1].nil?) || (values[1] == true && values[0] != false && !values[0].nil?)) }
      assert_equal true, true_truthy_holds.call([true, 1])
      assert_equal true, true_truthy_holds.call([true, true])
      assert_equal true, true_truthy_holds.call([true, 0])
      assert_equal true, true_truthy_holds.call([true, ""])
      refute true_truthy_holds.call([true, false])
      refute true_truthy_holds.call([true])
      refute true_truthy_holds.call([true, 1, 0])
      true_truthy_extract = run_cli("extract", "--spec", true_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_truthy_extract["expectations"].first["execution_status"]
      true_truthy = run_cli("generalize")
      assert_equal "candidates_generated", true_truthy["status"]
      refute_equal "missing_example", true_truthy["status"]
      assert_equal "contain_true_truthy", true_truthy["domain"]
      refute_equal "contain_true_falsey", true_truthy["domain"]
      refute_equal "contain_literal_truthy", true_truthy["domain"]
      refute_equal "collection", true_truthy["domain"]
      assert_equal ["contain_true_truthy"], true_truthy["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[true, 1]], true_truthy["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, true_truthy.fetch("candidates").size
      true_truthy_outputs = true_truthy.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes true_truthy_outputs, [true, 1]
      assert_includes true_truthy_outputs, [1, true]
      refute_includes true_truthy_outputs, [true, false]
      true_truthy_query = run_cli("ask", "--input", "[1]")
      assert_nil true_truthy_query["answer"]
      refute_equal [true, 1], true_truthy_query["answer"]
      true_truthy_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [true, 1], true_truthy_observed["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      true_truthy_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", true_truthy_replay["status"], true_truthy_replay.inspect
      assert_equal "verified_on_probes", true_truthy_replay["translation"]
      assert_equal false, true_truthy_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, true]; end")
      true_truthy_rev_impl = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", true_truthy_rev_impl["status"], true_truthy_rev_impl.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, true]; end")
      true_truthy_both = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", true_truthy_both["status"], true_truthy_both.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, \"\"]; end")
      true_truthy_string = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", true_truthy_string["status"], true_truthy_string.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, []]; end")
      true_truthy_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", true_truthy_array["status"], true_truthy_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, false]; end")
      true_truthy_false = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_truthy_false["status"], true_truthy_false.inspect
      assert_equal [true, false], true_truthy_false.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [true, 1, 0]; end")
      true_truthy_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_truthy_extra["status"], true_truthy_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, 1.0]; end")
      true_truthy_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", true_truthy_float["status"], true_truthy_float.inspect
      refute_equal "counterexample", true_truthy_float["status"]
      refute_equal "matched_on_probes", true_truthy_float["status"]
      assert_equal false, true_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, true]; end")
      reversed_true_truthy_path = File.join(dir, "contain_exactly_be_truthy_true_spec.rb")
      File.write(reversed_true_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a truthy matcher and a true literal" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, true)
          end
        end
      SPEC
      reversed_true_truthy_extract = run_cli("extract", "--spec", reversed_true_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_true_truthy_extract["expectations"].first["execution_status"]
      reversed_true_truthy = run_cli("generalize")
      assert_equal "candidates_generated", reversed_true_truthy["status"]
      assert_equal "contain_true_truthy", reversed_true_truthy["domain"]
      assert_equal 2, reversed_true_truthy.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [true, 0]; end")
      match_array_true_truthy_path = File.join(dir, "match_array_true_truthy_spec.rb")
      File.write(match_array_true_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a true literal and a truthy matcher" do
            expect(Tags.for(1)).to match_array([true, be_truthy])
          end
        end
      SPEC
      match_array_true_truthy_extract = run_cli("extract", "--spec", match_array_true_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_true_truthy_extract["expectations"].first["execution_status"]
      match_array_true_truthy = run_cli("generalize")
      assert_equal "candidates_generated", match_array_true_truthy["status"]
      assert_equal "contain_true_truthy", match_array_true_truthy["domain"]
      assert_equal 2, match_array_true_truthy.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [true, []]; end")
      true_truthy_array_train_path = File.join(dir, "contain_exactly_true_truthy_array_spec.rb")
      File.write(true_truthy_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a true literal and a truthy array member" do
            expect(Tags.for(1)).to contain_exactly(true, be_truthy)
          end
        end
      SPEC
      true_truthy_array_train_extract = run_cli("extract", "--spec", true_truthy_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_truthy_array_train_extract["expectations"].first["execution_status"]
      true_truthy_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", true_truthy_array_train["status"]
      assert_equal "missing_example", true_truthy_array_train["status"]
      assert_equal false, true_truthy_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, 1.0]; end")
      true_truthy_float_train_path = File.join(dir, "contain_exactly_true_truthy_float_spec.rb")
      File.write(true_truthy_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a true literal and a truthy float member" do
            expect(Tags.for(1)).to contain_exactly(true, be_truthy)
          end
        end
      SPEC
      true_truthy_float_train_extract = run_cli("extract", "--spec", true_truthy_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_truthy_float_train_extract["expectations"].first["execution_status"]
      true_truthy_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", true_truthy_float_train["status"]
      assert_equal "missing_example", true_truthy_float_train["status"]
      assert_equal false, true_truthy_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, false]; end")
      true_truthy_not_path = File.join(dir, "not_contain_exactly_true_truthy_spec.rb")
      File.write(true_truthy_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a true literal and a truthy matcher" do
            expect(Tags.for(1)).not_to contain_exactly(true, be_truthy)
          end
        end
      SPEC
      true_truthy_not_extract = run_cli("extract", "--spec", true_truthy_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_truthy_not_extract["expectations"].first["execution_status"]
      true_truthy_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", true_truthy_not["status"]
      assert_equal "missing_example", true_truthy_not["status"]
      assert_equal false, true_truthy_not["normative_approved"]

      [
        ["[true]", "include(true, be_truthy)"]
      ].each_with_index do |(observed, matcher), index|
        File.write(impl, "class Tags; def self.for(code) = #{observed}; end")
        unspecified_truthy_path = File.join(dir, "unspecified_truthy_pair_#{index}_spec.rb")
        File.write(unspecified_truthy_path, <<~SPEC)
          require_relative "tags"
          RSpec.describe Tags do
            it "keeps a remaining truthy pair unspecified" do
              expect(Tags.for(1)).to #{matcher}
            end
          end
        SPEC
        unspecified_truthy_extract = run_cli("extract", "--spec", unspecified_truthy_path, "--class", "Tags", "--method", "for")
        assert_equal "passed", unspecified_truthy_extract["expectations"].first["execution_status"]
        unspecified_truthy = run_cli("generalize", expect_success: false)
        refute_equal "candidates_generated", unspecified_truthy["status"]
        assert_equal "missing_example", unspecified_truthy["status"]
        refute_equal "contain_true_truthy", unspecified_truthy["domain"]
        refute_equal "contain_literal_truthy", unspecified_truthy["domain"]
        refute_equal "contain_nil_truthy", unspecified_truthy["domain"]
        refute_equal "include_nil_truthy", unspecified_truthy["domain"]
        refute_equal "contain_false_truthy", unspecified_truthy["domain"]
        assert_equal false, unspecified_truthy["normative_approved"]
      end

      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      nil_truthy_path = File.join(dir, "contain_exactly_nil_truthy_spec.rb")
      File.write(nil_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a nil literal and a truthy matcher" do
            expect(Tags.for(1)).to contain_exactly(nil, be_truthy)
          end
        end
      SPEC
      nil_truthy_holds = ->(values) { values.is_a?(Array) && values.size == 2 && ((values[0].nil? && values[1] != false && !values[1].nil?) || (values[1].nil? && values[0] != false && !values[0].nil?)) }
      assert_equal true, nil_truthy_holds.call([nil, 1])
      assert_equal true, nil_truthy_holds.call([nil, true])
      assert_equal true, nil_truthy_holds.call([nil, 0])
      refute nil_truthy_holds.call([nil, nil])
      refute nil_truthy_holds.call([nil, false])
      refute nil_truthy_holds.call([nil])
      refute nil_truthy_holds.call([nil, 1, 0])
      nil_truthy_extract = run_cli("extract", "--spec", nil_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_truthy_extract["expectations"].first["execution_status"]
      nil_truthy = run_cli("generalize")
      assert_equal "candidates_generated", nil_truthy["status"]
      refute_equal "missing_example", nil_truthy["status"]
      assert_equal "contain_nil_truthy", nil_truthy["domain"]
      refute_equal "contain_true_truthy", nil_truthy["domain"]
      refute_equal "contain_literal_truthy", nil_truthy["domain"]
      refute_equal "contain_nil_be_nil", nil_truthy["domain"]
      refute_equal "collection", nil_truthy["domain"]
      assert_equal ["contain_nil_truthy"], nil_truthy["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[nil, 1]], nil_truthy["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, nil_truthy.fetch("candidates").size
      nil_truthy_outputs = nil_truthy.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes nil_truthy_outputs, [nil, 1]
      assert_includes nil_truthy_outputs, [1, nil]
      refute_includes nil_truthy_outputs, [nil, nil]
      nil_truthy_query = run_cli("ask", "--input", "[1]")
      assert_nil nil_truthy_query["answer"]
      refute_equal [nil, 1], nil_truthy_query["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      nil_truthy_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", nil_truthy_replay["status"], nil_truthy_replay.inspect
      assert_equal "verified_on_probes", nil_truthy_replay["translation"]
      assert_equal false, nil_truthy_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end")
      nil_truthy_rev_impl = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", nil_truthy_rev_impl["status"], nil_truthy_rev_impl.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, true]; end")
      nil_truthy_true = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", nil_truthy_true["status"], nil_truthy_true.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, []]; end")
      nil_truthy_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", nil_truthy_array["status"], nil_truthy_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      nil_truthy_false = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", nil_truthy_false["status"], nil_truthy_false.inspect
      assert_equal [nil, false], nil_truthy_false.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      nil_truthy_both_nil = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", nil_truthy_both_nil["status"], nil_truthy_both_nil.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, 1, 0]; end")
      nil_truthy_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", nil_truthy_extra["status"], nil_truthy_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, 1.0]; end")
      nil_truthy_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", nil_truthy_float["status"], nil_truthy_float.inspect
      refute_equal "counterexample", nil_truthy_float["status"]
      refute_equal "matched_on_probes", nil_truthy_float["status"]
      assert_equal false, nil_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, nil]; end")
      reversed_nil_truthy_path = File.join(dir, "contain_exactly_be_truthy_nil_spec.rb")
      File.write(reversed_nil_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a truthy matcher and a nil literal" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, nil)
          end
        end
      SPEC
      reversed_nil_truthy_extract = run_cli("extract", "--spec", reversed_nil_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_nil_truthy_extract["expectations"].first["execution_status"]
      reversed_nil_truthy = run_cli("generalize")
      assert_equal "candidates_generated", reversed_nil_truthy["status"]
      assert_equal "contain_nil_truthy", reversed_nil_truthy["domain"]
      assert_equal 2, reversed_nil_truthy.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [nil, 0]; end")
      match_array_nil_truthy_path = File.join(dir, "match_array_nil_truthy_spec.rb")
      File.write(match_array_nil_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a nil literal and a truthy matcher" do
            expect(Tags.for(1)).to match_array([nil, be_truthy])
          end
        end
      SPEC
      match_array_nil_truthy_extract = run_cli("extract", "--spec", match_array_nil_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_nil_truthy_extract["expectations"].first["execution_status"]
      match_array_nil_truthy = run_cli("generalize")
      assert_equal "candidates_generated", match_array_nil_truthy["status"]
      assert_equal "contain_nil_truthy", match_array_nil_truthy["domain"]
      assert_equal 2, match_array_nil_truthy.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [nil, []]; end")
      nil_truthy_array_train_path = File.join(dir, "contain_exactly_nil_truthy_array_spec.rb")
      File.write(nil_truthy_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a nil literal and a truthy array member" do
            expect(Tags.for(1)).to contain_exactly(nil, be_truthy)
          end
        end
      SPEC
      nil_truthy_array_train_extract = run_cli("extract", "--spec", nil_truthy_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_truthy_array_train_extract["expectations"].first["execution_status"]
      nil_truthy_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", nil_truthy_array_train["status"]
      assert_equal "missing_example", nil_truthy_array_train["status"]
      assert_equal false, nil_truthy_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1.0]; end")
      nil_truthy_float_train_path = File.join(dir, "contain_exactly_nil_truthy_float_spec.rb")
      File.write(nil_truthy_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a nil literal and a truthy float member" do
            expect(Tags.for(1)).to contain_exactly(nil, be_truthy)
          end
        end
      SPEC
      nil_truthy_float_train_extract = run_cli("extract", "--spec", nil_truthy_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_truthy_float_train_extract["expectations"].first["execution_status"]
      nil_truthy_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", nil_truthy_float_train["status"]
      assert_equal "missing_example", nil_truthy_float_train["status"]
      assert_equal false, nil_truthy_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      nil_truthy_not_path = File.join(dir, "not_contain_exactly_nil_truthy_spec.rb")
      File.write(nil_truthy_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a nil literal and a truthy matcher" do
            expect(Tags.for(1)).not_to contain_exactly(nil, be_truthy)
          end
        end
      SPEC
      nil_truthy_not_extract = run_cli("extract", "--spec", nil_truthy_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_truthy_not_extract["expectations"].first["execution_status"]
      nil_truthy_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", nil_truthy_not["status"]
      assert_equal "missing_example", nil_truthy_not["status"]
      assert_equal false, nil_truthy_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, 1]; end")
      false_truthy_path = File.join(dir, "contain_exactly_false_truthy_spec.rb")
      File.write(false_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a false literal and a truthy matcher" do
            expect(Tags.for(1)).to contain_exactly(false, be_truthy)
          end
        end
      SPEC
      false_truthy_holds = ->(values) { values.is_a?(Array) && values.size == 2 && ((values[0] == false && values[1] != false && !values[1].nil?) || (values[1] == false && values[0] != false && !values[0].nil?)) }
      assert_equal true, false_truthy_holds.call([false, 1])
      assert_equal true, false_truthy_holds.call([false, true])
      assert_equal true, false_truthy_holds.call([false, 0])
      refute false_truthy_holds.call([false, false])
      refute false_truthy_holds.call([false, nil])
      refute false_truthy_holds.call([false])
      refute false_truthy_holds.call([false, 1, 0])
      false_truthy_extract = run_cli("extract", "--spec", false_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_truthy_extract["expectations"].first["execution_status"]
      false_truthy = run_cli("generalize")
      assert_equal "candidates_generated", false_truthy["status"]
      refute_equal "missing_example", false_truthy["status"]
      assert_equal "contain_false_truthy", false_truthy["domain"]
      refute_equal "contain_nil_truthy", false_truthy["domain"]
      refute_equal "contain_true_truthy", false_truthy["domain"]
      refute_equal "contain_literal_truthy", false_truthy["domain"]
      refute_equal "contain_false_falsey", false_truthy["domain"]
      refute_equal "collection", false_truthy["domain"]
      assert_equal ["contain_false_truthy"], false_truthy["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[false, 1]], false_truthy["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, false_truthy.fetch("candidates").size
      false_truthy_outputs = false_truthy.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes false_truthy_outputs, [false, 1]
      assert_includes false_truthy_outputs, [1, false]
      refute_includes false_truthy_outputs, [false, false]
      false_truthy_query = run_cli("ask", "--input", "[1]")
      assert_nil false_truthy_query["answer"]
      refute_equal [false, 1], false_truthy_query["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      false_truthy_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", false_truthy_replay["status"], false_truthy_replay.inspect
      assert_equal "verified_on_probes", false_truthy_replay["translation"]
      assert_equal false, false_truthy_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      false_truthy_rev_impl = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", false_truthy_rev_impl["status"], false_truthy_rev_impl.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, true]; end")
      false_truthy_true = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", false_truthy_true["status"], false_truthy_true.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, []]; end")
      false_truthy_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", false_truthy_array["status"], false_truthy_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      false_truthy_both_false = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", false_truthy_both_false["status"], false_truthy_both_false.inspect
      assert_equal [false, false], false_truthy_both_false.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      false_truthy_nil = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", false_truthy_nil["status"], false_truthy_nil.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, 1, 0]; end")
      false_truthy_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", false_truthy_extra["status"], false_truthy_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, 1.0]; end")
      false_truthy_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", false_truthy_float["status"], false_truthy_float.inspect
      refute_equal "counterexample", false_truthy_float["status"]
      refute_equal "matched_on_probes", false_truthy_float["status"]
      assert_equal false, false_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, false]; end")
      reversed_false_truthy_path = File.join(dir, "contain_exactly_be_truthy_false_spec.rb")
      File.write(reversed_false_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a truthy matcher and a false literal" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, false)
          end
        end
      SPEC
      reversed_false_truthy_extract = run_cli("extract", "--spec", reversed_false_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_false_truthy_extract["expectations"].first["execution_status"]
      reversed_false_truthy = run_cli("generalize")
      assert_equal "candidates_generated", reversed_false_truthy["status"]
      assert_equal "contain_false_truthy", reversed_false_truthy["domain"]
      assert_equal 2, reversed_false_truthy.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [false, 0]; end")
      match_array_false_truthy_path = File.join(dir, "match_array_false_truthy_spec.rb")
      File.write(match_array_false_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a false literal and a truthy matcher" do
            expect(Tags.for(1)).to match_array([false, be_truthy])
          end
        end
      SPEC
      match_array_false_truthy_extract = run_cli("extract", "--spec", match_array_false_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_false_truthy_extract["expectations"].first["execution_status"]
      match_array_false_truthy = run_cli("generalize")
      assert_equal "candidates_generated", match_array_false_truthy["status"]
      assert_equal "contain_false_truthy", match_array_false_truthy["domain"]
      assert_equal 2, match_array_false_truthy.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [false, []]; end")
      false_truthy_array_train_path = File.join(dir, "contain_exactly_false_truthy_array_spec.rb")
      File.write(false_truthy_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a false literal and a truthy array member" do
            expect(Tags.for(1)).to contain_exactly(false, be_truthy)
          end
        end
      SPEC
      false_truthy_array_train_extract = run_cli("extract", "--spec", false_truthy_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_truthy_array_train_extract["expectations"].first["execution_status"]
      false_truthy_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", false_truthy_array_train["status"]
      assert_equal "missing_example", false_truthy_array_train["status"]
      assert_equal false, false_truthy_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, 1.0]; end")
      false_truthy_float_train_path = File.join(dir, "contain_exactly_false_truthy_float_spec.rb")
      File.write(false_truthy_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a false literal and a truthy float member" do
            expect(Tags.for(1)).to contain_exactly(false, be_truthy)
          end
        end
      SPEC
      false_truthy_float_train_extract = run_cli("extract", "--spec", false_truthy_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_truthy_float_train_extract["expectations"].first["execution_status"]
      false_truthy_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", false_truthy_float_train["status"]
      assert_equal "missing_example", false_truthy_float_train["status"]
      assert_equal false, false_truthy_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      false_truthy_not_path = File.join(dir, "not_contain_exactly_false_truthy_spec.rb")
      File.write(false_truthy_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a false literal and a truthy matcher" do
            expect(Tags.for(1)).not_to contain_exactly(false, be_truthy)
          end
        end
      SPEC
      false_truthy_not_extract = run_cli("extract", "--spec", false_truthy_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_truthy_not_extract["expectations"].first["execution_status"]
      false_truthy_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", false_truthy_not["status"]
      assert_equal "missing_example", false_truthy_not["status"]
      assert_equal false, false_truthy_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      include_nil_truthy_path = File.join(dir, "include_nil_truthy_spec.rb")
      File.write(include_nil_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a nil literal and a truthy matcher" do
            expect(Tags.for(1)).to include(nil, be_truthy)
          end
        end
      SPEC
      include_nil_truthy_has_both = ->(values) { values.is_a?(Array) && values.any?(&:nil?) && values.any? { |member| member != false && !member.nil? } }
      assert_equal true, include_nil_truthy_has_both.call([nil, 1])
      assert_equal true, include_nil_truthy_has_both.call([1, nil])
      assert_equal true, include_nil_truthy_has_both.call([nil, 1, 0])
      assert_equal true, include_nil_truthy_has_both.call([nil, []])
      refute include_nil_truthy_has_both.call([nil])
      refute include_nil_truthy_has_both.call([nil, nil])
      refute include_nil_truthy_has_both.call([nil, false])
      include_nil_truthy_extract = run_cli("extract", "--spec", include_nil_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_nil_truthy_extract["expectations"].first["execution_status"]
      include_nil_truthy = run_cli("generalize")
      assert_equal "candidates_generated", include_nil_truthy["status"]
      refute_equal "missing_example", include_nil_truthy["status"]
      assert_equal "include_nil_truthy", include_nil_truthy["domain"]
      refute_equal "contain_nil_truthy", include_nil_truthy["domain"]
      refute_equal "contain_true_truthy", include_nil_truthy["domain"]
      refute_equal "collection", include_nil_truthy["domain"]
      assert_equal ["include_nil_truthy"], include_nil_truthy["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[nil, 1]], include_nil_truthy["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_nil_truthy.fetch("candidates").size
      include_nil_truthy_outputs = include_nil_truthy.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_nil_truthy_outputs, [nil, 1]
      assert_includes include_nil_truthy_outputs, [nil, 0]
      refute_includes include_nil_truthy_outputs, [nil, nil]
      include_nil_truthy_query = run_cli("ask", "--input", "[1]")
      assert_nil include_nil_truthy_query["answer"]
      refute_equal [nil, 1], include_nil_truthy_query["answer"]
      include_nil_truthy_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_nil_truthy_replay["status"], include_nil_truthy_replay.inspect
      assert_equal "verified_on_probes", include_nil_truthy_replay["translation"]
      assert_equal false, include_nil_truthy_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [nil, 1, 0]; end")
      include_nil_truthy_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_nil_truthy_extra["status"], include_nil_truthy_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, []]; end")
      include_nil_truthy_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_nil_truthy_array["status"], include_nil_truthy_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil]; end")
      include_nil_truthy_nil_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_nil_truthy_nil_only["status"], include_nil_truthy_nil_only.inspect
      assert_equal [nil], include_nil_truthy_nil_only.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      include_nil_truthy_false = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_nil_truthy_false["status"], include_nil_truthy_false.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, 1.0]; end")
      include_nil_truthy_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_nil_truthy_float["status"], include_nil_truthy_float.inspect
      refute_equal "matched_on_probes", include_nil_truthy_float["status"]
      assert_equal false, include_nil_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, nil, 0]; end")
      include_nil_truthy_rev_path = File.join(dir, "include_be_truthy_nil_spec.rb")
      File.write(include_nil_truthy_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_truthy, nil)
          end
        end
      SPEC
      include_nil_truthy_rev_extract = run_cli("extract", "--spec", include_nil_truthy_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_nil_truthy_rev_extract["expectations"].first["execution_status"]
      include_nil_truthy_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_nil_truthy_rev["status"]
      assert_equal "include_nil_truthy", include_nil_truthy_rev["domain"]
      assert_equal [[1, nil, 0]], include_nil_truthy_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_nil_truthy_rev.fetch("candidates").size
      assert_equal false, include_nil_truthy_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, []]; end")
      include_nil_truthy_array_train_path = File.join(dir, "include_nil_truthy_array_spec.rb")
      File.write(include_nil_truthy_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a nil literal and a truthy array member" do
            expect(Tags.for(1)).to include(nil, be_truthy)
          end
        end
      SPEC
      include_nil_truthy_array_train_extract = run_cli("extract", "--spec", include_nil_truthy_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_nil_truthy_array_train_extract["expectations"].first["execution_status"]
      include_nil_truthy_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_nil_truthy_array_train["status"]
      assert_equal "missing_example", include_nil_truthy_array_train["status"]
      assert_equal false, include_nil_truthy_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1.0]; end")
      include_nil_truthy_float_train_path = File.join(dir, "include_nil_truthy_float_spec.rb")
      File.write(include_nil_truthy_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a nil literal and a truthy float member" do
            expect(Tags.for(1)).to include(nil, be_truthy)
          end
        end
      SPEC
      include_nil_truthy_float_train_extract = run_cli("extract", "--spec", include_nil_truthy_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_nil_truthy_float_train_extract["expectations"].first["execution_status"]
      include_nil_truthy_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_nil_truthy_float_train["status"]
      assert_equal "missing_example", include_nil_truthy_float_train["status"]
      assert_equal false, include_nil_truthy_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      include_nil_truthy_not_path = File.join(dir, "not_include_nil_truthy_spec.rb")
      File.write(include_nil_truthy_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a nil literal and a truthy matcher" do
            expect(Tags.for(1)).not_to include(nil, be_truthy)
          end
        end
      SPEC
      include_nil_truthy_not_extract = run_cli("extract", "--spec", include_nil_truthy_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_nil_truthy_not_extract["expectations"].first["execution_status"]
      include_nil_truthy_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_nil_truthy_not["status"]
      assert_equal "missing_example", include_nil_truthy_not["status"]
      assert_equal false, include_nil_truthy_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, 1]; end")
      include_false_truthy_path = File.join(dir, "include_false_truthy_spec.rb")
      File.write(include_false_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a false literal and a truthy matcher" do
            expect(Tags.for(1)).to include(false, be_truthy)
          end
        end
      SPEC
      include_false_truthy_has_both = ->(values) { values.is_a?(Array) && values.any? { |member| member == false } && values.any? { |member| member != false && !member.nil? } }
      assert_equal true, include_false_truthy_has_both.call([false, 1])
      assert_equal true, include_false_truthy_has_both.call([1, false])
      assert_equal true, include_false_truthy_has_both.call([false, 1, 0])
      assert_equal true, include_false_truthy_has_both.call([false, []])
      refute include_false_truthy_has_both.call([false])
      refute include_false_truthy_has_both.call([false, false])
      refute include_false_truthy_has_both.call([false, nil])
      include_false_truthy_extract = run_cli("extract", "--spec", include_false_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_truthy_extract["expectations"].first["execution_status"]
      include_false_truthy = run_cli("generalize")
      assert_equal "candidates_generated", include_false_truthy["status"]
      refute_equal "missing_example", include_false_truthy["status"]
      assert_equal "include_false_truthy", include_false_truthy["domain"]
      refute_equal "contain_false_truthy", include_false_truthy["domain"]
      refute_equal "include_nil_truthy", include_false_truthy["domain"]
      refute_equal "collection", include_false_truthy["domain"]
      assert_equal ["include_false_truthy"], include_false_truthy["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[false, 1]], include_false_truthy["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_false_truthy.fetch("candidates").size
      include_false_truthy_outputs = include_false_truthy.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_false_truthy_outputs, [false, 1]
      assert_includes include_false_truthy_outputs, [false, 0]
      refute_includes include_false_truthy_outputs, [false, false]
      include_false_truthy_query = run_cli("ask", "--input", "[1]")
      assert_nil include_false_truthy_query["answer"]
      refute_equal [false, 1], include_false_truthy_query["answer"]
      include_false_truthy_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_false_truthy_replay["status"], include_false_truthy_replay.inspect
      assert_equal "verified_on_probes", include_false_truthy_replay["translation"]
      assert_equal false, include_false_truthy_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [false, 1, 0]; end")
      include_false_truthy_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_false_truthy_extra["status"], include_false_truthy_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, []]; end")
      include_false_truthy_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_false_truthy_array["status"], include_false_truthy_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      include_false_truthy_false_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_false_truthy_false_only["status"], include_false_truthy_false_only.inspect
      assert_equal [false], include_false_truthy_false_only.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      include_false_truthy_nil = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_false_truthy_nil["status"], include_false_truthy_nil.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, 1.0]; end")
      include_false_truthy_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_false_truthy_float["status"], include_false_truthy_float.inspect
      refute_equal "matched_on_probes", include_false_truthy_float["status"]
      assert_equal false, include_false_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false, 0]; end")
      include_false_truthy_rev_path = File.join(dir, "include_be_truthy_false_spec.rb")
      File.write(include_false_truthy_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_truthy, false)
          end
        end
      SPEC
      include_false_truthy_rev_extract = run_cli("extract", "--spec", include_false_truthy_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_truthy_rev_extract["expectations"].first["execution_status"]
      include_false_truthy_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_false_truthy_rev["status"]
      assert_equal "include_false_truthy", include_false_truthy_rev["domain"]
      assert_equal [[1, false, 0]], include_false_truthy_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_false_truthy_rev.fetch("candidates").size
      assert_equal false, include_false_truthy_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, []]; end")
      include_false_truthy_array_train_path = File.join(dir, "include_false_truthy_array_spec.rb")
      File.write(include_false_truthy_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a false literal and a truthy array member" do
            expect(Tags.for(1)).to include(false, be_truthy)
          end
        end
      SPEC
      include_false_truthy_array_train_extract = run_cli("extract", "--spec", include_false_truthy_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_truthy_array_train_extract["expectations"].first["execution_status"]
      include_false_truthy_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_false_truthy_array_train["status"]
      assert_equal "missing_example", include_false_truthy_array_train["status"]
      assert_equal false, include_false_truthy_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, 1.0]; end")
      include_false_truthy_float_train_path = File.join(dir, "include_false_truthy_float_spec.rb")
      File.write(include_false_truthy_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a false literal and a truthy float member" do
            expect(Tags.for(1)).to include(false, be_truthy)
          end
        end
      SPEC
      include_false_truthy_float_train_extract = run_cli("extract", "--spec", include_false_truthy_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_truthy_float_train_extract["expectations"].first["execution_status"]
      include_false_truthy_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_false_truthy_float_train["status"]
      assert_equal "missing_example", include_false_truthy_float_train["status"]
      assert_equal false, include_false_truthy_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      include_false_truthy_not_path = File.join(dir, "not_include_false_truthy_spec.rb")
      File.write(include_false_truthy_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a false literal and a truthy matcher" do
            expect(Tags.for(1)).not_to include(false, be_truthy)
          end
        end
      SPEC
      include_false_truthy_not_extract = run_cli("extract", "--spec", include_false_truthy_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_truthy_not_extract["expectations"].first["execution_status"]
      include_false_truthy_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_false_truthy_not["status"]
      assert_equal "missing_example", include_false_truthy_not["status"]
      assert_equal false, include_false_truthy_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      truthy_falsey_path = File.join(dir, "contain_exactly_truthy_falsey_spec.rb")
      File.write(truthy_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a truthy matcher and a falsey matcher" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, be_falsey)
          end
        end
      SPEC
      truthy_falsey_holds = ->(values) { values.is_a?(Array) && values.size == 2 && (((values[0] != false && !values[0].nil?) && (values[1] == false || values[1].nil?)) || ((values[1] != false && !values[1].nil?) && (values[0] == false || values[0].nil?))) }
      assert_equal true, truthy_falsey_holds.call([1, false])
      assert_equal true, truthy_falsey_holds.call([1, nil])
      assert_equal true, truthy_falsey_holds.call([0, false])
      refute truthy_falsey_holds.call([1, 0])
      refute truthy_falsey_holds.call([false, false])
      refute truthy_falsey_holds.call([1, false, 0])
      truthy_falsey_extract = run_cli("extract", "--spec", truthy_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", truthy_falsey_extract["expectations"].first["execution_status"]
      truthy_falsey = run_cli("generalize")
      assert_equal "candidates_generated", truthy_falsey["status"]
      refute_equal "missing_example", truthy_falsey["status"]
      assert_equal "contain_truthy_falsey", truthy_falsey["domain"]
      refute_equal "contain_false_truthy", truthy_falsey["domain"]
      refute_equal "contain_falsey_falsey", truthy_falsey["domain"]
      refute_equal "contain_literal_truthy", truthy_falsey["domain"]
      refute_equal "collection", truthy_falsey["domain"]
      assert_equal ["contain_truthy_falsey"], truthy_falsey["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, false]], truthy_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, truthy_falsey.fetch("candidates").size
      truthy_falsey_outputs = truthy_falsey.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes truthy_falsey_outputs, [1, false]
      assert_includes truthy_falsey_outputs, [false, 1]
      refute_includes truthy_falsey_outputs, [1, 0]
      truthy_falsey_query = run_cli("ask", "--input", "[1]")
      assert_nil truthy_falsey_query["answer"]
      refute_equal [1, false], truthy_falsey_query["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      truthy_falsey_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", truthy_falsey_replay["status"], truthy_falsey_replay.inspect
      assert_equal "verified_on_probes", truthy_falsey_replay["translation"]
      assert_equal false, truthy_falsey_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [false, 1]; end")
      truthy_falsey_rev_impl = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", truthy_falsey_rev_impl["status"], truthy_falsey_rev_impl.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end")
      truthy_falsey_nil = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", truthy_falsey_nil["status"], truthy_falsey_nil.inspect
      File.write(impl, "class Tags; def self.for(code) = [[], false]; end")
      truthy_falsey_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", truthy_falsey_array["status"], truthy_falsey_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      truthy_falsey_both_truthy = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", truthy_falsey_both_truthy["status"], truthy_falsey_both_truthy.inspect
      assert_equal [1, 0], truthy_falsey_both_truthy.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      truthy_falsey_both_falsey = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", truthy_falsey_both_falsey["status"], truthy_falsey_both_falsey.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, false, 0]; end")
      truthy_falsey_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", truthy_falsey_extra["status"], truthy_falsey_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [1.0, false]; end")
      truthy_falsey_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", truthy_falsey_float["status"], truthy_falsey_float.inspect
      refute_equal "counterexample", truthy_falsey_float["status"]
      refute_equal "matched_on_probes", truthy_falsey_float["status"]
      assert_equal false, truthy_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 0]; end")
      reversed_truthy_falsey_path = File.join(dir, "contain_exactly_falsey_truthy_spec.rb")
      File.write(reversed_truthy_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a falsey matcher and a truthy matcher" do
            expect(Tags.for(1)).to contain_exactly(be_falsey, be_truthy)
          end
        end
      SPEC
      reversed_truthy_falsey_extract = run_cli("extract", "--spec", reversed_truthy_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_truthy_falsey_extract["expectations"].first["execution_status"]
      reversed_truthy_falsey = run_cli("generalize")
      assert_equal "candidates_generated", reversed_truthy_falsey["status"]
      assert_equal "contain_truthy_falsey", reversed_truthy_falsey["domain"]
      assert_equal 2, reversed_truthy_falsey.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [0, nil]; end")
      match_array_truthy_falsey_path = File.join(dir, "match_array_truthy_falsey_spec.rb")
      File.write(match_array_truthy_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a truthy matcher and a falsey matcher" do
            expect(Tags.for(1)).to match_array([be_truthy, be_falsey])
          end
        end
      SPEC
      match_array_truthy_falsey_extract = run_cli("extract", "--spec", match_array_truthy_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_truthy_falsey_extract["expectations"].first["execution_status"]
      match_array_truthy_falsey = run_cli("generalize")
      assert_equal "candidates_generated", match_array_truthy_falsey["status"]
      assert_equal "contain_truthy_falsey", match_array_truthy_falsey["domain"]
      assert_equal 2, match_array_truthy_falsey.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [[], false]; end")
      truthy_falsey_array_train_path = File.join(dir, "contain_exactly_truthy_falsey_array_spec.rb")
      File.write(truthy_falsey_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a truthy array member and a falsey matcher" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, be_falsey)
          end
        end
      SPEC
      truthy_falsey_array_train_extract = run_cli("extract", "--spec", truthy_falsey_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", truthy_falsey_array_train_extract["expectations"].first["execution_status"]
      truthy_falsey_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", truthy_falsey_array_train["status"]
      assert_equal "missing_example", truthy_falsey_array_train["status"]
      assert_equal false, truthy_falsey_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, false]; end")
      truthy_falsey_float_train_path = File.join(dir, "contain_exactly_truthy_falsey_float_spec.rb")
      File.write(truthy_falsey_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a truthy float member and a falsey matcher" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, be_falsey)
          end
        end
      SPEC
      truthy_falsey_float_train_extract = run_cli("extract", "--spec", truthy_falsey_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", truthy_falsey_float_train_extract["expectations"].first["execution_status"]
      truthy_falsey_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", truthy_falsey_float_train["status"]
      assert_equal "missing_example", truthy_falsey_float_train["status"]
      assert_equal false, truthy_falsey_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      truthy_falsey_not_path = File.join(dir, "not_contain_exactly_truthy_falsey_spec.rb")
      File.write(truthy_falsey_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a truthy matcher and a falsey matcher" do
            expect(Tags.for(1)).not_to contain_exactly(be_truthy, be_falsey)
          end
        end
      SPEC
      truthy_falsey_not_extract = run_cli("extract", "--spec", truthy_falsey_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", truthy_falsey_not_extract["expectations"].first["execution_status"]
      truthy_falsey_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", truthy_falsey_not["status"]
      assert_equal "missing_example", truthy_falsey_not["status"]
      assert_equal false, truthy_falsey_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      include_truthy_falsey_path = File.join(dir, "include_truthy_falsey_spec.rb")
      File.write(include_truthy_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a truthy matcher and a falsey matcher" do
            expect(Tags.for(1)).to include(be_truthy, be_falsey)
          end
        end
      SPEC
      include_truthy_falsey_has_both = ->(values) { values.is_a?(Array) && values.any? { |member| member != false && !member.nil? } && values.any? { |member| member == false || member.nil? } }
      assert_equal true, include_truthy_falsey_has_both.call([1, false])
      assert_equal true, include_truthy_falsey_has_both.call([false, 1])
      assert_equal true, include_truthy_falsey_has_both.call([1, false, 0])
      assert_equal true, include_truthy_falsey_has_both.call([[], false])
      refute include_truthy_falsey_has_both.call([1])
      refute include_truthy_falsey_has_both.call([false])
      refute include_truthy_falsey_has_both.call([1, 0])
      refute include_truthy_falsey_has_both.call([false, false])
      include_truthy_falsey_extract = run_cli("extract", "--spec", include_truthy_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_truthy_falsey_extract["expectations"].first["execution_status"]
      include_truthy_falsey = run_cli("generalize")
      assert_equal "candidates_generated", include_truthy_falsey["status"]
      refute_equal "missing_example", include_truthy_falsey["status"]
      assert_equal "include_truthy_falsey", include_truthy_falsey["domain"]
      refute_equal "contain_truthy_falsey", include_truthy_falsey["domain"]
      refute_equal "include_false_truthy", include_truthy_falsey["domain"]
      refute_equal "collection", include_truthy_falsey["domain"]
      assert_equal ["include_truthy_falsey"], include_truthy_falsey["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, false]], include_truthy_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_truthy_falsey.fetch("candidates").size
      include_truthy_falsey_outputs = include_truthy_falsey.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_truthy_falsey_outputs, [1, false]
      assert_includes include_truthy_falsey_outputs, [false, 1]
      refute_includes include_truthy_falsey_outputs, [1, 0]
      include_truthy_falsey_query = run_cli("ask", "--input", "[1]")
      assert_nil include_truthy_falsey_query["answer"]
      refute_equal [1, false], include_truthy_falsey_query["answer"]
      include_truthy_falsey_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_truthy_falsey_replay["status"], include_truthy_falsey_replay.inspect
      assert_equal "verified_on_probes", include_truthy_falsey_replay["translation"]
      assert_equal false, include_truthy_falsey_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, false, 0]; end")
      include_truthy_falsey_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_truthy_falsey_extra["status"], include_truthy_falsey_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [[], false]; end")
      include_truthy_falsey_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_truthy_falsey_array["status"], include_truthy_falsey_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_truthy_falsey_truthy_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_truthy_falsey_truthy_only["status"], include_truthy_falsey_truthy_only.inspect
      assert_equal [1], include_truthy_falsey_truthy_only.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      include_truthy_falsey_both_truthy = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_truthy_falsey_both_truthy["status"], include_truthy_falsey_both_truthy.inspect
      File.write(impl, "class Tags; def self.for(code) = [1.0, false]; end")
      include_truthy_falsey_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_truthy_falsey_float["status"], include_truthy_falsey_float.inspect
      refute_equal "matched_on_probes", include_truthy_falsey_float["status"]
      assert_equal false, include_truthy_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false, 0]; end")
      include_truthy_falsey_rev_path = File.join(dir, "include_be_falsey_truthy_spec.rb")
      File.write(include_truthy_falsey_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_falsey, be_truthy)
          end
        end
      SPEC
      include_truthy_falsey_rev_extract = run_cli("extract", "--spec", include_truthy_falsey_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_truthy_falsey_rev_extract["expectations"].first["execution_status"]
      include_truthy_falsey_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_truthy_falsey_rev["status"]
      assert_equal "include_truthy_falsey", include_truthy_falsey_rev["domain"]
      assert_equal [[1, false, 0]], include_truthy_falsey_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_truthy_falsey_rev.fetch("candidates").size
      assert_equal false, include_truthy_falsey_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [[], false]; end")
      include_truthy_falsey_array_train_path = File.join(dir, "include_truthy_falsey_array_spec.rb")
      File.write(include_truthy_falsey_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a truthy array member and a falsey matcher" do
            expect(Tags.for(1)).to include(be_truthy, be_falsey)
          end
        end
      SPEC
      include_truthy_falsey_array_train_extract = run_cli("extract", "--spec", include_truthy_falsey_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_truthy_falsey_array_train_extract["expectations"].first["execution_status"]
      include_truthy_falsey_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_truthy_falsey_array_train["status"]
      assert_equal "missing_example", include_truthy_falsey_array_train["status"]
      assert_equal false, include_truthy_falsey_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, false]; end")
      include_truthy_falsey_float_train_path = File.join(dir, "include_truthy_falsey_float_spec.rb")
      File.write(include_truthy_falsey_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a truthy float member and a falsey matcher" do
            expect(Tags.for(1)).to include(be_truthy, be_falsey)
          end
        end
      SPEC
      include_truthy_falsey_float_train_extract = run_cli("extract", "--spec", include_truthy_falsey_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_truthy_falsey_float_train_extract["expectations"].first["execution_status"]
      include_truthy_falsey_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_truthy_falsey_float_train["status"]
      assert_equal "missing_example", include_truthy_falsey_float_train["status"]
      assert_equal false, include_truthy_falsey_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      include_truthy_falsey_not_path = File.join(dir, "not_include_truthy_falsey_spec.rb")
      File.write(include_truthy_falsey_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a truthy matcher and a falsey matcher" do
            expect(Tags.for(1)).not_to include(be_truthy, be_falsey)
          end
        end
      SPEC
      include_truthy_falsey_not_extract = run_cli("extract", "--spec", include_truthy_falsey_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_truthy_falsey_not_extract["expectations"].first["execution_status"]
      include_truthy_falsey_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_truthy_falsey_not["status"]
      assert_equal "missing_example", include_truthy_falsey_not["status"]
      assert_equal false, include_truthy_falsey_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      truthy_truthy_path = File.join(dir, "contain_exactly_truthy_truthy_spec.rb")
      File.write(truthy_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two truthy matchers" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, be_truthy)
          end
        end
      SPEC
      truthy_truthy_holds = ->(values) { values.is_a?(Array) && values.size == 2 && values.all? { |member| member != false && !member.nil? } }
      assert_equal true, truthy_truthy_holds.call([1, 0])
      assert_equal true, truthy_truthy_holds.call([true, true])
      refute truthy_truthy_holds.call([1])
      refute truthy_truthy_holds.call([1, false])
      refute truthy_truthy_holds.call([1, nil])
      refute truthy_truthy_holds.call([1, 0, true])
      truthy_truthy_extract = run_cli("extract", "--spec", truthy_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", truthy_truthy_extract["expectations"].first["execution_status"]
      truthy_truthy = run_cli("generalize")
      assert_equal "candidates_generated", truthy_truthy["status"]
      refute_equal "missing_example", truthy_truthy["status"]
      assert_equal "contain_truthy_truthy", truthy_truthy["domain"]
      refute_equal "contain_truthy_falsey", truthy_truthy["domain"]
      refute_equal "contain_literal_truthy", truthy_truthy["domain"]
      refute_equal "collection", truthy_truthy["domain"]
      assert_equal ["contain_truthy_truthy"], truthy_truthy["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 0]], truthy_truthy["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, truthy_truthy.fetch("candidates").size
      truthy_truthy_outputs = truthy_truthy.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes truthy_truthy_outputs, [1, 0]
      assert_includes truthy_truthy_outputs, [0, 1]
      refute_includes truthy_truthy_outputs, [1, false]
      truthy_truthy_query = run_cli("ask", "--input", "[1]")
      assert_nil truthy_truthy_query["answer"]
      refute_equal [1, 0], truthy_truthy_query["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      truthy_truthy_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", truthy_truthy_replay["status"], truthy_truthy_replay.inspect
      assert_equal "verified_on_probes", truthy_truthy_replay["translation"]
      assert_equal false, truthy_truthy_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      truthy_truthy_rev_impl = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", truthy_truthy_rev_impl["status"], truthy_truthy_rev_impl.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, true]; end")
      truthy_truthy_both_true = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", truthy_truthy_both_true["status"], truthy_truthy_both_true.inspect
      File.write(impl, "class Tags; def self.for(code) = [[], {}]; end")
      truthy_truthy_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", truthy_truthy_array["status"], truthy_truthy_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      truthy_truthy_false = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", truthy_truthy_false["status"], truthy_truthy_false.inspect
      assert_equal [1, false], truthy_truthy_false.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      truthy_truthy_one = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", truthy_truthy_one["status"], truthy_truthy_one.inspect
      File.write(impl, "class Tags; def self.for(code) = [1.0, 0]; end")
      truthy_truthy_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", truthy_truthy_float["status"], truthy_truthy_float.inspect
      refute_equal "counterexample", truthy_truthy_float["status"]
      refute_equal "matched_on_probes", truthy_truthy_float["status"]
      assert_equal false, truthy_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      reversed_truthy_truthy_path = File.join(dir, "contain_exactly_truthy_truthy_rev_spec.rb")
      File.write(reversed_truthy_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two truthy matchers in reverse observation order" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, be_truthy)
          end
        end
      SPEC
      reversed_truthy_truthy_extract = run_cli("extract", "--spec", reversed_truthy_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_truthy_truthy_extract["expectations"].first["execution_status"]
      reversed_truthy_truthy = run_cli("generalize")
      assert_equal "candidates_generated", reversed_truthy_truthy["status"]
      assert_equal "contain_truthy_truthy", reversed_truthy_truthy["domain"]
      assert_equal 2, reversed_truthy_truthy.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [true, \"\"]; end")
      match_array_truthy_truthy_path = File.join(dir, "match_array_truthy_truthy_spec.rb")
      File.write(match_array_truthy_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches two truthy matchers" do
            expect(Tags.for(1)).to match_array([be_truthy, be_truthy])
          end
        end
      SPEC
      match_array_truthy_truthy_extract = run_cli("extract", "--spec", match_array_truthy_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_truthy_truthy_extract["expectations"].first["execution_status"]
      match_array_truthy_truthy = run_cli("generalize")
      assert_equal "candidates_generated", match_array_truthy_truthy["status"]
      assert_equal "contain_truthy_truthy", match_array_truthy_truthy["domain"]
      assert_equal 2, match_array_truthy_truthy.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [[], {}]; end")
      truthy_truthy_array_train_path = File.join(dir, "contain_exactly_truthy_truthy_array_spec.rb")
      File.write(truthy_truthy_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two truthy collection members" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, be_truthy)
          end
        end
      SPEC
      truthy_truthy_array_train_extract = run_cli("extract", "--spec", truthy_truthy_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", truthy_truthy_array_train_extract["expectations"].first["execution_status"]
      truthy_truthy_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", truthy_truthy_array_train["status"]
      assert_equal "missing_example", truthy_truthy_array_train["status"]
      assert_equal false, truthy_truthy_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, 0]; end")
      truthy_truthy_float_train_path = File.join(dir, "contain_exactly_truthy_truthy_float_spec.rb")
      File.write(truthy_truthy_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a truthy float member and a truthy matcher" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, be_truthy)
          end
        end
      SPEC
      truthy_truthy_float_train_extract = run_cli("extract", "--spec", truthy_truthy_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", truthy_truthy_float_train_extract["expectations"].first["execution_status"]
      truthy_truthy_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", truthy_truthy_float_train["status"]
      assert_equal "missing_example", truthy_truthy_float_train["status"]
      assert_equal false, truthy_truthy_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      truthy_truthy_not_path = File.join(dir, "not_contain_exactly_truthy_truthy_spec.rb")
      File.write(truthy_truthy_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects two truthy matchers" do
            expect(Tags.for(1)).not_to contain_exactly(be_truthy, be_truthy)
          end
        end
      SPEC
      truthy_truthy_not_extract = run_cli("extract", "--spec", truthy_truthy_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", truthy_truthy_not_extract["expectations"].first["execution_status"]
      truthy_truthy_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", truthy_truthy_not["status"]
      assert_equal "missing_example", truthy_truthy_not["status"]
      assert_equal false, truthy_truthy_not["normative_approved"]

      [
        ["[1]", "include(be_truthy, be_truthy)"]
      ].each_with_index do |(observed, matcher), index|
        File.write(impl, "class Tags; def self.for(code) = #{observed}; end")
        unspecified_truthy_truthy_path = File.join(dir, "unspecified_truthy_truthy_pair_#{index}_spec.rb")
        File.write(unspecified_truthy_truthy_path, <<~SPEC)
          require_relative "tags"
          RSpec.describe Tags do
            it "keeps extras-allowed two-truthy include unspecified" do
              expect(Tags.for(1)).to #{matcher}
            end
          end
        SPEC
        unspecified_truthy_truthy_extract = run_cli("extract", "--spec", unspecified_truthy_truthy_path, "--class", "Tags", "--method", "for")
        assert_equal "passed", unspecified_truthy_truthy_extract["expectations"].first["execution_status"]
        unspecified_truthy_truthy = run_cli("generalize", expect_success: false)
        refute_equal "candidates_generated", unspecified_truthy_truthy["status"]
        assert_equal "missing_example", unspecified_truthy_truthy["status"]
        refute_equal "contain_truthy_truthy", unspecified_truthy_truthy["domain"]
        assert_equal false, unspecified_truthy_truthy["normative_approved"]
      end

      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end")
      be_nil_truthy_path = File.join(dir, "contain_exactly_be_nil_truthy_spec.rb")
      File.write(be_nil_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a truthy matcher and a nil matcher" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, be_nil)
          end
        end
      SPEC
      be_nil_truthy_holds = ->(values) { values.is_a?(Array) && values.size == 2 && ((values[0].nil? && values[1] != false && !values[1].nil?) || (values[1].nil? && values[0] != false && !values[0].nil?)) }
      assert_equal true, be_nil_truthy_holds.call([1, nil])
      assert_equal true, be_nil_truthy_holds.call([nil, 1])
      assert_equal true, be_nil_truthy_holds.call([true, nil])
      refute be_nil_truthy_holds.call([1, false])
      refute be_nil_truthy_holds.call([nil, nil])
      refute be_nil_truthy_holds.call([1])
      refute be_nil_truthy_holds.call([1, nil, 0])
      be_nil_truthy_extract = run_cli("extract", "--spec", be_nil_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", be_nil_truthy_extract["expectations"].first["execution_status"]
      be_nil_truthy = run_cli("generalize")
      assert_equal "candidates_generated", be_nil_truthy["status"]
      refute_equal "missing_example", be_nil_truthy["status"]
      assert_equal "contain_be_nil_truthy", be_nil_truthy["domain"]
      refute_equal "contain_nil_truthy", be_nil_truthy["domain"]
      refute_equal "contain_truthy_truthy", be_nil_truthy["domain"]
      refute_equal "collection", be_nil_truthy["domain"]
      assert_equal ["contain_be_nil_truthy"], be_nil_truthy["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, nil]], be_nil_truthy["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, be_nil_truthy.fetch("candidates").size
      be_nil_truthy_outputs = be_nil_truthy.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes be_nil_truthy_outputs, [1, nil]
      assert_includes be_nil_truthy_outputs, [nil, 1]
      refute_includes be_nil_truthy_outputs, [1, false]
      be_nil_truthy_query = run_cli("ask", "--input", "[1]")
      assert_nil be_nil_truthy_query["answer"]
      refute_equal [1, nil], be_nil_truthy_query["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      be_nil_truthy_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", be_nil_truthy_replay["status"], be_nil_truthy_replay.inspect
      assert_equal "verified_on_probes", be_nil_truthy_replay["translation"]
      assert_equal false, be_nil_truthy_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      be_nil_truthy_rev_impl = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", be_nil_truthy_rev_impl["status"], be_nil_truthy_rev_impl.inspect
      File.write(impl, "class Tags; def self.for(code) = [[], nil]; end")
      be_nil_truthy_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", be_nil_truthy_array["status"], be_nil_truthy_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      be_nil_truthy_false = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", be_nil_truthy_false["status"], be_nil_truthy_false.inspect
      assert_equal [1, false], be_nil_truthy_false.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      be_nil_truthy_one = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", be_nil_truthy_one["status"], be_nil_truthy_one.inspect
      File.write(impl, "class Tags; def self.for(code) = [1.0, nil]; end")
      be_nil_truthy_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", be_nil_truthy_float["status"], be_nil_truthy_float.inspect
      refute_equal "counterexample", be_nil_truthy_float["status"]
      refute_equal "matched_on_probes", be_nil_truthy_float["status"]
      assert_equal false, be_nil_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      reversed_be_nil_truthy_path = File.join(dir, "contain_exactly_be_nil_truthy_rev_spec.rb")
      File.write(reversed_be_nil_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a nil matcher and a truthy matcher" do
            expect(Tags.for(1)).to contain_exactly(be_nil, be_truthy)
          end
        end
      SPEC
      reversed_be_nil_truthy_extract = run_cli("extract", "--spec", reversed_be_nil_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_be_nil_truthy_extract["expectations"].first["execution_status"]
      reversed_be_nil_truthy = run_cli("generalize")
      assert_equal "candidates_generated", reversed_be_nil_truthy["status"]
      assert_equal "contain_be_nil_truthy", reversed_be_nil_truthy["domain"]
      assert_equal 2, reversed_be_nil_truthy.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [true, nil]; end")
      match_array_be_nil_truthy_path = File.join(dir, "match_array_be_nil_truthy_spec.rb")
      File.write(match_array_be_nil_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a truthy matcher and a nil matcher" do
            expect(Tags.for(1)).to match_array([be_truthy, be_nil])
          end
        end
      SPEC
      match_array_be_nil_truthy_extract = run_cli("extract", "--spec", match_array_be_nil_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_be_nil_truthy_extract["expectations"].first["execution_status"]
      match_array_be_nil_truthy = run_cli("generalize")
      assert_equal "candidates_generated", match_array_be_nil_truthy["status"]
      assert_equal "contain_be_nil_truthy", match_array_be_nil_truthy["domain"]
      assert_equal 2, match_array_be_nil_truthy.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [[], nil]; end")
      be_nil_truthy_array_train_path = File.join(dir, "contain_exactly_be_nil_truthy_array_spec.rb")
      File.write(be_nil_truthy_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a truthy collection member and a nil matcher" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, be_nil)
          end
        end
      SPEC
      be_nil_truthy_array_train_extract = run_cli("extract", "--spec", be_nil_truthy_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", be_nil_truthy_array_train_extract["expectations"].first["execution_status"]
      be_nil_truthy_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", be_nil_truthy_array_train["status"]
      assert_equal "missing_example", be_nil_truthy_array_train["status"]
      assert_equal false, be_nil_truthy_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, nil]; end")
      be_nil_truthy_float_train_path = File.join(dir, "contain_exactly_be_nil_truthy_float_spec.rb")
      File.write(be_nil_truthy_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a truthy float member and a nil matcher" do
            expect(Tags.for(1)).to contain_exactly(be_truthy, be_nil)
          end
        end
      SPEC
      be_nil_truthy_float_train_extract = run_cli("extract", "--spec", be_nil_truthy_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", be_nil_truthy_float_train_extract["expectations"].first["execution_status"]
      be_nil_truthy_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", be_nil_truthy_float_train["status"]
      assert_equal "missing_example", be_nil_truthy_float_train["status"]
      assert_equal false, be_nil_truthy_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      be_nil_truthy_not_path = File.join(dir, "not_contain_exactly_be_nil_truthy_spec.rb")
      File.write(be_nil_truthy_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a truthy matcher and a nil matcher" do
            expect(Tags.for(1)).not_to contain_exactly(be_truthy, be_nil)
          end
        end
      SPEC
      be_nil_truthy_not_extract = run_cli("extract", "--spec", be_nil_truthy_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", be_nil_truthy_not_extract["expectations"].first["execution_status"]
      be_nil_truthy_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", be_nil_truthy_not["status"]
      assert_equal "missing_example", be_nil_truthy_not["status"]
      assert_equal false, be_nil_truthy_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end")
      include_be_nil_truthy_path = File.join(dir, "include_be_nil_truthy_spec.rb")
      File.write(include_be_nil_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a truthy matcher and a nil matcher" do
            expect(Tags.for(1)).to include(be_truthy, be_nil)
          end
        end
      SPEC
      include_be_nil_truthy_has_both = ->(values) { values.is_a?(Array) && values.any?(&:nil?) && values.any? { |member| member != false && !member.nil? } }
      assert_equal true, include_be_nil_truthy_has_both.call([1, nil])
      assert_equal true, include_be_nil_truthy_has_both.call([nil, 1])
      assert_equal true, include_be_nil_truthy_has_both.call([1, nil, 0])
      assert_equal true, include_be_nil_truthy_has_both.call([[], nil])
      refute include_be_nil_truthy_has_both.call([nil])
      refute include_be_nil_truthy_has_both.call([1])
      refute include_be_nil_truthy_has_both.call([1, false])
      refute include_be_nil_truthy_has_both.call([nil, false])
      include_be_nil_truthy_extract = run_cli("extract", "--spec", include_be_nil_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_be_nil_truthy_extract["expectations"].first["execution_status"]
      include_be_nil_truthy = run_cli("generalize")
      assert_equal "candidates_generated", include_be_nil_truthy["status"]
      refute_equal "missing_example", include_be_nil_truthy["status"]
      assert_equal "include_be_nil_truthy", include_be_nil_truthy["domain"]
      refute_equal "contain_be_nil_truthy", include_be_nil_truthy["domain"]
      refute_equal "include_nil_truthy", include_be_nil_truthy["domain"]
      refute_equal "collection", include_be_nil_truthy["domain"]
      assert_equal ["include_be_nil_truthy"], include_be_nil_truthy["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, nil]], include_be_nil_truthy["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_be_nil_truthy.fetch("candidates").size
      include_be_nil_truthy_outputs = include_be_nil_truthy.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_be_nil_truthy_outputs, [1, nil]
      assert_includes include_be_nil_truthy_outputs, [nil, 1]
      refute_includes include_be_nil_truthy_outputs, [1, false]
      include_be_nil_truthy_query = run_cli("ask", "--input", "[1]")
      assert_nil include_be_nil_truthy_query["answer"]
      refute_equal [1, nil], include_be_nil_truthy_query["answer"]
      include_be_nil_truthy_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_be_nil_truthy_replay["status"], include_be_nil_truthy_replay.inspect
      assert_equal "verified_on_probes", include_be_nil_truthy_replay["translation"]
      assert_equal false, include_be_nil_truthy_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, nil, 0]; end")
      include_be_nil_truthy_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_be_nil_truthy_extra["status"], include_be_nil_truthy_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [[], nil]; end")
      include_be_nil_truthy_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_be_nil_truthy_array["status"], include_be_nil_truthy_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil]; end")
      include_be_nil_truthy_nil_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_be_nil_truthy_nil_only["status"], include_be_nil_truthy_nil_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_be_nil_truthy_truthy_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_be_nil_truthy_truthy_only["status"], include_be_nil_truthy_truthy_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [1.0, nil]; end")
      include_be_nil_truthy_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_be_nil_truthy_float["status"], include_be_nil_truthy_float.inspect
      refute_equal "matched_on_probes", include_be_nil_truthy_float["status"]
      assert_equal false, include_be_nil_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1, 0]; end")
      include_be_nil_truthy_rev_path = File.join(dir, "include_be_nil_be_truthy_spec.rb")
      File.write(include_be_nil_truthy_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_nil, be_truthy)
          end
        end
      SPEC
      include_be_nil_truthy_rev_extract = run_cli("extract", "--spec", include_be_nil_truthy_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_be_nil_truthy_rev_extract["expectations"].first["execution_status"]
      include_be_nil_truthy_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_be_nil_truthy_rev["status"]
      assert_equal "include_be_nil_truthy", include_be_nil_truthy_rev["domain"]
      assert_equal [[nil, 1, 0]], include_be_nil_truthy_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_be_nil_truthy_rev.fetch("candidates").size
      assert_equal false, include_be_nil_truthy_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [[], nil]; end")
      include_be_nil_truthy_array_train_path = File.join(dir, "include_be_nil_truthy_array_spec.rb")
      File.write(include_be_nil_truthy_array_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a truthy array member and a nil matcher" do
            expect(Tags.for(1)).to include(be_truthy, be_nil)
          end
        end
      SPEC
      include_be_nil_truthy_array_train_extract = run_cli("extract", "--spec", include_be_nil_truthy_array_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_be_nil_truthy_array_train_extract["expectations"].first["execution_status"]
      include_be_nil_truthy_array_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_be_nil_truthy_array_train["status"]
      assert_equal "missing_example", include_be_nil_truthy_array_train["status"]
      assert_equal false, include_be_nil_truthy_array_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, nil]; end")
      include_be_nil_truthy_float_train_path = File.join(dir, "include_be_nil_truthy_float_spec.rb")
      File.write(include_be_nil_truthy_float_train_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a truthy float member and a nil matcher" do
            expect(Tags.for(1)).to include(be_truthy, be_nil)
          end
        end
      SPEC
      include_be_nil_truthy_float_train_extract = run_cli("extract", "--spec", include_be_nil_truthy_float_train_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_be_nil_truthy_float_train_extract["expectations"].first["execution_status"]
      include_be_nil_truthy_float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_be_nil_truthy_float_train["status"]
      assert_equal "missing_example", include_be_nil_truthy_float_train["status"]
      assert_equal false, include_be_nil_truthy_float_train["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      include_be_nil_truthy_not_path = File.join(dir, "not_include_be_nil_truthy_spec.rb")
      File.write(include_be_nil_truthy_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a truthy matcher and a nil matcher" do
            expect(Tags.for(1)).not_to include(be_truthy, be_nil)
          end
        end
      SPEC
      include_be_nil_truthy_not_extract = run_cli("extract", "--spec", include_be_nil_truthy_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_be_nil_truthy_not_extract["expectations"].first["execution_status"]
      include_be_nil_truthy_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_be_nil_truthy_not["status"]
      assert_equal "missing_example", include_be_nil_truthy_not["status"]
      assert_equal false, include_be_nil_truthy_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, nil]; end")
      include_true_nil_path = File.join(dir, "include_true_nil_spec.rb")
      File.write(include_true_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a true literal and a nil matcher" do
            expect(Tags.for(1)).to include(true, be_nil)
          end
        end
      SPEC
      include_true_nil_has_both = ->(values) { values.any? { |member| member == true } && values.any?(&:nil?) }
      assert_equal true, include_true_nil_has_both.call([true, nil])
      assert_equal true, include_true_nil_has_both.call([true, nil, 1])
      refute include_true_nil_has_both.call([true])
      refute include_true_nil_has_both.call([nil])
      refute include_true_nil_has_both.call([true, true])
      include_true_nil_extract = run_cli("extract", "--spec", include_true_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_nil_extract["expectations"].first["execution_status"]
      include_true_nil = run_cli("generalize")
      assert_equal "candidates_generated", include_true_nil["status"]
      refute_equal "missing_example", include_true_nil["status"]
      assert_equal "include_true_nil", include_true_nil["domain"]
      refute_equal "contain_true_nil", include_true_nil["domain"]
      refute_equal "include_false_nil", include_true_nil["domain"]
      refute_equal "collection", include_true_nil["domain"]
      assert_equal ["true_nil"], include_true_nil["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[true, nil]], include_true_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_true_nil.fetch("candidates").size
      include_true_nil_outputs = include_true_nil.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_true_nil_outputs, [true, nil]
      assert_includes include_true_nil_outputs, [nil, true]
      refute_includes include_true_nil_outputs, [true, true]
      include_true_nil_query = run_cli("ask", "--input", "[1]")
      assert_nil include_true_nil_query["answer"]
      refute_equal [true, nil], include_true_nil_query["answer"]
      include_true_nil_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_true_nil_replay["status"], include_true_nil_replay.inspect
      assert_equal "verified_on_probes", include_true_nil_replay["translation"]
      assert_equal false, include_true_nil_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [true, nil, 1]; end")
      include_true_nil_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_true_nil_extra["status"], include_true_nil_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      include_true_nil_true_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_true_nil_true_only["status"], include_true_nil_true_only.inspect
      assert_equal [true], include_true_nil_true_only.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [true, true]; end")
      include_true_nil_both_true = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_true_nil_both_true["status"], include_true_nil_both_true.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, nil, 1.0]; end")
      include_true_nil_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_true_nil_float["status"], include_true_nil_float.inspect
      refute_equal "matched_on_probes", include_true_nil_float["status"]
      assert_equal false, include_true_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, true, 0]; end")
      include_true_nil_rev_path = File.join(dir, "include_be_nil_true_spec.rb")
      File.write(include_true_nil_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_nil, true)
          end
        end
      SPEC
      include_true_nil_rev_extract = run_cli("extract", "--spec", include_true_nil_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_nil_rev_extract["expectations"].first["execution_status"]
      include_true_nil_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_true_nil_rev["status"]
      assert_equal "include_true_nil", include_true_nil_rev["domain"]
      assert_equal [[nil, true, 0]], include_true_nil_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_true_nil_rev.fetch("candidates").size
      assert_equal false, include_true_nil_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      include_true_nil_not_path = File.join(dir, "not_include_true_nil_spec.rb")
      File.write(include_true_nil_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a true literal and a nil matcher" do
            expect(Tags.for(1)).not_to include(true, be_nil)
          end
        end
      SPEC
      include_true_nil_not_extract = run_cli("extract", "--spec", include_true_nil_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_nil_not_extract["expectations"].first["execution_status"]
      include_true_nil_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_true_nil_not["status"]
      assert_equal "missing_example", include_true_nil_not["status"]
      assert_equal false, include_true_nil_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, nil]; end")
      include_true_nil_literals_path = File.join(dir, "include_true_nil_literals_spec.rb")
      File.write(include_true_nil_literals_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true and nil literals" do
            expect(Tags.for(1)).to include(true, nil)
          end
        end
      SPEC
      include_true_nil_literals_extract = run_cli("extract", "--spec", include_true_nil_literals_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_nil_literals_extract["expectations"].first["execution_status"]
      include_true_nil_literals = run_cli("generalize")
      assert_equal "candidates_generated", include_true_nil_literals["status"]
      refute_equal "missing_example", include_true_nil_literals["status"]
      assert_equal "include_true_nil_literals", include_true_nil_literals["domain"]
      refute_equal "include_true_nil", include_true_nil_literals["domain"]
      refute_equal "include", include_true_nil_literals["domain"]
      refute_equal "collection", include_true_nil_literals["domain"]
      assert_equal ["true_nil_literals"], include_true_nil_literals["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[true, nil]], include_true_nil_literals["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_true_nil_literals.fetch("candidates").size
      include_true_nil_literals_outputs = include_true_nil_literals.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_true_nil_literals_outputs, [true, nil]
      assert_includes include_true_nil_literals_outputs, [nil, true]
      include_true_nil_literals_query = run_cli("ask", "--input", "[1]")
      assert_nil include_true_nil_literals_query["answer"]
      include_true_nil_literals_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_true_nil_literals_replay["status"], include_true_nil_literals_replay.inspect
      assert_equal "verified_on_probes", include_true_nil_literals_replay["translation"]
      File.write(impl, "class Tags; def self.for(code) = [true, nil, 1]; end")
      include_true_nil_literals_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_true_nil_literals_extra["status"], include_true_nil_literals_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      include_true_nil_literals_true_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_true_nil_literals_true_only["status"], include_true_nil_literals_true_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, nil, 1.0]; end")
      include_true_nil_literals_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_true_nil_literals_float["status"], include_true_nil_literals_float.inspect
      assert_equal false, include_true_nil_literals["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, false]; end")
      include_true_false_path = File.join(dir, "include_true_false_spec.rb")
      File.write(include_true_false_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true and false literals" do
            expect(Tags.for(1)).to include(true, false)
          end
        end
      SPEC
      include_true_false_has_both = ->(values) { values.any? { |member| member == true } && values.any? { |member| member == false } }
      assert_equal true, include_true_false_has_both.call([true, false])
      assert_equal true, include_true_false_has_both.call([true, false, 1])
      refute include_true_false_has_both.call([true])
      refute include_true_false_has_both.call([false])
      refute include_true_false_has_both.call([true, nil])
      include_true_false_extract = run_cli("extract", "--spec", include_true_false_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_false_extract["expectations"].first["execution_status"]
      include_true_false = run_cli("generalize")
      assert_equal "candidates_generated", include_true_false["status"]
      refute_equal "missing_example", include_true_false["status"]
      assert_equal "include_true_false", include_true_false["domain"]
      refute_equal "include_true_nil_literals", include_true_false["domain"]
      refute_equal "include", include_true_false["domain"]
      refute_equal "collection", include_true_false["domain"]
      assert_equal ["true_false"], include_true_false["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[true, false]], include_true_false["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_true_false.fetch("candidates").size
      include_true_false_outputs = include_true_false.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_true_false_outputs, [true, false]
      assert_includes include_true_false_outputs, [false, true]
      refute_includes include_true_false_outputs, [true, nil]
      include_true_false_query = run_cli("ask", "--input", "[1]")
      assert_nil include_true_false_query["answer"]
      include_true_false_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_true_false_replay["status"], include_true_false_replay.inspect
      assert_equal "verified_on_probes", include_true_false_replay["translation"]
      assert_equal false, include_true_false_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [true, false, 1]; end")
      include_true_false_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_true_false_extra["status"], include_true_false_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      include_true_false_true_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_true_false_true_only["status"], include_true_false_true_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, nil]; end")
      include_true_false_true_nil = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_true_false_true_nil["status"], include_true_false_true_nil.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, false, 1.0]; end")
      include_true_false_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_true_false_float["status"], include_true_false_float.inspect
      assert_equal false, include_true_false["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, true, 0]; end")
      include_true_false_rev_path = File.join(dir, "include_false_true_spec.rb")
      File.write(include_true_false_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed literal order and extra members" do
            expect(Tags.for(1)).to include(false, true)
          end
        end
      SPEC
      include_true_false_rev_extract = run_cli("extract", "--spec", include_true_false_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_false_rev_extract["expectations"].first["execution_status"]
      include_true_false_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_true_false_rev["status"]
      assert_equal "include_true_false", include_true_false_rev["domain"]
      assert_equal [[false, true, 0]], include_true_false_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_true_false_rev.fetch("candidates").size
      assert_equal false, include_true_false_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      include_true_false_not_path = File.join(dir, "not_include_true_false_spec.rb")
      File.write(include_true_false_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the true and false literals" do
            expect(Tags.for(1)).not_to include(true, false)
          end
        end
      SPEC
      include_true_false_not_extract = run_cli("extract", "--spec", include_true_false_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_false_not_extract["expectations"].first["execution_status"]
      include_true_false_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_true_false_not["status"]
      assert_equal "missing_example", include_true_false_not["status"]
      assert_equal false, include_true_false_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, false]; end")
      include_true_falsey_path = File.join(dir, "include_true_falsey_spec.rb")
      File.write(include_true_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a true literal and a falsey matcher" do
            expect(Tags.for(1)).to include(true, be_falsey)
          end
        end
      SPEC
      include_true_falsey_has_both = ->(values) { values.any? { |member| member == true } && values.any? { |member| member == false || member.nil? } }
      assert_equal true, include_true_falsey_has_both.call([true, false])
      assert_equal true, include_true_falsey_has_both.call([true, nil])
      assert_equal true, include_true_falsey_has_both.call([true, false, 1])
      refute include_true_falsey_has_both.call([true])
      refute include_true_falsey_has_both.call([false])
      refute include_true_falsey_has_both.call([false, nil])
      include_true_falsey_extract = run_cli("extract", "--spec", include_true_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_falsey_extract["expectations"].first["execution_status"]
      include_true_falsey = run_cli("generalize")
      assert_equal "candidates_generated", include_true_falsey["status"]
      refute_equal "missing_example", include_true_falsey["status"]
      assert_equal "include_true_falsey", include_true_falsey["domain"]
      refute_equal "contain_true_falsey", include_true_falsey["domain"]
      refute_equal "include_true_false", include_true_falsey["domain"]
      refute_equal "include_true_nil", include_true_falsey["domain"]
      refute_equal "collection", include_true_falsey["domain"]
      assert_equal ["true_falsey"], include_true_falsey["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[true, false]], include_true_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 4, include_true_falsey.fetch("candidates").size
      include_true_falsey_outputs = include_true_falsey.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_true_falsey_outputs, [true, false]
      assert_includes include_true_falsey_outputs, [false, true]
      assert_includes include_true_falsey_outputs, [true, nil]
      assert_includes include_true_falsey_outputs, [nil, true]
      refute_includes include_true_falsey_outputs, [true, true]
      include_true_falsey_query = run_cli("ask", "--input", "[1]")
      assert_nil include_true_falsey_query["answer"]
      refute_equal [true, false], include_true_falsey_query["answer"]
      include_true_falsey_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_true_falsey_replay["status"], include_true_falsey_replay.inspect
      assert_equal "verified_on_probes", include_true_falsey_replay["translation"]
      assert_equal false, include_true_falsey_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [true, nil, 1]; end")
      include_true_falsey_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_true_falsey_extra["status"], include_true_falsey_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      include_true_falsey_true_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_true_falsey_true_only["status"], include_true_falsey_true_only.inspect
      assert_equal [true], include_true_falsey_true_only.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      include_true_falsey_false_nil = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_true_falsey_false_nil["status"], include_true_falsey_false_nil.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, false, 1.0]; end")
      include_true_falsey_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_true_falsey_float["status"], include_true_falsey_float.inspect
      refute_equal "matched_on_probes", include_true_falsey_float["status"]
      assert_equal false, include_true_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, true, 0]; end")
      include_true_falsey_rev_path = File.join(dir, "include_be_falsey_true_spec.rb")
      File.write(include_true_falsey_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_falsey, true)
          end
        end
      SPEC
      include_true_falsey_rev_extract = run_cli("extract", "--spec", include_true_falsey_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_falsey_rev_extract["expectations"].first["execution_status"]
      include_true_falsey_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_true_falsey_rev["status"]
      assert_equal "include_true_falsey", include_true_falsey_rev["domain"]
      assert_equal [[nil, true, 0]], include_true_falsey_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 5, include_true_falsey_rev.fetch("candidates").size
      assert_equal false, include_true_falsey_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      include_true_falsey_not_path = File.join(dir, "not_include_true_falsey_spec.rb")
      File.write(include_true_falsey_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a true literal and a falsey matcher" do
            expect(Tags.for(1)).not_to include(true, be_falsey)
          end
        end
      SPEC
      include_true_falsey_not_extract = run_cli("extract", "--spec", include_true_falsey_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_falsey_not_extract["expectations"].first["execution_status"]
      include_true_falsey_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_true_falsey_not["status"]
      assert_equal "missing_example", include_true_falsey_not["status"]
      assert_equal false, include_true_falsey_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      include_false_nil_path = File.join(dir, "include_false_nil_spec.rb")
      File.write(include_false_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a false literal and a nil matcher" do
            expect(Tags.for(1)).to include(false, be_nil)
          end
        end
      SPEC
      include_false_nil_has_both = ->(values) { values.any? { |member| member == false } && values.any?(&:nil?) }
      assert_equal true, include_false_nil_has_both.call([false, nil])
      assert_equal true, include_false_nil_has_both.call([false, nil, 1])
      refute include_false_nil_has_both.call([false])
      refute include_false_nil_has_both.call([nil])
      refute include_false_nil_has_both.call([false, false])
      include_false_nil_extract = run_cli("extract", "--spec", include_false_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_nil_extract["expectations"].first["execution_status"]
      include_false_nil = run_cli("generalize")
      assert_equal "candidates_generated", include_false_nil["status"]
      refute_equal "missing_example", include_false_nil["status"]
      assert_equal "include_false_nil", include_false_nil["domain"]
      refute_equal "contain_false_nil", include_false_nil["domain"]
      refute_equal "include_positive_negative", include_false_nil["domain"]
      refute_equal "collection", include_false_nil["domain"]
      assert_equal ["false_nil"], include_false_nil["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[false, nil]], include_false_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_false_nil.fetch("candidates").size
      include_false_nil_outputs = include_false_nil.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_false_nil_outputs, [false, nil]
      assert_includes include_false_nil_outputs, [nil, false]
      refute_includes include_false_nil_outputs, [false, false]
      include_false_nil_query = run_cli("ask", "--input", "[1]")
      assert_nil include_false_nil_query["answer"]
      refute_equal [false, nil], include_false_nil_query["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      include_false_nil_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_false_nil_replay["status"], include_false_nil_replay.inspect
      assert_equal "verified_on_probes", include_false_nil_replay["translation"]
      assert_equal false, include_false_nil_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [false, nil, 1]; end")
      include_false_nil_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_false_nil_extra["status"], include_false_nil_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      include_false_nil_false_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_false_nil_false_only["status"], include_false_nil_false_only.inspect
      assert_equal [false], include_false_nil_false_only.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      include_false_nil_both_false = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_false_nil_both_false["status"], include_false_nil_both_false.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, nil, 1.0]; end")
      include_false_nil_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_false_nil_float["status"], include_false_nil_float.inspect
      refute_equal "matched_on_probes", include_false_nil_float["status"]
      assert_equal false, include_false_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, false, 0]; end")
      include_false_nil_rev_path = File.join(dir, "include_be_nil_false_spec.rb")
      File.write(include_false_nil_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_nil, false)
          end
        end
      SPEC
      include_false_nil_rev_extract = run_cli("extract", "--spec", include_false_nil_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_nil_rev_extract["expectations"].first["execution_status"]
      include_false_nil_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_false_nil_rev["status"]
      assert_equal "include_false_nil", include_false_nil_rev["domain"]
      assert_equal [[nil, false, 0]], include_false_nil_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_false_nil_rev.fetch("candidates").size
      assert_equal false, include_false_nil_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      include_false_nil_not_path = File.join(dir, "not_include_false_nil_spec.rb")
      File.write(include_false_nil_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a false literal and a nil matcher" do
            expect(Tags.for(1)).not_to include(false, be_nil)
          end
        end
      SPEC
      include_false_nil_not_extract = run_cli("extract", "--spec", include_false_nil_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_nil_not_extract["expectations"].first["execution_status"]
      include_false_nil_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_false_nil_not["status"]
      assert_equal "missing_example", include_false_nil_not["status"]
      assert_equal false, include_false_nil_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      include_false_nil_literals_path = File.join(dir, "include_false_nil_literals_spec.rb")
      File.write(include_false_nil_literals_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false and nil literals" do
            expect(Tags.for(1)).to include(false, nil)
          end
        end
      SPEC
      include_false_nil_literals_extract = run_cli("extract", "--spec", include_false_nil_literals_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_nil_literals_extract["expectations"].first["execution_status"]
      include_false_nil_literals = run_cli("generalize")
      assert_equal "candidates_generated", include_false_nil_literals["status"]
      refute_equal "missing_example", include_false_nil_literals["status"]
      assert_equal "include_false_nil_literals", include_false_nil_literals["domain"]
      refute_equal "include_false_nil", include_false_nil_literals["domain"]
      refute_equal "include", include_false_nil_literals["domain"]
      refute_equal "collection", include_false_nil_literals["domain"]
      assert_equal ["false_nil_literals"], include_false_nil_literals["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[false, nil]], include_false_nil_literals["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 2, include_false_nil_literals.fetch("candidates").size
      include_false_nil_literals_outputs = include_false_nil_literals.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes include_false_nil_literals_outputs, [false, nil]
      assert_includes include_false_nil_literals_outputs, [nil, false]
      include_false_nil_literals_query = run_cli("ask", "--input", "[1]")
      assert_nil include_false_nil_literals_query["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      include_false_nil_literals_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_false_nil_literals_replay["status"], include_false_nil_literals_replay.inspect
      assert_equal "verified_on_probes", include_false_nil_literals_replay["translation"]
      File.write(impl, "class Tags; def self.for(code) = [false, nil, 1]; end")
      include_false_nil_literals_extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_false_nil_literals_extra["status"], include_false_nil_literals_extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      include_false_nil_literals_false_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_false_nil_literals_false_only["status"], include_false_nil_literals_false_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, nil, 1.0]; end")
      include_false_nil_literals_float = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_false_nil_literals_float["status"], include_false_nil_literals_float.inspect
      assert_equal false, include_false_nil_literals["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, false, 0]; end")
      include_false_nil_literals_rev_path = File.join(dir, "include_nil_false_literals_spec.rb")
      File.write(include_false_nil_literals_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed literal order and extra members" do
            expect(Tags.for(1)).to include(nil, false)
          end
        end
      SPEC
      include_false_nil_literals_rev_extract = run_cli("extract", "--spec", include_false_nil_literals_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_nil_literals_rev_extract["expectations"].first["execution_status"]
      include_false_nil_literals_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_false_nil_literals_rev["status"]
      assert_equal "include_false_nil_literals", include_false_nil_literals_rev["domain"]
      assert_equal [[nil, false, 0]], include_false_nil_literals_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, include_false_nil_literals_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      include_false_nil_literals_not_path = File.join(dir, "not_include_false_nil_literals_spec.rb")
      File.write(include_false_nil_literals_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the false and nil literals" do
            expect(Tags.for(1)).not_to include(false, nil)
          end
        end
      SPEC
      include_false_nil_literals_not_extract = run_cli("extract", "--spec", include_false_nil_literals_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_nil_literals_not_extract["expectations"].first["execution_status"]
      include_false_nil_literals_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_false_nil_literals_not["status"]
      assert_equal "missing_example", include_false_nil_literals_not["status"]
      assert_equal false, include_false_nil_literals_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      mixed_nil_falsey_path = File.join(dir, "contain_exactly_nil_falsey_literal_spec.rb")
      File.write(mixed_nil_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a nil literal and a falsey matcher" do
            expect(Tags.for(1)).to contain_exactly(nil, be_falsey)
          end
        end
      SPEC
      mixed_nil_falsey_extract = run_cli("extract", "--spec", mixed_nil_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_nil_falsey_extract["expectations"].first["execution_status"]
      mixed_nil_falsey = run_cli("generalize")
      assert_equal "candidates_generated", mixed_nil_falsey["status"]
      refute_equal "missing_example", mixed_nil_falsey["status"]
      assert_equal "contain_nil_falsey", mixed_nil_falsey["domain"]
      refute_equal "contain_false_falsey", mixed_nil_falsey["domain"]
      refute_equal "contain_literal_falsey", mixed_nil_falsey["domain"]
      refute_equal "contain_nil_be_nil", mixed_nil_falsey["domain"]
      refute_equal "collection", mixed_nil_falsey["domain"]
      refute_equal "falsey", mixed_nil_falsey["domain"]
      assert_equal ["contain_nil_falsey"], mixed_nil_falsey["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[false, nil]], mixed_nil_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 3, mixed_nil_falsey.fetch("candidates").size
      nil_falsey_outputs = mixed_nil_falsey.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes nil_falsey_outputs, [false, nil]
      assert_includes nil_falsey_outputs, [nil, false]
      assert_includes nil_falsey_outputs, [nil, nil]
      refute_includes nil_falsey_outputs, [false, false]
      mixed_nil_falsey_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_nil_falsey_query["answer"]
      refute_equal [false, nil], mixed_nil_falsey_query["answer"]
      mixed_nil_falsey_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [false, nil], mixed_nil_falsey_observed["answer"]
      mixed_nil_falsey_witness = run_cli("distinguish")
      assert_equal [1], mixed_nil_falsey_witness["distinguishing_input"]
      refute_equal mixed_nil_falsey_witness["output_a"], mixed_nil_falsey_witness["output_b"]
      assert mixed_nil_falsey_witness["output_a"].any?(&:nil?)
      assert mixed_nil_falsey_witness["output_b"].any?(&:nil?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_nil_falsey_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_nil_falsey_replay["status"], mixed_nil_falsey_replay.inspect
      assert_equal "verified_on_probes", mixed_nil_falsey_replay["translation"]
      assert_equal false, mixed_nil_falsey_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      mixed_nil_falsey_reversed = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_nil_falsey_reversed["status"], mixed_nil_falsey_reversed.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      mixed_nil_falsey_nils = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_nil_falsey_nils["status"], mixed_nil_falsey_nils.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      mixed_nil_falsey_pair = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_nil_falsey_pair["status"], mixed_nil_falsey_pair.inspect
      assert_equal [false, false], mixed_nil_falsey_pair.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [nil, 0]; end")
      mixed_nil_falsey_zero = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_nil_falsey_zero["status"], mixed_nil_falsey_zero.inspect
      assert_equal [nil, 0], mixed_nil_falsey_zero.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [nil, 1.0]; end")
      mixed_nil_falsey_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", mixed_nil_falsey_float["status"], mixed_nil_falsey_float.inspect
      refute_equal "counterexample", mixed_nil_falsey_float["status"]
      refute_equal "matched_on_probes", mixed_nil_falsey_float["status"]
      assert_equal false, mixed_nil_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      reversed_nil_falsey_path = File.join(dir, "contain_exactly_falsey_nil_literal_spec.rb")
      File.write(reversed_nil_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a falsey matcher and a nil literal" do
            expect(Tags.for(1)).to contain_exactly(be_falsey, nil)
          end
        end
      SPEC
      reversed_nil_falsey_extract = run_cli("extract", "--spec", reversed_nil_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_nil_falsey_extract["expectations"].first["execution_status"]
      reversed_nil_falsey = run_cli("generalize")
      assert_equal "candidates_generated", reversed_nil_falsey["status"]
      assert_equal "contain_nil_falsey", reversed_nil_falsey["domain"]
      assert_equal [[nil, false]], reversed_nil_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 3, reversed_nil_falsey.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      collection_nil_path = File.join(dir, "contain_exactly_nil_nil_after_falsey_spec.rb")
      File.write(collection_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two nil literals" do
            expect(Tags.for(1)).to contain_exactly(nil, nil)
          end
        end
      SPEC
      collection_nil_extract = run_cli("extract", "--spec", collection_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", collection_nil_extract["expectations"].first["execution_status"]
      collection_nil = run_cli("generalize")
      assert_equal "candidates_generated", collection_nil["status"]
      assert_equal "collection", collection_nil["domain"]
      refute_equal "contain_nil_falsey", collection_nil["domain"]

      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      match_array_nil_falsey_path = File.join(dir, "match_array_nil_falsey_spec.rb")
      File.write(match_array_nil_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a nil literal and a falsey matcher" do
            expect(Tags.for(1)).to match_array([nil, be_falsey])
          end
        end
      SPEC
      match_array_nil_falsey_extract = run_cli("extract", "--spec", match_array_nil_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_nil_falsey_extract["expectations"].first["execution_status"]
      match_array_nil_falsey = run_cli("generalize")
      assert_equal "candidates_generated", match_array_nil_falsey["status"]
      assert_equal "contain_nil_falsey", match_array_nil_falsey["domain"]
      assert_equal [[nil, false]], match_array_nil_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 3, match_array_nil_falsey.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      mixed_nil_falsey_not_path = File.join(dir, "not_contain_exactly_nil_falsey_spec.rb")
      File.write(mixed_nil_falsey_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a nil literal and a falsey matcher" do
            expect(Tags.for(1)).not_to contain_exactly(nil, be_falsey)
          end
        end
      SPEC
      mixed_nil_falsey_not_extract = run_cli("extract", "--spec", mixed_nil_falsey_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_nil_falsey_not_extract["expectations"].first["execution_status"]
      mixed_nil_falsey_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_nil_falsey_not["status"]
      assert_equal "missing_example", mixed_nil_falsey_not["status"]
      assert_equal false, mixed_nil_falsey_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      be_nil_falsey_path = File.join(dir, "contain_exactly_be_nil_falsey_spec.rb")
      File.write(be_nil_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a nil matcher and a falsey matcher" do
            expect(Tags.for(1)).to contain_exactly(be_nil, be_falsey)
          end
        end
      SPEC
      be_nil_falsey_extract = run_cli("extract", "--spec", be_nil_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", be_nil_falsey_extract["expectations"].first["execution_status"]
      be_nil_falsey = run_cli("generalize")
      assert_equal "candidates_generated", be_nil_falsey["status"]
      refute_equal "missing_example", be_nil_falsey["status"]
      assert_equal "contain_be_nil_falsey", be_nil_falsey["domain"]
      refute_equal "contain_nil_falsey", be_nil_falsey["domain"]
      refute_equal "contain_false_falsey", be_nil_falsey["domain"]
      refute_equal "contain_be_nil_be_nil", be_nil_falsey["domain"]
      refute_equal "collection", be_nil_falsey["domain"]
      assert_equal ["contain_be_nil_falsey"], be_nil_falsey["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[nil, false]], be_nil_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 3, be_nil_falsey.fetch("candidates").size
      be_nil_falsey_outputs = be_nil_falsey.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes be_nil_falsey_outputs, [false, nil]
      assert_includes be_nil_falsey_outputs, [nil, false]
      assert_includes be_nil_falsey_outputs, [nil, nil]
      refute_includes be_nil_falsey_outputs, [false, false]
      be_nil_falsey_query = run_cli("ask", "--input", "[1]")
      assert_nil be_nil_falsey_query["answer"]
      refute_equal [nil, false], be_nil_falsey_query["answer"]
      be_nil_falsey_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [nil, false], be_nil_falsey_observed["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      be_nil_falsey_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", be_nil_falsey_replay["status"], be_nil_falsey_replay.inspect
      assert_equal "verified_on_probes", be_nil_falsey_replay["translation"]
      assert_equal false, be_nil_falsey_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      be_nil_falsey_reversed = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", be_nil_falsey_reversed["status"], be_nil_falsey_reversed.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      be_nil_falsey_nils = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", be_nil_falsey_nils["status"], be_nil_falsey_nils.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      be_nil_falsey_pair = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", be_nil_falsey_pair["status"], be_nil_falsey_pair.inspect
      assert_equal [false, false], be_nil_falsey_pair.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [nil, 0]; end")
      be_nil_falsey_zero = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", be_nil_falsey_zero["status"], be_nil_falsey_zero.inspect
      assert_equal [nil, 0], be_nil_falsey_zero.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [nil, 1.0]; end")
      be_nil_falsey_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", be_nil_falsey_float["status"], be_nil_falsey_float.inspect
      refute_equal "counterexample", be_nil_falsey_float["status"]
      assert_equal false, be_nil_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      reversed_be_nil_falsey_path = File.join(dir, "contain_exactly_falsey_be_nil_spec.rb")
      File.write(reversed_be_nil_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a falsey matcher and a nil matcher" do
            expect(Tags.for(1)).to contain_exactly(be_falsey, be_nil)
          end
        end
      SPEC
      reversed_be_nil_falsey_extract = run_cli("extract", "--spec", reversed_be_nil_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_be_nil_falsey_extract["expectations"].first["execution_status"]
      reversed_be_nil_falsey = run_cli("generalize")
      assert_equal "candidates_generated", reversed_be_nil_falsey["status"]
      assert_equal "contain_be_nil_falsey", reversed_be_nil_falsey["domain"]
      assert_equal 3, reversed_be_nil_falsey.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      match_array_be_nil_falsey_path = File.join(dir, "match_array_be_nil_falsey_spec.rb")
      File.write(match_array_be_nil_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a nil matcher and a falsey matcher" do
            expect(Tags.for(1)).to match_array([be_nil, be_falsey])
          end
        end
      SPEC
      match_array_be_nil_falsey_extract = run_cli("extract", "--spec", match_array_be_nil_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_be_nil_falsey_extract["expectations"].first["execution_status"]
      match_array_be_nil_falsey = run_cli("generalize")
      assert_equal "candidates_generated", match_array_be_nil_falsey["status"]
      assert_equal "contain_be_nil_falsey", match_array_be_nil_falsey["domain"]
      assert_equal 3, match_array_be_nil_falsey.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      nil_literal_after_be_nil_path = File.join(dir, "contain_exactly_nil_falsey_after_be_nil_spec.rb")
      File.write(nil_literal_after_be_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "keeps a nil literal and a falsey matcher distinct" do
            expect(Tags.for(1)).to contain_exactly(nil, be_falsey)
          end
        end
      SPEC
      nil_literal_after_be_nil_extract = run_cli("extract", "--spec", nil_literal_after_be_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_literal_after_be_nil_extract["expectations"].first["execution_status"]
      nil_literal_after_be_nil = run_cli("generalize")
      assert_equal "contain_nil_falsey", nil_literal_after_be_nil["domain"]
      refute_equal "contain_be_nil_falsey", nil_literal_after_be_nil["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      be_nil_falsey_not_path = File.join(dir, "not_contain_exactly_be_nil_falsey_spec.rb")
      File.write(be_nil_falsey_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a nil matcher and a falsey matcher" do
            expect(Tags.for(1)).not_to contain_exactly(be_nil, be_falsey)
          end
        end
      SPEC
      be_nil_falsey_not_extract = run_cli("extract", "--spec", be_nil_falsey_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", be_nil_falsey_not_extract["expectations"].first["execution_status"]
      be_nil_falsey_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", be_nil_falsey_not["status"]
      assert_equal "missing_example", be_nil_falsey_not["status"]
      assert_equal false, be_nil_falsey_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, nil]; end")
      two_falsey_path = File.join(dir, "contain_exactly_two_falsey_spec.rb")
      File.write(two_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two falsey matchers" do
            expect(Tags.for(1)).to contain_exactly(be_falsey, be_falsey)
          end
        end
      SPEC
      two_falsey_extract = run_cli("extract", "--spec", two_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_falsey_extract["expectations"].first["execution_status"]
      two_falsey = run_cli("generalize")
      assert_equal "candidates_generated", two_falsey["status"]
      refute_equal "missing_example", two_falsey["status"]
      assert_equal "contain_falsey_falsey", two_falsey["domain"]
      refute_equal "contain_false_falsey", two_falsey["domain"]
      refute_equal "contain_nil_falsey", two_falsey["domain"]
      refute_equal "contain_be_nil_falsey", two_falsey["domain"]
      refute_equal "collection", two_falsey["domain"]
      assert_equal ["contain_falsey_falsey"], two_falsey["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[false, nil]], two_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 4, two_falsey.fetch("candidates").size
      two_falsey_outputs = two_falsey.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes two_falsey_outputs, [false, false]
      assert_includes two_falsey_outputs, [false, nil]
      assert_includes two_falsey_outputs, [nil, false]
      assert_includes two_falsey_outputs, [nil, nil]
      two_falsey_query = run_cli("ask", "--input", "[1]")
      assert_nil two_falsey_query["answer"]
      refute_equal [false, nil], two_falsey_query["answer"]
      two_falsey_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [false, nil], two_falsey_observed["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      two_falsey_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", two_falsey_replay["status"], two_falsey_replay.inspect
      assert_equal "verified_on_probes", two_falsey_replay["translation"]
      assert_equal false, two_falsey_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [false, false]; end")
      two_falsey_pair = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", two_falsey_pair["status"], two_falsey_pair.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      two_falsey_nils = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", two_falsey_nils["status"], two_falsey_nils.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, 0]; end")
      two_falsey_zero = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", two_falsey_zero["status"], two_falsey_zero.inspect
      assert_equal [false, 0], two_falsey_zero.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [nil, 1.0]; end")
      two_falsey_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", two_falsey_float["status"], two_falsey_float.inspect
      refute_equal "counterexample", two_falsey_float["status"]
      assert_equal false, two_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, false]; end")
      match_array_two_falsey_path = File.join(dir, "match_array_two_falsey_spec.rb")
      File.write(match_array_two_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches two falsey matchers" do
            expect(Tags.for(1)).to match_array([be_falsey, be_falsey])
          end
        end
      SPEC
      match_array_two_falsey_extract = run_cli("extract", "--spec", match_array_two_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_two_falsey_extract["expectations"].first["execution_status"]
      match_array_two_falsey = run_cli("generalize")
      assert_equal "candidates_generated", match_array_two_falsey["status"]
      assert_equal "contain_falsey_falsey", match_array_two_falsey["domain"]
      assert_equal 4, match_array_two_falsey.fetch("candidates").size

      File.write(impl, "class Tags; def self.for(code) = [false, 0]; end")
      two_falsey_not_path = File.join(dir, "not_contain_exactly_two_falsey_spec.rb")
      File.write(two_falsey_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects two falsey matchers" do
            expect(Tags.for(1)).not_to contain_exactly(be_falsey, be_falsey)
          end
        end
      SPEC
      two_falsey_not_extract = run_cli("extract", "--spec", two_falsey_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_falsey_not_extract["expectations"].first["execution_status"]
      two_falsey_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", two_falsey_not["status"]
      assert_equal "missing_example", two_falsey_not["status"]
      assert_equal false, two_falsey_not["normative_approved"]

      [
        ["[false, 1]", "include(false, be_falsey)"]
      ].each_with_index do |(observed, matcher), index|
        File.write(impl, "class Tags; def self.for(code) = #{observed}; end")
        unspecified_path = File.join(dir, "unspecified_falsey_pair_#{index}_spec.rb")
        File.write(unspecified_path, <<~SPEC)
          require_relative "tags"
          RSpec.describe Tags do
            it "keeps a remaining falsey pair unspecified" do
              expect(Tags.for(1)).to #{matcher}
            end
          end
        SPEC
        unspecified_extract = run_cli("extract", "--spec", unspecified_path, "--class", "Tags", "--method", "for")
        assert_equal "passed", unspecified_extract["expectations"].first["execution_status"]
        unspecified = run_cli("generalize", expect_success: false)
        refute_equal "candidates_generated", unspecified["status"]
        assert_equal "missing_example", unspecified["status"]
        refute_equal "contain_false_falsey", unspecified["domain"]
        refute_equal "contain_false_nil", unspecified["domain"]
        refute_equal "contain_true_nil", unspecified["domain"]
        refute_equal "contain_true_falsey", unspecified["domain"]
        refute_equal "include_true_nil", unspecified["domain"]
        refute_equal "include_true_nil_literals", unspecified["domain"]
        refute_equal "include_true_false", unspecified["domain"]
        refute_equal "include_true_falsey", unspecified["domain"]
        refute_equal "contain_true_truthy", unspecified["domain"]
        refute_equal "include_false_nil", unspecified["domain"]
        refute_equal "include_false_nil_literals", unspecified["domain"]
        refute_equal "contain_nil_falsey", unspecified["domain"]
        refute_equal "contain_be_nil_falsey", unspecified["domain"]
        refute_equal "contain_falsey_falsey", unspecified["domain"]
        assert_equal false, unspecified["normative_approved"]
      end

      File.write(impl, "class Tags; def self.for(code) = [0, false]; end")
      mixed_zero_falsey_lit_path = File.join(dir, "contain_exactly_mixed_zero_falsey_literal_spec.rb")
      File.write(mixed_zero_falsey_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a zero literal and a falsey matcher" do
            expect(Tags.for(1)).to contain_exactly(0, be_falsey)
          end
        end
      SPEC
      mixed_zero_falsey_lit_extract = run_cli("extract", "--spec", mixed_zero_falsey_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_zero_falsey_lit_extract["expectations"].first["execution_status"]
      mixed_zero_falsey_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_zero_falsey_lit["status"]
      assert_equal "contain_literal_falsey", mixed_zero_falsey_lit["domain"]
      assert_equal [0], mixed_zero_falsey_lit["training_examples_checked"].map { |row| row["literal"] }
      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      mixed_zero_falsey_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_zero_falsey_lit_bad["status"], mixed_zero_falsey_lit_bad.inspect
      assert_equal false, mixed_zero_falsey_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, nil]; end")
      mixed_neg_falsey_lit_path = File.join(dir, "contain_exactly_mixed_negative_falsey_literal_spec.rb")
      File.write(mixed_neg_falsey_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a negative literal and a falsey matcher" do
            expect(Tags.for(1)).to contain_exactly(-1, be_falsey)
          end
        end
      SPEC
      mixed_neg_falsey_lit_extract = run_cli("extract", "--spec", mixed_neg_falsey_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_neg_falsey_lit_extract["expectations"].first["execution_status"]
      mixed_neg_falsey_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_neg_falsey_lit["status"]
      assert_equal "contain_literal_falsey", mixed_neg_falsey_lit["domain"]
      assert_equal [-1], mixed_neg_falsey_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      assert_equal false, mixed_neg_falsey_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      match_array_falsey_lit_path = File.join(dir, "match_array_mixed_falsey_literal_spec.rb")
      File.write(match_array_falsey_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a literal and a falsey matcher" do
            expect(Tags.for(1)).to match_array([1, be_falsey])
          end
        end
      SPEC
      match_array_falsey_lit_extract = run_cli("extract", "--spec", match_array_falsey_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_falsey_lit_extract["expectations"].first["execution_status"]
      match_array_falsey_lit = run_cli("generalize")
      assert_equal "candidates_generated", match_array_falsey_lit["status"]
      assert_equal "contain_literal_falsey", match_array_falsey_lit["domain"]
      assert_equal [[nil, 1]], match_array_falsey_lit["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_falsey_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      mixed_truthy_path = File.join(dir, "contain_exactly_mixed_truthy_literal_spec.rb")
      File.write(mixed_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a truthy matcher" do
            expect(Tags.for(1)).to contain_exactly(1, be_truthy)
          end
        end
      SPEC
      assert_equal true, [1, 2].include?(1) && [1, 2].all? { |item| item != false && !item.nil? }
      refute [1, false].all? { |item| item != false && !item.nil? }
      mixed_truthy_extract = run_cli("extract", "--spec", mixed_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_truthy_extract["expectations"].first["execution_status"]
      mixed_truthy = run_cli("generalize")
      assert_equal "candidates_generated", mixed_truthy["status"]
      refute_equal "missing_example", mixed_truthy["status"]
      assert_equal "contain_literal_truthy", mixed_truthy["domain"]
      refute_equal "contain_literal_falsey", mixed_truthy["domain"]
      refute_equal "truthy", mixed_truthy["domain"]
      refute_equal "collection", mixed_truthy["domain"]
      assert_equal ["contain_literal_truthy"], mixed_truthy["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], mixed_truthy["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, 2]], mixed_truthy["training_examples_checked"].map { |row| row["observed"] }
      mixed_truthy_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_truthy_query["answer"]
      refute_equal [1, 2], mixed_truthy_query["answer"]
      mixed_truthy_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 2], mixed_truthy_observed["answer"]
      mixed_truthy_witness = run_cli("distinguish")
      assert_equal [1], mixed_truthy_witness["distinguishing_input"]
      refute_equal mixed_truthy_witness["output_a"], mixed_truthy_witness["output_b"]
      assert mixed_truthy_witness["output_a"].include?(1)
      assert mixed_truthy_witness["output_b"].include?(1)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_truthy_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_truthy_replay["status"], mixed_truthy_replay.inspect
      assert_equal "verified_on_probes", mixed_truthy_replay["translation"]
      assert_equal false, mixed_truthy_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, \"\"]; end")
      mixed_truthy_string = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_truthy_string["status"], mixed_truthy_string.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, []]; end")
      mixed_truthy_array = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_truthy_array["status"], mixed_truthy_array.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      mixed_truthy_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_truthy_bad["status"], mixed_truthy_bad.inspect
      assert_equal [1, false], mixed_truthy_bad.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [1, 1.0]; end")
      mixed_truthy_float_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", mixed_truthy_float_replay["status"], mixed_truthy_float_replay.inspect
      refute_equal "counterexample", mixed_truthy_float_replay["status"]
      refute_equal "matched_on_probes", mixed_truthy_float_replay["status"]
      assert_equal false, mixed_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, 2]; end")
      mixed_truthy_float_path = File.join(dir, "contain_exactly_mixed_truthy_float_spec.rb")
      File.write(mixed_truthy_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a truthy matcher with a float member" do
            expect(Tags.for(1)).to contain_exactly(1, be_truthy)
          end
        end
      SPEC
      mixed_truthy_float_extract = run_cli("extract", "--spec", mixed_truthy_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_truthy_float_extract["expectations"].first["execution_status"]
      assert_equal [1.0, 2], mixed_truthy_float_extract["expectations"].first["observed_value"]
      mixed_truthy_float = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_truthy_float["status"]
      assert_equal "missing_example", mixed_truthy_float["status"]
      assert_equal false, mixed_truthy_float["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, []]; end")
      mixed_truthy_array_path = File.join(dir, "contain_exactly_mixed_truthy_array_spec.rb")
      File.write(mixed_truthy_array_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a truthy matcher with an array member" do
            expect(Tags.for(1)).to contain_exactly(1, be_truthy)
          end
        end
      SPEC
      mixed_truthy_array_extract = run_cli("extract", "--spec", mixed_truthy_array_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_truthy_array_extract["expectations"].first["execution_status"]
      mixed_truthy_array_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_truthy_array_gen["status"]
      assert_equal "missing_example", mixed_truthy_array_gen["status"]
      assert_equal false, mixed_truthy_array_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      mixed_truthy_not_path = File.join(dir, "not_contain_exactly_mixed_truthy_literal_spec.rb")
      File.write(mixed_truthy_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and a truthy matcher" do
            expect(Tags.for(1)).not_to contain_exactly(1, be_truthy)
          end
        end
      SPEC
      mixed_truthy_not_extract = run_cli("extract", "--spec", mixed_truthy_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_truthy_not_extract["expectations"].first["execution_status"]
      mixed_truthy_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_truthy_not["status"]
      assert_equal "missing_example", mixed_truthy_not["status"]
      assert_equal false, mixed_truthy_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [\"1\", 2]; end")
      mixed_truthy_string_lit_path = File.join(dir, "contain_exactly_string_truthy_literal_spec.rb")
      File.write(mixed_truthy_string_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a string literal and a truthy matcher" do
            expect(Tags.for(1)).to contain_exactly("1", be_truthy)
          end
        end
      SPEC
      mixed_truthy_string_lit_extract = run_cli("extract", "--spec", mixed_truthy_string_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_truthy_string_lit_extract["expectations"].first["execution_status"]
      mixed_truthy_string_lit = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_truthy_string_lit["status"]
      assert_equal "missing_example", mixed_truthy_string_lit["status"]
      assert_equal false, mixed_truthy_string_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      mixed_zero_truthy_path = File.join(dir, "contain_exactly_mixed_zero_truthy_literal_spec.rb")
      File.write(mixed_zero_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a zero literal and a truthy matcher" do
            expect(Tags.for(1)).to contain_exactly(0, be_truthy)
          end
        end
      SPEC
      mixed_zero_truthy_extract = run_cli("extract", "--spec", mixed_zero_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_zero_truthy_extract["expectations"].first["execution_status"]
      mixed_zero_truthy = run_cli("generalize")
      assert_equal "candidates_generated", mixed_zero_truthy["status"]
      assert_equal "contain_literal_truthy", mixed_zero_truthy["domain"]
      assert_equal [0], mixed_zero_truthy["training_examples_checked"].map { |row| row["literal"] }
      File.write(impl, "class Tags; def self.for(code) = [0, false]; end")
      mixed_zero_truthy_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_zero_truthy_bad["status"], mixed_zero_truthy_bad.inspect
      assert_equal false, mixed_zero_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, \"\"]; end")
      mixed_string_truthy_path = File.join(dir, "contain_exactly_mixed_string_truthy_literal_spec.rb")
      File.write(mixed_string_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a truthy string matcher" do
            expect(Tags.for(1)).to contain_exactly(1, be_truthy)
          end
        end
      SPEC
      mixed_string_truthy_extract = run_cli("extract", "--spec", mixed_string_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_string_truthy_extract["expectations"].first["execution_status"]
      mixed_string_truthy = run_cli("generalize")
      assert_equal "candidates_generated", mixed_string_truthy["status"]
      assert_equal "contain_literal_truthy", mixed_string_truthy["domain"]
      assert_equal [[1, ""]], mixed_string_truthy["training_examples_checked"].map { |row| row["observed"] }
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      assert_equal false, mixed_string_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 1]; end")
      match_array_truthy_path = File.join(dir, "match_array_mixed_truthy_literal_spec.rb")
      File.write(match_array_truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a literal and a truthy matcher" do
            expect(Tags.for(1)).to match_array([1, be_truthy])
          end
        end
      SPEC
      match_array_truthy_extract = run_cli("extract", "--spec", match_array_truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_truthy_extract["expectations"].first["execution_status"]
      match_array_truthy = run_cli("generalize")
      assert_equal "candidates_generated", match_array_truthy["status"]
      assert_equal "contain_literal_truthy", match_array_truthy["domain"]
      assert_equal [[2, 1]], match_array_truthy["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      odd_positive_path = File.join(dir, "contain_exactly_odd_positive_spec.rb")
      File.write(odd_positive_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one odd matcher and one positive matcher" do
            expect(Tags.for(1)).to contain_exactly(be_odd, be_positive)
          end
        end
      SPEC
      assert_equal true, [1, 2].size == 2 && (([1, 2][0].odd? && [1, 2][1].positive?) || ([1, 2][1].odd? && [1, 2][0].positive?))
      refute(([1, -2][0].odd? && [1, -2][1].positive?) || ([1, -2][1].odd? && [1, -2][0].positive?))
      odd_positive_extract = run_cli("extract", "--spec", odd_positive_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", odd_positive_extract["expectations"].first["execution_status"]
      odd_positive = run_cli("generalize")
      assert_equal "candidates_generated", odd_positive["status"]
      refute_equal "missing_example", odd_positive["status"]
      assert_equal "contain_odd_positive", odd_positive["domain"]
      refute_equal "contain_odd_even", odd_positive["domain"]
      refute_equal "include_odd", odd_positive["domain"]
      refute_equal "collection", odd_positive["domain"]
      assert_equal ["contain_odd_positive"], odd_positive["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 2]], odd_positive["training_examples_checked"].map { |row| row["observed"] }
      odd_positive_query = run_cli("ask", "--input", "[1]")
      assert_nil odd_positive_query["answer"]
      refute_equal [1, 2], odd_positive_query["answer"]
      odd_positive_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 2], odd_positive_observed["answer"]
      odd_positive_witness = run_cli("distinguish")
      assert_equal [1], odd_positive_witness["distinguishing_input"]
      refute_equal odd_positive_witness["output_a"], odd_positive_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      odd_positive_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", odd_positive_replay["status"], odd_positive_replay.inspect
      assert_equal false, odd_positive_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [-1, 2]; end")
      odd_positive_neg = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", odd_positive_neg["status"], odd_positive_neg.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, -2]; end")
      odd_positive_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", odd_positive_bad["status"], odd_positive_bad.inspect
      assert_equal [1, -2], odd_positive_bad.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [1, 2.0]; end")
      odd_positive_float_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", odd_positive_float_replay["status"], odd_positive_float_replay.inspect
      refute_equal "counterexample", odd_positive_float_replay["status"]
      refute_equal "matched_on_probes", odd_positive_float_replay["status"]
      assert_equal false, odd_positive["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2.0]; end")
      odd_positive_float_path = File.join(dir, "contain_exactly_odd_positive_float_spec.rb")
      File.write(odd_positive_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one odd matcher and one positive matcher with a float member" do
            expect(Tags.for(1)).to contain_exactly(be_odd, be_positive)
          end
        end
      SPEC
      odd_positive_float_extract = run_cli("extract", "--spec", odd_positive_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", odd_positive_float_extract["expectations"].first["execution_status"]
      assert_equal [1, 2.0], odd_positive_float_extract["expectations"].first["observed_value"]
      odd_positive_float = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", odd_positive_float["status"]
      assert_equal "missing_example", odd_positive_float["status"]
      assert_equal false, odd_positive_float["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, -2]; end")
      odd_positive_not_path = File.join(dir, "not_contain_exactly_odd_positive_spec.rb")
      File.write(odd_positive_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects one odd matcher and one positive matcher" do
            expect(Tags.for(1)).not_to contain_exactly(be_odd, be_positive)
          end
        end
      SPEC
      odd_positive_not_extract = run_cli("extract", "--spec", odd_positive_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", odd_positive_not_extract["expectations"].first["execution_status"]
      odd_positive_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", odd_positive_not["status"]
      assert_equal "missing_example", odd_positive_not["status"]
      assert_equal false, odd_positive_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      include_odd_positive_path = File.join(dir, "include_odd_positive_spec.rb")
      File.write(include_odd_positive_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd matcher and a positive matcher" do
            expect(Tags.for(1)).to include(be_odd, be_positive)
          end
        end
      SPEC
      include_odd_positive_extract = run_cli("extract", "--spec", include_odd_positive_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_positive_extract["expectations"].first["execution_status"]
      include_odd_positive = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_odd_positive["status"]
      refute_equal "contain_odd_positive", include_odd_positive["domain"]
      assert_equal "missing_example", include_odd_positive["status"]
      assert_equal false, include_odd_positive["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, -2]; end")
      odd_positive_failed_path = File.join(dir, "contain_exactly_odd_positive_failed_spec.rb")
      File.write(odd_positive_failed_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "fails when one odd value cannot cover the positive matcher" do
            expect(Tags.for(1)).to contain_exactly(be_odd, be_positive)
          end
        end
      SPEC
      odd_positive_failed_extract = run_cli("extract", "--spec", odd_positive_failed_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", odd_positive_failed_extract["expectations"].first["execution_status"]
      odd_positive_failed = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", odd_positive_failed["status"]
      assert_equal false, odd_positive_failed["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, 2]; end")
      reversed_odd_positive_path = File.join(dir, "contain_exactly_reversed_odd_positive_spec.rb")
      File.write(reversed_odd_positive_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one positive matcher and one odd matcher" do
            expect(Tags.for(1)).to contain_exactly(be_positive, be_odd)
          end
        end
      SPEC
      reversed_odd_positive_extract = run_cli("extract", "--spec", reversed_odd_positive_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_odd_positive_extract["expectations"].first["execution_status"]
      reversed_odd_positive = run_cli("generalize")
      assert_equal "candidates_generated", reversed_odd_positive["status"]
      assert_equal "contain_odd_positive", reversed_odd_positive["domain"]
      assert_equal [[-1, 2]], reversed_odd_positive["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, reversed_odd_positive["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 1]; end")
      match_array_odd_positive_path = File.join(dir, "match_array_odd_positive_spec.rb")
      File.write(match_array_odd_positive_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches one odd matcher and one positive matcher" do
            expect(Tags.for(1)).to match_array([be_odd, be_positive])
          end
        end
      SPEC
      match_array_odd_positive_extract = run_cli("extract", "--spec", match_array_odd_positive_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_odd_positive_extract["expectations"].first["execution_status"]
      match_array_odd_positive = run_cli("generalize")
      assert_equal "candidates_generated", match_array_odd_positive["status"]
      assert_equal "contain_odd_positive", match_array_odd_positive["domain"]
      assert_equal [[2, 1]], match_array_odd_positive["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_odd_positive["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      nil_be_nil_path = File.join(dir, "contain_exactly_nil_be_nil_spec.rb")
      File.write(nil_be_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a nil literal and a nil matcher" do
            expect(Tags.for(1)).to contain_exactly(nil, be_nil)
          end
        end
      SPEC
      assert_equal true, [nil, nil].size == 2 && [nil, nil].all?(&:nil?)
      refute [nil, 1].all?(&:nil?)
      refute false.nil?
      nil_be_nil_extract = run_cli("extract", "--spec", nil_be_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_be_nil_extract["expectations"].first["execution_status"]
      nil_be_nil = run_cli("generalize")
      assert_equal "candidates_generated", nil_be_nil["status"]
      refute_equal "missing_example", nil_be_nil["status"]
      assert_equal "contain_nil_be_nil", nil_be_nil["domain"]
      refute_equal "contain_literal_nil", nil_be_nil["domain"]
      refute_equal "collection", nil_be_nil["domain"]
      refute_equal "nil", nil_be_nil["domain"]
      assert_equal ["contain_nil_be_nil"], nil_be_nil["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[nil, nil]], nil_be_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 1, nil_be_nil.fetch("candidates").size
      assert_equal [[nil, nil]], nil_be_nil.dig("candidates", 0, "outputs")
      nil_be_nil_query = run_cli("ask", "--input", "[1]")
      assert_equal "underspecified", nil_be_nil_query["status"]
      assert_equal true, nil_be_nil_query["common_candidate_conclusion"]
      assert_equal [nil, nil], nil_be_nil_query["answer"]
      refute_equal true, nil_be_nil["normative_approved"]
      nil_be_nil_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [nil, nil], nil_be_nil_observed["answer"]
      nil_be_nil_witness = run_cli("distinguish")
      assert_equal "no_candidates_to_distinguish", nil_be_nil_witness["status"]
      refute_equal "distinguishing_input_found", nil_be_nil_witness["status"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      nil_be_nil_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", nil_be_nil_replay["status"], nil_be_nil_replay.inspect
      assert_equal "verified_on_probes", nil_be_nil_replay["translation"]
      assert_operator nil_be_nil_replay["checked_output_probes"], :>=, 4
      assert_equal false, nil_be_nil_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      nil_be_nil_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", nil_be_nil_bad["status"], nil_be_nil_bad.inspect
      assert_equal [nil, 1], nil_be_nil_bad.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [nil, 1.0]; end")
      nil_be_nil_float_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", nil_be_nil_float_replay["status"], nil_be_nil_float_replay.inspect
      refute_equal "counterexample", nil_be_nil_float_replay["status"]
      refute_equal "matched_on_probes", nil_be_nil_float_replay["status"]
      assert_equal false, nil_be_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      reversed_nil_be_nil_path = File.join(dir, "contain_exactly_reversed_nil_be_nil_spec.rb")
      File.write(reversed_nil_be_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a nil matcher and a nil literal" do
            expect(Tags.for(1)).to contain_exactly(be_nil, nil)
          end
        end
      SPEC
      reversed_nil_be_nil_extract = run_cli("extract", "--spec", reversed_nil_be_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", reversed_nil_be_nil_extract["expectations"].first["execution_status"]
      reversed_nil_be_nil = run_cli("generalize")
      assert_equal "candidates_generated", reversed_nil_be_nil["status"]
      assert_equal "contain_nil_be_nil", reversed_nil_be_nil["domain"]
      assert_equal [[nil, nil]], reversed_nil_be_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, reversed_nil_be_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      match_array_nil_be_nil_path = File.join(dir, "match_array_nil_be_nil_spec.rb")
      File.write(match_array_nil_be_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a nil literal and a nil matcher" do
            expect(Tags.for(1)).to match_array([nil, be_nil])
          end
        end
      SPEC
      match_array_nil_be_nil_extract = run_cli("extract", "--spec", match_array_nil_be_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_nil_be_nil_extract["expectations"].first["execution_status"]
      match_array_nil_be_nil = run_cli("generalize")
      assert_equal "candidates_generated", match_array_nil_be_nil["status"]
      assert_equal "contain_nil_be_nil", match_array_nil_be_nil["domain"]
      assert_equal [[nil, nil]], match_array_nil_be_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_nil_be_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      nil_be_nil_not_path = File.join(dir, "not_contain_exactly_nil_be_nil_spec.rb")
      File.write(nil_be_nil_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a nil literal and a nil matcher" do
            expect(Tags.for(1)).not_to contain_exactly(nil, be_nil)
          end
        end
      SPEC
      nil_be_nil_not_extract = run_cli("extract", "--spec", nil_be_nil_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_be_nil_not_extract["expectations"].first["execution_status"]
      nil_be_nil_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", nil_be_nil_not["status"]
      assert_equal "missing_example", nil_be_nil_not["status"]
      assert_equal false, nil_be_nil_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      include_nil_path = File.join(dir, "include_nil_spec.rb")
      File.write(include_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a nil member" do
            expect(Tags.for(1)).to include(nil)
          end
        end
      SPEC
      include_nil_extract = run_cli("extract", "--spec", include_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_nil_extract["expectations"].first["execution_status"]
      include_nil = run_cli("generalize")
      assert_equal "candidates_generated", include_nil["status"]
      refute_equal "missing_example", include_nil["status"]
      assert_equal "include_nil_literal", include_nil["domain"]
      refute_equal "contain_nil_be_nil", include_nil["domain"]
      refute_equal "include_literal_nil", include_nil["domain"]
      assert_equal [nil], include_nil["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [[nil, nil]], include_nil["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[nil, nil]], include_nil["training_examples_checked"].map { |row| row["output"] }
      assert_equal false, include_nil["normative_approved"]

      tagged_ok = { "type" => "symbol", "name" => "ok" }
      File.write(impl, "class Tags; def self.for(code) = [\"ok\", :ok, 1]; end")
      include_str_symbol_path = File.join(dir, "include_str_symbol_spec.rb")
      File.write(include_str_symbol_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes one string and one symbol" do
            expect(Tags.for(1)).to include("ok", :ok)
          end
        end
      SPEC
      include_str_symbol_extract = run_cli("extract", "--spec", include_str_symbol_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_str_symbol_extract["expectations"].first["execution_status"]
      include_str_symbol = run_cli("generalize")
      assert_equal "candidates_generated", include_str_symbol["status"]
      refute_equal "missing_example", include_str_symbol["status"]
      assert_equal "include_literal_str_symbol", include_str_symbol["domain"]
      refute_equal "include_literal_int_string", include_str_symbol["domain"]
      refute_equal "include_literal_int_symbol", include_str_symbol["domain"]
      assert_equal ["ok"], include_str_symbol["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [tagged_ok], include_str_symbol["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [["ok", tagged_ok, 1]], include_str_symbol["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [["ok", tagged_ok, 1]], include_str_symbol["training_examples_checked"].map { |row| row["output"] }
      assert_equal false, include_str_symbol["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, \"ok\", 1]; end")
      include_true_string_path = File.join(dir, "include_true_string_spec.rb")
      File.write(include_true_string_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true literal and one string" do
            expect(Tags.for(1)).to include(true, "ok")
          end
        end
      SPEC
      include_true_string_extract = run_cli("extract", "--spec", include_true_string_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_string_extract["expectations"].first["execution_status"]
      include_true_string = run_cli("generalize")
      assert_equal "candidates_generated", include_true_string["status"]
      refute_equal "missing_example", include_true_string["status"]
      assert_equal "include_literal_true_string", include_true_string["domain"]
      refute_equal "include_literal_true", include_true_string["domain"]
      refute_equal "include_literal_int_string", include_true_string["domain"]
      assert_equal [true], include_true_string["training_examples_checked"].map { |row| row["literal"] }
      assert_equal ["ok"], include_true_string["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [[true, "ok", 1]], include_true_string["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[true, "ok", 1]], include_true_string["training_examples_checked"].map { |row| row["output"] }
      assert_equal false, include_true_string["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, \"ok\", 1]; end")
      include_false_string_path = File.join(dir, "include_false_string_spec.rb")
      File.write(include_false_string_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false literal and one string" do
            expect(Tags.for(1)).to include(false, "ok")
          end
        end
      SPEC
      include_false_string_extract = run_cli("extract", "--spec", include_false_string_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_string_extract["expectations"].first["execution_status"]
      include_false_string = run_cli("generalize")
      assert_equal "candidates_generated", include_false_string["status"]
      refute_equal "missing_example", include_false_string["status"]
      assert_equal "include_literal_false_string", include_false_string["domain"]
      refute_equal "include_literal_false", include_false_string["domain"]
      refute_equal "include_literal_int_string", include_false_string["domain"]
      refute_equal "include_literal_true_string", include_false_string["domain"]
      assert_equal [false], include_false_string["training_examples_checked"].map { |row| row["literal"] }
      assert_equal ["ok"], include_false_string["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [[false, "ok", 1]], include_false_string["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[false, "ok", 1]], include_false_string["training_examples_checked"].map { |row| row["output"] }
      assert_equal false, include_false_string["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, \"ok\", 1]; end")
      include_nil_string_path = File.join(dir, "include_nil_string_spec.rb")
      File.write(include_nil_string_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil and one string" do
            expect(Tags.for(1)).to include(nil, "ok")
          end
        end
      SPEC
      include_nil_string_extract = run_cli("extract", "--spec", include_nil_string_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_nil_string_extract["expectations"].first["execution_status"]
      include_nil_string = run_cli("generalize")
      assert_equal "candidates_generated", include_nil_string["status"]
      refute_equal "missing_example", include_nil_string["status"]
      assert_equal "include_literal_nil_string", include_nil_string["domain"]
      refute_equal "include_nil_literal", include_nil_string["domain"]
      refute_equal "include_literal_int_string", include_nil_string["domain"]
      refute_equal "include_literal_false_string", include_nil_string["domain"]
      assert_equal [nil], include_nil_string["training_examples_checked"].map { |row| row["literal"] }
      assert_equal ["ok"], include_nil_string["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [[nil, "ok", 1]], include_nil_string["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[nil, "ok", 1]], include_nil_string["training_examples_checked"].map { |row| row["output"] }
      assert_equal false, include_nil_string["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, :ok, 1]; end")
      include_true_symbol_path = File.join(dir, "include_true_symbol_spec.rb")
      File.write(include_true_symbol_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true literal and one symbol" do
            expect(Tags.for(1)).to include(true, :ok)
          end
        end
      SPEC
      include_true_symbol_extract = run_cli("extract", "--spec", include_true_symbol_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_true_symbol_extract["expectations"].first["execution_status"]
      include_true_symbol = run_cli("generalize")
      assert_equal "candidates_generated", include_true_symbol["status"]
      refute_equal "missing_example", include_true_symbol["status"]
      assert_equal "include_literal_true_symbol", include_true_symbol["domain"]
      refute_equal "include_literal_true", include_true_symbol["domain"]
      refute_equal "include_literal_int_symbol", include_true_symbol["domain"]
      refute_equal "include_literal_true_string", include_true_symbol["domain"]
      assert_equal [true], include_true_symbol["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [tagged_ok], include_true_symbol["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [[true, tagged_ok, 1]], include_true_symbol["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[true, tagged_ok, 1]], include_true_symbol["training_examples_checked"].map { |row| row["output"] }
      assert_equal false, include_true_symbol["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, :ok, 1]; end")
      include_false_symbol_path = File.join(dir, "include_false_symbol_spec.rb")
      File.write(include_false_symbol_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false literal and one symbol" do
            expect(Tags.for(1)).to include(false, :ok)
          end
        end
      SPEC
      include_false_symbol_extract = run_cli("extract", "--spec", include_false_symbol_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_false_symbol_extract["expectations"].first["execution_status"]
      include_false_symbol = run_cli("generalize")
      assert_equal "candidates_generated", include_false_symbol["status"]
      refute_equal "missing_example", include_false_symbol["status"]
      assert_equal "include_literal_false_symbol", include_false_symbol["domain"]
      refute_equal "include_literal_false", include_false_symbol["domain"]
      refute_equal "include_literal_int_symbol", include_false_symbol["domain"]
      refute_equal "include_literal_false_string", include_false_symbol["domain"]
      refute_equal "include_literal_true_symbol", include_false_symbol["domain"]
      assert_equal [false], include_false_symbol["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [tagged_ok], include_false_symbol["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [[false, tagged_ok, 1]], include_false_symbol["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[false, tagged_ok, 1]], include_false_symbol["training_examples_checked"].map { |row| row["output"] }
      assert_equal false, include_false_symbol["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, :ok, 1]; end")
      include_nil_symbol_path = File.join(dir, "include_nil_symbol_spec.rb")
      File.write(include_nil_symbol_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the nil literal and one symbol" do
            expect(Tags.for(1)).to include(nil, :ok)
          end
        end
      SPEC
      include_nil_symbol_extract = run_cli("extract", "--spec", include_nil_symbol_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_nil_symbol_extract["expectations"].first["execution_status"]
      include_nil_symbol = run_cli("generalize")
      assert_equal "candidates_generated", include_nil_symbol["status"]
      refute_equal "missing_example", include_nil_symbol["status"]
      assert_equal "include_literal_nil_symbol", include_nil_symbol["domain"]
      refute_equal "include_nil_literal", include_nil_symbol["domain"]
      refute_equal "include_literal_int_symbol", include_nil_symbol["domain"]
      refute_equal "include_literal_nil_string", include_nil_symbol["domain"]
      refute_equal "include_literal_false_symbol", include_nil_symbol["domain"]
      assert_equal [nil], include_nil_symbol["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [tagged_ok], include_nil_symbol["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [[nil, tagged_ok, 1]], include_nil_symbol["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[nil, tagged_ok, 1]], include_nil_symbol["training_examples_checked"].map { |row| row["output"] }
      assert_equal false, include_nil_symbol["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [\"tag\", \"other\", 1]; end")
      split_include_strings_path = File.join(dir, "split_include_strings_spec.rb")
      File.write(split_include_strings_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes tag" do
            expect(Tags.for(1)).to include("tag")
          end
          it "includes other" do
            expect(Tags.for(1)).to include("other")
          end
        end
      SPEC
      split_include_strings_extract = run_cli("extract", "--spec", split_include_strings_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_include_strings_extract.fetch("expectations").size
      split_include_strings = run_cli("generalize")
      assert_equal "candidates_generated", split_include_strings["status"]
      refute_equal "contradictory_expectations", split_include_strings["status"]
      assert_equal "include_literal_strings", split_include_strings["domain"]
      refute_equal "include_literal_string", split_include_strings["domain"]
      assert_equal [["tag", "other"]], split_include_strings["training_examples_checked"].map { |row| row["needles"] }.uniq
      refute_equal [["tag", "other", 1]], split_include_strings["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_include_strings["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [:ok, :ng, 1]; end")
      split_include_symbols_path = File.join(dir, "split_include_symbols_spec.rb")
      File.write(split_include_symbols_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes ok" do
            expect(Tags.for(1)).to include(:ok)
          end
          it "includes ng" do
            expect(Tags.for(1)).to include(:ng)
          end
        end
      SPEC
      split_include_symbols_extract = run_cli("extract", "--spec", split_include_symbols_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_include_symbols_extract.fetch("expectations").size
      split_include_symbols = run_cli("generalize")
      assert_equal "candidates_generated", split_include_symbols["status"]
      refute_equal "contradictory_expectations", split_include_symbols["status"]
      assert_equal "include_literal_symbols", split_include_symbols["domain"]
      refute_equal "include_literal_symbol", split_include_symbols["domain"]
      assert_equal [[tagged_ok, { "type" => "symbol", "name" => "ng" }]], split_include_symbols["training_examples_checked"].map { |row| row["needles"] }.uniq
      refute_equal [[tagged_ok, { "type" => "symbol", "name" => "ng" }, 1]], split_include_symbols["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_include_symbols["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, \"ok\", 2]; end")
      split_int_string_path = File.join(dir, "split_int_string_spec.rb")
      File.write(split_int_string_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1" do
            expect(Tags.for(1)).to include(1)
          end
          it "includes ok" do
            expect(Tags.for(1)).to include("ok")
          end
        end
      SPEC
      split_int_string_extract = run_cli("extract", "--spec", split_int_string_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_int_string_extract.fetch("expectations").size
      split_int_string = run_cli("generalize")
      assert_equal "candidates_generated", split_int_string["status"]
      refute_equal "include_literal_string", split_int_string["domain"]
      refute_equal "lookup", split_int_string["domain"]
      assert_equal "include_literal_int_string", split_int_string["domain"]
      assert_equal [1], split_int_string["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_int_string["training_examples_checked"].map { |row| row["needle"] }.uniq
      refute_equal [[1, "ok", 2]], split_int_string["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_int_string["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, :ok, 2]; end")
      split_int_symbol_path = File.join(dir, "split_int_symbol_spec.rb")
      File.write(split_int_symbol_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1" do
            expect(Tags.for(1)).to include(1)
          end
          it "includes :ok" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      split_int_symbol_extract = run_cli("extract", "--spec", split_int_symbol_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_int_symbol_extract.fetch("expectations").size
      split_int_symbol = run_cli("generalize")
      assert_equal "candidates_generated", split_int_symbol["status"]
      refute_equal "include_literal_symbol", split_int_symbol["domain"]
      refute_equal "lookup", split_int_symbol["domain"]
      assert_equal "include_literal_int_symbol", split_int_symbol["domain"]
      assert_equal [1], split_int_symbol["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_int_symbol["training_examples_checked"].map { |row| row["needle"] }.uniq
      refute_equal [[1, tagged_ok, 2]], split_int_symbol["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_int_symbol["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [\"ok\", :ok, 1]; end")
      split_str_symbol_path = File.join(dir, "split_str_symbol_spec.rb")
      File.write(split_str_symbol_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes ok" do
            expect(Tags.for(1)).to include("ok")
          end
          it "includes :ok" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      split_str_symbol_extract = run_cli("extract", "--spec", split_str_symbol_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_str_symbol_extract.fetch("expectations").size
      split_str_symbol = run_cli("generalize")
      assert_equal "candidates_generated", split_str_symbol["status"]
      refute_equal "include_literal_string", split_str_symbol["domain"]
      refute_equal "include_literal_symbol", split_str_symbol["domain"]
      refute_equal "lookup", split_str_symbol["domain"]
      assert_equal "include_literal_str_symbol", split_str_symbol["domain"]
      assert_equal ["ok"], split_str_symbol["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_str_symbol["training_examples_checked"].map { |row| row["needle"] }.uniq
      refute_equal [["ok", tagged_ok, 1]], split_str_symbol["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_str_symbol["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, \"ok\", 1]; end")
      split_true_string_path = File.join(dir, "split_true_string_spec.rb")
      File.write(split_true_string_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes true" do
            expect(Tags.for(1)).to include(true)
          end
          it "includes ok" do
            expect(Tags.for(1)).to include("ok")
          end
        end
      SPEC
      split_true_string_extract = run_cli("extract", "--spec", split_true_string_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_true_string_extract.fetch("expectations").size
      split_true_string = run_cli("generalize")
      assert_equal "candidates_generated", split_true_string["status"]
      refute_equal "lookup", split_true_string["domain"]
      refute_equal "include_literal_string", split_true_string["domain"]
      refute_equal "include_literal_true", split_true_string["domain"]
      assert_equal "include_literal_true_string", split_true_string["domain"]
      assert_equal [true], split_true_string["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_true_string["training_examples_checked"].map { |row| row["needle"] }.uniq
      refute_equal [[true, "ok", 1]], split_true_string["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_true_string["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, \"ok\", 1]; end")
      split_false_string_path = File.join(dir, "split_false_string_spec.rb")
      File.write(split_false_string_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes false" do
            expect(Tags.for(1)).to include(false)
          end
          it "includes ok" do
            expect(Tags.for(1)).to include("ok")
          end
        end
      SPEC
      split_false_string_extract = run_cli("extract", "--spec", split_false_string_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_false_string_extract.fetch("expectations").size
      split_false_string = run_cli("generalize")
      assert_equal "candidates_generated", split_false_string["status"]
      refute_equal "lookup", split_false_string["domain"]
      refute_equal "include_literal_string", split_false_string["domain"]
      refute_equal "include_literal_false", split_false_string["domain"]
      assert_equal "include_literal_false_string", split_false_string["domain"]
      assert_equal [false], split_false_string["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_false_string["training_examples_checked"].map { |row| row["needle"] }.uniq
      refute_equal [[false, "ok", 1]], split_false_string["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_false_string["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, \"ok\", 1]; end")
      split_nil_string_path = File.join(dir, "split_nil_string_spec.rb")
      File.write(split_nil_string_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil" do
            expect(Tags.for(1)).to include(nil)
          end
          it "includes ok" do
            expect(Tags.for(1)).to include("ok")
          end
        end
      SPEC
      split_nil_string_extract = run_cli("extract", "--spec", split_nil_string_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_nil_string_extract.fetch("expectations").size
      split_nil_string = run_cli("generalize")
      assert_equal "candidates_generated", split_nil_string["status"]
      refute_equal "lookup", split_nil_string["domain"]
      refute_equal "include_literal_string", split_nil_string["domain"]
      refute_equal "include_nil_literal", split_nil_string["domain"]
      assert_equal "include_literal_nil_string", split_nil_string["domain"]
      assert_equal [nil], split_nil_string["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_nil_string["training_examples_checked"].map { |row| row["needle"] }.uniq
      refute_equal [[nil, "ok", 1]], split_nil_string["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_nil_string["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, :ok, 1]; end")
      split_true_symbol_path = File.join(dir, "split_true_symbol_spec.rb")
      File.write(split_true_symbol_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes true" do
            expect(Tags.for(1)).to include(true)
          end
          it "includes :ok" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      split_true_symbol_extract = run_cli("extract", "--spec", split_true_symbol_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_true_symbol_extract.fetch("expectations").size
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      split_true_symbol = run_cli("generalize")
      assert_equal "candidates_generated", split_true_symbol["status"]
      refute_equal "lookup", split_true_symbol["domain"]
      refute_equal "include_literal_symbol", split_true_symbol["domain"]
      refute_equal "include_literal_true", split_true_symbol["domain"]
      assert_equal "include_literal_true_symbol", split_true_symbol["domain"]
      assert_equal [true], split_true_symbol["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_true_symbol["training_examples_checked"].map { |row| row["needle"] }.uniq
      refute_equal [[true, tagged_ok, 1]], split_true_symbol["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_true_symbol["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [false, :ok, 1]; end")
      split_false_symbol_path = File.join(dir, "split_false_symbol_spec.rb")
      File.write(split_false_symbol_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes false" do
            expect(Tags.for(1)).to include(false)
          end
          it "includes :ok" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      split_false_symbol_extract = run_cli("extract", "--spec", split_false_symbol_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_false_symbol_extract.fetch("expectations").size
      split_false_symbol = run_cli("generalize")
      assert_equal "candidates_generated", split_false_symbol["status"]
      refute_equal "lookup", split_false_symbol["domain"]
      refute_equal "include_literal_symbol", split_false_symbol["domain"]
      refute_equal "include_literal_false", split_false_symbol["domain"]
      assert_equal "include_literal_false_symbol", split_false_symbol["domain"]
      assert_equal [false], split_false_symbol["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_false_symbol["training_examples_checked"].map { |row| row["needle"] }.uniq
      refute_equal [[false, tagged_ok, 1]], split_false_symbol["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_false_symbol["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, :ok, 1]; end")
      split_nil_symbol_path = File.join(dir, "split_nil_symbol_spec.rb")
      File.write(split_nil_symbol_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil" do
            expect(Tags.for(1)).to include(nil)
          end
          it "includes :ok" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      split_nil_symbol_extract = run_cli("extract", "--spec", split_nil_symbol_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_nil_symbol_extract.fetch("expectations").size
      split_nil_symbol = run_cli("generalize")
      assert_equal "candidates_generated", split_nil_symbol["status"]
      refute_equal "lookup", split_nil_symbol["domain"]
      refute_equal "include_literal_symbol", split_nil_symbol["domain"]
      refute_equal "include_nil_literal", split_nil_symbol["domain"]
      assert_equal "include_literal_nil_symbol", split_nil_symbol["domain"]
      assert_equal [nil], split_nil_symbol["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_nil_symbol["training_examples_checked"].map { |row| row["needle"] }.uniq
      refute_equal [[nil, tagged_ok, 1]], split_nil_symbol["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_nil_symbol["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, false, 1]; end")
      split_nil_false_path = File.join(dir, "split_nil_false_spec.rb")
      File.write(split_nil_false_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil" do
            expect(Tags.for(1)).to include(nil)
          end
          it "includes false" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      split_nil_false_extract = run_cli("extract", "--spec", split_nil_false_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_nil_false_extract.fetch("expectations").size
      split_nil_false = run_cli("generalize")
      assert_equal "candidates_generated", split_nil_false["status"]
      refute_equal "lookup", split_nil_false["domain"]
      refute_equal "include_nil_literal", split_nil_false["domain"]
      refute_equal "include_literal_false", split_nil_false["domain"]
      refute_equal "include_false_nil", split_nil_false["domain"]
      assert_equal "include_false_nil_literals", split_nil_false["domain"]
      assert_equal ["false_nil_literals"], split_nil_false["training_examples_checked"].map { |row| row["parity"] }.uniq
      refute_equal [[nil, false, 1]], split_nil_false["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_nil_false["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [true, false, 1]; end")
      split_true_false_path = File.join(dir, "split_true_false_spec.rb")
      File.write(split_true_false_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes true" do
            expect(Tags.for(1)).to include(true)
          end
          it "includes false" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      split_true_false_extract = run_cli("extract", "--spec", split_true_false_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_true_false_extract.fetch("expectations").size
      split_true_false = run_cli("generalize")
      assert_equal "candidates_generated", split_true_false["status"]
      refute_equal "lookup", split_true_false["domain"]
      refute_equal "include_literal_true", split_true_false["domain"]
      refute_equal "include_literal_false", split_true_false["domain"]
      refute_equal "include_true_falsey", split_true_false["domain"]
      assert_equal "include_true_false", split_true_false["domain"]
      assert_equal ["true_false"], split_true_false["training_examples_checked"].map { |row| row["parity"] }.uniq
      refute_equal [[true, false, 1]], split_true_false["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_true_false["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, true, 1]; end")
      split_nil_true_path = File.join(dir, "split_nil_true_spec.rb")
      File.write(split_nil_true_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil" do
            expect(Tags.for(1)).to include(nil)
          end
          it "includes true" do
            expect(Tags.for(1)).to include(true)
          end
        end
      SPEC
      split_nil_true_extract = run_cli("extract", "--spec", split_nil_true_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_nil_true_extract.fetch("expectations").size
      split_nil_true = run_cli("generalize")
      assert_equal "candidates_generated", split_nil_true["status"]
      refute_equal "lookup", split_nil_true["domain"]
      refute_equal "include_nil_literal", split_nil_true["domain"]
      refute_equal "include_literal_true", split_nil_true["domain"]
      refute_equal "include_true_nil", split_nil_true["domain"]
      assert_equal "include_true_nil_literals", split_nil_true["domain"]
      assert_equal ["true_nil_literals"], split_nil_true["training_examples_checked"].map { |row| row["parity"] }.uniq
      refute_equal [[nil, true, 1]], split_nil_true["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_nil_true["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, 0]; end")
      split_int_true_path = File.join(dir, "split_int_true_spec.rb")
      File.write(split_int_true_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1" do
            expect(Tags.for(1)).to include(1)
          end
          it "includes true" do
            expect(Tags.for(1)).to include(true)
          end
        end
      SPEC
      split_int_true_extract = run_cli("extract", "--spec", split_int_true_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_int_true_extract.fetch("expectations").size
      split_int_true = run_cli("generalize")
      assert_equal "candidates_generated", split_int_true["status"]
      refute_equal "lookup", split_int_true["domain"]
      refute_equal "include_literal_true", split_int_true["domain"]
      refute_equal "include", split_int_true["domain"]
      assert_equal "include_literal_true_literals", split_int_true["domain"]
      assert_equal ["include_literal_true_literals"], split_int_true["training_examples_checked"].map { |row| row["parity"] }.uniq
      assert_equal [1], split_int_true["training_examples_checked"].map { |row| row["literal"] }.uniq
      refute_equal [[1, true, 0]], split_int_true["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_int_true["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false, 0]; end")
      split_int_false_path = File.join(dir, "split_int_false_spec.rb")
      File.write(split_int_false_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1" do
            expect(Tags.for(1)).to include(1)
          end
          it "includes false" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      split_int_false_extract = run_cli("extract", "--spec", split_int_false_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_int_false_extract.fetch("expectations").size
      split_int_false = run_cli("generalize")
      assert_equal "candidates_generated", split_int_false["status"]
      refute_equal "lookup", split_int_false["domain"]
      refute_equal "include_literal_false", split_int_false["domain"]
      refute_equal "include", split_int_false["domain"]
      assert_equal "include_literal_false_literals", split_int_false["domain"]
      assert_equal ["include_literal_false_literals"], split_int_false["training_examples_checked"].map { |row| row["parity"] }.uniq
      assert_equal [1], split_int_false["training_examples_checked"].map { |row| row["literal"] }.uniq
      refute_equal [[1, false, 0]], split_int_false["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_int_false["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, nil, 0]; end")
      split_int_nil_path = File.join(dir, "split_int_nil_spec.rb")
      File.write(split_int_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1" do
            expect(Tags.for(1)).to include(1)
          end
          it "includes nil" do
            expect(Tags.for(1)).to include(nil)
          end
        end
      SPEC
      split_int_nil_extract = run_cli("extract", "--spec", split_int_nil_path, "--class", "Tags", "--method", "for")
      assert_equal 2, split_int_nil_extract.fetch("expectations").size
      split_int_nil = run_cli("generalize")
      assert_equal "candidates_generated", split_int_nil["status"]
      refute_equal "lookup", split_int_nil["domain"]
      refute_equal "include_nil_literal", split_int_nil["domain"]
      refute_equal "include", split_int_nil["domain"]
      assert_equal "include_literal_nil_literals", split_int_nil["domain"]
      assert_equal ["include_literal_nil_literals"], split_int_nil["training_examples_checked"].map { |row| row["parity"] }.uniq
      assert_equal [1], split_int_nil["training_examples_checked"].map { |row| row["literal"] }.uniq
      refute_equal [[1, nil, 0]], split_int_nil["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, split_int_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int_path = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int_path, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int["status"]
      refute_equal "lookup", mixed_int["domain"]
      refute_equal "include_true_nil_literals", mixed_int["domain"]
      assert_equal "missing_example", mixed_int["status"]

      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      include_two_be_nil_path = File.join(dir, "include_two_be_nil_spec.rb")
      File.write(include_two_be_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes two nil matchers" do
            expect(Tags.for(1)).to include(be_nil, be_nil)
          end
        end
      SPEC
      include_two_be_nil_extract = run_cli("extract", "--spec", include_two_be_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_two_be_nil_extract["expectations"].first["execution_status"]
      include_two_be_nil = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_two_be_nil["status"]
      refute_equal "contain_nil_be_nil", include_two_be_nil["domain"]
      refute_equal "contain_be_nil_be_nil", include_two_be_nil["domain"]
      assert_equal "missing_example", include_two_be_nil["status"]
      assert_equal false, include_two_be_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      two_be_nil_path = File.join(dir, "contain_exactly_two_be_nil_spec.rb")
      File.write(two_be_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two nil matchers" do
            expect(Tags.for(1)).to contain_exactly(be_nil, be_nil)
          end
        end
      SPEC
      assert_equal true, [nil, nil].size == 2 && [nil, nil].all?(&:nil?)
      refute [nil, 1].all?(&:nil?)
      refute false.nil?
      two_be_nil_extract = run_cli("extract", "--spec", two_be_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_be_nil_extract["expectations"].first["execution_status"]
      two_be_nil = run_cli("generalize")
      assert_equal "candidates_generated", two_be_nil["status"]
      refute_equal "missing_example", two_be_nil["status"]
      assert_equal "contain_be_nil_be_nil", two_be_nil["domain"]
      refute_equal "contain_nil_be_nil", two_be_nil["domain"]
      refute_equal "collection", two_be_nil["domain"]
      assert_equal ["contain_be_nil_be_nil"], two_be_nil["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[nil, nil]], two_be_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 1, two_be_nil.fetch("candidates").size
      assert_equal [[nil, nil]], two_be_nil.dig("candidates", 0, "outputs")
      two_be_nil_query = run_cli("ask", "--input", "[1]")
      assert_equal "underspecified", two_be_nil_query["status"]
      assert_equal true, two_be_nil_query["common_candidate_conclusion"]
      assert_equal [nil, nil], two_be_nil_query["answer"]
      refute_equal true, two_be_nil["normative_approved"]
      two_be_nil_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [nil, nil], two_be_nil_observed["answer"]
      two_be_nil_witness = run_cli("distinguish")
      assert_equal "no_candidates_to_distinguish", two_be_nil_witness["status"]
      refute_equal "distinguishing_input_found", two_be_nil_witness["status"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      two_be_nil_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", two_be_nil_replay["status"], two_be_nil_replay.inspect
      assert_equal "verified_on_probes", two_be_nil_replay["translation"]
      assert_operator two_be_nil_replay["checked_output_probes"], :>=, 4
      assert_equal false, two_be_nil_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      two_be_nil_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", two_be_nil_bad["status"], two_be_nil_bad.inspect
      assert_equal [nil, 1], two_be_nil_bad.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [nil, 1.0]; end")
      two_be_nil_float_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", two_be_nil_float_replay["status"], two_be_nil_float_replay.inspect
      refute_equal "counterexample", two_be_nil_float_replay["status"]
      refute_equal "matched_on_probes", two_be_nil_float_replay["status"]
      assert_equal false, two_be_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")
      match_array_two_be_nil_path = File.join(dir, "match_array_two_be_nil_spec.rb")
      File.write(match_array_two_be_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches two nil matchers" do
            expect(Tags.for(1)).to match_array([be_nil, be_nil])
          end
        end
      SPEC
      match_array_two_be_nil_extract = run_cli("extract", "--spec", match_array_two_be_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_two_be_nil_extract["expectations"].first["execution_status"]
      match_array_two_be_nil = run_cli("generalize")
      assert_equal "candidates_generated", match_array_two_be_nil["status"]
      assert_equal "contain_be_nil_be_nil", match_array_two_be_nil["domain"]
      refute_equal "contain_nil_be_nil", match_array_two_be_nil["domain"]
      assert_equal [[nil, nil]], match_array_two_be_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_two_be_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      two_be_nil_not_path = File.join(dir, "not_contain_exactly_two_be_nil_spec.rb")
      File.write(two_be_nil_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects two nil matchers" do
            expect(Tags.for(1)).not_to contain_exactly(be_nil, be_nil)
          end
        end
      SPEC
      two_be_nil_not_extract = run_cli("extract", "--spec", two_be_nil_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_be_nil_not_extract["expectations"].first["execution_status"]
      two_be_nil_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", two_be_nil_not["status"]
      refute_equal "contain_be_nil_be_nil", two_be_nil_not["domain"]
      assert_equal "missing_example", two_be_nil_not["status"]
      assert_equal false, two_be_nil_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, nil]; end")

      two_nil_literals_path = File.join(dir, "contain_exactly_two_nil_literals_spec.rb")
      File.write(two_nil_literals_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two nil literals" do
            expect(Tags.for(1)).to contain_exactly(nil, nil)
          end
        end
      SPEC
      two_nil_literals_extract = run_cli("extract", "--spec", two_nil_literals_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_nil_literals_extract["expectations"].first["execution_status"]
      two_nil_literals = run_cli("generalize")
      assert_equal "candidates_generated", two_nil_literals["status"]
      assert_equal "collection", two_nil_literals["domain"]
      refute_equal "contain_nil_be_nil", two_nil_literals["domain"]
      refute_equal "contain_be_nil_be_nil", two_nil_literals["domain"]
      assert_equal false, two_nil_literals["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      two_be_nil_failed_path = File.join(dir, "contain_exactly_two_be_nil_failed_spec.rb")
      File.write(two_be_nil_failed_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "fails when the second member is not nil" do
            expect(Tags.for(1)).to contain_exactly(be_nil, be_nil)
          end
        end
      SPEC
      two_be_nil_failed_extract = run_cli("extract", "--spec", two_be_nil_failed_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", two_be_nil_failed_extract["expectations"].first["execution_status"]
      two_be_nil_failed = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", two_be_nil_failed["status"]
      refute_equal "contain_be_nil_be_nil", two_be_nil_failed["domain"]
      assert_equal false, two_be_nil_failed["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      nil_be_nil_failed_path = File.join(dir, "contain_exactly_nil_be_nil_failed_spec.rb")
      File.write(nil_be_nil_failed_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "fails when the second member is not nil" do
            expect(Tags.for(1)).to contain_exactly(nil, be_nil)
          end
        end
      SPEC
      nil_be_nil_failed_extract = run_cli("extract", "--spec", nil_be_nil_failed_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", nil_be_nil_failed_extract["expectations"].first["execution_status"]
      nil_be_nil_failed = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", nil_be_nil_failed["status"]
      assert_equal false, nil_be_nil_failed["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      two_zero_path = File.join(dir, "contain_exactly_two_zeros_spec.rb")
      File.write(two_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two zero matchers" do
            expect(Tags.for(1)).to contain_exactly(be_zero, be_zero)
          end
        end
      SPEC
      assert_equal true, [0, 0].size == 2 && [0, 0].all?(&:zero?)
      assert_equal [0, 0], [0, 0].reverse
      refute [0, 1].all?(&:zero?)
      two_zero_extract = run_cli("extract", "--spec", two_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_zero_extract["expectations"].first["execution_status"]
      two_zero = run_cli("generalize")
      assert_equal "candidates_generated", two_zero["status"]
      refute_equal "missing_example", two_zero["status"]
      assert_equal "contain_zero_zero", two_zero["domain"]
      refute_equal "contain_even_even", two_zero["domain"]
      refute_equal "contain_negative_negative", two_zero["domain"]
      refute_equal "collection", two_zero["domain"]
      assert_equal ["contain_zero_zero"], two_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[0, 0]], two_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[0, 0]], two_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal 1, two_zero.fetch("candidates").size
      assert_equal [[0, 0]], two_zero.dig("candidates", 0, "outputs")
      two_zero_query = run_cli("ask", "--input", "[1]")
      assert_equal "underspecified", two_zero_query["status"]
      assert_equal true, two_zero_query["common_candidate_conclusion"]
      assert_equal [0, 0], two_zero_query["answer"]
      refute_equal true, two_zero["normative_approved"]
      two_zero_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [0, 0], two_zero_observed["answer"]
      two_zero_witness = run_cli("distinguish")
      assert_equal "no_candidates_to_distinguish", two_zero_witness["status"]
      refute_equal "distinguishing_input_found", two_zero_witness["status"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      two_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", two_zero_replay["status"], two_zero_replay.inspect
      assert_equal false, two_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      two_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", two_zero_bad["status"], two_zero_bad.inspect
      assert_equal [0, 1], two_zero_bad.dig("counterexample", "observed")
      assert_equal false, two_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      nonzero_two_zero_path = File.join(dir, "nonzero_contain_exactly_two_zeros_spec.rb")
      File.write(nonzero_two_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims two zero matchers" do
            expect(Tags.for(1)).to contain_exactly(be_zero, be_zero)
          end
        end
      SPEC
      nonzero_two_zero_extract = run_cli("extract", "--spec", nonzero_two_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", nonzero_two_zero_extract["expectations"].first["execution_status"]
      nonzero_two_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", nonzero_two_zero["status"]
      assert_equal "missing_example", nonzero_two_zero["status"]
      assert_equal false, nonzero_two_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 0, 0]; end")
      extra_two_zero_path = File.join(dir, "extra_contain_exactly_two_zeros_spec.rb")
      File.write(extra_two_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims two zero matchers with an extra member" do
            expect(Tags.for(1)).to contain_exactly(be_zero, be_zero)
          end
        end
      SPEC
      refute_equal 2, [0, 0, 0].size
      extra_two_zero_extract = run_cli("extract", "--spec", extra_two_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", extra_two_zero_extract["expectations"].first["execution_status"]
      extra_two_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", extra_two_zero["status"]
      assert_equal "missing_example", extra_two_zero["status"]
      assert_equal false, extra_two_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      mixed_zero_lit_path = File.join(dir, "contain_exactly_mixed_zero_literal_spec.rb")
      File.write(mixed_zero_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a zero matcher" do
            expect(Tags.for(1)).to contain_exactly(0, be_zero)
          end
        end
      SPEC
      assert_equal true, [0, 0].include?(0) && [0, 0].any?(&:zero?)
      mixed_zero_lit_extract = run_cli("extract", "--spec", mixed_zero_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_zero_lit_extract["expectations"].first["execution_status"]
      mixed_zero_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_zero_lit["status"]
      refute_equal "missing_example", mixed_zero_lit["status"]
      assert_equal "contain_literal_zero", mixed_zero_lit["domain"]
      refute_equal "contain_zero_zero", mixed_zero_lit["domain"]
      refute_equal "collection", mixed_zero_lit["domain"]
      assert_equal ["contain_literal_zero"], mixed_zero_lit["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [0], mixed_zero_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[0, 0]], mixed_zero_lit["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 1, mixed_zero_lit.fetch("candidates").size
      assert_equal [[0, 0]], mixed_zero_lit.dig("candidates", 0, "outputs")
      mixed_zero_lit_query = run_cli("ask", "--input", "[1]")
      assert_equal "underspecified", mixed_zero_lit_query["status"]
      assert_equal [0, 0], mixed_zero_lit_query["answer"]
      refute_equal true, mixed_zero_lit["normative_approved"]
      mixed_zero_lit_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [0, 0], mixed_zero_lit_observed["answer"]
      mixed_zero_lit_witness = run_cli("distinguish")
      assert_equal "no_candidates_to_distinguish", mixed_zero_lit_witness["status"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_zero_lit_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_zero_lit_replay["status"], mixed_zero_lit_replay.inspect
      assert_equal false, mixed_zero_lit_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      mixed_zero_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_zero_lit_bad["status"], mixed_zero_lit_bad.inspect
      assert_equal [0, 1], mixed_zero_lit_bad.dig("counterexample", "observed")
      assert_equal false, mixed_zero_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      pos_zero_path = File.join(dir, "contain_exactly_pos_zero_spec.rb")
      File.write(pos_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one positive and one zero matcher" do
            expect(Tags.for(1)).to contain_exactly(be_positive, be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 0].size == 2 && [1, 0].any?(&:positive?) && [1, 0].any?(&:zero?)
      refute [0, 0].any?(&:positive?)
      refute [1, 2].any?(&:zero?)
      pos_zero_extract = run_cli("extract", "--spec", pos_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", pos_zero_extract["expectations"].first["execution_status"]
      pos_zero = run_cli("generalize")
      assert_equal "candidates_generated", pos_zero["status"]
      refute_equal "missing_example", pos_zero["status"]
      assert_equal "contain_positive_zero", pos_zero["domain"]
      refute_equal "contain_zero_zero", pos_zero["domain"]
      refute_equal "contain_positive_positive", pos_zero["domain"]
      refute_equal "collection", pos_zero["domain"]
      assert_equal ["contain_positive_zero"], pos_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 0]], pos_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 0]], pos_zero["training_examples_checked"].map { |row| row["parity"] }
      pos_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil pos_zero_query["answer"]
      refute_equal [1, 0], pos_zero_query["answer"]
      pos_zero_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 0], pos_zero_observed["answer"]
      pos_zero_witness = run_cli("distinguish")
      assert_equal [1], pos_zero_witness["distinguishing_input"]
      refute_equal pos_zero_witness["output_a"], pos_zero_witness["output_b"]
      assert_equal 2, pos_zero_witness["output_a"].size
      assert_equal 2, pos_zero_witness["output_b"].size
      assert pos_zero_witness["output_a"].any?(&:positive?)
      assert pos_zero_witness["output_a"].any?(&:zero?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      pos_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", pos_zero_replay["status"], pos_zero_replay.inspect
      assert_equal false, pos_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      pos_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", pos_zero_bad["status"], pos_zero_bad.inspect
      assert_equal [1, 2], pos_zero_bad.dig("counterexample", "observed")
      assert_equal false, pos_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      pos_zero_rev_path = File.join(dir, "contain_exactly_pos_zero_reversed_spec.rb")
      File.write(pos_zero_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one zero and one positive matcher" do
            expect(Tags.for(1)).to contain_exactly(be_zero, be_positive)
          end
        end
      SPEC
      assert_equal true, [0, 1].any?(&:zero?) && [0, 1].any?(&:positive?)
      pos_zero_rev_extract = run_cli("extract", "--spec", pos_zero_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", pos_zero_rev_extract["expectations"].first["execution_status"]
      pos_zero_rev = run_cli("generalize")
      assert_equal "candidates_generated", pos_zero_rev["status"]
      assert_equal "contain_positive_zero", pos_zero_rev["domain"]
      assert_equal [[0, 1]], pos_zero_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, pos_zero_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      zero_pos_zero_path = File.join(dir, "zero_contain_exactly_pos_zero_spec.rb")
      File.write(zero_pos_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims one positive and one zero matcher" do
            expect(Tags.for(1)).to contain_exactly(be_positive, be_zero)
          end
        end
      SPEC
      refute [0, 0].any?(&:positive?)
      zero_pos_zero_extract = run_cli("extract", "--spec", zero_pos_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_pos_zero_extract["expectations"].first["execution_status"]
      zero_pos_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_pos_zero["status"]
      assert_equal "missing_example", zero_pos_zero["status"]
      assert_equal false, zero_pos_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0, 2]; end")
      extra_pos_zero_path = File.join(dir, "extra_contain_exactly_pos_zero_spec.rb")
      File.write(extra_pos_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims one positive and one zero matcher with an extra member" do
            expect(Tags.for(1)).to contain_exactly(be_positive, be_zero)
          end
        end
      SPEC
      refute_equal 2, [1, 0, 2].size
      extra_pos_zero_extract = run_cli("extract", "--spec", extra_pos_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", extra_pos_zero_extract["expectations"].first["execution_status"]
      extra_pos_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", extra_pos_zero["status"]
      assert_equal "missing_example", extra_pos_zero["status"]
      assert_equal false, extra_pos_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      mixed_pos_zero_lit_path = File.join(dir, "contain_exactly_mixed_positive_zero_literal_spec.rb")
      File.write(mixed_pos_zero_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a zero matcher" do
            expect(Tags.for(1)).to contain_exactly(1, be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 0].include?(1) && [1, 0].any?(&:zero?)
      mixed_pos_zero_lit_extract = run_cli("extract", "--spec", mixed_pos_zero_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_pos_zero_lit_extract["expectations"].first["execution_status"]
      mixed_pos_zero_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_pos_zero_lit["status"]
      refute_equal "missing_example", mixed_pos_zero_lit["status"]
      assert_equal "contain_literal_zero", mixed_pos_zero_lit["domain"]
      refute_equal "contain_positive_zero", mixed_pos_zero_lit["domain"]
      refute_equal "collection", mixed_pos_zero_lit["domain"]
      assert_equal ["contain_literal_zero"], mixed_pos_zero_lit["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], mixed_pos_zero_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, 0]], mixed_pos_zero_lit["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 0]], mixed_pos_zero_lit["training_examples_checked"].map { |row| row["parity"] }
      mixed_pos_zero_lit_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_pos_zero_lit_query["answer"]
      refute_equal [1, 0], mixed_pos_zero_lit_query["answer"]
      mixed_pos_zero_lit_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 0], mixed_pos_zero_lit_observed["answer"]
      mixed_pos_zero_lit_witness = run_cli("distinguish")
      assert_equal [1], mixed_pos_zero_lit_witness["distinguishing_input"]
      refute_equal mixed_pos_zero_lit_witness["output_a"], mixed_pos_zero_lit_witness["output_b"]
      assert_equal 2, mixed_pos_zero_lit_witness["output_a"].size
      assert_equal 2, mixed_pos_zero_lit_witness["output_b"].size
      assert mixed_pos_zero_lit_witness["output_a"].include?(1)
      assert mixed_pos_zero_lit_witness["output_b"].include?(1)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_pos_zero_lit_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_pos_zero_lit_replay["status"], mixed_pos_zero_lit_replay.inspect
      assert_equal false, mixed_pos_zero_lit_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      mixed_pos_zero_lit_other = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_pos_zero_lit_other["status"], mixed_pos_zero_lit_other.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      mixed_pos_zero_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_pos_zero_lit_bad["status"], mixed_pos_zero_lit_bad.inspect
      assert_equal [1, 3], mixed_pos_zero_lit_bad.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [1, 0.0]; end")
      mixed_pos_zero_lit_float = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", mixed_pos_zero_lit_float["status"], mixed_pos_zero_lit_float.inspect
      refute_equal "counterexample", mixed_pos_zero_lit_float["status"]
      refute_equal "matched_on_probes", mixed_pos_zero_lit_float["status"]
      assert_equal false, mixed_pos_zero_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0.0]; end")
      mixed_pos_zero_float_path = File.join(dir, "contain_exactly_mixed_positive_zero_float_spec.rb")
      File.write(mixed_pos_zero_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a zero matcher with a float zero" do
            expect(Tags.for(1)).to contain_exactly(1, be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 0.0].include?(1) && [1, 0.0].any?(&:zero?)
      mixed_pos_zero_float_extract = run_cli("extract", "--spec", mixed_pos_zero_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_pos_zero_float_extract["expectations"].first["execution_status"]
      assert_equal [1, 0.0], mixed_pos_zero_float_extract["expectations"].first["observed_value"]
      mixed_pos_zero_float = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_pos_zero_float["status"]
      assert_equal "missing_example", mixed_pos_zero_float["status"]
      assert_equal false, mixed_pos_zero_float["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      mixed_pos_zero_not_path = File.join(dir, "not_contain_exactly_mixed_positive_zero_literal_spec.rb")
      File.write(mixed_pos_zero_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and a zero matcher" do
            expect(Tags.for(1)).not_to contain_exactly(1, be_zero)
          end
        end
      SPEC
      assert_equal false, [1, 3].include?(1) && [1, 3].any?(&:zero?)
      mixed_pos_zero_not_extract = run_cli("extract", "--spec", mixed_pos_zero_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_pos_zero_not_extract["expectations"].first["execution_status"]
      mixed_pos_zero_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_pos_zero_not["status"]
      assert_equal "missing_example", mixed_pos_zero_not["status"]
      assert_equal false, mixed_pos_zero_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, 0]; end")
      neg_zero_path = File.join(dir, "contain_exactly_neg_zero_spec.rb")
      File.write(neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one negative and one zero matcher" do
            expect(Tags.for(1)).to contain_exactly(be_negative, be_zero)
          end
        end
      SPEC
      assert_equal true, [-1, 0].size == 2 && [-1, 0].any?(&:negative?) && [-1, 0].any?(&:zero?)
      refute [0, 0].any?(&:negative?)
      refute [-1, -2].any?(&:zero?)
      neg_zero_extract = run_cli("extract", "--spec", neg_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", neg_zero_extract["expectations"].first["execution_status"]
      neg_zero = run_cli("generalize")
      assert_equal "candidates_generated", neg_zero["status"]
      refute_equal "missing_example", neg_zero["status"]
      assert_equal "contain_negative_zero", neg_zero["domain"]
      refute_equal "contain_positive_zero", neg_zero["domain"]
      refute_equal "contain_zero_zero", neg_zero["domain"]
      refute_equal "collection", neg_zero["domain"]
      assert_equal ["contain_negative_zero"], neg_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-1, 0]], neg_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[-1, 0]], neg_zero["training_examples_checked"].map { |row| row["parity"] }
      neg_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil neg_zero_query["answer"]
      refute_equal [-1, 0], neg_zero_query["answer"]
      neg_zero_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [-1, 0], neg_zero_observed["answer"]
      neg_zero_witness = run_cli("distinguish")
      assert_equal [1], neg_zero_witness["distinguishing_input"]
      refute_equal neg_zero_witness["output_a"], neg_zero_witness["output_b"]
      assert_equal 2, neg_zero_witness["output_a"].size
      assert_equal 2, neg_zero_witness["output_b"].size
      assert neg_zero_witness["output_a"].any?(&:negative?)
      assert neg_zero_witness["output_a"].any?(&:zero?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      neg_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", neg_zero_replay["status"], neg_zero_replay.inspect
      assert_equal false, neg_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [-1, -2]; end")
      neg_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", neg_zero_bad["status"], neg_zero_bad.inspect
      assert_equal [-1, -2], neg_zero_bad.dig("counterexample", "observed")
      assert_equal false, neg_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, -1]; end")
      neg_zero_rev_path = File.join(dir, "contain_exactly_neg_zero_reversed_spec.rb")
      File.write(neg_zero_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one zero and one negative matcher" do
            expect(Tags.for(1)).to contain_exactly(be_zero, be_negative)
          end
        end
      SPEC
      assert_equal true, [0, -1].any?(&:zero?) && [0, -1].any?(&:negative?)
      neg_zero_rev_extract = run_cli("extract", "--spec", neg_zero_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", neg_zero_rev_extract["expectations"].first["execution_status"]
      neg_zero_rev = run_cli("generalize")
      assert_equal "candidates_generated", neg_zero_rev["status"]
      assert_equal "contain_negative_zero", neg_zero_rev["domain"]
      assert_equal [[0, -1]], neg_zero_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, neg_zero_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      zero_neg_zero_path = File.join(dir, "zero_contain_exactly_neg_zero_spec.rb")
      File.write(zero_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims one negative and one zero matcher" do
            expect(Tags.for(1)).to contain_exactly(be_negative, be_zero)
          end
        end
      SPEC
      refute [0, 0].any?(&:negative?)
      zero_neg_zero_extract = run_cli("extract", "--spec", zero_neg_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_neg_zero_extract["expectations"].first["execution_status"]
      zero_neg_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_neg_zero["status"]
      assert_equal "missing_example", zero_neg_zero["status"]
      assert_equal false, zero_neg_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, 0, 2]; end")
      extra_neg_zero_path = File.join(dir, "extra_contain_exactly_neg_zero_spec.rb")
      File.write(extra_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims one negative and one zero matcher with an extra member" do
            expect(Tags.for(1)).to contain_exactly(be_negative, be_zero)
          end
        end
      SPEC
      refute_equal 2, [-1, 0, 2].size
      extra_neg_zero_extract = run_cli("extract", "--spec", extra_neg_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", extra_neg_zero_extract["expectations"].first["execution_status"]
      extra_neg_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", extra_neg_zero["status"]
      assert_equal "missing_example", extra_neg_zero["status"]
      assert_equal false, extra_neg_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, 0]; end")
      mixed_neg_zero_lit_path = File.join(dir, "contain_exactly_mixed_negative_zero_literal_spec.rb")
      File.write(mixed_neg_zero_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a zero matcher" do
            expect(Tags.for(1)).to contain_exactly(-1, be_zero)
          end
        end
      SPEC
      assert_equal true, [-1, 0].include?(-1) && [-1, 0].any?(&:zero?)
      mixed_neg_zero_lit_extract = run_cli("extract", "--spec", mixed_neg_zero_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_neg_zero_lit_extract["expectations"].first["execution_status"]
      mixed_neg_zero_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_neg_zero_lit["status"]
      refute_equal "missing_example", mixed_neg_zero_lit["status"]
      assert_equal "contain_literal_zero", mixed_neg_zero_lit["domain"]
      refute_equal "contain_negative_zero", mixed_neg_zero_lit["domain"]
      refute_equal "collection", mixed_neg_zero_lit["domain"]
      assert_equal ["contain_literal_zero"], mixed_neg_zero_lit["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [-1], mixed_neg_zero_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[-1, 0]], mixed_neg_zero_lit["training_examples_checked"].map { |row| row["observed"] }
      mixed_neg_zero_lit_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_neg_zero_lit_query["answer"]
      refute_equal [-1, 0], mixed_neg_zero_lit_query["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_neg_zero_lit_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_neg_zero_lit_replay["status"], mixed_neg_zero_lit_replay.inspect
      assert_equal false, mixed_neg_zero_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 0]; end")
      even_zero_path = File.join(dir, "contain_exactly_even_zero_spec.rb")
      File.write(even_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one even and one zero matcher" do
            expect(Tags.for(1)).to contain_exactly(be_even, be_zero)
          end
        end
      SPEC
      assert_equal true, [2, 0].size == 2 && (([2, 0][0].even? && [2, 0][1].zero?) || ([2, 0][0].zero? && [2, 0][1].even?))
      refute [1, 0][0].even? && [1, 0][1].zero? || [1, 0][0].zero? && [1, 0][1].even?
      refute [2, 2].any?(&:zero?)
      even_zero_extract = run_cli("extract", "--spec", even_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", even_zero_extract["expectations"].first["execution_status"]
      even_zero = run_cli("generalize")
      assert_equal "candidates_generated", even_zero["status"]
      refute_equal "missing_example", even_zero["status"]
      assert_equal "contain_even_zero", even_zero["domain"]
      refute_equal "contain_odd_zero", even_zero["domain"]
      refute_equal "contain_even_even", even_zero["domain"]
      refute_equal "contain_zero_zero", even_zero["domain"]
      refute_equal "collection", even_zero["domain"]
      assert_equal ["contain_even_zero"], even_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[2, 0]], even_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[2, 0]], even_zero["training_examples_checked"].map { |row| row["parity"] }
      even_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil even_zero_query["answer"]
      refute_equal [2, 0], even_zero_query["answer"]
      even_zero_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [2, 0], even_zero_observed["answer"]
      even_zero_witness = run_cli("distinguish")
      assert_equal [1], even_zero_witness["distinguishing_input"]
      refute_equal even_zero_witness["output_a"], even_zero_witness["output_b"]
      assert_equal 2, even_zero_witness["output_a"].size
      assert_equal 2, even_zero_witness["output_b"].size
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      even_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", even_zero_replay["status"], even_zero_replay.inspect
      assert_equal false, even_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      even_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", even_zero_bad["status"], even_zero_bad.inspect
      assert_equal [1, 0], even_zero_bad.dig("counterexample", "observed")
      assert_equal false, even_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      even_zero_dup_path = File.join(dir, "contain_exactly_even_zero_dup_spec.rb")
      File.write(even_zero_dup_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains two zeros for even and zero matchers" do
            expect(Tags.for(1)).to contain_exactly(be_even, be_zero)
          end
        end
      SPEC
      assert_equal true, [0, 0].all?(&:even?) && [0, 0].all?(&:zero?)
      even_zero_dup_extract = run_cli("extract", "--spec", even_zero_dup_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", even_zero_dup_extract["expectations"].first["execution_status"]
      even_zero_dup = run_cli("generalize")
      assert_equal "candidates_generated", even_zero_dup["status"]
      assert_equal "contain_even_zero", even_zero_dup["domain"]
      refute_equal "contain_zero_zero", even_zero_dup["domain"]
      refute_equal "contain_even_even", even_zero_dup["domain"]
      assert_equal [[0, 0]], even_zero_dup["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, even_zero_dup["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 2]; end")
      even_zero_rev_path = File.join(dir, "contain_exactly_even_zero_reversed_spec.rb")
      File.write(even_zero_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one zero and one even matcher" do
            expect(Tags.for(1)).to contain_exactly(be_zero, be_even)
          end
        end
      SPEC
      even_zero_rev_extract = run_cli("extract", "--spec", even_zero_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", even_zero_rev_extract["expectations"].first["execution_status"]
      even_zero_rev = run_cli("generalize")
      assert_equal "candidates_generated", even_zero_rev["status"]
      assert_equal "contain_even_zero", even_zero_rev["domain"]
      assert_equal [[0, 2]], even_zero_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, even_zero_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      odd_even_zero_path = File.join(dir, "odd_contain_exactly_even_zero_spec.rb")
      File.write(odd_even_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims one even and one zero matcher" do
            expect(Tags.for(1)).to contain_exactly(be_even, be_zero)
          end
        end
      SPEC
      odd_even_zero_extract = run_cli("extract", "--spec", odd_even_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", odd_even_zero_extract["expectations"].first["execution_status"]
      odd_even_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", odd_even_zero["status"]
      assert_equal "missing_example", odd_even_zero["status"]
      assert_equal false, odd_even_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 0, 4]; end")
      extra_even_zero_path = File.join(dir, "extra_contain_exactly_even_zero_spec.rb")
      File.write(extra_even_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims one even and one zero matcher with an extra member" do
            expect(Tags.for(1)).to contain_exactly(be_even, be_zero)
          end
        end
      SPEC
      refute_equal 2, [2, 0, 4].size
      extra_even_zero_extract = run_cli("extract", "--spec", extra_even_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", extra_even_zero_extract["expectations"].first["execution_status"]
      extra_even_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", extra_even_zero["status"]
      assert_equal "missing_example", extra_even_zero["status"]
      assert_equal false, extra_even_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 0]; end")
      mixed_even_zero_lit_path = File.join(dir, "contain_exactly_mixed_even_zero_literal_spec.rb")
      File.write(mixed_even_zero_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a zero matcher" do
            expect(Tags.for(1)).to contain_exactly(2, be_zero)
          end
        end
      SPEC
      assert_equal true, [2, 0].include?(2) && [2, 0].any?(&:zero?)
      mixed_even_zero_lit_extract = run_cli("extract", "--spec", mixed_even_zero_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_even_zero_lit_extract["expectations"].first["execution_status"]
      mixed_even_zero_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_even_zero_lit["status"]
      refute_equal "missing_example", mixed_even_zero_lit["status"]
      assert_equal "contain_literal_zero", mixed_even_zero_lit["domain"]
      refute_equal "contain_even_zero", mixed_even_zero_lit["domain"]
      refute_equal "collection", mixed_even_zero_lit["domain"]
      assert_equal ["contain_literal_zero"], mixed_even_zero_lit["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [2], mixed_even_zero_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[2, 0]], mixed_even_zero_lit["training_examples_checked"].map { |row| row["observed"] }
      mixed_even_zero_lit_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_even_zero_lit_query["answer"]
      refute_equal [2, 0], mixed_even_zero_lit_query["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_even_zero_lit_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_even_zero_lit_replay["status"], mixed_even_zero_lit_replay.inspect
      assert_equal false, mixed_even_zero_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      odd_zero_path = File.join(dir, "contain_exactly_odd_zero_spec.rb")
      File.write(odd_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one odd and one zero matcher" do
            expect(Tags.for(1)).to contain_exactly(be_odd, be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 0].size == 2 && [1, 0].any?(&:odd?) && [1, 0].any?(&:zero?)
      refute [0, 0].any?(&:odd?)
      refute [1, 2].any?(&:zero?)
      odd_zero_extract = run_cli("extract", "--spec", odd_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", odd_zero_extract["expectations"].first["execution_status"]
      odd_zero = run_cli("generalize")
      assert_equal "candidates_generated", odd_zero["status"]
      refute_equal "missing_example", odd_zero["status"]
      assert_equal "contain_odd_zero", odd_zero["domain"]
      refute_equal "contain_negative_zero", odd_zero["domain"]
      refute_equal "contain_positive_zero", odd_zero["domain"]
      refute_equal "collection", odd_zero["domain"]
      assert_equal ["contain_odd_zero"], odd_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 0]], odd_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 0]], odd_zero["training_examples_checked"].map { |row| row["parity"] }
      odd_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil odd_zero_query["answer"]
      refute_equal [1, 0], odd_zero_query["answer"]
      odd_zero_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 0], odd_zero_observed["answer"]
      odd_zero_witness = run_cli("distinguish")
      assert_equal [1], odd_zero_witness["distinguishing_input"]
      refute_equal odd_zero_witness["output_a"], odd_zero_witness["output_b"]
      assert_equal 2, odd_zero_witness["output_a"].size
      assert_equal 2, odd_zero_witness["output_b"].size
      assert odd_zero_witness["output_a"].any?(&:odd?)
      assert odd_zero_witness["output_a"].any?(&:zero?)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      odd_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", odd_zero_replay["status"], odd_zero_replay.inspect
      assert_equal false, odd_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      odd_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", odd_zero_bad["status"], odd_zero_bad.inspect
      assert_equal [1, 2], odd_zero_bad.dig("counterexample", "observed")
      assert_equal false, odd_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, -1]; end")
      odd_zero_rev_path = File.join(dir, "contain_exactly_odd_zero_reversed_spec.rb")
      File.write(odd_zero_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains one zero and one odd matcher" do
            expect(Tags.for(1)).to contain_exactly(be_zero, be_odd)
          end
        end
      SPEC
      assert_equal true, [0, -1].any?(&:zero?) && [0, -1].any?(&:odd?)
      odd_zero_rev_extract = run_cli("extract", "--spec", odd_zero_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", odd_zero_rev_extract["expectations"].first["execution_status"]
      odd_zero_rev = run_cli("generalize")
      assert_equal "candidates_generated", odd_zero_rev["status"]
      assert_equal "contain_odd_zero", odd_zero_rev["domain"]
      assert_equal [[0, -1]], odd_zero_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, odd_zero_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      zero_odd_zero_path = File.join(dir, "zero_contain_exactly_odd_zero_spec.rb")
      File.write(zero_odd_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims one odd and one zero matcher" do
            expect(Tags.for(1)).to contain_exactly(be_odd, be_zero)
          end
        end
      SPEC
      refute [0, 0].any?(&:odd?)
      zero_odd_zero_extract = run_cli("extract", "--spec", zero_odd_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_odd_zero_extract["expectations"].first["execution_status"]
      zero_odd_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_odd_zero["status"]
      assert_equal "missing_example", zero_odd_zero["status"]
      assert_equal false, zero_odd_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0, 2]; end")
      extra_odd_zero_path = File.join(dir, "extra_contain_exactly_odd_zero_spec.rb")
      File.write(extra_odd_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims one odd and one zero matcher with an extra member" do
            expect(Tags.for(1)).to contain_exactly(be_odd, be_zero)
          end
        end
      SPEC
      refute_equal 2, [1, 0, 2].size
      extra_odd_zero_extract = run_cli("extract", "--spec", extra_odd_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", extra_odd_zero_extract["expectations"].first["execution_status"]
      extra_odd_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", extra_odd_zero["status"]
      assert_equal "missing_example", extra_odd_zero["status"]
      assert_equal false, extra_odd_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      mixed_odd_zero_lit_path = File.join(dir, "contain_exactly_mixed_odd_zero_literal_spec.rb")
      File.write(mixed_odd_zero_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a zero matcher" do
            expect(Tags.for(1)).to contain_exactly(1, be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 0].include?(1) && [1, 0].any?(&:zero?)
      mixed_odd_zero_lit_extract = run_cli("extract", "--spec", mixed_odd_zero_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_odd_zero_lit_extract["expectations"].first["execution_status"]
      mixed_odd_zero_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_odd_zero_lit["status"]
      refute_equal "missing_example", mixed_odd_zero_lit["status"]
      assert_equal "contain_literal_zero", mixed_odd_zero_lit["domain"]
      refute_equal "contain_odd_zero", mixed_odd_zero_lit["domain"]
      refute_equal "collection", mixed_odd_zero_lit["domain"]
      assert_equal ["contain_literal_zero"], mixed_odd_zero_lit["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], mixed_odd_zero_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, 0]], mixed_odd_zero_lit["training_examples_checked"].map { |row| row["observed"] }
      mixed_odd_zero_lit_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_odd_zero_lit_query["answer"]
      refute_equal [1, 0], mixed_odd_zero_lit_query["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_odd_zero_lit_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_odd_zero_lit_replay["status"], mixed_odd_zero_lit_replay.inspect
      assert_equal false, mixed_odd_zero_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      mixed_odd_lit_path = File.join(dir, "contain_exactly_mixed_odd_literal_spec.rb")
      File.write(mixed_odd_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and an odd matcher" do
            expect(Tags.for(1)).to contain_exactly(1, be_odd)
          end
        end
      SPEC
      assert_equal true, [1, 3].include?(1) && [1, 3].any?(&:odd?)
      mixed_odd_lit_extract = run_cli("extract", "--spec", mixed_odd_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_odd_lit_extract["expectations"].first["execution_status"]
      mixed_odd_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_odd_lit["status"]
      refute_equal "missing_example", mixed_odd_lit["status"]
      assert_equal "contain_literal_odd", mixed_odd_lit["domain"]
      refute_equal "contain_odd_odd", mixed_odd_lit["domain"]
      refute_equal "collection", mixed_odd_lit["domain"]
      assert_equal ["contain_literal_odd"], mixed_odd_lit["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], mixed_odd_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, 3]], mixed_odd_lit["training_examples_checked"].map { |row| row["observed"] }
      mixed_odd_lit_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_odd_lit_query["answer"]
      refute_equal [1, 3], mixed_odd_lit_query["answer"]
      mixed_odd_lit_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 3], mixed_odd_lit_observed["answer"]
      mixed_odd_lit_witness = run_cli("distinguish")
      assert_equal [1], mixed_odd_lit_witness["distinguishing_input"]
      refute_equal mixed_odd_lit_witness["output_a"], mixed_odd_lit_witness["output_b"]
      assert mixed_odd_lit_witness["output_a"].include?(1)
      assert mixed_odd_lit_witness["output_b"].include?(1)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_odd_lit_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_odd_lit_replay["status"], mixed_odd_lit_replay.inspect
      assert_equal false, mixed_odd_lit_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 1]; end")
      mixed_odd_lit_overlap = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_odd_lit_overlap["status"], mixed_odd_lit_overlap.inspect
      File.write(impl, "class Tags; def self.for(code) = [3, 1]; end")
      mixed_odd_lit_other = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_odd_lit_other["status"], mixed_odd_lit_other.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      mixed_odd_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_odd_lit_bad["status"], mixed_odd_lit_bad.inspect
      assert_equal [1, 2], mixed_odd_lit_bad.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [1, 1.0]; end")
      mixed_odd_lit_float_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", mixed_odd_lit_float_replay["status"], mixed_odd_lit_float_replay.inspect
      refute_equal "counterexample", mixed_odd_lit_float_replay["status"]
      refute_equal "matched_on_probes", mixed_odd_lit_float_replay["status"]
      assert_equal false, mixed_odd_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 1.0]; end")
      mixed_odd_float_path = File.join(dir, "contain_exactly_mixed_odd_float_spec.rb")
      File.write(mixed_odd_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and an odd matcher with a float literal" do
            expect(Tags.for(1)).to contain_exactly(1, be_odd)
          end
        end
      SPEC
      mixed_odd_float_extract = run_cli("extract", "--spec", mixed_odd_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_odd_float_extract["expectations"].first["execution_status"]
      assert_equal [1, 1.0], mixed_odd_float_extract["expectations"].first["observed_value"]
      mixed_odd_float = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_odd_float["status"]
      assert_equal "missing_example", mixed_odd_float["status"]
      assert_equal false, mixed_odd_float["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      mixed_odd_not_path = File.join(dir, "not_contain_exactly_mixed_odd_literal_spec.rb")
      File.write(mixed_odd_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and an odd matcher" do
            expect(Tags.for(1)).not_to contain_exactly(1, be_odd)
          end
        end
      SPEC
      mixed_odd_not_extract = run_cli("extract", "--spec", mixed_odd_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_odd_not_extract["expectations"].first["execution_status"]
      mixed_odd_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_odd_not["status"]
      assert_equal "missing_example", mixed_odd_not["status"]
      assert_equal false, mixed_odd_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 1]; end")
      mixed_even_odd_lit_path = File.join(dir, "contain_exactly_mixed_even_odd_literal_spec.rb")
      File.write(mixed_even_odd_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains an even literal and an odd matcher" do
            expect(Tags.for(1)).to contain_exactly(2, be_odd)
          end
        end
      SPEC
      mixed_even_odd_lit_extract = run_cli("extract", "--spec", mixed_even_odd_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_even_odd_lit_extract["expectations"].first["execution_status"]
      mixed_even_odd_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_even_odd_lit["status"]
      assert_equal "contain_literal_odd", mixed_even_odd_lit["domain"]
      assert_equal [2], mixed_even_odd_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[2, 1]], mixed_even_odd_lit["training_examples_checked"].map { |row| row["observed"] }
      File.write(impl, "class Tags; def self.for(code) = [2, 2]; end")
      mixed_even_odd_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_even_odd_lit_bad["status"], mixed_even_odd_lit_bad.inspect
      assert_equal false, mixed_even_odd_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, 3]; end")
      mixed_neg_odd_lit_path = File.join(dir, "contain_exactly_mixed_negative_odd_literal_spec.rb")
      File.write(mixed_neg_odd_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a negative literal and an odd matcher" do
            expect(Tags.for(1)).to contain_exactly(-1, be_odd)
          end
        end
      SPEC
      mixed_neg_odd_lit_extract = run_cli("extract", "--spec", mixed_neg_odd_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_neg_odd_lit_extract["expectations"].first["execution_status"]
      mixed_neg_odd_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_neg_odd_lit["status"]
      assert_equal "contain_literal_odd", mixed_neg_odd_lit["domain"]
      assert_equal [-1], mixed_neg_odd_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      assert_equal false, mixed_neg_odd_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [3, 1]; end")
      match_array_odd_lit_path = File.join(dir, "match_array_mixed_odd_literal_spec.rb")
      File.write(match_array_odd_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a literal and an odd matcher" do
            expect(Tags.for(1)).to match_array([1, be_odd])
          end
        end
      SPEC
      match_array_odd_lit_extract = run_cli("extract", "--spec", match_array_odd_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_odd_lit_extract["expectations"].first["execution_status"]
      match_array_odd_lit = run_cli("generalize")
      assert_equal "candidates_generated", match_array_odd_lit["status"]
      assert_equal "contain_literal_odd", match_array_odd_lit["domain"]
      assert_equal [[3, 1]], match_array_odd_lit["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_odd_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      mixed_pos_lit_path = File.join(dir, "contain_exactly_mixed_positive_literal_spec.rb")
      File.write(mixed_pos_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a positive matcher" do
            expect(Tags.for(1)).to contain_exactly(1, be_positive)
          end
        end
      SPEC
      assert_equal true, [1, 2].include?(1) && [1, 2].any?(&:positive?)
      mixed_pos_lit_extract = run_cli("extract", "--spec", mixed_pos_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_pos_lit_extract["expectations"].first["execution_status"]
      mixed_pos_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_pos_lit["status"]
      refute_equal "missing_example", mixed_pos_lit["status"]
      assert_equal "contain_literal_positive", mixed_pos_lit["domain"]
      refute_equal "contain_positive_positive", mixed_pos_lit["domain"]
      refute_equal "collection", mixed_pos_lit["domain"]
      assert_equal ["contain_literal_positive"], mixed_pos_lit["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [1], mixed_pos_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [[1, 2]], mixed_pos_lit["training_examples_checked"].map { |row| row["observed"] }
      mixed_pos_lit_query = run_cli("ask", "--input", "[1]")
      assert_nil mixed_pos_lit_query["answer"]
      refute_equal [1, 2], mixed_pos_lit_query["answer"]
      mixed_pos_lit_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal [1, 2], mixed_pos_lit_observed["answer"]
      mixed_pos_lit_witness = run_cli("distinguish")
      assert_equal [1], mixed_pos_lit_witness["distinguishing_input"]
      refute_equal mixed_pos_lit_witness["output_a"], mixed_pos_lit_witness["output_b"]
      assert mixed_pos_lit_witness["output_a"].include?(1)
      assert mixed_pos_lit_witness["output_b"].include?(1)
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      mixed_pos_lit_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_pos_lit_replay["status"], mixed_pos_lit_replay.inspect
      assert_equal false, mixed_pos_lit_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 1]; end")
      mixed_pos_lit_overlap = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_pos_lit_overlap["status"], mixed_pos_lit_overlap.inspect
      File.write(impl, "class Tags; def self.for(code) = [2, 1]; end")
      mixed_pos_lit_other = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed_pos_lit_other["status"], mixed_pos_lit_other.inspect
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      mixed_pos_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_pos_lit_bad["status"], mixed_pos_lit_bad.inspect
      assert_equal [1, 0], mixed_pos_lit_bad.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = [1, 2.0]; end")
      mixed_pos_lit_float_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", mixed_pos_lit_float_replay["status"], mixed_pos_lit_float_replay.inspect
      refute_equal "counterexample", mixed_pos_lit_float_replay["status"]
      refute_equal "matched_on_probes", mixed_pos_lit_float_replay["status"]
      assert_equal false, mixed_pos_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2.0]; end")
      mixed_pos_float_path = File.join(dir, "contain_exactly_mixed_positive_float_spec.rb")
      File.write(mixed_pos_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a literal and a positive matcher with a float member" do
            expect(Tags.for(1)).to contain_exactly(1, be_positive)
          end
        end
      SPEC
      mixed_pos_float_extract = run_cli("extract", "--spec", mixed_pos_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_pos_float_extract["expectations"].first["execution_status"]
      assert_equal [1, 2.0], mixed_pos_float_extract["expectations"].first["observed_value"]
      mixed_pos_float = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_pos_float["status"]
      assert_equal "missing_example", mixed_pos_float["status"]
      assert_equal false, mixed_pos_float["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      mixed_pos_not_path = File.join(dir, "not_contain_exactly_mixed_positive_literal_spec.rb")
      File.write(mixed_pos_not_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects a literal and a positive matcher" do
            expect(Tags.for(1)).not_to contain_exactly(1, be_positive)
          end
        end
      SPEC
      mixed_pos_not_extract = run_cli("extract", "--spec", mixed_pos_not_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_pos_not_extract["expectations"].first["execution_status"]
      mixed_pos_not = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_pos_not["status"]
      assert_equal "missing_example", mixed_pos_not["status"]
      assert_equal false, mixed_pos_not["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      mixed_zero_pos_lit_path = File.join(dir, "contain_exactly_mixed_zero_positive_literal_spec.rb")
      File.write(mixed_zero_pos_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a zero literal and a positive matcher" do
            expect(Tags.for(1)).to contain_exactly(0, be_positive)
          end
        end
      SPEC
      mixed_zero_pos_lit_extract = run_cli("extract", "--spec", mixed_zero_pos_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_zero_pos_lit_extract["expectations"].first["execution_status"]
      mixed_zero_pos_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_zero_pos_lit["status"]
      assert_equal "contain_literal_positive", mixed_zero_pos_lit["domain"]
      assert_equal [0], mixed_zero_pos_lit["training_examples_checked"].map { |row| row["literal"] }
      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      mixed_zero_pos_lit_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", mixed_zero_pos_lit_bad["status"], mixed_zero_pos_lit_bad.inspect
      assert_equal false, mixed_zero_pos_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, 2]; end")
      mixed_neg_pos_lit_path = File.join(dir, "contain_exactly_mixed_negative_positive_literal_spec.rb")
      File.write(mixed_neg_pos_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains a negative literal and a positive matcher" do
            expect(Tags.for(1)).to contain_exactly(-1, be_positive)
          end
        end
      SPEC
      mixed_neg_pos_lit_extract = run_cli("extract", "--spec", mixed_neg_pos_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_neg_pos_lit_extract["expectations"].first["execution_status"]
      mixed_neg_pos_lit = run_cli("generalize")
      assert_equal "candidates_generated", mixed_neg_pos_lit["status"]
      assert_equal "contain_literal_positive", mixed_neg_pos_lit["domain"]
      assert_equal [-1], mixed_neg_pos_lit["training_examples_checked"].map { |row| row["literal"] }
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      assert_equal false, mixed_neg_pos_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 1]; end")
      match_array_pos_lit_path = File.join(dir, "match_array_mixed_positive_literal_spec.rb")
      File.write(match_array_pos_lit_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches a literal and a positive matcher" do
            expect(Tags.for(1)).to match_array([1, be_positive])
          end
        end
      SPEC
      match_array_pos_lit_extract = run_cli("extract", "--spec", match_array_pos_lit_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_pos_lit_extract["expectations"].first["execution_status"]
      match_array_pos_lit = run_cli("generalize")
      assert_equal "candidates_generated", match_array_pos_lit["status"]
      assert_equal "contain_literal_positive", match_array_pos_lit["domain"]
      assert_equal [[2, 1]], match_array_pos_lit["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_pos_lit["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 1]; end")
      match_array_path = File.join(dir, "match_array_matcher_spec.rb")
      File.write(match_array_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches one odd and one even matcher" do
            expect(Tags.for(1)).to match_array([be_odd, be_even])
          end
        end
      SPEC
      assert_equal true, [2, 1].size == 2 && [2, 1].any?(&:odd?) && [2, 1].any?(&:even?)
      match_array_extract = run_cli("extract", "--spec", match_array_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_extract["expectations"].first["execution_status"]
      match_array = run_cli("generalize")
      assert_equal "candidates_generated", match_array["status"]
      assert_equal "contain_odd_even", match_array["domain"]
      refute_equal "collection", match_array["domain"]
      assert_equal ["contain_odd_even"], match_array["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[2, 1]], match_array["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 3]; end")
      match_array_dup_path = File.join(dir, "match_array_two_odds_spec.rb")
      File.write(match_array_dup_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches two odd matchers" do
            expect(Tags.for(1)).to match_array([be_odd, be_odd])
          end
        end
      SPEC
      assert_equal true, [1, 3].all?(&:odd?)
      match_array_dup_extract = run_cli("extract", "--spec", match_array_dup_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_dup_extract["expectations"].first["execution_status"]
      match_array_dup = run_cli("generalize")
      assert_equal "candidates_generated", match_array_dup["status"]
      assert_equal "contain_odd_odd", match_array_dup["domain"]
      refute_equal "contain_odd_even", match_array_dup["domain"]
      assert_equal ["contain_odd_odd"], match_array_dup["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 3]], match_array_dup["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_dup["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      match_array_two_pos_path = File.join(dir, "match_array_two_positives_spec.rb")
      File.write(match_array_two_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches two positive matchers" do
            expect(Tags.for(1)).to match_array([be_positive, be_positive])
          end
        end
      SPEC
      assert_equal true, [1, 2].all?(&:positive?)
      match_array_two_pos_extract = run_cli("extract", "--spec", match_array_two_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_two_pos_extract["expectations"].first["execution_status"]
      match_array_two_pos = run_cli("generalize")
      assert_equal "candidates_generated", match_array_two_pos["status"]
      assert_equal "contain_positive_positive", match_array_two_pos["domain"]
      refute_equal "contain_positive_negative", match_array_two_pos["domain"]
      assert_equal ["contain_positive_positive"], match_array_two_pos["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 2]], match_array_two_pos["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_two_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, -2]; end")
      match_array_two_neg_path = File.join(dir, "match_array_two_negatives_spec.rb")
      File.write(match_array_two_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches two negative matchers" do
            expect(Tags.for(1)).to match_array([be_negative, be_negative])
          end
        end
      SPEC
      assert_equal true, [-1, -2].all?(&:negative?)
      match_array_two_neg_extract = run_cli("extract", "--spec", match_array_two_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_two_neg_extract["expectations"].first["execution_status"]
      match_array_two_neg = run_cli("generalize")
      assert_equal "candidates_generated", match_array_two_neg["status"]
      assert_equal "contain_negative_negative", match_array_two_neg["domain"]
      refute_equal "contain_positive_positive", match_array_two_neg["domain"]
      assert_equal ["contain_negative_negative"], match_array_two_neg["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-1, -2]], match_array_two_neg["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_two_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 0]; end")
      match_array_two_zero_path = File.join(dir, "match_array_two_zeros_spec.rb")
      File.write(match_array_two_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches two zero matchers" do
            expect(Tags.for(1)).to match_array([be_zero, be_zero])
          end
        end
      SPEC
      assert_equal true, [0, 0].all?(&:zero?)
      match_array_two_zero_extract = run_cli("extract", "--spec", match_array_two_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_two_zero_extract["expectations"].first["execution_status"]
      match_array_two_zero = run_cli("generalize")
      assert_equal "candidates_generated", match_array_two_zero["status"]
      assert_equal "contain_zero_zero", match_array_two_zero["domain"]
      refute_equal "contain_even_even", match_array_two_zero["domain"]
      assert_equal ["contain_zero_zero"], match_array_two_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[0, 0]], match_array_two_zero["training_examples_checked"].map { |row| row["observed"] }
      assert_equal 1, match_array_two_zero.fetch("candidates").size
      assert_equal false, match_array_two_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      match_array_pos_zero_path = File.join(dir, "match_array_pos_zero_spec.rb")
      File.write(match_array_pos_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches one positive and one zero matcher" do
            expect(Tags.for(1)).to match_array([be_positive, be_zero])
          end
        end
      SPEC
      assert_equal true, [1, 0].any?(&:positive?) && [1, 0].any?(&:zero?)
      match_array_pos_zero_extract = run_cli("extract", "--spec", match_array_pos_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_pos_zero_extract["expectations"].first["execution_status"]
      match_array_pos_zero = run_cli("generalize")
      assert_equal "candidates_generated", match_array_pos_zero["status"]
      assert_equal "contain_positive_zero", match_array_pos_zero["domain"]
      refute_equal "contain_zero_zero", match_array_pos_zero["domain"]
      refute_equal "collection", match_array_pos_zero["domain"]
      assert_equal ["contain_positive_zero"], match_array_pos_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 0]], match_array_pos_zero["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_pos_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, 0]; end")
      match_array_neg_zero_path = File.join(dir, "match_array_neg_zero_spec.rb")
      File.write(match_array_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches one negative and one zero matcher" do
            expect(Tags.for(1)).to match_array([be_negative, be_zero])
          end
        end
      SPEC
      assert_equal true, [-1, 0].any?(&:negative?) && [-1, 0].any?(&:zero?)
      match_array_neg_zero_extract = run_cli("extract", "--spec", match_array_neg_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_neg_zero_extract["expectations"].first["execution_status"]
      match_array_neg_zero = run_cli("generalize")
      assert_equal "candidates_generated", match_array_neg_zero["status"]
      assert_equal "contain_negative_zero", match_array_neg_zero["domain"]
      refute_equal "contain_positive_zero", match_array_neg_zero["domain"]
      refute_equal "collection", match_array_neg_zero["domain"]
      assert_equal ["contain_negative_zero"], match_array_neg_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-1, 0]], match_array_neg_zero["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_neg_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      match_array_odd_zero_path = File.join(dir, "match_array_odd_zero_spec.rb")
      File.write(match_array_odd_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches one odd and one zero matcher" do
            expect(Tags.for(1)).to match_array([be_odd, be_zero])
          end
        end
      SPEC
      assert_equal true, [1, 0].any?(&:odd?) && [1, 0].any?(&:zero?)
      match_array_odd_zero_extract = run_cli("extract", "--spec", match_array_odd_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_odd_zero_extract["expectations"].first["execution_status"]
      match_array_odd_zero = run_cli("generalize")
      assert_equal "candidates_generated", match_array_odd_zero["status"]
      assert_equal "contain_odd_zero", match_array_odd_zero["domain"]
      refute_equal "contain_negative_zero", match_array_odd_zero["domain"]
      refute_equal "collection", match_array_odd_zero["domain"]
      assert_equal ["contain_odd_zero"], match_array_odd_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 0]], match_array_odd_zero["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_odd_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 0]; end")
      match_array_even_zero_path = File.join(dir, "match_array_even_zero_spec.rb")
      File.write(match_array_even_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "matches one even and one zero matcher" do
            expect(Tags.for(1)).to match_array([be_even, be_zero])
          end
        end
      SPEC
      match_array_even_zero_extract = run_cli("extract", "--spec", match_array_even_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", match_array_even_zero_extract["expectations"].first["execution_status"]
      match_array_even_zero = run_cli("generalize")
      assert_equal "candidates_generated", match_array_even_zero["status"]
      assert_equal "contain_even_zero", match_array_even_zero["domain"]
      refute_equal "contain_odd_zero", match_array_even_zero["domain"]
      refute_equal "collection", match_array_even_zero["domain"]
      assert_equal ["contain_even_zero"], match_array_even_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[2, 0]], match_array_even_zero["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, match_array_even_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = nil; end")
      be_nil_path = File.join(dir, "be_nil_spec.rb")
      File.write(be_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "asserts nil only" do
            expect(Tags.for(1)).to be_nil
          end
        end
      SPEC
      assert_nil nil
      refute_nil false
      be_nil_extract = run_cli("extract", "--spec", be_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", be_nil_extract["expectations"].first["execution_status"]
      assert_nil be_nil_extract["expectations"].first["observed_value"]
      be_nil = run_cli("generalize")
      assert_equal "candidates_generated", be_nil["status"]
      refute_equal "missing_example", be_nil["status"]
      assert_equal "nil", be_nil["domain"]
      refute_equal "lookup", be_nil["domain"]
      assert_equal ["be_nil"], be_nil["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [nil], be_nil["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [nil], be_nil["training_examples_checked"].map { |row| row["parity"] }
      assert_equal 1, be_nil.fetch("candidates").size
      assert_equal [nil], be_nil.dig("candidates", 0, "outputs")
      be_nil_query = run_cli("ask", "--input", "[1]")
      assert_equal "underspecified", be_nil_query["status"]
      assert_equal true, be_nil_query["common_candidate_conclusion"]
      assert_nil be_nil_query["answer"]
      be_nil_witness = run_cli("distinguish")
      assert_equal "no_candidates_to_distinguish", be_nil_witness["status"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      be_nil_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", be_nil_replay["status"], be_nil_replay.inspect
      assert_equal false, be_nil_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = false; end")
      be_nil_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", be_nil_bad["status"], be_nil_bad.inspect
      assert_equal false, be_nil_bad.dig("counterexample", "observed")
      assert_equal false, be_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = false; end")
      false_be_nil_path = File.join(dir, "false_be_nil_spec.rb")
      File.write(false_be_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims nil" do
            expect(Tags.for(1)).to be_nil
          end
        end
      SPEC
      false_be_nil_extract = run_cli("extract", "--spec", false_be_nil_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", false_be_nil_extract["expectations"].first["execution_status"]
      false_be_nil = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", false_be_nil["status"]
      assert_equal "missing_example", false_be_nil["status"]
      assert_equal false, false_be_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = false; end")
      not_be_nil_path = File.join(dir, "not_be_nil_spec.rb")
      File.write(not_be_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "asserts not nil" do
            expect(Tags.for(1)).not_to be_nil
          end
        end
      SPEC
      not_be_nil_extract = run_cli("extract", "--spec", not_be_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_be_nil_extract["expectations"].first["execution_status"]
      not_be_nil = run_cli("generalize")
      assert_equal "candidates_generated", not_be_nil["status"]
      assert_equal "non_nil", not_be_nil["domain"]
      assert_equal "non_nil_predicate", not_be_nil["output_interpretation"]
      assert_equal [true], not_be_nil.dig("candidates", 0, "outputs")
      assert_equal false, not_be_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = 1; end")
      truthy_path = File.join(dir, "be_truthy_spec.rb")
      File.write(truthy_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "asserts truthiness only" do
            expect(Tags.for(1)).to be_truthy
          end
        end
      SPEC
      assert_equal true, !!1
      truthy_extract = run_cli("extract", "--spec", truthy_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", truthy_extract["expectations"].first["execution_status"]
      truthy = run_cli("generalize")
      assert_equal "candidates_generated", truthy["status"]
      assert_equal "truthy", truthy["domain"]
      refute_equal "non_nil", truthy["domain"]
      refute_equal "nil", truthy["domain"]
      assert_equal "truthy_predicate", truthy["output_interpretation"]
      assert_equal [true], truthy.dig("candidates", 0, "outputs")
      refute_equal [1], truthy.dig("candidates", 0, "outputs")
      assert_equal [1], truthy.fetch("training_examples_checked").map { |row| row["observed"] }
      assert_equal false, truthy["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = false; end")
      be_falsey_path = File.join(dir, "be_falsey_spec.rb")
      File.write(be_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "asserts falsey only" do
            expect(Tags.for(1)).to be_falsey
          end
        end
      SPEC
      assert_equal false, false
      refute_equal false, nil
      refute_equal true, !0
      be_falsey_extract = run_cli("extract", "--spec", be_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", be_falsey_extract["expectations"].first["execution_status"]
      assert_equal false, be_falsey_extract["expectations"].first["observed_value"]
      be_falsey = run_cli("generalize")
      assert_equal "candidates_generated", be_falsey["status"]
      refute_equal "missing_example", be_falsey["status"]
      assert_equal "falsey", be_falsey["domain"]
      refute_equal "nil", be_falsey["domain"]
      refute_equal "lookup", be_falsey["domain"]
      assert_equal ["be_falsey"], be_falsey["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [false], be_falsey["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [false], be_falsey["training_examples_checked"].map { |row| row["parity"] }
      assert_equal 2, be_falsey.fetch("candidates").size
      be_falsey_query = run_cli("ask", "--input", "[1]")
      assert_nil be_falsey_query["answer"]
      refute_equal false, be_falsey_query["answer"]
      be_falsey_observed = run_cli("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal false, be_falsey_observed["answer"]
      be_falsey_witness = run_cli("distinguish")
      assert_equal [1], be_falsey_witness["distinguishing_input"]
      refute_equal be_falsey_witness["output_a"], be_falsey_witness["output_b"]
      assert_equal [false, nil].sort_by { |value| value.nil? ? 1 : 0 }, [be_falsey_witness["output_a"], be_falsey_witness["output_b"]].sort_by { |value| value.nil? ? 1 : 0 }
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      be_falsey_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", be_falsey_replay["status"], be_falsey_replay.inspect
      assert_equal false, be_falsey_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = 0; end")
      be_falsey_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", be_falsey_bad["status"], be_falsey_bad.inspect
      assert_equal 0, be_falsey_bad.dig("counterexample", "observed")
      assert_equal false, be_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = nil; end")
      nil_falsey_path = File.join(dir, "nil_be_falsey_spec.rb")
      File.write(nil_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "asserts falsey for nil" do
            expect(Tags.for(1)).to be_falsey
          end
        end
      SPEC
      nil_falsey_extract = run_cli("extract", "--spec", nil_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_falsey_extract["expectations"].first["execution_status"]
      assert_nil nil_falsey_extract["expectations"].first["observed_value"]
      nil_falsey = run_cli("generalize")
      assert_equal "candidates_generated", nil_falsey["status"]
      assert_equal "falsey", nil_falsey["domain"]
      refute_equal "nil", nil_falsey["domain"]
      assert_equal [nil], nil_falsey["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, nil_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = 0; end")
      zero_falsey_path = File.join(dir, "zero_be_falsey_spec.rb")
      File.write(zero_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims falsey for zero" do
            expect(Tags.for(1)).to be_falsey
          end
        end
      SPEC
      zero_falsey_extract = run_cli("extract", "--spec", zero_falsey_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_falsey_extract["expectations"].first["execution_status"]
      zero_falsey = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_falsey["status"]
      assert_equal "missing_example", zero_falsey["status"]
      assert_equal false, zero_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = 1; end")
      not_falsey_path = File.join(dir, "not_be_falsey_spec.rb")
      File.write(not_falsey_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "asserts not falsey" do
            expect(Tags.for(1)).not_to be_falsey
          end
        end
      SPEC
      not_falsey_extract = run_cli("extract", "--spec", not_falsey_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_falsey_extract["expectations"].first["execution_status"]
      not_falsey = run_cli("generalize")
      assert_equal "candidates_generated", not_falsey["status"]
      assert_equal "truthy", not_falsey["domain"]
      refute_equal "falsey", not_falsey["domain"]
      assert_equal "truthy_predicate", not_falsey["output_interpretation"]
      refute_equal [1], not_falsey.dig("candidates", 0, "outputs")
      assert_equal false, not_falsey["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      not_odd_even_path = File.join(dir, "not_include_odd_even_spec.rb")
      File.write(not_odd_even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects odd and even integer members" do
            expect(Tags.for(1)).not_to include(be_odd, be_even)
          end
        end
      SPEC
      assert_equal true, [].none? { |member| member.is_a?(Integer) }
      refute [1].none? { |member| member.is_a?(Integer) }
      not_odd_even_extract = run_cli("extract", "--spec", not_odd_even_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_even_extract["expectations"].first["execution_status"]
      not_odd_even = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_even["status"]
      refute_equal "missing_example", not_odd_even["status"]
      assert_equal "exclude_odd_even", not_odd_even["domain"]
      refute_equal "exclude_odd", not_odd_even["domain"]
      refute_equal "include_odd_even", not_odd_even["domain"]
      assert_equal ["no_odd_even"], not_odd_even["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[]], not_odd_even["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[]], not_odd_even["training_examples_checked"].map { |row| row["parity"] }
      not_odd_even_query = run_cli("ask", "--input", "[1]")
      assert_nil not_odd_even_query["answer"]
      refute_equal [], not_odd_even_query["answer"]
      not_odd_even_witness = run_cli("distinguish")
      assert_equal [1], not_odd_even_witness["distinguishing_input"]
      refute_equal not_odd_even_witness["output_a"], not_odd_even_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_odd_even_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_odd_even_replay["status"], not_odd_even_replay.inspect
      assert_equal false, not_odd_even_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      not_odd_even_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_odd_even_bad["status"], not_odd_even_bad.inspect
      assert_equal [1], not_odd_even_bad.dig("counterexample", "observed")
      assert_equal false, not_odd_even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [nil]; end")
      not_odd_even_nil_path = File.join(dir, "not_include_odd_even_nil_spec.rb")
      File.write(not_odd_even_nil_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a nil member" do
            expect(Tags.for(1)).not_to include(be_odd, be_even)
          end
        end
      SPEC
      not_odd_even_nil_extract = run_cli("extract", "--spec", not_odd_even_nil_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_even_nil_extract["expectations"].first["execution_status"]
      not_odd_even_nil = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_even_nil["status"]
      assert_equal "exclude_odd_even", not_odd_even_nil["domain"]
      assert_equal [[nil]], not_odd_even_nil["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, not_odd_even_nil["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [\"1\"]; end")
      not_odd_even_str_path = File.join(dir, "not_include_odd_even_string_spec.rb")
      File.write(not_odd_even_str_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a string member" do
            expect(Tags.for(1)).not_to include(be_even, be_odd)
          end
        end
      SPEC
      not_odd_even_str_extract = run_cli("extract", "--spec", not_odd_even_str_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_even_str_extract["expectations"].first["execution_status"]
      not_odd_even_str = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_even_str["status"]
      assert_equal "exclude_odd_even", not_odd_even_str["domain"]
      assert_equal [["1"]], not_odd_even_str["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, not_odd_even_str["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0]; end")
      not_odd_even_float_path = File.join(dir, "not_include_odd_even_float_spec.rb")
      File.write(not_odd_even_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a float member" do
            expect(Tags.for(1)).not_to include(be_odd, be_even)
          end
        end
      SPEC
      assert_equal true, [1.0].none? { |member| member.is_a?(Integer) }
      not_odd_even_float_extract = run_cli("extract", "--spec", not_odd_even_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_even_float_extract["expectations"].first["execution_status"]
      not_odd_even_float = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_even_float["status"]
      assert_equal "exclude_odd_even", not_odd_even_float["domain"]
      assert_equal [[1.0]], not_odd_even_float["training_examples_checked"].map { |row| row["observed"] }
      not_odd_even_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", not_odd_even_float_replay["status"], not_odd_even_float_replay.inspect
      refute_equal "matched_on_probes", not_odd_even_float_replay["status"]
      assert_equal false, not_odd_even_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      odd_not_odd_even_path = File.join(dir, "odd_not_include_odd_even_spec.rb")
      File.write(odd_not_odd_even_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no odd or even integer members" do
            expect(Tags.for(1)).not_to include(be_odd, be_even)
          end
        end
      SPEC
      odd_not_odd_even_extract = run_cli("extract", "--spec", odd_not_odd_even_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", odd_not_odd_even_extract["expectations"].first["execution_status"]
      odd_not_odd_even = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", odd_not_odd_even["status"]
      assert_equal "missing_example", odd_not_odd_even["status"]
      assert_equal false, odd_not_odd_even["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_odd_even_still_path = File.join(dir, "include_odd_even_still_spec.rb")
      File.write(include_odd_even_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still requires both an odd and an even member" do
            expect(Tags.for(1)).to include(be_odd, be_even)
          end
        end
      SPEC
      include_odd_even_still_extract = run_cli("extract", "--spec", include_odd_even_still_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", include_odd_even_still_extract["expectations"].first["execution_status"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      not_pos_neg_path = File.join(dir, "not_include_pos_neg_spec.rb")
      File.write(not_pos_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects positive and negative members" do
            expect(Tags.for(1)).not_to include(be_positive, be_negative)
          end
        end
      SPEC
      assert_equal true, [0].none? { |member| member.respond_to?(:positive?) && (member.positive? || member.negative?) }
      refute [1].none? { |member| member.respond_to?(:positive?) && (member.positive? || member.negative?) }
      refute [1.0].none? { |member| member.respond_to?(:positive?) && (member.positive? || member.negative?) }
      not_pos_neg_extract = run_cli("extract", "--spec", not_pos_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_pos_neg_extract["expectations"].first["execution_status"]
      not_pos_neg = run_cli("generalize")
      assert_equal "candidates_generated", not_pos_neg["status"]
      refute_equal "missing_example", not_pos_neg["status"]
      assert_equal "exclude_positive_negative", not_pos_neg["domain"]
      refute_equal "exclude_positive", not_pos_neg["domain"]
      refute_equal "exclude_negative", not_pos_neg["domain"]
      refute_equal "exclude_odd_even", not_pos_neg["domain"]
      assert_equal ["no_positive_negative"], not_pos_neg["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[0]], not_pos_neg["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[0]], not_pos_neg["training_examples_checked"].map { |row| row["parity"] }
      not_pos_neg_query = run_cli("ask", "--input", "[1]")
      assert_nil not_pos_neg_query["answer"]
      refute_equal [0], not_pos_neg_query["answer"]
      not_pos_neg_witness = run_cli("distinguish")
      assert_equal [1], not_pos_neg_witness["distinguishing_input"]
      refute_equal not_pos_neg_witness["output_a"], not_pos_neg_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_pos_neg_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_pos_neg_replay["status"], not_pos_neg_replay.inspect
      assert_equal false, not_pos_neg_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      not_pos_neg_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_pos_neg_bad["status"], not_pos_neg_bad.inspect
      assert_equal [1], not_pos_neg_bad.dig("counterexample", "observed")
      assert_equal false, not_pos_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      not_pos_neg_empty_path = File.join(dir, "not_include_pos_neg_empty_spec.rb")
      File.write(not_pos_neg_empty_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an empty array" do
            expect(Tags.for(1)).not_to include(be_negative, be_positive)
          end
        end
      SPEC
      not_pos_neg_empty_extract = run_cli("extract", "--spec", not_pos_neg_empty_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_pos_neg_empty_extract["expectations"].first["execution_status"]
      not_pos_neg_empty = run_cli("generalize")
      assert_equal "candidates_generated", not_pos_neg_empty["status"]
      assert_equal "exclude_positive_negative", not_pos_neg_empty["domain"]
      assert_equal [[]], not_pos_neg_empty["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, not_pos_neg_empty["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0.0]; end")
      not_pos_neg_float_path = File.join(dir, "not_include_pos_neg_float_spec.rb")
      File.write(not_pos_neg_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a zero float member" do
            expect(Tags.for(1)).not_to include(be_positive, be_negative)
          end
        end
      SPEC
      assert_equal true, [0.0].none? { |member| member.respond_to?(:positive?) && (member.positive? || member.negative?) }
      not_pos_neg_float_extract = run_cli("extract", "--spec", not_pos_neg_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_pos_neg_float_extract["expectations"].first["execution_status"]
      not_pos_neg_float = run_cli("generalize")
      assert_equal "candidates_generated", not_pos_neg_float["status"]
      assert_equal "exclude_positive_negative", not_pos_neg_float["domain"]
      assert_equal [[0.0]], not_pos_neg_float["training_examples_checked"].map { |row| row["observed"] }
      not_pos_neg_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", not_pos_neg_float_replay["status"], not_pos_neg_float_replay.inspect
      refute_equal "matched_on_probes", not_pos_neg_float_replay["status"]
      assert_equal false, not_pos_neg_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      pos_not_pos_neg_path = File.join(dir, "pos_not_include_pos_neg_spec.rb")
      File.write(pos_not_pos_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no positive or negative members" do
            expect(Tags.for(1)).not_to include(be_positive, be_negative)
          end
        end
      SPEC
      pos_not_pos_neg_extract = run_cli("extract", "--spec", pos_not_pos_neg_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", pos_not_pos_neg_extract["expectations"].first["execution_status"]
      pos_not_pos_neg = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", pos_not_pos_neg["status"]
      assert_equal "missing_example", pos_not_pos_neg["status"]
      assert_equal false, pos_not_pos_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0]; end")
      pos_float_not_pos_neg_path = File.join(dir, "pos_float_not_include_pos_neg_spec.rb")
      File.write(pos_float_not_pos_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no positive or negative float members" do
            expect(Tags.for(1)).not_to include(be_positive, be_negative)
          end
        end
      SPEC
      pos_float_not_pos_neg_extract = run_cli("extract", "--spec", pos_float_not_pos_neg_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", pos_float_not_pos_neg_extract["expectations"].first["execution_status"]
      pos_float_not_pos_neg = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", pos_float_not_pos_neg["status"]
      assert_equal "missing_example", pos_float_not_pos_neg["status"]
      assert_equal false, pos_float_not_pos_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, -1]; end")
      exclude_positive_still_path = File.join(dir, "exclude_positive_still_spec.rb")
      File.write(exclude_positive_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still excludes only positive members" do
            expect(Tags.for(1)).not_to include(be_positive)
          end
        end
      SPEC
      exclude_positive_still_extract = run_cli("extract", "--spec", exclude_positive_still_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_positive_still_extract["expectations"].first["execution_status"]
      exclude_positive_still = run_cli("generalize")
      assert_equal "exclude_positive", exclude_positive_still["domain"]
      refute_equal "exclude_positive_negative", exclude_positive_still["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      not_even_zero_path = File.join(dir, "not_include_even_zero_spec.rb")
      File.write(not_even_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects even and zero members" do
            expect(Tags.for(1)).not_to include(be_even, be_zero)
          end
        end
      SPEC
      even_or_zero = ->(member) { (member.respond_to?(:even?) && member.even?) || (member.respond_to?(:zero?) && member.zero?) }
      assert_equal true, [1].none?(&even_or_zero)
      refute [2].none?(&even_or_zero)
      refute [0].none?(&even_or_zero)
      refute [0.0].none?(&even_or_zero)
      assert_equal true, [2.0].none?(&even_or_zero)
      not_even_zero_extract = run_cli("extract", "--spec", not_even_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_even_zero_extract["expectations"].first["execution_status"]
      not_even_zero = run_cli("generalize")
      assert_equal "candidates_generated", not_even_zero["status"]
      refute_equal "missing_example", not_even_zero["status"]
      assert_equal "exclude_even_zero", not_even_zero["domain"]
      refute_equal "exclude_even", not_even_zero["domain"]
      refute_equal "exclude_zero", not_even_zero["domain"]
      refute_equal "exclude_odd_even", not_even_zero["domain"]
      refute_equal "exclude_positive_negative", not_even_zero["domain"]
      assert_equal ["no_even_zero"], not_even_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1]], not_even_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1]], not_even_zero["training_examples_checked"].map { |row| row["parity"] }
      not_even_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil not_even_zero_query["answer"]
      refute_equal [1], not_even_zero_query["answer"]
      not_even_zero_witness = run_cli("distinguish")
      assert_equal [1], not_even_zero_witness["distinguishing_input"]
      refute_equal not_even_zero_witness["output_a"], not_even_zero_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_even_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_even_zero_replay["status"], not_even_zero_replay.inspect
      assert_equal false, not_even_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [2]; end")
      not_even_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_even_zero_bad["status"], not_even_zero_bad.inspect
      assert_equal [2], not_even_zero_bad.dig("counterexample", "observed")
      assert_equal false, not_even_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      not_even_zero_empty_path = File.join(dir, "not_include_even_zero_empty_spec.rb")
      File.write(not_even_zero_empty_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an empty array" do
            expect(Tags.for(1)).not_to include(be_zero, be_even)
          end
        end
      SPEC
      not_even_zero_empty_extract = run_cli("extract", "--spec", not_even_zero_empty_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_even_zero_empty_extract["expectations"].first["execution_status"]
      not_even_zero_empty = run_cli("generalize")
      assert_equal "candidates_generated", not_even_zero_empty["status"]
      assert_equal "exclude_even_zero", not_even_zero_empty["domain"]
      assert_equal [[]], not_even_zero_empty["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, not_even_zero_empty["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2.0]; end")
      not_even_zero_float_path = File.join(dir, "not_include_even_zero_float_spec.rb")
      File.write(not_even_zero_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a nonzero float member" do
            expect(Tags.for(1)).not_to include(be_even, be_zero)
          end
        end
      SPEC
      assert_equal true, [2.0].none?(&even_or_zero)
      not_even_zero_float_extract = run_cli("extract", "--spec", not_even_zero_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_even_zero_float_extract["expectations"].first["execution_status"]
      not_even_zero_float = run_cli("generalize")
      assert_equal "candidates_generated", not_even_zero_float["status"]
      assert_equal "exclude_even_zero", not_even_zero_float["domain"]
      assert_equal [[2.0]], not_even_zero_float["training_examples_checked"].map { |row| row["observed"] }
      not_even_zero_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", not_even_zero_float_replay["status"], not_even_zero_float_replay.inspect
      refute_equal "matched_on_probes", not_even_zero_float_replay["status"]
      assert_equal false, not_even_zero_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      zero_not_even_zero_path = File.join(dir, "zero_not_include_even_zero_spec.rb")
      File.write(zero_not_even_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no even or zero members" do
            expect(Tags.for(1)).not_to include(be_even, be_zero)
          end
        end
      SPEC
      zero_not_even_zero_extract = run_cli("extract", "--spec", zero_not_even_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_not_even_zero_extract["expectations"].first["execution_status"]
      zero_not_even_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_not_even_zero["status"]
      assert_equal "missing_example", zero_not_even_zero["status"]
      assert_equal false, zero_not_even_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0.0]; end")
      zero_float_not_even_zero_path = File.join(dir, "zero_float_not_include_even_zero_spec.rb")
      File.write(zero_float_not_even_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no even or zero float members" do
            expect(Tags.for(1)).not_to include(be_even, be_zero)
          end
        end
      SPEC
      zero_float_not_even_zero_extract = run_cli("extract", "--spec", zero_float_not_even_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_float_not_even_zero_extract["expectations"].first["execution_status"]
      zero_float_not_even_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_float_not_even_zero["status"]
      assert_equal "missing_example", zero_float_not_even_zero["status"]
      assert_equal false, zero_float_not_even_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      exclude_even_still_path = File.join(dir, "exclude_even_still_spec.rb")
      File.write(exclude_even_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still excludes only even members" do
            expect(Tags.for(1)).not_to include(be_even)
          end
        end
      SPEC
      exclude_even_still_extract = run_cli("extract", "--spec", exclude_even_still_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_even_still_extract["expectations"].first["execution_status"]
      exclude_even_still = run_cli("generalize")
      assert_equal "exclude_even", exclude_even_still["domain"]
      refute_equal "exclude_even_zero", exclude_even_still["domain"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      exclude_pos_neg_still_path = File.join(dir, "exclude_pos_neg_still_spec.rb")
      File.write(exclude_pos_neg_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows zero without a positive or negative member" do
            expect(Tags.for(1)).not_to include(be_positive, be_negative)
          end
        end
      SPEC
      exclude_pos_neg_still_extract = run_cli("extract", "--spec", exclude_pos_neg_still_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_pos_neg_still_extract["expectations"].first["execution_status"]
      exclude_pos_neg_still = run_cli("generalize")
      assert_equal "exclude_positive_negative", exclude_pos_neg_still["domain"]
      refute_equal "exclude_even_zero", exclude_pos_neg_still["domain"]

      File.write(impl, "class Tags; def self.for(code) = [2]; end")
      not_odd_zero_path = File.join(dir, "not_include_odd_zero_spec.rb")
      File.write(not_odd_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects odd and zero members" do
            expect(Tags.for(1)).not_to include(be_odd, be_zero)
          end
        end
      SPEC
      odd_or_zero = ->(member) { (member.respond_to?(:odd?) && member.odd?) || (member.respond_to?(:zero?) && member.zero?) }
      assert_equal true, [2].none?(&odd_or_zero)
      refute [1].none?(&odd_or_zero)
      refute [0].none?(&odd_or_zero)
      refute [0.0].none?(&odd_or_zero)
      assert_equal true, [2.0].none?(&odd_or_zero)
      assert_equal true, [1.0].none?(&odd_or_zero)
      not_odd_zero_extract = run_cli("extract", "--spec", not_odd_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_zero_extract["expectations"].first["execution_status"]
      not_odd_zero = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_zero["status"]
      refute_equal "missing_example", not_odd_zero["status"]
      assert_equal "exclude_odd_zero", not_odd_zero["domain"]
      refute_equal "exclude_odd", not_odd_zero["domain"]
      refute_equal "exclude_zero", not_odd_zero["domain"]
      refute_equal "exclude_even_zero", not_odd_zero["domain"]
      refute_equal "exclude_odd_even", not_odd_zero["domain"]
      assert_equal ["no_odd_zero"], not_odd_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[2]], not_odd_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[2]], not_odd_zero["training_examples_checked"].map { |row| row["parity"] }
      not_odd_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil not_odd_zero_query["answer"]
      refute_equal [2], not_odd_zero_query["answer"]
      not_odd_zero_witness = run_cli("distinguish")
      assert_equal [1], not_odd_zero_witness["distinguishing_input"]
      refute_equal not_odd_zero_witness["output_a"], not_odd_zero_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_odd_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_odd_zero_replay["status"], not_odd_zero_replay.inspect
      assert_equal false, not_odd_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      not_odd_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_odd_zero_bad["status"], not_odd_zero_bad.inspect
      assert_equal [1], not_odd_zero_bad.dig("counterexample", "observed")
      assert_equal false, not_odd_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      not_odd_zero_empty_path = File.join(dir, "not_include_odd_zero_empty_spec.rb")
      File.write(not_odd_zero_empty_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an empty array" do
            expect(Tags.for(1)).not_to include(be_zero, be_odd)
          end
        end
      SPEC
      not_odd_zero_empty_extract = run_cli("extract", "--spec", not_odd_zero_empty_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_zero_empty_extract["expectations"].first["execution_status"]
      not_odd_zero_empty = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_zero_empty["status"]
      assert_equal "exclude_odd_zero", not_odd_zero_empty["domain"]
      assert_equal [[]], not_odd_zero_empty["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, not_odd_zero_empty["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0]; end")
      not_odd_zero_float_path = File.join(dir, "not_include_odd_zero_float_spec.rb")
      File.write(not_odd_zero_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a nonzero float member" do
            expect(Tags.for(1)).not_to include(be_odd, be_zero)
          end
        end
      SPEC
      assert_equal true, [1.0].none?(&odd_or_zero)
      not_odd_zero_float_extract = run_cli("extract", "--spec", not_odd_zero_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_zero_float_extract["expectations"].first["execution_status"]
      not_odd_zero_float = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_zero_float["status"]
      assert_equal "exclude_odd_zero", not_odd_zero_float["domain"]
      assert_equal [[1.0]], not_odd_zero_float["training_examples_checked"].map { |row| row["observed"] }
      not_odd_zero_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", not_odd_zero_float_replay["status"], not_odd_zero_float_replay.inspect
      refute_equal "matched_on_probes", not_odd_zero_float_replay["status"]
      assert_equal false, not_odd_zero_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      zero_not_odd_zero_path = File.join(dir, "zero_not_include_odd_zero_spec.rb")
      File.write(zero_not_odd_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no odd or zero members" do
            expect(Tags.for(1)).not_to include(be_odd, be_zero)
          end
        end
      SPEC
      zero_not_odd_zero_extract = run_cli("extract", "--spec", zero_not_odd_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_not_odd_zero_extract["expectations"].first["execution_status"]
      zero_not_odd_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_not_odd_zero["status"]
      assert_equal "missing_example", zero_not_odd_zero["status"]
      assert_equal false, zero_not_odd_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2]; end")
      exclude_odd_still_path = File.join(dir, "exclude_odd_still_spec.rb")
      File.write(exclude_odd_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still excludes only odd members" do
            expect(Tags.for(1)).not_to include(be_odd)
          end
        end
      SPEC
      exclude_odd_still_extract = run_cli("extract", "--spec", exclude_odd_still_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_odd_still_extract["expectations"].first["execution_status"]
      exclude_odd_still = run_cli("generalize")
      assert_equal "exclude_odd", exclude_odd_still["domain"]
      refute_equal "exclude_odd_zero", exclude_odd_still["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      exclude_even_zero_still_path = File.join(dir, "exclude_even_zero_still_spec.rb")
      File.write(exclude_even_zero_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows odd members without even or zero members" do
            expect(Tags.for(1)).not_to include(be_even, be_zero)
          end
        end
      SPEC
      exclude_even_zero_still_extract = run_cli("extract", "--spec", exclude_even_zero_still_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_even_zero_still_extract["expectations"].first["execution_status"]
      exclude_even_zero_still = run_cli("generalize")
      assert_equal "exclude_even_zero", exclude_even_zero_still["domain"]
      refute_equal "exclude_odd_zero", exclude_even_zero_still["domain"]

      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      not_pos_zero_path = File.join(dir, "not_include_pos_zero_spec.rb")
      File.write(not_pos_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects positive and zero members" do
            expect(Tags.for(1)).not_to include(be_positive, be_zero)
          end
        end
      SPEC
      positive_or_zero = ->(member) { (member.respond_to?(:positive?) && member.positive?) || (member.respond_to?(:zero?) && member.zero?) }
      assert_equal true, [-1].none?(&positive_or_zero)
      refute [1].none?(&positive_or_zero)
      refute [0].none?(&positive_or_zero)
      refute [2].none?(&positive_or_zero)
      refute [1.0].none?(&positive_or_zero)
      refute [0.0].none?(&positive_or_zero)
      assert_equal true, [-1.0].none?(&positive_or_zero)
      not_pos_zero_extract = run_cli("extract", "--spec", not_pos_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_pos_zero_extract["expectations"].first["execution_status"]
      not_pos_zero = run_cli("generalize")
      assert_equal "candidates_generated", not_pos_zero["status"]
      refute_equal "missing_example", not_pos_zero["status"]
      assert_equal "exclude_positive_zero", not_pos_zero["domain"]
      refute_equal "exclude_positive", not_pos_zero["domain"]
      refute_equal "exclude_zero", not_pos_zero["domain"]
      refute_equal "exclude_odd_zero", not_pos_zero["domain"]
      refute_equal "exclude_positive_negative", not_pos_zero["domain"]
      assert_equal ["no_positive_zero"], not_pos_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-1]], not_pos_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[-1]], not_pos_zero["training_examples_checked"].map { |row| row["parity"] }
      not_pos_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil not_pos_zero_query["answer"]
      refute_equal [-1], not_pos_zero_query["answer"]
      not_pos_zero_witness = run_cli("distinguish")
      assert_equal [1], not_pos_zero_witness["distinguishing_input"]
      refute_equal not_pos_zero_witness["output_a"], not_pos_zero_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_pos_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_pos_zero_replay["status"], not_pos_zero_replay.inspect
      assert_equal false, not_pos_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      not_pos_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_pos_zero_bad["status"], not_pos_zero_bad.inspect
      assert_equal [1], not_pos_zero_bad.dig("counterexample", "observed")
      assert_equal false, not_pos_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      not_pos_zero_empty_path = File.join(dir, "not_include_pos_zero_empty_spec.rb")
      File.write(not_pos_zero_empty_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an empty array" do
            expect(Tags.for(1)).not_to include(be_zero, be_positive)
          end
        end
      SPEC
      not_pos_zero_empty_extract = run_cli("extract", "--spec", not_pos_zero_empty_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_pos_zero_empty_extract["expectations"].first["execution_status"]
      not_pos_zero_empty = run_cli("generalize")
      assert_equal "candidates_generated", not_pos_zero_empty["status"]
      assert_equal "exclude_positive_zero", not_pos_zero_empty["domain"]
      assert_equal [[]], not_pos_zero_empty["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, not_pos_zero_empty["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1.0]; end")
      not_pos_zero_float_path = File.join(dir, "not_include_pos_zero_float_spec.rb")
      File.write(not_pos_zero_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a negative float member" do
            expect(Tags.for(1)).not_to include(be_positive, be_zero)
          end
        end
      SPEC
      assert_equal true, [-1.0].none?(&positive_or_zero)
      not_pos_zero_float_extract = run_cli("extract", "--spec", not_pos_zero_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_pos_zero_float_extract["expectations"].first["execution_status"]
      not_pos_zero_float = run_cli("generalize")
      assert_equal "candidates_generated", not_pos_zero_float["status"]
      assert_equal "exclude_positive_zero", not_pos_zero_float["domain"]
      assert_equal [[-1.0]], not_pos_zero_float["training_examples_checked"].map { |row| row["observed"] }
      not_pos_zero_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", not_pos_zero_float_replay["status"], not_pos_zero_float_replay.inspect
      refute_equal "matched_on_probes", not_pos_zero_float_replay["status"]
      assert_equal false, not_pos_zero_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      zero_not_pos_zero_path = File.join(dir, "zero_not_include_pos_zero_spec.rb")
      File.write(zero_not_pos_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no positive or zero members" do
            expect(Tags.for(1)).not_to include(be_positive, be_zero)
          end
        end
      SPEC
      zero_not_pos_zero_extract = run_cli("extract", "--spec", zero_not_pos_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_not_pos_zero_extract["expectations"].first["execution_status"]
      zero_not_pos_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_not_pos_zero["status"]
      assert_equal "missing_example", zero_not_pos_zero["status"]
      assert_equal false, zero_not_pos_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      exclude_positive_still_pos_zero_path = File.join(dir, "exclude_positive_still_pos_zero_spec.rb")
      File.write(exclude_positive_still_pos_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows zero without a positive member" do
            expect(Tags.for(1)).not_to include(be_positive)
          end
        end
      SPEC
      exclude_positive_still_pos_zero_extract = run_cli("extract", "--spec", exclude_positive_still_pos_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_positive_still_pos_zero_extract["expectations"].first["execution_status"]
      exclude_positive_still_pos_zero = run_cli("generalize")
      assert_equal "exclude_positive", exclude_positive_still_pos_zero["domain"]
      refute_equal "exclude_positive_zero", exclude_positive_still_pos_zero["domain"]

      File.write(impl, "class Tags; def self.for(code) = [2]; end")
      exclude_odd_zero_still_path = File.join(dir, "exclude_odd_zero_still_spec.rb")
      File.write(exclude_odd_zero_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows even members without odd or zero members" do
            expect(Tags.for(1)).not_to include(be_odd, be_zero)
          end
        end
      SPEC
      exclude_odd_zero_still_extract = run_cli("extract", "--spec", exclude_odd_zero_still_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_odd_zero_still_extract["expectations"].first["execution_status"]
      exclude_odd_zero_still = run_cli("generalize")
      assert_equal "exclude_odd_zero", exclude_odd_zero_still["domain"]
      refute_equal "exclude_positive_zero", exclude_odd_zero_still["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      not_neg_zero_path = File.join(dir, "not_include_neg_zero_spec.rb")
      File.write(not_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects negative and zero members" do
            expect(Tags.for(1)).not_to include(be_negative, be_zero)
          end
        end
      SPEC
      negative_or_zero = ->(member) { (member.respond_to?(:negative?) && member.negative?) || (member.respond_to?(:zero?) && member.zero?) }
      assert_equal true, [1].none?(&negative_or_zero)
      refute [-1].none?(&negative_or_zero)
      refute [0].none?(&negative_or_zero)
      refute [-1.0].none?(&negative_or_zero)
      refute [0.0].none?(&negative_or_zero)
      assert_equal true, [1.0].none?(&negative_or_zero)
      not_neg_zero_extract = run_cli("extract", "--spec", not_neg_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_neg_zero_extract["expectations"].first["execution_status"]
      not_neg_zero = run_cli("generalize")
      assert_equal "candidates_generated", not_neg_zero["status"]
      refute_equal "missing_example", not_neg_zero["status"]
      assert_equal "exclude_negative_zero", not_neg_zero["domain"]
      refute_equal "exclude_negative", not_neg_zero["domain"]
      refute_equal "exclude_zero", not_neg_zero["domain"]
      refute_equal "exclude_positive_zero", not_neg_zero["domain"]
      refute_equal "exclude_positive_negative", not_neg_zero["domain"]
      assert_equal ["no_negative_zero"], not_neg_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1]], not_neg_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1]], not_neg_zero["training_examples_checked"].map { |row| row["parity"] }
      not_neg_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil not_neg_zero_query["answer"]
      refute_equal [1], not_neg_zero_query["answer"]
      not_neg_zero_witness = run_cli("distinguish")
      assert_equal [1], not_neg_zero_witness["distinguishing_input"]
      refute_equal not_neg_zero_witness["output_a"], not_neg_zero_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_neg_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_neg_zero_replay["status"], not_neg_zero_replay.inspect
      assert_equal false, not_neg_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      not_neg_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_neg_zero_bad["status"], not_neg_zero_bad.inspect
      assert_equal [-1], not_neg_zero_bad.dig("counterexample", "observed")
      assert_equal false, not_neg_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      not_neg_zero_empty_path = File.join(dir, "not_include_neg_zero_empty_spec.rb")
      File.write(not_neg_zero_empty_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an empty array" do
            expect(Tags.for(1)).not_to include(be_zero, be_negative)
          end
        end
      SPEC
      not_neg_zero_empty_extract = run_cli("extract", "--spec", not_neg_zero_empty_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_neg_zero_empty_extract["expectations"].first["execution_status"]
      not_neg_zero_empty = run_cli("generalize")
      assert_equal "candidates_generated", not_neg_zero_empty["status"]
      assert_equal "exclude_negative_zero", not_neg_zero_empty["domain"]
      assert_equal [[]], not_neg_zero_empty["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, not_neg_zero_empty["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0]; end")
      not_neg_zero_float_path = File.join(dir, "not_include_neg_zero_float_spec.rb")
      File.write(not_neg_zero_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a positive float member" do
            expect(Tags.for(1)).not_to include(be_negative, be_zero)
          end
        end
      SPEC
      assert_equal true, [1.0].none?(&negative_or_zero)
      not_neg_zero_float_extract = run_cli("extract", "--spec", not_neg_zero_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_neg_zero_float_extract["expectations"].first["execution_status"]
      not_neg_zero_float = run_cli("generalize")
      assert_equal "candidates_generated", not_neg_zero_float["status"]
      assert_equal "exclude_negative_zero", not_neg_zero_float["domain"]
      assert_equal [[1.0]], not_neg_zero_float["training_examples_checked"].map { |row| row["observed"] }
      not_neg_zero_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", not_neg_zero_float_replay["status"], not_neg_zero_float_replay.inspect
      refute_equal "matched_on_probes", not_neg_zero_float_replay["status"]
      assert_equal false, not_neg_zero_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      zero_not_neg_zero_path = File.join(dir, "zero_not_include_neg_zero_spec.rb")
      File.write(zero_not_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no negative or zero members" do
            expect(Tags.for(1)).not_to include(be_negative, be_zero)
          end
        end
      SPEC
      zero_not_neg_zero_extract = run_cli("extract", "--spec", zero_not_neg_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_not_neg_zero_extract["expectations"].first["execution_status"]
      zero_not_neg_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_not_neg_zero["status"]
      assert_equal "missing_example", zero_not_neg_zero["status"]
      assert_equal false, zero_not_neg_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      exclude_negative_still_neg_zero_path = File.join(dir, "exclude_negative_still_neg_zero_spec.rb")
      File.write(exclude_negative_still_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows zero without a negative member" do
            expect(Tags.for(1)).not_to include(be_negative)
          end
        end
      SPEC
      exclude_negative_still_neg_zero_extract = run_cli("extract", "--spec", exclude_negative_still_neg_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_negative_still_neg_zero_extract["expectations"].first["execution_status"]
      exclude_negative_still_neg_zero = run_cli("generalize")
      assert_equal "exclude_negative", exclude_negative_still_neg_zero["domain"]
      refute_equal "exclude_negative_zero", exclude_negative_still_neg_zero["domain"]

      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      exclude_pos_zero_still_path = File.join(dir, "exclude_pos_zero_still_spec.rb")
      File.write(exclude_pos_zero_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows negative members without positive or zero members" do
            expect(Tags.for(1)).not_to include(be_positive, be_zero)
          end
        end
      SPEC
      exclude_pos_zero_still_extract = run_cli("extract", "--spec", exclude_pos_zero_still_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_pos_zero_still_extract["expectations"].first["execution_status"]
      exclude_pos_zero_still = run_cli("generalize")
      assert_equal "exclude_positive_zero", exclude_pos_zero_still["domain"]
      refute_equal "exclude_negative_zero", exclude_pos_zero_still["domain"]

      File.write(impl, "class Tags; def self.for(code) = [-2]; end")
      not_odd_pos_path = File.join(dir, "not_include_odd_pos_spec.rb")
      File.write(not_odd_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects odd and positive members" do
            expect(Tags.for(1)).not_to include(be_odd, be_positive)
          end
        end
      SPEC
      odd_or_positive = ->(member) { (member.respond_to?(:odd?) && member.odd?) || (member.respond_to?(:positive?) && member.positive?) }
      assert_equal true, [-2].none?(&odd_or_positive)
      refute [1].none?(&odd_or_positive)
      refute [2].none?(&odd_or_positive)
      refute [-1].none?(&odd_or_positive)
      refute [1.0].none?(&odd_or_positive)
      refute [2.0].none?(&odd_or_positive)
      assert_equal true, [-1.0].none?(&odd_or_positive)
      assert_equal true, [0].none?(&odd_or_positive)
      not_odd_pos_extract = run_cli("extract", "--spec", not_odd_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_pos_extract["expectations"].first["execution_status"]
      not_odd_pos = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_pos["status"]
      refute_equal "missing_example", not_odd_pos["status"]
      assert_equal "exclude_odd_positive", not_odd_pos["domain"]
      refute_equal "exclude_odd", not_odd_pos["domain"]
      refute_equal "exclude_positive", not_odd_pos["domain"]
      refute_equal "exclude_negative_zero", not_odd_pos["domain"]
      refute_equal "exclude_odd_even", not_odd_pos["domain"]
      assert_equal ["no_odd_positive"], not_odd_pos["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-2]], not_odd_pos["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[-2]], not_odd_pos["training_examples_checked"].map { |row| row["parity"] }
      not_odd_pos_query = run_cli("ask", "--input", "[1]")
      assert_nil not_odd_pos_query["answer"]
      refute_equal [-2], not_odd_pos_query["answer"]
      not_odd_pos_witness = run_cli("distinguish")
      assert_equal [1], not_odd_pos_witness["distinguishing_input"]
      refute_equal not_odd_pos_witness["output_a"], not_odd_pos_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_odd_pos_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_odd_pos_replay["status"], not_odd_pos_replay.inspect
      assert_equal false, not_odd_pos_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      not_odd_pos_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_odd_pos_bad["status"], not_odd_pos_bad.inspect
      assert_equal [1], not_odd_pos_bad.dig("counterexample", "observed")
      assert_equal false, not_odd_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      not_odd_pos_empty_path = File.join(dir, "not_include_odd_pos_empty_spec.rb")
      File.write(not_odd_pos_empty_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an empty array" do
            expect(Tags.for(1)).not_to include(be_positive, be_odd)
          end
        end
      SPEC
      not_odd_pos_empty_extract = run_cli("extract", "--spec", not_odd_pos_empty_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_pos_empty_extract["expectations"].first["execution_status"]
      not_odd_pos_empty = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_pos_empty["status"]
      assert_equal "exclude_odd_positive", not_odd_pos_empty["domain"]
      assert_equal [[]], not_odd_pos_empty["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, not_odd_pos_empty["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1.0]; end")
      not_odd_pos_float_path = File.join(dir, "not_include_odd_pos_float_spec.rb")
      File.write(not_odd_pos_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a negative float member" do
            expect(Tags.for(1)).not_to include(be_odd, be_positive)
          end
        end
      SPEC
      assert_equal true, [-1.0].none?(&odd_or_positive)
      not_odd_pos_float_extract = run_cli("extract", "--spec", not_odd_pos_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_pos_float_extract["expectations"].first["execution_status"]
      not_odd_pos_float = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_pos_float["status"]
      assert_equal "exclude_odd_positive", not_odd_pos_float["domain"]
      assert_equal [[-1.0]], not_odd_pos_float["training_examples_checked"].map { |row| row["observed"] }
      not_odd_pos_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", not_odd_pos_float_replay["status"], not_odd_pos_float_replay.inspect
      refute_equal "matched_on_probes", not_odd_pos_float_replay["status"]
      assert_equal false, not_odd_pos_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      odd_not_odd_pos_path = File.join(dir, "odd_not_include_odd_pos_spec.rb")
      File.write(odd_not_odd_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no odd or positive members" do
            expect(Tags.for(1)).not_to include(be_odd, be_positive)
          end
        end
      SPEC
      odd_not_odd_pos_extract = run_cli("extract", "--spec", odd_not_odd_pos_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", odd_not_odd_pos_extract["expectations"].first["execution_status"]
      odd_not_odd_pos = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", odd_not_odd_pos["status"]
      assert_equal "missing_example", odd_not_odd_pos["status"]
      assert_equal false, odd_not_odd_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2]; end")
      exclude_odd_still_odd_pos_path = File.join(dir, "exclude_odd_still_odd_pos_spec.rb")
      File.write(exclude_odd_still_odd_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows even members without an odd member" do
            expect(Tags.for(1)).not_to include(be_odd)
          end
        end
      SPEC
      exclude_odd_still_odd_pos_extract = run_cli("extract", "--spec", exclude_odd_still_odd_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_odd_still_odd_pos_extract["expectations"].first["execution_status"]
      exclude_odd_still_odd_pos = run_cli("generalize")
      assert_equal "exclude_odd", exclude_odd_still_odd_pos["domain"]
      refute_equal "exclude_odd_positive", exclude_odd_still_odd_pos["domain"]

      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      exclude_positive_still_odd_pos_path = File.join(dir, "exclude_positive_still_odd_pos_spec.rb")
      File.write(exclude_positive_still_odd_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows negative members without a positive member" do
            expect(Tags.for(1)).not_to include(be_positive)
          end
        end
      SPEC
      exclude_positive_still_odd_pos_extract = run_cli("extract", "--spec", exclude_positive_still_odd_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_positive_still_odd_pos_extract["expectations"].first["execution_status"]
      exclude_positive_still_odd_pos = run_cli("generalize")
      assert_equal "exclude_positive", exclude_positive_still_odd_pos["domain"]
      refute_equal "exclude_odd_positive", exclude_positive_still_odd_pos["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_odd_pos_still_path = File.join(dir, "include_odd_pos_still_spec.rb")
      File.write(include_odd_pos_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still leaves include odd and positive unspecified" do
            expect(Tags.for(1)).to include(be_odd, be_positive)
          end
        end
      SPEC
      include_odd_pos_still_extract = run_cli("extract", "--spec", include_odd_pos_still_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_pos_still_extract["expectations"].first["execution_status"]
      include_odd_pos_still = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_odd_pos_still["status"]
      refute_equal "exclude_odd_positive", include_odd_pos_still["domain"]
      assert_equal false, include_odd_pos_still["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2]; end")
      not_odd_neg_path = File.join(dir, "not_include_odd_neg_spec.rb")
      File.write(not_odd_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects odd and negative members" do
            expect(Tags.for(1)).not_to include(be_odd, be_negative)
          end
        end
      SPEC
      odd_or_negative = ->(member) { (member.respond_to?(:odd?) && member.odd?) || (member.respond_to?(:negative?) && member.negative?) }
      assert_equal true, [2].none?(&odd_or_negative)
      refute [1].none?(&odd_or_negative)
      refute [-1].none?(&odd_or_negative)
      refute [-2].none?(&odd_or_negative)
      refute [-1.0].none?(&odd_or_negative)
      assert_equal true, [1.0].none?(&odd_or_negative)
      assert_equal true, [0].none?(&odd_or_negative)
      not_odd_neg_extract = run_cli("extract", "--spec", not_odd_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_neg_extract["expectations"].first["execution_status"]
      not_odd_neg = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_neg["status"]
      refute_equal "missing_example", not_odd_neg["status"]
      assert_equal "exclude_odd_negative", not_odd_neg["domain"]
      refute_equal "exclude_odd", not_odd_neg["domain"]
      refute_equal "exclude_negative", not_odd_neg["domain"]
      refute_equal "exclude_odd_positive", not_odd_neg["domain"]
      refute_equal "exclude_odd_even", not_odd_neg["domain"]
      assert_equal ["no_odd_negative"], not_odd_neg["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[2]], not_odd_neg["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[2]], not_odd_neg["training_examples_checked"].map { |row| row["parity"] }
      not_odd_neg_query = run_cli("ask", "--input", "[1]")
      assert_nil not_odd_neg_query["answer"]
      refute_equal [2], not_odd_neg_query["answer"]
      not_odd_neg_witness = run_cli("distinguish")
      assert_equal [1], not_odd_neg_witness["distinguishing_input"]
      refute_equal not_odd_neg_witness["output_a"], not_odd_neg_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_odd_neg_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_odd_neg_replay["status"], not_odd_neg_replay.inspect
      assert_equal false, not_odd_neg_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      not_odd_neg_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_odd_neg_bad["status"], not_odd_neg_bad.inspect
      assert_equal [-1], not_odd_neg_bad.dig("counterexample", "observed")
      assert_equal false, not_odd_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      not_odd_neg_empty_path = File.join(dir, "not_include_odd_neg_empty_spec.rb")
      File.write(not_odd_neg_empty_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an empty array" do
            expect(Tags.for(1)).not_to include(be_negative, be_odd)
          end
        end
      SPEC
      not_odd_neg_empty_extract = run_cli("extract", "--spec", not_odd_neg_empty_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_neg_empty_extract["expectations"].first["execution_status"]
      not_odd_neg_empty = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_neg_empty["status"]
      assert_equal "exclude_odd_negative", not_odd_neg_empty["domain"]
      assert_equal [[]], not_odd_neg_empty["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, not_odd_neg_empty["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0]; end")
      not_odd_neg_float_path = File.join(dir, "not_include_odd_neg_float_spec.rb")
      File.write(not_odd_neg_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a positive float member" do
            expect(Tags.for(1)).not_to include(be_odd, be_negative)
          end
        end
      SPEC
      assert_equal true, [1.0].none?(&odd_or_negative)
      not_odd_neg_float_extract = run_cli("extract", "--spec", not_odd_neg_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_odd_neg_float_extract["expectations"].first["execution_status"]
      not_odd_neg_float = run_cli("generalize")
      assert_equal "candidates_generated", not_odd_neg_float["status"]
      assert_equal "exclude_odd_negative", not_odd_neg_float["domain"]
      assert_equal [[1.0]], not_odd_neg_float["training_examples_checked"].map { |row| row["observed"] }
      not_odd_neg_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", not_odd_neg_float_replay["status"], not_odd_neg_float_replay.inspect
      refute_equal "matched_on_probes", not_odd_neg_float_replay["status"]
      assert_equal false, not_odd_neg_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      neg_not_odd_neg_path = File.join(dir, "neg_not_include_odd_neg_spec.rb")
      File.write(neg_not_odd_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no odd or negative members" do
            expect(Tags.for(1)).not_to include(be_odd, be_negative)
          end
        end
      SPEC
      neg_not_odd_neg_extract = run_cli("extract", "--spec", neg_not_odd_neg_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", neg_not_odd_neg_extract["expectations"].first["execution_status"]
      neg_not_odd_neg = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", neg_not_odd_neg["status"]
      assert_equal "missing_example", neg_not_odd_neg["status"]
      assert_equal false, neg_not_odd_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2]; end")
      exclude_odd_still_odd_neg_path = File.join(dir, "exclude_odd_still_odd_neg_spec.rb")
      File.write(exclude_odd_still_odd_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows even members without an odd member" do
            expect(Tags.for(1)).not_to include(be_odd)
          end
        end
      SPEC
      exclude_odd_still_odd_neg_extract = run_cli("extract", "--spec", exclude_odd_still_odd_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_odd_still_odd_neg_extract["expectations"].first["execution_status"]
      exclude_odd_still_odd_neg = run_cli("generalize")
      assert_equal "exclude_odd", exclude_odd_still_odd_neg["domain"]
      refute_equal "exclude_odd_negative", exclude_odd_still_odd_neg["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      exclude_negative_still_odd_neg_path = File.join(dir, "exclude_negative_still_odd_neg_spec.rb")
      File.write(exclude_negative_still_odd_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows positive members without a negative member" do
            expect(Tags.for(1)).not_to include(be_negative)
          end
        end
      SPEC
      exclude_negative_still_odd_neg_extract = run_cli("extract", "--spec", exclude_negative_still_odd_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_negative_still_odd_neg_extract["expectations"].first["execution_status"]
      exclude_negative_still_odd_neg = run_cli("generalize")
      assert_equal "exclude_negative", exclude_negative_still_odd_neg["domain"]
      refute_equal "exclude_odd_negative", exclude_negative_still_odd_neg["domain"]

      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      not_even_pos_path = File.join(dir, "not_include_even_pos_spec.rb")
      File.write(not_even_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects even and positive members" do
            expect(Tags.for(1)).not_to include(be_even, be_positive)
          end
        end
      SPEC
      even_or_positive = ->(member) { (member.respond_to?(:even?) && member.even?) || (member.respond_to?(:positive?) && member.positive?) }
      assert_equal true, [-1].none?(&even_or_positive)
      refute [0].none?(&even_or_positive)
      refute [1].none?(&even_or_positive)
      refute [2].none?(&even_or_positive)
      refute [-2].none?(&even_or_positive)
      refute [1.0].none?(&even_or_positive)
      refute [2.0].none?(&even_or_positive)
      assert_equal true, [-1.0].none?(&even_or_positive)
      assert_equal true, [0.0].none?(&even_or_positive)
      not_even_pos_extract = run_cli("extract", "--spec", not_even_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_even_pos_extract["expectations"].first["execution_status"]
      not_even_pos = run_cli("generalize")
      assert_equal "candidates_generated", not_even_pos["status"]
      refute_equal "missing_example", not_even_pos["status"]
      assert_equal "exclude_even_positive", not_even_pos["domain"]
      refute_equal "exclude_even", not_even_pos["domain"]
      refute_equal "exclude_positive", not_even_pos["domain"]
      refute_equal "exclude_odd_positive", not_even_pos["domain"]
      refute_equal "exclude_even_zero", not_even_pos["domain"]
      assert_equal ["no_even_positive"], not_even_pos["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-1]], not_even_pos["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[-1]], not_even_pos["training_examples_checked"].map { |row| row["parity"] }
      not_even_pos_query = run_cli("ask", "--input", "[1]")
      assert_nil not_even_pos_query["answer"]
      refute_equal [-1], not_even_pos_query["answer"]
      not_even_pos_witness = run_cli("distinguish")
      assert_equal [1], not_even_pos_witness["distinguishing_input"]
      refute_equal not_even_pos_witness["output_a"], not_even_pos_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_even_pos_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_even_pos_replay["status"], not_even_pos_replay.inspect
      assert_equal false, not_even_pos_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      not_even_pos_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_even_pos_bad["status"], not_even_pos_bad.inspect
      assert_equal [0], not_even_pos_bad.dig("counterexample", "observed")
      assert_equal false, not_even_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      not_even_pos_empty_path = File.join(dir, "not_include_even_pos_empty_spec.rb")
      File.write(not_even_pos_empty_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an empty array" do
            expect(Tags.for(1)).not_to include(be_positive, be_even)
          end
        end
      SPEC
      not_even_pos_empty_extract = run_cli("extract", "--spec", not_even_pos_empty_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_even_pos_empty_extract["expectations"].first["execution_status"]
      not_even_pos_empty = run_cli("generalize")
      assert_equal "candidates_generated", not_even_pos_empty["status"]
      assert_equal "exclude_even_positive", not_even_pos_empty["domain"]
      assert_equal [[]], not_even_pos_empty["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, not_even_pos_empty["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1.0]; end")
      not_even_pos_float_path = File.join(dir, "not_include_even_pos_float_spec.rb")
      File.write(not_even_pos_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a negative float member" do
            expect(Tags.for(1)).not_to include(be_even, be_positive)
          end
        end
      SPEC
      assert_equal true, [-1.0].none?(&even_or_positive)
      not_even_pos_float_extract = run_cli("extract", "--spec", not_even_pos_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_even_pos_float_extract["expectations"].first["execution_status"]
      not_even_pos_float = run_cli("generalize")
      assert_equal "candidates_generated", not_even_pos_float["status"]
      assert_equal "exclude_even_positive", not_even_pos_float["domain"]
      assert_equal [[-1.0]], not_even_pos_float["training_examples_checked"].map { |row| row["observed"] }
      not_even_pos_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", not_even_pos_float_replay["status"], not_even_pos_float_replay.inspect
      refute_equal "matched_on_probes", not_even_pos_float_replay["status"]
      assert_equal false, not_even_pos_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      zero_not_even_pos_path = File.join(dir, "zero_not_include_even_pos_spec.rb")
      File.write(zero_not_even_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no even or positive members" do
            expect(Tags.for(1)).not_to include(be_even, be_positive)
          end
        end
      SPEC
      zero_not_even_pos_extract = run_cli("extract", "--spec", zero_not_even_pos_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_not_even_pos_extract["expectations"].first["execution_status"]
      zero_not_even_pos = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_not_even_pos["status"]
      assert_equal "missing_example", zero_not_even_pos["status"]
      assert_equal false, zero_not_even_pos["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      exclude_even_still_even_pos_path = File.join(dir, "exclude_even_still_even_pos_spec.rb")
      File.write(exclude_even_still_even_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows odd members without an even member" do
            expect(Tags.for(1)).not_to include(be_even)
          end
        end
      SPEC
      exclude_even_still_even_pos_extract = run_cli("extract", "--spec", exclude_even_still_even_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_even_still_even_pos_extract["expectations"].first["execution_status"]
      exclude_even_still_even_pos = run_cli("generalize")
      assert_equal "exclude_even", exclude_even_still_even_pos["domain"]
      refute_equal "exclude_even_positive", exclude_even_still_even_pos["domain"]

      File.write(impl, "class Tags; def self.for(code) = [-2]; end")
      exclude_positive_still_even_pos_path = File.join(dir, "exclude_positive_still_even_pos_spec.rb")
      File.write(exclude_positive_still_even_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows negative members without a positive member" do
            expect(Tags.for(1)).not_to include(be_positive)
          end
        end
      SPEC
      exclude_positive_still_even_pos_extract = run_cli("extract", "--spec", exclude_positive_still_even_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_positive_still_even_pos_extract["expectations"].first["execution_status"]
      exclude_positive_still_even_pos = run_cli("generalize")
      assert_equal "exclude_positive", exclude_positive_still_even_pos["domain"]
      refute_equal "exclude_even_positive", exclude_positive_still_even_pos["domain"]

      File.write(impl, "class Tags; def self.for(code) = [-2]; end")
      exclude_odd_pos_still_even_pos_path = File.join(dir, "exclude_odd_pos_still_even_pos_spec.rb")
      File.write(exclude_odd_pos_still_even_pos_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows negative even members without odd or positive members" do
            expect(Tags.for(1)).not_to include(be_odd, be_positive)
          end
        end
      SPEC
      exclude_odd_pos_still_even_pos_extract = run_cli("extract", "--spec", exclude_odd_pos_still_even_pos_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_odd_pos_still_even_pos_extract["expectations"].first["execution_status"]
      exclude_odd_pos_still_even_pos = run_cli("generalize")
      assert_equal "exclude_odd_positive", exclude_odd_pos_still_even_pos["domain"]
      refute_equal "exclude_even_positive", exclude_odd_pos_still_even_pos["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      not_even_neg_path = File.join(dir, "not_include_even_neg_spec.rb")
      File.write(not_even_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects even and negative members" do
            expect(Tags.for(1)).not_to include(be_even, be_negative)
          end
        end
      SPEC
      even_or_negative = ->(member) { (member.respond_to?(:even?) && member.even?) || (member.respond_to?(:negative?) && member.negative?) }
      assert_equal true, [1].none?(&even_or_negative)
      refute [0].none?(&even_or_negative)
      refute [2].none?(&even_or_negative)
      refute [-1].none?(&even_or_negative)
      refute [-2].none?(&even_or_negative)
      refute [-1.0].none?(&even_or_negative)
      assert_equal true, [1.0].none?(&even_or_negative)
      assert_equal true, [2.0].none?(&even_or_negative)
      assert_equal true, [0.0].none?(&even_or_negative)
      not_even_neg_extract = run_cli("extract", "--spec", not_even_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_even_neg_extract["expectations"].first["execution_status"]
      not_even_neg = run_cli("generalize")
      assert_equal "candidates_generated", not_even_neg["status"]
      refute_equal "missing_example", not_even_neg["status"]
      assert_equal "exclude_even_negative", not_even_neg["domain"]
      refute_equal "exclude_even", not_even_neg["domain"]
      refute_equal "exclude_negative", not_even_neg["domain"]
      refute_equal "exclude_odd_negative", not_even_neg["domain"]
      refute_equal "exclude_even_positive", not_even_neg["domain"]
      assert_equal ["no_even_negative"], not_even_neg["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1]], not_even_neg["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1]], not_even_neg["training_examples_checked"].map { |row| row["parity"] }
      not_even_neg_query = run_cli("ask", "--input", "[1]")
      assert_nil not_even_neg_query["answer"]
      refute_equal [1], not_even_neg_query["answer"]
      not_even_neg_witness = run_cli("distinguish")
      assert_equal [1], not_even_neg_witness["distinguishing_input"]
      refute_equal not_even_neg_witness["output_a"], not_even_neg_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      not_even_neg_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", not_even_neg_replay["status"], not_even_neg_replay.inspect
      assert_equal false, not_even_neg_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      not_even_neg_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", not_even_neg_bad["status"], not_even_neg_bad.inspect
      assert_equal [0], not_even_neg_bad.dig("counterexample", "observed")
      assert_equal false, not_even_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = []; end")
      not_even_neg_empty_path = File.join(dir, "not_include_even_neg_empty_spec.rb")
      File.write(not_even_neg_empty_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an empty array" do
            expect(Tags.for(1)).not_to include(be_negative, be_even)
          end
        end
      SPEC
      not_even_neg_empty_extract = run_cli("extract", "--spec", not_even_neg_empty_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_even_neg_empty_extract["expectations"].first["execution_status"]
      not_even_neg_empty = run_cli("generalize")
      assert_equal "candidates_generated", not_even_neg_empty["status"]
      assert_equal "exclude_even_negative", not_even_neg_empty["domain"]
      assert_equal [[]], not_even_neg_empty["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, not_even_neg_empty["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0]; end")
      not_even_neg_float_path = File.join(dir, "not_include_even_neg_float_spec.rb")
      File.write(not_even_neg_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a positive float member" do
            expect(Tags.for(1)).not_to include(be_even, be_negative)
          end
        end
      SPEC
      assert_equal true, [1.0].none?(&even_or_negative)
      not_even_neg_float_extract = run_cli("extract", "--spec", not_even_neg_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_even_neg_float_extract["expectations"].first["execution_status"]
      not_even_neg_float = run_cli("generalize")
      assert_equal "candidates_generated", not_even_neg_float["status"]
      assert_equal "exclude_even_negative", not_even_neg_float["domain"]
      assert_equal [[1.0]], not_even_neg_float["training_examples_checked"].map { |row| row["observed"] }
      not_even_neg_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", not_even_neg_float_replay["status"], not_even_neg_float_replay.inspect
      refute_equal "matched_on_probes", not_even_neg_float_replay["status"]
      assert_equal false, not_even_neg_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      zero_not_even_neg_path = File.join(dir, "zero_not_include_even_neg_spec.rb")
      File.write(zero_not_even_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims no even or negative members" do
            expect(Tags.for(1)).not_to include(be_even, be_negative)
          end
        end
      SPEC
      zero_not_even_neg_extract = run_cli("extract", "--spec", zero_not_even_neg_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", zero_not_even_neg_extract["expectations"].first["execution_status"]
      zero_not_even_neg = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", zero_not_even_neg["status"]
      assert_equal "missing_example", zero_not_even_neg["status"]
      assert_equal false, zero_not_even_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      exclude_even_still_even_neg_path = File.join(dir, "exclude_even_still_even_neg_spec.rb")
      File.write(exclude_even_still_even_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows odd members without an even member" do
            expect(Tags.for(1)).not_to include(be_even)
          end
        end
      SPEC
      exclude_even_still_even_neg_extract = run_cli("extract", "--spec", exclude_even_still_even_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_even_still_even_neg_extract["expectations"].first["execution_status"]
      exclude_even_still_even_neg = run_cli("generalize")
      assert_equal "exclude_even", exclude_even_still_even_neg["domain"]
      refute_equal "exclude_even_negative", exclude_even_still_even_neg["domain"]

      File.write(impl, "class Tags; def self.for(code) = [2]; end")
      exclude_negative_still_even_neg_path = File.join(dir, "exclude_negative_still_even_neg_spec.rb")
      File.write(exclude_negative_still_even_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows even members without a negative member" do
            expect(Tags.for(1)).not_to include(be_negative)
          end
        end
      SPEC
      exclude_negative_still_even_neg_extract = run_cli("extract", "--spec", exclude_negative_still_even_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_negative_still_even_neg_extract["expectations"].first["execution_status"]
      exclude_negative_still_even_neg = run_cli("generalize")
      assert_equal "exclude_negative", exclude_negative_still_even_neg["domain"]
      refute_equal "exclude_even_negative", exclude_negative_still_even_neg["domain"]

      File.write(impl, "class Tags; def self.for(code) = [2]; end")
      exclude_odd_neg_still_even_neg_path = File.join(dir, "exclude_odd_neg_still_even_neg_spec.rb")
      File.write(exclude_odd_neg_still_even_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still allows positive even members without odd or negative members" do
            expect(Tags.for(1)).not_to include(be_odd, be_negative)
          end
        end
      SPEC
      exclude_odd_neg_still_even_neg_extract = run_cli("extract", "--spec", exclude_odd_neg_still_even_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", exclude_odd_neg_still_even_neg_extract["expectations"].first["execution_status"]
      exclude_odd_neg_still_even_neg = run_cli("generalize")
      assert_equal "exclude_odd_negative", exclude_odd_neg_still_even_neg["domain"]
      refute_equal "exclude_even_negative", exclude_odd_neg_still_even_neg["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, -1]; end")
      include_pos_neg_path = File.join(dir, "include_pos_neg_spec.rb")
      File.write(include_pos_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a positive member and a negative member" do
            expect(Tags.for(1)).to include(be_positive, be_negative)
          end
        end
      SPEC
      positive_and_negative = ->(values) { values.any? { |member| member.respond_to?(:positive?) && member.positive? } && values.any? { |member| member.respond_to?(:negative?) && member.negative? } }
      assert_equal true, positive_and_negative.call([1, -1])
      refute positive_and_negative.call([1])
      refute positive_and_negative.call([])
      refute positive_and_negative.call([0])
      assert_equal true, positive_and_negative.call([1.0, -1.0])
      include_pos_neg_extract = run_cli("extract", "--spec", include_pos_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_neg_extract["expectations"].first["execution_status"]
      include_pos_neg = run_cli("generalize")
      assert_equal "candidates_generated", include_pos_neg["status"]
      refute_equal "missing_example", include_pos_neg["status"]
      assert_equal "include_positive_negative", include_pos_neg["domain"]
      refute_equal "include_odd_even", include_pos_neg["domain"]
      refute_equal "include_positive", include_pos_neg["domain"]
      refute_equal "include_negative", include_pos_neg["domain"]
      refute_equal "contain_positive_negative", include_pos_neg["domain"]
      assert_equal ["positive_negative"], include_pos_neg["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, -1]], include_pos_neg["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, -1]], include_pos_neg["training_examples_checked"].map { |row| row["parity"] }
      include_pos_neg_query = run_cli("ask", "--input", "[1]")
      assert_nil include_pos_neg_query["answer"]
      refute_equal [1, -1], include_pos_neg_query["answer"]
      include_pos_neg_witness = run_cli("distinguish")
      assert_equal [1], include_pos_neg_witness["distinguishing_input"]
      refute_equal include_pos_neg_witness["output_a"], include_pos_neg_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      include_pos_neg_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_pos_neg_replay["status"], include_pos_neg_replay.inspect
      assert_equal false, include_pos_neg_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_pos_neg_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_pos_neg_bad["status"], include_pos_neg_bad.inspect
      assert_equal [1], include_pos_neg_bad.dig("counterexample", "observed")
      assert_equal false, include_pos_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, 1, 0]; end")
      include_pos_neg_rev_path = File.join(dir, "include_pos_neg_rev_spec.rb")
      File.write(include_pos_neg_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_negative, be_positive)
          end
        end
      SPEC
      include_pos_neg_rev_extract = run_cli("extract", "--spec", include_pos_neg_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_neg_rev_extract["expectations"].first["execution_status"]
      include_pos_neg_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_pos_neg_rev["status"]
      assert_equal "include_positive_negative", include_pos_neg_rev["domain"]
      assert_equal [[-1, 1, 0]], include_pos_neg_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, include_pos_neg_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, -1.0]; end")
      include_pos_neg_float_path = File.join(dir, "include_pos_neg_float_spec.rb")
      File.write(include_pos_neg_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows positive and negative float members" do
            expect(Tags.for(1)).to include(be_positive, be_negative)
          end
        end
      SPEC
      include_pos_neg_float_extract = run_cli("extract", "--spec", include_pos_neg_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_neg_float_extract["expectations"].first["execution_status"]
      include_pos_neg_float = run_cli("generalize")
      assert_equal "candidates_generated", include_pos_neg_float["status"]
      assert_equal "include_positive_negative", include_pos_neg_float["domain"]
      assert_equal [[1.0, -1.0]], include_pos_neg_float["training_examples_checked"].map { |row| row["observed"] }
      include_pos_neg_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_pos_neg_float_replay["status"], include_pos_neg_float_replay.inspect
      refute_equal "matched_on_probes", include_pos_neg_float_replay["status"]
      assert_equal false, include_pos_neg_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      failed_include_pos_neg_path = File.join(dir, "failed_include_pos_neg_spec.rb")
      File.write(failed_include_pos_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims a positive member and a negative member" do
            expect(Tags.for(1)).to include(be_positive, be_negative)
          end
        end
      SPEC
      failed_include_pos_neg_extract = run_cli("extract", "--spec", failed_include_pos_neg_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_include_pos_neg_extract["expectations"].first["execution_status"]
      failed_include_pos_neg = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_include_pos_neg["status"]
      assert_equal "missing_example", failed_include_pos_neg["status"]
      assert_equal false, failed_include_pos_neg["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      include_odd_even_still_pos_neg_path = File.join(dir, "include_odd_even_still_pos_neg_spec.rb")
      File.write(include_odd_even_still_pos_neg_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still includes an odd member and an even member" do
            expect(Tags.for(1)).to include(be_odd, be_even)
          end
        end
      SPEC
      include_odd_even_still_pos_neg_extract = run_cli("extract", "--spec", include_odd_even_still_pos_neg_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_even_still_pos_neg_extract["expectations"].first["execution_status"]
      include_odd_even_still_pos_neg = run_cli("generalize")
      assert_equal "include_odd_even", include_odd_even_still_pos_neg["domain"]
      refute_equal "include_positive_negative", include_odd_even_still_pos_neg["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_odd_pos_still_path = File.join(dir, "include_odd_pos_still_spec.rb")
      File.write(include_odd_pos_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "stays unspecified when one member can satisfy both matchers" do
            expect(Tags.for(1)).to include(be_odd, be_positive)
          end
        end
      SPEC
      include_odd_pos_still_extract = run_cli("extract", "--spec", include_odd_pos_still_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_pos_still_extract["expectations"].first["execution_status"]
      include_odd_pos_still = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_odd_pos_still["status"]
      refute_equal "include_positive_negative", include_odd_pos_still["domain"]
      assert_equal "missing_example", include_odd_pos_still["status"]
      assert_equal false, include_odd_pos_still["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      include_odd_zero_path = File.join(dir, "include_odd_zero_spec.rb")
      File.write(include_odd_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member and a zero member" do
            expect(Tags.for(1)).to include(be_odd, be_zero)
          end
        end
      SPEC
      odd_and_zero = ->(values) { values.any? { |member| member.respond_to?(:odd?) && member.odd? } && values.any? { |member| member.respond_to?(:zero?) && member.zero? } }
      assert_equal true, odd_and_zero.call([1, 0])
      assert_equal true, odd_and_zero.call([-1, 0])
      assert_equal true, odd_and_zero.call([1, 0.0])
      refute odd_and_zero.call([1])
      refute odd_and_zero.call([0])
      refute odd_and_zero.call([1.0, 0])
      include_odd_zero_extract = run_cli("extract", "--spec", include_odd_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_zero_extract["expectations"].first["execution_status"]
      include_odd_zero = run_cli("generalize")
      assert_equal "candidates_generated", include_odd_zero["status"]
      refute_equal "missing_example", include_odd_zero["status"]
      assert_equal "include_odd_zero", include_odd_zero["domain"]
      refute_equal "include_odd", include_odd_zero["domain"]
      refute_equal "include_zero", include_odd_zero["domain"]
      refute_equal "include_positive_negative", include_odd_zero["domain"]
      refute_equal "contain_odd_zero", include_odd_zero["domain"]
      assert_equal ["odd_zero"], include_odd_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 0]], include_odd_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 0]], include_odd_zero["training_examples_checked"].map { |row| row["parity"] }
      include_odd_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil include_odd_zero_query["answer"]
      refute_equal [1, 0], include_odd_zero_query["answer"]
      include_odd_zero_witness = run_cli("distinguish")
      assert_equal [1], include_odd_zero_witness["distinguishing_input"]
      refute_equal include_odd_zero_witness["output_a"], include_odd_zero_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      include_odd_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_odd_zero_replay["status"], include_odd_zero_replay.inspect
      assert_equal false, include_odd_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      include_odd_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_odd_zero_bad["status"], include_odd_zero_bad.inspect
      assert_equal [1], include_odd_zero_bad.dig("counterexample", "observed")
      assert_equal false, include_odd_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, -1]; end")
      include_odd_zero_rev_path = File.join(dir, "include_odd_zero_rev_spec.rb")
      File.write(include_odd_zero_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and a negative odd member" do
            expect(Tags.for(1)).to include(be_zero, be_odd)
          end
        end
      SPEC
      include_odd_zero_rev_extract = run_cli("extract", "--spec", include_odd_zero_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_zero_rev_extract["expectations"].first["execution_status"]
      include_odd_zero_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_odd_zero_rev["status"]
      assert_equal "include_odd_zero", include_odd_zero_rev["domain"]
      assert_equal [[0, -1]], include_odd_zero_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, include_odd_zero_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0.0]; end")
      include_odd_zero_float_path = File.join(dir, "include_odd_zero_float_spec.rb")
      File.write(include_odd_zero_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a float zero member" do
            expect(Tags.for(1)).to include(be_odd, be_zero)
          end
        end
      SPEC
      include_odd_zero_float_extract = run_cli("extract", "--spec", include_odd_zero_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_zero_float_extract["expectations"].first["execution_status"]
      include_odd_zero_float = run_cli("generalize")
      assert_equal "candidates_generated", include_odd_zero_float["status"]
      assert_equal "include_odd_zero", include_odd_zero_float["domain"]
      assert_equal [[1, 0.0]], include_odd_zero_float["training_examples_checked"].map { |row| row["observed"] }
      include_odd_zero_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_odd_zero_float_replay["status"], include_odd_zero_float_replay.inspect
      refute_equal "matched_on_probes", include_odd_zero_float_replay["status"]
      assert_equal false, include_odd_zero_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      failed_include_odd_zero_path = File.join(dir, "failed_include_odd_zero_spec.rb")
      File.write(failed_include_odd_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an odd member and a zero member" do
            expect(Tags.for(1)).to include(be_odd, be_zero)
          end
        end
      SPEC
      failed_include_odd_zero_extract = run_cli("extract", "--spec", failed_include_odd_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_include_odd_zero_extract["expectations"].first["execution_status"]
      failed_include_odd_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_include_odd_zero["status"]
      assert_equal "missing_example", failed_include_odd_zero["status"]
      assert_equal false, failed_include_odd_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, -1]; end")
      include_pos_neg_still_odd_zero_path = File.join(dir, "include_pos_neg_still_odd_zero_spec.rb")
      File.write(include_pos_neg_still_odd_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still includes a positive member and a negative member" do
            expect(Tags.for(1)).to include(be_positive, be_negative)
          end
        end
      SPEC
      include_pos_neg_still_odd_zero_extract = run_cli("extract", "--spec", include_pos_neg_still_odd_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_neg_still_odd_zero_extract["expectations"].first["execution_status"]
      include_pos_neg_still_odd_zero = run_cli("generalize")
      assert_equal "include_positive_negative", include_pos_neg_still_odd_zero["domain"]
      refute_equal "include_odd_zero", include_pos_neg_still_odd_zero["domain"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      include_even_zero_still_path = File.join(dir, "include_even_zero_still_spec.rb")
      File.write(include_even_zero_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "stays unspecified when one member can satisfy both matchers" do
            expect(Tags.for(1)).to include(be_even, be_zero)
          end
        end
      SPEC
      include_even_zero_still_extract = run_cli("extract", "--spec", include_even_zero_still_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_even_zero_still_extract["expectations"].first["execution_status"]
      include_even_zero_still = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_even_zero_still["status"]
      refute_equal "include_odd_zero", include_even_zero_still["domain"]
      assert_equal "missing_example", include_even_zero_still["status"]
      assert_equal false, include_even_zero_still["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      include_pos_zero_path = File.join(dir, "include_pos_zero_spec.rb")
      File.write(include_pos_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a positive member and a zero member" do
            expect(Tags.for(1)).to include(be_positive, be_zero)
          end
        end
      SPEC
      positive_and_zero = ->(values) { values.any? { |member| member.respond_to?(:positive?) && member.positive? } && values.any? { |member| member.respond_to?(:zero?) && member.zero? } }
      assert_equal true, positive_and_zero.call([1, 0])
      assert_equal true, positive_and_zero.call([1.0, 0.0])
      assert_equal true, positive_and_zero.call([1, 0.0])
      refute positive_and_zero.call([1])
      refute positive_and_zero.call([0])
      refute positive_and_zero.call([-1, 0])
      include_pos_zero_extract = run_cli("extract", "--spec", include_pos_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_zero_extract["expectations"].first["execution_status"]
      include_pos_zero = run_cli("generalize")
      assert_equal "candidates_generated", include_pos_zero["status"]
      refute_equal "missing_example", include_pos_zero["status"]
      assert_equal "include_positive_zero", include_pos_zero["domain"]
      refute_equal "include_positive", include_pos_zero["domain"]
      refute_equal "include_zero", include_pos_zero["domain"]
      refute_equal "include_odd_zero", include_pos_zero["domain"]
      refute_equal "contain_positive_zero", include_pos_zero["domain"]
      assert_equal ["positive_zero"], include_pos_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 0]], include_pos_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 0]], include_pos_zero["training_examples_checked"].map { |row| row["parity"] }
      include_pos_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil include_pos_zero_query["answer"]
      refute_equal [1, 0], include_pos_zero_query["answer"]
      include_pos_zero_witness = run_cli("distinguish")
      assert_equal [1], include_pos_zero_witness["distinguishing_input"]
      refute_equal include_pos_zero_witness["output_a"], include_pos_zero_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      include_pos_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_pos_zero_replay["status"], include_pos_zero_replay.inspect
      assert_equal false, include_pos_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      include_pos_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_pos_zero_bad["status"], include_pos_zero_bad.inspect
      assert_equal [0], include_pos_zero_bad.dig("counterexample", "observed")
      assert_equal false, include_pos_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1, -1]; end")
      include_pos_zero_rev_path = File.join(dir, "include_pos_zero_rev_spec.rb")
      File.write(include_pos_zero_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_zero, be_positive)
          end
        end
      SPEC
      include_pos_zero_rev_extract = run_cli("extract", "--spec", include_pos_zero_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_zero_rev_extract["expectations"].first["execution_status"]
      include_pos_zero_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_pos_zero_rev["status"]
      assert_equal "include_positive_zero", include_pos_zero_rev["domain"]
      assert_equal [[0, 1, -1]], include_pos_zero_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, include_pos_zero_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, 0.0]; end")
      include_pos_zero_float_path = File.join(dir, "include_pos_zero_float_spec.rb")
      File.write(include_pos_zero_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows positive and zero float members" do
            expect(Tags.for(1)).to include(be_positive, be_zero)
          end
        end
      SPEC
      include_pos_zero_float_extract = run_cli("extract", "--spec", include_pos_zero_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_zero_float_extract["expectations"].first["execution_status"]
      include_pos_zero_float = run_cli("generalize")
      assert_equal "candidates_generated", include_pos_zero_float["status"]
      assert_equal "include_positive_zero", include_pos_zero_float["domain"]
      assert_equal [[1.0, 0.0]], include_pos_zero_float["training_examples_checked"].map { |row| row["observed"] }
      include_pos_zero_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_pos_zero_float_replay["status"], include_pos_zero_float_replay.inspect
      refute_equal "matched_on_probes", include_pos_zero_float_replay["status"]
      assert_equal false, include_pos_zero_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      failed_include_pos_zero_path = File.join(dir, "failed_include_pos_zero_spec.rb")
      File.write(failed_include_pos_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims a positive member and a zero member" do
            expect(Tags.for(1)).to include(be_positive, be_zero)
          end
        end
      SPEC
      failed_include_pos_zero_extract = run_cli("extract", "--spec", failed_include_pos_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_include_pos_zero_extract["expectations"].first["execution_status"]
      failed_include_pos_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_include_pos_zero["status"]
      assert_equal "missing_example", failed_include_pos_zero["status"]
      assert_equal false, failed_include_pos_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      include_odd_zero_still_pos_zero_path = File.join(dir, "include_odd_zero_still_pos_zero_spec.rb")
      File.write(include_odd_zero_still_pos_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still includes an odd member and a zero member" do
            expect(Tags.for(1)).to include(be_odd, be_zero)
          end
        end
      SPEC
      include_odd_zero_still_pos_zero_extract = run_cli("extract", "--spec", include_odd_zero_still_pos_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_zero_still_pos_zero_extract["expectations"].first["execution_status"]
      include_odd_zero_still_pos_zero = run_cli("generalize")
      assert_equal "include_odd_zero", include_odd_zero_still_pos_zero["domain"]
      refute_equal "include_positive_zero", include_odd_zero_still_pos_zero["domain"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      include_even_zero_still_pos_zero_path = File.join(dir, "include_even_zero_still_pos_zero_spec.rb")
      File.write(include_even_zero_still_pos_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "stays unspecified when one member can satisfy both matchers" do
            expect(Tags.for(1)).to include(be_even, be_zero)
          end
        end
      SPEC
      include_even_zero_still_pos_zero_extract = run_cli("extract", "--spec", include_even_zero_still_pos_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_even_zero_still_pos_zero_extract["expectations"].first["execution_status"]
      include_even_zero_still_pos_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_even_zero_still_pos_zero["status"]
      refute_equal "include_positive_zero", include_even_zero_still_pos_zero["domain"]
      assert_equal "missing_example", include_even_zero_still_pos_zero["status"]
      assert_equal false, include_even_zero_still_pos_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      include_odd_neg_still_path = File.join(dir, "include_odd_neg_still_spec.rb")
      File.write(include_odd_neg_still_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "stays unspecified when one member can satisfy both matchers" do
            expect(Tags.for(1)).to include(be_odd, be_negative)
          end
        end
      SPEC
      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      include_odd_neg_still_extract = run_cli("extract", "--spec", include_odd_neg_still_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_neg_still_extract["expectations"].first["execution_status"]
      include_odd_neg_still = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_odd_neg_still["status"]
      assert_equal "missing_example", include_odd_neg_still["status"]
      assert_equal false, include_odd_neg_still["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, 0]; end")
      include_neg_zero_path = File.join(dir, "include_neg_zero_spec.rb")
      File.write(include_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a negative member and a zero member" do
            expect(Tags.for(1)).to include(be_negative, be_zero)
          end
        end
      SPEC
      negative_and_zero = ->(values) { values.any? { |member| member.respond_to?(:negative?) && member.negative? } && values.any? { |member| member.respond_to?(:zero?) && member.zero? } }
      assert_equal true, negative_and_zero.call([-1, 0])
      assert_equal true, negative_and_zero.call([-1.0, 0.0])
      assert_equal true, negative_and_zero.call([-1, 0.0])
      refute negative_and_zero.call([-1])
      refute negative_and_zero.call([0])
      refute negative_and_zero.call([1, 0])
      include_neg_zero_extract = run_cli("extract", "--spec", include_neg_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_neg_zero_extract["expectations"].first["execution_status"]
      include_neg_zero = run_cli("generalize")
      assert_equal "candidates_generated", include_neg_zero["status"]
      refute_equal "missing_example", include_neg_zero["status"]
      assert_equal "include_negative_zero", include_neg_zero["domain"]
      refute_equal "include_negative", include_neg_zero["domain"]
      refute_equal "include_zero", include_neg_zero["domain"]
      refute_equal "include_positive_zero", include_neg_zero["domain"]
      refute_equal "contain_negative_zero", include_neg_zero["domain"]
      assert_equal ["negative_zero"], include_neg_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-1, 0]], include_neg_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[-1, 0]], include_neg_zero["training_examples_checked"].map { |row| row["parity"] }
      include_neg_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil include_neg_zero_query["answer"]
      refute_equal [-1, 0], include_neg_zero_query["answer"]
      include_neg_zero_witness = run_cli("distinguish")
      assert_equal [1], include_neg_zero_witness["distinguishing_input"]
      refute_equal include_neg_zero_witness["output_a"], include_neg_zero_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      include_neg_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_neg_zero_replay["status"], include_neg_zero_replay.inspect
      assert_equal false, include_neg_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      include_neg_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_neg_zero_bad["status"], include_neg_zero_bad.inspect
      assert_equal [0], include_neg_zero_bad.dig("counterexample", "observed")
      assert_equal false, include_neg_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, -1, 1]; end")
      include_neg_zero_rev_path = File.join(dir, "include_neg_zero_rev_spec.rb")
      File.write(include_neg_zero_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order and extra members" do
            expect(Tags.for(1)).to include(be_zero, be_negative)
          end
        end
      SPEC
      include_neg_zero_rev_extract = run_cli("extract", "--spec", include_neg_zero_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_neg_zero_rev_extract["expectations"].first["execution_status"]
      include_neg_zero_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_neg_zero_rev["status"]
      assert_equal "include_negative_zero", include_neg_zero_rev["domain"]
      assert_equal [[0, -1, 1]], include_neg_zero_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, include_neg_zero_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1.0, 0.0]; end")
      include_neg_zero_float_path = File.join(dir, "include_neg_zero_float_spec.rb")
      File.write(include_neg_zero_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows negative and zero float members" do
            expect(Tags.for(1)).to include(be_negative, be_zero)
          end
        end
      SPEC
      include_neg_zero_float_extract = run_cli("extract", "--spec", include_neg_zero_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_neg_zero_float_extract["expectations"].first["execution_status"]
      include_neg_zero_float = run_cli("generalize")
      assert_equal "candidates_generated", include_neg_zero_float["status"]
      assert_equal "include_negative_zero", include_neg_zero_float["domain"]
      assert_equal [[-1.0, 0.0]], include_neg_zero_float["training_examples_checked"].map { |row| row["observed"] }
      include_neg_zero_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_neg_zero_float_replay["status"], include_neg_zero_float_replay.inspect
      refute_equal "matched_on_probes", include_neg_zero_float_replay["status"]
      assert_equal false, include_neg_zero_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [0]; end")
      failed_include_neg_zero_path = File.join(dir, "failed_include_neg_zero_spec.rb")
      File.write(failed_include_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims a negative member and a zero member" do
            expect(Tags.for(1)).to include(be_negative, be_zero)
          end
        end
      SPEC
      failed_include_neg_zero_extract = run_cli("extract", "--spec", failed_include_neg_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_include_neg_zero_extract["expectations"].first["execution_status"]
      failed_include_neg_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_include_neg_zero["status"]
      assert_equal "missing_example", failed_include_neg_zero["status"]
      assert_equal false, failed_include_neg_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      include_pos_zero_still_neg_zero_path = File.join(dir, "include_pos_zero_still_neg_zero_spec.rb")
      File.write(include_pos_zero_still_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still includes a positive member and a zero member" do
            expect(Tags.for(1)).to include(be_positive, be_zero)
          end
        end
      SPEC
      include_pos_zero_still_neg_zero_extract = run_cli("extract", "--spec", include_pos_zero_still_neg_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_zero_still_neg_zero_extract["expectations"].first["execution_status"]
      include_pos_zero_still_neg_zero = run_cli("generalize")
      assert_equal "include_positive_zero", include_pos_zero_still_neg_zero["domain"]
      refute_equal "include_negative_zero", include_pos_zero_still_neg_zero["domain"]

      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      include_odd_neg_still_neg_zero_path = File.join(dir, "include_odd_neg_still_neg_zero_spec.rb")
      File.write(include_odd_neg_still_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "stays unspecified when one member can satisfy both matchers" do
            expect(Tags.for(1)).to include(be_odd, be_negative)
          end
        end
      SPEC
      include_odd_neg_still_neg_zero_extract = run_cli("extract", "--spec", include_odd_neg_still_neg_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_neg_still_neg_zero_extract["expectations"].first["execution_status"]
      include_odd_neg_still_neg_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", include_odd_neg_still_neg_zero["status"]
      refute_equal "include_negative_zero", include_odd_neg_still_neg_zero["domain"]
      assert_equal "missing_example", include_odd_neg_still_neg_zero["status"]
      assert_equal false, include_odd_neg_still_neg_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, -1, 0]; end")
      include_pos_neg_zero_path = File.join(dir, "include_pos_neg_zero_spec.rb")
      File.write(include_pos_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a positive member, a negative member, and a zero member" do
            expect(Tags.for(1)).to include(be_positive, be_negative, be_zero)
          end
        end
      SPEC
      pos_neg_and_zero = ->(values) { values.any? { |member| member.respond_to?(:positive?) && member.positive? } && values.any? { |member| member.respond_to?(:negative?) && member.negative? } && values.any? { |member| member.respond_to?(:zero?) && member.zero? } }
      assert_equal true, pos_neg_and_zero.call([1, -1, 0])
      assert_equal true, pos_neg_and_zero.call([1.0, -1.0, 0.0])
      refute pos_neg_and_zero.call([1, -1])
      refute pos_neg_and_zero.call([1, 0])
      refute pos_neg_and_zero.call([-1, 0])
      include_pos_neg_zero_extract = run_cli("extract", "--spec", include_pos_neg_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_neg_zero_extract["expectations"].first["execution_status"]
      include_pos_neg_zero = run_cli("generalize")
      assert_equal "candidates_generated", include_pos_neg_zero["status"]
      refute_equal "missing_example", include_pos_neg_zero["status"]
      assert_equal "include_positive_negative_zero", include_pos_neg_zero["domain"]
      refute_equal "include_positive_negative", include_pos_neg_zero["domain"]
      refute_equal "include_positive_zero", include_pos_neg_zero["domain"]
      refute_equal "include_negative_zero", include_pos_neg_zero["domain"]
      assert_equal ["positive_negative_zero"], include_pos_neg_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, -1, 0]], include_pos_neg_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, -1, 0]], include_pos_neg_zero["training_examples_checked"].map { |row| row["parity"] }
      include_pos_neg_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil include_pos_neg_zero_query["answer"]
      refute_equal [1, -1, 0], include_pos_neg_zero_query["answer"]
      include_pos_neg_zero_witness = run_cli("distinguish")
      assert_equal [1], include_pos_neg_zero_witness["distinguishing_input"]
      refute_equal include_pos_neg_zero_witness["output_a"], include_pos_neg_zero_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      include_pos_neg_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_pos_neg_zero_replay["status"], include_pos_neg_zero_replay.inspect
      assert_equal false, include_pos_neg_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, -1]; end")
      include_pos_neg_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_pos_neg_zero_bad["status"], include_pos_neg_zero_bad.inspect
      assert_equal [1, -1], include_pos_neg_zero_bad.dig("counterexample", "observed")
      assert_equal false, include_pos_neg_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, -1, 1]; end")
      include_pos_neg_zero_rev_path = File.join(dir, "include_pos_neg_zero_rev_spec.rb")
      File.write(include_pos_neg_zero_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order" do
            expect(Tags.for(1)).to include(be_zero, be_negative, be_positive)
          end
        end
      SPEC
      include_pos_neg_zero_rev_extract = run_cli("extract", "--spec", include_pos_neg_zero_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_neg_zero_rev_extract["expectations"].first["execution_status"]
      include_pos_neg_zero_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_pos_neg_zero_rev["status"]
      assert_equal "include_positive_negative_zero", include_pos_neg_zero_rev["domain"]
      assert_equal [[0, -1, 1]], include_pos_neg_zero_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, include_pos_neg_zero_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1.0, -1.0, 0.0]; end")
      include_pos_neg_zero_float_path = File.join(dir, "include_pos_neg_zero_float_spec.rb")
      File.write(include_pos_neg_zero_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows positive, negative, and zero float members" do
            expect(Tags.for(1)).to include(be_positive, be_negative, be_zero)
          end
        end
      SPEC
      include_pos_neg_zero_float_extract = run_cli("extract", "--spec", include_pos_neg_zero_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_neg_zero_float_extract["expectations"].first["execution_status"]
      include_pos_neg_zero_float = run_cli("generalize")
      assert_equal "candidates_generated", include_pos_neg_zero_float["status"]
      assert_equal "include_positive_negative_zero", include_pos_neg_zero_float["domain"]
      assert_equal [[1.0, -1.0, 0.0]], include_pos_neg_zero_float["training_examples_checked"].map { |row| row["observed"] }
      include_pos_neg_zero_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_pos_neg_zero_float_replay["status"], include_pos_neg_zero_float_replay.inspect
      refute_equal "matched_on_probes", include_pos_neg_zero_float_replay["status"]
      assert_equal false, include_pos_neg_zero_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [1, -1]; end")
      failed_include_pos_neg_zero_path = File.join(dir, "failed_include_pos_neg_zero_spec.rb")
      File.write(failed_include_pos_neg_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims a positive member, a negative member, and a zero member" do
            expect(Tags.for(1)).to include(be_positive, be_negative, be_zero)
          end
        end
      SPEC
      failed_include_pos_neg_zero_extract = run_cli("extract", "--spec", failed_include_pos_neg_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_include_pos_neg_zero_extract["expectations"].first["execution_status"]
      failed_include_pos_neg_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_include_pos_neg_zero["status"]
      assert_equal "missing_example", failed_include_pos_neg_zero["status"]
      assert_equal false, failed_include_pos_neg_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, -1]; end")
      include_pos_neg_still_three_path = File.join(dir, "include_pos_neg_still_three_spec.rb")
      File.write(include_pos_neg_still_three_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still includes a positive member and a negative member" do
            expect(Tags.for(1)).to include(be_positive, be_negative)
          end
        end
      SPEC
      include_pos_neg_still_three_extract = run_cli("extract", "--spec", include_pos_neg_still_three_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_neg_still_three_extract["expectations"].first["execution_status"]
      include_pos_neg_still_three = run_cli("generalize")
      assert_equal "include_positive_negative", include_pos_neg_still_three["domain"]
      refute_equal "include_positive_negative_zero", include_pos_neg_still_three["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      include_odd_even_zero_path = File.join(dir, "include_odd_even_zero_spec.rb")
      File.write(include_odd_even_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member, an even member, and a zero member" do
            expect(Tags.for(1)).to include(be_odd, be_even, be_zero)
          end
        end
      SPEC
      odd_even_and_zero = ->(values) { values.any? { |member| member.respond_to?(:odd?) && member.odd? } && values.any? { |member| member.respond_to?(:even?) && member.even? } && values.any? { |member| member.respond_to?(:zero?) && member.zero? } }
      assert_equal true, odd_even_and_zero.call([1, 0])
      assert_equal true, odd_even_and_zero.call([1, 2, 0.0])
      refute odd_even_and_zero.call([1, 0.0])
      refute odd_even_and_zero.call([1, 2])
      refute odd_even_and_zero.call([2, 0])
      include_odd_even_zero_extract = run_cli("extract", "--spec", include_odd_even_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_even_zero_extract["expectations"].first["execution_status"]
      include_odd_even_zero = run_cli("generalize")
      assert_equal "candidates_generated", include_odd_even_zero["status"]
      refute_equal "missing_example", include_odd_even_zero["status"]
      assert_equal "include_odd_even_zero", include_odd_even_zero["domain"]
      refute_equal "include_odd_even", include_odd_even_zero["domain"]
      refute_equal "include_odd_zero", include_odd_even_zero["domain"]
      refute_equal "include_positive_negative_zero", include_odd_even_zero["domain"]
      assert_equal ["odd_even_zero"], include_odd_even_zero["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 0]], include_odd_even_zero["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 0]], include_odd_even_zero["training_examples_checked"].map { |row| row["parity"] }
      include_odd_even_zero_query = run_cli("ask", "--input", "[1]")
      assert_nil include_odd_even_zero_query["answer"]
      refute_equal [1, 0], include_odd_even_zero_query["answer"]
      include_odd_even_zero_witness = run_cli("distinguish")
      assert_equal [1], include_odd_even_zero_witness["distinguishing_input"]
      refute_equal include_odd_even_zero_witness["output_a"], include_odd_even_zero_witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      include_odd_even_zero_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", include_odd_even_zero_replay["status"], include_odd_even_zero_replay.inspect
      assert_equal false, include_odd_even_zero_replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      include_odd_even_zero_bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", include_odd_even_zero_bad["status"], include_odd_even_zero_bad.inspect
      assert_equal [1, 2], include_odd_even_zero_bad.dig("counterexample", "observed")
      assert_equal false, include_odd_even_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      include_odd_even_zero_rev_path = File.join(dir, "include_odd_even_zero_rev_spec.rb")
      File.write(include_odd_even_zero_rev_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order" do
            expect(Tags.for(1)).to include(be_zero, be_even, be_odd)
          end
        end
      SPEC
      include_odd_even_zero_rev_extract = run_cli("extract", "--spec", include_odd_even_zero_rev_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_even_zero_rev_extract["expectations"].first["execution_status"]
      include_odd_even_zero_rev = run_cli("generalize")
      assert_equal "candidates_generated", include_odd_even_zero_rev["status"]
      assert_equal "include_odd_even_zero", include_odd_even_zero_rev["domain"]
      assert_equal [[0, 1]], include_odd_even_zero_rev["training_examples_checked"].map { |row| row["observed"] }
      assert_equal false, include_odd_even_zero_rev["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2, 0.0]; end")
      include_odd_even_zero_float_path = File.join(dir, "include_odd_even_zero_float_spec.rb")
      File.write(include_odd_even_zero_float_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a float zero when an integer even member is present" do
            expect(Tags.for(1)).to include(be_odd, be_even, be_zero)
          end
        end
      SPEC
      include_odd_even_zero_float_extract = run_cli("extract", "--spec", include_odd_even_zero_float_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_even_zero_float_extract["expectations"].first["execution_status"]
      include_odd_even_zero_float = run_cli("generalize")
      assert_equal "candidates_generated", include_odd_even_zero_float["status"]
      assert_equal "include_odd_even_zero", include_odd_even_zero_float["domain"]
      assert_equal [[1, 2, 0.0]], include_odd_even_zero_float["training_examples_checked"].map { |row| row["observed"] }
      include_odd_even_zero_float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", include_odd_even_zero_float_replay["status"], include_odd_even_zero_float_replay.inspect
      refute_equal "matched_on_probes", include_odd_even_zero_float_replay["status"]
      assert_equal false, include_odd_even_zero_float_replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0.0]; end")
      failed_include_odd_even_zero_path = File.join(dir, "failed_include_odd_even_zero_spec.rb")
      File.write(failed_include_odd_even_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an odd member, an even member, and a zero member" do
            expect(Tags.for(1)).to include(be_odd, be_even, be_zero)
          end
        end
      SPEC
      failed_include_odd_even_zero_extract = run_cli("extract", "--spec", failed_include_odd_even_zero_path, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_include_odd_even_zero_extract["expectations"].first["execution_status"]
      failed_include_odd_even_zero = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", failed_include_odd_even_zero["status"]
      assert_equal "missing_example", failed_include_odd_even_zero["status"]
      assert_equal false, failed_include_odd_even_zero["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, 0.0]; end")
      include_odd_zero_still_odd_even_zero_path = File.join(dir, "include_odd_zero_still_odd_even_zero_spec.rb")
      File.write(include_odd_zero_still_odd_even_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still includes an odd member and a float zero" do
            expect(Tags.for(1)).to include(be_odd, be_zero)
          end
        end
      SPEC
      include_odd_zero_still_odd_even_zero_extract = run_cli("extract", "--spec", include_odd_zero_still_odd_even_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_odd_zero_still_odd_even_zero_extract["expectations"].first["execution_status"]
      include_odd_zero_still_odd_even_zero = run_cli("generalize")
      assert_equal "include_odd_zero", include_odd_zero_still_odd_even_zero["domain"]
      refute_equal "include_odd_even_zero", include_odd_zero_still_odd_even_zero["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, -1, 0]; end")
      include_pos_neg_zero_still_odd_even_zero_path = File.join(dir, "include_pos_neg_zero_still_odd_even_zero_spec.rb")
      File.write(include_pos_neg_zero_still_odd_even_zero_path, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "still includes a positive member, a negative member, and a zero member" do
            expect(Tags.for(1)).to include(be_positive, be_negative, be_zero)
          end
        end
      SPEC
      include_pos_neg_zero_still_odd_even_zero_extract = run_cli("extract", "--spec", include_pos_neg_zero_still_odd_even_zero_path, "--class", "Tags", "--method", "for")
      assert_equal "passed", include_pos_neg_zero_still_odd_even_zero_extract["expectations"].first["execution_status"]
      include_pos_neg_zero_still_odd_even_zero = run_cli("generalize")
      assert_equal "include_positive_negative_zero", include_pos_neg_zero_still_odd_even_zero["domain"]
      refute_equal "include_odd_even_zero", include_pos_neg_zero_still_odd_even_zero["domain"]
    end
  end

  def test_include_literal_string_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [\"tag\"]; end")
      spec = File.join(dir, "include_literal_string_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes one string literal" do
            expect(Tags.for(1)).to include("tag")
          end
        end
      SPEC
      assert_equal true, ["tag"].include?("tag")
      assert_equal true, ["tag", "other"].include?("tag")
      assert_equal true, ["other", "tag"].include?("tag")
      assert_equal true, ["tag", 1].include?("tag")
      refute ["other"].include?("tag")
      refute [].include?("tag")
      refute ["Tag"].include?("tag")
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_string", gen["domain"]
      refute_equal "substring", gen["domain"]
      refute_equal "hash_keys", gen["domain"]
      refute_equal "include", gen["domain"]
      refute_equal "collection", gen["domain"]
      assert_equal ["tag"], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [["tag"]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [["tag"]], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      outputs = gen.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes outputs, ["tag"]
      assert_includes outputs, ["tag", ""]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal ["tag"], query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [\"tag\", \"other\"]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"tag\", 1]; end")
      mixed = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", mixed["status"], mixed.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"other\"]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"tag\", 1.0]; end")
      float_extra = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", float_extra["status"], float_extra.inspect
      refute_equal "matched_on_probes", float_extra["status"]
      assert_equal false, gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [\"\"]; end")
      empty_spec = File.join(dir, "include_empty_string_spec.rb")
      File.write(empty_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the empty string" do
            expect(Tags.for(1)).to include("")
          end
        end
      SPEC
      empty_extract = run_cli("extract", "--spec", empty_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", empty_extract.fetch("expectations").first.fetch("execution_status")
      empty_gen = run_cli("generalize")
      assert_equal "candidates_generated", empty_gen["status"]
      assert_equal "include_literal_string", empty_gen["domain"]
      assert_equal [""], empty_gen["training_examples_checked"].map { |row| row["needle"] }

      File.write(impl, "class Tags; def self.for(code) = \"xtag\"; end")
      substring_spec = File.join(dir, "substring_still_spec.rb")
      File.write(substring_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a substring" do
            expect(Tags.for(1)).to include("tag")
          end
        end
      SPEC
      substring_extract = run_cli("extract", "--spec", substring_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", substring_extract.fetch("expectations").first.fetch("execution_status")
      substring_gen = run_cli("generalize")
      assert_equal "substring", substring_gen["domain"]
      refute_equal "include_literal_string", substring_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = { \"tag\" => 1 }; end")
      hash_spec = File.join(dir, "hash_string_key_still_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a string key" do
            expect(Tags.for(1)).to include("tag")
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize")
      assert_equal "hash_keys", hash_gen["domain"]
      refute_equal "include_literal_string", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [\"tag\"]; end")
      exact_spec = File.join(dir, "contain_exactly_string_still_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly one string" do
            expect(Tags.for(1)).to contain_exactly("tag")
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_string", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [\"other\"]; end")
      not_spec = File.join(dir, "not_include_string_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the string member" do
            expect(Tags.for(1)).not_to include("tag")
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
      refute_equal "include_literal_string", not_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [\"tag\", \"other\"]; end")
      multi_spec = File.join(dir, "include_two_strings_spec.rb")
      File.write(multi_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes two string members" do
            expect(Tags.for(1)).to include("tag", "other")
          end
        end
      SPEC
      multi_extract = run_cli("extract", "--spec", multi_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", multi_extract.fetch("expectations").first.fetch("execution_status")
      multi_gen = run_cli("generalize")
      assert_equal "candidates_generated", multi_gen["status"]
      assert_equal "include_literal_strings", multi_gen["domain"]
      refute_equal "include_literal_string", multi_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [\"tag\", 1.0]; end")
      float_train_spec = File.join(dir, "include_string_float_spec.rb")
      File.write(float_train_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a string with a float extra" do
            expect(Tags.for(1)).to include("tag")
          end
        end
      SPEC
      float_train_extract = run_cli("extract", "--spec", float_train_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", float_train_extract.fetch("expectations").first.fetch("execution_status")
      float_train = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", float_train["status"]
      assert_equal "missing_example", float_train["status"]
    end
  end

  def test_minitest_assert_includes_string_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [\"tag\"]; end")
      minitest = File.join(dir, "include_literal_string_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_one_string
            assert_includes Tags.for(1), "tag"
          end
        end
      TEST
      assert_equal true, ["tag"].include?("tag")
      assert_equal true, ["tag", "other"].include?("tag")
      refute ["other"].include?("tag")
      refute [].include?("tag")
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      row = extract.fetch("expectations").first
      assert_equal "passed", row.fetch("execution_status")
      assert_equal "assert_includes", row.dig("matcher", "name")
      assert_equal ["tag"], row.fetch("expected_members")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_string", gen["domain"]
      refute_equal "substring", gen["domain"]
      refute_equal "hash_keys", gen["domain"]
      refute_equal [["tag"]], gen["training_examples_checked"].map { |checked| checked["output"] }
      assert_equal ["tag"], gen["training_examples_checked"].map { |checked| checked["needle"] }
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = \"xtag\"; end")
      substring_test = File.join(dir, "substring_test.rb")
      File.write(substring_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_substring
            assert_includes Tags.for(1), "tag"
          end
        end
      TEST
      substring_extract = run_cli("extract", "--minitest", substring_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", substring_extract.fetch("expectations").first.fetch("execution_status")
      substring_gen = run_cli("generalize")
      assert_equal "substring", substring_gen["domain"]
      refute_equal "include_literal_string", substring_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = { \"tag\" => 1 }; end")
      hash_test = File.join(dir, "hash_test.rb")
      File.write(hash_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_string_key
            assert_includes Tags.for(1), "tag"
          end
        end
      TEST
      hash_extract = run_cli("extract", "--minitest", hash_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize")
      assert_equal "hash_keys", hash_gen["domain"]
      refute_equal "include_literal_string", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [\"other\"]; end")
      refute_test = File.join(dir, "refute_includes_test.rb")
      File.write(refute_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_refutes_string_member
            refute_includes Tags.for(1), "tag"
          end
        end
      TEST
      refute_extract = run_cli("extract", "--minitest", refute_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", refute_extract.fetch("expectations").first.fetch("execution_status")
      refute_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", refute_gen["status"]
      assert_equal "missing_example", refute_gen["status"]
      refute_equal "include_literal_string", refute_gen["domain"]
    end
  end

  def test_distinct_singleton_string_includes_combine_into_unapproved_multi_string_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [\"tag\", \"other\", 1]; end")
      minitest = File.join(dir, "include_literal_strings_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_two_strings
            assert_includes Tags.for(1), "tag"
            assert_includes Tags.for(1), "other"
          end
        end
      TEST
      assert_equal true, ["tag", "other"].include?("tag") && ["tag", "other"].include?("other")
      refute ["tag"].include?("other")
      refute ["other"].include?("tag")
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      assert extract.fetch("expectations").all? { |row| row.fetch("execution_status") == "passed" }
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "contradictory_expectations", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_strings", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      assert_equal [["tag", "other"]], gen["training_examples_checked"].map { |row| row["needles"] }.uniq
      assert_equal [["tag", "other", 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [["tag", "other", 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [\"tag\"]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [\"tag\", \"other\", 1]; end")
      spec = File.join(dir, "split_include_strings_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes tag" do
            expect(Tags.for(1)).to include("tag")
          end
          it "includes other" do
            expect(Tags.for(1)).to include("other")
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_strings", split_gen["domain"]
      refute_equal "include_literal_string", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [\"tag\", 1]; end")
      same_test = File.join(dir, "same_string_twice_test.rb")
      File.write(same_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_the_same_string_twice
            assert_includes Tags.for(1), "tag"
            assert_includes Tags.for(1), "tag"
          end
        end
      TEST
      same_extract = run_cli("extract", "--minitest", same_test, "--class", "Tags", "--method", "for")
      assert_equal 2, same_extract.fetch("expectations").size
      same_gen = run_cli("generalize")
      assert_equal "candidates_generated", same_gen["status"]
      assert_equal "include_literal_string", same_gen["domain"]
      refute_equal "include_literal_strings", same_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = \"xtagother\"; end")
      substring_test = File.join(dir, "substring_two_needles_test.rb")
      File.write(substring_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_two_substrings
            assert_includes Tags.for(1), "tag"
            assert_includes Tags.for(1), "other"
          end
        end
      TEST
      substring_extract = run_cli("extract", "--minitest", substring_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", substring_extract.fetch("expectations").first.fetch("execution_status")
      substring_gen = run_cli("generalize")
      assert_equal "substring", substring_gen["domain"]
      refute_equal "include_literal_strings", substring_gen["domain"]
    end
  end

  def test_include_literal_strings_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [\"other\", \"tag\", \"skip\"]; end")
      spec = File.join(dir, "include_literal_strings_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes two string literals" do
            expect(Tags.for(1)).to include("tag", "other")
          end
        end
      SPEC
      assert_equal true, ["tag", "other"].include?("tag") && ["tag", "other"].include?("other")
      assert_equal true, ["other", "tag"].include?("tag") && ["other", "tag"].include?("other")
      assert_equal true, ["tag", "other", 1].include?("tag") && ["tag", "other", 1].include?("other")
      refute ["tag"].include?("other")
      refute ["other"].include?("tag")
      refute [].include?("tag")
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_strings", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "collection", gen["domain"]
      refute_equal "hash_keys", gen["domain"]
      assert_equal [["tag", "other"]], gen["training_examples_checked"].map { |row| row["needles"] }
      assert_equal [["other", "tag", "skip"]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [["other", "tag", "skip"]], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      outputs = gen.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes outputs, ["other", "tag", "skip"]
      assert_includes outputs, ["tag", "other", ""]
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [\"other\", \"tag\", 1]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"tag\"]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [\"tag\"]; end")
      single_spec = File.join(dir, "single_string_still_spec.rb")
      File.write(single_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes one string" do
            expect(Tags.for(1)).to include("tag")
          end
        end
      SPEC
      single_extract = run_cli("extract", "--spec", single_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", single_extract.fetch("expectations").first.fetch("execution_status")
      single_gen = run_cli("generalize")
      assert_equal "include_literal_string", single_gen["domain"]
      refute_equal "include_literal_strings", single_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = \"tagother\"; end")
      substring_spec = File.join(dir, "string_two_needles_spec.rb")
      File.write(substring_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes two substrings" do
            expect(Tags.for(1)).to include("tag", "other")
          end
        end
      SPEC
      substring_extract = run_cli("extract", "--spec", substring_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", substring_extract.fetch("expectations").first.fetch("execution_status")
      substring_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_strings", substring_gen["domain"]
      refute_equal "candidates_generated", substring_gen["status"]

      File.write(impl, "class Tags; def self.for(code) = { \"tag\" => 1, \"other\" => 2 }; end")
      hash_spec = File.join(dir, "hash_two_keys_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes two string keys" do
            expect(Tags.for(1)).to include("tag", "other")
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize")
      assert_equal "hash_keys", hash_gen["domain"]
      refute_equal "include_literal_strings", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [\"tag\", \"other\"]; end")
      exact_spec = File.join(dir, "contain_exactly_two_strings_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly two strings" do
            expect(Tags.for(1)).to contain_exactly("tag", "other")
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_strings", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [\"skip\"]; end")
      not_spec = File.join(dir, "not_include_two_strings_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the string members" do
            expect(Tags.for(1)).not_to include("tag", "other")
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_include_literal_int_string_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [\"ok\", 1, \"extra\"]; end")
      spec = File.join(dir, "include_literal_int_string_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes one integer and one string" do
            expect(Tags.for(1)).to include(1, "ok")
          end
        end
      SPEC
      observed = ["ok", 1, "extra"]
      assert_equal true, observed.include?(1) && observed.include?("ok")
      assert_equal true, [1, "ok"].include?(1) && [1, "ok"].include?("ok")
      refute [1].include?("ok")
      refute ["ok"].include?(1)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_int_string", gen["domain"]
      refute_equal "include", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "include_literal_strings", gen["domain"]
      assert_equal [1], gen["training_examples_checked"].map { |row| row["literal"] }
      assert_equal ["ok"], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [["ok", 1, "extra"]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [["ok", 1, "extra"]], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, \"ok\", 0]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      int_spec = File.join(dir, "integer_include_still_spec.rb")
      File.write(int_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes integers" do
            expect(Tags.for(1)).to include(1, 2)
          end
        end
      SPEC
      int_extract = run_cli("extract", "--spec", int_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", int_extract.fetch("expectations").first.fetch("execution_status")
      int_gen = run_cli("generalize")
      assert_equal "include", int_gen["domain"]
      refute_equal "include_literal_int_string", int_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, :ok]; end")
      symbol_spec = File.join(dir, "int_symbol_spec.rb")
      File.write(symbol_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and a symbol" do
            expect(Tags.for(1)).to include(1, :ok)
          end
        end
      SPEC
      symbol_extract = run_cli("extract", "--spec", symbol_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", symbol_extract.fetch("expectations").first.fetch("execution_status")
      symbol_gen = run_cli("generalize")
      assert_equal "include_literal_int_symbol", symbol_gen["domain"]
      refute_equal "include_literal_int_string", symbol_gen["domain"]
      assert_equal false, symbol_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [\"skip\"]; end")
      not_spec = File.join(dir, "not_include_int_string_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the mixed members" do
            expect(Tags.for(1)).not_to include(1, "ok")
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_split_integer_and_string_includes_combine_into_unapproved_int_string_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, \"ok\", 2]; end")
      minitest = File.join(dir, "include_int_string_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_integer_and_string
            assert_includes Tags.for(1), 1
            assert_includes Tags.for(1), "ok"
          end
        end
      TEST
      assert_equal true, [1, "ok"].include?(1) && [1, "ok"].include?("ok")
      refute ["ok"].include?(1)
      refute [1].include?("ok")
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_int_string", gen["domain"]
      assert_equal [1], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal ["ok"], gen["training_examples_checked"].map { |row| row["needle"] }.uniq
      assert_equal [[1, "ok", 2]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[1, "ok", 2]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"ok\"]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [1, \"ok\", 2]; end")
      spec = File.join(dir, "split_int_string_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1" do
            expect(Tags.for(1)).to include(1)
          end
          it "includes ok" do
            expect(Tags.for(1)).to include("ok")
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_int_string", split_gen["domain"]
      refute_equal "include_literal_string", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]
    end
  end

  def test_split_integer_and_symbol_includes_combine_into_unapproved_int_symbol_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, :ok, 2]; end")
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      minitest = File.join(dir, "include_int_symbol_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_integer_and_symbol
            assert_includes Tags.for(1), 1
            assert_includes Tags.for(1), :ok
          end
        end
      TEST
      assert_equal true, [1, :ok].include?(1) && [1, :ok].include?(:ok)
      refute [:ok].include?(1)
      refute [1].include?(:ok)
      refute [1, "ok"].include?(:ok)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_literal_symbol", gen["domain"]
      refute_equal "include_literal_int_string", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_int_symbol", gen["domain"]
      assert_equal [1], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |row| row["needle"] }.uniq
      assert_equal [[1, tagged_ok, 2]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[1, tagged_ok, 2]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [1, :ok, 2]; end")
      spec = File.join(dir, "split_int_symbol_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1" do
            expect(Tags.for(1)).to include(1)
          end
          it "includes :ok" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_int_symbol", split_gen["domain"]
      refute_equal "include_literal_symbol", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_literal_int_symbol", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_true_and_string_includes_combine_into_unapproved_true_string_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [true, \"ok\", 1]; end")
      minitest = File.join(dir, "include_true_string_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_true_and_string
            assert_includes Tags.for(1), true
            assert_includes Tags.for(1), "ok"
          end
        end
      TEST
      assert_equal true, [true, "ok"].include?(true) && [true, "ok"].include?("ok")
      refute ["ok"].include?(true)
      refute [true].include?("ok")
      refute [false, "ok"].include?(true)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_literal_true", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_true_string", gen["domain"]
      assert_equal [true], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal ["ok"], gen["training_examples_checked"].map { |row| row["needle"] }.uniq
      assert_equal [[true, "ok", 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[true, "ok", 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"ok\"]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [true, \"ok\", 1]; end")
      spec = File.join(dir, "split_true_string_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes true" do
            expect(Tags.for(1)).to include(true)
          end
          it "includes ok" do
            expect(Tags.for(1)).to include("ok")
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_true_string", split_gen["domain"]
      refute_equal "include_literal_true", split_gen["domain"]
      refute_equal "include_literal_string", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_literal_true_string", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_false_and_string_includes_combine_into_unapproved_false_string_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [false, \"ok\", 1]; end")
      minitest = File.join(dir, "include_false_string_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_false_and_string
            assert_includes Tags.for(1), false
            assert_includes Tags.for(1), "ok"
          end
        end
      TEST
      assert_equal true, [false, "ok"].include?(false) && [false, "ok"].include?("ok")
      refute ["ok"].include?(false)
      refute [false].include?("ok")
      refute [true, "ok"].include?(false)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_literal_false", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_false_string", gen["domain"]
      assert_equal [false], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal ["ok"], gen["training_examples_checked"].map { |row| row["needle"] }.uniq
      assert_equal [[false, "ok", 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[false, "ok", 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"ok\"]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [false, \"ok\", 1]; end")
      spec = File.join(dir, "split_false_string_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes false" do
            expect(Tags.for(1)).to include(false)
          end
          it "includes ok" do
            expect(Tags.for(1)).to include("ok")
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_false_string", split_gen["domain"]
      refute_equal "include_literal_false", split_gen["domain"]
      refute_equal "include_literal_string", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_literal_false_string", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_nil_and_string_includes_combine_into_unapproved_nil_string_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [nil, \"ok\", 1]; end")
      minitest = File.join(dir, "include_nil_string_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_nil_and_string
            assert_includes Tags.for(1), nil
            assert_includes Tags.for(1), "ok"
          end
        end
      TEST
      assert_equal true, [nil, "ok"].include?(nil) && [nil, "ok"].include?("ok")
      refute ["ok"].include?(nil)
      refute [nil].include?("ok")
      refute [false, "ok"].include?(nil)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_nil_literal", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_nil_string", gen["domain"]
      assert_equal [nil], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal ["ok"], gen["training_examples_checked"].map { |row| row["needle"] }.uniq
      assert_equal [[nil, "ok", 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[nil, "ok", 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"ok\"]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [nil, \"ok\", 1]; end")
      spec = File.join(dir, "split_nil_string_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil" do
            expect(Tags.for(1)).to include(nil)
          end
          it "includes ok" do
            expect(Tags.for(1)).to include("ok")
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_nil_string", split_gen["domain"]
      refute_equal "include_nil_literal", split_gen["domain"]
      refute_equal "include_literal_string", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_literal_nil_string", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_true_and_symbol_includes_combine_into_unapproved_true_symbol_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [true, :ok, 1]; end")
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      minitest = File.join(dir, "include_true_symbol_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_true_and_symbol
            assert_includes Tags.for(1), true
            assert_includes Tags.for(1), :ok
          end
        end
      TEST
      assert_equal true, [true, :ok].include?(true) && [true, :ok].include?(:ok)
      refute [:ok].include?(true)
      refute [true].include?(:ok)
      refute [false, :ok].include?(true)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_literal_true", gen["domain"]
      refute_equal "include_literal_symbol", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_true_symbol", gen["domain"]
      assert_equal [true], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |row| row["needle"] }.uniq
      assert_equal [[true, tagged_ok, 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[true, tagged_ok, 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [true, :ok, 1]; end")
      spec = File.join(dir, "split_true_symbol_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes true" do
            expect(Tags.for(1)).to include(true)
          end
          it "includes :ok" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_true_symbol", split_gen["domain"]
      refute_equal "include_literal_true", split_gen["domain"]
      refute_equal "include_literal_symbol", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_literal_true_symbol", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_false_and_symbol_includes_combine_into_unapproved_false_symbol_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [false, :ok, 1]; end")
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      minitest = File.join(dir, "include_false_symbol_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_false_and_symbol
            assert_includes Tags.for(1), false
            assert_includes Tags.for(1), :ok
          end
        end
      TEST
      assert_equal true, [false, :ok].include?(false) && [false, :ok].include?(:ok)
      refute [:ok].include?(false)
      refute [false].include?(:ok)
      refute [true, :ok].include?(false)
      refute [nil, :ok].include?(false)
      refute [false, "ok"].include?(:ok)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_literal_false", gen["domain"]
      refute_equal "include_literal_symbol", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_false_symbol", gen["domain"]
      assert_equal [false], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |row| row["needle"] }.uniq
      assert_equal [[false, tagged_ok, 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[false, tagged_ok, 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [false, :ok, 1]; end")
      spec = File.join(dir, "split_false_symbol_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes false" do
            expect(Tags.for(1)).to include(false)
          end
          it "includes :ok" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_false_symbol", split_gen["domain"]
      refute_equal "include_literal_false", split_gen["domain"]
      refute_equal "include_literal_symbol", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_literal_false_symbol", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_nil_and_symbol_includes_combine_into_unapproved_nil_symbol_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [nil, :ok, 1]; end")
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      minitest = File.join(dir, "include_nil_symbol_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_nil_and_symbol
            assert_includes Tags.for(1), nil
            assert_includes Tags.for(1), :ok
          end
        end
      TEST
      assert_equal true, [nil, :ok].include?(nil) && [nil, :ok].include?(:ok)
      refute [:ok].include?(nil)
      refute [nil].include?(:ok)
      refute [false, :ok].include?(nil)
      refute [true, :ok].include?(nil)
      refute [nil, "ok"].include?(:ok)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_nil_literal", gen["domain"]
      refute_equal "include_literal_symbol", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_nil_symbol", gen["domain"]
      assert_equal [nil], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |row| row["needle"] }.uniq
      assert_equal [[nil, tagged_ok, 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[nil, tagged_ok, 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [nil, :ok, 1]; end")
      spec = File.join(dir, "split_nil_symbol_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil" do
            expect(Tags.for(1)).to include(nil)
          end
          it "includes :ok" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_nil_symbol", split_gen["domain"]
      refute_equal "include_nil_literal", split_gen["domain"]
      refute_equal "include_literal_symbol", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_literal_nil_symbol", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_nil_and_false_includes_combine_into_unapproved_false_nil_literal_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [nil, false, 1]; end")
      minitest = File.join(dir, "include_nil_false_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_nil_and_false
            assert_includes Tags.for(1), nil
            assert_includes Tags.for(1), false
          end
        end
      TEST
      assert_equal true, [nil, false].include?(nil) && [nil, false].include?(false)
      refute [false].include?(nil)
      refute [nil].include?(false)
      refute [nil, true].include?(false)
      refute [false, "nil"].include?(nil)
      refute [nil, 0].include?(false)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_nil_literal", gen["domain"]
      refute_equal "include_literal_false", gen["domain"]
      refute_equal "include_false_nil", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_false_nil_literals", gen["domain"]
      assert_equal ["false_nil_literals"], gen["training_examples_checked"].map { |row| row["parity"] }.uniq
      assert_equal [[nil, false, 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[nil, false, 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [nil, false, 1]; end")
      spec = File.join(dir, "split_nil_false_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil" do
            expect(Tags.for(1)).to include(nil)
          end
          it "includes false" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_false_nil_literals", split_gen["domain"]
      refute_equal "include_nil_literal", split_gen["domain"]
      refute_equal "include_literal_false", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_false_nil_literals", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_true_and_false_includes_combine_into_unapproved_true_false_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [true, false, 1]; end")
      minitest = File.join(dir, "include_true_false_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_true_and_false
            assert_includes Tags.for(1), true
            assert_includes Tags.for(1), false
          end
        end
      TEST
      assert_equal true, [true, false].include?(true) && [true, false].include?(false)
      refute [false].include?(true)
      refute [true].include?(false)
      refute [nil, false].include?(true)
      refute [nil, true].include?(false)
      refute [true, 0].include?(false)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_literal_true", gen["domain"]
      refute_equal "include_literal_false", gen["domain"]
      refute_equal "include_true_falsey", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_true_false", gen["domain"]
      assert_equal ["true_false"], gen["training_examples_checked"].map { |row| row["parity"] }.uniq
      assert_equal [[true, false, 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[true, false, 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [true, false, 1]; end")
      spec = File.join(dir, "split_true_false_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes true" do
            expect(Tags.for(1)).to include(true)
          end
          it "includes false" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_true_false", split_gen["domain"]
      refute_equal "include_literal_true", split_gen["domain"]
      refute_equal "include_literal_false", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_true_false", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_nil_and_true_includes_combine_into_unapproved_true_nil_literal_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [nil, true, 1]; end")
      minitest = File.join(dir, "include_nil_true_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_nil_and_true
            assert_includes Tags.for(1), nil
            assert_includes Tags.for(1), true
          end
        end
      TEST
      assert_equal true, [nil, true].include?(nil) && [nil, true].include?(true)
      refute [true].include?(nil)
      refute [nil].include?(true)
      refute [nil, false].include?(true)
      refute [false, true].include?(nil)
      refute [nil, 0].include?(true)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_nil_literal", gen["domain"]
      refute_equal "include_literal_true", gen["domain"]
      refute_equal "include_true_nil", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_true_nil_literals", gen["domain"]
      assert_equal ["true_nil_literals"], gen["training_examples_checked"].map { |row| row["parity"] }.uniq
      assert_equal [[nil, true, 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[nil, true, 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [nil, true, 1]; end")
      spec = File.join(dir, "split_nil_true_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil" do
            expect(Tags.for(1)).to include(nil)
          end
          it "includes true" do
            expect(Tags.for(1)).to include(true)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_true_nil_literals", split_gen["domain"]
      refute_equal "include_nil_literal", split_gen["domain"]
      refute_equal "include_literal_true", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_true_nil_literals", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_integer_and_true_includes_combine_into_unapproved_true_literal_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, true, 0]; end")
      minitest = File.join(dir, "include_int_true_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_integer_and_true
            assert_includes Tags.for(1), 1
            assert_includes Tags.for(1), true
          end
        end
      TEST
      assert_equal true, [1, true].include?(1) && [1, true].include?(true)
      refute [true].include?(1)
      refute [1].include?(true)
      refute [1, false].include?(true)
      refute [0, true].include?(1)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_literal_true", gen["domain"]
      refute_equal "include", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_true_literals", gen["domain"]
      assert_equal ["include_literal_true_literals"], gen["training_examples_checked"].map { |row| row["parity"] }.uniq
      assert_equal [1], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [[1, true, 0]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[1, true, 0]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [1, true, 0]; end")
      spec = File.join(dir, "split_int_true_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1" do
            expect(Tags.for(1)).to include(1)
          end
          it "includes true" do
            expect(Tags.for(1)).to include(true)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_true_literals", split_gen["domain"]
      refute_equal "include_literal_true", split_gen["domain"]
      refute_equal "include", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, true, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_literal_true_literals", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_integer_and_false_includes_combine_into_unapproved_false_literal_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, false, 0]; end")
      minitest = File.join(dir, "include_int_false_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_integer_and_false
            assert_includes Tags.for(1), 1
            assert_includes Tags.for(1), false
          end
        end
      TEST
      assert_equal true, [1, false].include?(1) && [1, false].include?(false)
      refute [false].include?(1)
      refute [1].include?(false)
      refute [1, true].include?(false)
      refute [0, false].include?(1)
      refute [1, 0].include?(false)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_literal_false", gen["domain"]
      refute_equal "include", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_false_literals", gen["domain"]
      assert_equal ["include_literal_false_literals"], gen["training_examples_checked"].map { |row| row["parity"] }.uniq
      assert_equal [1], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [[1, false, 0]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[1, false, 0]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [1, false, 0]; end")
      spec = File.join(dir, "split_int_false_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1" do
            expect(Tags.for(1)).to include(1)
          end
          it "includes false" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_false_literals", split_gen["domain"]
      refute_equal "include_literal_false", split_gen["domain"]
      refute_equal "include", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, false, nil]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_literal_false_literals", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_integer_and_nil_includes_combine_into_unapproved_nil_literal_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, nil, 0]; end")
      minitest = File.join(dir, "include_int_nil_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_integer_and_nil
            assert_includes Tags.for(1), 1
            assert_includes Tags.for(1), nil
          end
        end
      TEST
      assert_equal true, [1, nil].include?(1) && [1, nil].include?(nil)
      refute [nil].include?(1)
      refute [1].include?(nil)
      refute [1, false].include?(nil)
      refute [0, nil].include?(1)
      refute [1, ""].include?(nil)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_nil_literal", gen["domain"]
      refute_equal "include", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_nil_literals", gen["domain"]
      assert_equal ["include_literal_nil_literals"], gen["training_examples_checked"].map { |row| row["parity"] }.uniq
      assert_equal [1], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [[1, nil, 0]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[1, nil, 0]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [1, nil, 0]; end")
      spec = File.join(dir, "split_int_nil_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1" do
            expect(Tags.for(1)).to include(1)
          end
          it "includes nil" do
            expect(Tags.for(1)).to include(nil)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_nil_literals", split_gen["domain"]
      refute_equal "include_nil_literal", split_gen["domain"]
      refute_equal "include", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [1, nil, \"x\"]; end")
      mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(mixed_int, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes 1 on a mixed array" do
            expect(Tags.for(1)).to include(1)
          end
        end
      SPEC
      mixed_int_extract = run_cli("extract", "--spec", mixed_int, "--class", "Tags", "--method", "for")
      assert_equal 1, mixed_int_extract.fetch("expectations").size
      mixed_int_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", mixed_int_gen["status"]
      refute_equal "lookup", mixed_int_gen["domain"]
      refute_equal "include_literal_nil_literals", mixed_int_gen["domain"]
      assert_equal "missing_example", mixed_int_gen["status"]
    end
  end

  def test_split_string_and_symbol_includes_combine_into_unapproved_str_symbol_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [\"ok\", :ok, 1]; end")
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      minitest = File.join(dir, "include_str_symbol_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_string_and_symbol
            assert_includes Tags.for(1), "ok"
            assert_includes Tags.for(1), :ok
          end
        end
      TEST
      assert_equal true, ["ok", :ok].include?("ok") && ["ok", :ok].include?(:ok)
      refute [:ok].include?("ok")
      refute ["ok"].include?(:ok)
      refute ["ok", "ok"].include?(:ok)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "include_literal_symbol", gen["domain"]
      refute_equal "include_literal_int_symbol", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "include_literal_str_symbol", gen["domain"]
      assert_equal ["ok"], gen["training_examples_checked"].map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |row| row["needle"] }.uniq
      assert_equal [["ok", tagged_ok, 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [["ok", tagged_ok, 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [\"ok\", :ok, 1]; end")
      spec = File.join(dir, "split_str_symbol_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes ok" do
            expect(Tags.for(1)).to include("ok")
          end
          it "includes :ok" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_str_symbol", split_gen["domain"]
      refute_equal "include_literal_string", split_gen["domain"]
      refute_equal "include_literal_symbol", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]
    end
  end

  def test_include_literal_symbol_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [:ok, :skip]; end")
      spec = File.join(dir, "include_literal_symbol_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes one symbol literal" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      tagged_skip = { "type" => "symbol", "name" => "skip" }
      observed = [tagged_ok, tagged_skip]
      assert_equal true, [:ok, :skip].include?(:ok)
      assert_equal true, [:skip, :ok].include?(:ok)
      assert_equal true, [:ok, 1].include?(:ok)
      refute [:skip].include?(:ok)
      refute [].include?(:ok)
      refute ["ok"].include?(:ok)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      assert_equal [tagged_ok], extract.fetch("expectations").first.fetch("expected_members")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_symbol", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "hash_keys", gen["domain"]
      refute_equal "include", gen["domain"]
      refute_equal "collection", gen["domain"]
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [observed], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [:ok, :other]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = { ok: 1 }; end")
      hash_spec = File.join(dir, "hash_symbol_key_still_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a symbol key" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize")
      assert_equal "hash_keys", hash_gen["domain"]
      refute_equal "include_literal_symbol", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      exact_spec = File.join(dir, "contain_exactly_symbol_still_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly one symbol" do
            expect(Tags.for(1)).to contain_exactly(:ok)
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_symbol", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:ok, :ng, :skip]; end")
      two_spec = File.join(dir, "include_two_symbols_spec.rb")
      File.write(two_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes two symbol members" do
            expect(Tags.for(1)).to include(:ok, :ng)
          end
        end
      SPEC
      two_extract = run_cli("extract", "--spec", two_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", two_extract.fetch("expectations").first.fetch("execution_status")
      two_gen = run_cli("generalize")
      assert_equal "include_literal_symbols", two_gen["domain"]
      refute_equal "include_literal_symbol", two_gen["domain"]
      assert_equal false, two_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      not_spec = File.join(dir, "not_include_symbol_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the symbol member" do
            expect(Tags.for(1)).not_to include(:ok)
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_minitest_assert_includes_symbol_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [:ok, :skip]; end")
      minitest = File.join(dir, "include_literal_symbol_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_one_symbol
            assert_includes Tags.for(1), :ok
          end
        end
      TEST
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      tagged_skip = { "type" => "symbol", "name" => "skip" }
      assert_equal true, [:ok, :skip].include?(:ok)
      assert_equal true, [:skip, :ok].include?(:ok)
      refute [:skip].include?(:ok)
      refute [].include?(:ok)
      refute ["ok"].include?(:ok)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      row = extract.fetch("expectations").first
      assert_equal "passed", row.fetch("execution_status")
      assert_equal "assert_includes", row.dig("matcher", "name")
      assert_equal [tagged_ok], row.fetch("expected_members")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_symbol", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "hash_keys", gen["domain"]
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |checked| checked["needle"] }
      assert_equal [[tagged_ok, tagged_skip]], gen["training_examples_checked"].map { |checked| checked["observed"] }
      refute_equal [[tagged_ok, tagged_skip]], gen["training_examples_checked"].map { |checked| checked["output"] }
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = { ok: 1 }; end")
      hash_test = File.join(dir, "hash_symbol_test.rb")
      File.write(hash_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_symbol_key
            assert_includes Tags.for(1), :ok
          end
        end
      TEST
      hash_extract = run_cli("extract", "--minitest", hash_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize")
      assert_equal "hash_keys", hash_gen["domain"]
      refute_equal "include_literal_symbol", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      refute_test = File.join(dir, "refute_includes_symbol_test.rb")
      File.write(refute_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_refutes_symbol_member
            refute_includes Tags.for(1), :ok
          end
        end
      TEST
      refute_extract = run_cli("extract", "--minitest", refute_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", refute_extract.fetch("expectations").first.fetch("execution_status")
      refute_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", refute_gen["status"]
      assert_equal "missing_example", refute_gen["status"]
      refute_equal "include_literal_symbol", refute_gen["domain"]
    end
  end

  def test_distinct_singleton_symbol_includes_combine_into_unapproved_multi_symbol_candidates
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [:ok, :ng, 1]; end")
      minitest = File.join(dir, "include_literal_symbols_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_two_symbols
            assert_includes Tags.for(1), :ok
            assert_includes Tags.for(1), :ng
          end
        end
      TEST
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      tagged_ng = { "type" => "symbol", "name" => "ng" }
      assert_equal true, [:ok, :ng].include?(:ok) && [:ok, :ng].include?(:ng)
      refute [:ok].include?(:ng)
      refute [:ng].include?(:ok)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      assert_equal 2, extract.fetch("expectations").size
      assert extract.fetch("expectations").all? { |row| row.fetch("execution_status") == "passed" }
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "contradictory_expectations", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_symbols", gen["domain"]
      refute_equal "include_literal_symbol", gen["domain"]
      assert_equal [[tagged_ok, tagged_ng]], gen["training_examples_checked"].map { |row| row["needles"] }.uniq
      assert_equal [[tagged_ok, tagged_ng, 1]], gen["training_examples_checked"].map { |row| row["observed"] }.uniq
      refute_equal [[tagged_ok, tagged_ng, 1]], gen["training_examples_checked"].map { |row| row["output"] }.uniq
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [:ok, :ng, 1]; end")
      spec = File.join(dir, "split_include_symbols_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes ok" do
            expect(Tags.for(1)).to include(:ok)
          end
          it "includes ng" do
            expect(Tags.for(1)).to include(:ng)
          end
        end
      SPEC
      split_extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal 2, split_extract.fetch("expectations").size
      split_gen = run_cli("generalize")
      assert_equal "candidates_generated", split_gen["status"]
      assert_equal "include_literal_symbols", split_gen["domain"]
      refute_equal "include_literal_symbol", split_gen["domain"]
      assert_equal false, split_gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [:ok, 1]; end")
      same_test = File.join(dir, "same_symbol_twice_test.rb")
      File.write(same_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_the_same_symbol_twice
            assert_includes Tags.for(1), :ok
            assert_includes Tags.for(1), :ok
          end
        end
      TEST
      same_extract = run_cli("extract", "--minitest", same_test, "--class", "Tags", "--method", "for")
      assert_equal 2, same_extract.fetch("expectations").size
      same_gen = run_cli("generalize")
      assert_equal "candidates_generated", same_gen["status"]
      assert_equal "include_literal_symbol", same_gen["domain"]
      refute_equal "include_literal_symbols", same_gen["domain"]
    end
  end

  def test_include_literal_symbols_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [:ok, :ng, :skip]; end")
      spec = File.join(dir, "include_literal_symbols_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes two symbol literals" do
            expect(Tags.for(1)).to include(:ok, :ng)
          end
        end
      SPEC
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      tagged_ng = { "type" => "symbol", "name" => "ng" }
      tagged_skip = { "type" => "symbol", "name" => "skip" }
      observed = [tagged_ok, tagged_ng, tagged_skip]
      assert_equal true, [:ok, :ng].include?(:ok) && [:ok, :ng].include?(:ng)
      assert_equal true, [:ng, :ok].include?(:ok) && [:ng, :ok].include?(:ng)
      assert_equal true, [:ok, :ng, 1].include?(:ok) && [:ok, :ng, 1].include?(:ng)
      refute [:ok].include?(:ng)
      refute [:ng].include?(:ok)
      refute [].include?(:ok)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      assert_equal [tagged_ok, tagged_ng], extract.fetch("expectations").first.fetch("expected_members")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_symbols", gen["domain"]
      refute_equal "include_literal_symbol", gen["domain"]
      refute_equal "include_literal_strings", gen["domain"]
      refute_equal "collection", gen["domain"]
      refute_equal "hash_keys", gen["domain"]
      assert_equal [[tagged_ok, tagged_ng]], gen["training_examples_checked"].map { |row| row["needles"] }
      assert_equal [observed], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      outputs = gen.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes outputs, observed
      assert_includes outputs, [tagged_ok, tagged_ng]
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [:ng, :ok, 1]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [:ok, :skip]; end")
      single_spec = File.join(dir, "single_symbol_still_spec.rb")
      File.write(single_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes one symbol" do
            expect(Tags.for(1)).to include(:ok)
          end
        end
      SPEC
      single_extract = run_cli("extract", "--spec", single_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", single_extract.fetch("expectations").first.fetch("execution_status")
      single_gen = run_cli("generalize")
      assert_equal "include_literal_symbol", single_gen["domain"]
      refute_equal "include_literal_symbols", single_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = { ok: 1, ng: 2 }; end")
      hash_spec = File.join(dir, "hash_two_symbol_keys_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes two symbol keys" do
            expect(Tags.for(1)).to include(:ok, :ng)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize")
      assert_equal "hash_keys", hash_gen["domain"]
      refute_equal "include_literal_symbols", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:ok, :ng]; end")
      exact_spec = File.join(dir, "contain_exactly_two_symbols_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly two symbols" do
            expect(Tags.for(1)).to contain_exactly(:ok, :ng)
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_symbols", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:ok, :ng]; end")
      dup_spec = File.join(dir, "duplicate_symbols_spec.rb")
      File.write(dup_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes duplicate symbols" do
            expect(Tags.for(1)).to include(:ok, :ok)
          end
        end
      SPEC
      dup_extract = run_cli("extract", "--spec", dup_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", dup_extract.fetch("expectations").first.fetch("execution_status")
      dup_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_symbols", dup_gen["domain"]
      refute_equal "candidates_generated", dup_gen["status"]

      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      not_spec = File.join(dir, "not_include_two_symbols_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the symbol members" do
            expect(Tags.for(1)).not_to include(:ok, :ng)
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_include_literal_int_symbol_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, :ok, :skip]; end")
      spec = File.join(dir, "include_literal_int_symbol_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes one integer and one symbol" do
            expect(Tags.for(1)).to include(1, :ok)
          end
        end
      SPEC
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      tagged_skip = { "type" => "symbol", "name" => "skip" }
      observed = [1, tagged_ok, tagged_skip]
      assert_equal true, [1, :ok].include?(1) && [1, :ok].include?(:ok)
      assert_equal true, [:ok, 1].include?(1) && [:ok, 1].include?(:ok)
      refute [1].include?(:ok)
      refute [:ok].include?(1)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_int_symbol", gen["domain"]
      refute_equal "include_literal_int_string", gen["domain"]
      refute_equal "include_literal_symbol", gen["domain"]
      refute_equal "include", gen["domain"]
      assert_equal [1], gen["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [observed], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [:ok, 1, 0]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      int_spec = File.join(dir, "integer_include_still_spec.rb")
      File.write(int_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes integers" do
            expect(Tags.for(1)).to include(1, 2)
          end
        end
      SPEC
      int_extract = run_cli("extract", "--spec", int_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", int_extract.fetch("expectations").first.fetch("execution_status")
      int_gen = run_cli("generalize")
      assert_equal "include", int_gen["domain"]
      refute_equal "include_literal_int_symbol", int_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, \"ok\"]; end")
      mixed_spec = File.join(dir, "int_string_still_spec.rb")
      File.write(mixed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and a string" do
            expect(Tags.for(1)).to include(1, "ok")
          end
        end
      SPEC
      mixed_extract = run_cli("extract", "--spec", mixed_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_extract.fetch("expectations").first.fetch("execution_status")
      mixed_gen = run_cli("generalize")
      assert_equal "include_literal_int_string", mixed_gen["domain"]
      refute_equal "include_literal_int_symbol", mixed_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      not_spec = File.join(dir, "not_include_int_symbol_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the mixed members" do
            expect(Tags.for(1)).not_to include(1, :ok)
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_include_literal_str_symbol_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [\"ok\", :ok, 1]; end")
      spec = File.join(dir, "include_literal_str_symbol_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes one string and one symbol" do
            expect(Tags.for(1)).to include("ok", :ok)
          end
        end
      SPEC
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      observed = ["ok", tagged_ok, 1]
      assert_equal true, ["ok", :ok].include?("ok") && ["ok", :ok].include?(:ok)
      assert_equal true, [:ok, "ok"].include?("ok") && [:ok, "ok"].include?(:ok)
      refute ["ok"].include?(:ok)
      refute [:ok].include?("ok")
      refute ["ok", "ok"].include?(:ok)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_str_symbol", gen["domain"]
      refute_equal "include_literal_int_string", gen["domain"]
      refute_equal "include_literal_int_symbol", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "include_literal_symbol", gen["domain"]
      refute_equal "include", gen["domain"]
      assert_equal ["ok"], gen["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [observed], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [:ok, \"ok\", 0]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"ok\"]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect
      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      symbol_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", symbol_only["status"], symbol_only.inspect

      File.write(impl, "class Tags; def self.for(code) = { \"ok\" => :ok }; end")
      hash_spec = File.join(dir, "hash_str_symbol_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a string key" do
            expect(Tags.for(1)).to include("ok")
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_str_symbol", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [\"ok\", :ok]; end")
      exact_spec = File.join(dir, "contain_exactly_str_symbol_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly the string and symbol" do
            expect(Tags.for(1)).to contain_exactly("ok", :ok)
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_str_symbol", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, \"ok\"]; end")
      mixed_spec = File.join(dir, "int_string_still_after_str_symbol_spec.rb")
      File.write(mixed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and a string" do
            expect(Tags.for(1)).to include(1, "ok")
          end
        end
      SPEC
      mixed_extract = run_cli("extract", "--spec", mixed_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_extract.fetch("expectations").first.fetch("execution_status")
      mixed_gen = run_cli("generalize")
      assert_equal "include_literal_int_string", mixed_gen["domain"]
      refute_equal "include_literal_str_symbol", mixed_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, :ok]; end")
      int_symbol_spec = File.join(dir, "int_symbol_still_after_str_symbol_spec.rb")
      File.write(int_symbol_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and a symbol" do
            expect(Tags.for(1)).to include(1, :ok)
          end
        end
      SPEC
      int_symbol_extract = run_cli("extract", "--spec", int_symbol_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", int_symbol_extract.fetch("expectations").first.fetch("execution_status")
      int_symbol_gen = run_cli("generalize")
      assert_equal "include_literal_int_symbol", int_symbol_gen["domain"]
      refute_equal "include_literal_str_symbol", int_symbol_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      not_spec = File.join(dir, "not_include_str_symbol_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the mixed members" do
            expect(Tags.for(1)).not_to include("ok", :ok)
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_include_literal_true_string_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [true, \"ok\", 1]; end")
      spec = File.join(dir, "include_literal_true_string_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true literal and one string" do
            expect(Tags.for(1)).to include(true, "ok")
          end
        end
      SPEC
      observed = [true, "ok", 1]
      assert_equal true, [true, "ok"].include?(true) && [true, "ok"].include?("ok")
      assert_equal true, ["ok", true].include?(true) && ["ok", true].include?("ok")
      refute [true].include?("ok")
      refute ["ok"].include?(true)
      refute [false, "ok"].include?(true)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_true_string", gen["domain"]
      refute_equal "include_literal_true", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "include_literal_int_string", gen["domain"]
      refute_equal "include_literal_true_literals", gen["domain"]
      assert_equal [true], gen["training_examples_checked"].map { |row| row["literal"] }
      assert_equal ["ok"], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [observed], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [\"ok\", true, 0]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"ok\"]; end")
      string_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", string_only["status"], string_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, \"ok\"]; end")
      false_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", false_instead["status"], false_instead.inspect

      File.write(impl, "class Tags; def self.for(code) = { true => \"ok\" }; end")
      hash_spec = File.join(dir, "hash_true_string_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a true key" do
            expect(Tags.for(1)).to include(true)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_true_string", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true, \"ok\"]; end")
      exact_spec = File.join(dir, "contain_exactly_true_string_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly true and the string" do
            expect(Tags.for(1)).to contain_exactly(true, "ok")
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_true_string", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, true]; end")
      true_literals_spec = File.join(dir, "true_literals_still_after_true_string_spec.rb")
      File.write(true_literals_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and true" do
            expect(Tags.for(1)).to include(1, true)
          end
        end
      SPEC
      true_literals_extract = run_cli("extract", "--spec", true_literals_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_literals_extract.fetch("expectations").first.fetch("execution_status")
      true_literals_gen = run_cli("generalize")
      assert_equal "include_literal_true_literals", true_literals_gen["domain"]
      refute_equal "include_literal_true_string", true_literals_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true, 1]; end")
      true_spec = File.join(dir, "true_still_after_true_string_spec.rb")
      File.write(true_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true literal" do
            expect(Tags.for(1)).to include(true)
          end
        end
      SPEC
      true_extract = run_cli("extract", "--spec", true_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_extract.fetch("expectations").first.fetch("execution_status")
      true_gen = run_cli("generalize")
      assert_equal "include_literal_true", true_gen["domain"]
      refute_equal "include_literal_true_string", true_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, \"ok\"]; end")
      mixed_spec = File.join(dir, "int_string_still_after_true_string_spec.rb")
      File.write(mixed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and a string" do
            expect(Tags.for(1)).to include(1, "ok")
          end
        end
      SPEC
      mixed_extract = run_cli("extract", "--spec", mixed_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_extract.fetch("expectations").first.fetch("execution_status")
      mixed_gen = run_cli("generalize")
      assert_equal "include_literal_int_string", mixed_gen["domain"]
      refute_equal "include_literal_true_string", mixed_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      not_spec = File.join(dir, "not_include_true_string_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the mixed members" do
            expect(Tags.for(1)).not_to include(true, "ok")
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_include_literal_false_string_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [false, \"ok\", 1]; end")
      spec = File.join(dir, "include_literal_false_string_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false literal and one string" do
            expect(Tags.for(1)).to include(false, "ok")
          end
        end
      SPEC
      observed = [false, "ok", 1]
      assert_equal true, [false, "ok"].include?(false) && [false, "ok"].include?("ok")
      assert_equal true, ["ok", false].include?(false) && ["ok", false].include?("ok")
      refute [false].include?("ok")
      refute ["ok"].include?(false)
      refute [true, "ok"].include?(false)
      refute [nil, "ok"].include?(false)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_false_string", gen["domain"]
      refute_equal "include_literal_false", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "include_literal_int_string", gen["domain"]
      refute_equal "include_literal_false_literals", gen["domain"]
      refute_equal "include_literal_true_string", gen["domain"]
      assert_equal [false], gen["training_examples_checked"].map { |row| row["literal"] }
      assert_equal ["ok"], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [observed], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [\"ok\", false, 0]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"ok\"]; end")
      string_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", string_only["status"], string_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, \"ok\"]; end")
      true_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_instead["status"], true_instead.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, \"ok\"]; end")
      nil_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", nil_instead["status"], nil_instead.inspect

      File.write(impl, "class Tags; def self.for(code) = { false => \"ok\" }; end")
      hash_spec = File.join(dir, "hash_false_string_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a false key" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_false_string", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false, \"ok\"]; end")
      exact_spec = File.join(dir, "contain_exactly_false_string_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly false and the string" do
            expect(Tags.for(1)).to contain_exactly(false, "ok")
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_false_string", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      false_literals_spec = File.join(dir, "false_literals_still_after_false_string_spec.rb")
      File.write(false_literals_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and false" do
            expect(Tags.for(1)).to include(1, false)
          end
        end
      SPEC
      false_literals_extract = run_cli("extract", "--spec", false_literals_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_literals_extract.fetch("expectations").first.fetch("execution_status")
      false_literals_gen = run_cli("generalize")
      assert_equal "include_literal_false_literals", false_literals_gen["domain"]
      refute_equal "include_literal_false_string", false_literals_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false, 1]; end")
      false_spec = File.join(dir, "false_still_after_false_string_spec.rb")
      File.write(false_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false literal" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      false_extract = run_cli("extract", "--spec", false_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_extract.fetch("expectations").first.fetch("execution_status")
      false_gen = run_cli("generalize")
      assert_equal "include_literal_false", false_gen["domain"]
      refute_equal "include_literal_false_string", false_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true, \"ok\"]; end")
      true_string_spec = File.join(dir, "true_string_still_after_false_string_spec.rb")
      File.write(true_string_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true literal and one string" do
            expect(Tags.for(1)).to include(true, "ok")
          end
        end
      SPEC
      true_string_extract = run_cli("extract", "--spec", true_string_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_string_extract.fetch("expectations").first.fetch("execution_status")
      true_string_gen = run_cli("generalize")
      assert_equal "include_literal_true_string", true_string_gen["domain"]
      refute_equal "include_literal_false_string", true_string_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, \"ok\"]; end")
      mixed_spec = File.join(dir, "int_string_still_after_false_string_spec.rb")
      File.write(mixed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and a string" do
            expect(Tags.for(1)).to include(1, "ok")
          end
        end
      SPEC
      mixed_extract = run_cli("extract", "--spec", mixed_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_extract.fetch("expectations").first.fetch("execution_status")
      mixed_gen = run_cli("generalize")
      assert_equal "include_literal_int_string", mixed_gen["domain"]
      refute_equal "include_literal_false_string", mixed_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [nil, \"ok\"]; end")
      nil_string_spec = File.join(dir, "nil_string_still_unspecified_after_false_string_spec.rb")
      File.write(nil_string_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil and one string" do
            expect(Tags.for(1)).to include(nil, "ok")
          end
        end
      SPEC
      nil_string_extract = run_cli("extract", "--spec", nil_string_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_string_extract.fetch("expectations").first.fetch("execution_status")
      nil_string_gen = run_cli("generalize")
      assert_equal "candidates_generated", nil_string_gen["status"]
      assert_equal "include_literal_nil_string", nil_string_gen["domain"]
      refute_equal "include_literal_false_string", nil_string_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      not_spec = File.join(dir, "not_include_false_string_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the mixed members" do
            expect(Tags.for(1)).not_to include(false, "ok")
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_include_literal_nil_string_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [nil, \"ok\", 1]; end")
      spec = File.join(dir, "include_literal_nil_string_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil and one string" do
            expect(Tags.for(1)).to include(nil, "ok")
          end
        end
      SPEC
      observed = [nil, "ok", 1]
      assert_equal true, [nil, "ok"].include?(nil) && [nil, "ok"].include?("ok")
      assert_equal true, ["ok", nil].include?(nil) && ["ok", nil].include?("ok")
      refute [nil].include?("ok")
      refute ["ok"].include?(nil)
      refute [false, "ok"].include?(nil)
      refute [true, "ok"].include?(nil)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_nil_string", gen["domain"]
      refute_equal "include_nil_literal", gen["domain"]
      refute_equal "include_literal_string", gen["domain"]
      refute_equal "include_literal_int_string", gen["domain"]
      refute_equal "include_literal_nil_literals", gen["domain"]
      refute_equal "include_literal_false_string", gen["domain"]
      assert_equal [nil], gen["training_examples_checked"].map { |row| row["literal"] }
      assert_equal ["ok"], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [observed], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [\"ok\", nil, 0]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect
      File.write(impl, "class Tags; def self.for(code) = [\"ok\"]; end")
      string_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", string_only["status"], string_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, \"ok\"]; end")
      false_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", false_instead["status"], false_instead.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, \"ok\"]; end")
      true_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_instead["status"], true_instead.inspect

      File.write(impl, "class Tags; def self.for(code) = { nil => \"ok\" }; end")
      hash_spec = File.join(dir, "hash_nil_string_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a nil key" do
            expect(Tags.for(1)).to include(nil)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_nil_string", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [nil, \"ok\"]; end")
      exact_spec = File.join(dir, "contain_exactly_nil_string_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly nil and the string" do
            expect(Tags.for(1)).to contain_exactly(nil, "ok")
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_nil_string", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end")
      nil_literals_spec = File.join(dir, "nil_literals_still_after_nil_string_spec.rb")
      File.write(nil_literals_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and nil" do
            expect(Tags.for(1)).to include(1, nil)
          end
        end
      SPEC
      nil_literals_extract = run_cli("extract", "--spec", nil_literals_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_literals_extract.fetch("expectations").first.fetch("execution_status")
      nil_literals_gen = run_cli("generalize")
      assert_equal "include_literal_nil_literals", nil_literals_gen["domain"]
      refute_equal "include_literal_nil_string", nil_literals_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      nil_spec = File.join(dir, "nil_still_after_nil_string_spec.rb")
      File.write(nil_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the nil literal" do
            expect(Tags.for(1)).to include(nil)
          end
        end
      SPEC
      nil_extract = run_cli("extract", "--spec", nil_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_extract.fetch("expectations").first.fetch("execution_status")
      nil_gen = run_cli("generalize")
      assert_equal "include_nil_literal", nil_gen["domain"]
      refute_equal "include_literal_nil_string", nil_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false, \"ok\"]; end")
      false_string_spec = File.join(dir, "false_string_still_after_nil_string_spec.rb")
      File.write(false_string_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false literal and one string" do
            expect(Tags.for(1)).to include(false, "ok")
          end
        end
      SPEC
      false_string_extract = run_cli("extract", "--spec", false_string_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_string_extract.fetch("expectations").first.fetch("execution_status")
      false_string_gen = run_cli("generalize")
      assert_equal "include_literal_false_string", false_string_gen["domain"]
      refute_equal "include_literal_nil_string", false_string_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, \"ok\"]; end")
      mixed_spec = File.join(dir, "int_string_still_after_nil_string_spec.rb")
      File.write(mixed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and a string" do
            expect(Tags.for(1)).to include(1, "ok")
          end
        end
      SPEC
      mixed_extract = run_cli("extract", "--spec", mixed_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_extract.fetch("expectations").first.fetch("execution_status")
      mixed_gen = run_cli("generalize")
      assert_equal "include_literal_int_string", mixed_gen["domain"]
      refute_equal "include_literal_nil_string", mixed_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true, :ok]; end")
      true_symbol_spec = File.join(dir, "true_symbol_still_unspecified_after_nil_string_spec.rb")
      File.write(true_symbol_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes true and one symbol" do
            expect(Tags.for(1)).to include(true, :ok)
          end
        end
      SPEC
      true_symbol_extract = run_cli("extract", "--spec", true_symbol_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_symbol_extract.fetch("expectations").first.fetch("execution_status")
      true_symbol_gen = run_cli("generalize")
      assert_equal "candidates_generated", true_symbol_gen["status"]
      assert_equal "include_literal_true_symbol", true_symbol_gen["domain"]
      refute_equal "include_literal_nil_string", true_symbol_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      not_spec = File.join(dir, "not_include_nil_string_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the mixed members" do
            expect(Tags.for(1)).not_to include(nil, "ok")
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_include_literal_true_symbol_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      File.write(impl, "class Tags; def self.for(code) = [true, :ok, 1]; end")
      spec = File.join(dir, "include_literal_true_symbol_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true literal and one symbol" do
            expect(Tags.for(1)).to include(true, :ok)
          end
        end
      SPEC
      observed = [true, tagged_ok, 1]
      assert_equal true, [true, :ok].include?(true) && [true, :ok].include?(:ok)
      assert_equal true, [:ok, true].include?(true) && [:ok, true].include?(:ok)
      refute [true].include?(:ok)
      refute [:ok].include?(true)
      refute [false, :ok].include?(true)
      refute [true, "ok"].include?(:ok)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_true_symbol", gen["domain"]
      refute_equal "include_literal_true", gen["domain"]
      refute_equal "include_literal_symbol", gen["domain"]
      refute_equal "include_literal_int_symbol", gen["domain"]
      refute_equal "include_literal_true_string", gen["domain"]
      refute_equal "include_literal_true_literals", gen["domain"]
      assert_equal [true], gen["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [observed], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [:ok, true, 0]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect
      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      symbol_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", symbol_only["status"], symbol_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, :ok]; end")
      false_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", false_instead["status"], false_instead.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, \"ok\"]; end")
      string_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", string_instead["status"], string_instead.inspect

      File.write(impl, "class Tags; def self.for(code) = { true => :ok }; end")
      hash_spec = File.join(dir, "hash_true_symbol_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a true key" do
            expect(Tags.for(1)).to include(true)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_true_symbol", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true, :ok]; end")
      exact_spec = File.join(dir, "contain_exactly_true_symbol_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly true and the symbol" do
            expect(Tags.for(1)).to contain_exactly(true, :ok)
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_true_symbol", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, true]; end")
      true_literals_spec = File.join(dir, "true_literals_still_after_true_symbol_spec.rb")
      File.write(true_literals_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and true" do
            expect(Tags.for(1)).to include(1, true)
          end
        end
      SPEC
      true_literals_extract = run_cli("extract", "--spec", true_literals_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_literals_extract.fetch("expectations").first.fetch("execution_status")
      true_literals_gen = run_cli("generalize")
      assert_equal "include_literal_true_literals", true_literals_gen["domain"]
      refute_equal "include_literal_true_symbol", true_literals_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true, 1]; end")
      true_spec = File.join(dir, "true_still_after_true_symbol_spec.rb")
      File.write(true_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true literal" do
            expect(Tags.for(1)).to include(true)
          end
        end
      SPEC
      true_extract = run_cli("extract", "--spec", true_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_extract.fetch("expectations").first.fetch("execution_status")
      true_gen = run_cli("generalize")
      assert_equal "include_literal_true", true_gen["domain"]
      refute_equal "include_literal_true_symbol", true_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, :ok]; end")
      int_symbol_spec = File.join(dir, "int_symbol_still_after_true_symbol_spec.rb")
      File.write(int_symbol_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and a symbol" do
            expect(Tags.for(1)).to include(1, :ok)
          end
        end
      SPEC
      int_symbol_extract = run_cli("extract", "--spec", int_symbol_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", int_symbol_extract.fetch("expectations").first.fetch("execution_status")
      int_symbol_gen = run_cli("generalize")
      assert_equal "include_literal_int_symbol", int_symbol_gen["domain"]
      refute_equal "include_literal_true_symbol", int_symbol_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true, \"ok\"]; end")
      true_string_spec = File.join(dir, "true_string_still_after_true_symbol_spec.rb")
      File.write(true_string_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true literal and one string" do
            expect(Tags.for(1)).to include(true, "ok")
          end
        end
      SPEC
      true_string_extract = run_cli("extract", "--spec", true_string_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_string_extract.fetch("expectations").first.fetch("execution_status")
      true_string_gen = run_cli("generalize")
      assert_equal "include_literal_true_string", true_string_gen["domain"]
      refute_equal "include_literal_true_symbol", true_string_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false, :ok]; end")
      false_symbol_spec = File.join(dir, "false_symbol_still_unspecified_after_true_symbol_spec.rb")
      File.write(false_symbol_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes false and one symbol" do
            expect(Tags.for(1)).to include(false, :ok)
          end
        end
      SPEC
      false_symbol_extract = run_cli("extract", "--spec", false_symbol_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_symbol_extract.fetch("expectations").first.fetch("execution_status")
      false_symbol_gen = run_cli("generalize")
      assert_equal "candidates_generated", false_symbol_gen["status"]
      assert_equal "include_literal_false_symbol", false_symbol_gen["domain"]
      refute_equal "include_literal_true_symbol", false_symbol_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      not_spec = File.join(dir, "not_include_true_symbol_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the mixed members" do
            expect(Tags.for(1)).not_to include(true, :ok)
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_include_literal_false_symbol_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      File.write(impl, "class Tags; def self.for(code) = [false, :ok, 1]; end")
      spec = File.join(dir, "include_literal_false_symbol_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false literal and one symbol" do
            expect(Tags.for(1)).to include(false, :ok)
          end
        end
      SPEC
      observed = [false, tagged_ok, 1]
      assert_equal true, [false, :ok].include?(false) && [false, :ok].include?(:ok)
      assert_equal true, [:ok, false].include?(false) && [:ok, false].include?(:ok)
      refute [false].include?(:ok)
      refute [:ok].include?(false)
      refute [true, :ok].include?(false)
      refute [nil, :ok].include?(false)
      refute [false, "ok"].include?(:ok)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_false_symbol", gen["domain"]
      refute_equal "include_literal_false", gen["domain"]
      refute_equal "include_literal_symbol", gen["domain"]
      refute_equal "include_literal_int_symbol", gen["domain"]
      refute_equal "include_literal_false_string", gen["domain"]
      refute_equal "include_literal_true_symbol", gen["domain"]
      assert_equal [false], gen["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [observed], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [:ok, false, 0]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect
      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      symbol_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", symbol_only["status"], symbol_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, :ok]; end")
      true_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_instead["status"], true_instead.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, :ok]; end")
      nil_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", nil_instead["status"], nil_instead.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, \"ok\"]; end")
      string_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", string_instead["status"], string_instead.inspect

      File.write(impl, "class Tags; def self.for(code) = { false => :ok }; end")
      hash_spec = File.join(dir, "hash_false_symbol_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a false key" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_false_symbol", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false, :ok]; end")
      exact_spec = File.join(dir, "contain_exactly_false_symbol_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly false and the symbol" do
            expect(Tags.for(1)).to contain_exactly(false, :ok)
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_false_symbol", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      false_literals_spec = File.join(dir, "false_literals_still_after_false_symbol_spec.rb")
      File.write(false_literals_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and false" do
            expect(Tags.for(1)).to include(1, false)
          end
        end
      SPEC
      false_literals_extract = run_cli("extract", "--spec", false_literals_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_literals_extract.fetch("expectations").first.fetch("execution_status")
      false_literals_gen = run_cli("generalize")
      assert_equal "include_literal_false_literals", false_literals_gen["domain"]
      refute_equal "include_literal_false_symbol", false_literals_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false, 1]; end")
      false_spec = File.join(dir, "false_still_after_false_symbol_spec.rb")
      File.write(false_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false literal" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      false_extract = run_cli("extract", "--spec", false_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_extract.fetch("expectations").first.fetch("execution_status")
      false_gen = run_cli("generalize")
      assert_equal "include_literal_false", false_gen["domain"]
      refute_equal "include_literal_false_symbol", false_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, :ok]; end")
      int_symbol_spec = File.join(dir, "int_symbol_still_after_false_symbol_spec.rb")
      File.write(int_symbol_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and a symbol" do
            expect(Tags.for(1)).to include(1, :ok)
          end
        end
      SPEC
      int_symbol_extract = run_cli("extract", "--spec", int_symbol_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", int_symbol_extract.fetch("expectations").first.fetch("execution_status")
      int_symbol_gen = run_cli("generalize")
      assert_equal "include_literal_int_symbol", int_symbol_gen["domain"]
      refute_equal "include_literal_false_symbol", int_symbol_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false, \"ok\"]; end")
      false_string_spec = File.join(dir, "false_string_still_after_false_symbol_spec.rb")
      File.write(false_string_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false literal and one string" do
            expect(Tags.for(1)).to include(false, "ok")
          end
        end
      SPEC
      false_string_extract = run_cli("extract", "--spec", false_string_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_string_extract.fetch("expectations").first.fetch("execution_status")
      false_string_gen = run_cli("generalize")
      assert_equal "include_literal_false_string", false_string_gen["domain"]
      refute_equal "include_literal_false_symbol", false_string_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true, :ok]; end")
      true_symbol_spec = File.join(dir, "true_symbol_still_after_false_symbol_spec.rb")
      File.write(true_symbol_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true literal and one symbol" do
            expect(Tags.for(1)).to include(true, :ok)
          end
        end
      SPEC
      true_symbol_extract = run_cli("extract", "--spec", true_symbol_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_symbol_extract.fetch("expectations").first.fetch("execution_status")
      true_symbol_gen = run_cli("generalize")
      assert_equal "include_literal_true_symbol", true_symbol_gen["domain"]
      refute_equal "include_literal_false_symbol", true_symbol_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [nil, :ok]; end")
      nil_symbol_spec = File.join(dir, "nil_symbol_still_unspecified_after_false_symbol_spec.rb")
      File.write(nil_symbol_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes nil and one symbol" do
            expect(Tags.for(1)).to include(nil, :ok)
          end
        end
      SPEC
      nil_symbol_extract = run_cli("extract", "--spec", nil_symbol_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_symbol_extract.fetch("expectations").first.fetch("execution_status")
      nil_symbol_gen = run_cli("generalize")
      assert_equal "candidates_generated", nil_symbol_gen["status"]
      assert_equal "include_literal_nil_symbol", nil_symbol_gen["domain"]
      refute_equal "include_literal_false_symbol", nil_symbol_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      not_spec = File.join(dir, "not_include_false_symbol_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the mixed members" do
            expect(Tags.for(1)).not_to include(false, :ok)
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_include_literal_nil_symbol_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      File.write(impl, "class Tags; def self.for(code) = [nil, :ok, 1]; end")
      spec = File.join(dir, "include_literal_nil_symbol_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the nil literal and one symbol" do
            expect(Tags.for(1)).to include(nil, :ok)
          end
        end
      SPEC
      observed = [nil, tagged_ok, 1]
      assert_equal true, [nil, :ok].include?(nil) && [nil, :ok].include?(:ok)
      assert_equal true, [:ok, nil].include?(nil) && [:ok, nil].include?(:ok)
      refute [nil].include?(:ok)
      refute [:ok].include?(nil)
      refute [false, :ok].include?(nil)
      refute [true, :ok].include?(nil)
      refute [nil, "ok"].include?(:ok)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_nil_symbol", gen["domain"]
      refute_equal "include_nil_literal", gen["domain"]
      refute_equal "include_literal_symbol", gen["domain"]
      refute_equal "include_literal_int_symbol", gen["domain"]
      refute_equal "include_literal_nil_string", gen["domain"]
      refute_equal "include_literal_false_symbol", gen["domain"]
      assert_equal [nil], gen["training_examples_checked"].map { |row| row["literal"] }
      assert_equal [tagged_ok], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [observed], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [observed], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [:ok, nil, 0]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect
      File.write(impl, "class Tags; def self.for(code) = [:ok]; end")
      symbol_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", symbol_only["status"], symbol_only.inspect
      File.write(impl, "class Tags; def self.for(code) = [false, :ok]; end")
      false_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", false_instead["status"], false_instead.inspect
      File.write(impl, "class Tags; def self.for(code) = [true, :ok]; end")
      true_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", true_instead["status"], true_instead.inspect
      File.write(impl, "class Tags; def self.for(code) = [nil, \"ok\"]; end")
      string_instead = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", string_instead["status"], string_instead.inspect

      File.write(impl, "class Tags; def self.for(code) = { nil => :ok }; end")
      hash_spec = File.join(dir, "hash_nil_symbol_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a nil key" do
            expect(Tags.for(1)).to include(nil)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_nil_symbol", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [nil, :ok]; end")
      exact_spec = File.join(dir, "contain_exactly_nil_symbol_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly nil and the symbol" do
            expect(Tags.for(1)).to contain_exactly(nil, :ok)
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_nil_symbol", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end")
      nil_literals_spec = File.join(dir, "nil_literals_still_after_nil_symbol_spec.rb")
      File.write(nil_literals_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and nil" do
            expect(Tags.for(1)).to include(1, nil)
          end
        end
      SPEC
      nil_literals_extract = run_cli("extract", "--spec", nil_literals_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_literals_extract.fetch("expectations").first.fetch("execution_status")
      nil_literals_gen = run_cli("generalize")
      assert_equal "include_literal_nil_literals", nil_literals_gen["domain"]
      refute_equal "include_literal_nil_symbol", nil_literals_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      nil_spec = File.join(dir, "nil_still_after_nil_symbol_spec.rb")
      File.write(nil_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the nil literal" do
            expect(Tags.for(1)).to include(nil)
          end
        end
      SPEC
      nil_extract = run_cli("extract", "--spec", nil_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_extract.fetch("expectations").first.fetch("execution_status")
      nil_gen = run_cli("generalize")
      assert_equal "include_nil_literal", nil_gen["domain"]
      refute_equal "include_literal_nil_symbol", nil_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, :ok]; end")
      int_symbol_spec = File.join(dir, "int_symbol_still_after_nil_symbol_spec.rb")
      File.write(int_symbol_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and a symbol" do
            expect(Tags.for(1)).to include(1, :ok)
          end
        end
      SPEC
      int_symbol_extract = run_cli("extract", "--spec", int_symbol_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", int_symbol_extract.fetch("expectations").first.fetch("execution_status")
      int_symbol_gen = run_cli("generalize")
      assert_equal "include_literal_int_symbol", int_symbol_gen["domain"]
      refute_equal "include_literal_nil_symbol", int_symbol_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [nil, \"ok\"]; end")
      nil_string_spec = File.join(dir, "nil_string_still_after_nil_symbol_spec.rb")
      File.write(nil_string_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the nil literal and one string" do
            expect(Tags.for(1)).to include(nil, "ok")
          end
        end
      SPEC
      nil_string_extract = run_cli("extract", "--spec", nil_string_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", nil_string_extract.fetch("expectations").first.fetch("execution_status")
      nil_string_gen = run_cli("generalize")
      assert_equal "include_literal_nil_string", nil_string_gen["domain"]
      refute_equal "include_literal_nil_symbol", nil_string_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false, :ok]; end")
      false_symbol_spec = File.join(dir, "false_symbol_still_after_nil_symbol_spec.rb")
      File.write(false_symbol_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false literal and one symbol" do
            expect(Tags.for(1)).to include(false, :ok)
          end
        end
      SPEC
      false_symbol_extract = run_cli("extract", "--spec", false_symbol_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_symbol_extract.fetch("expectations").first.fetch("execution_status")
      false_symbol_gen = run_cli("generalize")
      assert_equal "include_literal_false_symbol", false_symbol_gen["domain"]
      refute_equal "include_literal_nil_symbol", false_symbol_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [:skip]; end")
      not_spec = File.join(dir, "not_include_nil_symbol_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects the mixed members" do
            expect(Tags.for(1)).not_to include(nil, :ok)
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]
    end
  end

  def test_include_literal_true_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [true, 1]; end")
      spec = File.join(dir, "include_literal_true_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true literal" do
            expect(Tags.for(1)).to include(true)
          end
        end
      SPEC
      assert_equal true, [true].include?(true)
      assert_equal true, [true, 1].include?(true)
      refute [1].include?(true)
      refute [false].include?(true)
      refute [].include?(true)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      assert_equal [true], extract.fetch("expectations").first.fetch("expected_members")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_true", gen["domain"]
      refute_equal "truthy", gen["domain"]
      refute_equal "include", gen["domain"]
      assert_equal [true], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [[true, 1]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[true, 1]], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, true]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = { true => 1 }; end")
      hash_spec = File.join(dir, "hash_true_key_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a true key" do
            expect(Tags.for(1)).to include(true)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_true", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      exact_spec = File.join(dir, "contain_exactly_true_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly true" do
            expect(Tags.for(1)).to contain_exactly(true)
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_true", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      not_spec = File.join(dir, "not_include_true_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects true" do
            expect(Tags.for(1)).not_to include(true)
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]

      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      int_spec = File.join(dir, "integer_include_still_spec.rb")
      File.write(int_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes integers" do
            expect(Tags.for(1)).to include(1, 2)
          end
        end
      SPEC
      int_extract = run_cli("extract", "--spec", int_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", int_extract.fetch("expectations").first.fetch("execution_status")
      int_gen = run_cli("generalize")
      assert_equal "include", int_gen["domain"]
      refute_equal "include_literal_true", int_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [1, true]; end")
      mixed_spec = File.join(dir, "int_true_still_spec.rb")
      File.write(mixed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and true" do
            expect(Tags.for(1)).to include(1, true)
          end
        end
      SPEC
      mixed_extract = run_cli("extract", "--spec", mixed_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_extract.fetch("expectations").first.fetch("execution_status")
      mixed_gen = run_cli("generalize")
      assert_equal "include_literal_true_literals", mixed_gen["domain"]
      refute_equal "include_literal_true", mixed_gen["domain"]
    end
  end

  def test_minitest_assert_includes_true_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [true, 1]; end")
      minitest = File.join(dir, "include_literal_true_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_true
            assert_includes Tags.for(1), true
          end
        end
      TEST
      assert_equal true, [true, 1].include?(true)
      refute [1].include?(true)
      refute [false].include?(true)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      row = extract.fetch("expectations").first
      assert_equal "passed", row.fetch("execution_status")
      assert_equal "assert_includes", row.dig("matcher", "name")
      assert_equal [true], row.fetch("expected_members")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_true", gen["domain"]
      assert_equal [true], gen["training_examples_checked"].map { |checked| checked["needle"] }
      assert_equal [[true, 1]], gen["training_examples_checked"].map { |checked| checked["observed"] }
      refute_equal [[true, 1]], gen["training_examples_checked"].map { |checked| checked["output"] }
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = { true => 1 }; end")
      hash_test = File.join(dir, "hash_true_test.rb")
      File.write(hash_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_true_key
            assert_includes Tags.for(1), true
          end
        end
      TEST
      hash_extract = run_cli("extract", "--minitest", hash_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_true", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      refute_test = File.join(dir, "refute_includes_true_test.rb")
      File.write(refute_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_refutes_true_member
            refute_includes Tags.for(1), true
          end
        end
      TEST
      refute_extract = run_cli("extract", "--minitest", refute_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", refute_extract.fetch("expectations").first.fetch("execution_status")
      refute_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", refute_gen["status"]
      assert_equal "missing_example", refute_gen["status"]
      refute_equal "include_literal_true", refute_gen["domain"]
    end
  end

  def test_include_literal_false_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [false, 1]; end")
      spec = File.join(dir, "include_literal_false_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false literal" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      assert_equal true, [false].include?(false)
      assert_equal true, [false, 1].include?(false)
      refute [1].include?(false)
      refute [true].include?(false)
      refute [nil].include?(false)
      refute [].include?(false)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      assert_equal [false], extract.fetch("expectations").first.fetch("expected_members")
      assert_equal false, extract.fetch("expectations").first.fetch("expected_value")
      refute_equal [false], extract.fetch("expectations").first.fetch("expected_value")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_false", gen["domain"]
      refute_equal "falsey", gen["domain"]
      refute_equal "include_literal_true", gen["domain"]
      refute_equal "include", gen["domain"]
      assert_equal [false], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [[false, 1]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[false, 1]], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect

      File.write(impl, "class Tags; def self.for(code) = { false => 1 }; end")
      hash_spec = File.join(dir, "hash_false_key_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a false key" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_false", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      exact_spec = File.join(dir, "contain_exactly_false_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly false" do
            expect(Tags.for(1)).to contain_exactly(false)
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_literal_false", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      not_spec = File.join(dir, "not_include_false_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects false" do
            expect(Tags.for(1)).not_to include(false)
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]

      File.write(impl, "class Tags; def self.for(code) = [1, false]; end")
      mixed_spec = File.join(dir, "int_false_still_spec.rb")
      File.write(mixed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and false" do
            expect(Tags.for(1)).to include(1, false)
          end
        end
      SPEC
      mixed_extract = run_cli("extract", "--spec", mixed_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_extract.fetch("expectations").first.fetch("execution_status")
      mixed_gen = run_cli("generalize")
      assert_equal "include_literal_false_literals", mixed_gen["domain"]
      refute_equal "include_literal_false", mixed_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true, 1]; end")
      true_spec = File.join(dir, "true_include_still_spec.rb")
      File.write(true_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the true literal" do
            expect(Tags.for(1)).to include(true)
          end
        end
      SPEC
      true_extract = run_cli("extract", "--spec", true_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", true_extract.fetch("expectations").first.fetch("execution_status")
      true_gen = run_cli("generalize")
      assert_equal "include_literal_true", true_gen["domain"]
      refute_equal "include_literal_false", true_gen["domain"]
    end
  end

  def test_minitest_assert_includes_false_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [false, 1]; end")
      minitest = File.join(dir, "include_literal_false_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_false
            assert_includes Tags.for(1), false
          end
        end
      TEST
      assert_equal true, [false, 1].include?(false)
      refute [1].include?(false)
      refute [nil].include?(false)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      row = extract.fetch("expectations").first
      assert_equal "passed", row.fetch("execution_status")
      assert_equal "assert_includes", row.dig("matcher", "name")
      assert_equal [false], row.fetch("expected_members")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_literal_false", gen["domain"]
      assert_equal [false], gen["training_examples_checked"].map { |checked| checked["needle"] }
      assert_equal [[false, 1]], gen["training_examples_checked"].map { |checked| checked["observed"] }
      refute_equal [[false, 1]], gen["training_examples_checked"].map { |checked| checked["output"] }
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = { false => 1 }; end")
      hash_test = File.join(dir, "hash_false_test.rb")
      File.write(hash_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_false_key
            assert_includes Tags.for(1), false
          end
        end
      TEST
      hash_extract = run_cli("extract", "--minitest", hash_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_literal_false", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [true]; end")
      refute_test = File.join(dir, "refute_includes_false_test.rb")
      File.write(refute_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_refutes_false_member
            refute_includes Tags.for(1), false
          end
        end
      TEST
      refute_extract = run_cli("extract", "--minitest", refute_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", refute_extract.fetch("expectations").first.fetch("execution_status")
      refute_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", refute_gen["status"]
      assert_equal "missing_example", refute_gen["status"]
      refute_equal "include_literal_false", refute_gen["domain"]
    end
  end

  def test_include_nil_literal_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      spec = File.join(dir, "include_nil_literal_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the nil literal" do
            expect(Tags.for(1)).to include(nil)
          end
        end
      SPEC
      assert_equal true, [nil].include?(nil)
      assert_equal true, [nil, 1].include?(nil)
      refute [1].include?(nil)
      refute [false].include?(nil)
      refute [].include?(nil)
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      assert_equal [nil], extract.fetch("expectations").first.fetch("expected_members")
      assert_nil extract.fetch("expectations").first.fetch("expected_value")
      refute_equal [nil], extract.fetch("expectations").first.fetch("expected_value")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_nil_literal", gen["domain"]
      refute_equal "include_literal_nil", gen["domain"]
      refute_equal "include_literal_false", gen["domain"]
      refute_equal "include", gen["domain"]
      assert_equal [nil], gen["training_examples_checked"].map { |row| row["needle"] }
      assert_equal [[nil, 1]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[nil, 1]], gen["training_examples_checked"].map { |row| row["output"] }
      assert_equal 2, gen.fetch("candidates").size
      assert_equal false, gen["normative_approved"]
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      missing = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing["status"], missing.inspect
      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      false_only = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", false_only["status"], false_only.inspect

      File.write(impl, "class Tags; def self.for(code) = { nil => 1 }; end")
      hash_spec = File.join(dir, "hash_nil_key_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes a nil key" do
            expect(Tags.for(1)).to include(nil)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_nil_literal", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [nil]; end")
      exact_spec = File.join(dir, "contain_exactly_nil_spec.rb")
      File.write(exact_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "contains exactly nil" do
            expect(Tags.for(1)).to contain_exactly(nil)
          end
        end
      SPEC
      exact_extract = run_cli("extract", "--spec", exact_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", exact_extract.fetch("expectations").first.fetch("execution_status")
      exact_gen = run_cli("generalize")
      assert_equal "collection", exact_gen["domain"]
      refute_equal "include_nil_literal", exact_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      not_spec = File.join(dir, "not_include_nil_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "rejects nil" do
            expect(Tags.for(1)).not_to include(nil)
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      assert_equal "missing_example", not_gen["status"]

      File.write(impl, "class Tags; def self.for(code) = [1, nil]; end")
      mixed_spec = File.join(dir, "int_nil_still_spec.rb")
      File.write(mixed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an integer and nil" do
            expect(Tags.for(1)).to include(1, nil)
          end
        end
      SPEC
      mixed_extract = run_cli("extract", "--spec", mixed_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", mixed_extract.fetch("expectations").first.fetch("execution_status")
      mixed_gen = run_cli("generalize")
      assert_equal "include_literal_nil_literals", mixed_gen["domain"]
      refute_equal "include_nil_literal", mixed_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false, 1]; end")
      false_spec = File.join(dir, "false_include_still_spec.rb")
      File.write(false_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes the false literal" do
            expect(Tags.for(1)).to include(false)
          end
        end
      SPEC
      false_extract = run_cli("extract", "--spec", false_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", false_extract.fetch("expectations").first.fetch("execution_status")
      false_gen = run_cli("generalize")
      assert_equal "include_literal_false", false_gen["domain"]
      refute_equal "include_nil_literal", false_gen["domain"]
    end
  end

  def test_minitest_assert_includes_nil_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [nil, 1]; end")
      minitest = File.join(dir, "include_nil_literal_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_nil
            assert_includes Tags.for(1), nil
          end
        end
      TEST
      assert_equal true, [nil, 1].include?(nil)
      refute [1].include?(nil)
      refute [false].include?(nil)
      extract = run_cli("extract", "--minitest", minitest, "--class", "Tags", "--method", "for")
      row = extract.fetch("expectations").first
      assert_equal "passed", row.fetch("execution_status")
      assert_equal "assert_includes", row.dig("matcher", "name")
      assert_equal [nil], row.fetch("expected_members")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      refute_equal "missing_example", gen["status"]
      assert_equal "include_nil_literal", gen["domain"]
      assert_equal [nil], gen["training_examples_checked"].map { |checked| checked["needle"] }
      assert_equal [[nil, 1]], gen["training_examples_checked"].map { |checked| checked["observed"] }
      refute_equal [[nil, 1]], gen["training_examples_checked"].map { |checked| checked["output"] }
      assert_equal false, gen["normative_approved"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "verified_on_probes", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]

      File.write(impl, "class Tags; def self.for(code) = { nil => 1 }; end")
      hash_test = File.join(dir, "hash_nil_test.rb")
      File.write(hash_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_includes_nil_key
            assert_includes Tags.for(1), nil
          end
        end
      TEST
      hash_extract = run_cli("extract", "--minitest", hash_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      refute_equal "include_nil_literal", hash_gen["domain"]

      File.write(impl, "class Tags; def self.for(code) = [false]; end")
      refute_test = File.join(dir, "refute_includes_nil_test.rb")
      File.write(refute_test, <<~TEST)
        require "minitest/autorun"
        require_relative "tags"
        class TagsTest < Minitest::Test
          def test_refutes_nil_member
            refute_includes Tags.for(1), nil
          end
        end
      TEST
      refute_extract = run_cli("extract", "--minitest", refute_test, "--class", "Tags", "--method", "for")
      assert_equal "passed", refute_extract.fetch("expectations").first.fetch("execution_status")
      refute_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", refute_gen["status"]
      assert_equal "missing_example", refute_gen["status"]
      refute_equal "include_nil_literal", refute_gen["domain"]
    end
  end

  def test_not_to_be_nil_generates_unapproved_non_nil_candidates_without_pinning_the_observed_return
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = false; end")
      spec = File.join(dir, "not_nil_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "asserts not nil" do
            expect(Tags.for(1)).not_to be_nil
          end
        end
      SPEC
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      assert_equal false, extract.fetch("expectations").first.fetch("observed_value")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "non_nil", gen["domain"]
      assert_equal "non_nil_predicate", gen["output_interpretation"]
      assert_equal [true], gen.dig("candidates", 0, "outputs")
      refute_equal [false], gen.dig("candidates", 0, "outputs")
      assert_equal [false], gen.fetch("training_examples_checked").map { |row| row["observed"] }
      assert_equal false, gen["normative_approved"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      predicate_answer = run_cli("ask", "--input", "[1]")
      assert_equal "return_value_is_non_nil", predicate_answer["observed_target"]
      assert_equal "non_nil_predicate", predicate_answer["answer_interpretation"]
      assert_equal true, predicate_answer.dig("candidate_outputs", 0, "output")
      assert_equal "non_nil_predicate", predicate_answer.dig("candidate_outputs", 0, "output_interpretation")
      concrete_answer = run_cli("ask", "--input", "[1]", "--observed-target", "return_value", expect_success: false)
      assert_equal "unsupported", concrete_answer["status"]
      assert_nil concrete_answer["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "non_nil_value", replay["comparison_mode"]
      assert_equal "verified_on_probes", replay["translation"]
      assert_operator replay.fetch("checked_output_probes"), :>, 0
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = 1; end")
      other = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", other["status"], other.inspect
      File.write(impl, "class Tags; def self.for(code) = nil; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_nil bad.dig("counterexample", "observed")
      File.write(impl, "class Tags; def self.for(code) = 1.0; end")
      flt = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", flt["status"], flt.inspect
      File.write(impl, "class Tags; def self.for(code) = nil; end")
      failed_spec = File.join(dir, "failed_not_nil_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "fails not nil" do
            expect(Tags.for(1)).not_to be_nil
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]
      File.write(impl, "class Tags; def self.for(code) = 1; end")
      truthy_spec = File.join(dir, "truthy_spec.rb")
      File.write(truthy_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "asserts truthiness only" do
            expect(Tags.for(1)).to be_truthy
          end
        end
      SPEC
      run_cli("extract", "--spec", truthy_spec, "--class", "Tags", "--method", "for")
      truthy = run_cli("generalize")
      assert_equal "candidates_generated", truthy["status"]
      assert_equal "truthy", truthy["domain"]
      refute_equal "non_nil", truthy["domain"]
      assert_equal "truthy_predicate", truthy["output_interpretation"]
      refute_equal [1], truthy.dig("candidates", 0, "outputs")
      assert_equal false, truthy["normative_approved"]
    end
  end

  def test_have_attributes_generates_unapproved_attribute_candidates_without_pinning_the_observed_object
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; Point = Struct.new(:n, :m); def self.for(code) = Point.new(1, 9); end")
      spec = File.join(dir, "attrs_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "asserts attributes" do
            expect(Tags.for(1)).to have_attributes(n: 1)
          end
        end
      SPEC
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "have_attributes", gen["domain"]
      refute_equal "hash_keys", gen["domain"]
      refute_equal "lookup", gen["domain"]
      outputs = gen.dig("candidates", 0, "outputs")
      assert_equal [{ "n" => 1 }], outputs
      refute_equal [extract.fetch("expectations").first.fetch("observed_value")], outputs
      assert_equal false, gen["normative_approved"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "have_attributes", replay["comparison_mode"]
      assert_equal "verified_on_probes", replay["translation"]
      assert_operator replay.fetch("checked_output_probes"), :>, 0
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; Point = Struct.new(:n, :m); def self.for(code) = Point.new(1, 8); end")
      extra = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", extra["status"], extra.inspect
      File.write(impl, "class Tags; Point = Struct.new(:n, :m); def self.for(code) = Point.new(2, 9); end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      File.write(impl, "class Tags; def self.for(code) = { n: 1 }; end")
      hash_spec = File.join(dir, "hash_attrs_spec.rb")
      File.write(hash_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "does not treat a hash as attributes" do
            expect(Tags.for(1)).to have_attributes(n: 1)
          end
        end
      SPEC
      hash_extract = run_cli("extract", "--spec", hash_spec, "--class", "Tags", "--method", "for")
      refute_equal "passed", hash_extract.fetch("expectations").first.fetch("execution_status")
      hash_gen = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", hash_gen["status"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      size_spec = File.join(dir, "size_attrs_spec.rb")
      File.write(size_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "asserts size" do
            expect(Tags.for(1)).to have_attributes(size: eq(2))
          end
        end
      SPEC
      size_extract = run_cli("extract", "--spec", size_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", size_extract.fetch("expectations").first.fetch("execution_status")
      size_gen = run_cli("generalize")
      assert_equal "have_attributes", size_gen["domain"]
      assert_equal [{ "size" => 2 }], size_gen.dig("candidates", 0, "outputs")
      File.write(impl, "class Tags; Point = Struct.new(:n); def self.for(code) = Point.new(1); end")
      neg_spec = File.join(dir, "neg_attrs_spec.rb")
      File.write(neg_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "negates attributes" do
            expect(Tags.for(1)).not_to have_attributes(n: 2)
          end
        end
      SPEC
      run_cli("extract", "--spec", neg_spec, "--class", "Tags", "--method", "for")
      neg = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", neg["status"]
      refute_equal "have_attributes", neg["domain"]
    end
  end

  def test_include_odd_positive_zero_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      spec = File.join(dir, "include_odd_positive_zero_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member, a positive member, and a zero member" do
            expect(Tags.for(1)).to include(be_odd, be_positive, be_zero)
          end
        end
      SPEC
      odd_positive_and_zero = ->(values) { values.any? { |member| member.respond_to?(:odd?) && member.odd? } && values.any? { |member| member.respond_to?(:positive?) && member.positive? } && values.any? { |member| member.respond_to?(:zero?) && member.zero? } }
      assert_equal true, odd_positive_and_zero.call([1, 0])
      assert_equal true, odd_positive_and_zero.call([1, 0.0])
      refute odd_positive_and_zero.call([1])
      refute odd_positive_and_zero.call([-1, 0])
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "include_odd_positive_zero", gen["domain"]
      refute_equal "include_odd_zero", gen["domain"]
      refute_equal "include_positive_zero", gen["domain"]
      refute_equal "include_odd_even_zero", gen["domain"]
      assert_equal ["odd_positive_zero"], gen["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 0]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 0]], gen["training_examples_checked"].map { |row| row["parity"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal [1, 0], query["answer"]
      witness = run_cli("distinguish")
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [-1, 0]; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal [-1, 0], bad.dig("counterexample", "observed")
      assert_equal false, gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      rev_spec = File.join(dir, "include_odd_positive_zero_rev_spec.rb")
      File.write(rev_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order" do
            expect(Tags.for(1)).to include(be_zero, be_positive, be_odd)
          end
        end
      SPEC
      rev_extract = run_cli("extract", "--spec", rev_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", rev_extract.fetch("expectations").first.fetch("execution_status")
      rev = run_cli("generalize")
      assert_equal "include_odd_positive_zero", rev["domain"]
      assert_equal [[0, 1]], rev["training_examples_checked"].map { |row| row["observed"] }

      File.write(impl, "class Tags; def self.for(code) = [1, 0.0]; end")
      float_spec = File.join(dir, "include_odd_positive_zero_float_spec.rb")
      File.write(float_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a float zero" do
            expect(Tags.for(1)).to include(be_odd, be_positive, be_zero)
          end
        end
      SPEC
      float_extract = run_cli("extract", "--spec", float_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", float_extract.fetch("expectations").first.fetch("execution_status")
      float_gen = run_cli("generalize")
      assert_equal "include_odd_positive_zero", float_gen["domain"]
      float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", float_replay["status"], float_replay.inspect
      refute_equal "matched_on_probes", float_replay["status"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      failed_spec = File.join(dir, "failed_include_odd_positive_zero_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an odd member, a positive member, and a zero member" do
            expect(Tags.for(1)).to include(be_odd, be_positive, be_zero)
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]

      pair_spec = File.join(dir, "include_odd_positive_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member and a positive member" do
            expect(Tags.for(1)).to include(be_odd, be_positive)
          end
        end
      SPEC
      pair_extract = run_cli("extract", "--spec", pair_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", pair_extract.fetch("expectations").first.fetch("execution_status")
      pair = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", pair["status"]
      refute_equal "include_odd_positive_zero", pair["domain"]
    end
  end

  def test_include_odd_negative_zero_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [-1, 0]; end")
      spec = File.join(dir, "include_odd_negative_zero_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member, a negative member, and a zero member" do
            expect(Tags.for(1)).to include(be_odd, be_negative, be_zero)
          end
        end
      SPEC
      odd_negative_and_zero = ->(values) { values.any? { |member| member.respond_to?(:odd?) && member.odd? } && values.any? { |member| member.respond_to?(:negative?) && member.negative? } && values.any? { |member| member.respond_to?(:zero?) && member.zero? } }
      assert_equal true, odd_negative_and_zero.call([-1, 0])
      assert_equal true, odd_negative_and_zero.call([-1, 0.0])
      refute odd_negative_and_zero.call([-1])
      refute odd_negative_and_zero.call([1, 0])
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "include_odd_negative_zero", gen["domain"]
      refute_equal "include_odd_zero", gen["domain"]
      refute_equal "include_negative_zero", gen["domain"]
      refute_equal "include_odd_positive_zero", gen["domain"]
      assert_equal ["odd_negative_zero"], gen["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-1, 0]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[-1, 0]], gen["training_examples_checked"].map { |row| row["parity"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal [-1, 0], query["answer"]
      witness = run_cli("distinguish")
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal [1, 0], bad.dig("counterexample", "observed")
      assert_equal false, gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, -1]; end")
      rev_spec = File.join(dir, "include_odd_negative_zero_rev_spec.rb")
      File.write(rev_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order" do
            expect(Tags.for(1)).to include(be_zero, be_negative, be_odd)
          end
        end
      SPEC
      rev_extract = run_cli("extract", "--spec", rev_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", rev_extract.fetch("expectations").first.fetch("execution_status")
      rev = run_cli("generalize")
      assert_equal "include_odd_negative_zero", rev["domain"]
      assert_equal [[0, -1]], rev["training_examples_checked"].map { |row| row["observed"] }

      File.write(impl, "class Tags; def self.for(code) = [-1, 0.0]; end")
      float_spec = File.join(dir, "include_odd_negative_zero_float_spec.rb")
      File.write(float_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a float zero" do
            expect(Tags.for(1)).to include(be_odd, be_negative, be_zero)
          end
        end
      SPEC
      float_extract = run_cli("extract", "--spec", float_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", float_extract.fetch("expectations").first.fetch("execution_status")
      float_gen = run_cli("generalize")
      assert_equal "include_odd_negative_zero", float_gen["domain"]
      float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", float_replay["status"], float_replay.inspect
      refute_equal "matched_on_probes", float_replay["status"]

      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      failed_spec = File.join(dir, "failed_include_odd_negative_zero_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an odd member, a negative member, and a zero member" do
            expect(Tags.for(1)).to include(be_odd, be_negative, be_zero)
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]

      pair_spec = File.join(dir, "include_odd_negative_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member and a negative member" do
            expect(Tags.for(1)).to include(be_odd, be_negative)
          end
        end
      SPEC
      pair_extract = run_cli("extract", "--spec", pair_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", pair_extract.fetch("expectations").first.fetch("execution_status")
      pair = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", pair["status"]
      refute_equal "include_odd_negative_zero", pair["domain"]
    end
  end

  def test_include_even_positive_zero_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      spec = File.join(dir, "include_even_positive_zero_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an even member, a positive member, and a zero member" do
            expect(Tags.for(1)).to include(be_even, be_positive, be_zero)
          end
        end
      SPEC
      even_positive_and_zero = ->(values) { values.any? { |member| member.respond_to?(:even?) && member.even? } && values.any? { |member| member.respond_to?(:positive?) && member.positive? } && values.any? { |member| member.respond_to?(:zero?) && member.zero? } }
      assert_equal true, even_positive_and_zero.call([1, 0])
      assert_equal true, even_positive_and_zero.call([1.0, 0])
      refute even_positive_and_zero.call([1, 0.0])
      refute even_positive_and_zero.call([1])
      refute even_positive_and_zero.call([-1, 0])
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "include_even_positive_zero", gen["domain"]
      refute_equal "include_positive_zero", gen["domain"]
      refute_equal "include_odd_positive_zero", gen["domain"]
      refute_equal "include_even", gen["domain"]
      assert_equal ["even_positive_zero"], gen["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 0]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 0]], gen["training_examples_checked"].map { |row| row["parity"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal [1, 0], query["answer"]
      witness = run_cli("distinguish")
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [-1, 0]; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal [-1, 0], bad.dig("counterexample", "observed")
      assert_equal false, gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, 1]; end")
      rev_spec = File.join(dir, "include_even_positive_zero_rev_spec.rb")
      File.write(rev_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order" do
            expect(Tags.for(1)).to include(be_zero, be_positive, be_even)
          end
        end
      SPEC
      rev_extract = run_cli("extract", "--spec", rev_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", rev_extract.fetch("expectations").first.fetch("execution_status")
      rev = run_cli("generalize")
      assert_equal "include_even_positive_zero", rev["domain"]
      assert_equal [[0, 1]], rev["training_examples_checked"].map { |row| row["observed"] }

      File.write(impl, "class Tags; def self.for(code) = [1.0, 0]; end")
      float_spec = File.join(dir, "include_even_positive_zero_float_spec.rb")
      File.write(float_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a float positive member" do
            expect(Tags.for(1)).to include(be_even, be_positive, be_zero)
          end
        end
      SPEC
      float_extract = run_cli("extract", "--spec", float_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", float_extract.fetch("expectations").first.fetch("execution_status")
      float_gen = run_cli("generalize")
      assert_equal "include_even_positive_zero", float_gen["domain"]
      float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", float_replay["status"], float_replay.inspect
      refute_equal "matched_on_probes", float_replay["status"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      failed_spec = File.join(dir, "failed_include_even_positive_zero_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an even member, a positive member, and a zero member" do
            expect(Tags.for(1)).to include(be_even, be_positive, be_zero)
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]

      File.write(impl, "class Tags; def self.for(code) = [2]; end")
      pair_spec = File.join(dir, "include_even_positive_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an even member and a positive member" do
            expect(Tags.for(1)).to include(be_even, be_positive)
          end
        end
      SPEC
      pair_extract = run_cli("extract", "--spec", pair_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", pair_extract.fetch("expectations").first.fetch("execution_status")
      pair = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", pair["status"]
      refute_equal "include_even_positive_zero", pair["domain"]
    end
  end

  def test_include_even_negative_zero_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [-1, 0]; end")
      spec = File.join(dir, "include_even_negative_zero_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an even member, a negative member, and a zero member" do
            expect(Tags.for(1)).to include(be_even, be_negative, be_zero)
          end
        end
      SPEC
      even_negative_and_zero = ->(values) { values.any? { |member| member.respond_to?(:even?) && member.even? } && values.any? { |member| member.respond_to?(:negative?) && member.negative? } && values.any? { |member| member.respond_to?(:zero?) && member.zero? } }
      assert_equal true, even_negative_and_zero.call([-1, 0])
      assert_equal true, even_negative_and_zero.call([-1.0, 0])
      refute even_negative_and_zero.call([-1, 0.0])
      refute even_negative_and_zero.call([-1])
      refute even_negative_and_zero.call([1, 0])
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "include_even_negative_zero", gen["domain"]
      refute_equal "include_negative_zero", gen["domain"]
      refute_equal "include_even_positive_zero", gen["domain"]
      refute_equal "include_odd_negative_zero", gen["domain"]
      assert_equal ["even_negative_zero"], gen["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[-1, 0]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[-1, 0]], gen["training_examples_checked"].map { |row| row["parity"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal [-1, 0], query["answer"]
      witness = run_cli("distinguish")
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 0]; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal [1, 0], bad.dig("counterexample", "observed")
      assert_equal false, gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [0, -1]; end")
      rev_spec = File.join(dir, "include_even_negative_zero_rev_spec.rb")
      File.write(rev_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order" do
            expect(Tags.for(1)).to include(be_zero, be_negative, be_even)
          end
        end
      SPEC
      rev_extract = run_cli("extract", "--spec", rev_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", rev_extract.fetch("expectations").first.fetch("execution_status")
      rev = run_cli("generalize")
      assert_equal "include_even_negative_zero", rev["domain"]
      assert_equal [[0, -1]], rev["training_examples_checked"].map { |row| row["observed"] }

      File.write(impl, "class Tags; def self.for(code) = [-1.0, 0]; end")
      float_spec = File.join(dir, "include_even_negative_zero_float_spec.rb")
      File.write(float_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows a float negative member" do
            expect(Tags.for(1)).to include(be_even, be_negative, be_zero)
          end
        end
      SPEC
      float_extract = run_cli("extract", "--spec", float_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", float_extract.fetch("expectations").first.fetch("execution_status")
      float_gen = run_cli("generalize")
      assert_equal "include_even_negative_zero", float_gen["domain"]
      float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", float_replay["status"], float_replay.inspect
      refute_equal "matched_on_probes", float_replay["status"]

      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      failed_spec = File.join(dir, "failed_include_even_negative_zero_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an even member, a negative member, and a zero member" do
            expect(Tags.for(1)).to include(be_even, be_negative, be_zero)
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]

      File.write(impl, "class Tags; def self.for(code) = [-2]; end")
      pair_spec = File.join(dir, "include_even_negative_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an even member and a negative member" do
            expect(Tags.for(1)).to include(be_even, be_negative)
          end
        end
      SPEC
      pair_extract = run_cli("extract", "--spec", pair_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", pair_extract.fetch("expectations").first.fetch("execution_status")
      pair = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", pair["status"]
      refute_equal "include_even_negative_zero", pair["domain"]
    end
  end

  def test_include_odd_even_positive_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      spec = File.join(dir, "include_odd_even_positive_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member, an even member, and a positive member" do
            expect(Tags.for(1)).to include(be_odd, be_even, be_positive)
          end
        end
      SPEC
      odd_even_and_positive = ->(values) { values.any? { |member| member.respond_to?(:odd?) && member.odd? } && values.any? { |member| member.respond_to?(:even?) && member.even? } && values.any? { |member| member.respond_to?(:positive?) && member.positive? } }
      assert_equal true, odd_even_and_positive.call([1, 2])
      assert_equal true, odd_even_and_positive.call([1, 0])
      refute odd_even_and_positive.call([1])
      refute odd_even_and_positive.call([-1, -2])
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "include_odd_even_positive", gen["domain"]
      refute_equal "include_odd_even", gen["domain"]
      refute_equal "include_odd_even_zero", gen["domain"]
      refute_equal "include_odd_positive_zero", gen["domain"]
      assert_equal ["odd_even_positive"], gen["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, 2]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, 2]], gen["training_examples_checked"].map { |row| row["parity"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal [1, 2], query["answer"]
      witness = run_cli("distinguish")
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [-1, -2]; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal [-1, -2], bad.dig("counterexample", "observed")
      assert_equal false, gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [2, 1]; end")
      rev_spec = File.join(dir, "include_odd_even_positive_rev_spec.rb")
      File.write(rev_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order" do
            expect(Tags.for(1)).to include(be_positive, be_even, be_odd)
          end
        end
      SPEC
      rev_extract = run_cli("extract", "--spec", rev_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", rev_extract.fetch("expectations").first.fetch("execution_status")
      rev = run_cli("generalize")
      assert_equal "include_odd_even_positive", rev["domain"]
      assert_equal [[2, 1]], rev["training_examples_checked"].map { |row| row["observed"] }

      File.write(impl, "class Tags; def self.for(code) = [1, 2, 1.0]; end")
      float_spec = File.join(dir, "include_odd_even_positive_float_spec.rb")
      File.write(float_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an extra float member" do
            expect(Tags.for(1)).to include(be_odd, be_even, be_positive)
          end
        end
      SPEC
      float_extract = run_cli("extract", "--spec", float_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", float_extract.fetch("expectations").first.fetch("execution_status")
      float_gen = run_cli("generalize")
      assert_equal "include_odd_even_positive", float_gen["domain"]
      float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", float_replay["status"], float_replay.inspect
      refute_equal "matched_on_probes", float_replay["status"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      failed_spec = File.join(dir, "failed_include_odd_even_positive_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an odd member, an even member, and a positive member" do
            expect(Tags.for(1)).to include(be_odd, be_even, be_positive)
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      pair_spec = File.join(dir, "include_odd_positive_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member and a positive member" do
            expect(Tags.for(1)).to include(be_odd, be_positive)
          end
        end
      SPEC
      pair_extract = run_cli("extract", "--spec", pair_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", pair_extract.fetch("expectations").first.fetch("execution_status")
      pair = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", pair["status"]
      refute_equal "include_odd_even_positive", pair["domain"]
    end
  end

  def test_include_odd_even_negative_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, -2]; end")
      spec = File.join(dir, "include_odd_even_negative_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member, an even member, and a negative member" do
            expect(Tags.for(1)).to include(be_odd, be_even, be_negative)
          end
        end
      SPEC
      odd_even_and_negative = ->(values) { values.any? { |member| member.respond_to?(:odd?) && member.odd? } && values.any? { |member| member.respond_to?(:even?) && member.even? } && values.any? { |member| member.respond_to?(:negative?) && member.negative? } }
      assert_equal true, odd_even_and_negative.call([1, -2])
      assert_equal true, odd_even_and_negative.call([-1, 2])
      assert_equal true, odd_even_and_negative.call([0, -1])
      refute odd_even_and_negative.call([1, 2])
      refute odd_even_and_negative.call([1, 0])
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "include_odd_even_negative", gen["domain"]
      refute_equal "include_odd_even", gen["domain"]
      refute_equal "include_odd_even_positive", gen["domain"]
      refute_equal "include_odd_even_zero", gen["domain"]
      assert_equal ["odd_even_negative"], gen["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, -2]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, -2]], gen["training_examples_checked"].map { |row| row["parity"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal [1, -2], query["answer"]
      witness = run_cli("distinguish")
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal [1, 2], bad.dig("counterexample", "observed")
      assert_equal false, gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-2, 1]; end")
      rev_spec = File.join(dir, "include_odd_even_negative_rev_spec.rb")
      File.write(rev_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order" do
            expect(Tags.for(1)).to include(be_negative, be_even, be_odd)
          end
        end
      SPEC
      rev_extract = run_cli("extract", "--spec", rev_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", rev_extract.fetch("expectations").first.fetch("execution_status")
      rev = run_cli("generalize")
      assert_equal "include_odd_even_negative", rev["domain"]
      assert_equal [[-2, 1]], rev["training_examples_checked"].map { |row| row["observed"] }

      File.write(impl, "class Tags; def self.for(code) = [1, -2, 1.0]; end")
      float_spec = File.join(dir, "include_odd_even_negative_float_spec.rb")
      File.write(float_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an extra float member" do
            expect(Tags.for(1)).to include(be_odd, be_even, be_negative)
          end
        end
      SPEC
      float_extract = run_cli("extract", "--spec", float_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", float_extract.fetch("expectations").first.fetch("execution_status")
      float_gen = run_cli("generalize")
      assert_equal "include_odd_even_negative", float_gen["domain"]
      float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", float_replay["status"], float_replay.inspect
      refute_equal "matched_on_probes", float_replay["status"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      failed_spec = File.join(dir, "failed_include_odd_even_negative_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an odd member, an even member, and a negative member" do
            expect(Tags.for(1)).to include(be_odd, be_even, be_negative)
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]

      File.write(impl, "class Tags; def self.for(code) = [-1]; end")
      pair_spec = File.join(dir, "include_odd_negative_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member and a negative member" do
            expect(Tags.for(1)).to include(be_odd, be_negative)
          end
        end
      SPEC
      pair_extract = run_cli("extract", "--spec", pair_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", pair_extract.fetch("expectations").first.fetch("execution_status")
      pair = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", pair["status"]
      refute_equal "include_odd_even_negative", pair["domain"]
    end
  end

  def test_include_odd_positive_negative_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [1, -1]; end")
      spec = File.join(dir, "include_odd_positive_negative_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member, a positive member, and a negative member" do
            expect(Tags.for(1)).to include(be_odd, be_positive, be_negative)
          end
        end
      SPEC
      odd_positive_and_negative = ->(values) { values.any? { |member| member.respond_to?(:odd?) && member.odd? } && values.any? { |member| member.respond_to?(:positive?) && member.positive? } && values.any? { |member| member.respond_to?(:negative?) && member.negative? } }
      assert_equal true, odd_positive_and_negative.call([1, -1])
      assert_equal true, odd_positive_and_negative.call([-1, 2])
      assert_equal true, odd_positive_and_negative.call([0, -1, 1])
      refute odd_positive_and_negative.call([1, 2])
      refute odd_positive_and_negative.call([2, -2])
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "include_odd_positive_negative", gen["domain"]
      refute_equal "include_positive_negative", gen["domain"]
      refute_equal "include_odd_even_negative", gen["domain"]
      refute_equal "include_odd_positive_zero", gen["domain"]
      assert_equal ["odd_positive_negative"], gen["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[1, -1]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[1, -1]], gen["training_examples_checked"].map { |row| row["parity"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal [1, -1], query["answer"]
      witness = run_cli("distinguish")
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, 2]; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal [1, 2], bad.dig("counterexample", "observed")
      assert_equal false, gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-1, 1]; end")
      rev_spec = File.join(dir, "include_odd_positive_negative_rev_spec.rb")
      File.write(rev_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order" do
            expect(Tags.for(1)).to include(be_negative, be_positive, be_odd)
          end
        end
      SPEC
      rev_extract = run_cli("extract", "--spec", rev_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", rev_extract.fetch("expectations").first.fetch("execution_status")
      rev = run_cli("generalize")
      assert_equal "include_odd_positive_negative", rev["domain"]
      assert_equal [[-1, 1]], rev["training_examples_checked"].map { |row| row["observed"] }

      File.write(impl, "class Tags; def self.for(code) = [1, -1, 1.0]; end")
      float_spec = File.join(dir, "include_odd_positive_negative_float_spec.rb")
      File.write(float_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an extra float member" do
            expect(Tags.for(1)).to include(be_odd, be_positive, be_negative)
          end
        end
      SPEC
      float_extract = run_cli("extract", "--spec", float_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", float_extract.fetch("expectations").first.fetch("execution_status")
      float_gen = run_cli("generalize")
      assert_equal "include_odd_positive_negative", float_gen["domain"]
      float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", float_replay["status"], float_replay.inspect
      refute_equal "matched_on_probes", float_replay["status"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      failed_spec = File.join(dir, "failed_include_odd_positive_negative_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an odd member, a positive member, and a negative member" do
            expect(Tags.for(1)).to include(be_odd, be_positive, be_negative)
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]

      File.write(impl, "class Tags; def self.for(code) = [1]; end")
      pair_spec = File.join(dir, "include_odd_positive_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an odd member and a positive member" do
            expect(Tags.for(1)).to include(be_odd, be_positive)
          end
        end
      SPEC
      pair_extract = run_cli("extract", "--spec", pair_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", pair_extract.fetch("expectations").first.fetch("execution_status")
      pair = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", pair["status"]
      refute_equal "include_odd_positive_negative", pair["domain"]
    end
  end

  def test_include_even_positive_negative_generates_unapproved_member_candidates_without_pinning_the_observed_array
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "tags.rb")
      File.write(impl, "class Tags; def self.for(code) = [2, -2]; end")
      spec = File.join(dir, "include_even_positive_negative_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an even member, a positive member, and a negative member" do
            expect(Tags.for(1)).to include(be_even, be_positive, be_negative)
          end
        end
      SPEC
      even_positive_and_negative = ->(values) { values.any? { |member| member.respond_to?(:even?) && member.even? } && values.any? { |member| member.respond_to?(:positive?) && member.positive? } && values.any? { |member| member.respond_to?(:negative?) && member.negative? } }
      assert_equal true, even_positive_and_negative.call([2, -2])
      assert_equal true, even_positive_and_negative.call([-2, 2])
      assert_equal true, even_positive_and_negative.call([1, -2])
      assert_equal true, even_positive_and_negative.call([0, 1, -1])
      assert_equal true, even_positive_and_negative.call([1.0, -2])
      assert_equal true, even_positive_and_negative.call([2, -2.0])
      refute even_positive_and_negative.call([1, -1])
      refute even_positive_and_negative.call([2.0, -1])
      refute even_positive_and_negative.call([1, -2.0])
      refute even_positive_and_negative.call([2])
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "include_even_positive_negative", gen["domain"]
      refute_equal "include_positive_negative", gen["domain"]
      refute_equal "include_odd_positive_negative", gen["domain"]
      refute_equal "include_even_positive_zero", gen["domain"]
      assert_equal ["even_positive_negative"], gen["training_examples_checked"].map { |row| row["parity"] }
      assert_equal [[2, -2]], gen["training_examples_checked"].map { |row| row["observed"] }
      refute_equal [[2, -2]], gen["training_examples_checked"].map { |row| row["parity"] }
      query = run_cli("ask", "--input", "[1]")
      assert_nil query["answer"]
      refute_equal [2, -2], query["answer"]
      witness = run_cli("distinguish")
      refute_equal witness["output_a"], witness["output_b"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Tags; def self.for(code) = [1, -1]; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      assert_equal [1, -1], bad.dig("counterexample", "observed")
      assert_equal false, gen["normative_approved"]

      File.write(impl, "class Tags; def self.for(code) = [-2, 2]; end")
      rev_spec = File.join(dir, "include_even_positive_negative_rev_spec.rb")
      File.write(rev_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows reversed matcher order" do
            expect(Tags.for(1)).to include(be_negative, be_positive, be_even)
          end
        end
      SPEC
      rev_extract = run_cli("extract", "--spec", rev_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", rev_extract.fetch("expectations").first.fetch("execution_status")
      rev = run_cli("generalize")
      assert_equal "include_even_positive_negative", rev["domain"]
      assert_equal [[-2, 2]], rev["training_examples_checked"].map { |row| row["observed"] }

      File.write(impl, "class Tags; def self.for(code) = [2, -2, 1.0]; end")
      float_spec = File.join(dir, "include_even_positive_negative_float_spec.rb")
      File.write(float_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "allows an extra float member" do
            expect(Tags.for(1)).to include(be_even, be_positive, be_negative)
          end
        end
      SPEC
      float_extract = run_cli("extract", "--spec", float_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", float_extract.fetch("expectations").first.fetch("execution_status")
      float_gen = run_cli("generalize")
      assert_equal "include_even_positive_negative", float_gen["domain"]
      float_replay = run_cli("correspond", "--impl-file", impl, expect_success: false)
      assert_equal "unknown", float_replay["status"], float_replay.inspect
      refute_equal "matched_on_probes", float_replay["status"]

      File.write(impl, "class Tags; def self.for(code) = [1, -1]; end")
      failed_spec = File.join(dir, "failed_include_even_positive_negative_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "claims an even member, a positive member, and a negative member" do
            expect(Tags.for(1)).to include(be_even, be_positive, be_negative)
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Tags", "--method", "for")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]

      File.write(impl, "class Tags; def self.for(code) = [2]; end")
      pair_spec = File.join(dir, "include_even_positive_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "tags"
        RSpec.describe Tags do
          it "includes an even member and a positive member" do
            expect(Tags.for(1)).to include(be_even, be_positive)
          end
        end
      SPEC
      pair_extract = run_cli("extract", "--spec", pair_spec, "--class", "Tags", "--method", "for")
      assert_equal "passed", pair_extract.fetch("expectations").first.fetch("execution_status")
      pair = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", pair["status"]
      refute_equal "include_even_positive_negative", pair["domain"]
    end
  end

  def test_cover_generates_unapproved_range_candidates_without_pinning_the_observed_range
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "ranges.rb")
      File.write(impl, "class Ranges; def self.span(code) = (1..3); end")
      spec = File.join(dir, "cover_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "ranges"
        RSpec.describe Ranges do
          it "covers two" do
            expect(Ranges.span(1)).to cover(2)
          end
        end
      SPEC
      observed = { "type" => "range", "begin" => 1, "end" => 3, "exclusive" => false }
      assert_equal true, (1..3).cover?(2)
      refute_equal true, (5..7).cover?(2)
      extract = run_cli("extract", "--spec", spec, "--class", "Ranges", "--method", "span")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      assert_equal observed, extract.fetch("expectations").first.fetch("observed_value")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "cover", gen["domain"]
      refute_equal "lookup", gen["domain"]
      refute_equal "bounds", gen["domain"]
      assert_equal "cover_predicate", gen["output_interpretation"]
      assert_equal [2], gen.fetch("training_examples_checked").map { |row| row["covered"] }
      assert_equal [observed], gen.fetch("training_examples_checked").map { |row| row["observed"] }
      refute_equal [observed], gen.fetch("training_examples_checked").map { |row| row["covered"] }
      assert_equal false, gen["normative_approved"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      predicate_answer = run_cli("ask", "--input", "[1]")
      assert_equal "return_value_covers_integer", predicate_answer["observed_target"]
      assert_nil predicate_answer["answer"]
      refute_equal observed, predicate_answer["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "range_cover", replay["comparison_mode"]
      assert_equal "verified_on_probes", replay["translation"]
      assert_operator replay.fetch("checked_output_probes"), :>, 0
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Ranges; def self.span(code) = (0..10); end")
      other = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", other["status"], other.inspect
      File.write(impl, "class Ranges; def self.span(code) = (5..7); end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      File.write(impl, "class Ranges; def self.span(code) = (1.0..3.0); end")
      flt = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", flt["status"], flt.inspect
      refute_equal "matched_on_probes", flt["status"]

      File.write(impl, "class Ranges; def self.span(code) = (1..3); end")
      failed_spec = File.join(dir, "failed_cover_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "ranges"
        RSpec.describe Ranges do
          it "covers four" do
            expect(Ranges.span(1)).to cover(4)
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Ranges", "--method", "span")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]
      assert_equal false, failed["normative_approved"]

      File.write(impl, "class Ranges; def self.span(code) = (1.0..3.0); end")
      float_spec = File.join(dir, "float_cover_spec.rb")
      File.write(float_spec, <<~SPEC)
        require_relative "ranges"
        RSpec.describe Ranges do
          it "covers two with a float range" do
            expect(Ranges.span(1)).to cover(2)
          end
        end
      SPEC
      assert_equal true, (1.0..3.0).cover?(2)
      float_extract = run_cli("extract", "--spec", float_spec, "--class", "Ranges", "--method", "span")
      assert_equal "passed", float_extract.fetch("expectations").first.fetch("execution_status")
      float_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", float_gen["status"]
      assert_equal "missing_example", float_gen["status"]
      assert_equal false, float_gen["normative_approved"]

      File.write(impl, "class Ranges; def self.span(code) = (1..3); end")
      not_cover_spec = File.join(dir, "not_cover_spec.rb")
      File.write(not_cover_spec, <<~SPEC)
        require_relative "ranges"
        RSpec.describe Ranges do
          it "does not cover four" do
            expect(Ranges.span(1)).not_to cover(4)
          end
        end
      SPEC
      assert_equal false, (1..3).cover?(4)
      not_cover_extract = run_cli("extract", "--spec", not_cover_spec, "--class", "Ranges", "--method", "span")
      assert_equal "passed", not_cover_extract.fetch("expectations").first.fetch("execution_status")
      not_cover = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_cover["status"]
      refute_equal "cover", not_cover["domain"]
      assert_equal "missing_example", not_cover["status"]
      assert_equal false, not_cover["normative_approved"]
    end
  end

  def test_respond_to_generates_unapproved_method_candidates_without_pinning_the_observed_return
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "words.rb")
      File.write(impl, "class Words; def self.word(code) = \"alpha\"; end")
      spec = File.join(dir, "respond_to_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "words"
        RSpec.describe Words do
          it "responds to upcase" do
            expect(Words.word(1)).to respond_to(:upcase)
          end
        end
      SPEC
      assert_equal true, "alpha".respond_to?(:upcase)
      refute_equal true, 1.respond_to?(:upcase)
      extract = run_cli("extract", "--spec", spec, "--class", "Words", "--method", "word")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      assert_equal "alpha", extract.fetch("expectations").first.fetch("observed_value")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "respond_to", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "respond_to_predicate", gen["output_interpretation"]
      assert_equal ["upcase"], gen.fetch("training_examples_checked").map { |row| row["method"] }
      assert_equal ["alpha"], gen.fetch("training_examples_checked").map { |row| row["observed"] }
      refute_equal ["alpha"], gen.fetch("training_examples_checked").map { |row| row["method"] }
      assert_equal false, gen["normative_approved"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      predicate_answer = run_cli("ask", "--input", "[1]")
      assert_equal "return_value_responds_to_method", predicate_answer["observed_target"]
      assert_nil predicate_answer["answer"]
      refute_equal "alpha", predicate_answer["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "respond_to_method", replay["comparison_mode"]
      assert_equal "unsupported", replay["translation"]
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Words; def self.word(code) = \"beta\"; end")
      other = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", other["status"], other.inspect
      File.write(impl, "class Words; def self.word(code) = 1; end")
      bad = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", bad["status"], bad.inspect
      File.write(impl, "class Words; def self.word(code) = /zz/; end")
      regexp = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", regexp["status"], regexp.inspect
      refute_equal "matched_on_probes", regexp["status"]

      File.write(impl, "class Words; def self.word(code) = 1; end")
      failed_spec = File.join(dir, "failed_respond_to_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "words"
        RSpec.describe Words do
          it "claims integer upcase" do
            expect(Words.word(1)).to respond_to(:upcase)
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Words", "--method", "word")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]
      assert_equal false, failed["normative_approved"]

      File.write(impl, "class Words; def self.word(code) = /zz/; end")
      regexp_spec = File.join(dir, "regexp_respond_to_spec.rb")
      File.write(regexp_spec, <<~SPEC)
        require_relative "words"
        RSpec.describe Words do
          it "regexp responds to source" do
            expect(Words.word(1)).to respond_to(:source)
          end
        end
      SPEC
      assert_equal true, /zz/.respond_to?(:source)
      refute_equal true, "/zz/".respond_to?(:source)
      regexp_extract = run_cli("extract", "--spec", regexp_spec, "--class", "Words", "--method", "word")
      assert_equal "passed", regexp_extract.fetch("expectations").first.fetch("execution_status")
      regexp_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", regexp_gen["status"]
      assert_equal "missing_example", regexp_gen["status"]
      assert_equal false, regexp_gen["normative_approved"]

      File.write(impl, "class Words; def self.word(code) = \"alpha\"; end")
      not_spec = File.join(dir, "not_respond_to_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "words"
        RSpec.describe Words do
          it "does not respond to missing" do
            expect(Words.word(1)).not_to respond_to(:missing_method_xyz)
          end
        end
      SPEC
      refute_equal true, "alpha".respond_to?(:missing_method_xyz)
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Words", "--method", "word")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      refute_equal "respond_to", not_gen["domain"]
      assert_equal "missing_example", not_gen["status"]
      assert_equal false, not_gen["normative_approved"]
    end
  end

  def test_be_empty_generates_unapproved_empty_candidates_without_pinning_the_observed_return
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "bags.rb")
      File.write(impl, "class Bags; def self.items(code) = []; end")
      spec = File.join(dir, "empty_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is empty" do
            expect(Bags.items(1)).to be_empty
          end
        end
      SPEC
      assert_equal true, [].empty?
      refute_equal true, [1].empty?
      assert_equal true, "".empty?
      refute_equal true, "   ".empty?
      assert_equal true, {}.empty?
      refute_equal true, nil.respond_to?(:empty?)
      extract = run_cli("extract", "--spec", spec, "--class", "Bags", "--method", "items")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      assert_equal [], extract.fetch("expectations").first.fetch("observed_value")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "empty", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "empty_predicate", gen["output_interpretation"]
      assert_equal [true], gen.dig("candidates", 0, "outputs")
      refute_equal [[]], gen.dig("candidates", 0, "outputs")
      assert_equal [[]], gen.fetch("training_examples_checked").map { |row| row["observed"] }
      assert_equal false, gen["normative_approved"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      predicate_answer = run_cli("ask", "--input", "[1]")
      assert_equal "return_value_is_empty", predicate_answer["observed_target"]
      assert_equal "empty_predicate", predicate_answer["answer_interpretation"]
      assert_equal true, predicate_answer.dig("candidate_outputs", 0, "output")
      refute_equal [], predicate_answer.dig("candidate_outputs", 0, "output")
      concrete_answer = run_cli("ask", "--input", "[1]", "--observed-target", "return_value", expect_success: false)
      assert_equal "unsupported", concrete_answer["status"]
      assert_nil concrete_answer["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "empty_value", replay["comparison_mode"]
      assert_equal "verified_on_probes", replay["translation"]
      assert_operator replay.fetch("checked_output_probes"), :>, 0
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "class Bags; def self.items(code) = \"\"; end")
      empty_string = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", empty_string["status"], empty_string.inspect
      File.write(impl, "class Bags; def self.items(code) = {}; end")
      empty_hash = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", empty_hash["status"], empty_hash.inspect
      File.write(impl, "class Bags; def self.items(code) = [1]; end")
      nonempty = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", nonempty["status"], nonempty.inspect
      File.write(impl, "class Bags; def self.items(code) = 1; end")
      integer = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", integer["status"], integer.inspect
      refute_equal "matched_on_probes", integer["status"]

      File.write(impl, "class Bags; def self.items(code) = [1]; end")
      failed_spec = File.join(dir, "failed_empty_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "claims empty" do
            expect(Bags.items(1)).to be_empty
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Bags", "--method", "items")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]
      assert_equal false, failed["normative_approved"]

      File.write(impl, "class Bags; def self.items(code) = \"   \"; end")
      whitespace_spec = File.join(dir, "whitespace_empty_spec.rb")
      File.write(whitespace_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "claims whitespace empty" do
            expect(Bags.items(1)).to be_empty
          end
        end
      SPEC
      whitespace_extract = run_cli("extract", "--spec", whitespace_spec, "--class", "Bags", "--method", "items")
      refute_equal "passed", whitespace_extract.fetch("expectations").first.fetch("execution_status")
      whitespace = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", whitespace["status"]
      assert_equal false, whitespace["normative_approved"]

      File.write(impl, "class Bags; def self.items(code) = []; end")
      minitest = File.join(dir, "empty_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "bags"
        class BagsTest < Minitest::Test
          def test_empty
            assert_empty Bags.items(1)
          end
        end
      TEST
      minitest_extract = run_cli("extract", "--minitest", minitest, "--class", "Bags", "--method", "items")
      assert_equal "passed", minitest_extract.fetch("expectations").first.fetch("execution_status")
      minitest_gen = run_cli("generalize")
      assert_equal "candidates_generated", minitest_gen["status"]
      assert_equal "empty", minitest_gen["domain"]
      assert_equal [true], minitest_gen.dig("candidates", 0, "outputs")
      refute_equal [[]], minitest_gen.dig("candidates", 0, "outputs")
      assert_equal false, minitest_gen["normative_approved"]

      not_spec = File.join(dir, "not_empty_spec.rb")
      File.write(impl, "class Bags; def self.items(code) = [1]; end")
      File.write(not_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is not empty" do
            expect(Bags.items(1)).not_to be_empty
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Bags", "--method", "items")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      refute_equal "empty", not_gen["domain"]
      assert_equal "missing_example", not_gen["status"]
      assert_equal false, not_gen["normative_approved"]
    end
  end

  def test_be_frozen_generates_unapproved_frozen_candidates_without_pinning_the_observed_return
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "bags.rb")
      File.write(impl, 'class Bags; def self.items(code) = "x".freeze; end')
      spec = File.join(dir, "frozen_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is frozen" do
            expect(Bags.items(1)).to be_frozen
          end
        end
      SPEC
      assert_equal true, "x".freeze.frozen?
      refute_equal true, (+"x").frozen?
      assert_equal "x", "x".freeze
      assert_equal "x", +"x"
      extract = run_cli("extract", "--spec", spec, "--class", "Bags", "--method", "items")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      assert_equal "x", extract.fetch("expectations").first.fetch("observed_value")
      assert_equal true, extract.fetch("expectations").first.fetch("observed_frozen")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "frozen", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "frozen_predicate", gen["output_interpretation"]
      assert_equal [true], gen.dig("candidates", 0, "outputs")
      refute_equal ["x"], gen.dig("candidates", 0, "outputs")
      assert_equal [true], gen.fetch("training_examples_checked").map { |row| row["observed_frozen"] }
      assert_equal false, gen["normative_approved"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      predicate_answer = run_cli("ask", "--input", "[1]")
      assert_equal "return_value_is_frozen", predicate_answer["observed_target"]
      assert_equal "frozen_predicate", predicate_answer["answer_interpretation"]
      assert_equal true, predicate_answer.dig("candidate_outputs", 0, "output")
      refute_equal "x", predicate_answer.dig("candidate_outputs", 0, "output")
      concrete_answer = run_cli("ask", "--input", "[1]", "--observed-target", "return_value", expect_success: false)
      assert_equal "unsupported", concrete_answer["status"]
      assert_nil concrete_answer["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "frozen_value", replay["comparison_mode"]
      assert_equal "verified_on_probes", replay["translation"]
      assert_operator replay.fetch("checked_output_probes"), :>, 0
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, 'class Bags; def self.items(code) = "y".freeze; end')
      other = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", other["status"], other.inspect
      File.write(impl, 'class Bags; def self.items(code) = +"x"; end')
      unfrozen = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", unfrozen["status"], unfrozen.inspect
      File.write(impl, "class Bags; def self.items(code) = 1; end")
      integer = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", integer["status"], integer.inspect

      File.write(impl, 'class Bags; def self.items(code) = +"x"; end')
      failed_spec = File.join(dir, "failed_frozen_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "claims frozen" do
            expect(Bags.items(1)).to be_frozen
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Bags", "--method", "items")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]
      assert_equal false, failed["normative_approved"]

      not_spec = File.join(dir, "not_frozen_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is not frozen" do
            expect(Bags.items(1)).not_to be_frozen
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Bags", "--method", "items")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      refute_equal "frozen", not_gen["domain"]
      assert_equal "missing_example", not_gen["status"]
      assert_equal false, not_gen["normative_approved"]

      File.write(impl, 'class Bags; def self.items(code) = "x".freeze; end')
      minitest = File.join(dir, "frozen_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "bags"
        class BagsTest < Minitest::Test
          def test_frozen
            assert Bags.items(1).frozen?
          end
        end
      TEST
      minitest_extract = run_cli("extract", "--minitest", minitest, "--class", "Bags", "--method", "items")
      assert_equal "assert", minitest_extract.fetch("expectations").first.dig("matcher", "name")
      minitest_gen = run_cli("generalize", expect_success: false)
      refute_equal "frozen", minitest_gen["domain"]
      refute_equal "candidates_generated", minitest_gen["status"]
    end
  end

  def test_exist_generates_unapproved_exist_candidates_without_pinning_the_observed_path
    require "pathname"
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      present = File.join(dir, "present.txt")
      other = File.join(dir, "other.txt")
      missing = File.join(dir, "missing.txt")
      File.write(present, "x")
      File.write(other, "y")
      impl = File.join(dir, "bags.rb")
      File.write(impl, "require 'pathname'\nclass Bags; def self.items(code) = Pathname.new(#{present.inspect}); end")
      spec = File.join(dir, "exist_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "exists" do
            expect(Bags.items(1)).to exist
          end
        end
      SPEC
      assert_equal true, Pathname.new(present).exist?
      assert_equal false, Pathname.new(missing).exist?
      refute_equal true, present.respond_to?(:exist?)
      extract = run_cli("extract", "--spec", spec, "--class", "Bags", "--method", "items")
      assert_equal "passed", extract.fetch("expectations").first.fetch("execution_status")
      assert_nil extract.fetch("expectations").first.fetch("observed_value")
      assert_equal true, extract.fetch("expectations").first.fetch("observed_exist")
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "exist", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "exist_predicate", gen["output_interpretation"]
      assert_equal [true], gen.dig("candidates", 0, "outputs")
      refute_equal [present], gen.dig("candidates", 0, "outputs")
      assert_equal [true], gen.fetch("training_examples_checked").map { |row| row["observed_exist"] }
      assert_equal false, gen["normative_approved"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      predicate_answer = run_cli("ask", "--input", "[1]")
      assert_equal "return_value_exists", predicate_answer["observed_target"]
      assert_equal "exist_predicate", predicate_answer["answer_interpretation"]
      assert_equal true, predicate_answer.dig("candidate_outputs", 0, "output")
      refute_equal present, predicate_answer.dig("candidate_outputs", 0, "output")
      concrete_answer = run_cli("ask", "--input", "[1]", "--observed-target", "return_value", expect_success: false)
      assert_equal "unsupported", concrete_answer["status"]
      assert_nil concrete_answer["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "exist_value", replay["comparison_mode"]
      assert_equal "verified_on_probes", replay["translation"]
      assert_operator replay.fetch("checked_output_probes"), :>, 0
      assert_equal false, replay["impl_correspondence_verified"]
      File.write(impl, "require 'pathname'\nclass Bags; def self.items(code) = Pathname.new(#{other.inspect}); end")
      other_path = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", other_path["status"], other_path.inspect
      File.write(impl, "require 'pathname'\nclass Bags; def self.items(code) = Pathname.new(#{missing.inspect}); end")
      missing_path = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", missing_path["status"], missing_path.inspect
      File.write(impl, "class Bags; def self.items(code) = #{present.inspect}; end")
      string_path = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", string_path["status"], string_path.inspect
      File.write(impl, "class Bags; def self.items(code) = raise('boom'); end")
      raised = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", raised["status"], raised.inspect

      File.write(impl, "require 'pathname'\nclass Bags; def self.items(code) = Pathname.new(#{missing.inspect}); end")
      failed_spec = File.join(dir, "failed_exist_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "claims exist" do
            expect(Bags.items(1)).to exist
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Bags", "--method", "items")
      refute_equal "passed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]
      assert_equal false, failed["normative_approved"]

      not_spec = File.join(dir, "not_exist_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "does not exist" do
            expect(Bags.items(1)).not_to exist
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Bags", "--method", "items")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "candidates_generated", not_gen["status"]
      refute_equal "exist", not_gen["domain"]
      assert_equal "missing_example", not_gen["status"]
      assert_equal false, not_gen["normative_approved"]

      File.write(impl, "class Bags; def self.items(code) = #{present.inspect}; end")
      string_spec = File.join(dir, "string_exist_spec.rb")
      File.write(string_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "claims string exist" do
            expect(Bags.items(1)).to exist
          end
        end
      SPEC
      string_extract = run_cli("extract", "--spec", string_spec, "--class", "Bags", "--method", "items")
      refute_equal "passed", string_extract.fetch("expectations").first.fetch("execution_status")
      string_gen = run_cli("generalize", expect_success: false)
      refute_equal "exist", string_gen["domain"]
      refute_equal "candidates_generated", string_gen["status"]

      minitest = File.join(dir, "exist_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "bags"
        class BagsTest < Minitest::Test
          def test_path
            assert_path_exists Bags.items(1)
          end
        end
      TEST
      minitest_extract = run_cli("extract", "--minitest", minitest, "--class", "Bags", "--method", "items")
      assert_equal "assert_path_exists", minitest_extract.fetch("expectations").first.dig("matcher", "name")
      minitest_gen = run_cli("generalize", expect_success: false)
      refute_equal "exist", minitest_gen["domain"]
      refute_equal "candidates_generated", minitest_gen["status"]
    end
  end

  def test_instance_and_kind_checks_generate_unapproved_candidates_from_the_live_class
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "bags.rb")
      File.write(impl, 'class Bags; def self.items(code) = "x"; end')
      spec = File.join(dir, "instance_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is a string instance" do
            expect(Bags.items(1)).to be_an_instance_of(String)
          end
        end
      SPEC
      token = Class.new(String)
      sample = token.new("x")
      assert_equal true, "x".instance_of?(String)
      refute_equal true, "x".instance_of?(Object)
      assert_equal true, "x".is_a?(Object)
      assert_equal true, sample.is_a?(String)
      refute_equal true, sample.instance_of?(String)
      assert_equal "x", JSON.parse(JSON.generate(sample))
      extract = run_cli("extract", "--spec", spec, "--class", "Bags", "--method", "items")
      row = extract.fetch("expectations").first
      assert_equal "passed", row.fetch("execution_status")
      assert_equal "x", row.fetch("observed_value")
      assert_equal "String", row.fetch("observed_class")
      assert_includes row.fetch("observed_ancestors"), "String"
      gen = run_cli("generalize")
      assert_equal "candidates_generated", gen["status"]
      assert_equal "instance_of", gen["domain"]
      refute_equal "lookup", gen["domain"]
      assert_equal "instance_of_predicate", gen["output_interpretation"]
      assert_equal [true], gen.dig("candidates", 0, "outputs")
      refute_equal ["x"], gen.dig("candidates", 0, "outputs")
      assert_equal ["String"], gen.fetch("training_examples_checked").map { |item| item["observed_class"] }
      assert_equal false, gen["normative_approved"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      predicate_answer = run_cli("ask", "--input", "[1]")
      assert_equal "return_value_is_instance_of", predicate_answer["observed_target"]
      assert_equal true, predicate_answer.dig("candidate_outputs", 0, "output")
      refute_equal "x", predicate_answer.dig("candidate_outputs", 0, "output")
      concrete_answer = run_cli("ask", "--input", "[1]", "--observed-target", "return_value", expect_success: false)
      assert_equal "unsupported", concrete_answer["status"]
      assert_nil concrete_answer["answer"]
      replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", replay["status"], replay.inspect
      assert_equal "instance_of_class", replay["comparison_mode"]
      assert_equal "verified_on_probes", replay["translation"]
      assert_operator replay.fetch("checked_output_probes"), :>=, 2
      File.write(impl, "class Bags; def self.items(code) = 1; end")
      integer_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", integer_replay["status"], integer_replay.inspect
      File.write(impl, "class Bags; def self.items(code) = raise('boom'); end")
      raised = run_cli("correspond", "--impl-file", impl)
      assert_equal "unknown", raised["status"], raised.inspect

      File.write(impl, 'class Bags; def self.items(code) = "x"; end')
      failed_spec = File.join(dir, "failed_instance_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "claims integer instance" do
            expect(Bags.items(1)).to be_an_instance_of(Integer)
          end
        end
      SPEC
      failed_extract = run_cli("extract", "--spec", failed_spec, "--class", "Bags", "--method", "items")
      assert_equal "failed", failed_extract.fetch("expectations").first.fetch("execution_status")
      failed = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", failed["status"]
      assert_equal false, failed["normative_approved"]

      not_spec = File.join(dir, "not_instance_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is not an integer" do
            expect(Bags.items(1)).not_to be_an_instance_of(Integer)
          end
        end
      SPEC
      not_extract = run_cli("extract", "--spec", not_spec, "--class", "Bags", "--method", "items")
      assert_equal "passed", not_extract.fetch("expectations").first.fetch("execution_status")
      not_gen = run_cli("generalize", expect_success: false)
      refute_equal "instance_of", not_gen["domain"]
      assert_equal "missing_example", not_gen["status"]

      File.write(impl, <<~RUBY)
        class Token < String; end
        class Bags; def self.items(code) = Token.new("x"); end
      RUBY
      token_spec = File.join(dir, "token_instance_spec.rb")
      File.write(token_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is a Token instance" do
            expect(Bags.items(1)).to be_an_instance_of(Token)
          end
        end
      SPEC
      token_extract = run_cli("extract", "--spec", token_spec, "--class", "Bags", "--method", "items")
      token_row = token_extract.fetch("expectations").first
      assert_equal "passed", token_row.fetch("execution_status")
      assert_equal "x", token_row.fetch("observed_value")
      assert_equal "Token", token_row.fetch("observed_class")
      refute_equal "String", token_row.fetch("observed_class")
      token_gen = run_cli("generalize")
      assert_equal "candidates_generated", token_gen["status"]
      assert_equal "instance_of", token_gen["domain"]
      assert_equal ["Token"], token_gen.fetch("training_examples_checked").map { |item| item["observed_class"] }
      token_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", token_replay["status"], token_replay.inspect
      File.write(impl, 'class Bags; def self.items(code) = "x"; end')
      string_vs_token = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", string_vs_token["status"], string_vs_token.inspect

      File.write(impl, <<~RUBY)
        class Token < String; end
        class Bags; def self.items(code) = Token.new("x"); end
      RUBY
      token_string_spec = File.join(dir, "token_as_string_spec.rb")
      File.write(token_string_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "claims String instance" do
            expect(Bags.items(1)).to be_an_instance_of(String)
          end
        end
      SPEC
      token_string_extract = run_cli("extract", "--spec", token_string_spec, "--class", "Bags", "--method", "items")
      assert_equal "failed", token_string_extract.fetch("expectations").first.fetch("execution_status")
      token_string_gen = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", token_string_gen["status"]

      kind_spec = File.join(dir, "token_kind_spec.rb")
      File.write(kind_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is a kind of String" do
            expect(Bags.items(1)).to be_a_kind_of(String)
          end
        end
      SPEC
      kind_extract = run_cli("extract", "--spec", kind_spec, "--class", "Bags", "--method", "items")
      kind_row = kind_extract.fetch("expectations").first
      assert_equal "passed", kind_row.fetch("execution_status")
      assert_equal "Token", kind_row.fetch("observed_class")
      assert_includes kind_row.fetch("observed_ancestors"), "String"
      kind_gen = run_cli("generalize")
      assert_equal "candidates_generated", kind_gen["status"]
      assert_equal "kind_of", kind_gen["domain"]
      assert_equal "kind_of_predicate", kind_gen["output_interpretation"]
      kind_replay = run_cli("correspond", "--impl-file", impl)
      assert_equal "matched_on_probes", kind_replay["status"], kind_replay.inspect
      File.write(impl, "class Bags; def self.items(code) = 1; end")
      kind_int = run_cli("correspond", "--impl-file", impl)
      assert_equal "counterexample", kind_int["status"], kind_int.inspect

      File.write(impl, 'class Bags; def self.items(code) = "x"; end')
      object_spec = File.join(dir, "object_kind_spec.rb")
      File.write(object_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is a kind of Object" do
            expect(Bags.items(1)).to be_a(Object)
          end
        end
      SPEC
      object_extract = run_cli("extract", "--spec", object_spec, "--class", "Bags", "--method", "items")
      assert_equal "passed", object_extract.fetch("expectations").first.fetch("execution_status")
      object_gen = run_cli("generalize")
      assert_equal "kind_of", object_gen["domain"]
      object_instance_spec = File.join(dir, "object_instance_spec.rb")
      File.write(object_instance_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "claims Object instance" do
            expect(Bags.items(1)).to be_an_instance_of(Object)
          end
        end
      SPEC
      object_instance_extract = run_cli("extract", "--spec", object_instance_spec, "--class", "Bags", "--method", "items")
      assert_equal "failed", object_instance_extract.fetch("expectations").first.fetch("execution_status")
      object_instance_gen = run_cli("generalize", expect_success: false)
      assert_equal "missing_example", object_instance_gen["status"]

      minitest = File.join(dir, "class_test.rb")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "bags"
        class BagsTest < Minitest::Test
          def test_class
            assert_instance_of String, Bags.items(1)
          end
        end
      TEST
      minitest_extract = run_cli("extract", "--minitest", minitest, "--class", "Bags", "--method", "items")
      minitest_row = minitest_extract.fetch("expectations").first
      assert_equal "assert_instance_of", minitest_row.dig("matcher", "name")
      assert_equal "String", minitest_row.fetch("observed_class")
      minitest_gen = run_cli("generalize")
      assert_equal "instance_of", minitest_gen["domain"]
      assert_equal false, minitest_gen["normative_approved"]

      refute_minitest = File.join(dir, "refute_class_test.rb")
      File.write(refute_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "bags"
        class BagsTest < Minitest::Test
          def test_class
            refute_instance_of Integer, Bags.items(1)
          end
        end
      TEST
      refute_extract = run_cli("extract", "--minitest", refute_minitest, "--class", "Bags", "--method", "items")
      assert_equal "refute_instance_of", refute_extract.fetch("expectations").first.dig("matcher", "name")
      refute_gen = run_cli("generalize", expect_success: false)
      refute_equal "instance_of", refute_gen["domain"]
      refute_equal "candidates_generated", refute_gen["status"]
    end
  end

  def test_instance_of_generalization_scores_runtime_confirmed_holdout
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "class_rule.rb")
      File.write(impl, 'class ClassRule; def self.value(code) = "v#{code}"; end')
      spec = File.join(dir, "class_rule_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "class_rule"
        RSpec.describe ClassRule do
          it("one") { expect(ClassRule.value(1)).to be_an_instance_of(String) }
          it("two") { expect(ClassRule.value(2)).to be_an_instance_of(String) }
          it("three") { expect(ClassRule.value(3)).to be_an_instance_of(String) }
          it("four") { expect(ClassRule.value(4)).to be_an_instance_of(String) }
        end
      SPEC

      extracted = run_cli("extract", "--spec", spec, "--class", "ClassRule", "--method", "value")
      assert_equal 4, extracted.dig("counts", "success")
      generated = run_cli("generalize", "--domain", "instance_of", "--holdout-ratio", "0.25")

      assert_equal "instance_of_predicate", generated.fetch("output_interpretation")
      assert_equal "finite_holdout_examples_only", generated.dig("holdout_evaluation", "scope")
      assert_equal "matched_on_holdout", generated.dig("holdout_evaluation", "status"),
                   generated.dig("holdout_evaluation", "candidate_results").inspect
      refute generated.fetch("candidates").any? { |candidate| candidate["normative_approved"] }
    end
  end

  def test_respond_to_generalization_scores_runtime_confirmed_holdout
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "method_rule.rb")
      File.write(impl, 'class MethodRule; def self.value(code) = "v#{code}"; end')
      spec = File.join(dir, "method_rule_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "method_rule"
        RSpec.describe MethodRule do
          it("one") { expect(MethodRule.value(1)).to respond_to(:length) }
          it("two") { expect(MethodRule.value(2)).to respond_to(:length) }
          it("three") { expect(MethodRule.value(3)).to respond_to(:length) }
          it("four") { expect(MethodRule.value(4)).to respond_to(:length) }
        end
      SPEC

      extracted = run_cli("extract", "--spec", spec, "--class", "MethodRule", "--method", "value")
      assert_equal 4, extracted.dig("counts", "success")
      generated = run_cli("generalize", "--domain", "respond_to", "--holdout-ratio", "0.25")

      assert_equal "respond_to_predicate", generated.fetch("output_interpretation")
      assert_equal "finite_holdout_examples_only", generated.dig("holdout_evaluation", "scope")
      assert_equal "matched_on_holdout", generated.dig("holdout_evaluation", "status"),
                   generated.dig("holdout_evaluation", "candidate_results").inspect
    end
  end

  def test_frozen_generalization_scores_structured_runtime_holdout
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      impl = File.join(dir, "frozen_rule.rb")
      File.write(impl, 'class FrozenRule; def self.value(code) = "fixed".freeze; end')
      spec = File.join(dir, "frozen_rule_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "frozen_rule"
        RSpec.describe FrozenRule do
          it("one") { expect(FrozenRule.value(1)).to be_frozen }
          it("two") { expect(FrozenRule.value(2)).to be_frozen }
          it("three") { expect(FrozenRule.value(3)).to be_frozen }
          it("four") { expect(FrozenRule.value(4)).to be_frozen }
        end
      SPEC

      extracted = run_cli("extract", "--spec", spec, "--class", "FrozenRule", "--method", "value")
      assert_equal 4, extracted.dig("counts", "success")
      generated = run_cli("generalize", "--domain", "frozen", "--holdout-ratio", "0.25")

      assert_equal "frozen_predicate", generated.fetch("output_interpretation")
      assert_equal "finite_holdout_examples_only", generated.dig("holdout_evaluation", "scope")
      assert_equal "matched_on_holdout", generated.dig("holdout_evaluation", "status"),
                   generated.dig("holdout_evaluation", "candidate_results").inspect
    end
  end

  def test_default_extract_keeps_contain_exactly_unordered
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      _impl, spec = write_tags_app(dir, <<~SPEC)
        expect(Tags.for(1)).to contain_exactly(1, 2)
        expect(Tags.for(0)).to contain_exactly(9)
      SPEC
      extract = run_cli("extract", "--spec", spec, "--class", "Tags", "--method", "for")
      perm = extract.fetch("expectations").find { |row| row.dig("operation", "args") == [1] }
      independent = [2, 1]
      assert_equal true, independent.tally == [1, 2].tally
      refute_equal [1, 2], independent
      refute_nil perm
      assert_equal "extracted", perm["extraction_status"]
      assert_equal [1, 2], perm["expected_value"]
      assert_equal [2, 1], perm["observed_value"]
      assert_equal "passed", perm["execution_status"]

      gen = run_cli("generalize")
      assert_equal "collection", gen["domain"]
      assert_equal "candidates_generated", gen["status"]
      assert_equal false, gen["normative_approved"]
      dist = run_cli("distinguish")
      assert_equal "order_underspecified", dist["status"]
      refute_equal "unique_on_observed_inputs", dist["status"]
    end
  end
end
