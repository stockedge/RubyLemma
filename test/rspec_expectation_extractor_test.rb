# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "fileutils"
require "stringio"
require "open3"
require "rspec/expectations"
require_relative "../lib/rails_formal/rspec_expectation_extractor"
require_relative "../tools/verify_rspec_expectation_evidence"

class RSpecExpectationExtractorTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  FIXTURE_DIR = File.join(REPO_ROOT, "test", "fixtures", "rspec_expectation_extractor")
  SPEC_PATH = File.join(FIXTURE_DIR, "amount_approval_rule_spec.rb")
  LIB_PATH = File.join(FIXTURE_DIR, "amount_approval_rule.rb")

  def test_extracts_all_expectations_with_required_fields_and_runtime_correspondence
    res = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
      spec_path: SPEC_PATH,
      target_class: "NeutralAmountApprovalRule",
      target_method: "approvable?",
      input_types_and_units: { "amount_yen" => { "type" => "integer", "unit" => "JPY" } },
      repo_root: REPO_ROOT
    )

    assert_equal "rails_formal_rspec_expectation_ir", res["kind"]
    assert_equal 7, res.fetch("expectations").length, "must preserve all 7 expects across 4 examples without dropping multi-expect examples"
    environment = res.dig("runtime_probe", "runtime_environment")
    assert_equal "unchanged", res.dig("runtime_probe", "runtime_environment_status")
    assert_equal "ruby", environment.fetch("ruby_engine")
    assert_match(/\A[0-9a-f]{64}\z/, environment.fetch("ruby_executable_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, environment.fetch("observer_source_sha256"))
    assert_match(/\A\d+\.\d+/, environment.fetch("rspec_version"))
    assert_equal environment.fetch("locked_rspec_core_version"), environment.fetch("rspec_version")
    assert_equal environment.fetch("rspec_version"),
      res.dig("runtime_probe", "trace_payload", "runtime_environment", "rspec_version")

    relative = "test/fixtures/rspec_expectation_extractor/amount_approval_rule_spec.rb"
    assert_equal relative, res["spec_path"]
    refute_includes JSON.generate(res), REPO_ROOT
    res.fetch("expectations").each do |row|
      assert_equal relative, row.dig("source_location", "file")
      assert_equal relative, row.dig("runtime_evidence", 0, "call_site", "file")
    end

    # Check required fields on every extracted expectation
    required_keys = %w[
      example_id expectation_id revision source_location source_digest
      setup input_types_and_units operation matcher expected_value observed_value
      state_and_side_effects preconditions stubs_and_mocks
      extraction_status execution_status hypothesis_only
    ]
    res["expectations"].each do |exp|
      required_keys.each { |k| assert exp.key?(k), "missing required key #{k} in #{exp['expectation_id']}" }
      assert_kind_of Array, exp["setup"]
      assert_equal({ "amount_yen" => { "type" => "integer", "unit" => "JPY" } }, exp["input_types_and_units"])
      assert_kind_of Array, exp["preconditions"]
      assert_kind_of Array, exp["stubs_and_mocks"]
    end

    # First example has 3 expects, all passed with observed == expected
    ex1 = res["expectations"].select { |e| e["example_description"].include?("up to 100_000") }
    assert_equal 3, ex1.length
    assert_equal [0, 50_000, 100_000], ex1.map { |e| e.dig("operation", "args", 0) }
    assert ex1.all? { |e| e["extraction_status"] == "extracted" && e["execution_status"] == "passed" && e["observed_value"] == true && e["expected_value"] == true }

    # Second example includes `.not_to eq(true)`
    ex2 = res["expectations"].select { |e| e["example_description"].include?("rejects amounts") }
    assert_equal 2, ex2.length
    neg_exp = ex2[1]
    assert_equal "not_to", neg_exp.dig("matcher", "polarity")
    assert_equal "eq", neg_exp.dig("matcher", "name")
    assert_equal true, neg_exp["expected_value"]
    assert_equal false, neg_exp["observed_value"]
    assert_equal "passed", neg_exp["execution_status"]

    # Pending example recorded with hypothesis_only=true and pending status
    pend = res["expectations"].find { |e| e["example_description"].include?("pending") }
    assert_equal "pending", pend["execution_status"]
    assert_equal true, pend["hypothesis_only"]

    # Unsupported matcher recorded with explicit reason
    unsup = res["expectations"].find { |e| e["example_description"].include?("unsupported matcher") }
    assert_equal "unsupported_matcher", unsup["extraction_status"]
    assert_equal "satisfy", unsup.dig("matcher", "name")
    refute_empty unsup["unsupported_reason"].to_s
  end

  def test_locked_rspec_core_version_requires_one_lockfile_entry
    Dir.mktmpdir("rspec-lock-binding") do |dir|
      lockfile = File.join(dir, "Gemfile.lock")
      File.write(lockfile, "GEM\n  specs:\n    rspec-core (3.13.7)\n", encoding: "utf-8")
      assert_equal "3.13.7", RailsFormal::RSpecExpectationExtractor.locked_rspec_core_version(lockfile)

      File.write(lockfile, "GEM\n  specs:\n    rspec-core (3.13.7)\n    rspec-core (3.14.0)\n", encoding: "utf-8")
      assert_nil RailsFormal::RSpecExpectationExtractor.locked_rspec_core_version(lockfile)
      assert_nil RailsFormal::RSpecExpectationExtractor.locked_rspec_core_version(File.join(dir, "missing.lock"))
    end
  end

  def test_negative_inverting_only_expected_value_changes_ir
    Dir.mktmpdir("rspec-flip-exp") do |dir|
      FileUtils.cp(LIB_PATH, dir)
      spec_copy = File.join(dir, "amount_approval_rule_spec.rb")
      flipped = File.read(SPEC_PATH).sub("approvable?(50_000)).to eq(true)", "approvable?(50_000)).to eq(false)")
      File.write(spec_copy, flipped)

      res = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec_copy,
        target_class: "NeutralAmountApprovalRule",
        target_method: "approvable?",
        input_types_and_units: { "amount_yen" => { "type" => "integer", "unit" => "JPY" } },
        repo_root: REPO_ROOT
      )

      target = res["expectations"].find { |e| e.dig("operation", "args") == [50_000] }
      assert_equal false, target["expected_value"], "IR expected_value must reflect inverted expectation"
      assert_equal true, target["observed_value"], "observed_value must remain actual runtime return value"
      assert_equal "failed", target["execution_status"]
    end
  end

  def test_negative_inverting_only_implementation_preserves_ir_expectation_and_reports_observation_diff
    Dir.mktmpdir("rspec-flip-impl") do |dir|
      impl_copy = File.join(dir, "amount_approval_rule.rb")
      File.write(impl_copy, File.read(LIB_PATH).sub("amount_yen <= MAX_AUTO_APPROVAL_YEN", "amount_yen < 0"))
      spec_copy = File.join(dir, "amount_approval_rule_spec.rb")
      FileUtils.cp(SPEC_PATH, spec_copy)

      res = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec_copy,
        target_class: "NeutralAmountApprovalRule",
        target_method: "approvable?",
        input_types_and_units: { "amount_yen" => { "type" => "integer", "unit" => "JPY" } },
        repo_root: REPO_ROOT
      )

      target = res["expectations"].find { |e| e.dig("operation", "args") == [0] }
      assert_equal true, target["expected_value"], "failing test MUST NOT overwrite expected_value with observed_value"
      assert_equal false, target["observed_value"]
      assert_equal "failed", target["execution_status"]
      assert_equal true, target["observation_differs_from_expectation"]
    end
  end

  def test_negative_ambiguous_multiple_calls_zero_examples_and_mock_assumptions
    Dir.mktmpdir("rspec-edge") do |dir|
      FileUtils.cp(LIB_PATH, dir)

      # Ambiguous: method called twice inside example, only 1 expect -> ambiguous_correspondence
      ambig_spec = File.join(dir, "ambig_spec.rb")
      File.write(ambig_spec, <<~RUBY)
        require_relative "amount_approval_rule"
        RSpec.describe NeutralAmountApprovalRule do
          it "calls method extra times and uses stub" do
            allow(NeutralAmountApprovalRule).to receive(:approvable?).and_call_original
            NeutralAmountApprovalRule.approvable?(10)
            expect(NeutralAmountApprovalRule.approvable?(20)).to eq(true)
          end
        end
      RUBY

      res_amb = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: ambig_spec,
        target_class: "NeutralAmountApprovalRule",
        target_method: "approvable?",
        input_types_and_units: { "amount_yen" => { "type" => "integer", "unit" => "JPY" } },
        repo_root: REPO_ROOT
      )
      exp = res_amb["expectations"].first
      assert_equal "ambiguous_correspondence", exp["extraction_status"]
      refute_empty exp["stubs_and_mocks"], "mock/stub usage must be preserved as assumption"
      assert_includes exp["stubs_and_mocks"].map { |m| m["kind"] }, "allow"
      assert_includes exp["stubs_and_mocks"].map { |m| m["kind"] }, "receive"
      assert exp["preconditions"].any? { |p| p.start_with?("mock_dependency:allow@L") },
             "mock dependency must be recorded as an explicit precondition"
      %w[setup input_types_and_units preconditions stubs_and_mocks].each do |k|
        assert exp.key?(k), "missing metadata key #{k} on ambiguous record"
      end

      # Zero examples spec
      zero_spec = File.join(dir, "zero_spec.rb")
      File.write(zero_spec, "RSpec.describe 'empty' do\nend\n")
      res_zero = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: zero_spec,
        target_class: "NeutralAmountApprovalRule",
        target_method: "approvable?",
        input_types_and_units: {},
        repo_root: REPO_ROOT
      )
      assert_equal "zero_examples", res_zero["spec_execution_status"]
      assert_equal 0, res_zero["expectations"].length
    end
  end

  def test_basic_metadata_records_setup_and_explicit_empty_inputs
    Dir.mktmpdir("rspec-basic-metadata") do |dir|
      spec = File.join(dir, "metadata_spec.rb")
      File.write(spec, <<~RUBY, encoding: "utf-8")
        RSpec.describe "basic metadata" do
          before do
            @base = 2
          end

          it "records before hook and local setup while keeping missing inputs explicit" do
            expected = @base
            expect(expected).to eq(2)
          end
        end
      RUBY

      res = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec,
        target_class: "MetadataDummy",
        target_method: "value",
        repo_root: REPO_ROOT
      )
      exp = res.fetch("expectations").first
      assert_equal({}, exp["input_types_and_units"], "absent input metadata must be an explicit empty hash")
      assert_equal [], exp["preconditions"], "absent mock dependencies must be an explicit empty array"
      assert_equal [], exp["stubs_and_mocks"], "absent stubs must be an explicit empty array"
      assert_includes exp["setup"].map { |s| s["kind"] }, "before"
      assert_includes exp["setup"].map { |s| s["kind"] }, "local_setup"
      assert_includes exp["setup"].map { |s| s["excerpt"] }, "expected = @base"
    end
  end

  def test_work1_contain_exactly_and_match_array_keep_unordered_members_and_reject_mismatch
    Dir.mktmpdir("rspec-work1-contain") do |dir|
      spec = File.join(dir, "contain_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "collection matchers" do
          it "accepts a permutation" do
            expect([2, 1]).to contain_exactly(1, 2)
            expect([2, 1]).to match_array([1, 2])
          end

          it "rejects an extra member" do
            expect([1, 2, 3]).to contain_exactly(1, 2)
          end

          it "keeps a non-literal member unsupported" do
            member = 2
            expect([2, 1]).to contain_exactly(1, member)
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      independent = [2, 1]
      assert_equal true, independent.tally == [1, 2].tally
      refute_equal [1, 2], independent
      refute_equal true, [1, 2, 3].tally == [1, 2].tally

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "CollectionDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      perm = rows.find { |row| row.dig("matcher", "name") == "contain_exactly" && row["expected_value"] == [1, 2] && row.dig("matcher", "polarity") == "to" && row["execution_status"] == "passed" }
      match_array = rows.find { |row| row.dig("matcher", "name") == "match_array" && row["expected_value"] == [1, 2] }
      extra = rows.find { |row| row.dig("matcher", "name") == "contain_exactly" && row.dig("operation", "raw") == "[1, 2, 3]" }
      nonlocal = rows.find { |row| row.dig("matcher", "name") == "contain_exactly" && row["extraction_status"] != "extracted" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil perm
      assert_equal "extracted", perm["extraction_status"]
      assert_equal [1, 2], perm["expected_value"]
      assert_equal [2, 1], perm["observed_value"]
      refute_equal [1, 2], perm["observed_value"]
      assert_equal "passed", perm["execution_status"]
      refute perm["observation_differs_from_expectation"]

      refute_nil match_array
      assert_equal "extracted", match_array["extraction_status"]
      assert_equal [2, 1], match_array["observed_value"]
      assert_equal "passed", match_array["execution_status"]

      refute_nil extra
      assert_equal [1, 2], extra["expected_value"]
      assert_equal [1, 2, 3], extra["observed_value"]
      assert_equal "failed", extra["execution_status"]
      refute_equal "passed", extra["execution_status"]

      refute_nil nonlocal
      assert_equal "unsupported_expected_expression", nonlocal["extraction_status"]
      refute_equal "extracted", nonlocal["extraction_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_include_start_with_empty_and_match_keep_partial_checks
    tagged = ->(name) { { "type" => "symbol", "name" => name } }
    pair = { "type" => "hash", "entries" => [{ "key" => tagged.call("a"), "value" => 1 }] }
    Dir.mktmpdir("rspec-work1-partial") do |dir|
      spec = File.join(dir, "partial_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "partial matchers" do
          it "keeps every include member" do
            expect([1, 2, 4]).to include(2, 4)
            expect({ a: 1, b: 2 }).to include(a: 1)
            expect([:ok, :ng]).to include(:ok)
          end

          it "rejects a missing include member" do
            expect([1, 2, 4]).to include(2, 9)
          end

          it "rejects a wrong hash pair value" do
            expect({ a: 1, b: 2 }).to include(a: 2)
          end

          it "rejects a string member on a symbol array" do
            expect([:ok, :ng]).to include("ok")
          end

          it "keeps prefix empty and match checks" do
            expect("alpha").to start_with("al")
            expect("alpha").to end_with("ha")
            expect([]).to be_empty
            expect("alpha").to match(/al/)
          end

          it "rejects a missing prefix" do
            expect("alpha").to start_with("zz")
          end

          it "rejects a non-empty value" do
            expect([1]).to be_empty
          end

          it "rejects a missing pattern" do
            expect("alpha").to match(/zz/)
          end

          it "keeps a non-literal include member unsupported" do
            member = 4
            expect([1, 2, 4]).to include(2, member)
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      independent = [1, 2, 4]
      assert_equal true, [2, 4].all? { |member| independent.include?(member) }
      refute [2, 9].all? { |member| independent.include?(member) }
      refute_equal [2, 4], independent
      hash = { a: 1, b: 2 }
      assert_equal true, hash[:a] == 1
      refute_equal 2, hash[:a]
      refute [:ok, :ng].include?("ok")

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "PartialDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      present = rows.find { |row| row["expected_members"] == [2, 4] && row.dig("matcher", "polarity") == "to" && row["execution_status"] == "passed" }
      missing = rows.find { |row| row["expected_members"] == [2, 9] }
      hash_ok = rows.find { |row| row["expected_members"] == [pair] && row["execution_status"] == "passed" }
      hash_bad = rows.find { |row| row.dig("expected_members", 0).is_a?(Hash) && row.dig("expected_members", 0, "entries", 0, "value") == 2 }
      symbol_ok = rows.find { |row| row["expected_members"] == [tagged.call("ok")] && row["execution_status"] == "passed" }
      string_on_symbol = rows.find { |row| row["expected_members"] == ["ok"] }
      prefix = rows.find { |row| row.dig("matcher", "name") == "start_with" && row["expected_value"] == "al" && row["execution_status"] == "passed" }
      suffix = rows.find { |row| row.dig("matcher", "name") == "end_with" && row["expected_value"] == "ha" }
      empty = rows.find { |row| row.dig("matcher", "name") == "be_empty" && row.dig("operation", "raw") == "[]" }
      matched = rows.find { |row| row.dig("matcher", "name") == "match" && row["expected_value"] == "/al/" && row["execution_status"] == "passed" }
      bad_prefix = rows.find { |row| row.dig("matcher", "name") == "start_with" && row["expected_value"] == "zz" }
      bad_empty = rows.find { |row| row.dig("matcher", "name") == "be_empty" && row.dig("operation", "raw") == "[1]" }
      bad_match = rows.find { |row| row.dig("matcher", "name") == "match" && row["expected_value"] == "/zz/" }
      nonlocal = rows.find { |row| row.dig("matcher", "name") == "include" && row["extraction_status"] != "extracted" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil present
      assert_equal "extracted", present["extraction_status"]
      assert_equal [2, 4], present["expected_members"]
      refute_equal 2, present["expected_members"]
      assert_equal [1, 2, 4], present["observed_value"]
      refute_equal [2, 4], present["observed_value"]
      assert_equal "passed", present["execution_status"]

      refute_nil missing
      assert_equal [2, 9], missing["expected_members"]
      assert_equal "failed", missing["execution_status"]
      refute_equal "passed", missing["execution_status"]

      refute_nil hash_ok
      assert_equal pair, hash_ok["expected_members"].first
      assert_equal "passed", hash_ok["execution_status"]
      refute_nil hash_bad
      assert_equal "failed", hash_bad["execution_status"]
      refute_equal "passed", hash_bad["execution_status"]

      refute_nil symbol_ok
      assert_equal [tagged.call("ok")], symbol_ok["expected_members"]
      refute_equal ["ok"], symbol_ok["expected_members"]
      assert_equal "passed", symbol_ok["execution_status"]
      refute_nil string_on_symbol
      assert_equal "failed", string_on_symbol["execution_status"]
      refute_equal "passed", string_on_symbol["execution_status"]

      refute_nil prefix
      assert_equal "extracted", prefix["extraction_status"]
      assert_equal "alpha", prefix["observed_value"]
      assert_equal "passed", prefix["execution_status"]
      refute_nil suffix
      assert_equal "passed", suffix["execution_status"]
      refute_nil empty
      assert_equal "extracted", empty["extraction_status"]
      assert_equal [], empty["observed_value"]
      assert_equal "passed", empty["execution_status"]
      refute_nil matched
      assert_equal "extracted", matched["extraction_status"]
      assert_equal "passed", matched["execution_status"]

      refute_nil bad_prefix
      assert_equal "failed", bad_prefix["execution_status"]
      refute_equal "passed", bad_prefix["execution_status"]
      refute_nil bad_empty
      assert_equal "failed", bad_empty["execution_status"]
      refute_nil bad_match
      assert_equal "failed", bad_match["execution_status"]
      refute_equal "passed", bad_match["execution_status"]

      refute_nil nonlocal
      assert_equal "unsupported_expected_expression", nonlocal["extraction_status"]
      refute_equal "extracted", nonlocal["extraction_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_start_and_end_with_extract_multiple_and_array_arguments
    Dir.mktmpdir("rspec-sequence-prefix") do |dir|
      spec = File.join(dir, "sequence_prefix_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "sequence prefix matchers" do
          it "accepts multiple expected elements" do
            expect([1, 2, 3]).to start_with(1, 2)
            expect([1, 2, 3]).to end_with(2, 3)
          end

          it "keeps one array argument as an array expectation" do
            expect([1, 2, 3]).to start_with([1, 2])
          end

          it "rejects wrong start elements" do
            expect([1, 2, 3]).to start_with(1, 3)
          end

          it "preserves string matcher multi-argument semantics" do
            expect("alpha").to start_with("a", "l")
          end

          it "rejects wrong end elements" do
            expect([1, 2, 3]).to end_with(1, 3)
          end

          it "preserves string suffix matcher multi-argument semantics" do
            expect("alpha").to end_with("h", "a")
          end
        end
      RUBY

      expected = {
        "start_with" => [[1, 2], [1, 2], [1, 3], ["a", "l"]],
        "end_with" => [[2, 3], [1, 3], ["h", "a"]]
      }
      assert_equal true, [1, 2, 3][0, 2] == [1, 2]
      assert_equal false, [1, 2, 3][0, 2] == [1, 3]
      assert_equal true, [1, 2, 3][-2, 2] == [2, 3]
      assert_equal false, [1, 2, 3][-2, 2] == [1, 3]
      assert_equal false, "alpha"[0, 2] == ["a", "l"]
      assert_equal false, "alpha"[-2, 2] == ["h", "a"]

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "SequencePrefix", target_method: "values", repo_root: REPO_ROOT
      ).fetch("expectations")
      starts = rows.select { |row| row.dig("matcher", "name") == "start_with" }
      ends = rows.select { |row| row.dig("matcher", "name") == "end_with" }
      assert_equal expected.fetch("start_with"), starts.map { |row| row["expected_value"] }
      assert_equal expected.fetch("end_with"), ends.map { |row| row["expected_value"] }
      assert_equal %w[extracted extracted extracted extracted], starts.map { |row| row["extraction_status"] }
      assert_equal %w[extracted extracted extracted], ends.map { |row| row["extraction_status"] }
      assert_equal %w[passed passed failed failed], starts.map { |row| row["execution_status"] }
      assert_equal %w[passed failed failed], ends.map { |row| row["execution_status"] }
    end
  end

  def test_work1_be_within_keeps_delta_and_rejects_out_of_range
    Dir.mktmpdir("rspec-work1-within") do |dir|
      spec = File.join(dir, "within_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "within" do
          it "accepts a value inside the delta" do
            expect(11).to be_within(1).of(10)
            expect(10).to be_within(1).of(10)
          end

          it "rejects a value outside the delta" do
            expect(12).to be_within(1).of(10)
          end

          it "keeps a non-literal delta unsupported" do
            delta = 1
            expect(11).to be_within(delta).of(10)
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal true, (11 - 10).abs <= 1
      assert_equal true, (10 - 10).abs <= 1
      refute_equal true, (12 - 10).abs <= 1

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "WithinDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      inside = rows.find { |row| row.dig("matcher", "name") == "be_within" && row["observed_value"] == 11 }
      exact = rows.find { |row| row.dig("matcher", "name") == "be_within" && row["observed_value"] == 10 }
      outside = rows.find { |row| row.dig("matcher", "name") == "be_within" && row["observed_value"] == 12 }
      nonlocal = rows.find { |row| row.dig("matcher", "name") == "be_within" && row["extraction_status"] != "extracted" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil inside
      assert_equal "extracted", inside["extraction_status"]
      assert_equal({ "delta" => 1, "expected" => 10 }, inside["expected_value"])
      refute_equal 10, inside["expected_value"]
      assert_equal 11, inside["observed_value"]
      assert_equal "passed", inside["execution_status"]

      refute_nil exact
      assert_equal "passed", exact["execution_status"]

      refute_nil outside
      assert_equal({ "delta" => 1, "expected" => 10 }, outside["expected_value"])
      assert_equal 12, outside["observed_value"]
      assert_equal "failed", outside["execution_status"]
      refute_equal "passed", outside["execution_status"]

      refute_nil nonlocal
      assert_equal "unsupported_expected_expression", nonlocal["extraction_status"]
      refute_equal "extracted", nonlocal["extraction_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
      refute_equal "of", inside.dig("matcher", "name")
    end
  end

  def test_work1_truthiness_change_and_raise_error_keep_runtime_outcomes
    Dir.mktmpdir("rspec-work1-block") do |dir|
      spec = File.join(dir, "block_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "block and truthiness" do
          it "keeps Ruby truthiness distinct from nil" do
            expect(1).to be_truthy
            expect(nil).to be_falsey
            expect(nil).to be_nil
          end

          it "rejects false as truthy" do
            expect(false).to be_truthy
          end

          it "rejects false as nil" do
            expect(false).to be_nil
          end

          it "records a matching change" do
            n = 0
            expect { n += 1 }.to change { n }.by(1)
          end

          it "rejects an unchanged value" do
            n = 0
            expect { n += 0 }.to change { n }.by(1)
          end

          it "records a matching from-to change" do
            n = 0
            expect { n = 1 }.to change { n }.from(0).to(1)
          end

          it "rejects a wrong to-value" do
            n = 0
            expect { n = 2 }.to change { n }.from(0).to(1)
          end

          it "records a matching raise" do
            expect { raise RuntimeError, "x" }.to raise_error(RuntimeError)
          end

          it "rejects a missing raise" do
            expect { 1 }.to raise_error(RuntimeError)
          end

          it "rejects an observed exception with the wrong class" do
            expect { raise ArgumentError, "wrong class" }.to raise_error(RuntimeError)
          end

          it "accepts an exception subclass for its expected parent class" do
            expect { raise RuntimeError, "subclass" }.to raise_error(StandardError)
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal true, !!1
      refute_equal true, !!false
      refute_equal true, !!nil
      assert_nil nil
      refute_nil false
      n = 0
      n += 1
      assert_equal 1, n
      m = 0
      m += 0
      refute_equal 1, m

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "BlockDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      truthy = rows.find { |row| row.dig("matcher", "name") == "be_truthy" && row["observed_value"] == 1 }
      falsey = rows.find { |row| row.dig("matcher", "name") == "be_falsey" && row["execution_status"] == "passed" }
      nil_ok = rows.find { |row| row.dig("matcher", "name") == "be_nil" && row["execution_status"] == "passed" }
      truthy_bad = rows.find { |row| row.dig("matcher", "name") == "be_truthy" && row["observed_value"] == false }
      nil_bad = rows.find { |row| row.dig("matcher", "name") == "be_nil" && row["observed_value"] == false }
      change_ok = rows.find { |row| row.dig("matcher", "name") == "change" && row.dig("matcher", "modifier") == "by" && row["execution_status"] == "passed" }
      change_bad = rows.find { |row| row.dig("matcher", "name") == "change" && row.dig("matcher", "modifier") == "by" && row["execution_status"] == "failed" }
      from_to_ok = rows.find { |row| row.dig("matcher", "name") == "change" && row.dig("matcher", "modifier") == "from_to" && row["execution_status"] == "passed" }
      from_to_bad = rows.find { |row| row.dig("matcher", "name") == "change" && row.dig("matcher", "modifier") == "from_to" && row["execution_status"] == "failed" }
      raise_ok = rows.find { |row| row.dig("matcher", "name") == "raise_error" && row["execution_status"] == "passed" }
      raise_bad = rows.find { |row| row.dig("matcher", "name") == "raise_error" && row["execution_status"] == "failed" }
      raise_wrong_class = rows.find { |row| row.dig("matcher", "name") == "raise_error" && row["observed_error_class"] == "ArgumentError" }
      raise_subclass = rows.find { |row| row.dig("matcher", "name") == "raise_error" && row["expected_value"] == "StandardError" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil truthy
      assert_equal "extracted", truthy["extraction_status"]
      assert_equal true, truthy["expected_value"]
      refute_equal true, truthy["observed_value"]
      assert_equal "passed", truthy["execution_status"]
      refute truthy["observation_differs_from_expectation"]

      refute_nil falsey
      assert_equal "extracted", falsey["extraction_status"]
      assert_equal "passed", falsey["execution_status"]
      refute_nil nil_ok
      assert_equal "extracted", nil_ok["extraction_status"]
      assert_nil nil_ok["observed_value"]
      assert_equal "passed", nil_ok["execution_status"]

      refute_nil truthy_bad
      assert_equal "failed", truthy_bad["execution_status"]
      refute_equal "passed", truthy_bad["execution_status"]
      refute_nil nil_bad
      assert_equal false, nil_bad["observed_value"]
      refute_nil nil_bad["observed_value"]
      assert_equal "failed", nil_bad["execution_status"]

      refute_nil change_ok
      assert_equal "extracted", change_ok["extraction_status"]
      assert_equal 1, change_ok["expected_value"]
      assert_equal "passed", change_ok["execution_status"]
      refute_equal "by", change_ok.dig("matcher", "name")
      refute_nil change_bad
      assert_equal 1, change_bad["expected_value"]
      assert_equal "failed", change_bad["execution_status"]
      refute_equal "passed", change_bad["execution_status"]

      refute_nil from_to_ok
      assert_equal "extracted", from_to_ok["extraction_status"]
      assert_equal({ "from" => 0, "to" => 1 }, from_to_ok["expected_value"])
      refute_equal 1, from_to_ok["expected_value"]
      assert_equal "passed", from_to_ok["execution_status"]
      refute_nil from_to_bad
      assert_equal({ "from" => 0, "to" => 1 }, from_to_bad["expected_value"])
      assert_equal "failed", from_to_bad["execution_status"]
      refute_equal "passed", from_to_bad["execution_status"]

      refute_nil raise_ok
      assert_equal "extracted", raise_ok["extraction_status"]
      assert_equal "RuntimeError", raise_ok["expected_value"]
      assert_equal "passed", raise_ok["execution_status"]
      refute_nil raise_bad
      assert_equal "RuntimeError", raise_bad["expected_value"]
      assert_equal "failed", raise_bad["execution_status"]
      refute_equal "passed", raise_bad["execution_status"]
      refute_nil raise_wrong_class
      assert_equal "RuntimeError", raise_wrong_class["expected_value"]
      assert_equal "ArgumentError", raise_wrong_class["observed_error_class"]
      assert_equal "failed", raise_wrong_class["execution_status"]
      assert_equal true, raise_wrong_class["observation_differs_from_expectation"]
      refute_nil raise_subclass
      assert_equal "RuntimeError", raise_subclass["observed_error_class"]
      assert_includes raise_subclass["observed_error_ancestors"], "StandardError"
      assert_equal "passed", raise_subclass["execution_status"]
      refute raise_subclass["observation_differs_from_expectation"]

      subclass_ancestors = raise_subclass.fetch("observed_error_ancestors").map(&:to_json).join(", ")
      wrong_ancestors = raise_wrong_class.fetch("observed_error_ancestors").map(&:to_json).join(", ")
      lean_check = <<~LEAN
        import Rails.RSpecMatcherSemantics
        open Rails.RSpecMatcherSemantics
        def observedSubclass : ExceptionInfo :=
          { name := #{raise_subclass.fetch("observed_error_class").to_json}, ancestors := [#{subclass_ancestors}] }
        def observedWrongClass : ExceptionInfo :=
          { name := #{raise_wrong_class.fetch("observed_error_class").to_json}, ancestors := [#{wrong_ancestors}] }
        example : exceptionMatches #{raise_subclass.fetch("expected_value").to_json} observedSubclass := by simp [exceptionMatches, observedSubclass]
        example : ¬ exceptionMatches #{raise_wrong_class.fetch("expected_value").to_json} observedWrongClass := by simp [exceptionMatches, observedWrongClass]
      LEAN
      lean_out, lean_err, lean_status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: lean_check, chdir: REPO_ROOT)
      assert lean_status.success?, "Lean did not confirm observed exception hierarchy: #{lean_err}\n#{lean_out}"

      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_compound_and_or_keep_both_sides_and_reject_mismatch
    Dir.mktmpdir("rspec-work1-compound") do |dir|
      spec = File.join(dir, "compound_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "compound matchers" do
          it "requires both sides of and" do
            expect(1).to eq(1).and eq(1)
            expect(1).to be_truthy.and eq(1)
          end

          it "rejects a failing second and side" do
            expect(1).to eq(1).and eq(2)
          end

          it "accepts or when one side holds" do
            expect(1).to eq(2).or eq(1)
          end

          it "rejects or when neither side holds" do
            expect(1).to eq(2).or eq(3)
          end

          it "keeps a compound with satisfy unsupported" do
            expect(1).to eq(1).and(satisfy { |value| value == 1 })
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal true, 1 == 1 && 1 == 1
      refute_equal true, 1 == 1 && 1 == 2
      assert_equal true, 1 == 2 || 1 == 1
      refute_equal true, 1 == 2 || 1 == 3

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "CompoundDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      and_ok = rows.find { |row| row.dig("matcher", "name") == "and" && row["execution_status"] == "passed" && row["expected_value"].is_a?(Hash) && row.dig("expected_value", "right", "expected") == 1 && row.dig("expected_value", "left", "name") == "eq" }
      truthy_and = rows.find { |row| row["expected_value"].is_a?(Hash) && row.dig("expected_value", "left", "name") == "be_truthy" }
      and_bad = rows.find { |row| row.dig("matcher", "name") == "and" && row["expected_value"].is_a?(Hash) && row.dig("expected_value", "right", "expected") == 2 }
      or_ok = rows.find { |row| row.dig("matcher", "name") == "or" && row["execution_status"] == "passed" }
      or_bad = rows.find { |row| row.dig("matcher", "name") == "or" && row["execution_status"] == "failed" }
      compound_sat = rows.find { |row| row.dig("matcher", "name") == "and" && row["extraction_status"] != "extracted" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil and_ok
      assert_equal "extracted", and_ok["extraction_status"]
      assert_equal "eq", and_ok.dig("expected_value", "left", "name")
      assert_equal 1, and_ok.dig("expected_value", "left", "expected")
      assert_equal 1, and_ok.dig("expected_value", "right", "expected")
      refute_equal 1, and_ok["expected_value"]
      assert_equal 1, and_ok["observed_value"]
      assert_equal "passed", and_ok["execution_status"]

      refute_nil truthy_and
      assert_equal "extracted", truthy_and["extraction_status"]
      assert_equal "passed", truthy_and["execution_status"]

      refute_nil and_bad
      assert_equal 1, and_bad.dig("expected_value", "left", "expected")
      assert_equal 2, and_bad.dig("expected_value", "right", "expected")
      refute_equal 1, and_bad.dig("expected_value", "right", "expected")
      assert_equal "failed", and_bad["execution_status"]
      refute_equal "passed", and_bad["execution_status"]

      refute_nil or_ok
      assert_equal "extracted", or_ok["extraction_status"]
      assert_equal 2, or_ok.dig("expected_value", "left", "expected")
      assert_equal 1, or_ok.dig("expected_value", "right", "expected")
      assert_equal "passed", or_ok["execution_status"]

      refute_nil or_bad
      assert_equal 3, or_bad.dig("expected_value", "right", "expected")
      assert_equal "failed", or_bad["execution_status"]
      refute_equal "passed", or_bad["execution_status"]

      refute_nil compound_sat
      refute_equal "extracted", compound_sat["extraction_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_predicate_and_all_keep_integer_parity_and_reject_mismatch
    Dir.mktmpdir("rspec-work1-predicate") do |dir|
      spec = File.join(dir, "predicate_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "predicate matchers" do
          it "accepts an odd integer" do
            expect(3).to be_odd
            expect(2).to be_even
          end

          it "rejects an even integer as odd" do
            expect(2).to be_odd
          end

          it "accepts all odd members" do
            expect([1, 3]).to all(be_odd)
          end

          it "rejects all when one member is even" do
            expect([1, 2]).to all(be_odd)
          end

          it "accepts all equal members" do
            expect([1, 1]).to all(eq(1))
          end

          it "accepts an empty collection" do
            expect([]).to all(be_odd)
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal true, 3.odd?
      refute_equal true, 2.odd?
      assert_equal true, 2.even?
      assert_equal true, [1, 3].all?(&:odd?)
      refute_equal true, [1, 2].all?(&:odd?)
      assert_equal true, [1, 1].all? { |value| value == 1 }
      assert_equal true, [].all?(&:odd?)

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "PredicateDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      odd_ok = rows.find { |row| row.dig("matcher", "name") == "be_odd" && row["observed_value"] == 3 }
      even_ok = rows.find { |row| row.dig("matcher", "name") == "be_even" && row["observed_value"] == 2 }
      odd_bad = rows.find { |row| row.dig("matcher", "name") == "be_odd" && row["observed_value"] == 2 }
      all_ok = rows.find { |row| row.dig("matcher", "name") == "all" && row["observed_value"] == [1, 3] }
      all_bad = rows.find { |row| row.dig("matcher", "name") == "all" && row["observed_value"] == [1, 2] }
      all_eq = rows.find { |row| row.dig("matcher", "name") == "all" && row["observed_value"] == [1, 1] }
      all_empty = rows.find { |row| row.dig("matcher", "name") == "all" && row["observed_value"] == [] }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil odd_ok
      assert_equal "extracted", odd_ok["extraction_status"]
      assert_equal "passed", odd_ok["execution_status"]
      refute_nil even_ok
      assert_equal "extracted", even_ok["extraction_status"]
      assert_equal "passed", even_ok["execution_status"]
      refute_nil odd_bad
      assert_equal "extracted", odd_bad["extraction_status"]
      assert_equal "failed", odd_bad["execution_status"]
      refute_equal "passed", odd_bad["execution_status"]

      refute_nil all_ok
      assert_equal "extracted", all_ok["extraction_status"]
      assert_equal "be_odd", all_ok.dig("expected_value", "name")
      refute_equal "be_odd", all_ok["expected_value"]
      assert_equal "passed", all_ok["execution_status"]
      refute_nil all_bad
      assert_equal "failed", all_bad["execution_status"]
      refute_equal "passed", all_bad["execution_status"]
      refute_nil all_eq
      assert_equal "eq", all_eq.dig("expected_value", "name")
      assert_equal 1, all_eq.dig("expected_value", "expected")
      assert_equal "passed", all_eq["execution_status"]
      refute_nil all_empty
      assert_equal "passed", all_empty["execution_status"]

      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_between_respond_to_and_cover_keep_bounds_and_reject_mismatch
    Dir.mktmpdir("rspec-work1-between") do |dir|
      spec = File.join(dir, "between_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "between respond_to cover" do
          it "accepts an inclusive integer bound" do
            expect(2).to be_between(1, 3)
            expect(1).to be_between(1, 3)
          end

          it "rejects an integer outside the bound" do
            expect(4).to be_between(1, 3)
          end

          it "accepts a supported method name" do
            expect("x").to respond_to(:upcase)
          end

          it "rejects a missing method name" do
            expect("x").to respond_to(:not_a_method)
          end

          it "accepts a covered integer" do
            expect(1..3).to cover(2)
          end

          it "rejects an uncovered integer" do
            expect(1..3).to cover(4)
          end

          it "rejects the excluded end of a half-open range" do
            expect(1...3).to cover(3)
          end

          it "rejects an exclusive between endpoint" do
            expect(1).to be_between(1, 3).exclusive
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal true, (1..3).cover?(2)
      refute_equal true, (1..3).cover?(4)
      assert_equal true, 1 <= 2 && 2 <= 3
      refute_equal true, 1 <= 4 && 4 <= 3
      assert_equal true, "x".respond_to?(:upcase)
      refute_equal true, "x".respond_to?(:not_a_method)
      refute_equal true, (1...3).cover?(3)

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "BetweenDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      between_ok = rows.find { |row| row.dig("matcher", "name") == "be_between" && row["observed_value"] == 2 }
      between_edge = rows.find { |row| row.dig("matcher", "name") == "be_between" && row["observed_value"] == 1 }
      between_bad = rows.find { |row| row.dig("matcher", "name") == "be_between" && row["observed_value"] == 4 }
      respond_ok = rows.find { |row| row.dig("matcher", "name") == "respond_to" && row["execution_status"] == "passed" }
      respond_bad = rows.find { |row| row.dig("matcher", "name") == "respond_to" && row["execution_status"] == "failed" }
      cover_ok = rows.find { |row| row.dig("matcher", "name") == "cover" && row["expected_value"] == 2 }
      cover_bad = rows.find { |row| row.dig("matcher", "name") == "cover" && row["expected_value"] == 4 }
      cover_excl = rows.find { |row| row.dig("matcher", "name") == "cover" && row["expected_value"] == 3 }
      exclusive = rows.find { |row| row["expected_value"].is_a?(Hash) && row.dig("expected_value", "exclusive") == true }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil between_ok
      assert_equal "extracted", between_ok["extraction_status"]
      assert_equal 1, between_ok.dig("expected_value", "min")
      assert_equal 3, between_ok.dig("expected_value", "max")
      refute_equal 1, between_ok["expected_value"]
      assert_equal "passed", between_ok["execution_status"]
      refute_nil between_edge
      assert_equal "passed", between_edge["execution_status"]
      refute_nil between_bad
      assert_equal "failed", between_bad["execution_status"]
      refute_equal "passed", between_bad["execution_status"]

      refute_nil respond_ok
      assert_equal "extracted", respond_ok["extraction_status"]
      assert_equal({ "type" => "symbol", "name" => "upcase" }, respond_ok["expected_value"])
      refute_equal "upcase", respond_ok["expected_value"]
      assert_equal "x", respond_ok["observed_value"]
      refute_nil respond_bad
      assert_equal({ "type" => "symbol", "name" => "not_a_method" }, respond_bad["expected_value"])
      assert_equal "failed", respond_bad["execution_status"]
      refute_equal "passed", respond_bad["execution_status"]

      refute_nil cover_ok
      assert_equal "extracted", cover_ok["extraction_status"]
      assert_equal 1, cover_ok.dig("observed_value", "begin")
      assert_equal 3, cover_ok.dig("observed_value", "end")
      assert_equal false, cover_ok.dig("observed_value", "exclusive")
      assert_equal "passed", cover_ok["execution_status"]
      refute_nil cover_bad
      assert_equal "failed", cover_bad["execution_status"]
      refute_equal "passed", cover_bad["execution_status"]
      refute_nil cover_excl
      assert_equal true, cover_excl.dig("observed_value", "exclusive")
      assert_equal "failed", cover_excl["execution_status"]

      refute_nil exclusive
      assert_equal "extracted", exclusive["extraction_status"]
      assert_equal "be_between", exclusive.dig("matcher", "name")
      assert_equal true, exclusive.dig("expected_value", "exclusive")
      assert_equal "failed", exclusive["execution_status"]
      refute_equal "passed", exclusive["execution_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_respond_to_extracts_all_literal_method_names
    Dir.mktmpdir("rspec-respond-to-many") do |dir|
      spec = File.join(dir, "respond_to_many_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "respond_to with multiple names" do
          it "accepts when every named method exists" do
            expect("x").to respond_to(:upcase, :downcase)
          end

          it "rejects when one named method is missing" do
            expect("x").to respond_to(:upcase, :missing_method)
          end

          it "keeps multiple names inside a compound matcher" do
            expect("x").to respond_to(:upcase, :downcase).and(respond_to(:to_s))
          end
        end
      RUBY

      assert_equal true, "x".respond_to?(:upcase) && "x".respond_to?(:downcase)
      assert_equal false, "x".respond_to?(:upcase) && "x".respond_to?(:missing_method)
      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "RespondToFixture", target_method: "value", repo_root: REPO_ROOT
      ).fetch("expectations")

      assert_equal [
        [{ "type" => "symbol", "name" => "upcase" }, { "type" => "symbol", "name" => "downcase" }],
        [{ "type" => "symbol", "name" => "upcase" }, { "type" => "symbol", "name" => "missing_method" }]
      ], rows.first(2).map { |row| row["expected_value"] }
      assert_equal %w[extracted extracted extracted], rows.map { |row| row["extraction_status"] }
      assert_equal %w[passed failed passed], rows.map { |row| row["execution_status"] }
      compound = rows.last.fetch("expected_value")
      assert_equal "and", compound.fetch("op")
      assert_equal [
        { "type" => "symbol", "name" => "upcase" }, { "type" => "symbol", "name" => "downcase" }
      ], compound.dig("left", "expected")
    end
  end

  def test_respond_to_signature_modifiers_extract_and_match_rspec
    Dir.mktmpdir("rspec-respond-to-arity") do |dir|
      spec = File.join(dir, "respond_to_arity_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "respond_to arity" do
          it "accepts methods with the requested positional arity" do
            expect("x").to respond_to(:length).with(0).arguments
            expect("x").to respond_to(:length, :upcase).with(0).arguments
            expect("x").to respond_to(:upcase).with(1).arguments
          end

          it "rejects a single method that cannot accept the requested arity" do
            expect("x").to respond_to(:length).with(1).arguments
          end

          it "rejects a group when one method cannot accept the requested arity" do
            expect("x").to respond_to(:length, :upcase).with(1).arguments
          end

          it "keeps a nonliteral arity unsupported even when RSpec passes" do
            expected_arity = 0
            expect("x").to respond_to(:length).with(expected_arity).arguments
          end
        end
      RUBY

      assert_equal true, "x".method(:length).parameters.empty?
      assert_equal false, "x".method(:length).parameters.any? { |kind, _| %i[req keyreq].include?(kind) }
      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "RespondToArityFixture", target_method: "value", repo_root: REPO_ROOT
      ).fetch("expectations")

      assert_equal %w[extracted extracted extracted extracted extracted unsupported_matcher], rows.map { |row| row["extraction_status"] }
      assert_equal %w[passed passed passed failed failed passed], rows.map { |row| row["execution_status"] }
      assert rows.first(5).all? { |row| row.dig("expected_value", "type") == "respond_to_signature" }
      assert_nil rows.last["expected_value"]
      assert_equal 0, rows.first.dig("expected_value", "min_arity")
      assert_equal [
        { "type" => "symbol", "name" => "length" }, { "type" => "symbol", "name" => "upcase" }
      ], rows[1].dig("expected_value", "names")
      assert_equal 1, rows[2].dig("expected_value", "min_arity")
      assert_equal [{ "type" => "symbol", "name" => "upcase" }], rows[2].dig("expected_value", "names")
    end

    fixture_class = Class.new do
      def required(token:); end
      def arbitrary(**keywords); end
      def variadic(*arguments); end
    end
    sources = {
      "with_keywords(:token)" => -> { RSpec::Matchers::BuiltIn::RespondTo.new(:required).with(0).arguments.with_keywords(:token) },
      "with_any_keywords" => -> { RSpec::Matchers::BuiltIn::RespondTo.new(:arbitrary).with_any_keywords },
      "with_unlimited_arguments" => -> { RSpec::Matchers::BuiltIn::RespondTo.new(:variadic).with_unlimited_arguments }
    }
    expected_ir = {
      "with_keywords(:token)" => { "type" => "respond_to_signature", "names" => [{ "type" => "symbol", "name" => "required" }], "min_arity" => 0, "max_arity" => 0, "keywords" => ["token"], "arbitrary_keywords" => false, "unlimited_arguments" => false },
      "with_any_keywords" => { "type" => "respond_to_signature", "names" => [{ "type" => "symbol", "name" => "arbitrary" }], "min_arity" => nil, "max_arity" => nil, "keywords" => [], "arbitrary_keywords" => true, "unlimited_arguments" => false },
      "with_unlimited_arguments" => { "type" => "respond_to_signature", "names" => [{ "type" => "symbol", "name" => "variadic" }], "min_arity" => nil, "max_arity" => nil, "keywords" => [], "arbitrary_keywords" => false, "unlimited_arguments" => true }
    }
    sources.each do |modifier, matcher_factory|
      matcher = matcher_factory.call
      assert matcher.matches?(fixture_class.new), "RSpec positive case for #{modifier}"
      source = case modifier
               when "with_keywords(:token)" then "respond_to(:required).with(0).arguments.with_keywords(:token)"
               when "with_any_keywords" then "respond_to(:arbitrary).with_any_keywords"
               else "respond_to(:variadic).with_unlimited_arguments"
               end
      parsed = Prism.parse(source).value.statements.body.first
      extracted, actual_ir = RailsFormal::RSpecExpectationExtractor.extract_respond_to(parsed)
      assert extracted, "extractor supports #{modifier}"
      assert_equal expected_ir.fetch(modifier), actual_ir
      method_name = actual_ir.fetch("names").first.fetch("name").to_sym
      evaluator_result = RailsFormal::RSpecExpectationExtractor.method_matches_respond_to_signature?(fixture_class.new, method_name, actual_ir)
      assert_equal matcher.matches?(fixture_class.new), evaluator_result, "evaluator agrees with RSpec for #{modifier}"
    end

    keyword_negative = RSpec::Matchers::BuiltIn::RespondTo.new(:optional_keyword).with_keywords(:missing)
    optional_keyword_fixture = Class.new { def optional_keyword(color:); end }.new
    refute keyword_negative.matches?(optional_keyword_fixture)
    negative_ir = { "keywords" => ["missing"], "arbitrary_keywords" => false, "unlimited_arguments" => false }
    refute RailsFormal::RSpecExpectationExtractor.method_matches_respond_to_signature?(optional_keyword_fixture, :optional_keyword, negative_ir)
  end

  def test_respond_to_bounded_range_arity_matches_rspec_signature_verifier
    fixture_class = Class.new do
      def fixed(value); end
      def optional(value = nil); end
      def rest(value, *tail); end
    end
    object = fixture_class.new
    cases = [
      ["fixed", :fixed, "1..1", 1..1, true],
      ["fixed", :fixed, "0..1", 0..1, false],
      ["optional", :optional, "0..1", 0..1, true],
      ["optional", :optional, "1...3", 1...3, false],
      ["rest", :rest, "1..5", 1..5, true]
    ]

    cases.each do |name, method_name, range_source, range, expected|
      matcher = RSpec::Matchers::BuiltIn::RespondTo.new(method_name).with(range).arguments
      assert_equal expected, matcher.matches?(object), "RSpec #{name} with #{range}"
      source = "respond_to(:#{name}).with(#{range_source}).arguments"
      extracted, ir = RailsFormal::RSpecExpectationExtractor.extract_respond_to(Prism.parse(source).value.statements.body.first)
      assert extracted
      evaluator = RailsFormal::RSpecExpectationExtractor.method_matches_respond_to_signature?(object, method_name, ir)
      assert_equal expected, evaluator, "extractor #{name} with #{range}"
      assert_equal range.begin, ir.fetch("min_arity")
      assert_equal(range.exclude_end? ? range.end - 1 : range.end, ir.fetch("max_arity"))
    end
  end

  def test_respond_to_arity_evaluator_matches_rspec_for_method_signatures
    fixture_class = Class.new do
      def fixed(value); end
      def optional(value = nil); end
      def rest(value, *tail); end
      def required_keyword(value:); end
    end
    object = fixture_class.new
    cases = [
      [:fixed, 0, false], [:fixed, 1, true], [:fixed, 2, false],
      [:optional, 0, true], [:optional, 1, true], [:optional, 2, false],
      [:rest, 0, false], [:rest, 1, true], [:rest, 4, true],
      [:required_keyword, 0, false], [:required_keyword, 1, false]
    ]

    cases.each do |method_name, argument_count, expected|
      matcher = RSpec::Matchers::BuiltIn::RespondTo.new(method_name).with(argument_count).arguments
      rspec_result = matcher.matches?(object)
      evaluator_result = RailsFormal::RSpecExpectationExtractor.method_accepts_argument_count?(object, method_name, argument_count)
      assert_equal expected, rspec_result, "RSpec expectation for #{method_name} with #{argument_count} arguments"
      assert_equal rspec_result, evaluator_result, "extractor evaluator for #{method_name} with #{argument_count} arguments"
    end
  end

  def test_respond_to_signature_evaluator_matches_rspec_on_ruby_builtin_methods
    objects = [[], {}, "x", proc {}]
    method_names = %i[[] fetch sub call length each]
    comparisons = 0

    objects.each do |object|
      method_names.each do |method_name|
        next unless object.respond_to?(method_name)

        (0..4).each do |argument_count|
          matcher = RSpec::Matchers::BuiltIn::RespondTo.new(method_name).with(argument_count).arguments
          rspec_result = matcher.matches?(object)
          evaluator_result = RailsFormal::RSpecExpectationExtractor.method_accepts_argument_count?(object, method_name, argument_count)
          assert_equal rspec_result, evaluator_result,
                       "#{object.class}##{method_name} with #{argument_count}: #{object.method(method_name).parameters.inspect}"
          comparisons += 1
        end
      end
    end

    assert_operator comparisons, :>=, 40
  end

  def test_respond_to_keyword_signature_evaluator_matches_required_optional_rest_and_nokey
    fixture_class = Class.new do
      def required(color:); end
      def optional(color: "red"); end
      def arbitrary(**keywords); end
      def forbidden(**nil); end
      def positional(*arguments); end
    end
    object = fixture_class.new
    cases = [
      [:required, :with_keywords, [:color], true],
      [:required, :with_keywords, [], true],
      [:optional, :with_keywords, [:color], true],
      [:optional, :with_keywords, [:shape], false],
      [:arbitrary, :with_any_keywords, [], true],
      [:forbidden, :with_any_keywords, [], false],
      [:positional, :with_unlimited_arguments, [], true],
      [:required, :with_unlimited_arguments, [], false]
    ]

    cases.each do |method_name, modifier, args, expected|
      matcher = RSpec::Matchers::BuiltIn::RespondTo.new(method_name)
      matcher = matcher.public_send(modifier, *args)
      assert_equal expected, matcher.matches?(object), "RSpec #{method_name} #{modifier}(#{args.join(',')})"
      expected_ir = {
        "names" => [{ "type" => "symbol", "name" => method_name.to_s }],
        "min_arity" => nil,
        "max_arity" => nil,
        "keywords" => modifier == :with_keywords ? args.map(&:to_s) : [],
        "arbitrary_keywords" => modifier == :with_any_keywords,
        "unlimited_arguments" => modifier == :with_unlimited_arguments
      }
      assert_equal expected, RailsFormal::RSpecExpectationExtractor.method_matches_respond_to_signature?(object, method_name, expected_ir),
                   "evaluator #{method_name} #{modifier}(#{args.join(',')})"
    end
  end

  def test_respond_to_signature_differential_matrix_for_generated_parameter_shapes
    fixture_class = Class.new do
      def zero; end
      def required(first); end
      def optional(first = nil); end
      def positional_rest(*values); end
      def mixed(first, second = nil, *tail); end
      def required_keyword(color:); end
      def optional_keyword(color: nil); end
      def keyword_rest(**values); end
      def keywords_forbidden(**nil); end
      def mixed_keyword(first, color:, **rest); end
    end
    object = fixture_class.new
    cases = 0

    fixture_class.instance_methods(false).sort.each do |method_name|
      [nil, *0..4, (0..1), (1..3)].each do |arity|
        [[], [:color], [:missing]].each do |keywords|
          [false, true].each do |arbitrary_keywords|
            [false, true].each do |unlimited_arguments|
              matcher = RSpec::Matchers::BuiltIn::RespondTo.new(method_name)
              matcher = matcher.with(arity).arguments if arity
              matcher = matcher.with_keywords(*keywords) unless keywords.empty?
              matcher = matcher.with_any_keywords if arbitrary_keywords
              matcher = matcher.with_unlimited_arguments if unlimited_arguments

              min_arity = case arity
                          when Integer then arity
                          when Range then arity.begin
                          end
              max_arity = case arity
                          when Integer then arity
                          when Range then arity.exclude_end? ? arity.end - 1 : arity.end
                          end
              expected = {
                "min_arity" => min_arity,
                "max_arity" => max_arity,
                "keywords" => keywords.map(&:to_s),
                "arbitrary_keywords" => arbitrary_keywords,
                "unlimited_arguments" => unlimited_arguments
              }
              rspec_result = matcher.matches?(object)
              evaluator_result = RailsFormal::RSpecExpectationExtractor.method_matches_respond_to_signature?(object, method_name, expected)
              assert_equal rspec_result, evaluator_result,
                           "#{method_name} arity=#{arity.inspect} keywords=#{keywords.inspect} any=#{arbitrary_keywords} unlimited=#{unlimited_arguments} params=#{object.method(method_name).parameters.inspect}"
              cases += 1
            end
          end
        end
      end
    end

    assert_equal 10 * 8 * 3 * 2 * 2, cases
  end

  def test_respond_to_signature_replay_rejects_malformed_ir_and_runtime_snapshots
    expected = {
      "type" => "respond_to_signature",
      "names" => [{ "type" => "symbol", "name" => "call" }],
      "min_arity" => 0,
      "max_arity" => 0,
      "keywords" => [],
      "arbitrary_keywords" => false,
      "unlimited_arguments" => false
    }
    valid_snapshot = [{ "name" => "call", "responds" => true, "parameters" => [] }]
    assert RailsFormal::RSpecExpectationExtractor.respond_to_signature_snapshot_holds?(valid_snapshot, expected)
    refute RailsFormal::RSpecExpectationExtractor.respond_to_signature_snapshot_holds?([], expected)
    refute RailsFormal::RSpecExpectationExtractor.respond_to_signature_snapshot_holds?([valid_snapshot.first.merge("responds" => "true")], expected)
    refute RailsFormal::RSpecExpectationExtractor.respond_to_signature_snapshot_holds?([valid_snapshot.first.merge("parameters" => [["unknown", "arg"]])], expected)
    refute RailsFormal::RSpecExpectationExtractor.respond_to_signature_snapshot_holds?(valid_snapshot, expected.merge("names" => []))
    refute RailsFormal::RSpecExpectationExtractor.respond_to_signature_snapshot_holds?(valid_snapshot, expected.merge("max_arity" => -1))
    refute RailsFormal::RSpecExpectationExtractor.respond_to_signature_snapshot_holds?(valid_snapshot, expected.merge("keywords" => [:color]))
  end

  def test_respond_to_signature_range_and_unlimited_arguments_survive_isolated_runtime
    Dir.mktmpdir("rspec-respond-to-runtime-signature") do |dir|
      spec = File.join(dir, "respond_to_runtime_signature_spec.rb")
      File.write(spec, <<~RUBY)
        class SignatureRuntimeFixture
          def required(value); end
          def variadic(*values); end
          def required_keyword(color:); end
        end
        class SignatureMissingProxy
          def respond_to_missing?(name, include_private = false)
            name == :virtual || super
          end
        end

        RSpec.describe "respond_to runtime signature" do
          it "passes for an accepted arity range" do
            expect(SignatureRuntimeFixture.new).to respond_to(:variadic).with(1..3).arguments
          end

          it "passes for unlimited positional arguments" do
            expect(SignatureRuntimeFixture.new).to respond_to(:variadic).with_unlimited_arguments
          end

          it "fails when the method cannot accept zero arguments" do
            expect(SignatureRuntimeFixture.new).to respond_to(:required).with(0).arguments
          end

          it "passes for the required keyword signature" do
            expect(SignatureRuntimeFixture.new).to respond_to(:required_keyword).with_keywords(:color)
          end

          it "fails for an unsupported keyword name" do
            expect(SignatureRuntimeFixture.new).to respond_to(:required_keyword).with_keywords(:shape)
          end

          it "observes respond_to_missing without a Method handle" do
            expect(SignatureMissingProxy.new).to respond_to(:virtual)
          end

          it "binds same-line signature expectations to distinct runtime calls" do
            expect(SignatureRuntimeFixture.new).to respond_to(:required).with(1).arguments; expect(SignatureRuntimeFixture.new).to respond_to(:required_keyword).with_keywords(:color)
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "Array", target_method: "push", repo_root: REPO_ROOT
      )
      rows = result.fetch("expectations")
      trace_payload = result.dig("runtime_probe", "trace_payload")
      refute_nil trace_payload
      assert_equal Digest::SHA256.hexdigest(JSON.pretty_generate(trace_payload)), result.dig("runtime_probe", "trace_digest")
      refute_includes JSON.generate(result), REPO_ROOT

      assert_equal %w[extracted extracted extracted extracted extracted extracted extracted extracted], rows.map { |row| row["extraction_status"] },
                   JSON.generate(trace_payload.dig("examples").last.fetch("expectation_calls"))
      assert_equal %w[passed passed failed passed failed passed passed passed], rows.map { |row| row["execution_status"] }
      assert_equal [
        { "type" => "respond_to_signature", "names" => [{ "type" => "symbol", "name" => "variadic" }], "min_arity" => 1, "max_arity" => 3, "keywords" => [], "arbitrary_keywords" => false, "unlimited_arguments" => false },
        { "type" => "respond_to_signature", "names" => [{ "type" => "symbol", "name" => "variadic" }], "min_arity" => nil, "max_arity" => nil, "keywords" => [], "arbitrary_keywords" => false, "unlimited_arguments" => true },
        { "type" => "respond_to_signature", "names" => [{ "type" => "symbol", "name" => "required" }], "min_arity" => 0, "max_arity" => 0, "keywords" => [], "arbitrary_keywords" => false, "unlimited_arguments" => false },
        { "type" => "respond_to_signature", "names" => [{ "type" => "symbol", "name" => "required_keyword" }], "min_arity" => nil, "max_arity" => nil, "keywords" => ["color"], "arbitrary_keywords" => false, "unlimited_arguments" => false },
        { "type" => "respond_to_signature", "names" => [{ "type" => "symbol", "name" => "required_keyword" }], "min_arity" => nil, "max_arity" => nil, "keywords" => ["shape"], "arbitrary_keywords" => false, "unlimited_arguments" => false },
        { "type" => "symbol", "name" => "virtual" },
        { "type" => "respond_to_signature", "names" => [{ "type" => "symbol", "name" => "required" }], "min_arity" => 1, "max_arity" => 1, "keywords" => [], "arbitrary_keywords" => false, "unlimited_arguments" => false },
        { "type" => "respond_to_signature", "names" => [{ "type" => "symbol", "name" => "required_keyword" }], "min_arity" => nil, "max_arity" => nil, "keywords" => ["color"], "arbitrary_keywords" => false, "unlimited_arguments" => false }
      ], rows.map { |row| row["expected_value"] }
      assert rows.all? { |row| row["runtime_match_status"] == "matched" }
      assert_equal [
        [{ "name" => "variadic", "responds" => true, "parameters" => [["rest", "values"]] }],
        [{ "name" => "variadic", "responds" => true, "parameters" => [["rest", "values"]] }],
        [{ "name" => "required", "responds" => true, "parameters" => [["req", "value"]] }],
        [{ "name" => "required_keyword", "responds" => true, "parameters" => [["keyreq", "color"]] }],
        [{ "name" => "required_keyword", "responds" => true, "parameters" => [["keyreq", "color"]] }],
        [{ "name" => "virtual", "responds" => true, "parameters" => [["rest", nil]] }],
        [{ "name" => "required", "responds" => true, "parameters" => [["req", "value"]] }],
        [{ "name" => "required_keyword", "responds" => true, "parameters" => [["keyreq", "color"]] }]
      ], rows.map { |row| row["observed_method_signatures"] }
      assert_equal rows.map { |row| row["observed_method_signatures"] },
                   rows.map { |row| row.dig("runtime_evidence", 0, "observed_method_signatures") }
      independently_replayed = rows.first(5).map do |row|
        RailsFormal::RSpecExpectationExtractor.respond_to_signature_snapshot_holds?(row["observed_method_signatures"], row["expected_value"]) ? "passed" : "failed"
      end
      assert_equal %w[passed passed failed passed failed], independently_replayed
      assert_equal [["rest", nil]], rows[5].dig("observed_method_signatures", 0, "parameters")
      same_line_rows = rows.last(2)
      assert_equal 1, same_line_rows.map { |row| row.dig("source_location", "line") }.uniq.length
      assert_equal 2, same_line_rows.map { |row| row.dig("runtime_evidence", 0, "runtime_call_ordinal") }.uniq.length

      evidence_path = File.join(dir, "runtime_signature_evidence.json")
      File.write(evidence_path, JSON.pretty_generate(result), encoding: "utf-8")
      verification = RSpecEvidenceVerifier.new(evidence_path: evidence_path, repo_root: REPO_ROOT).verify
      assert_equal true, verification["valid"], verification["errors"].inspect

      evidence_tampered = JSON.parse(JSON.generate(result))
      signature_row = evidence_tampered.fetch("expectations").find { |row| row["observed_method_signatures"] }
      signature_row.dig("runtime_evidence", 0, "observed_method_signatures", 0, "parameters", 0)[1] = "altered"
      File.write(evidence_path, JSON.pretty_generate(evidence_tampered), encoding: "utf-8")
      evidence_rejected = RSpecEvidenceVerifier.new(evidence_path: evidence_path, repo_root: REPO_ROOT).verify
      assert_equal false, evidence_rejected["valid"]
      assert_includes evidence_rejected["errors"], "evidence_method_signatures_mismatch:#{signature_row['expectation_id']}"

      ordinal_tampered = JSON.parse(JSON.generate(result))
      same_line_tampered = ordinal_tampered.fetch("expectations").last(2)
      first_ordinal = same_line_tampered.first.dig("runtime_evidence", 0, "runtime_call_ordinal")
      second_ordinal = same_line_tampered.last.dig("runtime_evidence", 0, "runtime_call_ordinal")
      same_line_tampered.first.dig("runtime_evidence", 0)["runtime_call_ordinal"] = second_ordinal
      same_line_tampered.last.dig("runtime_evidence", 0)["runtime_call_ordinal"] = first_ordinal
      File.write(evidence_path, JSON.pretty_generate(ordinal_tampered), encoding: "utf-8")
      ordinal_rejected = RSpecEvidenceVerifier.new(evidence_path: evidence_path, repo_root: REPO_ROOT).verify
      assert_equal false, ordinal_rejected["valid"]
      assert ordinal_rejected["errors"].any? { |error| error.start_with?("method_signatures_not_bound_to_runtime_trace:") }

      tampered = JSON.parse(JSON.generate(result))
      tampered.dig("runtime_probe", "trace_payload", "examples").each do |example|
        call = Array(example["expectation_calls"]).find { |item| item["observed_method_signatures"] }
        if call
          call.dig("observed_method_signatures", 0, "parameters", 0)[1] = "altered"
          break
        end
      end
      File.write(evidence_path, JSON.pretty_generate(tampered), encoding: "utf-8")
      rejected = RSpecEvidenceVerifier.new(evidence_path: evidence_path, repo_root: REPO_ROOT).verify
      assert_equal false, rejected["valid"]
      assert_includes rejected["errors"], "runtime_trace_payload_digest_mismatch"
    end
  end

  def test_work1_between_accepts_finite_float_bounds_and_rejects_outside_values
    Dir.mktmpdir("rspec-work1-float-between") do |dir|
      spec = File.join(dir, "float_between_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "floating point between" do
          it "accepts the lower endpoint and an interior value" do
            expect(1.0).to be_between(1.0, 2.0)
            expect(1.5).to be_between(1.0, 2.0)
          end

          it "rejects a value below the lower endpoint" do
            expect(0.9).to be_between(1.0, 2.0)
          end

          it "rejects a value above the upper endpoint" do
            expect(2.1).to be_between(1.0, 2.0)
          end

          it "rejects an exclusive floating endpoint" do
            expect(1.0).to be_between(1.0, 2.0).exclusive
          end

          it "accepts a negative floating interior value" do
            expect(-1.5).to be_between(-2.0, -1.0)
          end

          it "rejects a negative value outside the lower endpoint" do
            expect(-2.1).to be_between(-2.0, -1.0)
          end
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "FloatBetweenDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      assert_equal 7, rows.length
      assert rows.all? { |row| row["extraction_status"] == "extracted" }
      expected = rows.map { |row| [row["observed_value"], row["expected_value"], row["execution_status"]] }
      assert_includes expected, [1.0, { "min" => 1.0, "max" => 2.0, "exclusive" => false }, "passed"]
      assert_includes expected, [1.5, { "min" => 1.0, "max" => 2.0, "exclusive" => false }, "passed"]
      assert_includes expected, [0.9, { "min" => 1.0, "max" => 2.0, "exclusive" => false }, "failed"]
      assert_includes expected, [2.1, { "min" => 1.0, "max" => 2.0, "exclusive" => false }, "failed"]
      assert_includes expected, [1.0, { "min" => 1.0, "max" => 2.0, "exclusive" => true }, "failed"]
      assert_includes expected, [-1.5, { "min" => -2.0, "max" => -1.0, "exclusive" => false }, "passed"]
      assert_includes expected, [-2.1, { "min" => -2.0, "max" => -1.0, "exclusive" => false }, "failed"]
    end
  end

  def test_work1_frozen_have_key_and_comparison_keep_runtime_state_and_reject_mismatch
    Dir.mktmpdir("rspec-work1-frozen") do |dir|
      spec = File.join(dir, "frozen_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "frozen have_key comparison" do
          it "accepts a frozen string" do
            expect("x".freeze).to be_frozen
          end

          it "rejects an unfrozen string" do
            expect("x").to be_frozen
          end

          it "accepts a present symbol key" do
            expect({ a: 1 }).to have_key(:a)
          end

          it "rejects a missing symbol key" do
            expect({ a: 1 }).to have_key(:b)
          end

          it "rejects a string key for a symbol key" do
            expect({ a: 1 }).to have_key("a")
          end

          it "accepts a greater integer" do
            expect(3).to be > 1
          end

          it "rejects a smaller integer" do
            expect(1).to be > 3
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal true, "x".freeze.frozen?
      refute_equal true, "x".dup.frozen?
      assert_equal true, { a: 1 }.key?(:a)
      refute_equal true, { a: 1 }.key?(:b)
      refute_equal true, { a: 1 }.key?("a")
      assert_equal true, 3 > 1
      refute_equal true, 1 > 3

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "FrozenDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      frozen_ok = rows.find { |row| row.dig("matcher", "name") == "be_frozen" && row["execution_status"] == "passed" }
      frozen_bad = rows.find { |row| row.dig("matcher", "name") == "be_frozen" && row["execution_status"] == "failed" }
      key_ok = rows.find { |row| row.dig("matcher", "name") == "have_key" && row["expected_value"] == { "type" => "symbol", "name" => "a" } }
      key_missing = rows.find { |row| row.dig("matcher", "name") == "have_key" && row["expected_value"] == { "type" => "symbol", "name" => "b" } }
      key_string = rows.find { |row| row.dig("matcher", "name") == "have_key" && row["expected_value"] == "a" }
      gt_ok = rows.find { |row| row.dig("matcher", "name") == ">" && row["observed_value"] == 3 }
      gt_bad = rows.find { |row| row.dig("matcher", "name") == ">" && row["observed_value"] == 1 }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil frozen_ok
      assert_equal "extracted", frozen_ok["extraction_status"]
      assert_equal true, frozen_ok["observed_frozen"]
      refute_equal false, frozen_ok["observed_frozen"]
      assert_equal "passed", frozen_ok["execution_status"]
      refute_nil frozen_bad
      assert_equal "extracted", frozen_bad["extraction_status"]
      assert_equal false, frozen_bad["observed_frozen"]
      assert_equal "failed", frozen_bad["execution_status"]
      refute_equal "passed", frozen_bad["execution_status"]

      refute_nil key_ok
      assert_equal "extracted", key_ok["extraction_status"]
      assert_equal({ "type" => "symbol", "name" => "a" }, key_ok["expected_value"])
      refute_equal "a", key_ok["expected_value"]
      assert_equal "passed", key_ok["execution_status"]
      refute_nil key_missing
      assert_equal "failed", key_missing["execution_status"]
      refute_equal "passed", key_missing["execution_status"]
      refute_nil key_string
      assert_equal "a", key_string["expected_value"]
      assert_equal "failed", key_string["execution_status"]

      refute_nil gt_ok
      assert_equal "extracted", gt_ok["extraction_status"]
      refute_equal "unsupported_input", gt_ok["extraction_status"]
      assert_equal 1, gt_ok["expected_value"]
      assert_equal "passed", gt_ok["execution_status"]
      refute_nil gt_bad
      assert_equal 3, gt_bad["expected_value"]
      assert_equal "failed", gt_bad["execution_status"]
      refute_equal "passed", gt_bad["execution_status"]

      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_have_value_and_array_attributes_keep_runtime_members_and_reject_mismatch
    Dir.mktmpdir("rspec-work1-have-value") do |dir|
      spec = File.join(dir, "have_value_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "have_value and array attributes" do
          it "accepts a present hash value" do
            expect({ a: 1 }).to have_value(1)
          end

          it "rejects a missing hash value" do
            expect({ a: 1 }).to have_value(2)
          end

          it "accepts an array size attribute" do
            expect([1, 2]).to have_attributes(size: 2)
          end

          it "rejects a wrong array size attribute" do
            expect([1, 2]).to have_attributes(size: 3)
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal true, { a: 1 }.value?(1)
      refute_equal true, { a: 1 }.value?(2)
      assert_equal 2, [1, 2].size
      refute_equal 3, [1, 2].size

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "ValueDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      value_ok = rows.find { |row| row.dig("matcher", "name") == "have_value" && row["expected_value"] == 1 }
      value_bad = rows.find { |row| row.dig("matcher", "name") == "have_value" && row["expected_value"] == 2 }
      attr_ok = rows.find { |row| row.dig("matcher", "name") == "have_attributes" && row.dig("expected_value", "entries", 0, "value") == 2 }
      attr_bad = rows.find { |row| row.dig("matcher", "name") == "have_attributes" && row.dig("expected_value", "entries", 0, "value") == 3 }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil value_ok
      assert_equal "extracted", value_ok["extraction_status"]
      assert_equal 1, value_ok["expected_value"]
      refute_equal 2, value_ok["expected_value"]
      assert_equal "passed", value_ok["execution_status"]
      assert_equal false, value_ok["observation_differs_from_expectation"]
      refute_nil value_bad
      assert_equal "extracted", value_bad["extraction_status"]
      assert_equal "failed", value_bad["execution_status"]
      refute_equal "passed", value_bad["execution_status"]

      refute_nil attr_ok
      assert_equal "extracted", attr_ok["extraction_status"]
      assert_equal [1, 2], attr_ok["observed_value"]
      assert_equal 2, attr_ok.dig("observed_attributes", "entries", 0, "value")
      refute_equal 3, attr_ok.dig("observed_attributes", "entries", 0, "value")
      assert_equal "passed", attr_ok["execution_status"]
      assert_equal false, attr_ok["observation_differs_from_expectation"]
      refute_nil attr_bad
      assert_equal 3, attr_bad.dig("expected_value", "entries", 0, "value")
      assert_equal 2, attr_bad.dig("observed_attributes", "entries", 0, "value")
      assert_equal "failed", attr_bad["execution_status"]
      refute_equal "passed", attr_bad["execution_status"]

      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_equality_alias_instance_kind_and_exist_keep_runtime_checks_and_reject_mismatch
    Dir.mktmpdir("rspec-work1-alias") do |dir|
      spec = File.join(dir, "alias_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "aliases and exist" do
          it "accepts be ==" do
            expect(1).to be == 1
          end

          it "rejects a wrong be ==" do
            expect(1).to be == 2
          end

          it "accepts an exact instance class" do
            expect("x").to be_an_instance_of(String)
          end

          it "rejects a wrong instance class" do
            expect("x").to be_an_instance_of(Integer)
          end

          it "accepts a kind class" do
            expect("x").to be_a_kind_of(String)
          end

          it "rejects a wrong kind class" do
            expect("x").to be_a_kind_of(Integer)
          end

          it "accepts exist" do
            obj = Object.new
            def obj.exist? = true
            expect(obj).to exist
          end

          it "rejects a missing exist" do
            obj = Object.new
            def obj.exist? = false
            expect(obj).to exist
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal true, 1 == 1
      refute_equal true, 1 == 2
      assert_equal true, "x".instance_of?(String)
      refute_equal true, "x".instance_of?(Integer)
      assert_equal true, "x".is_a?(String)
      refute_equal true, "x".is_a?(Integer)

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "AliasDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      eq_ok = rows.find { |row| row.dig("matcher", "name") == "==" && row["expected_value"] == 1 }
      eq_bad = rows.find { |row| row.dig("matcher", "name") == "==" && row["expected_value"] == 2 }
      inst_ok = rows.find { |row| row.dig("matcher", "name") == "be_an_instance_of" && row["expected_value"] == "String" }
      inst_bad = rows.find { |row| row.dig("matcher", "name") == "be_an_instance_of" && row["expected_value"] == "Integer" }
      kind_ok = rows.find { |row| row.dig("matcher", "name") == "be_a_kind_of" && row["expected_value"] == "String" }
      kind_bad = rows.find { |row| row.dig("matcher", "name") == "be_a_kind_of" && row["expected_value"] == "Integer" }
      exist_ok = rows.find { |row| row.dig("matcher", "name") == "exist" && row["execution_status"] == "passed" }
      exist_bad = rows.find { |row| row.dig("matcher", "name") == "exist" && row["execution_status"] == "failed" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil eq_ok
      assert_equal "extracted", eq_ok["extraction_status"]
      assert_equal 1, eq_ok["expected_value"]
      refute_equal 2, eq_ok["expected_value"]
      assert_equal "passed", eq_ok["execution_status"]
      refute_nil eq_bad
      assert_equal "failed", eq_bad["execution_status"]
      refute_equal "passed", eq_bad["execution_status"]

      refute_nil inst_ok
      assert_equal "extracted", inst_ok["extraction_status"]
      assert_equal "String", inst_ok["expected_value"]
      assert_equal "passed", inst_ok["execution_status"]
      refute_nil inst_bad
      assert_equal "Integer", inst_bad["expected_value"]
      assert_equal "failed", inst_bad["execution_status"]
      refute_equal "passed", inst_bad["execution_status"]

      refute_nil kind_ok
      assert_equal "extracted", kind_ok["extraction_status"]
      assert_equal "passed", kind_ok["execution_status"]
      refute_nil kind_bad
      assert_equal "failed", kind_bad["execution_status"]

      refute_nil exist_ok
      assert_equal "extracted", exist_ok["extraction_status"]
      assert_equal true, exist_ok["observed_exist"]
      refute_equal false, exist_ok["observed_exist"]
      refute_nil exist_bad
      assert_equal false, exist_bad["observed_exist"]
      assert_equal "failed", exist_bad["execution_status"]
      refute_equal "passed", exist_bad["execution_status"]

      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_percent_within_keeps_runtime_checks_and_reject_mismatch
    Dir.mktmpdir("rspec-work1-percent") do |dir|
      spec = File.join(dir, "percent_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "percent within" do
          it "accepts a value inside the percent delta" do
            expect(10.0).to be_within(10).percent_of(10)
          end

          it "rejects a value outside the percent delta" do
            expect(20.0).to be_within(10).percent_of(10)
          end

          it "rejects a negative percent even at the center" do
            expect(10).to be_within(-10).percent_of(10)
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal true, (10.0 - 10).abs <= (10 * 10 / 100.0).abs
      refute_equal true, (20.0 - 10).abs <= (10 * 10 / 100.0).abs
      refute_equal true, -10 >= 0

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "PercentDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      ok = rows.find { |row| row.dig("matcher", "name") == "be_within" && row.dig("matcher", "modifier") == "percent_of" && row["execution_status"] == "passed" }
      bad = rows.find { |row| row.dig("matcher", "name") == "be_within" && row.dig("matcher", "modifier") == "percent_of" && row["execution_status"] == "failed" }
      negative = rows.find { |row| row.dig("matcher", "modifier") == "percent_of" && row.dig("expected_value", "percent") == -10 }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil ok
      assert_equal "extracted", ok["extraction_status"]
      assert_equal 10, ok.dig("expected_value", "percent")
      assert_equal 10, ok.dig("expected_value", "expected")
      refute_equal 20, ok.dig("expected_value", "expected")
      assert_equal 10.0, ok["observed_value"]
      assert_equal "passed", ok["execution_status"]
      assert_equal false, ok["observation_differs_from_expectation"]
      refute_nil bad
      assert_equal "extracted", bad["extraction_status"]
      assert_equal 20.0, bad["observed_value"]
      assert_equal "failed", bad["execution_status"]
      refute_equal "passed", bad["execution_status"]
      refute_nil negative
      assert_equal "extracted", negative["extraction_status"]
      assert_equal 10, negative["observed_value"]
      assert_equal "failed", negative["execution_status"]
      refute_equal "passed", negative["execution_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_throw_symbol_keeps_runtime_checks_and_reject_mismatch
    Dir.mktmpdir("rspec-work1-throw") do |dir|
      spec = File.join(dir, "throw_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "throw symbol" do
          it "accepts the expected thrown symbol" do
            expect { throw :done }.to throw_symbol(:done)
          end

          it "rejects a different thrown symbol" do
            expect { throw :other }.to throw_symbol(:done)
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal :payload, catch(:done) { throw :done, :payload }
      refute_equal :done, :other

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "ThrowDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      ok = rows.find { |row| row.dig("matcher", "name") == "throw_symbol" && row["execution_status"] == "passed" }
      bad = rows.find { |row| row.dig("matcher", "name") == "throw_symbol" && row["execution_status"] == "failed" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }
      tagged = ->(name) { { "type" => "symbol", "name" => name } }

      refute_nil ok
      assert_equal "extracted", ok["extraction_status"]
      assert_equal tagged.call("done"), ok["expected_value"]
      refute_equal tagged.call("other"), ok["expected_value"]
      assert_equal tagged.call("done"), ok["observed_thrown"]
      assert_equal "passed", ok["execution_status"]
      assert_equal false, ok["observation_differs_from_expectation"]
      refute_nil bad
      assert_equal "extracted", bad["extraction_status"]
      assert_equal tagged.call("done"), bad["expected_value"]
      assert_equal tagged.call("other"), bad["observed_thrown"]
      assert_equal "failed", bad["execution_status"]
      refute_equal "passed", bad["execution_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_yield_and_stdout_keep_runtime_checks_and_reject_mismatch
    Dir.mktmpdir("rspec-work1-yield") do |dir|
      spec = File.join(dir, "yield_spec.rb")
      File.write(spec, <<~RUBY)
        def yields; yield; end
        def no_yield; nil; end
        RSpec.describe "yield and stdout" do
          it "accepts yield_control" do
            expect { |b| yields(&b) }.to yield_control
          end

          it "rejects a missing yield" do
            expect { |b| no_yield(&b) }.to yield_control
          end

          it "accepts yield_with_args" do
            expect { |b| 1.tap(&b) }.to yield_with_args(1)
          end

          it "rejects different yielded args" do
            expect { |b| 2.tap(&b) }.to yield_with_args(1)
          end

          it "accepts stdout" do
            expect { print "hi" }.to output("hi").to_stdout
          end

          it "rejects different stdout" do
            expect { print "no" }.to output("hi").to_stdout
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      yielded = []
      1.tap { |value| yielded << value }
      assert_equal [1], yielded
      refute_equal [1], [2]
      captured = nil
      old_stdout = $stdout
      begin
        $stdout = StringIO.new
        print "hi"
        captured = $stdout.string
      ensure
        $stdout = old_stdout
      end
      assert_equal "hi", captured
      refute_equal "hi", "no"

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "YieldDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      yield_ok = rows.find { |row| row.dig("matcher", "name") == "yield_control" && row["execution_status"] == "passed" }
      yield_bad = rows.find { |row| row.dig("matcher", "name") == "yield_control" && row["execution_status"] == "failed" }
      args_ok = rows.find { |row| row.dig("matcher", "name") == "yield_with_args" && row["execution_status"] == "passed" }
      args_bad = rows.find { |row| row.dig("matcher", "name") == "yield_with_args" && row["execution_status"] == "failed" }
      stdout_ok = rows.find { |row| row.dig("matcher", "name") == "to_stdout" && row["execution_status"] == "passed" }
      stdout_bad = rows.find { |row| row.dig("matcher", "name") == "to_stdout" && row["execution_status"] == "failed" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil yield_ok
      assert_equal "extracted", yield_ok["extraction_status"]
      assert_equal 1, yield_ok["observed_yield_count"]
      refute_equal 0, yield_ok["observed_yield_count"]
      assert_equal "passed", yield_ok["execution_status"]
      refute_nil yield_bad
      assert_equal 0, yield_bad["observed_yield_count"]
      assert_equal "failed", yield_bad["execution_status"]
      refute_equal "passed", yield_bad["execution_status"]

      refute_nil args_ok
      assert_equal "extracted", args_ok["extraction_status"]
      assert_equal [1], args_ok["expected_value"]
      assert_equal [1], args_ok["observed_yielded_args"]
      refute_equal [2], args_ok["observed_yielded_args"]
      refute_nil args_bad
      assert_equal [1], args_bad["expected_value"]
      assert_equal [2], args_bad["observed_yielded_args"]
      assert_equal "failed", args_bad["execution_status"]

      refute_nil stdout_ok
      assert_equal "extracted", stdout_ok["extraction_status"]
      assert_equal "hi", stdout_ok["expected_value"]
      assert_equal "hi", stdout_ok["observed_output"]
      refute_equal "no", stdout_ok["observed_output"]
      refute_nil stdout_bad
      assert_equal "hi", stdout_bad["expected_value"]
      assert_equal "no", stdout_bad["observed_output"]
      assert_equal "failed", stdout_bad["execution_status"]
      refute_equal "passed", stdout_bad["execution_status"]

      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_stderr_keeps_runtime_checks_and_reject_mismatch
    Dir.mktmpdir("rspec-work1-stderr") do |dir|
      spec = File.join(dir, "stderr_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "stderr" do
          it "accepts stderr" do
            expect { $stderr.print "hi" }.to output("hi").to_stderr
          end

          it "rejects different stderr" do
            expect { $stderr.print "no" }.to output("hi").to_stderr
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      captured = nil
      old_stderr = $stderr
      begin
        $stderr = StringIO.new
        $stderr.print "hi"
        captured = $stderr.string
      ensure
        $stderr = old_stderr
      end
      assert_equal "hi", captured
      refute_equal "hi", "no"

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "StderrDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      ok = rows.find { |row| row.dig("matcher", "name") == "to_stderr" && row["execution_status"] == "passed" }
      bad = rows.find { |row| row.dig("matcher", "name") == "to_stderr" && row["execution_status"] == "failed" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil ok
      assert_equal "extracted", ok["extraction_status"]
      assert_equal "hi", ok["expected_value"]
      assert_equal "hi", ok["observed_output"]
      refute_equal "no", ok["observed_output"]
      assert_equal "passed", ok["execution_status"]
      refute_nil bad
      assert_equal "hi", bad["expected_value"]
      assert_equal "no", bad["observed_output"]
      assert_equal "failed", bad["execution_status"]
      refute_equal "passed", bad["execution_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_yield_once_raise_message_and_change_at_least_keep_runtime_checks
    Dir.mktmpdir("rspec-work1-once") do |dir|
      spec = File.join(dir, "once_spec.rb")
      File.write(spec, <<~RUBY)
        def yields; yield; end
        def twice; yield; yield; end
        RSpec.describe "once raise change" do
          it "accepts a single yield" do
            expect { |b| yields(&b) }.to yield_control.once
          end

          it "rejects two yields" do
            expect { |b| twice(&b) }.to yield_control.once
          end

          it "accepts a matching raise message" do
            expect { raise ArgumentError, "bad" }.to raise_error(ArgumentError, "bad")
          end

          it "rejects a different raise message" do
            expect { raise ArgumentError, "no" }.to raise_error(ArgumentError, "bad")
          end

          it "accepts a change of at least 1" do
            n = 0
            expect { n += 2 }.to change { n }.by_at_least(1)
          end

          it "rejects an unchanged value" do
            n = 0
            expect { n += 0 }.to change { n }.by_at_least(1)
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal 1, 1
      refute_equal 1, 2
      begin
        raise ArgumentError, "bad"
      rescue ArgumentError => e
        assert_equal "bad", e.message
      end
      begin
        raise ArgumentError, "no"
      rescue ArgumentError => e
        refute_equal "bad", e.message
      end
      assert_equal true, (2 - 0) >= 1
      refute_equal true, (0 - 0) >= 1

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "OnceDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      once_ok = rows.find { |row| row.dig("matcher", "modifier") == "once" && row["execution_status"] == "passed" }
      once_bad = rows.find { |row| row.dig("matcher", "modifier") == "once" && row["execution_status"] == "failed" }
      raise_ok = rows.find { |row| row["expected_message"] == "bad" && row["execution_status"] == "passed" }
      raise_bad = rows.find { |row| row["expected_message"] == "bad" && row["execution_status"] == "failed" }
      change_ok = rows.find { |row| row.dig("matcher", "modifier") == "by_at_least" && row["execution_status"] == "passed" }
      change_bad = rows.find { |row| row.dig("matcher", "modifier") == "by_at_least" && row["execution_status"] == "failed" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil once_ok
      assert_equal "extracted", once_ok["extraction_status"]
      assert_equal "yield_control", once_ok.dig("matcher", "name")
      assert_equal 1, once_ok["observed_yield_count"]
      refute_equal 2, once_ok["observed_yield_count"]
      refute_nil once_bad
      assert_equal 2, once_bad["observed_yield_count"]
      assert_equal "failed", once_bad["execution_status"]

      refute_nil raise_ok
      assert_equal "extracted", raise_ok["extraction_status"]
      assert_equal "ArgumentError", raise_ok["expected_value"]
      assert_equal "bad", raise_ok["expected_message"]
      refute_equal "no", raise_ok["expected_message"]
      assert_equal "ArgumentError", raise_ok["observed_error_class"]
      assert_equal "bad", raise_ok["observed_error_message"]
      refute_nil raise_bad
      assert_equal "bad", raise_bad["expected_message"]
      assert_equal "no", raise_bad["observed_error_message"]
      assert_equal "failed", raise_bad["execution_status"]
      refute_equal "passed", raise_bad["execution_status"]

      refute_nil change_ok
      assert_equal "extracted", change_ok["extraction_status"]
      assert_equal 1, change_ok["expected_value"]
      assert_equal 0, change_ok["observed_change_before"]
      assert_equal 2, change_ok["observed_change_after"]
      refute_nil change_bad
      assert_equal 1, change_bad["expected_value"]
      assert_equal 0, change_bad["observed_change_before"]
      assert_equal 0, change_bad["observed_change_after"]
      assert_equal "failed", change_bad["execution_status"]
      refute_equal "passed", change_bad["execution_status"]

      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_yield_counts_change_bounds_raise_regexp_and_exclusive_between
    Dir.mktmpdir("rspec-work1-remain") do |dir|
      spec = File.join(dir, "remain_spec.rb")
      File.write(spec, <<~RUBY)
        def yields; yield; end
        def twice; yield; yield; end
        def no_yield; end
        RSpec.describe "remaining matchers" do
          it "accepts two yields" do
            expect { |b| twice(&b) }.to yield_control.twice
          end

          it "rejects one yield against twice" do
            expect { |b| yields(&b) }.to yield_control.twice
          end

          it "accepts at least one yield" do
            expect { |b| yields(&b) }.to yield_control.at_least(1)
          end

          it "rejects a missing yield against at_least" do
            expect { |b| no_yield(&b) }.to yield_control.at_least(1)
          end

          it "accepts at most one yield" do
            expect { |b| yields(&b) }.to yield_control.at_most(1)
          end

          it "rejects two yields against at_most" do
            expect { |b| twice(&b) }.to yield_control.at_most(1)
          end

          it "accepts a signed change of at most 1" do
            n = 0
            expect { n -= 2 }.to change { n }.by_at_most(1)
          end

          it "rejects a signed change above 1" do
            n = 0
            expect { n += 2 }.to change { n }.by_at_most(1)
          end

          it "accepts a change to 1" do
            n = 0
            expect { n = 1 }.to change { n }.to(1)
          end

          it "rejects an unchanged to-value" do
            n = 1
            expect { n = 1 }.to change { n }.to(1)
          end

          it "accepts a change from 0" do
            n = 0
            expect { n = 1 }.to change { n }.from(0)
          end

          it "rejects a wrong from-value" do
            n = 1
            expect { n = 2 }.to change { n }.from(0)
          end

          it "accepts a matching raise regexp" do
            expect { raise ArgumentError, "bad" }.to raise_error(ArgumentError, /bad/)
          end

          it "rejects a non-matching raise regexp" do
            expect { raise ArgumentError, "no" }.to raise_error(ArgumentError, /bad/)
          end

          it "accepts an exclusive between value" do
            expect(2).to be_between(1, 3).exclusive
          end

          it "rejects an exclusive endpoint" do
            expect(1).to be_between(1, 3).exclusive
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal 2, 2
      refute_equal 2, 1
      assert_equal true, 1 >= 1
      refute_equal true, 0 >= 1
      assert_equal true, 1 <= 1
      refute_equal true, 2 <= 1
      assert_equal true, (-2 - 0) <= 1
      refute_equal true, (2 - 0) <= 1
      assert_equal 1, 1
      refute_equal true, (1 != 1)
      assert_equal 0, 0
      refute_equal 0, 1
      assert_match(/bad/, "bad")
      refute_match(/bad/, "no")
      assert_equal true, (1 < 2 && 2 < 3)
      refute_equal true, (1 < 1 && 1 < 3)

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "RemainDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      twice_ok = rows.find { |row| row.dig("matcher", "modifier") == "twice" && row["execution_status"] == "passed" }
      twice_bad = rows.find { |row| row.dig("matcher", "modifier") == "twice" && row["execution_status"] == "failed" }
      least_ok = rows.find { |row| row.dig("matcher", "modifier") == "at_least" && row["execution_status"] == "passed" }
      least_bad = rows.find { |row| row.dig("matcher", "modifier") == "at_least" && row["execution_status"] == "failed" }
      most_ok = rows.find { |row| row.dig("matcher", "modifier") == "at_most" && row.dig("matcher", "name") == "yield_control" && row["execution_status"] == "passed" }
      most_bad = rows.find { |row| row.dig("matcher", "modifier") == "at_most" && row.dig("matcher", "name") == "yield_control" && row["execution_status"] == "failed" }
      change_most_ok = rows.find { |row| row.dig("matcher", "modifier") == "by_at_most" && row["execution_status"] == "passed" }
      change_most_bad = rows.find { |row| row.dig("matcher", "modifier") == "by_at_most" && row["execution_status"] == "failed" }
      to_ok = rows.find { |row| row.dig("matcher", "modifier") == "to" && row["execution_status"] == "passed" }
      to_bad = rows.find { |row| row.dig("matcher", "modifier") == "to" && row["execution_status"] == "failed" }
      from_ok = rows.find { |row| row.dig("matcher", "modifier") == "from" && row["execution_status"] == "passed" }
      from_bad = rows.find { |row| row.dig("matcher", "modifier") == "from" && row["execution_status"] == "failed" }
      raise_ok = rows.find { |row| row["expected_message"] == "/bad/" && row["execution_status"] == "passed" }
      raise_bad = rows.find { |row| row["expected_message"] == "/bad/" && row["execution_status"] == "failed" }
      excl_ok = rows.find { |row| row["expected_value"].is_a?(Hash) && row.dig("expected_value", "exclusive") == true && row["execution_status"] == "passed" }
      excl_bad = rows.find { |row| row["expected_value"].is_a?(Hash) && row.dig("expected_value", "exclusive") == true && row["execution_status"] == "failed" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil twice_ok
      assert_equal "extracted", twice_ok["extraction_status"]
      assert_equal 2, twice_ok["observed_yield_count"]
      refute_nil twice_bad
      assert_equal 1, twice_bad["observed_yield_count"]
      refute_nil least_ok
      assert_equal 1, least_ok["expected_value"]
      assert_equal 1, least_ok["observed_yield_count"]
      refute_nil least_bad
      assert_equal 0, least_bad["observed_yield_count"]
      refute_nil most_ok
      assert_equal 1, most_ok["observed_yield_count"]
      refute_nil most_bad
      assert_equal 2, most_bad["observed_yield_count"]
      refute_nil change_most_ok
      assert_equal 1, change_most_ok["expected_value"]
      assert_equal(-2, change_most_ok["observed_change_after"])
      refute_nil change_most_bad
      assert_equal 2, change_most_bad["observed_change_after"]
      refute_nil to_ok
      assert_equal 1, to_ok["expected_value"]
      assert_equal 0, to_ok["observed_change_before"]
      assert_equal 1, to_ok["observed_change_after"]
      refute_nil to_bad
      assert_equal 1, to_bad["observed_change_before"]
      assert_equal 1, to_bad["observed_change_after"]
      refute_nil from_ok
      assert_equal 0, from_ok["expected_value"]
      assert_equal 0, from_ok["observed_change_before"]
      refute_nil from_bad
      assert_equal 0, from_bad["expected_value"]
      refute_equal 1, from_bad["expected_value"]
      assert_equal 1, from_bad["observed_change_before"]
      refute_nil raise_ok
      assert_equal "extracted", raise_ok["extraction_status"]
      assert_equal "/bad/", raise_ok["expected_message"]
      assert_equal "bad", raise_ok["observed_error_message"]
      refute_nil raise_bad
      assert_equal "/bad/", raise_bad["expected_message"]
      refute_equal "/no/", raise_bad["expected_message"]
      assert_equal "no", raise_bad["observed_error_message"]
      refute_nil excl_ok
      assert_equal "extracted", excl_ok["extraction_status"]
      assert_equal true, excl_ok.dig("expected_value", "exclusive")
      assert_equal 2, excl_ok["observed_value"]
      refute_nil excl_bad
      assert_equal 1, excl_bad["observed_value"]
      assert_equal "failed", excl_bad["execution_status"]
      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_string_match_keeps_rspec_success_when_matcher_returns_matchdata
    Dir.mktmpdir("rspec-work1-match-str") do |dir|
      spec = File.join(dir, "match_str_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "string match" do
          it "accepts a substring" do
            expect("abc").to match("b")
          end

          it "rejects a missing substring" do
            expect("abc").to match("z")
          end

          it "accepts a regexp prefix" do
            expect("abc").to start_with(/a/)
          end

          it "rejects a missing regexp prefix" do
            expect("abc").to start_with(/z/)
          end
        end
      RUBY
      assert_match(/b/, "abc")
      refute_match(/z/, "abc")

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "MatchDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      ok = rows.find { |row| row["observed_value"] == "abc" && row["expected_value"] == "b" && row["execution_status"] == "passed" }
      bad = rows.find { |row| row["expected_value"] == "z" }
      prefix_ok = rows.find { |row| row["expected_value"] == "/a/" && row["execution_status"] == "passed" }
      prefix_bad = rows.find { |row| row["expected_value"] == "/z/" }

      refute_nil ok
      assert_equal "extracted", ok["extraction_status"]
      assert_equal "b", ok["expected_value"]
      refute_equal "z", ok["expected_value"]
      assert_equal "passed", ok["execution_status"]
      refute_equal "failed", ok["execution_status"]
      refute_nil bad
      assert_equal "extracted", bad["extraction_status"]
      assert_equal "z", bad["expected_value"]
      refute_equal "b", bad["expected_value"]
      assert_equal "failed", bad["execution_status"]
      refute_equal "passed", bad["execution_status"]
      refute_nil prefix_ok
      assert_equal "extracted", prefix_ok["extraction_status"]
      assert_equal "/a/", prefix_ok["expected_value"]
      refute_equal "/z/", prefix_ok["expected_value"]
      refute_nil prefix_bad
      assert_equal "extracted", prefix_bad["extraction_status"]
      assert_equal "/z/", prefix_bad["expected_value"]
      assert_equal "failed", prefix_bad["execution_status"]
      refute_equal "passed", prefix_bad["execution_status"]
    end
  end

  def test_work1_exactly_include_matcher_and_have_attributes_matcher
    Dir.mktmpdir("rspec-work1-nested") do |dir|
      spec = File.join(dir, "nested_spec.rb")
      File.write(spec, <<~RUBY)
        def yields; yield; end
        def twice; yield; yield; end
        RSpec.describe "nested matchers" do
          it "accepts exactly one yield" do
            expect { |b| yields(&b) }.to yield_control.exactly(1)
          end

          it "rejects two yields against exactly one" do
            expect { |b| twice(&b) }.to yield_control.exactly(1)
          end

          it "accepts include of an odd matcher" do
            expect([1, 2]).to include(be_odd)
          end

          it "rejects include of an odd matcher when none are odd" do
            expect([2, 4]).to include(be_odd)
          end

          it "accepts have_attributes with an eq matcher" do
            expect(Struct.new(:size).new(2)).to have_attributes(size: eq(2))
          end

          it "rejects have_attributes with a wrong eq matcher" do
            expect(Struct.new(:size).new(2)).to have_attributes(size: eq(3))
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal 1, 1
      refute_equal 1, 2
      assert_equal true, [1, 2].any?(&:odd?)
      refute_equal true, [2, 4].any?(&:odd?)
      assert_equal 2, Struct.new(:size).new(2).size
      refute_equal 3, Struct.new(:size).new(2).size

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "NestedDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      exactly_ok = rows.find { |row| row.dig("matcher", "modifier") == "exactly" && row["execution_status"] == "passed" }
      exactly_bad = rows.find { |row| row.dig("matcher", "modifier") == "exactly" && row["execution_status"] == "failed" }
      include_ok = rows.find { |row| row.dig("matcher", "name") == "include" && row["execution_status"] == "passed" }
      include_bad = rows.find { |row| row.dig("matcher", "name") == "include" && row["execution_status"] == "failed" }
      attr_ok = rows.find { |row| row.dig("matcher", "name") == "have_attributes" && row["execution_status"] == "passed" }
      attr_bad = rows.find { |row| row.dig("matcher", "name") == "have_attributes" && row["execution_status"] == "failed" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil exactly_ok
      assert_equal "extracted", exactly_ok["extraction_status"]
      assert_equal "yield_control", exactly_ok.dig("matcher", "name")
      assert_equal 1, exactly_ok["expected_value"]
      assert_equal 1, exactly_ok["observed_yield_count"]
      refute_equal 2, exactly_ok["observed_yield_count"]
      refute_nil exactly_bad
      assert_equal 1, exactly_bad["expected_value"]
      assert_equal 2, exactly_bad["observed_yield_count"]
      assert_equal "failed", exactly_bad["execution_status"]

      refute_nil include_ok
      assert_equal "extracted", include_ok["extraction_status"]
      assert_equal({ "type" => "matcher", "constraint" => { "name" => "be_odd", "expected" => true } }, include_ok["expected_value"])
      refute_equal 1, include_ok["expected_value"]
      refute_nil include_bad
      assert_equal "failed", include_bad["execution_status"]
      refute_equal "passed", include_bad["execution_status"]

      refute_nil attr_ok
      assert_equal "extracted", attr_ok["extraction_status"]
      assert_equal({ "type" => "matcher", "constraint" => { "name" => "eq", "expected" => 2 } }, attr_ok.dig("expected_value", "entries", 0, "value"))
      refute_equal 2, attr_ok.dig("expected_value", "entries", 0, "value")
      refute_nil attr_bad
      assert_equal({ "type" => "matcher", "constraint" => { "name" => "eq", "expected" => 3 } }, attr_bad.dig("expected_value", "entries", 0, "value"))
      refute_equal 2, attr_bad.dig("expected_value", "entries", 0, "value")
      assert_equal "failed", attr_bad["execution_status"]

      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end

  def test_work1_literal_eq_predicates_class_aliases_collection_matchers_and_yield_no_args
    Dir.mktmpdir("rspec-work1-remain") do |dir|
      spec = File.join(dir, "remain_spec.rb")
      File.write(spec, <<~RUBY)
        def yields; yield; end
        def yields_arg; yield 1; end
        RSpec.describe "remaining extractable matchers" do
          it "accepts a literal eq" do
            expect(1).to eq(1)
          end

          it "rejects a wrong literal eq" do
            expect(2).to eq(1)
          end

          it "accepts be_positive" do
            expect(1).to be_positive
          end

          it "rejects zero as positive" do
            expect(0).to be_positive
          end

          it "accepts be_zero" do
            expect(0).to be_zero
          end

          it "rejects one as zero" do
            expect(1).to be_zero
          end

          it "accepts a_kind_of" do
            expect(1).to a_kind_of(Integer)
          end

          it "rejects a wrong a_kind_of" do
            expect("1").to a_kind_of(Integer)
          end

          it "accepts an_instance_of" do
            expect(1).to an_instance_of(Integer)
          end

          it "rejects a float as an Integer instance" do
            expect(1.0).to an_instance_of(Integer)
          end

          it "accepts contain_exactly with matchers" do
            expect([1, 2]).to contain_exactly(be_odd, be_even)
          end

          it "rejects contain_exactly matchers without an even member" do
            expect([1, 3]).to contain_exactly(be_odd, be_even)
          end

          it "accepts yield_with_no_args" do
            expect { |b| yields(&b) }.to yield_with_no_args
          end

          it "rejects yielded arguments against yield_with_no_args" do
            expect { |b| yields_arg(&b) }.to yield_with_no_args
          end

          it "keeps satisfy unsupported" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
      assert_equal 1, 1
      refute_equal 1, 2
      assert_equal true, 1.positive?
      refute_equal true, 0.positive?
      assert_equal true, 0.zero?
      refute_equal true, 1.zero?
      assert_equal true, 1.is_a?(Integer)
      refute_equal true, "1".is_a?(Integer)
      assert_equal true, 1.instance_of?(Integer)
      refute_equal true, 1.0.instance_of?(Integer)
      assert_equal true, [1, 2].any?(&:odd?) && [1, 2].any?(&:even?)
      refute_equal true, [1, 3].any?(&:even?)

      rows = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "RemainDummy", target_method: "for", repo_root: REPO_ROOT
      ).fetch("expectations")
      eq_ok = rows.find { |row| row.dig("operation", "raw") == "1" && row.dig("matcher", "name") == "eq" }
      eq_bad = rows.find { |row| row.dig("operation", "raw") == "2" && row.dig("matcher", "name") == "eq" }
      pos_ok = rows.find { |row| row.dig("matcher", "name") == "be_positive" && row["execution_status"] == "passed" }
      pos_bad = rows.find { |row| row.dig("matcher", "name") == "be_positive" && row["execution_status"] == "failed" }
      zero_ok = rows.find { |row| row.dig("matcher", "name") == "be_zero" && row["execution_status"] == "passed" }
      zero_bad = rows.find { |row| row.dig("matcher", "name") == "be_zero" && row["execution_status"] == "failed" }
      kind_ok = rows.find { |row| row.dig("matcher", "name") == "a_kind_of" && row["execution_status"] == "passed" }
      kind_bad = rows.find { |row| row.dig("matcher", "name") == "a_kind_of" && row["execution_status"] == "failed" }
      inst_ok = rows.find { |row| row.dig("matcher", "name") == "an_instance_of" && row["execution_status"] == "passed" }
      inst_bad = rows.find { |row| row.dig("matcher", "name") == "an_instance_of" && row["execution_status"] == "failed" }
      contain_ok = rows.find { |row| row.dig("matcher", "name") == "contain_exactly" && row["execution_status"] == "passed" }
      contain_bad = rows.find { |row| row.dig("matcher", "name") == "contain_exactly" && row["execution_status"] == "failed" }
      yield_ok = rows.find { |row| row.dig("matcher", "name") == "yield_with_no_args" && row["execution_status"] == "passed" }
      yield_bad = rows.find { |row| row.dig("matcher", "name") == "yield_with_no_args" && row["execution_status"] == "failed" }
      unsupported = rows.find { |row| row.dig("matcher", "name") == "satisfy" }

      refute_nil eq_ok
      assert_equal "extracted", eq_ok["extraction_status"]
      refute_equal "unsupported_input", eq_ok["extraction_status"]
      assert_equal 1, eq_ok["expected_value"]
      assert_equal 1, eq_ok["observed_value"]
      refute_nil eq_bad
      assert_equal "extracted", eq_bad["extraction_status"]
      assert_equal 1, eq_bad["expected_value"]
      refute_equal 2, eq_bad["expected_value"]
      assert_equal 2, eq_bad["observed_value"]
      assert_equal "failed", eq_bad["execution_status"]

      refute_nil pos_ok
      assert_equal "extracted", pos_ok["extraction_status"]
      refute_nil pos_bad
      assert_equal "failed", pos_bad["execution_status"]
      refute_nil zero_ok
      assert_equal "extracted", zero_ok["extraction_status"]
      refute_nil zero_bad
      assert_equal "failed", zero_bad["execution_status"]

      refute_nil kind_ok
      assert_equal "extracted", kind_ok["extraction_status"]
      assert_equal "Integer", kind_ok["expected_value"]
      refute_nil kind_bad
      assert_equal "failed", kind_bad["execution_status"]
      refute_nil inst_ok
      assert_equal "extracted", inst_ok["extraction_status"]
      refute_nil inst_bad
      assert_equal "failed", inst_bad["execution_status"]

      refute_nil contain_ok
      assert_equal "extracted", contain_ok["extraction_status"]
      assert_equal "be_odd", contain_ok.dig("expected_value", 0, "constraint", "name")
      refute_equal 1, contain_ok.dig("expected_value", 0)
      refute_nil contain_bad
      assert_equal "failed", contain_bad["execution_status"]

      refute_nil yield_ok
      assert_equal "extracted", yield_ok["extraction_status"]
      assert_equal [], yield_ok["observed_yielded_args"]
      refute_nil yield_bad
      assert_equal [1], yield_bad["observed_yielded_args"]
      assert_equal "failed", yield_bad["execution_status"]

      assert_equal "unsupported_matcher", unsupported["extraction_status"]
      refute_equal "extracted", unsupported["extraction_status"]
    end
  end
end
