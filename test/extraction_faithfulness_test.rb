# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "prism"
require "stringio"
require "tmpdir"
require_relative "../lib/rails_formal/rspec_expectation_extractor"

class ExtractionFaithfulnessTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  SPEC = File.join(ROOT, "test/fixtures/rspec_expectation_extractor/amount_approval_rule_spec.rb")
  LIB = File.join(ROOT, "test/fixtures/rspec_expectation_extractor/amount_approval_rule.rb")

  def extract(spec, klass: "NeutralAmountApprovalRule", method: "approvable?")
    RailsFormal::RSpecExpectationExtractor.extract_and_observe(
      spec_path: spec, target_class: klass, target_method: method,
      input_types_and_units: { "amount_yen" => { "type" => "integer", "unit" => "JPY" } },
      repo_root: ROOT
    )
  end

  def faithful?(exp)
    return true unless %w[eq eql be].include?(exp.dig("matcher", "name"))
    return true if exp["hypothesis_only"] || exp["execution_status"] != "passed" && exp["execution_status"] != "failed"
    return false if exp["observed_value"].nil? && exp["expected_value"] != nil

    agrees = exp["expected_value"] == exp["observed_value"]
    positive = exp.dig("matcher", "polarity") != "not_to"
    passed = exp["execution_status"] == "passed"
    passed == (positive ? agrees : !agrees)
  end

  def test_passed_amount_expectations_keep_static_expected_and_match_runtime
    result = extract(SPEC)
    rows = result.fetch("expectations").select { |exp| %w[eq eql be].include?(exp.dig("matcher", "name")) && !exp["hypothesis_only"] }
    refute_empty rows
    rows.each do |exp|
      assert faithful?(exp), exp.inspect
      refute exp["observation_differs_from_expectation"] if exp["execution_status"] == "passed" && exp.dig("matcher", "polarity") != "not_to"
    end
  end

  def test_be_and_eql_follow_rspec_equality_semantics_for_distinct_values
    Dir.mktmpdir do |dir|
      path = File.join(dir, "matcher_semantics_spec.rb")
      File.write(path, <<~'SPEC')
        class MatcherSemantics
          def self.value(kind)
            kind == :text ? String.new("same") : 1
          end
        end

        RSpec.describe MatcherSemantics do
          it "distinguishes equality, eql?, and be identity" do
            expect(MatcherSemantics.value(:text)).not_to be("same")
            expect(MatcherSemantics.value(:text)).to eq("same")
            expect(MatcherSemantics.value(:number)).not_to eql(1.0)
          end
        end
      SPEC

      rows = extract(path, klass: "MatcherSemantics", method: "value").fetch("expectations")
      assert_equal %w[be eq eql], rows.map { |row| row.dig("matcher", "name") }
      assert_equal %w[passed passed passed], rows.map { |row| row.fetch("execution_status") }, JSON.pretty_generate(rows)
      assert rows.none? { |row| row.fetch("observation_differs_from_expectation") }, JSON.pretty_generate(rows)
    end
  end

  def test_rspec_include_aliases_preserve_hash_collection_and_string_semantics
    Dir.mktmpdir do |dir|
      path = File.join(dir, "include_aliases_spec.rb")
      File.write(path, <<~'SPEC')
        class IncludeAliases
          def self.value(kind)
            { hash: { role: :admin, active: true }, list: [:admin, :reviewer], text: "approval" }.fetch(kind)
          end
        end

        RSpec.describe IncludeAliases do
          it "extracts standard include aliases" do
            expect(IncludeAliases.value(:hash)).to a_hash_including(role: :admin)
            expect(IncludeAliases.value(:list)).to a_collection_including(:reviewer)
            expect(IncludeAliases.value(:text)).to a_string_including("prova")
            expect(IncludeAliases.value(:list)).not_to a_collection_including(:guest)
          end
        end
      SPEC

      rows = extract(path, klass: "IncludeAliases", method: "value").fetch("expectations")
      assert_equal Array.new(4, "include"), rows.map { |row| row.dig("matcher", "name") }
      assert_equal [
        [{ "type" => "hash", "entries" => [
          { "key" => { "type" => "symbol", "name" => "role" }, "value" => { "type" => "symbol", "name" => "admin" } }
        ] }],
        [{ "type" => "symbol", "name" => "reviewer" }],
        ["prova"],
        [{ "type" => "symbol", "name" => "guest" }]
      ], rows.map { |row| row.fetch("expected_members") }
      assert rows.all? { |row| row.fetch("extraction_status") == "extracted" }, JSON.pretty_generate(rows)
      assert_equal Array.new(4, "passed"), rows.map { |row| row.fetch("execution_status") }, JSON.pretty_generate(rows)
      assert rows.none? { |row| row.fetch("observation_differs_from_expectation") }, JSON.pretty_generate(rows)

      extended = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: path, target_targets: [{ "class" => "IncludeAliases", "method" => "value" }],
        repo_root: ROOT
      ).fetch("expectations")
      assert_equal Array.new(4, "include"), extended.map { |row| row.dig("matcher", "name") }
      assert_equal Array.new(4, "extracted"), extended.map { |row| row.fetch("extraction_status") }
    end
  end

  def test_equal_matcher_supports_immediate_literals_and_rejects_heap_identity
    Dir.mktmpdir do |dir|
      path = File.join(dir, "identity_matcher_spec.rb")
      File.write(path, <<~'SPEC')
        class IdentityMatcher
          def self.value(kind)
            { number: 1, symbol: :admin, text: String.new("same") }.fetch(kind)
          end
        end

        RSpec.describe IdentityMatcher do
          it "only extracts identity for immediate literals" do
            expect(IdentityMatcher.value(:number)).to equal(1)
            expect(IdentityMatcher.value(:symbol)).to equal(:admin)
            expect(IdentityMatcher.value(:text)).not_to equal("same")
          end

          it "reports a false identity claim as a mismatch" do
            expect(IdentityMatcher.value(:number)).not_to equal(1)
          end
        end
      SPEC

      rows = extract(path, klass: "IdentityMatcher", method: "value").fetch("expectations")
      assert_equal Array.new(4, "equal"), rows.map { |row| row.dig("matcher", "name") }
      assert_equal %w[extracted extracted unsupported_expected_expression extracted],
                   rows.map { |row| row.fetch("extraction_status") }, JSON.pretty_generate(rows)
      assert_equal %w[passed passed passed failed], rows.map { |row| row.fetch("execution_status") }, JSON.pretty_generate(rows)
      assert_equal [1, { "type" => "symbol", "name" => "admin" }, "same", 1], rows.map { |row| row.fetch("expected_value") }
      assert_equal [false, false, false, true], rows.map { |row| row.fetch("observation_differs_from_expectation") }

      extended = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: path, target_targets: [{ "class" => "IdentityMatcher", "method" => "value" }],
        repo_root: ROOT
      ).fetch("expectations")
      assert_equal %w[extracted extracted unsupported_expected_expression extracted],
                   extended.map { |row| row.fetch("extraction_status") }, JSON.pretty_generate(extended)
    end
  end

  def test_inverted_expected_and_mutated_implementation_are_unfaithful_and_keep_static_ir
    Dir.mktmpdir do |dir|
      FileUtils.cp(LIB, dir)
      flipped = File.join(dir, "flipped_spec.rb")
      File.write(flipped, File.read(SPEC).sub("approvable?(50_000)).to eq(true)", "approvable?(50_000)).to eq(false)"))
      inverted = extract(flipped).fetch("expectations").find { |exp| exp.dig("operation", "args") == [50_000] }
      assert_equal false, inverted["expected_value"]
      assert_equal true, inverted["observed_value"]
      assert_equal "failed", inverted["execution_status"]
      refute faithful?(inverted.merge("execution_status" => "passed"))

      File.write(File.join(dir, "amount_approval_rule.rb"), File.read(LIB).sub("amount_yen <= MAX_AUTO_APPROVAL_YEN", "amount_yen < 0"))
      spec_copy = File.join(dir, "amount_approval_rule_spec.rb")
      FileUtils.cp(SPEC, spec_copy)
      mutated = extract(spec_copy).fetch("expectations").find { |exp| exp.dig("operation", "args") == [0] }
      assert_equal true, mutated["expected_value"]
      assert_equal false, mutated["observed_value"]
      assert_equal "failed", mutated["execution_status"]
      overwritten = mutated.merge("expected_value" => mutated["observed_value"], "execution_status" => "passed")
      assert faithful?(overwritten)
      refute_equal mutated["expected_value"], overwritten["expected_value"]
    end
  end

  def test_independent_cruby_call_matches_extracted_observation_and_mutated_rule_does_not
    require LIB
    independent = NeutralAmountApprovalRule.approvable?(0)
    extracted = extract(SPEC).fetch("expectations").find { |exp| exp.dig("operation", "args") == [0] }
    refute_nil extracted
    assert_equal true, independent
    assert_equal independent, extracted["observed_value"]
    assert_equal "passed", extracted["execution_status"]

    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "amount_approval_rule.rb"), File.read(LIB).sub("amount_yen <= MAX_AUTO_APPROVAL_YEN", "amount_yen < 0"))
      spec_copy = File.join(dir, "amount_approval_rule_spec.rb")
      FileUtils.cp(SPEC, spec_copy)
      mutated = extract(spec_copy).fetch("expectations").find { |exp| exp.dig("operation", "args") == [0] }
      load File.join(dir, "amount_approval_rule.rb")
      independent_mutated = NeutralAmountApprovalRule.approvable?(0)
      assert_equal false, independent_mutated
      assert_equal independent_mutated, mutated["observed_value"]
      refute_equal independent, independent_mutated
      assert_equal "failed", mutated["execution_status"]
      refute_equal "passed", mutated["execution_status"]
    end
  ensure
    load LIB
  end

  def test_independent_approval_policy_calls_match_extracted_observations
    consumer = File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer")
    spec = File.join(consumer, "spec/approval_spec.rb")
    require File.join(consumer, "app/policies/approval_policy.rb")
    actor = Data.define(:id, :role, :tenant_key)
    member = actor.new(1, "member", "tenant_a")
    manager = actor.new(2, "manager", "tenant_a")
    independent = {
      [member, "tenant_a"] => true,
      [manager, "tenant_a"] => false,
      [nil, "tenant_a"] => false
    }
    extracted = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
      spec_path: spec, target_class: "ApprovalPolicy", target_method: "can_request?",
      repo_root: ROOT
    ).fetch("expectations").select { |exp| exp.dig("operation", "method") == "can_request?" }
    refute_empty extracted
    independent.each do |(who, tenant), expected|
      observed = ApprovalPolicy.can_request?(who, tenant)
      assert_equal expected, observed
      row = extracted.find { |exp| exp["expected_value"] == expected && exp["execution_status"] == "passed" && exp["observed_value"] == observed }
      refute_nil row, extracted.inspect
      assert_equal observed, row["observed_value"]
    end

    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(consumer, "*")), dir)
      path = File.join(dir, "app/policies/approval_policy.rb")
      File.write(path, File.read(path).sub(
        '!actor.nil? && actor.role == "member" && actor.tenant_key == tenant_key',
        "true"
      ))
      mutated = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: File.join(dir, "spec/approval_spec.rb"), target_class: "ApprovalPolicy", target_method: "can_request?",
        repo_root: ROOT
      ).fetch("expectations").find { |exp| exp["expected_value"] == false && exp.dig("operation", "args")&.include?("tenant_a") }
      load path
      independent_mutated = ApprovalPolicy.can_request?(manager, "tenant_a")
      assert_equal true, independent_mutated
      refute_nil mutated
      assert_equal false, mutated["expected_value"]
      assert_equal "failed", mutated["execution_status"]
      refute_equal "passed", mutated["execution_status"]
    end
  ensure
    load File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer/app/policies/approval_policy.rb")
  end

  def test_minitest_class_without_minitest_test_stays_unknown
    Dir.mktmpdir do |dir|
      path = File.join(dir, "plain_approval_test.rb")
      File.write(path, <<~'RUBY')
        class ApprovalTest
          def test_neutral_consumer_is_inventoried
            assert true
          end
        end
      RUBY
      row = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
                  .fetch("expectations").first
      assert_equal "unknown", row["execution_status"]
      assert_nil row["observed_value"]
      refute_equal "passed", row["execution_status"]
    end
  end

  def independent_literal_eqs(spec_path)
    parsed = Prism.parse(File.read(spec_path, encoding: "utf-8"))
    raise parsed.errors.map(&:message).join("; ") unless parsed.errors.empty?

    rows = []
    pending_example = lambda do |node|
      found = false
      scan = lambda do |child|
        return unless child.is_a?(Prism::Node)

        found = true if child.is_a?(Prism::CallNode) && child.name.to_s == "pending"
        child.compact_child_nodes.each { |nested| scan.call(nested) }
      end
      scan.call(node)
      found
    end
    integer_literal = lambda do |node|
      return node.value if node.is_a?(Prism::IntegerNode)
      return -node.receiver.value if node.is_a?(Prism::CallNode) && node.name.to_s == "-@" &&
                                    node.receiver.is_a?(Prism::IntegerNode)

      nil
    end
    walk = lambda do |node|
      return unless node.is_a?(Prism::Node)
      return if node.is_a?(Prism::CallNode) && node.name.to_s == "it" && pending_example.call(node)

      if node.is_a?(Prism::CallNode) && %w[to not_to].include?(node.name.to_s) &&
         node.receiver.is_a?(Prism::CallNode) && node.receiver.name.to_s == "expect" &&
         node.arguments&.arguments&.first.is_a?(Prism::CallNode) &&
         node.arguments.arguments.first.name.to_s == "eq"
        expect_call = node.receiver.arguments.arguments.first
        eq_call = node.arguments.arguments.first
        arg = integer_literal.call(expect_call.arguments&.arguments&.first)
        expected_node = eq_call.arguments&.arguments&.first
        if expect_call.receiver.is_a?(Prism::ConstantReadNode) && !arg.nil? &&
           (expected_node.is_a?(Prism::TrueNode) || expected_node.is_a?(Prism::FalseNode))
          rows << {
            "receiver" => expect_call.receiver.name.to_s,
            "method" => expect_call.name.to_s,
            "arg" => arg,
            "expected" => expected_node.is_a?(Prism::TrueNode),
            "positive" => node.name.to_s == "to"
          }
        end
      end
      node.compact_child_nodes.each { |child| walk.call(child) }
    end
    walk.call(parsed.value)
    rows
  end

  def test_independent_prism_parse_and_cruby_call_match_extracted_literal_eq
    require LIB
    source_rows = independent_literal_eqs(SPEC)
    refute_empty source_rows
    extracted = extract(SPEC).fetch("expectations").select { |exp| %w[eq].include?(exp.dig("matcher", "name")) && !exp["hypothesis_only"] }
    source_rows.each do |src|
      observed = NeutralAmountApprovalRule.approvable?(src["arg"])
      agrees = src["expected"] == observed
      passed = src["positive"] ? agrees : !agrees
      row = extracted.find { |exp| exp.dig("operation", "args") == [src["arg"]] && exp.dig("matcher", "polarity") == (src["positive"] ? "to" : "not_to") }
      refute_nil row, src.inspect
      assert_equal src["expected"], row["expected_value"]
      assert_equal observed, row["observed_value"]
      assert_equal(passed ? "passed" : "failed", row["execution_status"])
    end

    unsupported = extract(SPEC).fetch("expectations").find { |exp| exp.dig("matcher", "name") == "satisfy" }
    assert_equal "unsupported_matcher", unsupported["extraction_status"]
    refute_equal "extracted", unsupported["extraction_status"]

    Dir.mktmpdir do |dir|
      FileUtils.cp(LIB, dir)
      flipped = File.join(dir, "flipped_spec.rb")
      File.write(flipped, File.read(SPEC).sub("approvable?(50_000)).to eq(true)", "approvable?(50_000)).to eq(false)"))
      independent = independent_literal_eqs(flipped).find { |row| row["arg"] == 50_000 }
      observed = NeutralAmountApprovalRule.approvable?(50_000)
      assert_equal false, independent["expected"]
      assert_equal true, observed
      refute_equal independent["expected"], observed
      extracted_flipped = extract(flipped).fetch("expectations").find { |exp| exp.dig("operation", "args") == [50_000] }
      assert_equal independent["expected"], extracted_flipped["expected_value"]
      assert_equal "failed", extracted_flipped["execution_status"]
    end
  end

  def test_unless_truthy_keeps_independent_truthiness_and_rejects_a_falsy_observation
    Dir.mktmpdir do |dir|
      path = File.join(dir, "unless_truthy_faithfulness_test.rb")
      File.write(path, <<~'RUBY')
        used = 0
        unless used.zero?
          raise "used was not zero"
        end
      RUBY
      row = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
                    .fetch("expectations").find { |exp| exp.dig("matcher", "name") == "unless_truthy" }
      refute_nil row
      assert_equal true, row["expected_value"]
      assert_equal true, row["observed_value"]
      assert_equal "passed", row["execution_status"]

      File.write(path, <<~'RUBY')
        used = 2
        unless used.zero?
          raise "used was not zero"
        end
      RUBY
      bad = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
                  .fetch("expectations").find { |exp| exp.dig("matcher", "name") == "unless_truthy" }
      refute_nil bad
      assert_equal true, bad["expected_value"]
      assert_equal false, bad["observed_value"]
      assert_equal "failed", bad["execution_status"]
      overwritten = bad.merge("observed_value" => true, "execution_status" => "passed")
      refute_equal bad["observed_value"], overwritten["observed_value"]
    end
  end

  def test_independent_prism_and_cruby_class_check_match_extracted_be_a
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "class_faithfulness_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "class faithfulness" do
          it "records Integer" do
            expect(1).to be_a(Integer)
          end

          it "rejects String without rewriting the expected class" do
            expect(1).to be_a(String)
          end
        end
      RUBY
      parsed = Prism.parse(File.read(spec))
      raise parsed.errors.map(&:message).join("; ") unless parsed.errors.empty?

      source = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name.to_s == "to" &&
           node.receiver.is_a?(Prism::CallNode) && node.receiver.name.to_s == "expect" &&
           node.arguments&.arguments&.first.is_a?(Prism::CallNode) &&
           node.arguments.arguments.first.name.to_s == "be_a"
          class_node = node.arguments.arguments.first.arguments&.arguments&.first
          source << class_node.name.to_s if class_node.is_a?(Prism::ConstantReadNode)
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal %w[Integer String], source

      independent = 1
      assert_equal "Integer", independent.class.name
      refute independent.is_a?(String)

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      integer_row = rows.find { |row| row["expected_value"] == "Integer" }
      string_row = rows.find { |row| row["expected_value"] == "String" }
      assert_equal independent, integer_row["observed_value"]
      assert_equal "passed", integer_row["execution_status"]
      assert_equal "String", string_row["expected_value"]
      assert_equal independent, string_row["observed_value"]
      assert_equal "failed", string_row["execution_status"]
      refute_equal "passed", string_row["execution_status"]
    end
  end

  def test_independent_prism_and_cruby_prefix_and_empty_match_extracted_rows
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "prefix_faithfulness_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "prefix faithfulness" do
          it "records a matching prefix" do
            expect("alpha").to start_with("al")
            expect([]).to be_empty
          end

          it "rejects a missing prefix without rewriting the expected value" do
            expect("alpha").to start_with("zz")
          end
        end
      RUBY
      parsed = Prism.parse(File.read(spec))
      raise parsed.errors.map(&:message).join("; ") unless parsed.errors.empty?

      source = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name.to_s == "to" &&
           node.receiver.is_a?(Prism::CallNode) && node.receiver.name.to_s == "expect" &&
           node.arguments&.arguments&.first.is_a?(Prism::CallNode)
          matcher = node.arguments.arguments.first
          if matcher.name.to_s == "start_with" && matcher.arguments&.arguments&.first.is_a?(Prism::StringNode)
            source << matcher.arguments.arguments.first.unescaped
          elsif matcher.name.to_s == "be_empty"
            source << "empty"
          end
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal ["al", "empty", "zz"], source

      independent = "alpha"
      assert_equal true, independent.start_with?("al")
      refute independent.start_with?("zz")
      assert_equal true, [].empty?

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      prefix_row = rows.find { |row| row["expected_value"] == "al" }
      empty_row = rows.find { |row| row.dig("matcher", "name") == "be_empty" }
      missing_row = rows.find { |row| row["expected_value"] == "zz" }
      assert_equal independent, prefix_row["observed_value"]
      assert_equal "passed", prefix_row["execution_status"]
      assert_equal [], empty_row["observed_value"]
      assert_equal "passed", empty_row["execution_status"]
      assert_equal "zz", missing_row["expected_value"]
      assert_equal independent, missing_row["observed_value"]
      assert_equal "failed", missing_row["execution_status"]
      refute_equal "passed", missing_row["execution_status"]
    end
  end

  def test_independent_prism_and_cruby_match_check_match_extracted_rows
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "match_faithfulness_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "match faithfulness" do
          it "records a matching pattern" do
            expect("ok").to match(/ok/)
          end

          it "rejects a missing pattern without rewriting the expected value" do
            expect("ok").to match(/zz/)
          end
        end
      RUBY
      parsed = Prism.parse(File.read(spec))
      raise parsed.errors.map(&:message).join("; ") unless parsed.errors.empty?

      source = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name.to_s == "to" &&
           node.receiver.is_a?(Prism::CallNode) && node.receiver.name.to_s == "expect" &&
           node.arguments&.arguments&.first.is_a?(Prism::CallNode) &&
           node.arguments.arguments.first.name.to_s == "match"
          pattern = node.arguments.arguments.first.arguments&.arguments&.first
          source << pattern.location.slice if pattern.is_a?(Prism::RegularExpressionNode)
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal ["/ok/", "/zz/"], source

      independent = "ok"
      assert_equal true, independent.match?(/ok/)
      refute independent.match?(/zz/)

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      matched = rows.find { |row| row["expected_value"] == "/ok/" }
      missing = rows.find { |row| row["expected_value"] == "/zz/" }
      assert_equal independent, matched["observed_value"]
      assert_equal "passed", matched["execution_status"]
      assert_equal "/zz/", missing["expected_value"]
      assert_equal independent, missing["observed_value"]
      assert_equal "failed", missing["execution_status"]
      refute_equal "passed", missing["execution_status"]
    end
  end

  def test_independent_prism_and_cruby_contain_exactly_match_extracted_rows
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "contain_exactly_faithfulness_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "contain_exactly faithfulness" do
          it "records a permutation of the expected members" do
            expect([2, 1]).to contain_exactly(1, 2)
          end

          it "rejects an extra member without rewriting the expected members" do
            expect([1, 2, 3]).to contain_exactly(1, 2)
          end
        end
      RUBY
      parsed = Prism.parse(File.read(spec))
      raise parsed.errors.map(&:message).join("; ") unless parsed.errors.empty?

      source = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name.to_s == "to" &&
           node.receiver.is_a?(Prism::CallNode) && node.receiver.name.to_s == "expect" &&
           node.arguments&.arguments&.first.is_a?(Prism::CallNode) &&
           node.arguments.arguments.first.name.to_s == "contain_exactly"
          args = Array(node.arguments.arguments.first.arguments&.arguments)
          source << args.map { |arg| arg.value if arg.is_a?(Prism::IntegerNode) }
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [[1, 2], [1, 2]], source

      independent_ok = [2, 1]
      independent_extra = [1, 2, 3]
      assert_equal true, independent_ok.tally == [1, 2].tally
      refute independent_extra.tally == [1, 2].tally
      refute_equal [1, 2], independent_ok

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "CollectionDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      work1_perm = work1.find { |row| row.dig("operation", "raw") == "[2, 1]" }
      work1_extra = work1.find { |row| row.dig("operation", "raw") == "[1, 2, 3]" }
      refute_nil work1_perm
      assert_equal "extracted", work1_perm["extraction_status"]
      assert_equal [1, 2], work1_perm["expected_value"]
      assert_equal independent_ok, work1_perm["observed_value"]
      assert_equal "passed", work1_perm["execution_status"]
      refute_nil work1_extra
      assert_equal [1, 2], work1_extra["expected_value"]
      assert_equal "failed", work1_extra["execution_status"]
      refute_equal "passed", work1_extra["execution_status"]
      perm = rows.find { |row| row.dig("operation", "raw") == "[2, 1]" }
      extra = rows.find { |row| row.dig("operation", "raw") == "[1, 2, 3]" }
      assert_equal [1, 2], perm["expected_value"]
      assert_equal independent_ok, perm["observed_value"]
      assert_equal "passed", perm["execution_status"]
      assert_equal [1, 2], extra["expected_value"]
      assert_equal independent_extra, extra["observed_value"]
      assert_equal "failed", extra["execution_status"]
      refute_equal "passed", extra["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_multi_include_match_extracted_rows
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "include_faithfulness_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "include faithfulness" do
          it "records every literal member" do
            expect([1, 2, 4]).to include(2, 4)
          end

          it "rejects a missing second member without rewriting the expected members" do
            expect([1, 2, 4]).to include(2, 9)
          end
        end
      RUBY
      parsed = Prism.parse(File.read(spec))
      raise parsed.errors.map(&:message).join("; ") unless parsed.errors.empty?

      source = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name.to_s == "to" &&
           node.receiver.is_a?(Prism::CallNode) && node.receiver.name.to_s == "expect" &&
           node.arguments&.arguments&.first.is_a?(Prism::CallNode) &&
           node.arguments.arguments.first.name.to_s == "include"
          args = Array(node.arguments.arguments.first.arguments&.arguments)
          source << args.map { |arg| arg.value if arg.is_a?(Prism::IntegerNode) }
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [[2, 4], [2, 9]], source

      independent = [1, 2, 4]
      assert_equal true, [2, 4].all? { |member| independent.include?(member) }
      refute [2, 9].all? { |member| independent.include?(member) }

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      both = rows.find { |row| row["expected_members"] == [2, 4] }
      missing = rows.find { |row| row["expected_members"] == [2, 9] }
      refute_nil both
      assert_equal independent, both["observed_value"]
      assert_equal "passed", both["execution_status"]
      assert_equal [2, 9], missing["expected_members"]
      refute_equal [2], missing["expected_members"]
      assert_equal independent, missing["observed_value"]
      assert_equal "failed", missing["execution_status"]
      refute_equal "passed", missing["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_hash_include_keep_symbol_and_string_keys
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "hash_include_faithfulness_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "hash include faithfulness" do
          it "records symbol keys" do
            expect({ a: 1, b: 2 }).to include(:a, :b)
          end

          it "rejects a string key without rewriting it as a symbol" do
            expect({ a: 1, b: 2 }).to include("a")
          end
        end
      RUBY
      parsed = Prism.parse(File.read(spec))
      raise parsed.errors.map(&:message).join("; ") unless parsed.errors.empty?

      source = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name.to_s == "to" &&
           node.receiver.is_a?(Prism::CallNode) && node.receiver.name.to_s == "expect" &&
           node.arguments&.arguments&.first.is_a?(Prism::CallNode) &&
           node.arguments.arguments.first.name.to_s == "include"
          args = Array(node.arguments.arguments.first.arguments&.arguments)
          source << args.map do |arg|
            if arg.is_a?(Prism::SymbolNode)
              [:symbol, arg.unescaped]
            elsif arg.is_a?(Prism::StringNode)
              [:string, arg.unescaped]
            end
          end
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [[[:symbol, "a"], [:symbol, "b"]], [[:string, "a"]]], source

      independent = { a: 1, b: 2 }
      assert_equal true, independent.include?(:a) && independent.include?(:b)
      refute independent.include?("a")

      tagged = ->(name) { { "type" => "symbol", "name" => name } }
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      both = rows.find { |row| row["expected_members"] == [tagged.call("a"), tagged.call("b")] }
      mistyped = rows.find { |row| row["expected_members"] == ["a"] }
      refute_nil both
      assert_equal "passed", both["execution_status"]
      refute_nil both["observed_value"]
      refute both["observation_differs_from_expectation"]
      assert_equal ["a"], mistyped["expected_members"]
      refute_equal [tagged.call("a")], mistyped["expected_members"]
      assert_equal "failed", mistyped["execution_status"]
      refute_equal "passed", mistyped["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_array_include_keep_symbol_and_string_members
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "array_symbol_include_faithfulness_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "array symbol include faithfulness" do
          it "records a symbol member" do
            expect([:ok, :ng]).to include(:ok)
          end

          it "rejects a string member without rewriting it as a symbol" do
            expect([:ok, :ng]).to include("ok")
          end
        end
      RUBY
      parsed = Prism.parse(File.read(spec))
      raise parsed.errors.map(&:message).join("; ") unless parsed.errors.empty?

      source = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name.to_s == "to" &&
           node.receiver.is_a?(Prism::CallNode) && node.receiver.name.to_s == "expect" &&
           node.arguments&.arguments&.first.is_a?(Prism::CallNode) &&
           node.arguments.arguments.first.name.to_s == "include"
          args = Array(node.arguments.arguments.first.arguments&.arguments)
          source << args.map do |arg|
            if arg.is_a?(Prism::SymbolNode)
              [:symbol, arg.unescaped]
            elsif arg.is_a?(Prism::StringNode)
              [:string, arg.unescaped]
            end
          end
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [[[:symbol, "ok"]], [[:string, "ok"]]], source

      independent = [:ok, :ng]
      assert_equal true, independent.include?(:ok)
      refute independent.include?("ok")

      tagged = ->(name) { { "type" => "symbol", "name" => name } }
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      present = rows.find { |row| row["expected_members"] == [tagged.call("ok")] }
      mistyped = rows.find { |row| row["expected_members"] == ["ok"] }
      refute_nil present
      assert_equal [tagged.call("ok"), tagged.call("ng")], present["observed_value"]
      refute_equal %w[ok ng], present["observed_value"]
      assert_equal "passed", present["execution_status"]
      refute present["observation_differs_from_expectation"]
      assert_equal ["ok"], mistyped["expected_members"]
      refute_equal [tagged.call("ok")], mistyped["expected_members"]
      assert_equal "failed", mistyped["execution_status"]
      refute_equal "passed", mistyped["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_eq_keep_symbol_and_string_literals
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "eq_symbol_faithfulness_spec.rb")
      File.write(spec, <<~RUBY)
        RSpec.describe "eq symbol faithfulness" do
          it "records a symbol literal" do
            expect(:ok).to eq(:ok)
          end

          it "rejects a string without rewriting it as a symbol" do
            expect(:ok).to eq("ok")
          end
        end
      RUBY
      parsed = Prism.parse(File.read(spec))
      raise parsed.errors.map(&:message).join("; ") unless parsed.errors.empty?

      source = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name.to_s == "to" &&
           node.receiver.is_a?(Prism::CallNode) && node.receiver.name.to_s == "expect" &&
           node.arguments&.arguments&.first.is_a?(Prism::CallNode) &&
           node.arguments.arguments.first.name.to_s == "eq"
          arg = node.arguments.arguments.first.arguments&.arguments&.first
          source << if arg.is_a?(Prism::SymbolNode)
                      [:symbol, arg.unescaped]
                    elsif arg.is_a?(Prism::StringNode)
                      [:string, arg.unescaped]
                    end
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [[:symbol, "ok"], [:string, "ok"]], source

      assert_equal true, :ok == :ok
      refute :ok == "ok"

      tagged = { "type" => "symbol", "name" => "ok" }
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      symbol_eq = rows.find { |row| row["expected_value"] == tagged }
      mistyped = rows.find { |row| row["expected_value"] == "ok" }
      refute_nil symbol_eq
      assert_equal tagged, symbol_eq["observed_value"]
      refute_equal "ok", symbol_eq["observed_value"]
      assert_equal "passed", symbol_eq["execution_status"]
      refute symbol_eq["observation_differs_from_expectation"]
      assert_equal "ok", mistyped["expected_value"]
      refute_equal tagged, mistyped["expected_value"]
      assert_equal "failed", mistyped["execution_status"]
      refute_equal "passed", mistyped["execution_status"]
    end
  end

  def test_independent_prism_and_runtime_keep_table_driven_symbol_samples
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "table_symbol_spec.rb")
      source = <<~'RUBY'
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
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      literals = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        literals << [:symbol, node.unescaped] if node.is_a?(Prism::SymbolNode)
        literals << [:string, node.unescaped] if node.is_a?(Prism::StringNode) && %w[ok].include?(node.unescaped)
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_includes literals, [:symbol, "ok"]
      assert_includes literals, [:string, "ok"]
      refute_equal :ok, "ok"

      tagged = { "type" => "symbol", "name" => "ok" }
      row = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "Status", target_method: "kind", repo_root: ROOT
      ).fetch("expectations").first
      samples = Array(row["runtime_evidence"]).map { |event| event["sample"] }
      refute_includes samples, nil
      assert_equal({ "args" => [tagged], "expected" => tagged }, samples[0])
      refute_equal "ok", samples[0]["expected"]
      assert_equal({ "args" => ["ok"], "expected" => "ok" }, samples[1])
      refute_equal tagged, samples[1]["expected"]
    end
  end

  def test_independent_unless_observation_keeps_symbol_literals_and_symbol_arguments
    Dir.mktmpdir do |dir|
      tagged = { "type" => "symbol", "name" => "ok" }
      klass = Class.new { def self.kind(value) = value }
      assert_equal :ok, klass.kind(:ok)
      refute_equal "ok", klass.kind(:ok)
      assert_equal true, :ok == :ok
      refute :ok == "ok"

      path = File.join(dir, "unless_symbol_call_test.rb")
      File.write(path, <<~'RUBY')
        class Status
          def self.kind(value) = value
        end
        unless Status.kind(:ok) == :ok
          raise "symbol call should match"
        end
        unless Status.kind(:ok) == "ok"
          raise "string should not match symbol return"
        end
      RUBY
      rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
                   .fetch("expectations").select { |row| row.dig("matcher", "name") == "unless_equal" }
      matching = rows.find { |row| row["expected_value"] == tagged }
      mistyped = rows.find { |row| row["expected_value"] == "ok" }
      refute_nil matching
      assert_equal tagged, matching["observed_value"]
      refute_equal "ok", matching["observed_value"]
      assert_equal "passed", matching["execution_status"]
      refute matching["observation_differs_from_expectation"]
      refute_nil mistyped
      assert_equal "ok", mistyped["expected_value"]
      refute_equal "ok", mistyped["observed_value"]
      assert_equal "failed", mistyped["execution_status"]
      refute_equal "passed", mistyped["execution_status"]

      literal = File.join(dir, "unless_symbol_literal_test.rb")
      File.write(literal, <<~'RUBY')
        unless :ok == :ok
          raise "symbol equality"
        end
        unless :ok == "ok"
          raise "symbol should not equal string"
        end
      RUBY
      lit_rows = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: literal, repo_root: ROOT)
                      .fetch("expectations").select { |row| row.dig("matcher", "name") == "unless_equal" }
      lit_ok = lit_rows.find { |row| row["expected_value"] == tagged }
      lit_bad = lit_rows.find { |row| row["expected_value"] == "ok" }
      refute_nil lit_ok
      assert_equal tagged, lit_ok["observed_value"]
      refute_equal "ok", lit_ok["observed_value"]
      assert_equal "passed", lit_ok["execution_status"]
      refute_nil lit_bad
      refute_equal "ok", lit_bad["observed_value"]
      assert_equal "failed", lit_bad["execution_status"]
      refute_equal "passed", lit_bad["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_hash_include_pairs_keep_keys_and_values
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "hash_include_pair_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "hash include pair faithfulness" do
          it "records a matching pair" do
            expect({ a: 1, b: 2 }).to include(a: 1)
          end

          it "rejects a wrong value" do
            expect({ a: 1, b: 2 }).to include(a: 2)
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      pairs = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name.to_s == "include"
          Array(node.arguments&.arguments).each do |arg|
            next unless arg.is_a?(Prism::KeywordHashNode) || arg.is_a?(Prism::HashNode)

            arg.elements.each do |element|
              next unless element.is_a?(Prism::AssocNode)

              key = if element.key.is_a?(Prism::SymbolNode)
                      [:symbol, element.key.unescaped]
                    elsif element.key.is_a?(Prism::StringNode)
                      [:string, element.key.unescaped]
                    end
              value = element.value.value if element.value.is_a?(Prism::IntegerNode)
              pairs << [key, value]
            end
          end
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [[[:symbol, "a"], 1], [[:symbol, "a"], 2]], pairs

      independent = { a: 1, b: 2 }
      assert_equal 1, independent[:a]
      refute_equal 2, independent[:a]

      tagged = { "type" => "symbol", "name" => "a" }
      pair = { "type" => "hash", "entries" => [{ "key" => tagged, "value" => 1 }] }
      wrong = { "type" => "hash", "entries" => [{ "key" => tagged, "value" => 2 }] }
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      matching = rows.find { |row| row["expected_members"] == [pair] }
      mistyped = rows.find { |row| row["expected_members"] == [wrong] }
      refute_nil matching
      assert_equal "passed", matching["execution_status"]
      refute matching["observation_differs_from_expectation"]
      refute_nil mistyped
      assert_equal [wrong], mistyped["expected_members"]
      refute_equal [pair], mistyped["expected_members"]
      assert_equal "failed", mistyped["execution_status"]
      refute_equal "passed", mistyped["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_have_attributes_keep_named_fields
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "have_attributes_faithfulness_spec.rb")
      source = <<~'RUBY'
        Point = Struct.new(:n, :label)
        RSpec.describe "have_attributes faithfulness" do
          it "records a matching attribute" do
            expect(Point.new(1, "ok")).to have_attributes(n: 1)
          end

          it "rejects a wrong attribute without rewriting the expected value" do
            expect(Point.new(1, "ok")).to have_attributes(n: 2)
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      pairs = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name.to_s == "have_attributes"
          Array(node.arguments&.arguments).each do |arg|
            next unless arg.is_a?(Prism::KeywordHashNode) || arg.is_a?(Prism::HashNode)

            arg.elements.each do |element|
              next unless element.is_a?(Prism::AssocNode)

              key = element.key.unescaped if element.key.is_a?(Prism::SymbolNode)
              value = element.value.value if element.value.is_a?(Prism::IntegerNode)
              pairs << [key, value]
            end
          end
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["n", 1], ["n", 2]], pairs

      independent = Struct.new(:n, :label).new(1, "ok")
      assert_equal 1, independent.n
      refute_equal 2, independent.n

      tagged = { "type" => "symbol", "name" => "n" }
      pair = { "type" => "hash", "entries" => [{ "key" => tagged, "value" => 1 }] }
      wrong = { "type" => "hash", "entries" => [{ "key" => tagged, "value" => 2 }] }
      observed = {
        "type" => "hash",
        "entries" => [
          { "key" => tagged, "value" => 1 },
          { "key" => { "type" => "symbol", "name" => "label" }, "value" => "ok" }
        ]
      }
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "Point", target_method: "new", repo_root: ROOT
      ).fetch("expectations")
      matching = rows.find { |row| row["expected_value"] == pair }
      mistyped = rows.find { |row| row["expected_value"] == wrong }
      work1_ok = work1.find { |row| row["expected_value"] == pair }
      work1_bad = work1.find { |row| row["expected_value"] == wrong }
      refute_nil matching
      assert_equal observed, matching["observed_value"]
      assert_equal "passed", matching["execution_status"]
      refute_nil mistyped
      assert_equal wrong, mistyped["expected_value"]
      refute_equal pair, mistyped["expected_value"]
      assert_equal "failed", mistyped["execution_status"]
      refute_equal "passed", mistyped["execution_status"]
      refute_nil work1_ok
      assert_equal "extracted", work1_ok["extraction_status"]
      assert_equal observed, work1_ok["observed_value"]
      assert_equal "passed", work1_ok["execution_status"]
      refute_nil work1_bad
      assert_equal "failed", work1_bad["execution_status"]
      refute_equal "passed", work1_bad["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_be_within_keep_delta_and_center
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "within_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "within faithfulness" do
          it "records a value inside the delta" do
            expect(11).to be_within(1).of(10)
          end

          it "rejects a value outside the delta without rewriting the center" do
            expect(12).to be_within(1).of(10)
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      centers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name.to_s == "of" &&
           node.receiver.is_a?(Prism::CallNode) && node.receiver.name.to_s == "be_within"
          delta = node.receiver.arguments.arguments.first.value
          center = node.arguments.arguments.first.value
          centers << [delta, center]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [[1, 10], [1, 10]], centers
      assert_equal true, (11 - 10).abs <= 1
      refute_equal true, (12 - 10).abs <= 1

      expected = { "delta" => 1, "expected" => 10 }
      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "WithinDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      inside = rows.find { |row| row["observed_value"] == 11 }
      outside = rows.find { |row| row["observed_value"] == 12 }
      work1_ok = work1.find { |row| row["observed_value"] == 11 }
      work1_bad = work1.find { |row| row["observed_value"] == 12 }
      refute_nil inside
      assert_equal "be_within", inside.dig("matcher", "name")
      assert_equal expected, inside["expected_value"]
      assert_equal "passed", inside["execution_status"]
      refute_nil outside
      assert_equal expected, outside["expected_value"]
      refute_equal 10, outside["expected_value"]
      assert_equal "failed", outside["execution_status"]
      refute_equal "passed", outside["execution_status"]
      refute_nil work1_ok
      assert_equal "extracted", work1_ok["extraction_status"]
      assert_equal expected, work1_ok["expected_value"]
      assert_equal "passed", work1_ok["execution_status"]
      refute_nil work1_bad
      assert_equal "failed", work1_bad["execution_status"]
      refute_equal "passed", work1_bad["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_truthiness_change_and_raise_error
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "block_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "block faithfulness" do
          it "records a truthy integer" do
            expect(1).to be_truthy
          end

          it "rejects false as truthy" do
            expect(false).to be_truthy
          end

          it "records a matching change by" do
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

          it "records a matching raise" do
            expect { raise RuntimeError, "x" }.to raise_error(RuntimeError)
          end

          it "rejects a missing raise" do
            expect { 1 }.to raise_error(RuntimeError)
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      names = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        names << node.name.to_s if node.is_a?(Prism::CallNode) && %w[be_truthy change raise_error by from to].include?(node.name.to_s)
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_includes names, "be_truthy"
      assert_includes names, "change"
      assert_includes names, "raise_error"
      assert_equal true, !!1
      refute_equal true, !!false

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "BlockDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      truthy = rows.find { |row| row.dig("matcher", "name") == "be_truthy" && row["observed_value"] == 1 }
      truthy_bad = rows.find { |row| row.dig("matcher", "name") == "be_truthy" && row["observed_value"] == false }
      change_ok = rows.find { |row| row.dig("matcher", "name") == "change" && row.dig("matcher", "modifier") == "by" && row["execution_status"] == "passed" }
      from_to = rows.find { |row| row.dig("matcher", "modifier") == "from_to" }
      raise_ok = rows.find { |row| row.dig("matcher", "name") == "raise_error" && row["execution_status"] == "passed" }
      raise_bad = rows.find { |row| row.dig("matcher", "name") == "raise_error" && row["execution_status"] == "failed" }
      work1_truthy = work1.find { |row| row.dig("matcher", "name") == "be_truthy" && row["observed_value"] == 1 }
      work1_change = work1.find { |row| row.dig("matcher", "name") == "change" && row.dig("matcher", "modifier") == "by" && row["execution_status"] == "passed" }
      work1_from_to = work1.find { |row| row.dig("matcher", "modifier") == "from_to" }
      work1_raise = work1.find { |row| row.dig("matcher", "name") == "raise_error" && row["execution_status"] == "passed" }

      refute_nil truthy
      assert_equal true, truthy["expected_value"]
      refute_equal true, truthy["observed_value"]
      assert_equal "passed", truthy["execution_status"]
      refute_nil truthy_bad
      assert_equal "failed", truthy_bad["execution_status"]
      refute_nil change_ok
      assert_equal 1, change_ok["expected_value"]
      assert_equal "passed", change_ok["execution_status"]
      refute_nil from_to
      assert_equal({ "from" => 0, "to" => 1 }, from_to["expected_value"])
      assert_equal "passed", from_to["execution_status"]
      refute_nil raise_ok
      assert_equal "RuntimeError", raise_ok["expected_value"]
      assert_equal "passed", raise_ok["execution_status"]
      refute_nil raise_bad
      assert_equal "failed", raise_bad["execution_status"]
      refute_equal "passed", raise_bad["execution_status"]

      refute_nil work1_truthy
      assert_equal "extracted", work1_truthy["extraction_status"]
      assert_equal "passed", work1_truthy["execution_status"]
      refute_nil work1_change
      assert_equal "extracted", work1_change["extraction_status"]
      refute_nil work1_from_to
      assert_equal "extracted", work1_from_to["extraction_status"]
      refute_nil work1_raise
      assert_equal "extracted", work1_raise["extraction_status"]
    end
  end

  def test_independent_prism_and_rspec_compound_and_or_keep_both_sides
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "compound_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "compound faithfulness" do
          it "records both and sides" do
            expect(1).to eq(1).and eq(1)
          end

          it "rejects a failing and side without rewriting either expected value" do
            expect(1).to eq(1).and eq(2)
          end

          it "records an or whose second side holds" do
            expect(1).to eq(2).or eq(1)
          end

          it "rejects an or whose sides both fail" do
            expect(1).to eq(2).or eq(3)
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      compounds = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && %w[and or].include?(node.name.to_s) &&
           node.receiver.is_a?(Prism::CallNode) && node.receiver.name.to_s == "eq"
          left = node.receiver.arguments.arguments.first.value
          right = node.arguments.arguments.first.arguments.arguments.first.value
          compounds << [node.name.to_s, left, right]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["and", 1, 1], ["and", 1, 2], ["or", 2, 1], ["or", 2, 3]], compounds
      assert_equal true, 1 == 1 && 1 == 1
      refute_equal true, 1 == 1 && 1 == 2
      assert_equal true, 1 == 2 || 1 == 1
      refute_equal true, 1 == 2 || 1 == 3

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "CompoundDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      and_ok = rows.find { |row| row.dig("matcher", "name") == "and" && row["execution_status"] == "passed" }
      and_bad = rows.find { |row| row.dig("matcher", "name") == "and" && row["execution_status"] == "failed" }
      or_ok = rows.find { |row| row.dig("matcher", "name") == "or" && row["execution_status"] == "passed" }
      or_bad = rows.find { |row| row.dig("matcher", "name") == "or" && row["execution_status"] == "failed" }
      work1_and = work1.find { |row| row.dig("matcher", "name") == "and" && row["execution_status"] == "passed" }
      work1_or_bad = work1.find { |row| row.dig("matcher", "name") == "or" && row["execution_status"] == "failed" }

      refute_nil and_ok
      assert_equal 1, and_ok.dig("expected_value", "left", "expected")
      assert_equal 1, and_ok.dig("expected_value", "right", "expected")
      assert_equal "passed", and_ok["execution_status"]
      refute_nil and_bad
      assert_equal 2, and_bad.dig("expected_value", "right", "expected")
      refute_equal 1, and_bad.dig("expected_value", "right", "expected")
      assert_equal "failed", and_bad["execution_status"]
      refute_nil or_ok
      assert_equal 2, or_ok.dig("expected_value", "left", "expected")
      assert_equal 1, or_ok.dig("expected_value", "right", "expected")
      assert_equal "passed", or_ok["execution_status"]
      refute_nil or_bad
      assert_equal "failed", or_bad["execution_status"]
      refute_equal "passed", or_bad["execution_status"]
      refute_nil work1_and
      assert_equal "extracted", work1_and["extraction_status"]
      refute_nil work1_or_bad
      assert_equal "extracted", work1_or_bad["extraction_status"]
      assert_equal "failed", work1_or_bad["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_predicate_and_all_keep_integer_parity
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "predicate_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "predicate faithfulness" do
          it "records an odd integer" do
            expect(3).to be_odd
          end

          it "rejects an even integer as odd without rewriting the matcher" do
            expect(2).to be_odd
          end

          it "records all odd members" do
            expect([1, 3]).to all(be_odd)
          end

          it "rejects all when one member is even" do
            expect([1, 2]).to all(be_odd)
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && %w[be_odd all].include?(node.name.to_s)
          inner = if node.name == :all
                    node.arguments.arguments.first.name.to_s
                  end
          matchers << [node.name.to_s, inner]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["be_odd", nil], ["be_odd", nil], ["all", "be_odd"], ["be_odd", nil], ["all", "be_odd"], ["be_odd", nil]], matchers
      assert_equal true, 3.odd?
      refute_equal true, 2.odd?
      assert_equal true, [1, 3].all?(&:odd?)
      refute_equal true, [1, 2].all?(&:odd?)

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "PredicateDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      odd_ok = rows.find { |row| row.dig("matcher", "name") == "be_odd" && row["execution_status"] == "passed" }
      odd_bad = rows.find { |row| row.dig("matcher", "name") == "be_odd" && row["execution_status"] == "failed" }
      all_ok = rows.find { |row| row.dig("matcher", "name") == "all" && row["execution_status"] == "passed" }
      all_bad = rows.find { |row| row.dig("matcher", "name") == "all" && row["execution_status"] == "failed" }
      work1_odd = work1.find { |row| row.dig("matcher", "name") == "be_odd" && row["execution_status"] == "passed" }
      work1_all_bad = work1.find { |row| row.dig("matcher", "name") == "all" && row["execution_status"] == "failed" }

      refute_nil odd_ok
      assert_equal "extracted", odd_ok["extraction_status"]
      assert_equal 3, odd_ok["observed_value"]
      refute_nil odd_bad
      assert_equal 2, odd_bad["observed_value"]
      refute_equal 3, odd_bad["observed_value"]
      assert_equal "failed", odd_bad["execution_status"]
      refute_nil all_ok
      assert_equal "be_odd", all_ok.dig("expected_value", "name")
      assert_equal [1, 3], all_ok["observed_value"]
      refute_nil all_bad
      assert_equal [1, 2], all_bad["observed_value"]
      assert_equal "failed", all_bad["execution_status"]
      refute_equal "passed", all_bad["execution_status"]
      refute_nil work1_odd
      assert_equal "extracted", work1_odd["extraction_status"]
      refute_nil work1_all_bad
      assert_equal "extracted", work1_all_bad["extraction_status"]
      assert_equal "failed", work1_all_bad["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_between_respond_to_and_cover_keep_bounds
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "between_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "between faithfulness" do
          it "records an inclusive integer bound" do
            expect(2).to be_between(1, 3)
          end

          it "rejects an integer outside the bound without rewriting the limits" do
            expect(4).to be_between(1, 3)
          end

          it "records a supported method name" do
            expect("x").to respond_to(:upcase)
          end

          it "rejects a missing method name" do
            expect("x").to respond_to(:not_a_method)
          end

          it "records a covered integer" do
            expect(1..3).to cover(2)
          end

          it "rejects an uncovered integer" do
            expect(1..3).to cover(4)
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && %w[be_between respond_to cover].include?(node.name.to_s)
          args = Array(node.arguments&.arguments).map do |arg|
            if arg.is_a?(Prism::IntegerNode)
              arg.value
            elsif arg.is_a?(Prism::SymbolNode)
              arg.unescaped
            end
          end
          matchers << [node.name.to_s, args]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["be_between", [1, 3]], ["be_between", [1, 3]], ["respond_to", ["upcase"]], ["respond_to", ["not_a_method"]], ["cover", [2]], ["cover", [4]]], matchers
      assert_equal true, 1 <= 2 && 2 <= 3
      refute_equal true, 1 <= 4 && 4 <= 3
      assert_equal true, "x".respond_to?(:upcase)
      refute_equal true, "x".respond_to?(:not_a_method)
      assert_equal true, (1..3).cover?(2)
      refute_equal true, (1..3).cover?(4)

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "BetweenDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      between_ok = rows.find { |row| row.dig("matcher", "name") == "be_between" && row["execution_status"] == "passed" }
      between_bad = rows.find { |row| row.dig("matcher", "name") == "be_between" && row["execution_status"] == "failed" }
      respond_ok = rows.find { |row| row.dig("matcher", "name") == "respond_to" && row["execution_status"] == "passed" }
      respond_bad = rows.find { |row| row.dig("matcher", "name") == "respond_to" && row["execution_status"] == "failed" }
      cover_ok = rows.find { |row| row.dig("matcher", "name") == "cover" && row["execution_status"] == "passed" }
      cover_bad = rows.find { |row| row.dig("matcher", "name") == "cover" && row["execution_status"] == "failed" }
      work1_between = work1.find { |row| row.dig("matcher", "name") == "be_between" && row["execution_status"] == "passed" }
      work1_cover_bad = work1.find { |row| row.dig("matcher", "name") == "cover" && row["execution_status"] == "failed" }

      refute_nil between_ok
      assert_equal "extracted", between_ok["extraction_status"]
      assert_equal 1, between_ok.dig("expected_value", "min")
      assert_equal 3, between_ok.dig("expected_value", "max")
      refute_nil between_bad
      assert_equal 4, between_bad["observed_value"]
      refute_equal 2, between_bad["observed_value"]
      assert_equal "failed", between_bad["execution_status"]
      refute_nil respond_ok
      assert_equal({ "type" => "symbol", "name" => "upcase" }, respond_ok["expected_value"])
      refute_nil respond_bad
      assert_equal "failed", respond_bad["execution_status"]
      refute_nil cover_ok
      assert_equal 2, cover_ok["expected_value"]
      assert_equal 1, cover_ok.dig("observed_value", "begin")
      refute_nil cover_bad
      assert_equal 4, cover_bad["expected_value"]
      refute_equal 2, cover_bad["expected_value"]
      assert_equal "failed", cover_bad["execution_status"]
      refute_nil work1_between
      assert_equal "extracted", work1_between["extraction_status"]
      refute_nil work1_cover_bad
      assert_equal "extracted", work1_cover_bad["extraction_status"]
      assert_equal "failed", work1_cover_bad["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_frozen_have_key_and_comparison_keep_runtime_state
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "frozen_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "frozen faithfulness" do
          it "records a frozen string" do
            expect("x".freeze).to be_frozen
          end

          it "rejects an unfrozen string without rewriting the matcher" do
            expect("x").to be_frozen
          end

          it "records a present symbol key" do
            expect({ a: 1 }).to have_key(:a)
          end

          it "rejects a string key for a symbol key" do
            expect({ a: 1 }).to have_key("a")
          end

          it "records a greater integer" do
            expect(3).to be > 1
          end

          it "rejects a smaller integer" do
            expect(1).to be > 3
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && %w[be_frozen have_key >].include?(node.name.to_s)
          arg = node.arguments&.arguments&.first
          value = if arg.is_a?(Prism::SymbolNode)
                    arg.unescaped
                  elsif arg.is_a?(Prism::StringNode)
                    arg.unescaped
                  elsif arg.is_a?(Prism::IntegerNode)
                    arg.value
                  end
          matchers << [node.name.to_s, value]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["be_frozen", nil], ["be_frozen", nil], ["have_key", "a"], ["have_key", "a"], [">", 1], [">", 3]], matchers
      assert_equal true, "x".freeze.frozen?
      refute_equal true, "x".dup.frozen?
      assert_equal true, { a: 1 }.key?(:a)
      refute_equal true, { a: 1 }.key?("a")
      assert_equal true, 3 > 1
      refute_equal true, 1 > 3

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "FrozenDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      frozen_ok = rows.find { |row| row.dig("matcher", "name") == "be_frozen" && row["execution_status"] == "passed" }
      frozen_bad = rows.find { |row| row.dig("matcher", "name") == "be_frozen" && row["execution_status"] == "failed" }
      key_ok = rows.find { |row| row.dig("matcher", "name") == "have_key" && row["execution_status"] == "passed" }
      key_bad = rows.find { |row| row.dig("matcher", "name") == "have_key" && row["execution_status"] == "failed" }
      gt_ok = rows.find { |row| row.dig("matcher", "name") == ">" && row["execution_status"] == "passed" }
      gt_bad = rows.find { |row| row.dig("matcher", "name") == ">" && row["execution_status"] == "failed" }
      work1_frozen = work1.find { |row| row.dig("matcher", "name") == "be_frozen" && row["execution_status"] == "passed" }
      work1_gt = work1.find { |row| row.dig("matcher", "name") == ">" && row["execution_status"] == "passed" }
      work1_gt_bad = work1.find { |row| row.dig("matcher", "name") == ">" && row["execution_status"] == "failed" }

      refute_nil frozen_ok
      assert_equal "extracted", frozen_ok["extraction_status"]
      assert_equal true, frozen_ok["observed_frozen"]
      refute_nil frozen_bad
      assert_equal false, frozen_bad["observed_frozen"]
      assert_equal "failed", frozen_bad["execution_status"]
      refute_nil key_ok
      assert_equal({ "type" => "symbol", "name" => "a" }, key_ok["expected_value"])
      refute_nil key_bad
      assert_equal "a", key_bad["expected_value"]
      assert_equal "failed", key_bad["execution_status"]
      refute_nil gt_ok
      assert_equal 1, gt_ok["expected_value"]
      refute_nil gt_bad
      assert_equal 3, gt_bad["expected_value"]
      assert_equal "failed", gt_bad["execution_status"]
      refute_nil work1_frozen
      assert_equal "extracted", work1_frozen["extraction_status"]
      refute_nil work1_gt
      assert_equal "extracted", work1_gt["extraction_status"]
      refute_equal "unsupported_input", work1_gt["extraction_status"]
      refute_nil work1_gt_bad
      assert_equal "extracted", work1_gt_bad["extraction_status"]
      assert_equal "failed", work1_gt_bad["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_have_value_and_array_attributes_keep_runtime_members
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "have_value_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "have_value faithfulness" do
          it "records a present hash value" do
            expect({ a: 1 }).to have_value(1)
          end

          it "rejects a missing hash value without rewriting the expected value" do
            expect({ a: 1 }).to have_value(2)
          end

          it "records an array size attribute" do
            expect([1, 2]).to have_attributes(size: 2)
          end

          it "rejects a wrong array size attribute" do
            expect([1, 2]).to have_attributes(size: 3)
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && %w[have_value have_attributes].include?(node.name.to_s)
          arg = node.arguments&.arguments&.first
          value = if arg.is_a?(Prism::IntegerNode)
                    arg.value
                  elsif arg.is_a?(Prism::KeywordHashNode)
                    arg.elements.first.value.value
                  end
          matchers << [node.name.to_s, value]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["have_value", 1], ["have_value", 2], ["have_attributes", 2], ["have_attributes", 3]], matchers
      assert_equal true, { a: 1 }.value?(1)
      refute_equal true, { a: 1 }.value?(2)
      assert_equal 2, [1, 2].size
      refute_equal 3, [1, 2].size

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "ValueDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      value_ok = rows.find { |row| row.dig("matcher", "name") == "have_value" && row["execution_status"] == "passed" }
      value_bad = rows.find { |row| row.dig("matcher", "name") == "have_value" && row["execution_status"] == "failed" }
      attr_ok = rows.find { |row| row.dig("matcher", "name") == "have_attributes" && row["execution_status"] == "passed" }
      attr_bad = rows.find { |row| row.dig("matcher", "name") == "have_attributes" && row["execution_status"] == "failed" }
      work1_value = work1.find { |row| row.dig("matcher", "name") == "have_value" && row["execution_status"] == "passed" }
      work1_attr = work1.find { |row| row.dig("matcher", "name") == "have_attributes" && row["execution_status"] == "passed" }

      refute_nil value_ok
      assert_equal "extracted", value_ok["extraction_status"]
      assert_equal 1, value_ok["expected_value"]
      refute_nil value_bad
      assert_equal 2, value_bad["expected_value"]
      refute_equal 1, value_bad["expected_value"]
      assert_equal "failed", value_bad["execution_status"]
      refute_nil attr_ok
      assert_equal 2, attr_ok.dig("observed_attributes", "entries", 0, "value")
      assert_equal false, attr_ok["observation_differs_from_expectation"]
      refute_nil attr_bad
      assert_equal 3, attr_bad.dig("expected_value", "entries", 0, "value")
      assert_equal 2, attr_bad.dig("observed_attributes", "entries", 0, "value")
      assert_equal "failed", attr_bad["execution_status"]
      refute_nil work1_value
      assert_equal "extracted", work1_value["extraction_status"]
      refute_nil work1_attr
      assert_equal "extracted", work1_attr["extraction_status"]
      assert_equal false, work1_attr["observation_differs_from_expectation"]
    end
  end

  def test_independent_prism_and_rspec_equality_alias_instance_kind_and_exist_keep_runtime_checks
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "alias_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "alias faithfulness" do
          it "records be ==" do
            expect(1).to be == 1
          end

          it "rejects a wrong be == without rewriting the expected value" do
            expect(1).to be == 2
          end

          it "records an exact instance class" do
            expect("x").to be_an_instance_of(String)
          end

          it "rejects a wrong instance class" do
            expect("x").to be_an_instance_of(Integer)
          end

          it "records exist" do
            obj = Object.new
            def obj.exist? = true
            expect(obj).to exist
          end

          it "rejects a missing exist" do
            obj = Object.new
            def obj.exist? = false
            expect(obj).to exist
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && ["==", "be_an_instance_of", "exist"].include?(node.name.to_s)
          arg = node.arguments&.arguments&.first
          value = if arg.is_a?(Prism::IntegerNode)
                    arg.value
                  elsif arg.is_a?(Prism::ConstantReadNode)
                    arg.name.to_s
                  end
          matchers << [node.name.to_s, value]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["==", 1], ["==", 2], ["be_an_instance_of", "String"], ["be_an_instance_of", "Integer"], ["exist", nil], ["exist", nil]], matchers
      assert_equal true, 1 == 1
      refute_equal true, 1 == 2
      assert_equal true, "x".instance_of?(String)
      refute_equal true, "x".instance_of?(Integer)

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "AliasDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      eq_ok = rows.find { |row| row.dig("matcher", "name") == "==" && row["execution_status"] == "passed" }
      eq_bad = rows.find { |row| row.dig("matcher", "name") == "==" && row["execution_status"] == "failed" }
      inst_ok = rows.find { |row| row.dig("matcher", "name") == "be_an_instance_of" && row["execution_status"] == "passed" }
      inst_bad = rows.find { |row| row.dig("matcher", "name") == "be_an_instance_of" && row["execution_status"] == "failed" }
      exist_ok = rows.find { |row| row.dig("matcher", "name") == "exist" && row["execution_status"] == "passed" }
      exist_bad = rows.find { |row| row.dig("matcher", "name") == "exist" && row["execution_status"] == "failed" }
      work1_eq = work1.find { |row| row.dig("matcher", "name") == "==" && row["execution_status"] == "passed" }
      work1_inst_bad = work1.find { |row| row.dig("matcher", "name") == "be_an_instance_of" && row["execution_status"] == "failed" }

      refute_nil eq_ok
      assert_equal "extracted", eq_ok["extraction_status"]
      assert_equal 1, eq_ok["expected_value"]
      refute_nil eq_bad
      assert_equal 2, eq_bad["expected_value"]
      refute_equal 1, eq_bad["expected_value"]
      assert_equal "failed", eq_bad["execution_status"]
      refute_nil inst_ok
      assert_equal "String", inst_ok["expected_value"]
      refute_nil inst_bad
      assert_equal "Integer", inst_bad["expected_value"]
      assert_equal "failed", inst_bad["execution_status"]
      refute_nil exist_ok
      assert_equal true, exist_ok["observed_exist"]
      refute_nil exist_bad
      assert_equal false, exist_bad["observed_exist"]
      assert_equal "failed", exist_bad["execution_status"]
      refute_nil work1_eq
      assert_equal "extracted", work1_eq["extraction_status"]
      refute_nil work1_inst_bad
      assert_equal "extracted", work1_inst_bad["extraction_status"]
      assert_equal "failed", work1_inst_bad["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_percent_within_keep_runtime_checks
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "percent_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "percent faithfulness" do
          it "records a value inside the percent delta" do
            expect(10.0).to be_within(10).percent_of(10)
          end

          it "rejects a value outside the percent delta without rewriting the expected center" do
            expect(20.0).to be_within(10).percent_of(10)
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name == :percent_of
          arg = node.arguments&.arguments&.first
          matchers << ["percent_of", arg.is_a?(Prism::IntegerNode) ? arg.value : nil]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["percent_of", 10], ["percent_of", 10]], matchers
      assert_equal true, (10.0 - 10).abs <= (10 * 10 / 100.0).abs
      refute_equal true, (20.0 - 10).abs <= (10 * 10 / 100.0).abs

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "PercentDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      ok = rows.find { |row| row.dig("matcher", "modifier") == "percent_of" && row["execution_status"] == "passed" }
      bad = rows.find { |row| row.dig("matcher", "modifier") == "percent_of" && row["execution_status"] == "failed" }
      work1_ok = work1.find { |row| row.dig("matcher", "modifier") == "percent_of" && row["execution_status"] == "passed" }
      work1_bad = work1.find { |row| row.dig("matcher", "modifier") == "percent_of" && row["execution_status"] == "failed" }

      refute_nil ok
      assert_equal "extracted", ok["extraction_status"]
      assert_equal 10, ok.dig("expected_value", "expected")
      refute_nil bad
      assert_equal 10, bad.dig("expected_value", "expected")
      refute_equal 20, bad.dig("expected_value", "expected")
      assert_equal "failed", bad["execution_status"]
      refute_nil work1_ok
      assert_equal "extracted", work1_ok["extraction_status"]
      refute_nil work1_bad
      assert_equal "extracted", work1_bad["extraction_status"]
      assert_equal "failed", work1_bad["execution_status"]
    end
  end

  def test_independent_prism_and_rspec_throw_symbol_keep_runtime_checks
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "throw_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "throw faithfulness" do
          it "records the expected thrown symbol" do
            expect { throw :done }.to throw_symbol(:done)
          end

          it "rejects a different thrown symbol without rewriting the expected symbol" do
            expect { throw :other }.to throw_symbol(:done)
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name == :throw_symbol
          arg = node.arguments&.arguments&.first
          matchers << ["throw_symbol", arg.is_a?(Prism::SymbolNode) ? arg.unescaped : nil]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["throw_symbol", "done"], ["throw_symbol", "done"]], matchers
      assert_equal :payload, catch(:done) { throw :done, :payload }
      refute_equal :done, :other

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "ThrowDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      tagged = ->(name) { { "type" => "symbol", "name" => name } }
      ok = rows.find { |row| row.dig("matcher", "name") == "throw_symbol" && row["execution_status"] == "passed" }
      bad = rows.find { |row| row.dig("matcher", "name") == "throw_symbol" && row["execution_status"] == "failed" }
      work1_ok = work1.find { |row| row.dig("matcher", "name") == "throw_symbol" && row["execution_status"] == "passed" }

      refute_nil ok
      assert_equal "extracted", ok["extraction_status"]
      assert_equal tagged.call("done"), ok["expected_value"]
      assert_equal tagged.call("done"), ok["observed_thrown"]
      refute_nil bad
      assert_equal tagged.call("done"), bad["expected_value"]
      refute_equal tagged.call("other"), bad["expected_value"]
      assert_equal tagged.call("other"), bad["observed_thrown"]
      assert_equal "failed", bad["execution_status"]
      refute_nil work1_ok
      assert_equal "extracted", work1_ok["extraction_status"]
      assert_equal tagged.call("done"), work1_ok["observed_thrown"]
    end
  end

  def test_independent_prism_and_rspec_yield_and_stdout_keep_runtime_checks
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "yield_faithfulness_spec.rb")
      source = <<~'RUBY'
        def yields; yield; end
        def no_yield; nil; end
        RSpec.describe "yield faithfulness" do
          it "records yield_control" do
            expect { |b| yields(&b) }.to yield_control
          end

          it "rejects a missing yield" do
            expect { |b| no_yield(&b) }.to yield_control
          end

          it "records yielded args" do
            expect { |b| 1.tap(&b) }.to yield_with_args(1)
          end

          it "rejects different yielded args without rewriting the expected args" do
            expect { |b| 2.tap(&b) }.to yield_with_args(1)
          end

          it "records stdout" do
            expect { print "hi" }.to output("hi").to_stdout
          end

          it "rejects different stdout without rewriting the expected output" do
            expect { print "no" }.to output("hi").to_stdout
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && %w[yield_control yield_with_args to_stdout].include?(node.name.to_s)
          arg = node.arguments&.arguments&.first
          value = if node.name == :yield_with_args && arg.is_a?(Prism::IntegerNode)
                    arg.value
                  elsif node.name == :to_stdout && node.receiver.is_a?(Prism::CallNode)
                    expected = node.receiver.arguments&.arguments&.first
                    expected.is_a?(Prism::StringNode) ? expected.unescaped : nil
                  end
          matchers << [node.name.to_s, value]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["yield_control", nil], ["yield_control", nil], ["yield_with_args", 1], ["yield_with_args", 1], ["to_stdout", "hi"], ["to_stdout", "hi"]], matchers
      yielded = []
      1.tap { |value| yielded << value }
      assert_equal [1], yielded
      refute_equal [1], [2]

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "YieldDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      yield_ok = rows.find { |row| row.dig("matcher", "name") == "yield_control" && row["execution_status"] == "passed" }
      yield_bad = rows.find { |row| row.dig("matcher", "name") == "yield_control" && row["execution_status"] == "failed" }
      args_ok = rows.find { |row| row.dig("matcher", "name") == "yield_with_args" && row["execution_status"] == "passed" }
      args_bad = rows.find { |row| row.dig("matcher", "name") == "yield_with_args" && row["execution_status"] == "failed" }
      stdout_ok = rows.find { |row| row.dig("matcher", "name") == "to_stdout" && row["execution_status"] == "passed" }
      stdout_bad = rows.find { |row| row.dig("matcher", "name") == "to_stdout" && row["execution_status"] == "failed" }
      work1_yield = work1.find { |row| row.dig("matcher", "name") == "yield_control" && row["execution_status"] == "passed" }

      refute_nil yield_ok
      assert_equal "extracted", yield_ok["extraction_status"]
      assert_equal 1, yield_ok["observed_yield_count"]
      refute_nil yield_bad
      assert_equal 0, yield_bad["observed_yield_count"]
      assert_equal "failed", yield_bad["execution_status"]
      refute_nil args_ok
      assert_equal [1], args_ok["expected_value"]
      assert_equal [1], args_ok["observed_yielded_args"]
      refute_nil args_bad
      assert_equal [1], args_bad["expected_value"]
      refute_equal [2], args_bad["expected_value"]
      assert_equal [2], args_bad["observed_yielded_args"]
      refute_nil stdout_ok
      assert_equal "hi", stdout_ok["expected_value"]
      assert_equal "hi", stdout_ok["observed_output"]
      refute_nil stdout_bad
      assert_equal "hi", stdout_bad["expected_value"]
      refute_equal "no", stdout_bad["expected_value"]
      assert_equal "no", stdout_bad["observed_output"]
      refute_nil work1_yield
      assert_equal "extracted", work1_yield["extraction_status"]
    end
  end

  def test_independent_prism_and_rspec_stderr_keep_runtime_checks
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "stderr_faithfulness_spec.rb")
      source = <<~'RUBY'
        RSpec.describe "stderr faithfulness" do
          it "records stderr" do
            expect { $stderr.print "hi" }.to output("hi").to_stderr
          end

          it "rejects different stderr without rewriting the expected output" do
            expect { $stderr.print "no" }.to output("hi").to_stderr
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name == :to_stderr && node.receiver.is_a?(Prism::CallNode)
          expected = node.receiver.arguments&.arguments&.first
          matchers << ["to_stderr", expected.is_a?(Prism::StringNode) ? expected.unescaped : nil]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["to_stderr", "hi"], ["to_stderr", "hi"]], matchers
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

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "StderrDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      ok = rows.find { |row| row.dig("matcher", "name") == "to_stderr" && row["execution_status"] == "passed" }
      bad = rows.find { |row| row.dig("matcher", "name") == "to_stderr" && row["execution_status"] == "failed" }
      work1_ok = work1.find { |row| row.dig("matcher", "name") == "to_stderr" && row["execution_status"] == "passed" }

      refute_nil ok
      assert_equal "extracted", ok["extraction_status"]
      assert_equal "hi", ok["expected_value"]
      assert_equal "hi", ok["observed_output"]
      refute_nil bad
      assert_equal "hi", bad["expected_value"]
      refute_equal "no", bad["expected_value"]
      assert_equal "no", bad["observed_output"]
      assert_equal "failed", bad["execution_status"]
      refute_nil work1_ok
      assert_equal "extracted", work1_ok["extraction_status"]
    end
  end

  def test_independent_prism_and_rspec_yield_once_raise_message_and_change_at_least
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "once_faithfulness_spec.rb")
      source = <<~'RUBY'
        def yields; yield; end
        def twice; yield; yield; end
        RSpec.describe "once faithfulness" do
          it "records a single yield" do
            expect { |b| yields(&b) }.to yield_control.once
          end

          it "rejects two yields" do
            expect { |b| twice(&b) }.to yield_control.once
          end

          it "records a matching raise message" do
            expect { raise ArgumentError, "bad" }.to raise_error(ArgumentError, "bad")
          end

          it "rejects a different raise message without rewriting the expected message" do
            expect { raise ArgumentError, "no" }.to raise_error(ArgumentError, "bad")
          end

          it "records a change of at least 1" do
            n = 0
            expect { n += 2 }.to change { n }.by_at_least(1)
          end

          it "rejects an unchanged value without rewriting the expected delta" do
            n = 0
            expect { n += 0 }.to change { n }.by_at_least(1)
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && %w[once raise_error by_at_least].include?(node.name.to_s)
          arg = node.arguments&.arguments&.first
          second = node.arguments&.arguments&.[](1)
          value = if node.name == :raise_error && second.is_a?(Prism::StringNode)
                    second.unescaped
                  elsif arg.is_a?(Prism::IntegerNode)
                    arg.value
                  elsif arg.is_a?(Prism::ConstantReadNode)
                    arg.name.to_s
                  end
          matchers << [node.name.to_s, value]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["once", nil], ["once", nil], ["raise_error", "bad"], ["raise_error", "bad"], ["by_at_least", 1], ["by_at_least", 1]], matchers
      assert_equal true, (2 - 0) >= 1
      refute_equal true, (0 - 0) >= 1

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "OnceDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      once_ok = rows.find { |row| row.dig("matcher", "modifier") == "once" && row["execution_status"] == "passed" }
      once_bad = rows.find { |row| row.dig("matcher", "modifier") == "once" && row["execution_status"] == "failed" }
      raise_ok = rows.find { |row| row["expected_message"] == "bad" && row["execution_status"] == "passed" }
      raise_bad = rows.find { |row| row["expected_message"] == "bad" && row["execution_status"] == "failed" }
      change_ok = rows.find { |row| row.dig("matcher", "modifier") == "by_at_least" && row["execution_status"] == "passed" }
      change_bad = rows.find { |row| row.dig("matcher", "modifier") == "by_at_least" && row["execution_status"] == "failed" }
      work1_raise_bad = work1.find { |row| row["expected_message"] == "bad" && row["execution_status"] == "failed" }

      refute_nil once_ok
      assert_equal "extracted", once_ok["extraction_status"]
      assert_equal 1, once_ok["observed_yield_count"]
      refute_nil once_bad
      assert_equal 2, once_bad["observed_yield_count"]
      refute_nil raise_ok
      assert_equal "bad", raise_ok["expected_message"]
      assert_equal "bad", raise_ok["observed_error_message"]
      refute_nil raise_bad
      assert_equal "bad", raise_bad["expected_message"]
      refute_equal "no", raise_bad["expected_message"]
      assert_equal "no", raise_bad["observed_error_message"]
      refute_nil change_ok
      assert_equal 1, change_ok["expected_value"]
      assert_equal 2, change_ok["observed_change_after"]
      refute_nil change_bad
      assert_equal 1, change_bad["expected_value"]
      refute_equal 0, change_bad["expected_value"]
      assert_equal 0, change_bad["observed_change_after"]
      refute_nil work1_raise_bad
      assert_equal "extracted", work1_raise_bad["extraction_status"]
      assert_equal "bad", work1_raise_bad["expected_message"]
    end
  end

  def test_independent_prism_and_rspec_yield_counts_change_bounds_raise_regexp_and_exclusive_between
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "remain_faithfulness_spec.rb")
      source = <<~'RUBY'
        def twice; yield; yield; end
        def yields; yield; end
        RSpec.describe "remain faithfulness" do
          it "records two yields" do
            expect { |b| twice(&b) }.to yield_control.twice
          end

          it "rejects one yield against twice" do
            expect { |b| yields(&b) }.to yield_control.twice
          end

          it "records a signed change of at most 1" do
            n = 0
            expect { n -= 2 }.to change { n }.by_at_most(1)
          end

          it "rejects a signed change above 1 without rewriting the expected bound" do
            n = 0
            expect { n += 2 }.to change { n }.by_at_most(1)
          end

          it "records an exclusive between value" do
            expect(2).to be_between(1, 3).exclusive
          end

          it "rejects an exclusive endpoint without rewriting the expected bounds" do
            expect(1).to be_between(1, 3).exclusive
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && %w[twice by_at_most exclusive].include?(node.name.to_s) &&
           node.receiver.is_a?(Prism::CallNode)
          arg = node.arguments&.arguments&.first
          value = arg.is_a?(Prism::IntegerNode) ? arg.value : nil
          matchers << [node.name.to_s, value]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["twice", nil], ["twice", nil], ["by_at_most", 1], ["by_at_most", 1], ["exclusive", nil], ["exclusive", nil]], matchers
      assert_equal true, (-2 - 0) <= 1
      refute_equal true, (2 - 0) <= 1
      assert_equal true, (1 < 2 && 2 < 3)
      refute_equal true, (1 < 1 && 1 < 3)

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "RemainDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      twice_ok = rows.find { |row| row.dig("matcher", "modifier") == "twice" && row["execution_status"] == "passed" }
      twice_bad = rows.find { |row| row.dig("matcher", "modifier") == "twice" && row["execution_status"] == "failed" }
      most_ok = rows.find { |row| row.dig("matcher", "modifier") == "by_at_most" && row["execution_status"] == "passed" }
      most_bad = rows.find { |row| row.dig("matcher", "modifier") == "by_at_most" && row["execution_status"] == "failed" }
      excl_ok = rows.find { |row| row["expected_value"].is_a?(Hash) && row.dig("expected_value", "exclusive") == true && row["execution_status"] == "passed" }
      excl_bad = rows.find { |row| row["expected_value"].is_a?(Hash) && row.dig("expected_value", "exclusive") == true && row["execution_status"] == "failed" }
      work1_most_bad = work1.find { |row| row.dig("matcher", "modifier") == "by_at_most" && row["execution_status"] == "failed" }

      refute_nil twice_ok
      assert_equal "extracted", twice_ok["extraction_status"]
      assert_equal 2, twice_ok["observed_yield_count"]
      refute_nil twice_bad
      assert_equal 1, twice_bad["observed_yield_count"]
      refute_nil most_ok
      assert_equal 1, most_ok["expected_value"]
      assert_equal(-2, most_ok["observed_change_after"])
      refute_nil most_bad
      assert_equal 1, most_bad["expected_value"]
      refute_equal 2, most_bad["expected_value"]
      assert_equal 2, most_bad["observed_change_after"]
      refute_nil excl_ok
      assert_equal true, excl_ok.dig("expected_value", "exclusive")
      refute_nil excl_bad
      assert_equal true, excl_bad.dig("expected_value", "exclusive")
      refute_equal false, excl_bad.dig("expected_value", "exclusive")
      refute_nil work1_most_bad
      assert_equal "extracted", work1_most_bad["extraction_status"]
      assert_equal 1, work1_most_bad["expected_value"]
    end
  end

  def test_independent_prism_and_rspec_exactly_include_matcher_and_have_attributes_matcher
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "nested_faithfulness_spec.rb")
      source = <<~'RUBY'
        def yields; yield; end
        def twice; yield; yield; end
        RSpec.describe "nested faithfulness" do
          it "records exactly one yield" do
            expect { |b| yields(&b) }.to yield_control.exactly(1)
          end

          it "rejects two yields against exactly one" do
            expect { |b| twice(&b) }.to yield_control.exactly(1)
          end

          it "records include of an odd matcher" do
            expect([1, 2]).to include(be_odd)
          end

          it "rejects include of an odd matcher without rewriting the expected matcher" do
            expect([2, 4]).to include(be_odd)
          end

          it "records have_attributes with an eq matcher" do
            expect(Struct.new(:size).new(2)).to have_attributes(size: eq(2))
          end

          it "rejects have_attributes with a wrong eq matcher without rewriting 3" do
            expect(Struct.new(:size).new(2)).to have_attributes(size: eq(3))
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name == :exactly && node.receiver.is_a?(Prism::CallNode)
          arg = node.arguments&.arguments&.first
          matchers << ["exactly", arg.is_a?(Prism::IntegerNode) ? arg.value : nil]
        elsif node.is_a?(Prism::CallNode) && node.name == :include && node.arguments&.arguments&.first.is_a?(Prism::CallNode)
          matchers << ["include", node.arguments.arguments.first.name.to_s]
        elsif node.is_a?(Prism::CallNode) && node.name == :have_attributes
          hash = node.arguments&.arguments&.first
          assoc = hash.elements.first if hash.respond_to?(:elements)
          value = assoc.value if assoc.respond_to?(:value)
          matchers << ["have_attributes", value.is_a?(Prism::CallNode) ? value.arguments.arguments.first.value : nil]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [["exactly", 1], ["exactly", 1], ["include", "be_odd"], ["include", "be_odd"], ["have_attributes", 2], ["have_attributes", 3]], matchers
      assert_equal true, [1, 2].any?(&:odd?)
      refute_equal true, [2, 4].any?(&:odd?)

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "NestedDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      exactly_ok = rows.find { |row| row.dig("matcher", "modifier") == "exactly" && row["execution_status"] == "passed" }
      exactly_bad = rows.find { |row| row.dig("matcher", "modifier") == "exactly" && row["execution_status"] == "failed" }
      include_ok = rows.find { |row| row.dig("matcher", "name") == "include" && row["execution_status"] == "passed" }
      include_bad = rows.find { |row| row.dig("matcher", "name") == "include" && row["execution_status"] == "failed" }
      attr_ok = rows.find { |row| row.dig("matcher", "name") == "have_attributes" && row["execution_status"] == "passed" }
      attr_bad = rows.find { |row| row.dig("matcher", "name") == "have_attributes" && row["execution_status"] == "failed" }
      work1_include_bad = work1.find { |row| row.dig("matcher", "name") == "include" && row["execution_status"] == "failed" }

      refute_nil exactly_ok
      assert_equal "extracted", exactly_ok["extraction_status"]
      assert_equal 1, exactly_ok["observed_yield_count"]
      refute_nil exactly_bad
      assert_equal 1, exactly_bad["expected_value"]
      refute_equal 2, exactly_bad["expected_value"]
      assert_equal 2, exactly_bad["observed_yield_count"]
      refute_nil include_ok
      assert_equal "extracted", include_ok["extraction_status"]
      assert_equal "be_odd", include_ok.dig("expected_value", "constraint", "name")
      refute_nil include_bad
      assert_equal "be_odd", include_bad.dig("expected_value", "constraint", "name")
      refute_equal "be_even", include_bad.dig("expected_value", "constraint", "name")
      refute_nil attr_ok
      assert_equal 2, attr_ok.dig("expected_value", "entries", 0, "value", "constraint", "expected")
      refute_nil attr_bad
      assert_equal 3, attr_bad.dig("expected_value", "entries", 0, "value", "constraint", "expected")
      refute_equal 2, attr_bad.dig("expected_value", "entries", 0, "value", "constraint", "expected")
      refute_nil work1_include_bad
      assert_equal "extracted", work1_include_bad["extraction_status"]
      assert_equal "be_odd", work1_include_bad.dig("expected_value", "constraint", "name")
    end
  end

  def test_independent_prism_and_rspec_literal_eq_and_remaining_matchers
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "remain_faithfulness_spec.rb")
      source = <<~'RUBY'
        def yields; yield; end
        def yields_arg; yield 1; end
        RSpec.describe "remaining faithfulness" do
          it "records a literal eq" do
            expect(1).to eq(1)
          end

          it "rejects a wrong literal eq without rewriting 1" do
            expect(2).to eq(1)
          end

          it "records be_positive" do
            expect(1).to be_positive
          end

          it "rejects zero as positive" do
            expect(0).to be_positive
          end

          it "records a_kind_of Integer" do
            expect(1).to a_kind_of(Integer)
          end

          it "rejects a String against a_kind_of Integer" do
            expect("1").to a_kind_of(Integer)
          end

          it "records contain_exactly matcher members" do
            expect([1, 2]).to contain_exactly(be_odd, be_even)
          end

          it "rejects contain_exactly matchers without rewriting be_even" do
            expect([1, 3]).to contain_exactly(be_odd, be_even)
          end

          it "records yield_with_no_args" do
            expect { |b| yields(&b) }.to yield_with_no_args
          end

          it "rejects a yielded argument against yield_with_no_args" do
            expect { |b| yields_arg(&b) }.to yield_with_no_args
          end
        end
      RUBY
      File.write(spec, source)
      parsed = Prism.parse(source)
      assert_empty parsed.errors
      matchers = []
      walk = lambda do |node|
        return unless node.is_a?(Prism::Node)

        if node.is_a?(Prism::CallNode) && node.name == :eq && node.arguments&.arguments&.first.is_a?(Prism::IntegerNode)
          matchers << ["eq", node.arguments.arguments.first.value]
        elsif node.is_a?(Prism::CallNode) && node.name == :be_positive
          matchers << ["be_positive", true]
        elsif node.is_a?(Prism::CallNode) && node.name == :a_kind_of
          matchers << ["a_kind_of", node.arguments.arguments.first.slice]
        elsif node.is_a?(Prism::CallNode) && node.name == :contain_exactly
          matchers << ["contain_exactly", node.arguments.arguments.map(&:name).map(&:to_s)]
        elsif node.is_a?(Prism::CallNode) && node.name == :yield_with_no_args
          matchers << ["yield_with_no_args", true]
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      assert_equal [
        ["eq", 1], ["eq", 1], ["be_positive", true], ["be_positive", true],
        ["a_kind_of", "Integer"], ["a_kind_of", "Integer"],
        ["contain_exactly", %w[be_odd be_even]], ["contain_exactly", %w[be_odd be_even]],
        ["yield_with_no_args", true], ["yield_with_no_args", true]
      ], matchers
      assert_equal 1, 1
      refute_equal 1, 2

      rows = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(spec_path: spec, repo_root: ROOT)
                   .fetch("expectations")
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "RemainDummy", target_method: "for", repo_root: ROOT
      ).fetch("expectations")
      eq_bad = rows.find { |row| row.dig("matcher", "name") == "eq" && row["execution_status"] == "failed" }
      work1_eq_ok = work1.find { |row| row.dig("matcher", "name") == "eq" && row["execution_status"] == "passed" }
      pos_bad = rows.find { |row| row.dig("matcher", "name") == "be_positive" && row["execution_status"] == "failed" }
      kind_bad = rows.find { |row| row.dig("matcher", "name") == "a_kind_of" && row["execution_status"] == "failed" }
      contain_bad = rows.find { |row| row.dig("matcher", "name") == "contain_exactly" && row["execution_status"] == "failed" }
      yield_ok = rows.find { |row| row.dig("matcher", "name") == "yield_with_no_args" && row["execution_status"] == "passed" }
      yield_bad = rows.find { |row| row.dig("matcher", "name") == "yield_with_no_args" && row["execution_status"] == "failed" }

      refute_nil work1_eq_ok
      assert_equal "extracted", work1_eq_ok["extraction_status"]
      refute_equal "unsupported_input", work1_eq_ok["extraction_status"]
      assert_equal 1, work1_eq_ok["expected_value"]
      refute_nil eq_bad
      assert_equal 1, eq_bad["expected_value"]
      refute_equal 2, eq_bad["expected_value"]
      refute_nil pos_bad
      assert_equal "extracted", pos_bad["extraction_status"]
      refute_nil kind_bad
      assert_equal "Integer", kind_bad["expected_value"]
      refute_equal "String", kind_bad["expected_value"]
      refute_nil contain_bad
      assert_equal "be_even", contain_bad.dig("expected_value", 1, "constraint", "name")
      refute_equal "be_odd", contain_bad.dig("expected_value", 1, "constraint", "name")
      refute_nil yield_ok
      assert_equal "extracted", yield_ok["extraction_status"]
      refute_nil yield_bad
      assert_equal [1], yield_bad["observed_yielded_args"]
      refute_equal [], yield_bad["observed_yielded_args"]
    end
  end
end
