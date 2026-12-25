# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/gen01_syntax"
require_relative "../lib/rails_formal/gen01"

class Gen01SyntaxTest < Minitest::Test
  def normalize(source)
    RailsFormal::Gen01Syntax.normalize(source)
  end

  def extract(normalized)
    RailsFormal::Gen01.extract(source: normalized["source"], path: "spec/gen01_syntax_spec.rb")
  end

  def test_direct_literal_expectation_is_preserved_and_fed_to_gen01
    source = <<~RUBY
      RSpec.describe NeutralRule do
        it "approves zero" do
          expect(NeutralRule.approvable?(0)).to eq(true)
        end
      end
    RUBY

    result = normalize(source)
    assert_equal source, result["source"]
    assert_empty result["changes"]
    assert_empty result["exclusions"]
    assert_equal (1..source.lines.length).to_a, result["line_map"]

    extracted = extract(result)
    assert_equal 1, extracted["expectations"].length
    row = extracted["expectations"].first
    assert_equal "NeutralRule.approvable?", row["target"]
    assert_equal [0], row["input"]
    assert_equal true, row["expected"]
    assert_equal true, row["positive"]
    assert_equal 3, row["line"]
  end

  def test_normalizes_let_subject_described_class_nested_context_and_is_expected
    source = <<~RUBY
      RSpec.describe NeutralRule do
        let(:amount) { 0 }

        subject { described_class.approvable?(amount) }

        context "with zero" do
          it "approves" do
            expect(subject).to eq(true)
            is_expected.to eq(true)
          end

          it "negated" do
            expect(described_class.count(amount)).not_to eq(1)
          end
        end
      end
    RUBY

    result = normalize(source)
    normalized = result["source"]
    assert_includes normalized, "expect(NeutralRule.approvable?(0)).to eq(true)"
    assert_includes normalized, "expect(NeutralRule.approvable?(0)).to eq(true)"
    assert_includes normalized, "expect(NeutralRule.count(0)).not_to eq(1)"
    refute_includes normalized, "expect(described_class"
    refute_includes normalized, "is_expected"
    assert_equal 1, normalized.scan("described_class").length
    assert_empty result["exclusions"]
    assert_equal source.lines.length, normalized.lines.length
    assert_equal (1..source.lines.length).to_a, result["line_map"]
    assert result["changes"].any? { |c| c["reason"].include?("described_class") }
    assert result["changes"].any? { |c| c["reason"].include?("let") }
    assert result["changes"].any? { |c| c["reason"].include?("subject") }
    assert result["changes"].all? { |c| c.keys.sort == %w[line original reason replacement] }

    extracted = extract(result)
    assert_equal 3, extracted["expectations"].length
    assert_equal [[0], [0], [0]], extracted["expectations"].map { |r| r["input"] }
    assert_equal %w[NeutralRule.approvable? NeutralRule.approvable? NeutralRule.count],
                 extracted["expectations"].map { |r| r["target"] }
    assert_equal [true, true, false], extracted["expectations"].map { |r| r["positive"] }
    assert_equal [true, true, 1], extracted["expectations"].map { |r| r["expected"] }
  end

  def test_nested_context_shadowing_uses_inner_literal_let
    source = <<~RUBY
      RSpec.describe NeutralRule do
        let(:amount) { 0 }

        context "inner" do
          let(:amount) { 2 }

          it "uses inner" do
            expect(described_class.count(amount)).to eq(2)
          end
        end

        it "uses outer" do
          expect(described_class.count(amount)).to eq(0)
        end
      end
    RUBY

    result = normalize(source)
    assert_includes result["source"], "expect(NeutralRule.count(2)).to eq(2)"
    assert_includes result["source"], "expect(NeutralRule.count(0)).to eq(0)"
    assert_empty result["exclusions"]
    rows = extract(result)["expectations"]
    assert_equal [2, 0], rows.map { |r| r["input"].first }
  end

  def test_does_not_substitute_inside_string_literals_or_comments
    source = <<~RUBY
      RSpec.describe NeutralRule do
        let(:amount) { 0 }

        # described_class subject amount is_expected are only comment text
        it "keeps strings" do
          label = "described_class subject amount expected"
          expect(NeutralRule.label(amount)).to eq("amount subject described_class")
        end
      end
    RUBY

    result = normalize(source)
    assert_includes result["source"], 'label = "described_class subject amount expected"'
    assert_includes result["source"], 'expect(NeutralRule.label(0)).to eq("amount subject described_class")'
    assert_includes result["source"], "# described_class subject amount is_expected are only comment text"
    refute result["changes"].any? { |c| c["original"].include?("described_class subject amount expected") }
  end

  def test_local_variable_shadowing_prevents_let_substitution_and_excludes_expectation
    source = <<~RUBY
      RSpec.describe NeutralRule do
        let(:amount) { 0 }

        it "shadows" do
          amount = 2
          expect(described_class.count(amount)).to eq(0)
        end
      end
    RUBY

    result = normalize(source)
    refute_includes result["source"], "NeutralRule.count(2)"
    refute_includes result["source"], "expect(NeutralRule.count(0)).to eq(0)"
    assert_includes result["exclusions"].map { |e| e["reason"] }.join("\n"), "local variable `amount` is not a literal"
    assert result["changes"].any? { |c| c["replacement"] == "nil" }

    extracted = extract(result)
    assert_empty extracted["expectations"]
  end

  def test_dynamic_let_override_and_unresolved_receiverless_target_are_excluded
    source = <<~RUBY
      RSpec.describe NeutralRule do
        let(:amount) { 0 }

        context "dynamic" do
          let(:amount) { build_amount }

          it "dynamic let" do
            expect(described_class.count(amount)).to eq(0)
          end
        end

        it "unknown helper" do
          expect(build_call(1)).to eq(true)
        end
      end
    RUBY

    result = normalize(source)
    refute_includes result["source"], "expect(NeutralRule.count(amount))"
    refute_includes result["source"], "expect(build_call(1))"
    reasons = result["exclusions"].map { |e| e["reason"] }
    assert reasons.any? { |r| r.include?("let `amount`") }
    assert reasons.any? { |r| r.include?("build_call") }
    assert result["exclusions"].all? { |e| e.keys.sort == %w[line reason] }

    extracted = extract(result)
    assert_empty extracted["expectations"]
    refute extracted["exclusions"].any? { |e| e["reason"].to_s.include?("build_call") && e["kind"] == "extracted" }
  end

  def test_unresolved_described_class_is_excluded_not_extracted
    source = <<~RUBY
      RSpec.describe "without constant" do
        it "unresolved" do
          expect(described_class.approvable?(0)).to eq(true)
        end
      end
    RUBY

    result = normalize(source)
    refute_includes result["source"], "expect(described_class"
    assert result["exclusions"].any? { |e| e["reason"].include?("described_class") }
    extracted = extract(result)
    assert_empty extracted["expectations"]
    refute_includes result["source"], "described_class.approvable?"
  end

  def test_hooks_are_respected_and_expectations_under_hooks_are_excluded
    source = <<~RUBY
      RSpec.describe NeutralRule do
        before do
          reset_state
        end

        it "hooked" do
          expect(NeutralRule.approvable?(0)).to eq(true)
        end
      end
    RUBY

    result = normalize(source)
    refute_includes result["source"], "expect(NeutralRule.approvable?(0))"
    refute_includes result["source"], "expect(described_class"
    reasons = result["exclusions"].map { |e| e["reason"] }.join("\n")
    assert_includes reasons, "hook `before`"
    assert_includes reasons, "hook(s)"
    extracted = extract(result)
    assert_empty extracted["expectations"]
  end

  def test_eager_let_bang_is_excluded_as_hook
    source = <<~RUBY
      RSpec.describe NeutralRule do
        let!(:amount) { 0 }

        it "eager" do
          expect(NeutralRule.count(amount)).to eq(0)
        end
      end
    RUBY

    result = normalize(source)
    extracted = extract(result)
    assert_empty extracted["expectations"]
    assert result["exclusions"].any? { |e| e["reason"].include?("let!") }
    assert result["exclusions"].any? { |e| e["reason"].include?("hook") }
  end

  def test_one_level_local_shared_examples_include_examples_is_inlined
    source = <<~RUBY
      shared_examples "approves zero" do
        it "approves" do
          expect(described_class.approvable?(0)).to eq(true)
        end
      end

      RSpec.describe NeutralRule do
        include_examples "approves zero"
      end
    RUBY

    result = normalize(source)
    normalized = result["source"]
    refute_includes normalized, "shared_examples"
    refute_includes normalized, "include_examples"
    assert_includes normalized, "expect(NeutralRule.approvable?(0)).to eq(true)"
    assert result["changes"].any? { |c| c["reason"].include?("shared_examples") }
    # The inlined expectation line is mapped back to the original include site.
    line = normalized.lines.index { |l| l.include?("expect(NeutralRule.approvable?(0))") } + 1
    assert_equal 8, result["line_map"][line - 1]

    extracted = extract(result)
    assert_equal 1, extracted["expectations"].length
    assert_equal "NeutralRule.approvable?", extracted["expectations"].first["target"]
    assert_equal [0], extracted["expectations"].first["input"]
    assert_equal true, extracted["expectations"].first["expected"]
  end

  def test_unused_or_unsafe_shared_examples_are_removed_and_excluded
    source = <<~RUBY
      shared_examples "unused" do
        it "never runs" do
          expect(described_class.approvable?(0)).to eq(true)
        end
      end

      shared_examples "nested" do
        include_examples "unused"
      end

      RSpec.describe NeutralRule do
        it_behaves_like "nested"
      end
    RUBY

    result = normalize(source)
    refute_includes result["source"], "shared_examples"
    refute_includes result["source"], "described_class"
    reasons = result["exclusions"].map { |e| e["reason"] }.join("\n")
    assert_includes reasons, "shared_examples"
    assert_includes reasons, "it_behaves_like"
    extracted = extract(result)
    assert_empty extracted["expectations"]
  end

  def test_duplicate_shared_examples_name_is_ambiguous_and_not_inlined
    source = <<~RUBY
      shared_examples "dup" do
        it "one" do
          expect(NeutralRule.one(1)).to eq(1)
        end
      end

      shared_examples "dup" do
        it "two" do
          expect(NeutralRule.two(2)).to eq(2)
        end
      end

      RSpec.describe NeutralRule do
        include_examples "dup"
      end
    RUBY

    result = normalize(source)
    assert_empty extract(result)["expectations"]
    assert result["exclusions"].any? { |e| e["reason"].include?("ambiguous") }
  end

  def test_parse_error_is_explicit_exclusion_and_source_unchanged
    source = "RSpec.describe NeutralRule do\n  it 'broken' do\n"
    result = normalize(source)
    assert_equal source, result["source"]
    assert_empty result["changes"]
    assert_equal 1, result["exclusions"].length
    assert_includes result["exclusions"].first["reason"], "parse_error"
    assert_equal 2, result["exclusions"].first["line"]
  end
end
