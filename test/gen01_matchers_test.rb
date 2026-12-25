# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/gen01_matchers"

class Gen01MatchersTest < Minitest::Test
  def normalize(source)
    RailsFormal::Gen01Matchers.normalize(source)
  end

  def classify(source)
    RailsFormal::Gen01Matchers.classify(source)
  end

  def assert_string_keyed(value)
    case value
    when Hash
      assert value.keys.all? { |key| key.is_a?(String) }, "non-string key in #{value.inspect}"
      value.each_value { |child| assert_string_keyed(child) }
    when Array
      value.each { |child| assert_string_keyed(child) }
    end
  end

  def test_normalize_rewrites_be_aliases_and_preserves_lines
    source = <<~RUBY
      expect(value).to be(true)
      expect(other).to be(false)
      expect(flag).to be true
      expect(flag).to be false
      expect(flag).not_to be(true)
    RUBY

    result = normalize(source)
    assert_string_keyed(result)
    assert_equal %w[changes exclusions source], result.keys.sort

    rewritten = result.fetch("source")
    assert_includes rewritten, "expect(value).to eq(true)"
    assert_includes rewritten, "expect(other).to eq(false)"
    assert_includes rewritten, "expect(flag).to eq(true)"
    assert_includes rewritten, "expect(flag).to eq(false)"
    assert_includes rewritten, "expect(flag).not_to eq(true)"
    assert_equal source.lines.length, rewritten.lines.length
    assert_equal source.count("\n"), rewritten.count("\n")
    assert_empty result.fetch("exclusions")

    changes = result.fetch("changes")
    assert_equal 5, changes.length
    assert_equal [1, 2, 3, 4, 5], changes.map { |row| row.fetch("line") }
    assert_equal ["be(true)", "be(false)", "be true", "be false", "be(true)"],
                 changes.map { |row| row.fetch("original") }
    assert_equal ["eq(true)", "eq(false)", "eq(true)", "eq(false)", "eq(true)"],
                 changes.map { |row| row.fetch("replacement") }
    changes.each do |row|
      assert_equal %w[line original reason replacement], row.keys.sort
      assert_match(/assum/i, row.fetch("reason"))
      assert_match(/Bool/, row.fetch("reason"))
    end
  end

  def test_eql_rewrites_only_typed_int_bool_literals_with_explicit_assumption
    source = <<~RUBY
      expect(amount).to eql(5)
      expect(true).to eql(true)
      expect(false).to eql(false)
      expect(1.0).to eql(1)
      expect(amount).to eql(1.0)
      expect(amount).to eql("1")
      expect(amount).to eql(expected)
    RUBY

    result = normalize(source)
    rewritten = result.fetch("source")
    assert_includes rewritten, "expect(amount).to eq(5)"
    assert_includes rewritten, "expect(true).to eq(true)"
    assert_includes rewritten, "expect(false).to eq(false)"

    lines = rewritten.lines
    assert_includes lines[3], "eql(1)"
    assert_equal source.lines[4], lines[4]
    assert_equal source.lines[5], lines[5]
    assert_equal source.lines[6], lines[6]

    changes = result.fetch("changes")
    assert_equal [1, 2, 3], changes.map { |row| row.fetch("line") }
    assert_equal ["eql(5)", "eql(true)", "eql(false)"], changes.map { |row| row.fetch("original") }
    assert_equal ["eq(5)", "eq(true)", "eq(false)"], changes.map { |row| row.fetch("replacement") }
    changes.each do |row|
      assert_match(/assum/i, row.fetch("reason"))
      assert_match(/Float/, row.fetch("reason"))
      assert_match(/eql\?/, row.fetch("reason"))
    end

    exclusions = result.fetch("exclusions")
    assert_equal [4, 5, 6, 7], exclusions.map { |row| row.fetch("line") }
    exclusions.each { |row| assert_equal %w[line reason], row.keys.sort }
    assert_match(/Float/, exclusions[0].fetch("reason"))
    assert_match(/Float/, exclusions[1].fetch("reason"))
    assert_match(/typed Int\/Bool/, exclusions[2].fetch("reason"))
    assert_match(/not a literal Int\/Bool/, exclusions[3].fetch("reason"))
    assert_equal 4, rewritten.scan("eql(").length
  end

  def test_should_eq_and_should_not_eq_are_canonicalized_with_assumptions
    source = <<~RUBY
      value.should eq(1)
      flag.should_not eq(true)
      value.should eq(1.0)
      value.should eq(expected)
      flag.should be(true)
    RUBY

    result = normalize(source)
    rewritten = result.fetch("source")
    assert_includes rewritten, "expect(value).to eq(1)"
    assert_includes rewritten, "expect(flag).not_to eq(true)"
    assert_includes rewritten, "expect(flag).to eq(true)"
    assert_equal source.lines[2], rewritten.lines[2]
    assert_equal source.lines[3], rewritten.lines[3]

    changes = result.fetch("changes")
    assert_equal [1, 2, 5], changes.map { |row| row.fetch("line") }
    assert_equal ["value.should eq(1)", "flag.should_not eq(true)", "flag.should be(true)"],
                 changes.map { |row| row.fetch("original") }
    assert_equal ["expect(value).to eq(1)", "expect(flag).not_to eq(true)", "expect(flag).to eq(true)"],
                 changes.map { |row| row.fetch("replacement") }
    changes.each { |row| assert_match(/assum/i, row.fetch("reason")) }
    assert_match(/Bool/, changes[2].fetch("reason"))
    assert_equal [3, 4], result.fetch("exclusions").map { |row| row.fetch("line") }
  end

  def test_is_expected_requires_resolved_subject_and_combines_alias_rules
    source = <<~RUBY
      RSpec.describe Thing do
        subject { build_thing }
        it "works" do
          is_expected.to eq(true)
          is_expected.to be(false)
        end
      end

      is_expected.to eq(1)
    RUBY

    result = normalize(source)
    lines = result.fetch("source").lines
    assert_equal "    expect(subject).to eq(true)\n", lines[3]
    assert_equal "    expect(subject).to eq(false)\n", lines[4]
    assert_equal source.lines[7], lines[7]
    assert_equal source.lines[8], lines[8]
    assert_equal source.lines.length, lines.length

    changes = result.fetch("changes")
    assert_equal [4, 5], changes.map { |row| row.fetch("line") }
    assert_equal ["is_expected.to eq(true)", "is_expected.to be(false)"],
                 changes.map { |row| row.fetch("original") }
    assert_equal ["expect(subject).to eq(true)", "expect(subject).to eq(false)"],
                 changes.map { |row| row.fetch("replacement") }
    changes.each do |row|
      assert_match(/subject/i, row.fetch("reason"))
      assert_match(/assum/i, row.fetch("reason"))
    end
    assert_match(/Bool/, changes[1].fetch("reason"))

    exclusions = result.fetch("exclusions")
    assert_equal [9], exclusions.map { |row| row.fetch("line") }
    assert_match(/subject/i, exclusions.first.fetch("reason"))
  end

  def test_is_expected_with_named_subject_and_negation
    source = <<~RUBY
      describe Foo do
        subject(:value) { 42 }
        it do
          is_expected.not_to be(true)
        end
      end
    RUBY

    result = normalize(source)
    assert_equal "    expect(subject).not_to eq(true)\n", result.fetch("source").lines[3]
    assert_equal 1, result.fetch("changes").length
    assert_empty result.fetch("exclusions")
  end

  def test_canonical_eq_literals_need_no_change_and_non_literals_are_excluded
    source = <<~RUBY
      expect(a).to eq(1)
      expect(b).to eq(true)
      expect(c).to eq(1.0)
      expect(d).to eq(other)
    RUBY

    result = normalize(source)
    assert_equal source, result.fetch("source")
    assert_empty result.fetch("changes")
    assert_equal [3, 4], result.fetch("exclusions").map { |row| row.fetch("line") }
    assert_match(/Float/, result.fetch("exclusions")[0].fetch("reason"))
    assert_match(/not a literal Int\/Bool/, result.fetch("exclusions")[1].fetch("reason"))

    rows = classify(source)
    assert_equal [3, 4], rows.map { |row| row.fetch("line") }
    assert_equal ["eq", "eq"], rows.map { |row| row.fetch("matcher") }
    rows.each do |row|
      assert_equal %w[line matcher reason], row.keys.sort
      assert_match(/not normalized/, row.fetch("reason"))
    end
  end

  def test_be_without_bool_literal_and_be_aliases_on_non_domain_targets_are_refused
    source = <<~RUBY
      expect(x).to be
      expect(x).to be(1)
      expect(x).to be(value)
      expect(1.0).to be(true)
      expect(x).to be_truthy
    RUBY

    result = normalize(source)
    assert_equal source, result.fetch("source")
    assert_empty result.fetch("changes")
    exclusions = result.fetch("exclusions")
    assert_equal [1, 2, 3, 4, 5], exclusions.map { |row| row.fetch("line") }
    assert_match(/truthiness/, exclusions[0].fetch("reason"))
    assert_match(/Bool/, exclusions[1].fetch("reason"))
    assert_match(/literal true\/false/, exclusions[2].fetch("reason"))
    assert_match(/Float/, exclusions[3].fetch("reason"))
    assert_match(/unsupported matcher/i, exclusions[4].fetch("reason"))

    rows = classify(source)
    assert_equal [1, 2, 3, 4, 5], rows.map { |row| row.fetch("line") }
    assert_equal ["be", "be", "be", "be", "be_truthy"], rows.map { |row| row.fetch("matcher") }
  end

  def test_classify_reports_state_changes_raises_mocks_and_block_forms_but_not_safe_sites
    source = <<~RUBY
      expect(value).to be(true)
      expect { subject.save }.to change { count }.by(1)
      expect { risky }.to raise_error(StandardError)
      expect(client).to receive(:post)
      allow(client).to receive(:get)
      expect(client).to have_received(:get)
      expect { work }.to eq(1)
      expect(value).to receive(:call).once
      allow_any_instance_of(Client).to receive(:call)
    RUBY

    result = normalize(source)
    assert_includes result.fetch("source"), "expect(value).to eq(true)"
    assert_equal [2, 3, 4, 5, 6, 7, 8, 9],
                 result.fetch("exclusions").map { |row| row.fetch("line") }

    rows = classify(source)
    assert_string_keyed(rows)
    assert_equal [2, 3, 4, 5, 6, 7, 8, 9], rows.map { |row| row.fetch("line") }
    assert_equal ["change", "raise_error", "receive", "receive", "have_received", "eq", "receive", "receive"],
                 rows.map { |row| row.fetch("matcher") }
    rows.each { |row| assert_equal %w[line matcher reason], row.keys.sort }

    assert_match(/state changes/i, rows[0].fetch("reason"))
    assert_match(/block forms/i, rows[0].fetch("reason"))
    assert_match(/raises/i, rows[1].fetch("reason"))
    assert_match(/block forms/i, rows[1].fetch("reason"))
    assert_match(/mocks/i, rows[2].fetch("reason"))
    assert_match(/mocks/i, rows[3].fetch("reason"))
    assert_match(/mocks/i, rows[4].fetch("reason"))
    assert_match(/block forms/i, rows[5].fetch("reason"))
    assert_match(/mocks/i, rows[6].fetch("reason"))
    assert_match(/mocks/i, rows[7].fetch("reason"))
  end

  def test_unsupported_matchers_are_classified_without_rewriting
    source = <<~RUBY
      expect(x).to include(1)
      expect(x).to match(/x/)
      expect(x).to satisfy { |v| v }
    RUBY

    result = normalize(source)
    assert_equal source, result.fetch("source")
    assert_empty result.fetch("changes")
    assert_equal 3, result.fetch("exclusions").length

    rows = classify(source)
    assert_equal ["include", "match", "satisfy"], rows.map { |row| row.fetch("matcher") }
    assert rows.all? { |row| row.fetch("reason").match?(/unsupported matcher/i) }
    assert_match(/block forms/i, rows[2].fetch("reason"))
  end

  def test_multiple_rewrites_on_one_line_are_deterministic
    source = "expect(a).to be(true); expect(b).to eql(2)\n"
    result = normalize(source)
    assert_equal "expect(a).to eq(true); expect(b).to eq(2)\n", result.fetch("source")
    changes = result.fetch("changes")
    assert_equal [1, 1], changes.map { |row| row.fetch("line") }
    assert_equal ["be(true)", "eql(2)"], changes.map { |row| row.fetch("original") }
    assert_equal ["eq(true)", "eq(2)"], changes.map { |row| row.fetch("replacement") }
    assert_empty result.fetch("exclusions")
  end

  def test_crlf_and_line_numbers_are_preserved
    source = "expect(a).to be(true)\r\nexpect(b).to eql(1)\r\nexpect(c).to eq(2)\r\n"
    result = normalize(source)
    rewritten = result.fetch("source")
    assert_equal "expect(a).to eq(true)\r\nexpect(b).to eq(1)\r\nexpect(c).to eq(2)\r\n", rewritten
    assert_equal source.count("\r\n"), rewritten.count("\r\n")
    assert_equal source.count("\n"), rewritten.count("\n")
    assert_equal [1, 2], result.fetch("changes").map { |row| row.fetch("line") }
  end

  def test_parse_errors_are_reported_without_rewriting
    source = "expect(a).to be(true\n"
    result = normalize(source)
    assert_equal source, result.fetch("source")
    assert_empty result.fetch("changes")
    refute_empty result.fetch("exclusions")
    exclusion = result.fetch("exclusions").first
    assert_equal %w[line reason], exclusion.keys.sort
    assert_equal 1, exclusion.fetch("line")
    assert_match(/parse_error/, exclusion.fetch("reason"))

    rows = classify(source)
    refute_empty rows
    assert_equal %w[line matcher reason], rows.first.keys.sort
    assert_equal "parse_error", rows.first.fetch("matcher")
    assert_match(/parse_error/, rows.first.fetch("reason"))
  end

  def test_normalize_does_not_execute_input_ruby
    source = "raise 'input executed'\nexpect(value).to be(true)\n"
    result = normalize(source)
    assert_equal "raise 'input executed'\nexpect(value).to eq(true)\n", result.fetch("source")
    assert_equal [2], result.fetch("changes").map { |row| row.fetch("line") }
  end
end
