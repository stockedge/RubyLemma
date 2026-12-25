# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require "timeout"
require_relative "../lib/rails_formal/gen_transition"

class GenTransitionTest < Minitest::Test
  PATH = "spec/counter_spec.rb"

  POSITIVE_SOURCE = <<~SPEC
    RSpec.describe Counter do
      it "changes from one total to another" do
        expect { Counter.increment(5) }.to change(Counter, :total).from(10).to(15)
      end

      it "changes by a delta with boolean input" do
        expect { Counter.increment(true) }.to change(Counter, :total).by(-3)
      end

      it "raises required exception" do
        expect { Counter.increment(7) }.to raise_error(ArgumentError)
      end

      it "does not raise" do
        expect { Counter.increment(8) }.not_to raise_error
      end

      it "distinguishes observable" do
        expect { Counter.increment(2) }.to change(Counter, :other).by(2)
      end

      it "keeps same line ids distinct" do
        expect { Counter.increment(1) }.to change(Counter, :total).by(1); expect { Counter.increment(2) }.to change(Counter, :total).by(2)
      end
    end
  SPEC

  REQUIRED_ROW_KEYS = %w[
    id example_id target input expected positive line path source source_sha256
  ].freeze

  def extract(source = POSITIVE_SOURCE, path: PATH)
    RailsFormal::GenTransition.extract(source: source, path: path)
  end

  def test_extract_positive_forms_with_string_keys_and_source_binding
    result = extract
    assert_equal %w[exclusions expectations], result.keys.sort
    assert result.keys.all? { |key| key.is_a?(String) }
    assert_equal [], result.fetch("exclusions")

    rows = result.fetch("expectations")
    assert_equal 7, rows.length
    rows.each do |row|
      assert_kind_of Hash, row
      assert row.keys.all? { |key| key.is_a?(String) }
      REQUIRED_ROW_KEYS.each { |key| assert row.key?(key), "missing #{key}: #{row.inspect}" }
      assert_equal PATH, row.fetch("path")
      assert_equal Digest::SHA256.hexdigest(POSITIVE_SOURCE), row.fetch("source_sha256")
      assert_equal POSITIVE_SOURCE.lines.fetch(row.fetch("line") - 1).chomp, row.fetch("source")
      assert_kind_of Array, row.fetch("input")
      assert_includes [true, false], row.fetch("positive")
      assert_match(/\A#{Regexp.escape(PATH)}:L\d+:exp\d+\z/, row.fetch("id"))
      assert_match(/\A#{Regexp.escape(PATH)}:L\d+:ex\d+\z/, row.fetch("example_id"))
    end

    from_to = rows.fetch(0)
    assert_equal [10, 5], from_to.fetch("input")
    assert_equal 15, from_to.fetch("expected")
    assert_equal true, from_to.fetch("positive")
    assert_equal 3, from_to.fetch("line")
    assert_includes from_to.fetch("target"), "Counter.increment"
    assert_includes from_to.fetch("target"), "change"
    assert_includes from_to.fetch("target"), "Counter.total"
    assert_includes from_to.fetch("target"), "from_to"

    by = rows.fetch(1)
    assert_equal [true], by.fetch("input")
    assert_equal(-3, by.fetch("expected"))
    assert_equal true, by.fetch("positive")
    assert_equal 7, by.fetch("line")
    assert_includes by.fetch("target"), "Counter.total"
    assert_includes by.fetch("target"), "by"
    refute_equal from_to.fetch("target"), by.fetch("target")

    raised = rows.fetch(2)
    assert_equal [7], raised.fetch("input")
    assert_equal true, raised.fetch("expected")
    assert_equal true, raised.fetch("positive")
    assert_equal 11, raised.fetch("line")
    assert_includes raised.fetch("target"), "Counter.increment"
    assert_includes raised.fetch("target"), "raise_error"
    assert_includes raised.fetch("target"), "ArgumentError"
    refute_equal by.fetch("target"), raised.fetch("target")

    no_raise = rows.fetch(3)
    assert_equal [8], no_raise.fetch("input")
    assert_equal true, no_raise.fetch("expected")
    assert_equal false, no_raise.fetch("positive")
    assert_equal 15, no_raise.fetch("line")
    assert_includes no_raise.fetch("target"), "raise_error"
    refute_includes no_raise.fetch("target"), "ArgumentError"
    refute_equal raised.fetch("target"), no_raise.fetch("target")

    other_observable = rows.fetch(4)
    assert_equal [2], other_observable.fetch("input")
    assert_equal 2, other_observable.fetch("expected")
    assert_includes other_observable.fetch("target"), "Counter.other"
    refute_equal by.fetch("target"), other_observable.fetch("target")

    same_line = rows.values_at(5, 6)
    assert_equal [23, 23], same_line.map { |row| row.fetch("line") }
    assert_equal 2, same_line.map { |row| row.fetch("id") }.uniq.length
    assert_equal 1, same_line.map { |row| row.fetch("example_id") }.uniq.length
    assert_equal [[1], [2]], same_line.map { |row| row.fetch("input") }
    assert_equal [1, 2], same_line.map { |row| row.fetch("expected") }
  end

  def test_rejects_metadata_gates_control_flow_and_non_direct_assertions
    gated = <<~SPEC
      RSpec.describe Counter do
        it "metadata if", if: true do
          expect { Counter.increment(1) }.to change(Counter, :total).by(1)
        end

        it "metadata skip", skip: true do
          expect { Counter.increment(1) }.to change(Counter, :total).by(1)
        end

        xit "skipped example" do
          expect { Counter.increment(1) }.to change(Counter, :total).by(1)
        end

        it "pending in body" do
          pending "later"
          expect { Counter.increment(1) }.to change(Counter, :total).by(1)
        end

        it "conditional statement" do
          if true
            expect { Counter.increment(1) }.to change(Counter, :total).by(1)
          end
        end

        it "wrapped statement" do
          aggregate_failures do
            expect { Counter.increment(1) }.to change(Counter, :total).by(1)
          end
        end
      end
    SPEC

    result = extract(gated)
    assert_empty result.fetch("expectations")
    exclusions = result.fetch("exclusions")
    assert_equal 6, exclusions.length
    exclusions.each do |row|
      assert row.keys.all? { |key| key.is_a?(String) }
      assert_includes %w[unsupported not_executed], row.fetch("kind")
      assert_equal PATH, row.fetch("path")
      assert_equal Digest::SHA256.hexdigest(gated), row.fetch("source_sha256")
      assert_kind_of String, row.fetch("source")
      assert_kind_of Integer, row.fetch("line")
    end
    reasons = exclusions.map { |row| row.fetch("reason") }
    assert reasons.any? { |reason| reason.include?("metadata") }, reasons.inspect
    assert reasons.any? { |reason| reason.include?("pending") || reason.include?("skipped") }, reasons.inspect
    assert reasons.any? { |reason| reason.include?("control flow") || reason.include?("direct") }, reasons.inspect
  end

  def test_rejects_unsupported_forms_fails_closed_while_keeping_valid_rows
    unsupported = <<~SPEC
      RSpec.describe Counter do
        it "valid" do
          expect { Counter.increment(1) }.to change(Counter, :total).by(1)
        end

        it "dynamic argument" do
          amount = 1
          expect { Counter.increment(amount) }.to change(Counter, :total).by(1)
        end

        it "unsupported chain" do
          expect { Counter.increment(1) }.to change(Counter, :total).from(1).by(1)
        end

        it "missing modifier" do
          expect { Counter.increment(1) }.to change(Counter, :total)
        end

        it "negative change" do
          expect { Counter.increment(1) }.not_to change(Counter, :total).by(1)
        end

        it "raise with message" do
          expect { Counter.increment(1) }.to raise_error(ArgumentError, "bad")
        end

        it "dynamic exception" do
          expect { Counter.increment(1) }.to raise_error(error_class)
        end

        it "value form" do
          expect(Counter.increment(1)).to raise_error(ArgumentError)
        end

        it "multiple statements in block" do
          expect { Counter.increment(1); Counter.increment(2) }.to raise_error(ArgumentError)
        end

        it "unsupported matcher" do
          expect { Counter.increment(1) }.to eq(1)
        end

        it "non integer from" do
          expect { Counter.increment(1) }.to change(Counter, :total).from(true).to(2)
        end
      end
    SPEC

    result = extract(unsupported)
    rows = result.fetch("expectations")
    assert_equal 1, rows.length
    assert_equal [1], rows.first.fetch("input")
    assert_equal 1, rows.first.fetch("expected")

    exclusions = result.fetch("exclusions")
    assert_equal 10, exclusions.length
    assert exclusions.all? { |row| row.fetch("kind") == "unsupported" }
    assert exclusions.all? { |row| !row.fetch("reason").empty? }
  end

  def test_parse_error_is_an_explicit_exclusion
    source = "RSpec.describe Counter do\n  it {\n"
    result = extract(source)
    assert_empty result.fetch("expectations")
    assert_equal 1, result.fetch("exclusions").length
    exclusion = result.fetch("exclusions").first
    assert_includes exclusion.fetch("reason"), "parse_error"
    assert_equal Digest::SHA256.hexdigest(source), exclusion.fetch("source_sha256")
  end

  def run_real_rspec(source)
    Dir.mktmpdir("gen-transition-rspec-") do |dir|
      spec_path = File.join(dir, "counter_spec.rb")
      result_path = File.join(dir, "rspec.json")
      support = <<~RUBY
        class Counter
          class << self
            attr_accessor :total, :other

            def increment(value)
              raise ArgumentError, "forbidden value" if value == 7

              delta = value == true ? -3 : value
              self.total = total.to_i + delta
              self.other = other.to_i + delta
              value
            end
          end
        end

        RSpec.configure do |config|
          config.before(:each) do
            Counter.total = 10
            Counter.other = 0
          end
        end

      RUBY
      File.write(spec_path, support + source, encoding: "utf-8")
      out, err, status = Timeout.timeout(120) do
        Open3.capture3(
          { "BUNDLE_GEMFILE" => nil },
          RbConfig.ruby, "-S", "rspec", "--format", "json", "--out", result_path, spec_path,
          chdir: dir
        )
      end
      result = JSON.parse(File.read(result_path, encoding: "utf-8"))
      [result, status.exitstatus, out, err]
    end
  end

  def test_extracted_semantics_match_real_rspec_and_negative_cases_fail
    result, exit_code, out, err = run_real_rspec(POSITIVE_SOURCE)
    assert_equal 0, exit_code, "#{out}\n#{err}"
    summary = result.fetch("summary")
    assert_equal 6, summary.fetch("example_count")
    assert_equal 0, summary.fetch("failure_count")
    assert_equal 0, summary.fetch("errors_outside_of_examples_count")
    assert result.fetch("examples").all? { |example| example.fetch("status") == "passed" }

    negative_source = <<~SPEC
      RSpec.describe Counter do
        it "inverted post fails" do
          expect { Counter.increment(5) }.to change(Counter, :total).from(10).to(16)
        end

        it "inverted delta fails" do
          expect { Counter.increment(true) }.to change(Counter, :total).by(3)
        end

        it "missing expected exception fails" do
          expect { Counter.increment(5) }.to raise_error(ArgumentError)
        end

        it "unexpected exception under not_to fails" do
          expect { Counter.increment(7) }.not_to raise_error
        end
      end
    SPEC
    negative_result, negative_code, negative_out, negative_err = run_real_rspec(negative_source)
    refute_equal 0, negative_code, "#{negative_out}\n#{negative_err}"
    negative_summary = negative_result.fetch("summary")
    assert_equal 4, negative_summary.fetch("example_count")
    assert_equal 4, negative_summary.fetch("failure_count")
    assert_equal 0, negative_summary.fetch("errors_outside_of_examples_count")
    assert negative_result.fetch("examples").all? { |example| example.fetch("status") == "failed" }
  end
end
