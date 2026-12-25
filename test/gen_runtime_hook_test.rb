# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"

class GenRuntimeHookTest < Minitest::Test
  RUBY = RbConfig.ruby
  HOOK = File.expand_path("../lib/rails_formal/gen_runtime_hook.rb", __dir__)

  def run_rspec(dir, spec_path, extra_env = {})
    out_path = File.join(dir, "runtime.json")
    env = {"GEN_RUNTIME_OUT" => out_path}.merge(extra_env)
    stdout, stderr, status = Open3.capture3(
      env, RUBY, "-S", "rspec", "--no-color", "--require", HOOK, spec_path, chdir: dir
    )
    data = File.file?(out_path) ? JSON.parse(File.read(out_path, encoding: "UTF-8")) : nil
    [status, stdout, stderr, data]
  end

  def test_real_subprocess_captures_executed_examples_and_dynamic_arguments
    Dir.mktmpdir("gen-runtime-hook") do |dir|
      Dir.mkdir(File.join(dir, "spec"))
      Dir.mkdir(File.join(dir, "spec", "support"))
      File.write(File.join(dir, "spec", "support", "shared_examples.rb"), <<~'RUBY', encoding: "UTF-8")
        RSpec.shared_examples "with_offset" do |offset|
          let(:base) { offset }

          it "captures values from a shared example" do
            expect(RuntimeCalc.add(base, 5)).to eq(offset + 5)
          end
        end
      RUBY
      File.write(File.join(dir, "spec", "runtime_spec.rb"), <<~'RUBY', encoding: "UTF-8")
        require_relative "support/shared_examples"

        class RuntimeCalc
          class << self
            attr_accessor :calls, :raise_on_call

            def add(a, b)
              self.calls += 1
              a + b
            end

            def echo(value)
              self.calls += 1
              value
            end
          end
        end
        RuntimeCalc.calls = 0

        RSpec.describe RuntimeCalc do
          let(:left) { 7 }

          it "captures a let argument without re-evaluating it" do
            before = RuntimeCalc.calls
            expect(RuntimeCalc.add(left, 2)).to eq(9)
            count = RuntimeCalc.calls - before
            File.write(ENV.fetch("CALL_COUNT_OUT"), count.to_s) if ENV["CALL_COUNT_OUT"]
          end

          it "captures every iteration from a loop" do
            [1, 2].each do |n|
              expect(RuntimeCalc.add(n, 10)).to eq(n + 10)
            end
          end

          it "captures negative expectations" do
            expect(RuntimeCalc.add(1, 1)).not_to eq(3)
          end

          it "keeps matcher.expected as the oracle on failure" do
            expect(RuntimeCalc.add(2, 2)).to eq(5)
          end

          xit "records pending examples" do
            expect(RuntimeCalc.add(1, 1)).to eq(2)
          end

          it "marks unsupported matchers without inventing assertions" do
            expect(RuntimeCalc.add(1, 2)).to be > 0
          end

          it "marks non Int Bool values unsupported" do
            expect(RuntimeCalc.echo("text")).to eq("text")
          end

          it_behaves_like "with_offset", 3
        end
      RUBY

      call_count_path = File.join(dir, "call_count.txt")
      status, stdout, stderr, data = run_rspec(
        dir, "spec/runtime_spec.rb", "CALL_COUNT_OUT" => call_count_path
      )

      refute status.success?, "expected the deliberate failing example to fail\n#{stdout}\n#{stderr}"
      assert_equal "1", File.read(call_count_path), "hook must not re-evaluate target arguments"
      refute_nil data, "hook must write GEN_RUNTIME_OUT\n#{stdout}\n#{stderr}"
      assert_kind_of Array, data["examples"]

      examples = data["examples"]
      assert_equal 8, examples.length
      examples.each do |example|
        assert_kind_of String, example["id"]
        refute_empty example["id"]
        assert_kind_of String, example["path"]
        assert_kind_of Integer, example["line"]
        assert_includes %w[passed failed pending], example["status"]
        assert_kind_of Array, example["assertions"]
        assert_kind_of Array, example["issues"]
      end

      passed = examples.find { |e| e["status"] == "passed" && e["assertions"].any? { |a| a["input"] == [7, 2] } }
      refute_nil passed, examples.inspect
      assertion = passed["assertions"].first
      assert_equal "RuntimeCalc.add", assertion["target"]
      assert_equal [7, 2], assertion["input"]
      assert_equal 9, assertion["expected"]
      assert_equal true, assertion["positive"]
      assert_equal 9, assertion["actual"]
      assert_kind_of Integer, assertion["line"]

      loop_example = examples.find { |e| e["assertions"].size == 2 && e["assertions"].all? { |a| a["input"].last == 10 } }
      refute_nil loop_example, examples.inspect
      assert_equal [[1, 10], [2, 10]], loop_example["assertions"].map { |a| a["input"] }

      negative = examples.find { |e| e["assertions"].any? { |a| a["positive"] == false } }
      refute_nil negative
      negative_assertion = negative["assertions"].first
      assert_equal [1, 1], negative_assertion["input"]
      assert_equal 3, negative_assertion["expected"]
      assert_equal 2, negative_assertion["actual"]

      shared = examples.find { |e| e["assertions"].any? { |a| a["input"] == [3, 5] } }
      refute_nil shared, examples.inspect
      assert_equal 8, shared["assertions"].first["expected"]
      assert_equal 8, shared["assertions"].first["actual"]

      failed = examples.find { |e| e["status"] == "failed" }
      refute_nil failed
      assert_equal 5, failed["assertions"].first["expected"]
      assert_equal 4, failed["assertions"].first["actual"]

      pending = examples.find { |e| e["status"] == "pending" }
      refute_nil pending
      assert_empty pending["assertions"]

      unsupported_matcher = examples.find { |e| e["issues"].any? { |i| i.include?("matcher") } }
      refute_nil unsupported_matcher, examples.inspect
      assert_empty unsupported_matcher["assertions"]

      unsupported_type = examples.find { |e| e["issues"].any? { |i| i.include?("Int") || i.include?("Bool") } }
      refute_nil unsupported_type, examples.inspect
      assert_empty unsupported_type["assertions"]
    end
  end

  def test_ambiguous_and_non_simple_targets_fail_closed
    Dir.mktmpdir("gen-runtime-hook-negative") do |dir|
      Dir.mkdir(File.join(dir, "spec"))
      File.write(File.join(dir, "spec", "ambiguous_spec.rb"), <<~'RUBY', encoding: "UTF-8")
        class AmbiguousCalc
          def self.add(a, b)
            a + b
          end
        end

        RSpec.describe AmbiguousCalc do
          it "fails closed when nested same-target calls are ambiguous" do
            expect(AmbiguousCalc.add(AmbiguousCalc.add(1, 1), 2)).to eq(4)
          end

          it "fails closed for a non-simple target expression" do
            expect([AmbiguousCalc.add(2, 3)].first).to eq(5)
          end
        end
      RUBY

      status, stdout, stderr, data = run_rspec(dir, "spec/ambiguous_spec.rb")
      assert status.success?, "#{stdout}\n#{stderr}"
      refute_nil data, "#{stdout}\n#{stderr}"
      examples = data.fetch("examples")
      assert_equal 2, examples.length
      examples.each do |example|
        assert_empty example["assertions"], example.inspect
        refute_empty example["issues"], example.inspect
      end
    end
  end
end
