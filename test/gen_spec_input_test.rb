# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/gen_spec_input"

class GenSpecInputTest < Minitest::Test
  def test_rspec_it_and_example_with_locals_loops_and_probe_match_runtime
    Dir.mktmpdir do |dir|
      src = <<~'RUBY'
        RSpec.describe "loop examples" do
          it "runs a loop" do
            x = 0
            y = 0
            while x < 8
              x += 1
              next if x == 2
              break if x == 5
              y += x
            end
            expect(y).to probe(8)
          end

          example "runs another loop" do
            total = 0
            until total >= 3
              total += 1
            end
            expect(total).to probe(3)
          end
        end
      RUBY

      runner = <<~'RUBY'
        require "rspec/autorun"
        RSpec::Matchers.define :probe do |expected|
          match { |actual| actual == expected }
        end
      RUBY
      File.write(File.join(dir, "spec_helper.rb"), runner)
      spec_path = File.join(dir, "input_spec.rb")
      File.write(spec_path, src)
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "-I", dir, "-r", File.join(dir, "spec_helper.rb"), spec_path
      )

      assert status.success?, "RSpec subprocess failed:\n#{stdout}\n#{stderr}"
      proof = RailsFormal::GenSpecInput.check(src, dir, expected: [8, 3])

      assert_equal "proved", proof["status"], proof.inspect
      assert_equal 2, proof.fetch("sites").size
      wrong = RailsFormal::GenSpecInput.check(src, dir, expected: [8,4])
      assert_equal "unknown",wrong["status"]
    end
  end

  def test_same_width_changed_bytecode_is_unknown
    Dir.mktmpdir do |dir|
      src = <<~'RUBY'
        RSpec.describe "changed bytecode" do
          it("checks value") { x = 1; expect(x).to probe(1) }
        end
      RUBY
      changed = <<~'RUBY'
        RSpec.describe "changed bytecode" do
          it("checks value") { x = 2; expect(x).to probe(1) }
        end
      RUBY
      compiled = RubyVM::InstructionSequence.compile(changed)
      proof = RailsFormal::GenSpecInput.check(src, dir, compiled: compiled, expected: [1])

      assert_equal "unknown", proof["status"], proof.inspect
    end
  end

  def test_unsupported_context_is_unknown
    Dir.mktmpdir do |dir|
      src = <<~'RUBY'
        describe "unsupported top-level DSL" do
          it("checks value") { expect(external_value).to probe(1) }
        end
      RUBY
      proof = RailsFormal::GenSpecInput.check(src, dir, expected: [1])

      assert_equal "unknown", proof["status"], proof.inspect
    end
  end
end
