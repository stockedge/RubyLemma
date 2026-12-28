# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/gen_argument_preservation"

class GenArgumentPreservationTest < Minitest::Test
  def test_preserves_rspec_expression_with_locals_multiple_arguments_and_negative_divisor
    source = <<~RUBY
      RSpec.describe "arithmetic" do
        it "preserves operand order" do
          left = 17
          right = 5
          expect(left).to probe(left - right, right / -2)
        end
      end
    RUBY

    Dir.mktmpdir("gen-argument-preservation") do |dir|
      proof = RailsFormal::GenArgumentPreservation.check(source, dir)

      assert_equal "proved", proof["status"],proof.inspect
      assert File.file?(File.join(dir,proof["file"]))
    end
  end

  def test_rejects_generated_lean_mutation_from_sub_to_add
    source = <<~RUBY
      RSpec.describe "arithmetic" do
        it "preserves operand order" do
          left = 17
          right = 5
          expect(left).to probe(left - right, right / -2)
        end
      end
    RUBY

    Dir.mktmpdir("gen-argument-mutation") do |dir|
      proof = RailsFormal::GenArgumentPreservation.check(source, dir)

      assert_equal "proved", proof["status"],proof.inspect
      lean_file = File.join(dir,proof["file"])
      original = File.read(lean_file)
      mutated = original.sub(".binary .sub", ".binary .add")
      refute_equal original, mutated, "generated Lean must contain the subtraction opcode"
      result = RailsFormal::GenAudit.verify(dir,"changed.lean",mutated)
      assert_equal "unknown",result["status"]
      assert_includes result["diagnostic"],"is false"
    end
  end

  def test_unsupported_does_not_pass
    Dir.mktmpdir do |dir|
      ["it { expect(1).to probe(foo) }","it { expect(2).to probe(2**5) }",""].each do |src|
        assert_equal "unknown",RailsFormal::GenArgumentPreservation.check(src,dir)["status"]
      end
    end
  end
end
