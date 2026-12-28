# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/gen_spec_observation"

class GenSpecObservationTest < Minitest::Test
  def test_same_line_examples_with_distinct_inputs_are_proved_in_source_order
    Dir.mktmpdir do |dir|
      path = File.join(dir, "observation_spec.rb")
      File.write(path, <<~'RUBY')
        RSpec.describe "observations" do
          it("first") { expect(1).to eq(1) }; it("second") { expect(2).to eq(2) }
        end
      RUBY

      result = RailsFormal::GenSpecObservation.check(path, dir, seed: 42)

      assert_equal "proved", result["status"], result.inspect
      assert_equal [1, 2], result["inputs"]
    end
  end

  def test_forced_reverse_order_and_loop_inputs
    Dir.mktmpdir do |dir|
      path = File.join(dir,"reverse_spec.rb")
      File.binwrite(path, <<~'RUBY')
        RSpec.configure { |c| c.register_ordering(:backwards) { |items| items.reverse } }
        RSpec.describe "reverse", order: :backwards do
          it { x=0; while x<5; x+=1; break if x==3; end; expect(x).to eq(3) }
          it { expect(7).to eq(7) }
        end
      RUBY
      result = RailsFormal::GenSpecObservation.check(path,dir)
      assert_equal "proved",result["status"],result.inspect
      assert_equal [3,7],result["inputs"]
      assert_equal result["sites"].map { |s| s["location"] }.reverse,result["execution_order"]
    end
  end

  def test_skipped_example_is_not_proved
    Dir.mktmpdir do |dir|
      path = File.join(dir, "observation_spec.rb")
      File.write(path, <<~'RUBY')
        RSpec.describe "observations" do
          it("skipped", skip: true) { expect(1).to eq(1) }
        end
      RUBY

      result = RailsFormal::GenSpecObservation.check(path, dir, seed: 42)

      refute_equal "proved", result["status"]
    end
  end

  def test_repeated_expectation_from_hook_is_not_proved
    Dir.mktmpdir do |dir|
      path = File.join(dir, "observation_spec.rb")
      File.write(path, <<~'RUBY')
        RSpec.describe "observations" do
          before { expect(99).to eq(99) }
          it("example") { expect(1).to eq(1) }
        end
      RUBY

      result = RailsFormal::GenSpecObservation.check(path, dir, seed: 42)

      refute_equal "proved", result["status"]
    end
  end

  def test_randomized_order_does_not_change_source_order_inputs
    Dir.mktmpdir do |dir|
      path = File.join(dir, "observation_spec.rb")
      File.write(path, <<~'RUBY')
        RSpec.configure { |config| config.order = :random }
        RSpec.describe "observations" do
          it("first") { expect(10).to eq(10) }
          it("second") { expect(20).to eq(20) }
          it("third") { expect(30).to eq(30) }
        end
      RUBY

      result = RailsFormal::GenSpecObservation.check(path, dir, seed: 42)

      assert_equal "proved", result["status"], result.inspect
      assert_equal [10, 20, 30], result["inputs"]
    end
  end
end
