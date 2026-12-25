# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/predicate_rules"

class PredicatePartitionDifferentialTest < Minitest::Test
  def tree(depth)
    return @random.rand(2).zero? if depth.zero?

    index = @random.rand(3)
    cut = [nil, @random.rand(-3..3), ["", "_", "admin", "運用"].sample(random: @random)][index]
    { "index" => index, "cut" => cut, "yes" => tree(depth - 1), "no" => tree(depth - 1) }
  end

  def oracle(node, input)
    return node unless node.is_a?(Hash)

    matches = case node.fetch("index")
              when 0 then input[0] == true
              when 1 then input[1] < node.fetch("cut") + 1
              when 2 then input[2].eql?(node.fetch("cut"))
              end
    oracle(node.fetch(matches ? "yes" : "no"), input)
  end

  def test_witness_search_matches_exhaustive_cells
    @random = Random.new(7411)
    points = [true, false].product((-4..4).to_a, ["", "_", "admin", "運用", "other"])
    200.times do |i|
      a = tree(4)
      b = i.even? ? tree(4) : { "index" => 0, "cut" => nil, "yes" => a, "no" => a }
      expected = points.any? { |input| oracle(a, input) != oracle(b, input) }
      witness = RailsFormal::PredicateRules.difference(a, b, %w[boolean integer string])
      assert_equal expected, !witness.nil?, "trial #{i}"
      refute_equal oracle(a, witness), oracle(b, witness) if witness
    end
  end

  def order_tree(depth)
    return @random.rand(2).zero? if depth.zero?

    i = @random.rand(3)
    cut = @random.rand(3).zero? ? @random.rand(-2..2) : { "argument" => @random.rand(3) }
    { "index" => i, "cut" => cut, "yes" => order_tree(depth - 1), "no" => order_tree(depth - 1) }
  end

  def order_oracle(tree, input)
    return tree unless tree.is_a?(Hash)

    right = tree["cut"]
    right = input.fetch(right["argument"]) if right.is_a?(Hash)
    branch = input.fetch(tree["index"]) > right ? "no" : "yes"
    order_oracle(tree.fetch(branch), input)
  end

  def test_pair_paths_and_integer_bounds_against_exhaustive_small_orders
    @random = Random.new(481)
    points = (-5..5).to_a.repeated_permutation(3).to_a
    100.times do |i|
      a = order_tree(3)
      b = i.even? ? order_tree(3) : { "index" => 1, "cut" => { "argument" => 2 }, "yes" => a, "no" => a }
      expected = points.any? { |point| order_oracle(a, point) != order_oracle(b, point) }
      witness = RailsFormal::PredicateRules.difference(a, b, %w[integer integer integer])
      assert_equal expected, !witness.nil?, "trial #{i}"
      refute_equal order_oracle(a, witness), order_oracle(b, witness) if witness
    end
  end
end
