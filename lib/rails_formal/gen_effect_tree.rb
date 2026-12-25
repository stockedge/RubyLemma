# frozen_string_literal: true
require "json"
require_relative "gen_logical"
require_relative "gen_effect_matcher"

module RailsFormal
  module GenEffectTree
    module_function

    # A passing disjunction tells us nothing about either branch in isolation.
    def decode(node)
      tree = parse(node)
      return unless Array === tree && disjunction?(tree)
      [{"suffix"=>"#effects(#{JSON.generate(tree)})", "expected"=>true, "tree"=>tree}]
    end

    def disjunction?(tree)
      Array === tree && (tree.first == "or" || disjunction?(tree[1]) || disjunction?(tree[2]))
    end

    def parse(node)
      node = GenLogical.unwrap(node)
      return unless Prism::CallNode === node && !node.safe_navigation?
      op = GenLogical::OPS[node.name]
      return GenEffectMatcher.decode(node, positive: true) unless op
      return if node.block || !node.arguments&.arguments&.one?
      left = parse(node.receiver)
      right = parse(node.arguments.arguments.first)
      [op, left, right] if left && right
    end
  end
end
