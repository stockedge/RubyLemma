# frozen_string_literal: true
require_relative "gen_effect_matcher"

module RailsFormal
  module GenCompound
    module_function

    def decode(node, positive:)
      return unless Prism::CallNode === node
      unless %i[and &].include?(node.name)
        leaf = GenEffectMatcher.decode(node, positive: positive)
        return leaf && [leaf]
      end
      return unless positive && !node.block && !node.safe_navigation? && node.arguments&.arguments&.one?
      left = decode(node.receiver, positive: true)
      right = decode(node.arguments.arguments.first, positive: true)
      left + right if left && right
    end
  end
end
