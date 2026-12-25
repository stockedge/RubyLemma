# frozen_string_literal: true
require_relative "gen_message"
require "json"

module RailsFormal
  module GenOrdered
    module_function

    # Keep the original unique, once-only prefix format for existing evidence.
    def group(statements)
      return unless statements.size >= 3
      strict = decode(statements)
      return strict if strict
      action = statements.last
      prefix = []
      seen = {}
      statements[0...-1].map do |node|
        return unless GenMessage.call?(node, :to, :not_to, :to_not) && GenMessage.args(node).one?
        matcher = GenMessage.args(node).first
        ordered = GenMessage.call?(matcher, :ordered) && GenMessage.args(matcher).empty?
        if ordered
          return unless node.name == :to
          node = node.copy(arguments: node.arguments.copy(arguments: [matcher.receiver]))
        end
        row = GenMessage.decode([node, action])
        return unless row
        owner, key = row.fetch("target").split("#mock(", 2)
        key = JSON.parse(key.delete_suffix(")"))
        # Repeated expectations are meaningful only as distinct ordered steps.
        return if seen.key?(key) && !(ordered && seen[key])
        seen[key] = ordered
        next row unless ordered
        return unless row["relation"] == "eq" && row["expected"].positive?
        prefix << [key, row["expected"]]
        row.merge("target"=>"#{owner}#mock(#{JSON.generate(["ordered_counts", prefix])})", "expected"=>true)
      end
    end

    def decode(statements)
      return unless statements.length >= 3
      action = statements.last
      prefix = []
      statements[0...-1].map do |node|
        return unless GenMessage.call?(node, :to) && GenMessage.args(node).one?
        matcher = GenMessage.args(node).first
        return unless GenMessage.call?(matcher, :ordered) && GenMessage.args(matcher).empty?
        plain = node.copy(arguments: node.arguments.copy(arguments: [matcher.receiver]))
        row = GenMessage.decode([plain, action])
        return unless row && row["expected"] == 1 && row["relation"] == "eq"
        owner, key = row.fetch("target").split("#mock(", 2)
        key = JSON.parse(key.delete_suffix(')'))
        return if prefix.include?(key)
        prefix << key
        row.merge("target"=>"#{owner}#mock(#{JSON.generate(["ordered", prefix])})", "expected"=>true)
      end
    end
  end
end
