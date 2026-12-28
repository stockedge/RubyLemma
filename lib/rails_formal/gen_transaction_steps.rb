# frozen_string_literal: true

require_relative "gen_thread_fault"
require_relative "gen_transaction_values"

module RailsFormal
  module GenTransactionSteps
    include GenTransactionValues

    def transaction(node, depth)
      throw :unsupported if depth > 24
      throw :unsupported unless Prism::CallNode === node &&
                                node.name == :transaction &&
                                !node.safe_navigation? &&
                                node.block.is_a?(Prism::BlockNode) &&
                                node.block.parameters.nil?

      receiver = node.receiver
      throw :unsupported unless Prism::ConstantReadNode === receiver &&
                                @classes.value?(receiver.name)

      arguments = node.arguments&.arguments || []
      if depth.zero?
        throw :unsupported unless arguments.empty?
        opening = ["begin"]
        closing = ["commit"]
      elsif arguments.empty?
        opening = []
        closing = []
      else
        throw :unsupported unless arguments.length == 1 &&
                                  Prism::KeywordHashNode === arguments.first
        pairs = arguments.first.elements
        throw :unsupported unless pairs.length == 1 &&
                                  Prism::AssocNode === pairs.first &&
                                  Prism::SymbolNode === pairs.first.key &&
                                  pairs.first.key.unescaped == "requires_new" &&
                                  Prism::TrueNode === pairs.first.value
        opening = ["savepoint"]
        closing = ["release"]
      end

      @ops << opening unless opening.empty?
      statements = node.block.body
      throw :unsupported unless Prism::StatementsNode === statements
      statements.body.each { |statement| transaction_statement(statement, depth + 1) }
      @values.delete_if { |(scope, _), _| scope == depth + 1 }
      @ops << closing unless closing.empty?
    end

    def transaction_statement(node, depth)
      return bind_value(node, depth) if Prism::LocalVariableWriteNode === node
      throw :unsupported unless node.is_a?(Prism::CallNode)
      throw :unsupported if node.safe_navigation?
      return transaction(node, depth) if node.name == :transaction
      throw :unsupported if node.block

      args = node.arguments&.arguments || []

      if node.name == :raise &&
         node.receiver.nil? &&
         args.length == 1 &&
         args.first.is_a?(Prism::ConstantReadNode) &&
         GenThreadFault::CLASSES.include?(args.first.name.to_s)
        @ops << ["raise", args.first.name.to_s]
        return
      end

      throw :unsupported unless %i[increment! decrement!].include?(node.name)
      throw :unsupported unless node.receiver.is_a?(Prism::LocalVariableReadNode)
      throw :unsupported unless node.receiver.depth == depth
      throw :unsupported unless args.length.between?(1, 2)
      throw :unsupported unless args.first.is_a?(Prism::SymbolNode)

      key = "#{node.receiver.name}.#{args.first.unescaped}"
      throw :unsupported unless @db.key?(key)

      delta = args.length == 2 ? amount(args.last, depth) : GenTransactionExpr.literal(1)
      delta = -delta if node.name == :decrement!
      @current[key] += delta
      throw :unsupported if @current[key].bit_length > 1024
      @deltas << delta.tree
      @ops << ["db_add", key, delta.value]
    end
  end
end
