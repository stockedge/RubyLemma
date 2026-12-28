require_relative "gen_transaction_expr"

module RailsFormal
  module GenTransactionValues
    def bind_value(node, depth)
      throw :unsupported unless node.is_a?(Prism::LocalVariableWriteNode)

      scope = depth - node.depth
      throw :unsupported if scope.negative?
      throw :unsupported if @classes.key?(node.name.to_s)

      @values[[scope, node.name]] = amount(node.value, depth)
    end

    def amount(node, depth, level = 0)
      throw :unsupported if level > 24

      value =
        case node
        when Prism::IntegerNode
          GenTransactionExpr.literal(node.value)
        when Prism::LocalVariableReadNode
          scope = depth - node.depth
          throw :unsupported if scope.negative?

          @values.fetch([scope, node.name]) { throw :unsupported }
        when Prism::ParenthesesNode
          statements = node.body&.body
          throw :unsupported unless statements&.length == 1

          amount(statements.first, depth, level + 1)
        when Prism::CallNode
          throw :unsupported if node.block || node.safe_navigation?

          args = node.arguments&.arguments || []
          receiver = node.receiver

          if receiver && args.empty? && %i[-@ +@].include?(node.name)
            value = amount(receiver, depth, level + 1)
            node.name == :-@ ? -value : value
          elsif %i[+ - *].include?(node.name) && args.length == 1 && receiver
            left = amount(receiver, depth, level + 1)
            right = amount(args.first, depth, level + 1)

            case node.name
            when :+
              left + right
            when :-
              left - right
            when :*
              left * right
            end
          elsif args.empty?
            if receiver.is_a?(Prism::CallNode)
              throw :unsupported unless receiver.name == :reload && !receiver.safe_navigation? && !receiver.block && !receiver.arguments
              receiver = receiver.receiver
            end
            throw :unsupported unless receiver.is_a?(Prism::LocalVariableReadNode) && receiver.depth == depth
            @current.fetch("#{receiver.name}.#{node.name}") { throw :unsupported }
          else
            throw :unsupported
          end
        else
          throw :unsupported
        end

      throw :unsupported if value.bit_length > 1024

      value
    end
  end
end
