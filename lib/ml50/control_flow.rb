# frozen_string_literal: true

require "prism"

module ML50
  # Integer locals and comparisons over two parameters. No path here evaluates
  # Ruby source. The separate replay runs only the repository's fixtures.
  class ControlFlow
    class Unsupported < ArgumentError; end
    attr_reader :guard, :body, :post

    def initialize(source)
      parsed = Prism.parse(source)
      reject(parsed.value) unless parsed.success?
      root = parsed.value.statements.body
      fn = root.first
      unless root.size == 1 && fn.is_a?(Prism::DefNode) && fn.name == :evaluate &&
             !fn.receiver && fn.parameters&.slice == "x, y" && fn.body.is_a?(Prism::StatementsNode)
        reject(fn)
      end
      loop_node, result = fn.body.body
      unless fn.body.body.size == 2 && loop_node.is_a?(Prism::WhileNode) &&
             loop_node.closing_loc && loop_node.keyword_loc.start_offset == loop_node.location.start_offset
        reject(loop_node)
      end
      @guard = condition(loop_node.predicate)
      @body = statements(loop_node.statements, "(.back)")
      @post = arithmetic(result)
    end

    def lean
      "runSSA #{guard} #{body} #{post}"
    end

    private

    def reject(node)
      raise Unsupported, "unsupported scalar CFG node #{node&.type} at line #{node&.location&.start_line}"
    end

    def local(node)
      reject(node) unless %i[x y].include?(node.name) && node.depth.zero?
      ".#{node.name}"
    end

    def operator(node, operations)
      unless node.is_a?(Prism::CallNode) && node.receiver && !node.call_operator_loc && !node.block &&
             node.arguments&.arguments&.length == 1 && operations.key?(node.name)
        reject(node)
      end
      lhs = arithmetic(node.receiver)
      rhs = arithmetic(node.arguments.arguments.first)
      "(.#{operations.fetch(node.name)} #{lhs} #{rhs})"
    end

    def arithmetic(node)
      case node
      when Prism::LocalVariableReadNode then "(.ref #{local(node)})"
      when Prism::IntegerNode then "(.lit (#{node.value}))"
      else operator(node, :+ => "add", :- => "sub")
      end
    end

    def condition(node)
      return "(.always)" if node.is_a?(Prism::TrueNode)
      operator(node, :< => "lt", :== => "eq")
    end

    def statements(block, continuation)
      return continuation unless block
      block.body.reverse_each.reduce(continuation) do |rest, node|
        case node
        when Prism::LocalVariableWriteNode
          "(.set #{local(node)} #{arithmetic(node.value)} #{rest})"
        when Prism::IfNode
          # Restrict the branch to one terminal arm, avoiding exponential
          # duplication of the fallthrough continuation.
          arm = node.statements&.body
          reject(node) unless !node.subsequent && arm&.size == 1 &&
                              [Prism::BreakNode, Prism::ReturnNode].include?(arm.first.class)
          "(.branch #{condition(node.predicate)} #{statements(node.statements, rest)} #{rest})"
        when Prism::BreakNode
          reject(node) if node.arguments
          "(.stop)"
        when Prism::ReturnNode
          args = node.arguments&.arguments
          reject(node) unless args&.size == 1
          "(.ret #{arithmetic(args.first)})"
        else reject(node)
        end
      end
    end
  end
end
