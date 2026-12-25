# frozen_string_literal: true
require "prism"

module RailsFormal
  # Preserve the complete Boolean tree over ONE integer output.
  module GenLogical
    module_function

    OPS = {and: "and", or: "or", :& => "and", :| => "or"}.freeze
    ORDER = {:< => "lt", :<= => "le", :> => "gt", :>= => "ge"}.freeze
    ZERO = {be_positive: "gt", be_negative: "lt", be_zero: "eq"}.freeze
    Y = {"op"=>"var", "name"=>"y"}.freeze

    def expression(op, *args)
      {"op"=>op, "args"=>args} if args.none?(&:nil?)
    end

    def literal(n)
      {"op"=>"const", "value"=>n} if Integer === n
    end

    def relation(op, n, upper = nil)
      bound = literal(n)
      case op
      when "eq", "lt", "le" then expression(op, Y, bound)
      when "ge", "gt" then expression(op == "ge" ? "le" : "lt", bound, Y)
      when "between_inclusive", "between_exclusive"
        cmp = op == "between_inclusive" ? "le" : "lt"
        expression("and", expression(cmp, bound, Y), expression(cmp, Y, literal(upper)))
      end
    end

    def parity(name)
      even = expression("eq", expression("mul", expression("div", Y, literal(2)), literal(2)), Y)
      name == :be_even ? even : expression("not", even)
    end

    def unwrap(node)
      while Prism::ParenthesesNode === node
        return unless Prism::StatementsNode === node.body && node.body.body.one?
        node = node.body.body.first
      end
      node
    end

    def decode(node, nested: false)
      node = unwrap(node)
      return unless Prism::CallNode === node && !node.block && !node.safe_navigation?
      args = node.arguments&.arguments || []
      if (op = OPS[node.name])
        return unless args.one? && node.receiver
        return expression(op, decode(node.receiver, nested: true), decode(args.first, nested: true))
      end
      return unless nested || %i[be_even be_odd].include?(node.name)
      if (op = ORDER[node.name])
        base = unwrap(node.receiver)
        return unless Prism::CallNode === base && base.name == :be && !base.receiver && !base.arguments && !base.block
        return relation(op, args.first.value) if args.one? && Prism::IntegerNode === args.first
        return
      end
      mode = :inclusive
      if %i[inclusive exclusive].include?(node.name)
        return unless args.empty?
        mode = node.name
        node = unwrap(node.receiver)
        return unless Prism::CallNode === node && node.name == :be_between && !node.block && !node.safe_navigation?
        args = node.arguments&.arguments || []
      end
      return if node.receiver
      return unless args.all? { |a| Prism::IntegerNode === a }
      case node.name
      when :eq then relation("eq", args.first.value) if args.one?
      when :be_between then relation("between_#{mode}", *args.map(&:value)) if args.size == 2
      when :be_even, :be_odd then parity(node.name) if args.empty?
      else relation(ZERO[node.name], 0) if args.empty?
      end
    end
  end
end
