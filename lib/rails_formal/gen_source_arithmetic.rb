# frozen_string_literal: true
require "prism"
require_relative "gen_audit"

module RailsFormal
  module GenSourceArithmetic
    module_function

    PRELUDE = <<~LEAN
      def sourcePos (x : Option Int) := x
      def sourceNeg (x : Option Int) := x.map Neg.neg
      def sourceAdd (x y : Option Int) : Option Int := do return (← x) + (← y)
      def sourceSub (x y : Option Int) : Option Int := do return (← x) - (← y)
      def sourceMul (x y : Option Int) : Option Int := do return (← x) * (← y)
      def sourceDiv (x y : Option Int) : Option Int := do
        let d ← y
        if d = 0 then none else return Int.fdiv (← x) d
      def sourceMod (x y : Option Int) : Option Int := do
        let d ← y
        if d = 0 then none else return Int.fmod (← x) d
    LEAN

    def claim(index,nodes,bindings,values)
      return unless Integer === index && index >= 0 && nodes.size == values.size && !nodes.empty?
      nodes.each_with_index.map do |node,j|
        expr = term(node,bindings)
        return unless expr && Integer === values[j]
        "theorem sourceInput#{index}_#{j} : (#{expr} : Option Int) = some (#{values[j]}) := by decide\n"
      end.join
    end

    def term(node, bindings, depth = 0, work = [0])
      return nil if depth >= 96 || (work[0] += 1) > 512

      case node
      when Prism::IntegerNode
        value = node.value
        return nil unless value.bit_length <= 4096

        "some (#{value})"
      when Prism::ParenthesesNode
        return nil unless Prism::StatementsNode === node.body && node.body.body.one?

        term(node.body.body.first, bindings, depth + 1, work)
      when Prism::CallNode
        return nil if node.safe_navigation? || node.block

        args = node.arguments&.arguments || []
        unless node.receiver
          return nil unless args.empty?

          return term(bindings[node.name], bindings, depth + 1, work)
        end

        left = term(node.receiver, bindings, depth + 1, work)
        return nil unless left

        if args.empty?
          helper = { :+@ => "sourcePos", :-@ => "sourceNeg" }[node.name]
          return nil unless helper

          return "#{helper} (#{left})"
        end

        return nil unless args.one?

        right = term(args.first, bindings, depth + 1, work)
        return nil unless right

        helper = {
          :+ => "sourceAdd",
          :- => "sourceSub",
          :* => "sourceMul",
          :/ => "sourceDiv",
          :% => "sourceMod"
        }[node.name]
        return nil unless helper

        "#{helper} (#{left}) (#{right})"
      else
        nil
      end
    end
  end
end
