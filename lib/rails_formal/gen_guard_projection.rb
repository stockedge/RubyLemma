# frozen_string_literal: true

require "json"

module RailsFormal
  # Parse only the operator/literal sequence emitted by GenStringCandidates.
  module GenGuardProjection
    def self.parse(key)
      name,*steps = key.split(" | ",-1)
      return if !name || name.empty? || steps.size > 192
      operations = steps.map do |step|
        match = %r{\A([+*/%]) (-?\d{1,310})\z}.match(step)
        return unless match
        op = match[1].to_sym
        n = Integer(match[2],10)
        return if n.bit_length > 1024 || (n.zero? && [:/,:%].include?(op))
        [op,n]
      end
      [name,operations]
    end

    def self.tree(key)
      if key.start_with?("expr:")
        return if key.bytesize > 16_384
        node = JSON.parse(key.delete_prefix("expr:"),max_nesting:66)
        return node if Array === node && valid?(node)
        return
      end
      name,operations = parse(key)
      return unless operations
      operations.reduce(name) { |x,(op,n)| [op.to_s,x,n] }
    rescue JSON::ParserError
      nil
    end

    def self.valid?(node)
      case node
      when Integer then node.bit_length <= 1024
      when String then !node.empty? && !node.match?(/[[:space:]:|]/)
      when Array
        op,l,r = node
        return node.length == 2 && valid?(l) if %w[abs succ next pred ~ +@ -@].include?(op)
        node.length == 3 && %w[+ - * / %].include?(op) &&
          (!%w[/ %].include?(op) || (Integer === r && !r.zero?)) &&
          valid?(l) && valid?(r)
      else false
      end
    end

    def self.references?(node,name)
      return node == name unless Array === node
      references?(node[1],name) || references?(node[2],name)
    end

    def self.lean(node,&input)
      return input.call(node) if String === node
      return "(#{node} : Int)" if Integer === node
      op,l,r = node
      x = lean(l,&input)
      return "(#{x} #{op == 'pred' ? '-' : '+'} (1 : Int))" if %w[succ next pred].include?(op)
      return x if op == "+@"
      return "(-#{x})" if op == "-@"
      return "(-#{x} - (1 : Int))" if op == "~"
      return "(Int.ofNat (Int.natAbs #{x}))" if op == "abs"
      if ["/","%"].include?(op) && r.negative?
        term = "((-#{x}) #{op} (#{r.abs} : Int))"
        op == "%" ? "(-#{term})" : term
      else
        "(#{x} #{op} #{lean(r,&input)})"
      end
    end
  end
end
