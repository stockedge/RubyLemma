# frozen_string_literal: true

require "prism"
require "json"

module RailsFormal
  module GenMessage
    module_function

    def call?(n, *names)
      Prism::CallNode === n && !n.block && !n.safe_navigation? && (names.empty? || names.include?(n.name))
    end

    def args(n)
      n.arguments&.arguments || []
    end

    def constant(n)
      n.full_name if Prism::ConstantReadNode === n || Prism::ConstantPathNode === n
    end

    def decode(statements)
      return unless [2, 3].include?(statements.size)
      spy = statements.size == 3
      action = statements[1]
      assertion = spy ? statements.last : statements.first
      return unless call?(action) && (owner = constant(action.receiver))
      input = args(action).map { |v| primitive(v) }
      return if input.empty? || input.include?(nil)
      return unless call?(assertion, :to, :not_to, :to_not) && args(assertion).one?
      expect = assertion.receiver
      return unless call?(expect, :expect) && !expect.receiver && args(expect).one?
      sink = constant(args(expect).first)
      return unless sink
      matcher = args(assertion).first
      count, relation = 1, "eq"
      positive = assertion.name == :to
      if call?(matcher, :once, :twice, :thrice)
        return unless positive && args(matcher).empty?
        count = {once: 1, twice: 2, thrice: 3}.fetch(matcher.name)
        matcher = matcher.receiver
      elsif call?(matcher, :times)
        return unless positive && args(matcher).empty?
        bound = matcher.receiver
        return unless call?(bound, :exactly, :at_least, :at_most) && args(bound).one?
        count = primitive(args(bound).first)
        return unless Integer === count && count.positive?
        relation = {exactly: "eq", at_least: "ge", at_most: "le"}.fetch(bound.name)
        matcher = bound.receiver
      end
      params = nil
      if call?(matcher, :with)
        return if args(matcher).empty?
        params = args(matcher).map { |v| literal(v) }
        return if params.include?(nil)
        matcher = matcher.receiver
      end
      return unless call?(matcher, spy ? :have_received : :receive) && !matcher.receiver && args(matcher).one?
      name = args(matcher).first
      return unless Prism::SymbolNode === name
      return if spy && !stub?(statements.first, sink, name.unescaped)
      key = JSON.generate([sink, name.unescaped, params])
      {"target"=>"#{owner}.#{action.name}#mock(#{key})", "input"=>input,
       "expected"=>positive ? count : 0, "positive"=>true, "relation"=>relation,
       "line"=>assertion.location.start_line}
    rescue Prism::ConstantPathNode::DynamicPartsInConstantPathError, Prism::ConstantPathNode::ErrorRecoveryNodesInConstantPathError
      nil
    end

    def stub?(n, sink, method)
      return false unless call?(n, :to) && args(n).one?
      allow = n.receiver
      return false unless call?(allow, :allow) && !allow.receiver && args(allow).one? && constant(args(allow).first) == sink
      receive = args(n).first
      call?(receive, :receive) && !receive.receiver && args(receive).one? &&
        Prism::SymbolNode === args(receive).first && args(receive).first.unescaped == method
    end

    def primitive(node)
      case node
      when Prism::IntegerNode then node.value
      when Prism::TrueNode then true
      when Prism::FalseNode then false
      end
    end

    def literal(node)
      case node
      when Prism::StringNode then ["string", node.unescaped]
      when Prism::SymbolNode then ["symbol", node.unescaped]
      when Prism::NilNode then ["nil"]
      else primitive(node)
      end
    end
  end
end
