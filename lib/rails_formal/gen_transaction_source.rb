# frozen_string_literal: true

require_relative "gen_transaction_steps"

module RailsFormal
  class GenTransactionSource
    include GenTransactionSteps

    attr_reader :deltas

    def initialize
      @db = {}
      @current = {}
      @values = {}
      @classes = {}
      @deltas = []
      @ops = []
      @expected = {}
    end

    def expressions
      return nil if @ops.any? { |command| command.first == "raise" }

      @current.transform_values(&:tree)
    end

    def extract(body)
      catch(:unsupported) do
        throw :unsupported unless Prism::StatementsNode === body

        phase = :creates
        body.body.each do |node|
          if phase != :expectations && Prism::LocalVariableWriteNode === node && !(Prism::CallNode === node.value && node.value.name == :create!)
            bind_value(node, 0)
            next
          end

          if phase == :creates && create_statement?(node)
            extract_create(node)
          elsif phase == :creates && transaction_statement?(node)
            throw :unsupported if @classes.empty?
            phase = :transactions
            transaction(node, 0)
          elsif phase == :transactions && transaction_statement?(node)
            transaction(node, 0)
          elsif (phase == :creates || phase == :transactions) && expectation_statement?(node)
            throw :unsupported if @ops.empty?
            phase = :expectations
            extract_expectation(node)
          elsif phase == :expectations && expectation_statement?(node)
            extract_expectation(node)
          else
            throw :unsupported
          end
        end

        throw :unsupported if @classes.empty? || @ops.empty? || @expected.empty?
        {
          "threads" => [@ops],
          "db" => @db,
          "final" => { "db" => @expected }
        }
      end
    end

    def call(node, name, arity)
      throw :unsupported unless Prism::CallNode === node
      throw :unsupported unless node.name == name
      throw :unsupported if node.safe_navigation? || node.block
      arguments = node.arguments&.arguments || []
      throw :unsupported unless arguments.length == arity
      arguments
    end

    private

    def create_statement?(node)
      Prism::LocalVariableWriteNode === node
    end

    def transaction_statement?(node)
      Prism::CallNode === node && node.name == :transaction
    end

    def expectation_statement?(node)
      Prism::CallNode === node && node.name == :to
    end

    def extract_create(node)
      throw :unsupported unless node.depth.zero?
      local_name = node.name.to_s
      throw :unsupported if @classes.key?(local_name)
      throw :unsupported if @values.key?([0, node.name])
      value = node.value
      arguments = call(value, :create!, 1)
      klass = value.receiver
      throw :unsupported unless Prism::ConstantReadNode === klass
      throw :unsupported unless Prism::KeywordHashNode === arguments[0]

      fields = {}
      arguments[0].elements.each do |pair|
        throw :unsupported unless Prism::AssocNode === pair
        key = pair.key
        val = pair.value
        throw :unsupported unless Prism::SymbolNode === key
        throw :unsupported unless Prism::IntegerNode === val
        field = key.unescaped.to_s
        throw :unsupported if fields.key?(field)
        fields[field] = val.value
      end

      throw :unsupported if fields.empty?
      @classes[local_name] = klass.name
      fields.each do |field, number|
        key = "#{local_name}.#{field}"
        @db[key] = number
        @current[key] = GenTransactionExpr.input(number, @db.size - 1)
      end
    end

    def extract_expectation(node)
      matcher = call(node, :to, 1).first
      value = call(matcher, :eq, 1).first
      actual = call(node.receiver, :expect, 1).first

      throw :unsupported unless matcher.receiver.nil?
      throw :unsupported unless node.receiver.receiver.nil?
      throw :unsupported unless Prism::IntegerNode === value
      throw :unsupported unless Prism::CallNode === actual

      call(actual, actual.name, 0)
      reload = actual.receiver
      call(reload, :reload, 0)
      local = reload.receiver
      throw :unsupported unless Prism::LocalVariableReadNode === local
      throw :unsupported unless local.depth == 0

      key = "#{local.name}.#{actual.name}"
      throw :unsupported unless @db.include?(key)
      throw :unsupported if @expected.include?(key)

      @expected[key] = value.value
    end
  end
end
