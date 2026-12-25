# frozen_string_literal: true

require "prism"

module RailsFormal
  class GenEffectMatcher
    class << self
      def decode(node, positive:)
        new(node, positive: positive).decode
      end
    end

    def initialize(node, positive:)
      @node = node
      @positive = positive ? true : false
    end

    def decode
      return nil unless @node.is_a?(Prism::CallNode)

      chain = call_chain(@node)
      return nil unless chain

      base = chain.first
      case base.name
      when :change
        decode_change(chain)
      when :raise_error, :raise_exception
        decode_raise(chain)
      when :have_enqueued_job
        decode_job(chain)
      else
        nil
      end
    end

    private

    def call_chain(node)
      chain = []
      current = node

      while current.is_a?(Prism::CallNode)
        return nil if current.safe_navigation?
        chain << current
        current = current.receiver
      end

      return nil unless current.nil?

      chain.reverse
    end

    def call_args(call)
      arguments = call.arguments
      return [] if arguments.nil?
      return nil unless arguments.is_a?(Prism::ArgumentsNode)

      arguments.arguments
    end

    def decode_change(chain)
      base = chain.first
      modifiers = chain.drop(1)

      observable = decode_change_observable(base)
      return nil unless observable

      return nil if !@positive && !modifiers.empty?

      suffix = "#change(#{observable})"

      if modifiers.empty?
        return { "suffix" => suffix, "expected" => true }
      end

      suffix += modifiers.length == 1 ? ".by" : ".from_to"
      if modifiers.length == 1
        modifier = modifiers.first
        return nil if modifier.block

        args = call_args(modifier)
        return nil unless args && args.length == 1

        value = integer_literal(args.first)
        return nil if value.nil?

        case modifier.name
        when :by
          return { "suffix" => suffix, "expected" => value }
        when :by_at_least
          return { "suffix" => suffix, "expected" => value, "relation" => "ge" }
        when :by_at_most
          return { "suffix" => suffix, "expected" => value, "relation" => "le" }
        else
          return nil
        end
      end

      if modifiers.length == 2
        from = modifiers[0]
        to = modifiers[1]

        return nil unless from.name == :from && to.name == :to
        return nil if from.block || to.block

        from_args = call_args(from)
        to_args = call_args(to)
        return nil unless from_args && to_args
        return nil unless from_args.length == 1 && to_args.length == 1

        before_value = integer_literal(from_args.first)
        after_value = integer_literal(to_args.first)
        return nil if before_value.nil? || after_value.nil?

        return {
          "suffix" => suffix,
          "expected" => after_value,
          "before" => before_value
        }
      end

      nil
    end

    def decode_change_observable(base)
      return nil unless base.name == :change

      args = call_args(base)
      return nil if args.nil?

      if base.block
        return nil unless args.empty?

        decode_change_block(base.block)
      else
        return nil unless args.length == 2

        model = constant_name(args[0])
        return nil unless model

        method_name = symbol_literal(args[1])
        return nil unless method_name && /\A[a-zA-Z_]\w*[?!]?\z/.match?(method_name)

        "#{model}.#{method_name}"
      end
    end

    def decode_change_block(block)
      return nil unless block.is_a?(Prism::BlockNode)
      return nil unless block.parameters.nil?
      return nil if block.respond_to?(:locals) && !Array(block.locals).empty?

      body = block.body
      return nil unless body.is_a?(Prism::StatementsNode)

      statements = body.body
      return nil unless statements.length == 1

      observable = statements.first
      return nil unless observable.is_a?(Prism::CallNode)
      return nil unless /\A[a-zA-Z_]\w*[?!]?\z/.match?(observable.name.to_s)
      return nil if observable.block

      receiver = observable.receiver
      return nil unless receiver

      model = constant_name(receiver)
      return nil unless model

      args = call_args(observable)
      return nil unless args && args.empty?

      if observable.respond_to?(:safe_navigation?) && observable.safe_navigation?
        return nil
      end

      if observable.respond_to?(:call_operator)
        operator = observable.call_operator
        return nil unless operator.nil? || operator == "."
      end

      "#{model}.#{observable.name}"
    end

    def decode_raise(chain)
      return nil unless chain.length == 1

      base = chain.first
      return nil if base.block

      args = call_args(base)
      return nil unless args && args.length <= 1

      exception_class = nil
      unless args.empty?
        exception_class = constant_name(args.first)
        return nil unless exception_class
      end

      suffix = if exception_class
                 "#raise_error(#{exception_class})"
               else
                 "#raise_error"
               end

      { "suffix" => suffix, "expected" => true }
    end

    def decode_job(chain)
      base = chain.first
      return nil if base.block

      base_args = call_args(base)
      return nil unless base_args && base_args.length <= 1

      job_class = nil
      unless base_args.empty?
        job_class = constant_name(base_args.first)
        return nil unless job_class
      end

      suffix = "#have_enqueued_job"
      suffix += "(#{job_class})" if job_class

      expected = 1
      relation = @positive ? nil : "ge"
      explicit_count = false
      pending_count = nil
      with_values = nil

      chain.drop(1).each do |modifier|
        return nil if modifier.block

        args = call_args(modifier)
        return nil unless args

        if pending_count && modifier.name != :times
          return nil
        end

        case modifier.name
        when :with
          return nil unless with_values.nil?
          return nil if args.empty?

          serialized = args.map { |arg| literal_serialize(arg) }
          return nil if serialized.any?(&:nil?)

          with_values = serialized.join(",")
        when :once
          return nil unless args.empty?
          return nil if explicit_count || pending_count

          expected = 1
          relation = nil
          explicit_count = true
        when :twice
          return nil unless args.empty?
          return nil if explicit_count || pending_count

          expected = 2
          relation = nil
          explicit_count = true
        when :exactly, :at_least, :at_most
          return nil unless args.length == 1

          count = integer_literal(args.first)
          return nil if count.nil? || count.negative?
          return nil if explicit_count || pending_count

          pending_count = [modifier.name, count]
        when :times
          return nil unless args.empty?
          return nil unless pending_count

          kind, count = pending_count
          expected = count
          relation = {at_least: "ge", at_most: "le"}[kind]
          pending_count = nil
          explicit_count = true
        else
          return nil
        end
      end

      return nil if pending_count || (!@positive && explicit_count)

      suffix += ".with(#{with_values})" if with_values

      result = { "suffix" => suffix, "expected" => expected }
      result["relation"] = relation if relation
      result
    end

    def constant_name(node)
      case node
      when Prism::ConstantReadNode
        node.name.to_s
      when Prism::ConstantPathNode
        name = node.name.to_s
        return nil if name.empty?

        parent = node.parent
        if parent.nil?
          "::#{name}"
        else
          parent_name = constant_name(parent)
          parent_name ? "#{parent_name}::#{name}" : nil
        end
      else
        nil
      end
    end

    def symbol_literal(node)
      return nil unless node.is_a?(Prism::SymbolNode)

      value = if node.respond_to?(:unescaped)
                node.unescaped
              elsif node.respond_to?(:value)
                node.value
              end

      value.nil? ? nil : value.to_s
    end

    def string_literal(node)
      return nil unless node.is_a?(Prism::StringNode)

      if node.respond_to?(:unescaped)
        node.unescaped
      elsif node.respond_to?(:value)
        node.value
      end
    end

    def integer_literal(node)
      return node.value if node.is_a?(Prism::IntegerNode)

      if node.is_a?(Prism::CallNode)
        return nil unless node.receiver.is_a?(Prism::IntegerNode)
        return nil unless node.arguments.nil? && node.block.nil?

        value = node.receiver.value
        case node.name
        when :"-@"
          -value
        when :"+@"
          value
        else
          nil
        end
      end
    end

    def literal_serialize(node)
      integer = integer_literal(node)
      return integer.to_s unless integer.nil?

      case node
      when Prism::TrueNode
        "true"
      when Prism::FalseNode
        "false"
      when Prism::StringNode
        text = string_literal(node)
        text.nil? ? nil : text.inspect
      else
        nil
      end
    end
  end
end
