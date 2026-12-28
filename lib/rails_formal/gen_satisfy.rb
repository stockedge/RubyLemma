# frozen_string_literal: true

require "prism"
require_relative "gen_matcher_dsl"

module RailsFormal
  module GenSatisfy
    IMPLICIT_IT = Object.new.freeze
    LocalTerm = Struct.new(:decoded)

    class << self
      def with_statements(body,variable,bindings)
        result = statements_term(body, bindings.merge(variable=>:actual),allow_next:true)
        result.first if result && result.last == :bool
      end
      def decode(node)
        return nil unless node.is_a?(Prism::CallNode)
        return nil unless call_name(node) == "satisfy"
        return nil if node.receiver
        return nil unless call_arguments(node).empty?

        block = node.block
        return nil unless block.is_a?(Prism::BlockNode)

        parameter = plain_parameter_name(block)
        return nil unless parameter

        if Prism::StatementsNode === block.body &&
           block.body.body.any? { |stmt| GenMatcherDsl.early_exit(stmt) || Prism::NextNode === stmt ||
             Prism::LocalVariableWriteNode === stmt || Prism::MultiWriteNode === stmt }
          return with_statements(block.body,parameter,{})
        end
        expression = single_expression(block.body)
        return nil unless expression

        decoded = decode_expression(expression, parameter)
        return nil unless decoded && decoded[1] == :bool

        decoded[0]
      end

      def with_bindings(expression, variable, bindings)
        decoded = decode_expression(expression, bindings.merge(variable => :actual))
        decoded.first if decoded && decoded.last == :bool
      end

      private

      # Count expanded nodes, including repeated references to a local.
      def bounded_term?(tree)
        pending = [tree]
        1024.times do
          return true if pending.empty?
          pending.concat(pending.pop.fetch("args",[]))
        end
        pending.empty?
      end

      def call_name(call)
        call.name.to_s
      end

      def call_arguments(call)
        arguments = call.arguments
        return [] if arguments.nil?

        if arguments.respond_to?(:arguments)
          arguments.arguments || []
        else
          Array(arguments)
        end
      end

      def plain_parameter_name(block)
        block_parameters = block.parameters
        # Only satisfy yields the scalar directly. The matcher DSL can wrap it.
        if defined?(Prism::ItParametersNode) && Prism::ItParametersNode === block_parameters &&
            (RUBY_VERSION.split(".").first(2).map(&:to_i) <=> [3,4]) >= 0
          return IMPLICIT_IT
        end
        return nil unless block_parameters.is_a?(Prism::BlockParametersNode)
        return nil unless block_parameters.locals.empty?

        parameters = block_parameters.parameters
        return nil unless parameters.is_a?(Prism::ParametersNode)
        return nil unless parameters.requireds.length == 1
        return nil unless parameters.optionals.empty?
        return nil if parameters.rest
        return nil unless parameters.posts.empty?
        return nil unless parameters.keywords.empty?
        return nil if parameters.keyword_rest
        return nil if parameters.block

        required = parameters.requireds.first
        return nil unless required.is_a?(Prism::RequiredParameterNode)

        required.name.to_s
      end

      def single_expression(body)
        return nil unless body.is_a?(Prism::StatementsNode)

        statements = body.body
        statements.length == 1 ? statements.first : nil
      end

      def decode_expression(node, parameter)
        if defined?(Prism::ItLocalVariableReadNode) && Prism::ItLocalVariableReadNode === node
          return unless parameter.equal?(IMPLICIT_IT) || (Hash === parameter && parameter[IMPLICIT_IT] == :actual)
          return [variable("y"), :int]
        end
        case node
        when Prism::CaseNode
          decode_case(node, parameter)
        when Prism::IfNode, Prism::UnlessNode
          decode_branch(node, parameter)
        when Prism::ParenthesesNode
          expression = single_expression(node.body)
          expression && decode_expression(expression, parameter)
        when Prism::IntegerNode
          [constant(node.value), :int]
        when Prism::TrueNode
          [constant(true), :bool]
        when Prism::FalseNode
          [constant(false), :bool]
        when Prism::LocalVariableReadNode
          if Hash === parameter
            value = parameter[node.name.to_s]
            return [constant(value), :int] if Integer === value
            return value.decoded if LocalTerm === value
            return unless value == :actual
          else
            return nil unless node.name.to_s == parameter
          end

          [variable("y"), :int]
        when Prism::AndNode, Prism::OrNode
          decode_logical(node, parameter)
        when Prism::CallNode
          decode_call(node, parameter)
        end
      end

      def decode_branch(node, parameter)
        inverted = node.is_a?(Prism::UnlessNode)
        tail = inverted ? node.else_clause : node.subsequent
        other = case tail
                when Prism::ElseNode then single_expression(tail.statements)
                when Prism::IfNode then tail
                end
        parts = [node.predicate, single_expression(node.statements), other].map do |expr|
          decoded = decode_expression(expr, parameter)
          return unless decoded && decoded.last == :bool
          decoded.first
        end
        guard, yes, no = parts
        yes, no = no, yes if inverted
        boolean_choice(guard, yes, no)
      end

      def decode_case(node, parameter)
        subject = decode_expression(node.predicate, parameter)
        return if node.predicate && !subject
        result = decode_expression(single_expression(node.else_clause&.statements), parameter)
        return unless result && result.last == :bool
        # Fold backwards so the first matching when wins, even on overlap.
        node.conditions.reverse_each do |arm|
          value = decode_expression(single_expression(arm.statements), parameter)
          return unless value && value.last == :bool
          tests = arm.conditions.map do |pattern|
            case_test(pattern, subject, parameter) || (return nil)
          end
          guard = tests.reduce { |a,b| binary("or", a, b) }
          return unless guard
          result = boolean_choice(guard, value.first, result.first)
          return unless result
        end
        result
      end

      def case_test(pattern, subject, parameter)
        unless Prism::RangeNode === pattern
          term = decode_expression(pattern, parameter)
          return unless term
          return term.first if !subject && term.last == :bool
          return binary("eq", subject.first, term.first) if subject && subject.last == term.last
          return
        end
        return unless subject && subject.last == :int
        bounds = []
        if pattern.left
          low = decode_expression(pattern.left, parameter)
          return unless low && low.last == :int
          bounds << binary("le", low.first, subject.first)
        end
        if pattern.right
          high = decode_expression(pattern.right, parameter)
          return unless high && high.last == :int
          bounds << binary(pattern.exclude_end? ? "lt" : "le", subject.first, high.first)
        end
        bounds.reduce { |a,b| binary("and", a, b) }
      end

      def boolean_choice(guard, yes, no)
        # Both branches must be pure. Bound duplication of nested guards.
        tree = binary("or", binary("and", guard, yes), binary("and", unary("not", guard), no))
        [tree, :bool] if bounded_term?(tree)
      end

      def decode_logical(node, parameter)
        left = decode_expression(node.left, parameter)
        right = decode_expression(node.right, parameter)
        return nil unless left && right
        return nil unless left[1] == :bool && right[1] == :bool

        op = node.is_a?(Prism::AndNode) ? "and" : "or"
        [binary(op, left[0], right[0]), :bool]
      end

      # Only explicit arrays are destructured: no user-defined to_ary calls.
      def collect_targets(target, value, pending, depth = 0)
        return false unless depth < 32 && Prism::ArrayNode === value
        return false unless !target.rest && target.rights.empty? && target.lefts.size.between?(2,32)
        return false unless target.lefts.size == value.elements.size

        target.lefts.zip(value.elements).all? do |left, right|
          if Prism::MultiTargetNode === left
            collect_targets(left, right, pending, depth + 1)
          elsif Prism::LocalVariableTargetNode === left && left.depth.zero?
            name = left.name.to_s
            next false if pending.size >= 32 || pending.key?(name)
            pending[name] = right
          else
            false
          end
        end
      end

      def parallel_terms(stmt, env, bindings)
        pending = {}
        return unless collect_targets(stmt, stmt.value, pending)
        return if pending.keys.any? { |name| bindings.key?(name) }
        pending.transform_values do |expr|
          term = decode_expression(expr, env)
          return unless term && bounded_term?(term.first)
          LocalTerm.new(term)
        end
      end

      def statements_term(body, bindings, allow_next:false)
        return unless Prism::StatementsNode === body && body.body.size.between?(1,64)
        env = bindings.dup
        exits = []
        body.body[0...-1].each do |stmt|
          if allow_next && (exit_info = GenMatcherDsl.early_exit(stmt))
            predicate,value,inverted = exit_info
            guard = decode_expression(predicate,env)
            out = decode_expression(value,env)
            return unless guard&.last == :bool && out&.last == :bool
            exits << [guard.first,out.first,inverted]
            next
          end
          if Prism::MultiWriteNode === stmt
            updates = parallel_terms(stmt, env, bindings)
            return unless updates
            env.merge!(updates)
            next
          end
          compound = Prism::LocalVariableOperatorWriteNode === stmt
          return unless (compound || Prism::LocalVariableWriteNode === stmt) && stmt.depth.zero?
          name = stmt.name.to_s
          return if bindings.key?(name)
          if compound
            current = env[name]
            return unless LocalTerm === current && %i[+ - *].include?(stmt.binary_operator)
            term = decode_arithmetic(stmt.binary_operator.to_s, current.decoded, [stmt.value], env)
          else
            term = decode_expression(stmt.value,env)
          end
          return unless term && bounded_term?(term.first)
          env[name] = LocalTerm.new(term)
        end
        terminal = allow_next ? GenMatcherDsl.terminal_value(body) : body.body.last
        return unless terminal
        result = decode_expression(terminal,env)
        exits.reverse_each do |guard,out,inverted|
          return unless result&.last == :bool
          yes,no = inverted ? [result.first,out] : [out,result.first]
          result = boolean_choice(guard,yes,no)
        end
        result if result && bounded_term?(result.first)
      end

      def helper_term(call, env)
        return unless Hash === env && env[:helpers] && env[:helpers].key?(call.name)
        return if (env[:fuel][0] -= 1) < 0
        names, body = env[:helpers].fetch(call.name)
        args = call_arguments(call)
        return unless names.size == args.size
        # A def does not capture the match block. Remove active callees to reject cycles.
        frame = {helpers: env[:helpers].except(call.name), fuel: env[:fuel]}
        names.zip(args).each do |name, arg|
          term = decode_expression(arg,env)
          return unless term && bounded_term?(term.first)
          frame[name] = LocalTerm.new(term)
        end
        statements_term(body,frame)
      end

      def decode_call(call, parameter)
        return nil unless call.block.nil?
        return helper_term(call, parameter) if call.receiver.nil?
        return nil if call.respond_to?(:safe_navigation?) && call.safe_navigation?

        name = call_name(call)
        arguments = call_arguments(call)

        if name == "-@"
          return nil unless arguments.empty?

          receiver = decode_expression(call.receiver, parameter)
          return nil unless receiver && receiver[1] == :int

          # Preserve constant folding for literal integer receivers.
          if Prism::IntegerNode === call.receiver
            return [constant(-call.receiver.value), :int]
          end

          return [binary("sub", constant(0), receiver[0]), :int]
        end

        receiver = decode_expression(call.receiver, parameter)
        return nil unless receiver

        case name
        when "!"
          return nil unless arguments.empty? && receiver[1] == :bool

          [unary("not", receiver[0]), :bool]
        when "+", "-", "*"
          decode_arithmetic(name, receiver, arguments, parameter)
        when "<", "<=", ">", ">=", "==", "!="
          decode_comparison(name, receiver, arguments, parameter)
        else
          decode_predicate(name, receiver, arguments, parameter)
        end
      end

      def decode_arithmetic(name, receiver, arguments, parameter)
        return nil unless receiver[1] == :int && arguments.length == 1

        right = decode_expression(arguments[0], parameter)
        return nil unless right && right[1] == :int

        op = { "+" => "add", "-" => "sub", "*" => "mul" }.fetch(name)
        [binary(op, receiver[0], right[0]), :int]
      end

      def decode_comparison(name, receiver, arguments, parameter)
        return nil unless arguments.length == 1

        right = decode_expression(arguments[0], parameter)
        return nil unless right

        case name
        when "<", "<=", ">", ">="
          return nil unless receiver[1] == :int && right[1] == :int

          case name
          when "<"
            [binary("lt", receiver[0], right[0]), :bool]
          when "<="
            [binary("le", receiver[0], right[0]), :bool]
          when ">"
            [binary("lt", right[0], receiver[0]), :bool]
          else
            [binary("le", right[0], receiver[0]), :bool]
          end
        when "==", "!="
          return nil unless receiver[1] == right[1]

          equality = binary("eq", receiver[0], right[0])
          name == "==" ? [equality, :bool] : [unary("not", equality), :bool]
        end
      end

      def decode_predicate(name, receiver, arguments, parameter)
        return nil unless receiver[1] == :int

        case name
        when "even?"
          return nil unless arguments.empty?

          [even_expression(receiver[0]), :bool]
        when "odd?"
          return nil unless arguments.empty?

          [unary("not", even_expression(receiver[0])), :bool]
        when "positive?"
          return nil unless arguments.empty?

          [binary("lt", constant(0), receiver[0]), :bool]
        when "negative?"
          return nil unless arguments.empty?

          [binary("lt", receiver[0], constant(0)), :bool]
        when "zero?"
          return nil unless arguments.empty?

          [binary("eq", receiver[0], constant(0)), :bool]
        when "between?"
          return nil unless arguments.length == 2

          lower = decode_expression(arguments[0], parameter)
          upper = decode_expression(arguments[1], parameter)
          return nil unless lower && upper && lower[1] == :int && upper[1] == :int

          condition = binary("and",
                             binary("le", lower[0], receiver[0]),
                             binary("le", receiver[0], upper[0]))
          [condition, :bool]
        end
      end

      def even_expression(expression)
        doubled = binary("mul",
                         binary("div", expression, constant(2)),
                         constant(2))
        binary("eq", doubled, expression)
      end

      def constant(value)
        { "op" => "const", "value" => value }
      end

      def variable(name)
        { "op" => "var", "name" => name }
      end

      def binary(op, left, right)
        { "op" => op, "args" => [left, right] }
      end

      def unary(op, operand)
        { "op" => op, "args" => [operand] }
      end
    end
  end
end
