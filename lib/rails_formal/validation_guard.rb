# frozen_string_literal: true

require_relative "guard_expression"

module RailsFormal
  module ValidationGuard
    OPERATORS = %i[== != > >= < <=].to_h { |op| [op.to_s, op] }.freeze
    module_function

    def recover(model, callback)
      require "prism"
      filter = callback.filter
      return unless filter.is_a?(Proc) || filter.is_a?(Symbol)
      return unless %i[@if @unless].all? { |key| callback.instance_variable_get(key) == [] }

      file, line = (filter.is_a?(Symbol) ? model.instance_method(filter) : filter).source_location
      return unless file && File.file?(file)

      parsed = Prism.parse_file(file)
      return unless parsed.success?

      nodes = []
      stack = [parsed.value]
      until stack.empty?
        node = stack.pop
        if filter.is_a?(Symbol)
          nodes << node if node.is_a?(Prism::DefNode) && node.name == filter && node.location.start_line == line
        elsif node.is_a?(Prism::BlockNode) && node.location.start_line == line
          nodes << node
        end
        stack.concat(node.compact_child_nodes)
      end
      return unless nodes.one? && !nodes.first.parameters

      guard = single(nodes.first.body)
      return unless guard.is_a?(Prism::IfNode) && !guard.subsequent
      add = single(guard.statements)
      return unless call?(add, :add) && bare?(add.receiver) && add.receiver.name == :errors

      args = add.arguments&.arguments
      return unless args&.size == 2 && args.all? { |arg| arg.is_a?(Prism::SymbolNode) }

      rule = { "attribute" => args[0].unescaped, "error" => args[1].unescaped, "line" => line }
      values = {}
      return rule.merge("when" => values) if collect(guard.predicate, model, values)

      expression = GuardExpression.parse(guard.predicate, model)
      rule.merge("expression" => expression) if expression
    rescue LoadError, SystemCallError, NameError
      nil
    end

    def single(body)
      body.body.first if body.is_a?(Prism::StatementsNode) && body.body.one?
    end

    def call?(node, name)
      node.is_a?(Prism::CallNode) && node.name == name && !node.block && !node.safe_navigation?
    end

    def bare?(node)
      node.is_a?(Prism::CallNode) && !node.receiver && !node.arguments && !node.block
    end

    def collect(node, model, values)
      if node.is_a?(Prism::AndNode)
        return collect(node.left, model, values) && collect(node.right, model, values)
      end
      return false unless node.is_a?(Prism::CallNode) && OPERATORS.key?(node.name.to_s)
      return false unless call?(node, node.name) && bare?(node.receiver) && node.arguments&.arguments&.one?

      name = node.receiver.name.to_s
      if values.key?(name) && !values[name].is_a?(Array)
        return false unless values[name].is_a?(Integer)

        values[name] = [{ "operator" => "==", "bound" => values[name] }]
      end

      literal = node.arguments.arguments.first
      type = model.columns_hash[name]&.type
      case literal
      when Prism::IntegerNode
        return false unless type == :integer
        if node.name == :== && !values.key?(name)
          values[name] = literal.value
        else
          (values[name] ||= []) << { "operator" => node.name.to_s, "bound" => literal.value }
        end
      when Prism::StringNode
        return false unless node.name == :== && %i[string text].include?(type)
        values[name] = literal.unescaped
      when Prism::TrueNode, Prism::FalseNode
        return false unless node.name == :== && type == :boolean
        values[name] = literal.is_a?(Prism::TrueNode)
      else
        return false
      end
      true
    end

    def matches_value?(condition, input)
      return input == condition unless condition.is_a?(Array)

      condition.all? do |test|
        op = OPERATORS.fetch(test.fetch("operator"))
        bound = test.fetch("bound")
        raise ArgumentError, "invalid comparison" unless bound.is_a?(Integer)
        raise GuardExpression::Inapplicable, "expected an integer" unless input.is_a?(Integer) || %i[== !=].include?(op)

        input.public_send(op, bound)
      end
    end

    def domains(rule)
      result = rule.key?("expression") ? GuardExpression.domains(rule["expression"]) :
        rule.fetch("when").transform_values { |condition| samples(condition) }
      Array(rule["conditions"]).each do |condition|
        result[condition.fetch("attribute")] = condition_values(condition)
      end
      result
    end

    def matches?(rule, attributes)
      predicate = if rule.key?("expression")
                    GuardExpression.evaluate(rule["expression"], attributes)
                  else
                    rule.fetch("when").all? { |name, condition| matches_value?(condition, attributes.fetch(name)) }
                  end
      predicate && Array(rule["conditions"]).all? do |condition|
        ruby_truthy?(attributes.fetch(condition.fetch("attribute"))) == condition.fetch("truthy")
      end
    end

    def boundaries(condition)
      condition.flat_map do |test|
        bound = test.fetch("bound")
        [bound - 1, bound, bound + 1]
      end.uniq
    end

    def satisfiable?(guard)
      if guard.key?("expression")
        points, coverage = GuardExpression.plan(guard["expression"])
        return false if guard.key?("coverage") && guard["coverage"] != coverage

        return points.any? do |point|
          conditional_combinations(guard).any? { |conditions| matches?(guard, point.merge(conditions)) }
        end
      end

      return false unless guard.fetch("when").values.all? do |condition|
        !condition.is_a?(Array) || boundaries(condition).any? { |x| matches_value?(condition, x) }
      end

      true
    end

    def samples(condition)
      case condition
      when Array then boundaries(condition)
      when String then [condition + "x", condition]
      when Integer then [condition + 1, condition]
      else [!condition, condition]
      end
    end

    def baseline(guards, domains, partial = {})
      return if guards.any? do |guard|
        guard_domains = domains(guard)
        (guard_domains.keys - partial.keys).empty? && matches?(guard, partial)
      end
      return partial if partial.size == domains.size

      name = domains.keys.fetch(partial.size)
      domains.fetch(name).each do |value|
        found = baseline(guards, domains, partial.merge(name => value))
        return found if found
      end
      nil
    end

    def inputs(rule, context)
      if rule.key?("expression")
        points = GuardExpression.points(rule["expression"])
        return points.flat_map do |point|
          conditional_combinations(rule).map { |conditions| context.merge(point).merge(conditions) }
        end.uniq
      end

      conditions = rule.fetch("when")
      trigger = context.merge(conditions.transform_values do |condition|
        next condition unless condition.is_a?(Array)

        boundaries(condition).find { |value| matches_value?(condition, value) }
      end)
      return [] if conditions.keys.any? { |name| trigger[name].nil? }

      probes = [trigger]
      conditions.each do |name, condition|
        if condition.is_a?(Array)
          boundaries(condition).each { |value| probes << trigger.merge(name => value) }
        else
          alternative = context.fetch(name)
          if alternative == condition
            alternative = case condition
                          when Integer then condition + 1
                          when String then condition + "x"
                          else !condition
                          end
          end
          probes << trigger.merge(name => alternative)
        end
      end
      probes.flat_map do |probe|
        conditional_combinations(rule).map { |conditions| probe.merge(conditions) }
      end.uniq
    end

    def conditional_combinations(rule)
      conditions = Array(rule["conditions"])
      return [{}] if conditions.empty?

      conditions.reduce([{}]) do |rows, condition|
        name = condition.fetch("attribute")
        values = condition_values(condition)
        rows.flat_map { |row| values.map { |value| row.merge(name => value) } }
      end
    end

    def condition_values(condition)
      [condition.fetch("falsey_value", false), condition.fetch("truthy_value", true)]
    end

    def ruby_truthy?(value)
      !value.nil? && value != false
    end
  end
end
