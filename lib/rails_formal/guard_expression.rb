# frozen_string_literal: true

module RailsFormal
  module GuardExpression
    class Inapplicable < ArgumentError; end

    MAX_COMBINATIONS = 4096
    MAX_PARTIAL_STATES = 65_536
    module_function

    def parse(node, model)
      case node
      when Prism::ParenthesesNode
        parse(ValidationGuard.single(node.body), model)
      when Prism::AndNode, Prism::OrNode
        left = parse(node.left, model)
        right = parse(node.right, model)
        return unless left && right

        { node.is_a?(Prism::AndNode) ? "and" : "or" => [left, right] }
      when Prism::CallNode
        values = {}
        return { "literal" => values } if ValidationGuard.collect(node, model, values)

        return unless ValidationGuard::OPERATORS.key?(node.name.to_s) && ValidationGuard.call?(node, node.name)
        return unless ValidationGuard.bare?(node.receiver) && node.arguments&.arguments&.one?
        rhs = node.arguments.arguments.first
        return unless ValidationGuard.bare?(rhs)

        names = [node.receiver.name.to_s, rhs.name.to_s]
        return unless names.all? { |name| model.columns_hash[name]&.type == :integer }

        { "columns" => names, "operator" => node.name.to_s }
      end
    end

    def evaluate(expr, input)
      if expr.key?("and")
        expr["and"].all? { |part| evaluate(part, input) }
      elsif expr.key?("or")
        expr["or"].any? { |part| evaluate(part, input) }
      elsif expr.key?("literal")
        expr["literal"].all? { |key, test| ValidationGuard.matches_value?(test, input.fetch(key)) }
      else
        a, b = expr.fetch("columns").map { |name| input.fetch(name) }
        raise Inapplicable, "expected two integer columns" unless a.is_a?(Integer) && b.is_a?(Integer)

        a.public_send(ValidationGuard::OPERATORS.fetch(expr.fetch("operator")), b)
      end
    end

    def leaves(expr)
      children = expr["and"] || expr["or"]
      children ? children.flat_map { |part| leaves(part) } : [expr]
    end

    def domains(expr)
      fields = {}
      ordered = []
      leaves(expr).each do |leaf|
        if leaf.key?("columns")
          ordered |= leaf["columns"]
        else
          leaf.fetch("literal").each do |name, value|
            (fields[name] ||= []) << value
          end
        end
      end

      result = {}
      fields.each do |name, tests|
        next if ordered.include?(name)

        result[name] = case tests.first
                       when String
                         other = ""
                         other += "_" while tests.include?(other)
                         tests + [other]
                       when true, false then [false, true]
                       else
                         tests.flat_map { |test| test.is_a?(Array) ? ValidationGuard.boundaries(test) : [test - 1, test, test + 1] }
                       end.uniq
      end

      # Within a gap between constants, at most one distinct rank per column is needed.
      constants = ordered.flat_map do |name|
        fields.fetch(name, []).flat_map { |test| test.is_a?(Array) ? test.map { |t| t.fetch("bound") } : [test] }
      end.uniq.sort
      n = ordered.size
      ranks = if constants.empty?
                (0...n).to_a
              else
                constants.flat_map { |c| (c - n..c + n).to_a }.uniq.sort
              end
      ordered.each { |name| result[name] = ranks }
      result
    end

    def comparison_key(leaf, point)
      if leaf.key?("columns")
        left, right = leaf.fetch("columns")
        return point.fetch(left) <=> point.fetch(right)
      end

      name, test = leaf.fetch("literal").first
      value = point.fetch(name)
      case test
      when Array then test.map { |t| value <=> t.fetch("bound") }
      when Integer then value <=> test
      else value == test
      end
    end

    # Two prefixes with the same completed comparisons and the same values
    # on every unfinished edge admit exactly the same suffixes.
    def representatives(expr, fields)
      remaining = leaves(expr).uniq
      states = [[[], {}]]
      assigned = []
      fields.each do |name, values|
        assigned << name
        completed, remaining = remaining.partition do |leaf|
          names = leaf["columns"] || leaf.fetch("literal").keys
          (names - assigned).empty?
        end
        live = assigned & remaining.flat_map { |leaf| leaf.fetch("columns", []) }
        next_states = {}
        signatures = {}
        states.each do |prior, point|
          values.each do |value|
            candidate = point.merge(name => value)
            signature = prior + completed.map { |leaf| comparison_key(leaf, candidate) }
            signatures[signature] = true
            return :comparison_signature_limit if signatures.size > MAX_COMBINATIONS

            key = [signature, candidate.values_at(*live)]
            next_states[key] ||= [signature, candidate]
            return :partial_state_limit if next_states.size > MAX_PARTIAL_STATES
          end
        end
        states = next_states.values
      end
      states.map(&:last)
    end

    def plan(expr)
      fields = domains(expr)
      return [[], { "reason" => "empty_expression" }] if fields.empty?

      count = fields.values.reduce(1) { |n, xs| n * xs.length }
      if count > MAX_COMBINATIONS
        strategy = "comparison_signatures"
        points = representatives(expr, fields)
        if points.is_a?(Symbol)
          limit = points == :partial_state_limit ? MAX_PARTIAL_STATES : MAX_COMBINATIONS
          return [[], { "reason" => points.to_s, "cartesian_size" => count, "limit" => limit }]
        end
      else
        strategy = "cartesian"
        first, *others = fields.values
        points = first.product(*others).map { |tuple| fields.keys.zip(tuple).to_h }
      end
      [points, { "strategy" => strategy, "cartesian_size" => count, "representatives" => points.size }]
    end

    def points(expr)
      plan(expr).first
    end
  end
end
