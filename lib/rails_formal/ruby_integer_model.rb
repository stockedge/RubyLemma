# frozen_string_literal: true

require "prism"
require "open3"
require "digest"
require_relative "integer_polynomial"
require_relative "predicate_rules"

module RailsFormal
  # A closed, pure class method. No source identifiers or raw Ruby text
  # enter the generated proof. Prism and CRuby remain outside the proof.
  class RubyIntegerModel
    class Unsupported < StandardError; end

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    TYPES = { "integer" => "Int", "boolean" => "Bool", "string" => "String" }.freeze
    Term = Struct.new(:code, :coefficients, :kind) do
      def type = kind || "integer"
    end
    COMPARISONS = { :< => "<", :<= => "≤", :> => ">", :>= => "≥", :== => "=", :!= => "≠" }.freeze
    attr_reader :probes, :report

    def initialize(source, klass, method, arity, candidate_id, predicate_types: nil)
      @report = { "status" => "unsupported", "source_sha256" => Digest::SHA256.hexdigest(source),
                  "candidate_id" => candidate_id, "class" => klass, "method" => method,
                  "tcb_unproved_stages" => ["Prism extraction", "CRuby runtime", "Lean to Ruby translation"] }
      @probes = []
      @strings = []
      @arity = arity
      @term_count = arity == 1 ? 2 : arity
      @variables = (1..arity).map { |i| "x#{i}" }
      @types = predicate_types || Array.new(arity, "integer")
      @result_type = predicate_types ? "boolean" : "integer"
      reject("signature") unless @types.size == arity && @types.all? { |t| TYPES.key?(t) }
      @params = @variables.zip(@types).map { |name, t| "(#{name} : #{TYPES.fetch(t)})" }.join(" ")
      @locals = {}
      parsed = Prism.parse(source)
      reject("parse_error") unless parsed.success?
      scope = single(parsed.value.statements)
      reject("class_scope") unless scope.is_a?(Prism::ClassNode) && !scope.superclass &&
                                   scope.constant_path.is_a?(Prism::ConstantReadNode) && scope.constant_path.name.to_s == klass
      definition = single(scope.body)
      reject("method_scope") unless definition.is_a?(Prism::DefNode) && definition.receiver.is_a?(Prism::SelfNode) &&
                                    definition.name.to_s == method
      params = definition.parameters
      reject("parameters") unless params && params.requireds.size == arity && params.compact_child_nodes == params.requireds &&
                                  params.requireds.all? { |p| p.is_a?(Prism::RequiredParameterNode) } &&
                                  params.requireds.map(&:name).uniq.size == arity
      params.requireds.each_with_index do |param, i|
        coefficients = Array.new(@term_count + 1, 0)
        coefficients[i] = 1
        @locals[param.name] = Term.new(@variables[i], @types[i] == "integer" ? coefficients : nil, @types[i])
      end
      reject("method_body") unless definition.body.is_a?(Prism::StatementsNode)
      statements = definition.body.body
      bindings = []
      statements[0...-1].each_with_index do |node, i|
        reject("side_effect") unless node.is_a?(Prism::LocalVariableWriteNode)
        value = expression(node.value)
        bindings << "let local#{i} : #{TYPES.fetch(value.type)} := #{value.code}"
        @locals[node.name] = Term.new("local#{i}", value.coefficients, value.type)
      end
      body = expression(statements.last)
      reject("result_type") unless body.type == @result_type
      sequence = (bindings + [body.code]).join("\n  ")
      @definition = "def implementation_model #{@params} : #{TYPES.fetch(@result_type)} :=\n  #{sequence}"
      @probes.each do |point|
        @types.each_with_index do |type, i|
          point[i] = false if type == "boolean"
          point[i] = "" if type == "string"
        end
      end
      @strings.uniq.each do |text|
        @types.each_index do |i|
          next unless @types[i] == "string"

          point = @types.map { |type| { "integer" => 0, "boolean" => false, "string" => "" }.fetch(type) }
          point[i] = text
          @probes << point
        end
      end
      @probes.uniq!
      @report.merge!("argument_types" => @types, "result_type" => @result_type)
      @report.merge!("status" => "extracted", "line" => definition.location.start_line, "boundary_inputs" => @probes)
    rescue Unsupported => e
      @probes.clear
      @report["reason"] = e.message
    end

    def prove(candidate_source, root, inputs, outputs)
      return @report unless @definition

      names = @variables.join(" ")
      checks = inputs.zip(outputs).map.with_index do |(args, result), i|
        unless args.map { |v| PredicateRules.type(v) } == @types && PredicateRules.type(result) == @result_type
          return @report.merge!("status" => "unknown", "reason" => "observation_type")
        end

        literals = args.map { |n| PredicateRules.literal(n) }.join(" ")
        "theorem runtime_#{i} : implementation_model #{literals} = (#{result}) := by decide"
      end
      source = <<~LEAN
        #{candidate_source}
        #{@definition}
        theorem implementation_agrees #{@params} :
            implementation_model #{names} = candidate_0 #{names} := by
          simp only [implementation_model, candidate_0]
          repeat' split
          all_goals first | omega | grind
        #print axioms implementation_agrees
        #{checks.join("\n")}
      LEAN
      diagnostic, status = Open3.capture2e("lean", "--stdin", stdin_data: source, chdir: root)
      axioms = diagnostic.scan(/depends on axioms:\s*\[([^\]]*)\]/).flatten.flat_map { |names| names.split(",").map(&:strip) }
      unapproved = axioms.uniq - ALLOWED_AXIOMS
      audited = diagnostic.match?(/'implementation_agrees' (?:depends on axioms:|does not depend on any axioms)/)
      proved = status.success? && audited && unapproved.empty? && !diagnostic.include?("sorryAx")
      @report["unapproved_axioms"] = unapproved
      @report["checked_runtime_outputs"] = status.success? ? checks.size : 0
      @report.merge!("status" => proved ? "lean_model_proved" : "unknown", "exit_code" => status.exitstatus,
                     "scope" => (@result_type == "integer" ? "all_integer_arguments_of_extracted_model" : "all_typed_arguments_of_extracted_model"), "lean_source" => source,
                     "lean_sha256" => Digest::SHA256.hexdigest(source), "diagnostic" => diagnostic)
    end

    private

    def reject(reason)
      raise Unsupported, reason
    end

    def single(statements)
      reject("expected_single_statement") unless statements.is_a?(Prism::StatementsNode) && statements.body.one?

      statements.body.first
    end

    def expression(node)
      case node
      when Prism::TrueNode, Prism::FalseNode
        Term.new(node.is_a?(Prism::TrueNode) ? "true" : "false", nil, "boolean")
      when Prism::StringNode
        text = node.unescaped
        reject("encoding") unless text.valid_encoding? && (text.ascii_only? || text.encoding == Encoding::UTF_8)
        @strings << text
        Term.new(PredicateRules.literal(text), nil, "string")
      when Prism::AndNode, Prism::OrNode
        op = node.is_a?(Prism::AndNode) ? "&&" : "||"
        Term.new("(#{condition(node.left)} #{op} #{condition(node.right)})", nil, "boolean")
      when Prism::IntegerNode
        Term.new("(#{node.value})", Array.new(@term_count, 0) + [node.value])
      when Prism::LocalVariableReadNode
        @locals.fetch(node.name) { reject("unbound_local") }
      when Prism::ParenthesesNode
        expression(single(node.body))
      when Prism::IfNode
        reject("missing_else") unless node.subsequent.is_a?(Prism::ElseNode)
        test = condition(node.predicate)
        yes = expression(single(node.statements))
        no = expression(single(node.subsequent.statements))
        reject("branch_type") unless yes.type == no.type
        Term.new("(if #{test} then #{yes.code} else #{no.code})", nil, yes.type)
      when Prism::CallNode
        reject("unsupported_dispatch") if node.block || node.safe_navigation? || !node.receiver
        return comparison(node) if COMPARISONS.key?(node.name)
        return Term.new("(!#{condition(node.receiver)})", nil, "boolean") if node.name == :! && !node.arguments
        if node.name == :-@ && !node.arguments
          term = expression(node.receiver)
          reject("arithmetic_type") unless term.type == "integer"
          return Term.new("(-#{term.code})", term.coefficients&.map(&:-@))
        end
        reject("unsupported_arithmetic") unless %i[+ - * / %].include?(node.name) && node.arguments&.arguments&.one?

        rhs = node.arguments.arguments.first
        if %i[/ %].include?(node.name)
          reject("nonpositive_or_variable_divisor") unless rhs.is_a?(Prism::IntegerNode) && rhs.value.positive?
        end
        a = expression(node.receiver)
        b = expression(rhs)
        reject("arithmetic_type") unless a.type == "integer" && b.type == "integer"
        Term.new("(#{a.code} #{node.name} #{b.code})", combine(a.coefficients, node.name, b.coefficients))
      else
        reject("unsupported_expression")
      end
    end

    def combine(a, op, b)
      return unless a && b

      case op
      when :+ then a.zip(b).map { |x, y| x + y }
      when :- then a.zip(b).map { |x, y| x - y }
      when :*
        return b.map { |v| a.last * v } if a.take(@term_count).all?(&:zero?)
        return a.map { |v| b.last * v } if b.take(@term_count).all?(&:zero?)
        if @arity == 1 && a[1].zero? && b[1].zero?
          [a[0] * b.last + b[0] * a.last, a[0] * b[0], a.last * b.last]
        end
      end
    end

    def condition(node)
      term = expression(node)
      reject("non_boolean_condition") unless term.type == "boolean"
      term.code
    end

    def comparison(node)
      reject("comparison_arity") unless node.arguments&.arguments&.one?
      a = expression(node.receiver)
      b = expression(node.arguments.arguments.first)
      reject("comparison_type") unless a.type == b.type && (a.type == "integer" || %i[== !=].include?(node.name))
      delta = combine(a.coefficients, :-, b.coefficients)
      add_boundaries(delta) if delta
      Term.new("(decide (#{a.code} #{COMPARISONS.fetch(node.name)} #{b.code}))", nil, "boolean")
    end

    def add_boundaries(delta)
      if @arity == 1 && !delta[1].zero?
        b, a, c = delta
        discriminant = b * b - 4 * a * c
        return if discriminant.negative?

        root = Integer.sqrt(discriminant)
        [-root, root].each do |offset|
          center = (offset - b).div(2 * a)
          (center - 1..center + 2).each { |value| @probes << [value] }
        end
        return
      end

      coefficients = delta.take(@arity)
      if coefficients.count { |value| !value.zero? } > 1
        # Treat the input coordinates as unknowns of a single linear equation.
        terms = coefficients.each_index.map { |i| [i] }
        gcd = coefficients.reduce(0, :gcd)
        below = (-delta.last).div(gcd) * gcd
        [below - gcd, below, below + gcd].each do |rhs|
          solution = IntegerPolynomial.solve(terms, [{ "input" => coefficients, "output" => rhs }])
          @probes << solution.first if solution
        end
      end
      delta.take(@arity).each_with_index do |coefficient, i|
        next if coefficient.zero?

        center = (-delta.last).div(coefficient)
        (center - 1..center + 1).each do |value|
          @probes << Array.new(@arity, 0).tap { |point| point[i] = value }
        end
      end
    end
  end
end
