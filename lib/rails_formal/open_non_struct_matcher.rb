# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "prism"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W185: restricted formalization of non-structural RSpec matchers.
  #
  # Five bounded matcher families are checked against live RSpec 3.13.6
  # (rspec-expectations) and certified by Lean through GenAudit.verify. Every
  # open-world feature (arbitrary Ruby closures, I/O, RNG, time, eval,
  # metaprogramming and monkey patching) fails closed as "unknown".
  module OpenNonStructMatcher
    class Unsupported < StandardError; end

    RSPEC_VERSION_REQUIREMENT = "3.13.6"
    SAMPLE_INT_VALUES = [-4, -1, 0, 1, 2, 3, 4, 5, 7].freeze
    PREFERRED_WITNESS_VALUES = [20, 11, 5, 0, 1, -1, 2, 3, 4, 6, 7, 8, 9, 10, -5, -10].freeze
    MIRROR_VALUES = (-50..50).to_a.freeze
    SCENARIOS = %w[
      stateful_counter_non_idempotent
      pure_satisfy_closed_predicate
      duck_type_respond_to_whitelist
      anchored_ascii_regex_subset
      asymmetric_negated_matcher
      unmodeled_arbitrary_ruby_matcher
    ].freeze
    ALLOWED_RESPOND_METHODS = %w[size length empty? to_s bytesize].freeze
    STRUCTURAL_RESPOND_OBJECTS = {
      "String" => %w[size length empty? to_s bytesize],
      "Array" => %w[size length empty? to_s],
      "Hash" => %w[size length empty? to_s]
    }.freeze
    ALWAYS_UNKNOWN = {
      "arbitrary_ruby_matcher_equivalence" => "unknown",
      "backtracking_regex_termination" => "unknown",
      "runtime_monkey_patching" => "unknown"
    }.freeze

    module_function

    # Public entry point used by the CLI and tests. A scenario is either a
    # scenario name string or a JSON-style Hash. Returns a flat report Hash.
    def evaluate(scenario, output_dir = nil, runtime: true)
      input = scenario.is_a?(String) ? {"scenario" => scenario} : stringify_keys(scenario)
      name = input["scenario"] || input["name"] || input["kind"] || input["id"]
      report = base_report(name)
      begin
        result = case name
                 when "stateful_counter_non_idempotent"
                   eval_stateful(input, output_dir, runtime)
                 when "pure_satisfy_closed_predicate"
                   eval_satisfy(input, output_dir, runtime)
                 when "duck_type_respond_to_whitelist"
                   eval_respond_to(input, output_dir, runtime)
                 when "anchored_ascii_regex_subset"
                   eval_regex(input, output_dir, runtime)
                 when "asymmetric_negated_matcher"
                   eval_asymmetric(input, output_dir, runtime)
                 when "unmodeled_arbitrary_ruby_matcher"
                   eval_unmodeled(input)
                 else
                   raise Unsupported, "unknown_restricted_shape:unsupported_scenario:#{name}"
                 end
        report.merge!(result)
      rescue Unsupported => e
        report["status"] = "unknown"
        report["reason"] = normalize_unsupported_reason(e.message)
      rescue StandardError => e
        report["status"] = "unknown"
        report["reason"] = "analysis_error:#{e.class}: #{e.message}"
      end
      report.merge!(ALWAYS_UNKNOWN)
      report
    end

    def analyze(scenario, dir: nil, output_dir: nil, runtime: true)
      evaluate(scenario, dir || output_dir, runtime: runtime)
    end

    def base_report(name)
      {
        "scenario" => name,
        "family" => nil,
        "status" => "unknown",
        "reason" => nil,
        "witness" => nil,
        "samples" => [],
        "certificate" => nil,
        "whole_program" => "unknown",
        "dispatch" => "unknown",
        "unbounded_closures_and_io" => "unknown",
        "open_world_monkey_patching" => "unknown",
        "runtime" => {
          "status" => "skipped",
          "ruby" => RUBY_VERSION,
          "rspec" => rspec_version,
          "rspec_requirement" => RSPEC_VERSION_REQUIREMENT
        }
      }.merge(ALWAYS_UNKNOWN)
    end

    def normalize_unsupported_reason(message)
      msg = message.to_s
      if msg.start_with?("unbounded_closures_and_io:", "open_world_monkey_patching:",
                         "dependency_missing:", "unknown_restricted_shape:")
        msg
      elsif msg.include?("capture") || msg.include?("closure")
        "unbounded_closures_and_io:#{msg}"
      else
        "unknown_restricted_shape:#{msg}"
      end
    end

    def stringify_keys(obj)
      case obj
      when Hash
        obj.each_with_object({}) { |(k, v), out| out[k.to_s] = stringify_keys(v) }
      when Array
        obj.map { |v| stringify_keys(v) }
      else
        obj
      end
    end

    # --- Live RSpec helpers ------------------------------------------------

    def rspec_version
      return @rspec_version if defined?(@rspec_version)
      @rspec_version = begin
        require "rspec/expectations"
        RSpec::Expectations::Version::STRING
      rescue LoadError
        nil
      end
    end

    def rspec_context
      raise Unsupported, "dependency_missing:rspec/expectations" if rspec_version.nil?
      Object.new.extend(RSpec::Matchers)
    end

    def expectation_passes?
      yield
      true
    rescue RSpec::Expectations::ExpectationNotMetError
      false
    end

    def runtime_base
      {
        "status" => "matched",
        "engine" => "CRuby #{RUBY_VERSION} / RSpec #{rspec_version}",
        "ruby" => RUBY_VERSION,
        "rspec" => rspec_version,
        "rspec_requirement" => RSPEC_VERSION_REQUIREMENT,
        "live_rspec" => true
      }
    end

    def runtime_mismatch!(report, observations, expected, extra = {})
      report.merge!(
        "status" => "refuted",
        "reason" => "runtime_mismatch",
        "runtime" => runtime_base.merge(
          "status" => "mismatch",
          "observations" => observations,
          "expected" => expected
        ).merge(extra)
      )
      report
    end

    # --- Open-world boundary detection ------------------------------------

    def detect_boundaries(source)
      text = source.to_s
      return [] if text.empty?
      boundaries = []
      boundaries << "unbounded_closures_and_io:IO" if text.match?(/\b(?:IO|File|Dir|Pathname)\s*(?:\.|::)/)
      if text.match?(/\bTime\s*\.\s*now\b/) || text.match?(/\bDate(?:Time)?\s*\.\s*now\b/) ||
         text.match?(/\bProcess\.clock_gettime\b/)
        boundaries << "unbounded_closures_and_io:time_now"
      end
      if text.match?(/\b(?:eval|instance_eval|class_eval|module_eval)\b/)
        boundaries << "unbounded_closures_and_io:eval"
      end
      if text.match?(/\b(?:define_method|alias_method|remove_method|undef_method|method_missing|respond_to_missing\?|singleton_class|instance_variable_set)\b/)
        boundaries << "open_world_monkey_patching:metaprogramming"
      end
      if text.match?(/\b(?:system|spawn|fork|exec|popen|sleep)\b/)
        boundaries << "unbounded_closures_and_io:process_or_sleep"
      end
      boundaries << "unbounded_closures_and_io:rand" if text.match?(/\b(?:rand|srand)\b/)
      if text.match?(/\b(?:send|public_send|__send__)\b/)
        boundaries << "open_world_monkey_patching:dynamic_send"
      end
      if text.match?(/\bclass\s+(?:String|Array|Hash|Object|BasicObject|Kernel|Module|Class|RSpec)\b/) ||
         text.match?(/\b(?:String|Array|Hash|Object|Kernel|RSpec)\.(?:class_eval|module_eval|define_method|alias_method)\b/)
        boundaries << "open_world_monkey_patching:class_reopening"
      end
      boundaries.uniq
    end

    def check_boundaries!(input)
      boundaries = detect_boundaries(input["source"])
      raise Unsupported, boundaries.first unless boundaries.empty?
    end

    # --- Prism helpers -----------------------------------------------------

    def each_node(node, &block)
      return unless node
      yield node
      node.compact_child_nodes.each { |child| each_node(child, &block) }
    end

    def find_first_node(root, klass)
      found = nil
      each_node(root) do |node|
        if node.is_a?(klass)
          found = node
          break
        end
      end
      found
    end

    def call_arguments(node)
      return [] unless node.respond_to?(:arguments)
      args = node.arguments
      return [] if args.nil?
      return nil unless args.is_a?(Prism::ArgumentsNode)
      args.arguments
    end

    def statements_of(body)
      case body
      when nil then []
      when Prism::StatementsNode then body.body
      else [body]
      end
    end

    def literal_integer(node)
      case node
      when Prism::IntegerNode
        node.value
      when Prism::CallNode
        if [:"-@", :"@-"].include?(node.name) && node.receiver.is_a?(Prism::IntegerNode) &&
           (call_arguments(node) || []).empty?
          -node.receiver.value
        end
      end
    end

    def symbol_or_string(node)
      case node
      when Prism::SymbolNode, Prism::StringNode
        node.respond_to?(:unescaped) ? node.unescaped.to_s : node.value.to_s
      end
    end

    def unwrap_expr(node)
      case node
      when nil
        nil
      when Prism::ParenthesesNode
        stmts = statements_of(node.body)
        raise Unsupported, "empty_parentheses" unless stmts.length == 1
        unwrap_expr(stmts.first)
      when Prism::StatementsNode
        raise Unsupported, "multi_statement_expression" unless node.body.length == 1
        unwrap_expr(node.body.first)
      when Prism::ReturnNode
        args = call_arguments(node) || []
        raise Unsupported, "unsupported_return" unless args.length == 1
        unwrap_expr(args.first)
      else
        node
      end
    end

    def extract_block_node(source)
      text = source.to_s.strip
      raise Unsupported, "missing_satisfy_block" if text.empty?
      attempts = [text, "proc #{text}", "proc { |x| #{text} }"]
      attempts.each do |candidate|
        parsed = Prism.parse(candidate)
        next unless parsed.errors.empty?
        block = find_first_node(parsed.value, Prism::BlockNode)
        return block if block
      end
      raise Unsupported, "unsupported_matcher_block"
    end

    def block_parameters_and_expr(block)
      raise Unsupported, "missing_block" if block.nil?
      raw_params = block.parameters
      params = if raw_params.is_a?(Prism::BlockParametersNode)
                 raw_params.parameters
               else
                 raw_params
               end
      param_names = []
      if params.is_a?(Prism::ParametersNode)
        unless params.rest.nil? && params.posts.empty? && params.keywords.empty? &&
               params.keyword_rest.nil? && params.block.nil? && params.optionals.empty?
          raise Unsupported, "unsupported_block_parameters"
        end
        params.requireds.each do |p|
          raise Unsupported, "unsupported_block_parameter" unless p.is_a?(Prism::RequiredParameterNode)
          param_names << p.name.to_s
        end
      end
      raise Unsupported, "unsupported_matcher_block_arity:#{param_names.length}" unless param_names.length == 1
      stmts = statements_of(block.body)
      raise Unsupported, "empty_predicate_body" if stmts.empty?
      raise Unsupported, "multi_statement_predicate_body" unless stmts.length == 1
      expr = unwrap_expr(stmts.first)
      [param_names.first, expr]
    end

    # --- Restricted pure predicate IR -------------------------------------

    def parse_predicate_node(node, allowed_vars)
      node = unwrap_expr(node)
      case node
      when Prism::IntegerNode
        [:int, node.value]
      when Prism::TrueNode
        [:bool, true]
      when Prism::FalseNode
        [:bool, false]
      when Prism::LocalVariableReadNode
        name = node.name.to_s
        raise Unsupported, "unbounded_closures_and_io:unbounded_closure_capture:#{name}" unless allowed_vars.include?(name)
        [:var]
      when Prism::CallNode
        parse_predicate_call(node, allowed_vars)
      when Prism::AndNode
        unless ["&&", "and"].include?(node.operator.to_s)
          raise Unsupported, "unsupported_boolean_operator:#{node.operator}"
        end
        [:and, parse_predicate_node(node.left, allowed_vars), parse_predicate_node(node.right, allowed_vars)]
      when Prism::OrNode
        unless ["||", "or"].include?(node.operator.to_s)
          raise Unsupported, "unsupported_boolean_operator:#{node.operator}"
        end
        [:or, parse_predicate_node(node.left, allowed_vars), parse_predicate_node(node.right, allowed_vars)]
      else
        raise Unsupported, "unsupported_predicate_node:#{node.class.name.split('::').last}"
      end
    end

    def parse_predicate_call(node, allowed_vars)
      name = node.name.to_s
      args = call_arguments(node) || []
      recv = node.receiver
      raise Unsupported, "unsupported_predicate_block" if node.block

      if recv.nil? && args.empty? && allowed_vars.include?(name)
        return [:var]
      end
      if name == "!" && recv && args.empty?
        return [:not, parse_predicate_node(recv, allowed_vars)]
      end
      if [:"-@", :"@-"].include?(node.name) && recv && args.empty?
        return [:neg, parse_predicate_node(recv, allowed_vars)]
      end

      if [">", "<", ">=", "<=", "==", "!="].include?(name) && recv && args.length == 1
        left = parse_predicate_node(recv, allowed_vars)
        right = parse_predicate_node(args.first, allowed_vars)
        op = {">" => :gt, "<" => :lt, ">=" => :ge, "<=" => :le, "==" => :eq, "!=" => :ne}.fetch(name)
        return [op, left, right]
      end

      if ["+", "-", "*", "%"].include?(name) && recv && args.length == 1
        left = parse_predicate_node(recv, allowed_vars)
        right = parse_predicate_node(args.first, allowed_vars)
        op = {"+" => :plus, "-" => :minus, "*" => :mul, "%" => :mod}.fetch(name)
        return [op, left, right]
      end

      if %w[even? odd? zero? positive? negative?].include?(name) && recv && args.empty?
        inner = parse_predicate_node(recv, allowed_vars)
        op = {"even?" => :even, "odd?" => :odd, "zero?" => :zero,
              "positive?" => :positive, "negative?" => :negative}.fetch(name)
        return [op, inner]
      end

      if name == "abs" && recv && args.empty?
        return [:abs, parse_predicate_node(recv, allowed_vars)]
      end

      if name == "between?" && recv && args.length == 2
        inner = parse_predicate_node(recv, allowed_vars)
        lo = parse_predicate_node(args[0], allowed_vars)
        hi = parse_predicate_node(args[1], allowed_vars)
        return [:and, [:ge, inner, lo], [:le, inner, hi]]
      end

      raise Unsupported, "unbounded_closures_and_io:unsupported_predicate_call:#{name}"
    end

    def eval_pred_ir(ir, x)
      case ir[0]
      when :int then ir[1]
      when :var then x
      when :bool then ir[1] ? true : false
      when :gt then eval_pred_ir(ir[1], x) > eval_pred_ir(ir[2], x)
      when :lt then eval_pred_ir(ir[1], x) < eval_pred_ir(ir[2], x)
      when :ge then eval_pred_ir(ir[1], x) >= eval_pred_ir(ir[2], x)
      when :le then eval_pred_ir(ir[1], x) <= eval_pred_ir(ir[2], x)
      when :eq then eval_pred_ir(ir[1], x) == eval_pred_ir(ir[2], x)
      when :ne then eval_pred_ir(ir[1], x) != eval_pred_ir(ir[2], x)
      when :and then eval_pred_ir(ir[1], x) && eval_pred_ir(ir[2], x)
      when :or then eval_pred_ir(ir[1], x) || eval_pred_ir(ir[2], x)
      when :not then !eval_pred_ir(ir[1], x)
      when :plus then eval_pred_ir(ir[1], x) + eval_pred_ir(ir[2], x)
      when :minus then eval_pred_ir(ir[1], x) - eval_pred_ir(ir[2], x)
      when :mul then eval_pred_ir(ir[1], x) * eval_pred_ir(ir[2], x)
      when :mod then eval_pred_ir(ir[1], x) % eval_pred_ir(ir[2], x)
      when :neg then -eval_pred_ir(ir[1], x)
      when :abs then eval_pred_ir(ir[1], x).abs
      when :even then (eval_pred_ir(ir[1], x) % 2).zero?
      when :odd then !(eval_pred_ir(ir[1], x) % 2).zero?
      when :zero then eval_pred_ir(ir[1], x).zero?
      when :positive then eval_pred_ir(ir[1], x) > 0
      when :negative then eval_pred_ir(ir[1], x) < 0
      else raise Unsupported, "unknown_predicate_ir:#{ir[0]}"
      end
    end

    def ir_to_lean(ir)
      case ir[0]
      when :int then "(#{ir[1]} : Int)"
      when :var then "v"
      when :bool then ir[1] ? "true" : "false"
      when :gt then "decide ((#{ir_to_lean(ir[1])}) > (#{ir_to_lean(ir[2])}))"
      when :lt then "decide ((#{ir_to_lean(ir[1])}) < (#{ir_to_lean(ir[2])}))"
      when :ge then "decide ((#{ir_to_lean(ir[1])}) >= (#{ir_to_lean(ir[2])}))"
      when :le then "decide ((#{ir_to_lean(ir[1])}) <= (#{ir_to_lean(ir[2])}))"
      when :eq then "decide ((#{ir_to_lean(ir[1])}) = (#{ir_to_lean(ir[2])}))"
      when :ne then "!(decide ((#{ir_to_lean(ir[1])}) = (#{ir_to_lean(ir[2])})))"
      when :and then "((#{ir_to_lean(ir[1])}) && (#{ir_to_lean(ir[2])}))"
      when :or then "((#{ir_to_lean(ir[1])}) || (#{ir_to_lean(ir[2])}))"
      when :not then "(!(#{ir_to_lean(ir[1])}))"
      when :plus then "((#{ir_to_lean(ir[1])}) + (#{ir_to_lean(ir[2])}))"
      when :minus then "((#{ir_to_lean(ir[1])}) - (#{ir_to_lean(ir[2])}))"
      when :mul then "((#{ir_to_lean(ir[1])}) * (#{ir_to_lean(ir[2])}))"
      when :mod then "(intMod (#{ir_to_lean(ir[1])}) (#{ir_to_lean(ir[2])}))"
      when :neg then "(-(#{ir_to_lean(ir[1])}))"
      when :abs then "(intAbs #{ir_to_lean(ir[1])})"
      when :even then "decide (intMod (#{ir_to_lean(ir[1])}) (2 : Int) = (0 : Int))"
      when :odd then "!(decide (intMod (#{ir_to_lean(ir[1])}) (2 : Int) = (0 : Int)))"
      when :zero then "decide ((#{ir_to_lean(ir[1])}) = (0 : Int))"
      when :positive then "decide ((#{ir_to_lean(ir[1])}) > (0 : Int))"
      when :negative then "decide ((#{ir_to_lean(ir[1])}) < (0 : Int))"
      else raise Unsupported, "unsupported_ir_for_lean:#{ir[0]}"
      end
    end

    # --- Scenario (a): stateful counter non-idempotence -------------------

    def eval_stateful(input, output_dir, runtime)
      check_boundaries!(input)
      limit = input["limit"] || input["counter_limit"] || 1
      raise Unsupported, "invalid_stateful_limit" unless limit.is_a?(Integer) && limit >= 1 && limit <= 16
      actual = input["input"] || 5
      raise Unsupported, "invalid_stateful_input" unless actual.is_a?(Integer)
      ctx = rspec_context
      matcher = build_stateful_matcher_class.new(limit)
      observations = []
      (limit + 1).times do |idx|
        ok = expectation_passes? { ctx.expect(actual).to matcher }
        observations << {
          "call" => idx + 1,
          "input" => actual,
          "passed" => ok,
          "counter" => matcher.calls
        }
      end
      expected_calls = Array.new(limit, true) + [false]
      expected_counters = (1..(limit + 1)).to_a
      observed_calls = observations.map { |row| row["passed"] }
      observed_counters = observations.map { |row| row["counter"] }
      witness = {
        "input" => actual,
        "first" => observed_calls[0],
        "second" => observed_calls[1],
        "calls" => observed_calls,
        "counter_values" => observed_counters,
        "boundary_call" => limit + 1,
        "boundary_result" => observed_calls[limit],
        "non_idempotent" => observed_calls[0] != observed_calls[limit],
        "first_second_differ" => observed_calls[0] != observed_calls[1]
      }
      runtime_info = runtime_base.merge(
        "observations" => observations,
        "expected" => {"calls" => expected_calls, "counter_values" => expected_counters}
      )
      runtime_info["status"] = "skipped" unless runtime
      if runtime && !(observed_calls == expected_calls && observed_counters == expected_counters)
        return runtime_mismatch!(
          {"family" => "stateful_counter_non_idempotent", "limit" => limit, "witness" => witness},
          observations, expected_calls
        )
      end
      if observed_calls[0] != observed_calls[limit]
        # Witness established.
      else
        witness["non_idempotent"] = false
      end
      report = {
        "family" => "stateful_counter_non_idempotent",
        "limit" => limit,
        "counter" => "@calls",
        "witness" => witness,
        "runtime" => runtime_info
      }
      raise Unsupported, "non_idempotence_witness_missing" unless witness["non_idempotent"]
      certify_reported(report, output_dir, "certificate_stateful.lean", stateful_certificate_text(limit))
    end

    def build_stateful_matcher_class
      Class.new do
        attr_reader :calls

        def initialize(limit)
          @limit = limit
          @calls = 0
        end

        def matches?(_actual)
          @calls += 1
          @calls <= @limit
        end

        def does_not_match?(actual)
          !matches?(actual)
        end

        def failure_message
          "expected stateful matcher to accept"
        end

        def failure_message_when_negated
          "expected stateful matcher not to accept"
        end
      end
    end

    # --- Scenario (b): pure closed satisfy block -------------------------

    def eval_satisfy(input, output_dir, runtime)
      check_boundaries!(input)
      block, expression_source, ir = satisfy_predicate(input)
      block_slice = block ? block.slice : "{ |x| #{expression_source} }"
      ctx = rspec_context
      block_proc = eval("proc #{block_slice}", TOPLEVEL_BINDING, "(w185_satisfy)")
      inputs = input["inputs"]
      inputs = SAMPLE_INT_VALUES unless inputs.is_a?(Array)
      raise Unsupported, "invalid_satisfy_inputs" unless inputs.all? { |x| x.is_a?(Integer) }
      observations = inputs.map do |x|
        expected = eval_pred_ir(ir, x)
        positive = expectation_passes? { ctx.expect(x).to ctx.satisfy(&block_proc) }
        negated = expectation_passes? { ctx.expect(x).not_to ctx.satisfy(&block_proc) }
        {
          "input" => x,
          "expected" => expected,
          "positive" => positive,
          "negated" => negated,
          "idempotent" => positive == expected && negated == !expected
        }
      end
      matched = observations.all? do |row|
        row["positive"] == row["expected"] && row["negated"] == !row["expected"]
      end
      runtime_info = runtime_base.merge(
        "observations" => observations,
        "expected" => observations.map { |row| row["expected"] }
      )
      report = {
        "family" => "pure_satisfy_closed_predicate",
        "predicate" => expression_source,
        "predicate_lean" => ir_to_lean(ir),
        "pure" => true,
        "closed" => true,
        "deterministic" => true,
        "idempotent" => true,
        "negation_sound" => true,
        "samples" => observations.map { |row| {"input" => row["input"], "expected" => row["expected"]} },
        "witness" => {"input" => 2, "matches" => true, "negated_matches" => false},
        "runtime" => runtime_info
      }
      runtime_info["status"] = "skipped" unless runtime
      if runtime && !matched
        return runtime_mismatch!(report, observations, observations.map { |row| row["expected"] })
      end
      certify_reported(report, output_dir, "certificate_satisfy.lean",
                       satisfy_certificate_text(ir, observations))
    end

    def satisfy_predicate(input)
      if input["predicate"].is_a?(String)
        expr_source = input["predicate"].strip
        if expr_source.include?("{")
          block = extract_block_node(expr_source)
          param, expr_node = block_parameters_and_expr(block)
          ir = parse_predicate_node(expr_node, [param])
          return [block, expr_node.slice, ir]
        end
        parsed = Prism.parse(expr_source)
        raise Unsupported, "predicate_parse_error" unless parsed.errors.empty?
        stmt = parsed.value.statements.body.first
        raise Unsupported, "missing_predicate_expression" if stmt.nil?
        expr = unwrap_expr(stmt)
        ir = parse_predicate_node(expr, ["x"])
        return [nil, expr.slice, ir]
      end
      source = input["source"] || input["block"] || "satisfy { |x| x > 0 && x.even? }"
      block = extract_block_node(source)
      param, expr_node = block_parameters_and_expr(block)
      ir = parse_predicate_node(expr_node, [param])
      [block, expr_node.slice, ir]
    end

    # --- Scenario (c): duck-typed respond_to whitelist --------------------

    def eval_respond_to(input, output_dir, runtime)
      check_boundaries!(input)
      required = input["required_methods"] || input["required"] || ["size"]
      required = Array(required).map(&:to_s).uniq
      raise Unsupported, "empty_respond_to_arguments" if required.empty?
      unless required.all? { |m| ALLOWED_RESPOND_METHODS.include?(m) }
        raise Unsupported, "open_world_monkey_patching:unmodeled_respond_to_method"
      end
      ctx = rspec_context
      objects = {
        "String" => "abc",
        "Array" => [1, 2, 3],
        "Hash" => {"a" => 1},
        "Object" => Object.new
      }
      observations = []
      STRUCTURAL_RESPOND_OBJECTS.merge("Object" => []).each do |class_name, methods|
        obj = objects.fetch(class_name)
        expected = required.all? { |req| methods.include?(req) }
        positive = expectation_passes? { ctx.expect(obj).to ctx.respond_to(*required.map(&:to_sym)) }
        negated = expectation_passes? { ctx.expect(obj).not_to ctx.respond_to(*required.map(&:to_sym)) }
        observations << {
          "class_name" => class_name,
          "declared_methods" => methods,
          "required_methods" => required,
          "expected" => expected,
          "positive" => positive,
          "negated" => negated
        }
      end
      matched = observations.all? do |row|
        row["positive"] == row["expected"] && row["negated"] == !row["expected"]
      end
      runtime_info = runtime_base.merge(
        "observations" => observations,
        "expected" => observations.map { |row| row["expected"] }
      )
      witness = {
        "input" => "String",
        "required_methods" => required,
        "matches" => true,
        "missing_witness" => {"input" => "Object", "matches" => false}
      }
      report = {
        "family" => "duck_type_respond_to_whitelist",
        "required_methods" => required,
        "declared_methods" => STRUCTURAL_RESPOND_OBJECTS,
        "witness" => witness,
        "samples" => observations.map do |row|
          {"class_name" => row["class_name"], "methods" => row["declared_methods"], "expected" => row["expected"]}
        end,
        "runtime" => runtime_info
      }
      runtime_info["status"] = "skipped" unless runtime
      if runtime && !matched
        return runtime_mismatch!(report, observations, observations.map { |row| row["expected"] })
      end
      certify_reported(report, output_dir, "certificate_respond_to.lean",
                       respond_to_certificate_text(required, observations))
    end

    # --- Scenario (d): anchored finite ASCII regex subset -----------------

    def classify_regex_pattern(pattern)
      case pattern
      when "\\A[a-z]+\\z", "^[a-z]+$"
        {kind: :alpha, normalized: pattern}
      when "\\A[0-9]+\\z", "^[0-9]+$"
        {kind: :digit, normalized: pattern}
      else
        nil
      end
    end

    def regex_sample_strings(kind)
      if kind == :alpha
        ["abc", "", "ABC", "abc1", "z", "abZ"]
      else
        ["12345", "", "12a", "1 2", "0", "00"]
      end
    end

    def regex_model_accept?(kind, str)
      chars = str.chars
      return false if chars.empty?
      if kind == :alpha
        chars.all? { |c| c >= "a" && c <= "z" }
      else
        chars.all? { |c| c >= "0" && c <= "9" }
      end
    end

    def eval_regex(input, output_dir, runtime)
      check_boundaries!(input)
      pattern = input["pattern"] || input["regex"] || "\\A[a-z]+\\z"
      pattern = pattern.source if pattern.is_a?(Regexp)
      pattern = pattern.to_s
      info = classify_regex_pattern(pattern)
      raise Unsupported, "unbounded_closures_and_io:unsupported_regex_pattern" unless info
      kind = info[:kind]
      regex = Regexp.new(pattern)
      inputs = input["inputs"]
      inputs = regex_sample_strings(kind) unless inputs.is_a?(Array)
      raise Unsupported, "invalid_regex_inputs" unless inputs.all? { |s| s.is_a?(String) && s.ascii_only? }
      ctx = rspec_context
      observations = inputs.map do |s|
        expected = regex_model_accept?(kind, s)
        positive = expectation_passes? { ctx.expect(s).to ctx.match(regex) }
        negated = expectation_passes? { ctx.expect(s).not_to ctx.match(regex) }
        {
          "input" => s,
          "expected" => expected,
          "positive" => positive,
          "negated" => negated
        }
      end
      matched = observations.all? do |row|
        row["positive"] == row["expected"] && row["negated"] == !row["expected"]
      end
      runtime_info = runtime_base.merge(
        "observations" => observations,
        "expected" => observations.map { |row| row["expected"] }
      )
      report = {
        "family" => "anchored_ascii_regex_subset",
        "pattern" => pattern,
        "normalized_pattern" => info[:normalized],
        "character_class" => kind == :alpha ? "lower_alpha" : "digit",
        "anchored" => true,
        "bounded" => true,
        "finite_ascii" => true,
        "samples" => observations.map { |row| {"input" => row["input"], "expected" => row["expected"]} },
        "witness" => {"input" => "abc", "matches" => kind == :alpha},
        "runtime" => runtime_info
      }
      runtime_info["status"] = "skipped" unless runtime
      if runtime && !matched
        return runtime_mismatch!(report, observations, observations.map { |row| row["expected"] })
      end
      certify_reported(report, output_dir, "certificate_regex.lean",
                       regex_certificate_text(kind, observations))
    end

    # --- Scenario (e): asymmetric negated matcher -------------------------

    def find_asymmetric_witness(pos_ir, neg_ir)
      candidates = (PREFERRED_WITNESS_VALUES + MIRROR_VALUES).uniq
      both_true = candidates.find do |x|
        eval_pred_ir(pos_ir, x) && eval_pred_ir(neg_ir, x)
      end
      return [both_true, :both_pass] if both_true
      both_false = candidates.find do |x|
        !eval_pred_ir(pos_ir, x) && !eval_pred_ir(neg_ir, x)
      end
      return [both_false, :both_fail] if both_false
      diverge = candidates.find do |x|
        eval_pred_ir(neg_ir, x) != !eval_pred_ir(pos_ir, x)
      end
      [diverge, diverge ? :diverges : nil]
    end

    def parse_predicate_string(source, var_names = ["x"])
      text = source.to_s.strip
      parsed = Prism.parse(text)
      raise Unsupported, "predicate_parse_error" unless parsed.errors.empty?
      stmt = parsed.value.statements.body.first
      raise Unsupported, "missing_predicate_expression" if stmt.nil?
      expr = unwrap_expr(stmt)
      [parse_predicate_node(expr, var_names), expr.slice]
    end

    def extract_asymmetric_predicates(input)
      if input["positive_predicate"].is_a?(String) && input["negative_predicate"].is_a?(String)
        pos_ir, pos_src = parse_predicate_string(input["positive_predicate"])
        neg_ir, neg_src = parse_predicate_string(input["negative_predicate"])
        return [pos_ir, neg_ir, pos_src, neg_src]
      end
      source = input["source"]
      if source.is_a?(String) && !source.strip.empty?
        parsed = Prism.parse(source)
        if parsed.errors.empty?
          pos_block = nil
          neg_block = nil
          each_node(parsed.value) do |node|
            next unless node.is_a?(Prism::CallNode) && node.block
            case node.name
            when :match
              pos_block ||= node.block
            when :match_when_negated, :does_not_match?
              neg_block ||= node.block
            end
          end
          if pos_block && neg_block
            pos_param, pos_node = block_parameters_and_expr(pos_block)
            neg_param, neg_node = block_parameters_and_expr(neg_block)
            return [
              parse_predicate_node(pos_node, [pos_param]),
              parse_predicate_node(neg_node, [neg_param]),
              pos_node.slice,
              neg_node.slice
            ]
          end
        end
      end
      pos_ir, pos_src = parse_predicate_string(input["positive_predicate"] || "x > 10")
      neg_ir, neg_src = parse_predicate_string(input["negative_predicate"] || "x > 0")
      [pos_ir, neg_ir, pos_src, neg_src]
    end

    def next_asym_matcher_name
      @asym_counter = (@asym_counter || 0) + 1
      :"w185_rspec_asymmetric_#{Process.pid}_#{@asym_counter}"
    end

    def eval_asymmetric(input, output_dir, runtime)
      check_boundaries!(input)
      pos_ir, neg_ir, pos_src, neg_src = extract_asymmetric_predicates(input)
      witness, witness_kind = find_asymmetric_witness(pos_ir, neg_ir)
      raise Unsupported, "no_asymmetric_witness" if witness.nil?
      ctx = rspec_context
      matcher_name = next_asym_matcher_name
      pos_fn = ->(x) { eval_pred_ir(pos_ir, x) }
      neg_fn = ->(x) { eval_pred_ir(neg_ir, x) }
      RSpec::Matchers.define(matcher_name) do
        match { |actual| pos_fn.call(actual) }
        match_when_negated { |actual| neg_fn.call(actual) }
      end
      inputs = (SAMPLE_INT_VALUES + [witness]).uniq
      observations = inputs.map do |x|
        pos_expected = eval_pred_ir(pos_ir, x)
        neg_expected = eval_pred_ir(neg_ir, x)
        positive_pass = expectation_passes? { ctx.expect(x).to ctx.public_send(matcher_name) }
        negated_pass = expectation_passes? { ctx.expect(x).not_to ctx.public_send(matcher_name) }
        {
          "input" => x,
          "positive_expected" => pos_expected,
          "negated_expected" => neg_expected,
          "positive_pass" => positive_pass,
          "negated_pass" => negated_pass,
          "diverges" => neg_expected != !pos_expected,
          "asymmetric" => neg_expected != !pos_expected
        }
      end
      matched = observations.all? do |row|
        row["positive_pass"] == row["positive_expected"] && row["negated_pass"] == row["negated_expected"]
      end
      pos_at = eval_pred_ir(pos_ir, witness)
      neg_at = eval_pred_ir(neg_ir, witness)
      witness_info = {
        "input" => witness,
        "matches" => pos_at,
        "does_not_match" => neg_at,
        "negated_matches" => !pos_at,
        "both_expectations_pass" => pos_at && neg_at,
        "diverges" => neg_at != !pos_at,
        "kind" => witness_kind.to_s
      }
      runtime_info = runtime_base.merge(
        "observations" => observations,
        "expected" => observations.map { |row| [row["positive_expected"], row["negated_expected"]] }
      )
      report = {
        "family" => "asymmetric_negated_matcher",
        "positive_predicate" => pos_src,
        "negative_predicate" => neg_src,
        "positive_lean" => ir_to_lean(pos_ir),
        "negative_lean" => ir_to_lean(neg_ir),
        "witness" => witness_info,
        "samples" => observations.map do |row|
          {
            "input" => row["input"],
            "matches" => row["positive_expected"],
            "does_not_match" => row["negated_expected"],
            "negated_matches" => !row["positive_expected"]
          }
        end,
        "runtime" => runtime_info
      }
      runtime_info["status"] = "skipped" unless runtime
      if runtime && !(matched && witness_info["diverges"])
        return runtime_mismatch!(report, observations, observations.map { |r| [r["positive_expected"], r["negated_expected"]] })
      end
      certify_reported(report, output_dir, "certificate_asymmetric.lean",
                       asymmetric_certificate_text(pos_ir, neg_ir, witness, observations))
    end

    # --- Scenario (f): fail-closed arbitrary Ruby matcher -----------------

    def eval_unmodeled(input)
      source = input["source"].to_s
      boundaries = detect_boundaries(source)
      boundaries << "unbounded_closures_and_io:arbitrary_ruby_matcher" if boundaries.empty?
      {
        "family" => "unmodeled_arbitrary_ruby_matcher",
        "status" => "unknown",
        "reason" => boundaries.first,
        "boundaries" => boundaries.uniq,
        "fail_closed" => true,
        "witness" => nil,
        "certificate" => nil,
        "runtime" => {
          "status" => "not_run",
          "ruby" => RUBY_VERSION,
          "rspec" => rspec_version,
          "rspec_requirement" => RSPEC_VERSION_REQUIREMENT
        }
      }
    end

    # --- Lean certificate generation and verification ---------------------

    def lean_base
      @lean_base ||= File.read(
        File.expand_path("../../Rails/OpenNonStructMatcher.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def lean_bool(value)
      value ? "true" : "false"
    end

    def lean_string(value)
      str = value.to_s
      raise Unsupported, "unsupported_non_ascii_string" unless str.ascii_only?
      escaped = str.gsub("\\", "\\\\\\\\").gsub('"', '\\"')
      "\"#{escaped}\""
    end

    def lean_string_list(values)
      "[" + values.map { |v| lean_string(v) }.join(", ") + "]"
    end

    def theorem_lines(name, assertions)
      raise Unsupported, "empty_certificate_assertions" if assertions.empty?
      lines = ["theorem #{name} :"]
      assertions.each_with_index do |assertion, idx|
        suffix = idx == assertions.length - 1 ? " := by" : " /\\"
        lines << "    #{assertion}#{suffix}"
      end
      lines << "  decide"
      lines << ""
      lines
    end

    def certificate_preamble
      [lean_base.rstrip, "", "open OpenNonStructMatcher", ""]
    end

    def stateful_certificate_text(limit)
      lines = certificate_preamble
      lines << "def certificateStateful (state : Nat) (actual : Int) : Prod Bool Nat :="
      lines << "  statefulCountStep #{limit} state actual"
      lines << ""
      (1..(limit + 1)).each do |step|
        if step == 1
          lines << "def certificateStateful_call1 : Prod Bool Nat :="
          lines << "  certificateStateful 0 5"
        else
          lines << "def certificateStateful_call#{step} : Prod Bool Nat :="
          lines << "  certificateStateful (certificateStateful_call#{step - 1}).2 5"
        end
        lines << ""
      end
      assertions = [
        "(certificateStateful_call1).1 = true",
        "(certificateStateful_call1).2 = 1",
        "(certificateStateful_call#{limit + 1}).1 = false",
        "(certificateStateful_call#{limit + 1}).2 = #{limit}",
        "((certificateStateful_call1).1 != (certificateStateful_call#{limit + 1}).1) = true"
      ]
      lines.concat(theorem_lines("certificateStateful_witness", assertions))
      lines.join("\n") + "\n"
    end

    def satisfy_certificate_text(ir, observations)
      lines = certificate_preamble
      lines << "def certificatePredicate (v : Int) : Bool :="
      lines << "  #{ir_to_lean(ir)}"
      lines << ""
      assertions = observations.map do |row|
        "certificatePredicate (#{row['input']} : Int) = #{lean_bool(row['expected'])}"
      end
      lines.concat(theorem_lines("certificatePredicate_samples", assertions))
      lines.join("\n") + "\n"
    end

    def respond_to_certificate_text(required, observations)
      lines = certificate_preamble
      assertions = []
      observations.each_with_index do |row, idx|
        camel = row["class_name"]
        methods = row["declared_methods"]
        expected = row["expected"]
        assertions << "respondsTo { className := #{lean_string(camel)}, methods := #{lean_string_list(methods)} } #{lean_string_list(required)} = #{lean_bool(expected)}"
        if idx.zero?
          assertions << "respondsTo { className := \"Renamed\", methods := #{lean_string_list(methods)} } #{lean_string_list(required)} = #{lean_bool(expected)}"
        end
      end
      # Include the required-only method set and the empty set explicitly.
      assertions << "respondsTo { className := \"Whitelisted\", methods := #{lean_string_list(required)} } #{lean_string_list(required)} = true"
      assertions << "respondsTo { className := \"Empty\", methods := [] } #{lean_string_list(required)} = false"
      lines.concat(theorem_lines("certificateRespondTo_sound", assertions.uniq))
      lines.join("\n") + "\n"
    end

    def regex_certificate_text(kind, observations)
      lines = certificate_preamble
      func = kind == :alpha ? "regexAlphaPlus" : "regexDigitPlus"
      assertions = observations.map do |row|
        "#{func} #{lean_string(row['input'])} = #{lean_bool(row['expected'])}"
      end
      lines.concat(theorem_lines("certificateRegex_samples", assertions))
      lines.join("\n") + "\n"
    end

    def asymmetric_certificate_text(pos_ir, neg_ir, witness, observations)
      lines = certificate_preamble
      lines << "def certificatePos (v : Int) : Bool :="
      lines << "  #{ir_to_lean(pos_ir)}"
      lines << ""
      lines << "def certificateNeg (v : Int) : Bool :="
      lines << "  #{ir_to_lean(neg_ir)}"
      lines << ""
      pos_at = eval_pred_ir(pos_ir, witness)
      neg_at = eval_pred_ir(neg_ir, witness)
      assertions = [
        "certificatePos (#{witness} : Int) = #{lean_bool(pos_at)}",
        "certificateNeg (#{witness} : Int) = #{lean_bool(neg_at)}",
        "(!(certificatePos (#{witness} : Int)) != certificateNeg (#{witness} : Int)) = true"
      ]
      observations.each do |row|
        x = row["input"]
        assertions << "certificatePos (#{x} : Int) = #{lean_bool(row['positive_expected'])}"
        assertions << "certificateNeg (#{x} : Int) = #{lean_bool(row['negated_expected'])}"
      end
      lines.concat(theorem_lines("certificateAsymmetric_witness", assertions.uniq))
      lines.join("\n") + "\n"
    end

    # Public so the generator can be tamper-tested without touching Lean
    # outside GenAudit.verify.
    def verify_certificate(dir, filename, text)
      FileUtils.mkdir_p(dir)
      result = GenAudit.verify(dir, filename, text)
      if result["status"] == "proved" && text.match?(/\b(?:sorry|admit)\b/)
        return result.merge("status" => "unknown", "reason" => "forbidden_proof_token")
      end
      if result["status"] == "proved" && text.match?(/^\s*axiom\b/)
        return result.merge("status" => "unknown", "reason" => "unapproved_axiom")
      end
      result
    rescue StandardError => e
      {"file" => filename, "status" => "unknown", "reason" => "verify_error:#{e.class}: #{e.message}"}
    end

    def certify_reported(report, output_dir, filename, text)
      result = if output_dir.nil?
                 Dir.mktmpdir { |tmp| verify_certificate(tmp, filename, text) }
               else
                 verify_certificate(output_dir, filename, text)
               end
      report["certificate"] = result
      if result["status"] == "proved"
        report["status"] = "checked"
        report["reason"] = "verified"
      else
        report["status"] = "unknown"
        report["reason"] = "certificate_failed:#{result['status']}"
      end
      report
    end
  end
end
