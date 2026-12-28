# frozen_string_literal: true

require "prism"
require "json"
require "digest"
require "fileutils"
require_relative "gen_audit"
require_relative "gen05"

module RailsFormal
  # W71: static verification of Ruby custom RSpec-style matchers whose
  # predicate is a pure integer/ivar expression.  Prism syntax trees and the
  # actual CRuby 3.4.13 YARV instruction sequence are extracted independently
  # and cross-checked before a Lean certificate is produced.  Dynamic dispatch,
  # monkey patching, arbitrary side effects and unobserved inputs remain
  # explicitly "unknown".
  module GenMatcherChain
    class Unsupported < StandardError; end

    CMP_NAMES = {
      :<= => "le", :< => "lt", :>= => "ge", :> => "gt", :== => "eq", :!= => "ne"
    }.freeze
    CMP_BY_OPCODE = {
      opt_le: "le", opt_lt: "lt", opt_ge: "ge", opt_gt: "gt", opt_eq: "eq", opt_neq: "ne"
    }.freeze
    BINARY_NAMES = { :+ => "add", :- => "sub", :* => "mul" }.freeze
    BINARY_OPCODES = { opt_plus: "add", opt_minus: "sub", opt_mult: "mul" }.freeze
    CMP_LEAN = {
      "lt" => "Cmp.lt", "le" => "Cmp.le", "gt" => "Cmp.gt",
      "ge" => "Cmp.ge", "eq" => "Cmp.eq", "ne" => "Cmp.ne"
    }.freeze
    SAMPLE_VALUES = (-8..12).to_a.freeze
    INIT_ARG_VALUES = [5, 3, 2, 1].freeze
    CHAIN_ARG_VALUES = [3, 2, 1].freeze

    class IvarVisitor < Prism::Visitor
      attr_reader :reads, :writes

      def initialize
        super()
        @reads = []
        @writes = []
      end

      def visit_instance_variable_read_node(node)
        @reads << node.name.to_s
        super
      end

      def visit_instance_variable_write_node(node)
        @writes << node.name.to_s
        super
      end

      def visit_instance_variable_operator_write_node(node)
        @writes << node.name.to_s
        super
      end

      def visit_instance_variable_or_write_node(node)
        @writes << node.name.to_s
        super
      end

      def visit_instance_variable_and_write_node(node)
        @writes << node.name.to_s
        super
      end

      def visit_instance_variable_target_node(node)
        @writes << node.name.to_s
        super
      end
    end

    class PrismCollector < Prism::Visitor
      attr_reader :classes, :defines

      def initialize
        super()
        @classes = []
        @defines = []
      end

      def visit_class_node(node)
        @classes << node
        super
      end

      def visit_call_node(node)
        @defines << node if rspec_define_call?(node)
        super
      end

      private

      def rspec_define_call?(node)
        return false unless node.name == :define

        receiver = node.receiver
        return false unless receiver

        constant_name(receiver) == "RSpec::Matchers" && !node.block.nil?
      end

      def constant_name(node)
        case node
        when Prism::ConstantReadNode
          node.name.to_s
        when Prism::ConstantPathNode
          parent = node.parent ? constant_name(node.parent) : ""
          [parent, node.name.to_s].reject(&:empty?).join("::")
        else
          nil
        end
      end
    end

    module_function

    def analyze(source, path: "matcher.rb", dir: nil)
      prism_rows = prism_matchers(source)
      yarv_rows = yarv_matchers(source, path)
      matchers = merge_matchers(prism_rows, yarv_rows, dir: dir)
      {
        "whole_program" => "unknown",
        "dispatch" => "unknown",
        "arbitrary_matcher_equivalence" => "unknown",
        "matchers" => matchers
      }
    end

    def prism_matchers(source)
      parsed = Prism.parse(source)
      unless parsed.errors.empty?
        error = parsed.errors.first
        return [{
          "name" => "parse_error",
          "kind" => "unknown",
          "error" => "prism_parse_error: line #{error.location.start_line}: #{error.message}"
        }]
      end

      collector = PrismCollector.new
      parsed.value.accept(collector)
      rows = []
      collector.classes.each do |node|
        rows << extract_prism_class(node)
      end
      collector.defines.each do |node|
        rows << extract_prism_define(node)
      end
      rows
    rescue Unsupported => e
      [{"name" => "parse_error", "kind" => "unknown", "error" => e.message}]
    end

    def yarv_matchers(source, path)
      path_string = path.to_s
      iseq = RubyVM::InstructionSequence.compile(source, path_string, File.expand_path(path_string))
      top = iseq.to_a
      rows = []
      collect_defineclasses(top).each do |name, class_iseq|
        rows << extract_yarv_class(name, class_iseq)
      end
      collect_define_calls(top).each do |name, block_iseq|
        rows << extract_yarv_define(name, block_iseq)
      end
      rows
    rescue SyntaxError => e
      [{
        "name" => "parse_error", "kind" => "unknown",
        "error" => "yarv_syntax_error: #{e.message.lines.first.to_s.strip}"
      }]
    rescue StandardError => e
      [{"name" => "parse_error", "kind" => "unknown", "error" => "yarv_error: #{e.message}"}]
    end

    # ------------------------------------------------------------------
    # Prism extraction
    # ------------------------------------------------------------------

    def constant_name(node)
      case node
      when Prism::ConstantReadNode
        node.name.to_s
      when Prism::ConstantPathNode
        parent = node.parent ? constant_name(node.parent) : ""
        [parent, node.name.to_s].reject(&:empty?).join("::")
      else
        nil
      end
    end

    def statements_of(body)
      case body
      when nil then []
      when Prism::StatementsNode then body.body
      else [body]
      end
    end

    def declared_params(parameters_node)
      node = parameters_node
      node = node.parameters if node.is_a?(Prism::BlockParametersNode)
      return [] if node.nil?
      raise Unsupported, "unsupported_parameters" unless node.is_a?(Prism::ParametersNode)
      unless node.optionals.empty? && node.rest.nil? && node.posts.empty? &&
             node.keywords.empty? && node.keyword_rest.nil? && node.block.nil?
        raise Unsupported, "unsupported_parameters"
      end

      node.requireds.map do |param|
        raise Unsupported, "unsupported_parameter" unless param.is_a?(Prism::RequiredParameterNode)

        param.name.to_s
      end
    end

    def call_arguments(node)
      args = node.arguments
      return [] if args.nil?
      return nil unless args.is_a?(Prism::ArgumentsNode)

      args.arguments
    end

    def literal_integer(node)
      case node
      when Prism::IntegerNode
        node.value
      when Prism::CallNode
        if [:"-@", :"@-"].include?(node.name) && node.receiver.is_a?(Prism::IntegerNode) &&
           call_arguments(node) == [] && node.block.nil?
          -node.receiver.value
        end
      end
    end

    def assignment_value(node, params)
      if node.is_a?(Prism::LocalVariableReadNode)
        index = params.index(node.name.to_s)
        raise Unsupported, "unknown_argument:#{node.name}" unless index

        [:arg, index]
      else
        value = literal_integer(node)
        raise Unsupported, "unsupported_assignment_value" if value.nil?

        [:const, value]
      end
    end

    def extract_assignment_steps(statements, params, allow_self_tail: false)
      steps = []
      statements.each_with_index do |statement, index|
        if allow_self_tail && statement.is_a?(Prism::SelfNode)
          raise Unsupported, "chain_self_must_be_last" unless index == statements.length - 1

          next
        end
        unless statement.is_a?(Prism::InstanceVariableWriteNode)
          raise Unsupported, "unsupported_assignment_statement"
        end

        steps << [statement.name.to_s, assignment_value(statement.value, params)]
      end
      steps
    end

    def unwrap_parentheses(node)
      while node.is_a?(Prism::ParenthesesNode)
        statements = statements_of(node.body)
        raise Unsupported, "empty_parentheses" unless statements.length == 1

        node = statements.first
      end
      node
    end

    def convert_expr(node, actual_name)
      node = unwrap_parentheses(node)
      case node
      when Prism::IntegerNode
        ["lit", node.value]
      when Prism::LocalVariableReadNode
        name = node.name.to_s
        raise Unsupported, "unsupported_local:#{name}" unless name == actual_name

        ["actual"]
      when Prism::InstanceVariableReadNode
        ["ivar", node.name.to_s]
      when Prism::CallNode
        raise Unsupported, "unsupported_method_call:#{node.name}" if node.block || node.safe_navigation?

        args = call_arguments(node)
        raise Unsupported, "unsupported_method_call:#{node.name}" if args.nil?

        name = node.name
        if BINARY_NAMES.key?(name)
          unless node.receiver && args.length == 1
            raise Unsupported, "unsupported_operator_shape:#{name}"
          end
          [BINARY_NAMES.fetch(name),
           convert_expr(node.receiver, actual_name), convert_expr(args.first, actual_name)]
        elsif [:"-@", :"@-"].include?(name)
          unless node.receiver && args.empty?
            raise Unsupported, "unsupported_unary_minus"
          end
          ["neg", convert_expr(node.receiver, actual_name)]
        elsif name == :"+@"
          unless node.receiver && args.empty?
            raise Unsupported, "unsupported_unary_plus"
          end
          convert_expr(node.receiver, actual_name)
        elsif name == :abs
          unless node.receiver && args.empty?
            raise Unsupported, "unsupported_abs_call"
          end
          ["abs", convert_expr(node.receiver, actual_name)]
        else
          raise Unsupported, "unknown_method_call:#{name}"
        end
      else
        raise Unsupported, "unsupported_expression:#{node.class.name.split('::').last}"
      end
    end

    def convert_predicate(node, actual_name)
      node = unwrap_parentheses(node)
      unless node.is_a?(Prism::CallNode)
        raise Unsupported, "unsupported_predicate"
      end
      raise Unsupported, "unsupported_predicate_call" if node.block || node.safe_navigation?

      cmp = CMP_NAMES[node.name]
      raise Unsupported, "unsupported_comparison:#{node.name}" unless cmp

      args = call_arguments(node)
      unless node.receiver && args && args.length == 1
        raise Unsupported, "unsupported_comparison_shape:#{node.name}"
      end

      {
        "cmp" => cmp,
        "lhs" => convert_expr(node.receiver, actual_name),
        "rhs" => convert_expr(args.first, actual_name)
      }
    end

    def predicate_from_body(body, actual_name)
      statements = statements_of(body)
      raise Unsupported, "predicate_must_be_single_statement" unless statements.length == 1

      convert_predicate(statements.first, actual_name)
    end

    def complement_matches?(node, actual_name)
      node = unwrap_parentheses(node)
      return false unless node.is_a?(Prism::CallNode)
      return false unless node.name == :! && node.block.nil?
      return false unless call_arguments(node) == []
      return false unless node.receiver

      inner = unwrap_parentheses(node.receiver)
      return false unless inner.is_a?(Prism::CallNode)
      return false unless inner.name == :matches? && inner.receiver.nil? && inner.block.nil?
      return false if inner.safe_navigation?

      args = call_arguments(inner)
      return false unless args && args.length == 1

      arg = args.first
      arg.is_a?(Prism::LocalVariableReadNode) && arg.name.to_s == actual_name
    end

    def collect_ivar_sets(body)
      visitor = IvarVisitor.new
      body&.accept(visitor)
      [visitor.reads.uniq.sort, visitor.writes.uniq.sort]
    end

    def extract_prism_class(node)
      name = constant_name(node.constant_path)
      raise Unsupported, "anonymous_class" unless name

      record = {
        "name" => name, "kind" => "class", "init_steps" => [], "init_ivars" => [],
        "chains" => [], "read_ivars" => [], "predicate" => nil,
        "does_not_match" => nil, "error" => nil
      }
      methods = {}
      statements_of(node.body).each do |statement|
        next unless statement.is_a?(Prism::DefNode) && statement.receiver.nil?

        methods[statement.name.to_s] = statement
      end
      unless methods.key?("matches?")
        record["error"] = "missing_matches"
        return record
      end

      begin
        if methods["initialize"]
          params = declared_params(methods["initialize"].parameters)
          statements = statements_of(methods["initialize"].body)
          unless statements.all? { |st| st.is_a?(Prism::InstanceVariableWriteNode) }
            raise Unsupported, "unsupported_initialize_statement"
          end
          record["init_steps"] = extract_assignment_steps(statements, params)
          record["init_ivars"] = record["init_steps"].map(&:first).uniq.sort
        end
      rescue Unsupported => e
        record["error"] ||= e.message
      end

      methods.each do |method_name, method_node|
        next if %w[initialize matches? does_not_match?].include?(method_name)

        visitor = IvarVisitor.new
        method_node.body&.accept(visitor)
        next if visitor.writes.empty?

        begin
          params = declared_params(method_node.parameters)
          statements = statements_of(method_node.body)
          unless statements.last.is_a?(Prism::SelfNode)
            raise Unsupported, "chain_must_return_self:#{method_name}"
          end
          steps = extract_assignment_steps(statements, params, allow_self_tail: true)
          raise Unsupported, "empty_chain_steps:#{method_name}" if steps.empty?
          record["chains"] << { "name" => method_name, "steps" => steps }
        rescue Unsupported => e
          record["error"] ||= e.message
        end
      end

      matches_node = methods["matches?"]
      begin
        params = declared_params(matches_node.parameters)
        raise Unsupported, "matches_arity" unless params.length == 1

        actual_name = params.first
        reads, writes = collect_ivar_sets(matches_node.body)
        record["read_ivars"] |= reads
        if writes.any?
          record["error"] ||= "ivar_write_in_matches:#{writes.join(',')}"
        else
          record["predicate"] = predicate_from_body(matches_node.body, actual_name)
        end
      rescue Unsupported => e
        record["error"] ||= e.message
      end

      if methods["does_not_match?"]
        dn_node = methods["does_not_match?"]
        begin
          params = declared_params(dn_node.parameters)
          raise Unsupported, "does_not_match_arity" unless params.length == 1

          actual_name = params.first
          reads, writes = collect_ivar_sets(dn_node.body)
          record["read_ivars"] |= reads
          if writes.any?
            record["error"] ||= "ivar_write_in_does_not_match:#{writes.join(',')}"
          else
            statements = statements_of(dn_node.body)
            if statements.length == 1 && complement_matches?(statements.first, actual_name)
              record["does_not_match"] = { "kind" => "complement" }
            else
              record["does_not_match"] = {
                "kind" => "predicate",
                "predicate" => predicate_from_body(dn_node.body, actual_name)
              }
            end
          end
        rescue Unsupported => e
          record["error"] ||= e.message
        end
      end

      record["read_ivars"] = record["read_ivars"].uniq.sort
      record
    end

    def symbol_name(node)
      raise Unsupported, "expected_symbol" unless node.is_a?(Prism::SymbolNode)

      node.unescaped.to_s
    end

    def extract_prism_define(node)
      args = call_arguments(node)
      raise Unsupported, "define_arguments" unless args && args.length == 1

      name = symbol_name(args.first)
      block = node.block
      raise Unsupported, "define_block" unless block.is_a?(Prism::BlockNode)

      record = {
        "name" => name, "kind" => "rspec_define", "init_steps" => [],
        "init_ivars" => [], "chains" => [], "read_ivars" => [],
        "predicate" => nil, "does_not_match" => nil, "error" => nil
      }
      begin
        params = declared_params(block.parameters)
      rescue Unsupported => e
        record["error"] ||= e.message
        return record
      end

      statements_of(block.body).each do |statement|
        if statement.is_a?(Prism::InstanceVariableWriteNode)
          begin
            step = [statement.name.to_s, assignment_value(statement.value, params)]
            record["init_steps"] << step
          rescue Unsupported => e
            record["error"] ||= e.message
          end
        elsif statement.is_a?(Prism::CallNode) && statement.receiver.nil? && statement.name == :chain
          begin
            chain_args = call_arguments(statement)
            unless chain_args && chain_args.length == 1 && statement.block.is_a?(Prism::BlockNode)
              raise Unsupported, "unsupported_chain_shape"
            end
            chain_name = symbol_name(chain_args.first)
            chain_params = declared_params(statement.block.parameters)
            chain_statements = statements_of(statement.block.body)
            steps = extract_assignment_steps(chain_statements, chain_params, allow_self_tail: true)
            raise Unsupported, "empty_chain_steps:#{chain_name}" if steps.empty?

            record["chains"] << { "name" => chain_name, "steps" => steps }
          rescue Unsupported => e
            record["error"] ||= e.message
          end
        elsif statement.is_a?(Prism::CallNode) && statement.receiver.nil? && statement.name == :match
          begin
            match_args = call_arguments(statement)
            unless match_args && match_args.empty? && statement.block.is_a?(Prism::BlockNode)
              raise Unsupported, "unsupported_match_shape"
            end
            match_params = declared_params(statement.block.parameters)
            raise Unsupported, "match_arity" unless match_params.length == 1

            actual_name = match_params.first
            reads, writes = collect_ivar_sets(statement.block.body)
            record["read_ivars"] |= reads
            if writes.any?
              record["error"] ||= "ivar_write_in_matches:#{writes.join(',')}"
            else
              record["predicate"] = predicate_from_body(statement.block.body, actual_name)
            end
          rescue Unsupported => e
            record["error"] ||= e.message
          end
        else
          record["error"] ||= "unsupported_define_statement:#{statement.class.name.split('::').last}"
        end
      end

      record["init_ivars"] = record["init_steps"].map(&:first).uniq.sort
      record["read_ivars"] = record["read_ivars"].uniq.sort
      record["error"] ||= "missing_match" if record["predicate"].nil? && record["error"].nil?
      record
    end

    # ------------------------------------------------------------------
    # YARV extraction
    # ------------------------------------------------------------------

    def yarv_iseq?(value)
      value.is_a?(Array) && value[0].is_a?(String) &&
        value[0].start_with?("YARVInstructionSequence")
    end

    def iseq_local_size(iseq)
      iseq[4].is_a?(Hash) ? iseq[4].fetch(:local_size, 0) : 0
    end

    def iseq_lead_num(iseq)
      args = iseq[11]
      args.is_a?(Hash) ? (args[:lead_num] || 0) : 0
    end

    def iseq_body(iseq)
      iseq[13]
    end

    def local_index(iseq, slot)
      size = iseq_local_size(iseq)
      slot.is_a?(Integer) ? size + 2 - slot : nil
    end

    def collect_defineclasses(iseq)
      rows = []
      iseq_body(iseq).each do |instruction|
        next unless instruction.is_a?(Array)

        if instruction[0] == :defineclass && yarv_iseq?(instruction[2])
          rows << [instruction[1].to_s, instruction[2]]
        end
        instruction.each do |part|
          rows.concat(collect_defineclasses(part)) if yarv_iseq?(part) && part != iseq
        end
      end
      rows
    end

    def collect_define_calls(iseq)
      rows = []
      body = iseq_body(iseq)
      body.each_with_index do |instruction, index|
        next unless instruction.is_a?(Array)

        if [:send, :opt_send_without_block].include?(instruction[0]) &&
           instruction[1].is_a?(Hash) && instruction[1][:mid] == :define
          block_iseq = instruction.drop(2).find { |part| yarv_iseq?(part) }
          if block_iseq
            name = preceding_symbol_name(body, index)
            rows << [name.to_s, block_iseq]
          end
        end
        instruction.each do |part|
          rows.concat(collect_define_calls(part)) if yarv_iseq?(part) && part != iseq
        end
      end
      rows
    end

    def preceding_symbol_name(body, index)
      cursor = index - 1
      while cursor >= 0
        instruction = body[cursor]
        if instruction.is_a?(Array)
          return instruction[1] if instruction[0] == :putobject &&
                                   (instruction[1].is_a?(Symbol) || instruction[1].is_a?(String))
        end
        cursor -= 1
      end
      nil
    end

    def local_argument_index(iseq, slot)
      index = local_index(iseq, slot)
      lead = iseq_lead_num(iseq)
      return nil unless index && index >= 0 && index < lead

      index
    end

    def yarv_assignments(iseq, role:)
      stack = []
      assignments = []
      saw_self = false
      saw_leave = false
      lead = iseq_lead_num(iseq)

      iseq_body(iseq).each do |instruction|
        next unless instruction.is_a?(Array)

        opcode = instruction[0]
        case opcode
        when :getlocal_WC_0
          index = local_argument_index(iseq, instruction[1])
          raise Unsupported, "unsupported_yarv_local:#{instruction[1]}" unless index

          stack << [:arg, index]
        when :putobject
          value = instruction[1]
          raise Unsupported, "unsupported_yarv_constant" unless value.is_a?(Integer)

          stack << [:const, value]
        when :putobject_INT2FIX_0_
          stack << [:const, 0]
        when :putobject_INT2FIX_1_
          stack << [:const, 1]
        when :dup
          raise Unsupported, "yarv_dup_empty_stack" if stack.empty?

          stack << stack.last
        when :putself
          saw_self = true
          stack << [:self, nil]
        when :setinstancevariable
          value = stack.pop
          unless value && [:arg, :const].include?(value[0])
            raise Unsupported, "unsupported_yarv_ivar_value"
          end
          assignments << [instruction[1].to_s, value]
        when :leave
          saw_leave = true
          break
        else
          raise Unsupported, "unsupported_yarv_opcode:#{opcode}"
        end
      end

      raise Unsupported, "yarv_missing_leave" unless saw_leave
      if role == :init && saw_self
        raise Unsupported, "unsupported_initialize_self"
      end
      if role == :chain && !saw_self
        raise Unsupported, "chain_must_return_self"
      end
      if lead < 0
        raise Unsupported, "invalid_arity"
      end

      assignments
    end

    def extract_yarv_class(name, iseq)
      record = {
        "name" => name, "kind" => "class", "init_steps" => [], "init_ivars" => [],
        "chains" => [], "read_ivars" => [], "predicate_ops" => nil,
        "does_not_match" => nil, "error" => nil
      }
      methods = {}
      iseq_body(iseq).each do |instruction|
        next unless instruction.is_a?(Array) && instruction[0] == :definemethod

        methods[instruction[1].to_s] = instruction[2] if yarv_iseq?(instruction[2])
      end
      record["error"] = "missing_matches" unless methods.key?("matches?")
      return record if record["error"]

      begin
        if methods["initialize"]
          record["init_steps"] = yarv_assignments(methods["initialize"], role: :init)
          record["init_ivars"] = record["init_steps"].map(&:first).uniq.sort
        end
      rescue Unsupported => e
        record["error"] ||= e.message
      end

      methods.each do |method_name, method_iseq|
        next if %w[initialize matches? does_not_match?].include?(method_name)

        has_write = iseq_body(method_iseq).any? do |instruction|
          instruction.is_a?(Array) && instruction[0] == :setinstancevariable
        end
        next unless has_write

        begin
          steps = yarv_assignments(method_iseq, role: :chain)
          raise Unsupported, "empty_chain_steps:#{method_name}" if steps.empty?

          record["chains"] << { "name" => method_name, "steps" => steps }
        rescue Unsupported => e
          record["error"] ||= e.message
        end
      end

      begin
        predicate = parse_yarv_predicate(methods["matches?"], actual_index: 0)
        record["predicate_ops"] = predicate["ops"]
        record["read_ivars"] |= predicate["read_ivars"]
      rescue Unsupported => e
        record["error"] ||= e.message
      end

      if methods["does_not_match?"]
        begin
          complement = parse_yarv_complement(methods["does_not_match?"], actual_index: 0)
          if complement
            record["does_not_match"] = { "kind" => "complement" }
          else
            predicate = parse_yarv_predicate(methods["does_not_match?"], actual_index: 0)
            record["does_not_match"] = {
              "kind" => "predicate", "ops" => predicate["ops"]
            }
            record["read_ivars"] |= predicate["read_ivars"]
          end
        rescue Unsupported => e
          record["error"] ||= e.message
        end
      end

      record["read_ivars"] = record["read_ivars"].uniq.sort
      record
    end

    def extract_yarv_define(name, block_iseq)
      record = {
        "name" => name, "kind" => "rspec_define", "init_steps" => [],
        "init_ivars" => [], "chains" => [], "read_ivars" => [],
        "predicate_ops" => nil, "does_not_match" => nil, "error" => nil
      }
      lead = iseq_lead_num(block_iseq)
      stack = []
      match_iseq = nil
      saw_leave = false

      iseq_body(block_iseq).each do |instruction|
        next unless instruction.is_a?(Array)

        opcode = instruction[0]
        case opcode
        when :getlocal_WC_0
          index = local_argument_index(block_iseq, instruction[1])
          raise Unsupported, "unsupported_yarv_local:#{instruction[1]}" unless index

          stack << [:arg, index]
        when :putobject
          value = instruction[1]
          if value.is_a?(Integer)
            stack << [:const, value]
          elsif value.is_a?(Symbol) || value.is_a?(String)
            stack << [:symbol, value.to_s]
          else
            raise Unsupported, "unsupported_yarv_constant"
          end
        when :putobject_INT2FIX_0_
          stack << [:const, 0]
        when :putobject_INT2FIX_1_
          stack << [:const, 1]
        when :putself
          stack << [:self, nil]
        when :dup
          raise Unsupported, "yarv_dup_empty_stack" if stack.empty?

          stack << stack.last
        when :setinstancevariable
          value = stack.pop
          unless value && [:arg, :const].include?(value[0])
            raise Unsupported, "unsupported_yarv_ivar_value"
          end
          record["init_steps"] << [instruction[1].to_s, value]
        when :send, :opt_send_without_block
          info = instruction[1]
          raise Unsupported, "unsupported_yarv_send" unless info.is_a?(Hash)

          mid = info[:mid]
          argc = info[:orig_argc] || 0
          args = argc.zero? ? [] : stack.pop(argc)
          receiver = stack.pop
          raise Unsupported, "unsupported_yarv_receiver" unless receiver
          nested = instruction.drop(2).find { |part| yarv_iseq?(part) }
          case mid
          when :chain
            raise Unsupported, "unsupported_chain_shape" unless nested && args.length == 1 && args[0][0] == :symbol
            raise Unsupported, "chain_must_receive_self" unless receiver[0] == :self

            chain_name = args[0][1]
            steps = yarv_assignments(nested, role: :rspec_chain)
            raise Unsupported, "empty_chain_steps:#{chain_name}" if steps.empty?

            record["chains"] << { "name" => chain_name, "steps" => steps }
            stack << [:other, nil]
          when :match
            raise Unsupported, "unsupported_match_shape" unless nested && args.empty?
            raise Unsupported, "match_must_receive_self" unless receiver[0] == :self

            match_iseq = nested
            stack << [:other, nil]
          else
            raise Unsupported, "unknown_method_call:#{mid}"
          end
        when :pop
          stack.pop
        when :leave
          saw_leave = true
          break
        else
          raise Unsupported, "unsupported_yarv_opcode:#{opcode}"
        end
      end

      record["init_ivars"] = record["init_steps"].map(&:first).uniq.sort
      raise Unsupported, "yarv_missing_leave" unless saw_leave
      raise Unsupported, "missing_match" unless match_iseq

      predicate = parse_yarv_predicate(match_iseq, actual_index: 0)
      record["predicate_ops"] = predicate["ops"]
      record["read_ivars"] |= predicate["read_ivars"]
      record["read_ivars"] = record["read_ivars"].uniq.sort
      record
    rescue Unsupported => e
      record["error"] ||= e.message
      record["init_ivars"] = record["init_steps"].map(&:first).uniq.sort
      record
    end

    def parse_yarv_complement(iseq, actual_index: 0)
      instructions = iseq_body(iseq).select { |instruction| instruction.is_a?(Array) }
      return false unless instructions.length == 5

      putself, getlocal, send_ins, not_ins, leave = instructions
      return false unless putself[0] == :putself && getlocal[0] == :getlocal_WC_0
      return false unless local_argument_index(iseq, getlocal[1]) == actual_index
      return false unless [:send, :opt_send_without_block].include?(send_ins[0])
      return false unless send_ins[1].is_a?(Hash) && send_ins[1][:mid] == :matches? &&
                          (send_ins[1][:orig_argc] || 0) == 1
      return false unless not_ins[0] == :opt_not && not_ins[1].is_a?(Hash) &&
                          not_ins[1][:mid] == :!
      return false unless leave[0] == :leave

      true
    end

    def parse_yarv_predicate(iseq, actual_index: 0)
      raise Unsupported, "predicate_arity" unless iseq_lead_num(iseq) >= actual_index + 1

      ops = []
      reads = []
      depth = 0
      cmp_seen = false
      saw_leave = false

      iseq_body(iseq).each do |instruction|
        next unless instruction.is_a?(Array)

        opcode = instruction[0]
        if cmp_seen && opcode != :leave
          raise Unsupported, "yarv_expression_after_comparison"
        end
        case opcode
        when :getlocal_WC_0
          index = local_argument_index(iseq, instruction[1])
          raise Unsupported, "unsupported_yarv_local:#{instruction[1]}" unless index
          raise Unsupported, "unsupported_yarv_local:#{instruction[1]}" unless index == actual_index

          ops << [:load_actual]
          depth += 1
        when :getinstancevariable
          name = instruction[1].to_s
          reads << name
          ops << [:load_ivar, name]
          depth += 1
        when :putobject
          value = instruction[1]
          raise Unsupported, "unsupported_yarv_constant" unless value.is_a?(Integer)

          ops << [:push, value]
          depth += 1
        when :putobject_INT2FIX_0_
          ops << [:push, 0]
          depth += 1
        when :putobject_INT2FIX_1_
          ops << [:push, 1]
          depth += 1
        when :opt_plus, :opt_minus, :opt_mult
          raise Unsupported, "yarv_binary_stack_underflow" unless depth >= 2

          ops << [BINARY_OPCODES.fetch(opcode).to_sym]
          depth -= 1
        when :opt_send_without_block
          info = instruction[1]
          raise Unsupported, "unsupported_yarv_send" unless info.is_a?(Hash)
          raise Unsupported, "yarv_abs_stack_underflow" unless depth >= 1

          mid = info[:mid]
          argc = info[:orig_argc] || 0
          if mid == :abs && argc.zero?
            ops << [:abs]
          elsif [:"-@", :"@-"].include?(mid) && argc.zero?
            ops << [:neg]
          elsif mid == :"+@" && argc.zero?
            # unary plus is a no-op on integers
          else
            raise Unsupported, "unknown_method_call:#{mid}"
          end
        when :opt_le, :opt_lt, :opt_ge, :opt_gt, :opt_eq, :opt_neq
          raise Unsupported, "yarv_cmp_stack_underflow" unless depth >= 2

          ops << [:cmp, CMP_BY_OPCODE.fetch(opcode)]
          depth -= 1
          cmp_seen = true
        when :setinstancevariable, :setlocal_WC_0
          raise Unsupported, "ivar_write_in_matches"
        when :leave
          saw_leave = true
          break
        else
          raise Unsupported, "unsupported_yarv_opcode:#{opcode}"
        end
      end

      raise Unsupported, "yarv_missing_leave" unless saw_leave
      raise Unsupported, "yarv_missing_comparison" unless cmp_seen && ops.last[0] == :cmp

      { "ops" => ops, "read_ivars" => reads.uniq.sort }
    end

    # ------------------------------------------------------------------
    # Merge Prism + YARV and certify
    # ------------------------------------------------------------------

    def lower_expr_ops(expr)
      case expr[0]
      when "actual" then [[:load_actual]]
      when "ivar" then [[:load_ivar, expr[1]]]
      when "lit" then [[:push, expr[1]]]
      when "add", "sub", "mul"
        lower_expr_ops(expr[1]) + lower_expr_ops(expr[2]) + [[expr[0].to_sym]]
      when "neg", "abs"
        lower_expr_ops(expr[1]) + [[expr[0].to_sym]]
      else
        raise Unsupported, "unsupported_expression_kind:#{expr[0]}"
      end
    end

    def lower_pred_ops(predicate)
      lower_expr_ops(predicate.fetch("lhs")) +
        lower_expr_ops(predicate.fetch("rhs")) +
        [[:cmp, predicate.fetch("cmp")]]
    end

    def matcher_key(row)
      [row["kind"], row["name"]]
    end

    def normalize_does_not_match(row)
      value = row["does_not_match"]
      return nil unless value
      return { "kind" => "complement" } if value["kind"] == "complement"

      if value["kind"] == "predicate"
        if value["predicate"]
          return { "kind" => "predicate", "ops" => lower_pred_ops(value["predicate"]) }
        else
          return { "kind" => "predicate", "ops" => value["ops"] }
        end
      end
      value
    end

    def merge_matchers(prism_rows, yarv_rows, dir: nil)
      yarv_by_key = {}
      yarv_rows.each do |row|
        key = matcher_key(row)
        yarv_by_key[key] ||= row
      end
      used = {}
      rows = []
      prism_rows.each_with_index do |prism, index|
        key = matcher_key(prism)
        yarv = yarv_by_key[key]
        used[key] = true if yarv
        rows << merge_one(prism, yarv, dir: dir, index: index)
      end
      return rows if yarv_rows.empty?

      extra = yarv_rows.reject { |row| used[matcher_key(row)] }
      extra.each_with_index do |yarv, offset|
        rows << merge_one(nil, yarv, dir: dir, index: prism_rows.length + offset)
      end
      rows
    end

    def merge_one(prism, yarv, dir:, index:)
      source = prism || yarv
      name = source["name"]
      kind = source["kind"]
      output = {
        "name" => name, "kind" => kind, "ivars" => [], "chains" => [],
        "unset_ivars" => [], "status" => "unknown", "certificate" => nil,
        "reason" => nil
      }
      return output.merge("reason" => "prism_matcher_missing") if prism.nil?
      return output.merge("reason" => "yarv_matcher_missing") if yarv.nil?

      init_ivars = (Array(prism["init_ivars"]) | Array(yarv["init_ivars"])).uniq.sort
      chain_ivars = prism.fetch("chains", []).flat_map { |chain| chain["steps"].map(&:first) } |
                    yarv.fetch("chains", []).flat_map { |chain| chain["steps"].map(&:first) }
      read_ivars = (Array(prism["read_ivars"]) | Array(yarv["read_ivars"])).uniq.sort
      ivars = (init_ivars | chain_ivars | read_ivars).uniq.sort
      chains = prism.fetch("chains", []).map { |chain| chain["name"] }
      unset = read_ivars - init_ivars

      output["ivars"] = ivars
      output["chains"] = chains
      output["unset_ivars"] = unset

      error = prism["error"] || yarv["error"]
      if error
        return output.merge("reason" => error)
      end

      mismatch = cross_check(prism, yarv)
      if mismatch
        return output.merge("reason" => mismatch)
      end

      unless unset.empty?
        return output.merge("reason" => "unset_ivar: #{unset.join(', ')}")
      end

      info = {
        ivars: ivars,
        init_steps: yarv["init_steps"],
        chains: yarv["chains"],
        predicate: prism["predicate"],
        ops: yarv["predicate_ops"]
      }
      cert = certify(dir, index, info)
      if cert["status"] == "proved"
        output.merge("status" => "proved", "certificate" => cert, "reason" => "verified")
      else
        output.merge("status" => "unknown", "certificate" => cert,
                     "reason" => "certificate_failed: #{cert['reason'] || cert['status']}")
      end
    rescue Unsupported => e
      output.merge("status" => "unknown", "reason" => e.message)
    end

    def cross_check(prism, yarv)
      return "prism_yarv_init_mismatch" unless prism["init_steps"] == yarv["init_steps"]
      return "prism_yarv_chain_mismatch" unless prism["chains"] == yarv["chains"]
      return "prism_yarv_read_mismatch" unless prism["read_ivars"].sort == yarv["read_ivars"].sort

      prism_ops = lower_pred_ops(prism.fetch("predicate"))
      return "prism_yarv_predicate_mismatch" unless prism_ops == yarv["predicate_ops"]

      prism_dn = normalize_does_not_match(prism)
      yarv_dn = normalize_does_not_match(yarv)
      return "prism_yarv_does_not_match_mismatch" unless prism_dn == yarv_dn

      nil
    rescue KeyError, Unsupported => e
      "prism_yarv_cross_check_error: #{e.message}"
    end

    # ------------------------------------------------------------------
    # Lean certificate generation and independent kernel verification
    # ------------------------------------------------------------------

    def certify(dir, index, info)
      filename = "matcher_chain_#{index}.lean"
      text = lean_certificate(info, index)
      verify_certificate(dir, filename, text, [
        "matcherTranslation#{index}", "matcherSamples#{index}"
      ])
    end

    def verify_certificate(dir, filename, text, theorem_names)
      if dir.nil?
        result = nil
        Dir.mktmpdir do |tmpdir|
          result = verify_certificate(tmpdir, filename, text, theorem_names)
        end
        return result
      end

      FileUtils.mkdir_p(dir)
      File.binwrite(File.join(dir, filename), text)
      out, err, status, timed_out = Gen05.run_lean(text)
      result = { "file" => filename, "sha256" => Digest::SHA256.hexdigest(text) }
      unless status
        return result.merge("status" => "blocked", "reason" => "lean_unavailable", "axioms" => [])
      end
      if timed_out || !status.success?
        return result.merge(
          "status" => "unknown", "reason" => "lean_check_failed",
          "axioms" => [], "diagnostic" => (out.to_s + err.to_s)[0, 1500]
        )
      end

      deps = theorem_names.to_h { |name| [name, Gen05.parse_axioms(out.to_s, name)] }
      missing = deps.select { |_, value| value.nil? }.keys
      axioms = deps.values.compact.flatten.uniq.sort
      forbidden = axioms - Gen05::ALLOWED_AXIOMS
      sorry = out.to_s.include?("declaration uses 'sorry'") ||
              err.to_s.include?("declaration uses 'sorry'")
      if missing.any? || forbidden.any? || sorry
        result.merge(
          "status" => "unknown", "reason" => "axiom_audit_failed", "axioms" => axioms,
          "missing_theorems" => missing, "forbidden_axioms" => forbidden
        )
      else
        result.merge(
          "status" => "proved", "axioms" => axioms,
          "axioms_by_theorem" => deps
        )
      end
    end

    def lean_certificate(info, index)
      base = File.read(
        File.expand_path("../../Rails/GenMatcherChain.lean", __dir__), encoding: "UTF-8"
      )
      ivars = info.fetch(:ivars)
      slot_of = ->(name) { ivars.index(name) || raise(Unsupported, "unknown_ivar:#{name}") }
      init_steps = info.fetch(:init_steps)
      chain_steps = info.fetch(:chains).flat_map { |chain| chain["steps"] }
      init_max = init_steps.filter_map { |_, value| value[1] if value[0] == :arg }.max
      chain_max = chain_steps.filter_map { |_, value| value[1] if value[0] == :arg }.max
      predicate = info.fetch(:predicate)
      cmp = CMP_LEAN.fetch(predicate.fetch("cmp"))
      lhs = lean_expr(predicate.fetch("lhs"), slot_of)
      rhs = lean_expr(predicate.fetch("rhs"), slot_of)
      ops = info.fetch(:ops)

      lines = []
      lines << "open GenMatcherChain"
      lines << ""
      lines << "def matcherInitArgs#{index} : ArgEnv :="
      lines.concat(lean_arg_env(init_max, INIT_ARG_VALUES))
      lines << ""
      lines << "def matcherChainArgs#{index} : ArgEnv :="
      lines.concat(lean_arg_env(chain_max, CHAIN_ARG_VALUES))
      lines << ""
      lines << "def matcherInitSteps#{index} : List InitStep := [" \
               "#{init_steps.map { |step| lean_step(step, slot_of, 'InitStep') }.join(', ')}]"
      lines << "def matcherChainSteps#{index} : List ChainStep := [" \
               "#{chain_steps.map { |step| lean_step(step, slot_of, 'ChainStep') }.join(', ')}]"
      lines << ""
      lines << "def matcherEnv#{index} : IvarEnv :="
      lines << "  chain matcherChainSteps#{index} matcherChainArgs#{index} " \
               "(initializeEnv matcherInitSteps#{index} matcherInitArgs#{index})"
      lines << "def matcherOps#{index} : List Op := #{lean_ops(ops, slot_of)}"
      lines << "def matcherPred#{index} (actualVal : Int) : Option Bool :="
      lines << "  evalPred matcherEnv#{index} actualVal #{cmp} #{lhs} #{rhs}"
      lines << ""
      lines << "theorem matcherTranslation#{index} (actualVal : Int) :"
      lines << "    exec matcherOps#{index} matcherEnv#{index} actualVal [] = matcherPred#{index} actualVal := by"
      lines << "  have h : matcherOps#{index} = lowerPred #{cmp} #{lhs} #{rhs} := by rfl"
      lines << "  rw [h]"
      lines << "  unfold matcherPred#{index}"
      lines << "  exact lowerPred_sound #{cmp} #{lhs} #{rhs} matcherEnv#{index} actualVal"
      lines << ""
      expected = sample_expected(info)
      lines << "theorem matcherSamples#{index} :"
      lines << "    ([#{SAMPLE_VALUES.map { |value| lean_int(value) }.join(', ')}].map " \
               "(fun x : Int => matcherPred#{index} x)) ="
      lines << "      [#{expected.map { |value| value.nil? ? 'none' : "(some #{value})" }.join(', ')}] := by decide +kernel"
      lines << "#print axioms matcherTranslation#{index}"
      lines << "#print axioms matcherSamples#{index}"
      base + "\n" + lines.join("\n") + "\n"
    end

    def lean_arg_env(max_index, values)
      return ["  fun _ => 0"] if max_index.nil?

      lines = ["  fun i =>", "    match i with"]
      (0..max_index).each do |index|
        lines << "    | #{index} => #{values[index] || 0}"
      end
      lines << "    | _ => 0"
      lines
    end

    def lean_int(value)
      "(#{value} : Int)"
    end

    def lean_step(step, slot_of, step_type)
      ivar, value = step
      slot = slot_of.call(ivar)
      case value[0]
      when :arg
        "#{step_type}.setIvar #{slot} #{value[1]}"
      when :const
        "#{step_type}.setIvarConst #{slot} #{lean_int(value[1])}"
      else
        raise Unsupported, "unsupported_step_value"
      end
    end

    def lean_expr(expr, slot_of)
      case expr[0]
      when "actual" then "Expr.actual"
      when "ivar" then "(Expr.ivar #{slot_of.call(expr[1])})"
      when "lit" then "(Expr.lit #{lean_int(expr[1])})"
      when "add", "sub", "mul", "neg", "abs"
        if expr.length == 3
          "(Expr.#{expr[0]} #{lean_expr(expr[1], slot_of)} #{lean_expr(expr[2], slot_of)})"
        else
          "(Expr.#{expr[0]} #{lean_expr(expr[1], slot_of)})"
        end
      else
        raise Unsupported, "unsupported_expression_kind:#{expr[0]}"
      end
    end

    def lean_ops(ops, slot_of)
      "[" + ops.map do |op|
        case op[0]
        when :load_actual then "Op.loadActual"
        when :load_ivar then "(Op.loadIvar #{slot_of.call(op[1])})"
        when :push then "(Op.push #{lean_int(op[1])})"
        when :add, :sub, :mul, :neg, :abs then "Op.#{op[0]}"
        when :cmp then "(Op.cmp #{CMP_LEAN.fetch(op[1].to_s)})"
        else
          raise Unsupported, "unsupported_opcode:#{op[0]}"
        end
      end.join(", ") + "]"
    end

    def sample_expected(info)
      env = Array.new(info.fetch(:ivars).length, nil)
      ivars = info.fetch(:ivars)
      apply_sample_steps(env, info.fetch(:init_steps), INIT_ARG_VALUES, ivars)
      info.fetch(:chains).each do |chain|
        apply_sample_steps(env, chain["steps"], CHAIN_ARG_VALUES, ivars)
      end
      predicate = info.fetch(:predicate)
      SAMPLE_VALUES.map do |actual|
        lhs = eval_sample_expr(predicate.fetch("lhs"), env, actual, info.fetch(:ivars))
        rhs = eval_sample_expr(predicate.fetch("rhs"), env, actual, info.fetch(:ivars))
        next nil if lhs.nil? || rhs.nil?

        eval_sample_cmp(predicate.fetch("cmp"), lhs, rhs)
      end
    end

    def apply_sample_steps(env, steps, values, ivars)
      steps.each do |ivar, value|
        slot = ivars.index(ivar)
        raise Unsupported, "unknown_ivar:#{ivar}" unless slot

        case value[0]
        when :arg
          env[slot] = values[value[1]] || 0
        when :const
          env[slot] = value[1]
        else
          raise Unsupported, "unsupported_step_value"
        end
      end
      env
    end

    def eval_sample_expr(expr, env, actual, ivars)
      case expr[0]
      when "actual" then actual
      when "ivar"
        slot = ivars.index(expr[1])
        slot ? env[slot] : nil
      when "lit" then expr[1]
      when "add", "sub", "mul"
        a = eval_sample_expr(expr[1], env, actual, ivars)
        b = eval_sample_expr(expr[2], env, actual, ivars)
        return nil if a.nil? || b.nil?

        case expr[0]
        when "add" then a + b
        when "sub" then a - b
        when "mul" then a * b
        end
      when "neg"
        a = eval_sample_expr(expr[1], env, actual, ivars)
        a.nil? ? nil : -a
      when "abs"
        a = eval_sample_expr(expr[1], env, actual, ivars)
        a.nil? ? nil : a.abs
      else
        raise Unsupported, "unsupported_expression_kind:#{expr[0]}"
      end
    end

    def eval_sample_cmp(cmp, lhs, rhs)
      case cmp
      when "lt" then lhs < rhs
      when "le" then lhs <= rhs
      when "gt" then lhs > rhs
      when "ge" then lhs >= rhs
      when "eq" then lhs == rhs
      when "ne" then lhs != rhs
      else raise Unsupported, "unsupported_cmp:#{cmp}"
      end
    end
  end
end
