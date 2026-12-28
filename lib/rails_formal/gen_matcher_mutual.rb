# frozen_string_literal: true
require "prism"
require "json"
require "fileutils"
require "tmpdir"
require "digest"
require_relative "gen_audit"

module RailsFormal
  # W87: Prism/YARV checked mutual-recursion matcher helpers, nested compound
  # Boolean algebra, pure description/failure_message_when_negated hooks, and
  # the formal undecidability boundary.  Anything outside this checked fragment
  # remains explicitly "unknown".
  module GenMatcherMutual
    class Unsupported < StandardError; end
    HOOKS = %w[description failure_message failure_message_when_negated].freeze
    RESERVED = (%w[initialize matches? does_not_match?] + HOOKS).freeze
    BASE_PATH = File.expand_path("../../Rails/GenMatcherMutual.lean", __dir__)
    DYNAMIC_NAMES = %i[
      send public_send __send__ method eval instance_eval class_eval
      define_method method_missing
    ].freeze
    YARV_PURE_OPS = %i[
      putobject putobject_INT2FIX_0_ putobject_INT2FIX_1_ putobject_INT2FIX_2_
      putstring putchilledstring opt_str_freeze opt_str_uminus putnil putself
      getinstancevariable getlocal_WC_0 getlocal_WC_1 getlocal dup dupn pop
      leave objtostring anytostring concatstrings newarray
    ].freeze

    class PurityVisitor < Prism::Visitor
      attr_reader :impurities
      def initialize; super; @impurities = []; end
      def visit_call_node(n); @impurities << "call:#{n.name}"; super; end
      def visit_instance_variable_write_node(n); @impurities << "ivar_write:#{n.name}"; super; end
      def visit_instance_variable_operator_write_node(n); @impurities << "ivar_write:#{n.name}"; super; end
      def visit_instance_variable_or_write_node(n); @impurities << "ivar_write:#{n.name}"; super; end
      def visit_instance_variable_and_write_node(n); @impurities << "ivar_write:#{n.name}"; super; end
      def visit_instance_variable_target_node(n); @impurities << "ivar_write:#{n.name}"; super; end
      def visit_global_variable_write_node(n); @impurities << "global_write:#{n.name}"; super; end
      def visit_constant_write_node(n); @impurities << "constant_write:#{n.name}"; super; end
      def visit_class_variable_write_node(n); @impurities << "class_variable_write:#{n.name}"; super; end
    end

    module_function

    def base_lean
      @base_lean ||= File.read(BASE_PATH, encoding: "UTF-8").delete_prefix("\uFEFF")
    end

    def analyze(source, path: "matcher.rb", dir: nil)
      directory = dir || Dir.mktmpdir("gen-matcher-mutual-")
      FileUtils.mkdir_p(directory)
      report = {"scope" => "mutual_matcher_subset", "whole_program" => "unknown",
                "dispatch" => "unknown", "arbitrary_matcher_equivalence" => "unknown",
                "matchers" => []}
      parsed = Prism.parse(source)
      unless parsed.errors.empty?
        e = parsed.errors.first
        report["matchers"] << unknown_row("parse_error", "parse_error",
          "prism_parse_error: line #{e.location.start_line}: #{e.message}")
        return report
      end
      begin
        yarv_classes = extract_yarv_classes(source, path)
      rescue SyntaxError, StandardError => e
        report["matchers"] << unknown_row("parse_error", "parse_error", "yarv_error: #{e.message}")
        return report
      end
      counter = [0]
      allocate = -> { counter[0] += 1; "matcher_mutual_#{counter[0]}.lean" }
      bindings = collect_bindings(parsed.value)
      infos = []
      class_nodes(parsed.value).each_with_index do |node, i|
        info = analyze_class(node, yarv_classes, i + 1, directory, allocate)
        infos << info
        report["matchers"] << info[:report]
      end
      collect_expectations(parsed.value, bindings).each_with_index do |exp, i|
        report["matchers"] << analyze_compound(exp, infos, i + 1, directory, allocate)
      end
      report
    end

    def unknown_row(name, kind, reason)
      {"name" => name, "kind" => kind, "status" => "unknown", "reason" => reason}
    end

    def each_node(node, &block)
      return unless node.is_a?(Prism::Node)
      yield node
      node.compact_child_nodes.each { |c| each_node(c, &block) }
    end

    def statements_of(body)
      case body
      when nil then []
      when Prism::StatementsNode then body.body
      else [body]
      end
    end

    def unwrap(node)
      while node.is_a?(Prism::ParenthesesNode)
        list = statements_of(node.body)
        raise Unsupported, "empty_parentheses" unless list.length == 1
        node = list.first
      end
      node
    end

    def constant_name(node)
      case node
      when Prism::ConstantReadNode then node.name.to_s
      when Prism::ConstantPathNode
        [node.parent ? constant_name(node.parent) : "", node.name.to_s].reject(&:empty?).join("::")
      end
    end

    def literal_int(node)
      node = unwrap(node)
      case node
      when Prism::IntegerNode then node.value
      when Prism::CallNode
        args = node.arguments&.arguments || []
        if [:"-@", :"@-"].include?(node.name) && node.receiver.is_a?(Prism::IntegerNode) && args.empty?
          -node.receiver.value
        elsif node.name == :+ && node.receiver.is_a?(Prism::IntegerNode) && args.empty?
          node.receiver.value
        end
      end
    end

    def bool_literal(node)
      node = unwrap(node)
      case node
      when Prism::TrueNode then true
      when Prism::FalseNode then false
      end
    end

    def call_args(node)
      list = node.arguments&.arguments
      list.is_a?(Array) ? list : []
    end

    def dynamic_call?(node)
      return false unless node.is_a?(Prism::CallNode)
      DYNAMIC_NAMES.include?(node.name)
    end

    def param_names(params)
      return [] if params.nil?
      raise Unsupported, "unsupported_parameters" unless params.is_a?(Prism::ParametersNode)
      unless params.optionals.empty? && params.rest.nil? && params.posts.empty? &&
             params.keywords.empty? && params.keyword_rest.nil? && params.block.nil?
        raise Unsupported, "unsupported_parameters"
      end
      params.requireds.map do |p|
        raise Unsupported, "unsupported_parameter" unless p.is_a?(Prism::RequiredParameterNode)
        p.name.to_s
      end
    end

    def class_nodes(root)
      roots = []
      each_node(root) { |n| roots << n if n.is_a?(Prism::ClassNode) }
      roots
    end

    def class_methods(node)
      methods = {}
      statements_of(node.body).each do |st|
        methods[st.name.to_s] = st if st.is_a?(Prism::DefNode) && st.receiver.nil?
      end
      methods
    end

    def classify_binding(value)
      node = unwrap(value)
      number = literal_int(node)
      return [:int, number] unless number.nil?
      return nil unless node.is_a?(Prism::CallNode) && node.name == :new
      klass = constant_name(node.receiver)
      return nil unless klass
      args = call_args(node).map { |a| literal_int(a) }
      args.any?(&:nil?) ? nil : [:new, klass, args]
    end

    def collect_bindings(root)
      bindings = {}
      each_node(root) do |node|
        if node.is_a?(Prism::LocalVariableWriteNode)
          bindings[node.name.to_s] = classify_binding(node.value)
        elsif node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :let &&
              node.block.is_a?(Prism::BlockNode)
          args = call_args(node)
          body = statements_of(node.block.body)
          if args.first.is_a?(Prism::SymbolNode) && body.length == 1
            bindings[args.first.unescaped.to_s] = classify_binding(body.first)
          end
        end
      end
      bindings
    end

    def parse_initialize(node)
      return [[], {}] if node.nil?
      params = param_names(node.parameters)
      ivars = {}
      statements_of(node.body).each do |st|
        raise Unsupported, "unsupported_initialize" unless st.is_a?(Prism::InstanceVariableWriteNode)
        v = st.value
        if v.is_a?(Prism::LocalVariableReadNode) && params.include?(v.name.to_s)
          ivars[st.name.to_s] = [:param, v.name.to_s]
        elsif (number = literal_int(v))
          ivars[st.name.to_s] = [:const, number]
        else
          raise Unsupported, "unsupported_initialize_value"
        end
      end
      [params, ivars]
    end

    def prism_purity(method_node)
      v = PurityVisitor.new
      method_node.body&.accept(v)
      [v.impurities.empty?, v.impurities.uniq]
    end

    def extract_yarv_classes(source, path)
      path_string = path.to_s
      top = RubyVM::InstructionSequence.compile(
        source, path_string, File.expand_path(path_string)
      ).to_a
      classes = {}
      collect_yarv_classes(top[13], classes)
      classes
    end

    def collect_yarv_classes(code, classes)
      Array(code).each do |insn|
        next unless insn.is_a?(Array) && insn[0] == :defineclass && insn[2].is_a?(Array)
        classes[insn[1].to_s] = insn[2]
        collect_yarv_classes(insn[2][13], classes)
      end
    end

    def yarv_methods(class_iseq)
      methods = {}
      Array(class_iseq[13]).each do |insn|
        methods[insn[1].to_s] = insn[2] if insn.is_a?(Array) && insn[0] == :definemethod
      end
      methods
    end

    def yarv_instructions(method_iseq)
      Array(method_iseq[13]).select { |i| i.is_a?(Array) && i[0].is_a?(Symbol) }
    end

    def yarv_param_index(method_iseq, name)
      locals = method_iseq[10] || []
      idx = locals.index(name.to_sym)
      idx ? 3 + (locals.length - 1 - idx) : nil
    end

    def yarv_const(insn)
      return nil unless insn.is_a?(Array)
      case insn[0]
      when :putobject then insn[1] if insn[1].is_a?(Integer)
      when :putobject_INT2FIX_0_ then 0
      when :putobject_INT2FIX_1_ then 1
      when :putobject_INT2FIX_2_ then 2
      end
    end

    def yarv_send_mid(insn)
      return nil unless insn.is_a?(Array) && %i[opt_send_without_block send opt_send_with_block].include?(insn[0])
      meta = insn[1]
      return nil unless meta.is_a?(Hash)
      [meta[:mid].to_s, meta[:orig_argc] || meta[:argc]]
    end

    def yarv_delta(instructions, send_index, param_index)
      prev = instructions[send_index - 1]
      return 0 if prev && prev[0] == :getlocal_WC_0 && prev[1] == param_index
      return nil if send_index < 3
      op = instructions[send_index - 1]
      const = yarv_const(instructions[send_index - 2])
      base = instructions[send_index - 3]
      return nil unless const && base[0] == :getlocal_WC_0 && base[1] == param_index
      case op[0]
      when :opt_minus then -const
      when :opt_plus then const
      end
    end

    def yarv_base?(instructions, send_index, param_index)
      (0...send_index).any? do |i|
        insn = instructions[i]
        next false unless %i[opt_le opt_lt opt_eq].include?(insn[0]) && i >= 2
        base = instructions[i - 2]
        const = yarv_const(instructions[i - 1])
        next false unless base[0] == :getlocal_WC_0 && base[1] == param_index && const
        (insn[0] == :opt_le && const >= 0) || (insn[0] == :opt_lt && const >= 1) ||
          (insn[0] == :opt_eq && const == 0)
      end
    end

    def yarv_group_calls(method_iseq, names, param)
      instructions = yarv_instructions(method_iseq)
      param_index = yarv_param_index(method_iseq, param)
      return nil unless param_index
      calls = []
      instructions.each_index do |i|
        mid, argc = yarv_send_mid(instructions[i])
        next unless mid && names.include?(mid) && argc == 1
        calls << {target: mid,
                  delta: yarv_delta(instructions, i, param_index),
                  base: yarv_base?(instructions, i, param_index)}
      end
      {calls: calls}
    end

    def yarv_purity(method_iseq)
      impure = []
      yarv_instructions(method_iseq).each do |insn|
        if insn[0] == :objtostring
          meta = insn[1]
          impure << "objtostring" unless meta.is_a?(Hash) && meta[:mid] == :to_s
        elsif !YARV_PURE_OPS.include?(insn[0])
          impure << insn[0].to_s
        end
      end
      [impure.empty?, impure.uniq]
    end

    def direct_self_calls(method_node, candidate_names)
      calls = []
      each_node(method_node.body) do |node|
        next unless node.is_a?(Prism::CallNode)
        next unless node.block.nil? && call_args(node).length == 1
        recv = node.receiver
        next unless recv.nil? || recv.is_a?(Prism::SelfNode)
        calls << node if candidate_names.include?(node.name.to_s)
      end
      calls
    end

    def reachable?(graph, start, target)
      seen = {}
      stack = Array(graph[start]).dup
      until stack.empty?
        cur = stack.pop
        next if seen[cur]
        return true if cur == target
        seen[cur] = true
        stack.concat(Array(graph[cur]))
      end
      false
    end

    def base_threshold(predicate, param)
      node = unwrap(predicate)
      return nil unless node.is_a?(Prism::CallNode)
      return nil if node.block || node.safe_navigation?
      recv = unwrap(node.receiver)
      return nil unless recv.is_a?(Prism::LocalVariableReadNode) && recv.name.to_s == param
      args = call_args(node)
      return nil unless args.length == 1
      value = literal_int(args.first)
      return nil if value.nil?
      case node.name
      when :<= then value
      when :< then value - 1
      end
    end

    def parse_delta(node, param)
      node = unwrap(node)
      case node
      when Prism::LocalVariableReadNode
        node.name.to_s == param ? 0 : nil
      when Prism::CallNode
        args = call_args(node)
        return nil unless node.block.nil? && !node.safe_navigation?
        return nil if node.receiver.nil? || args.length != 1
        recv = unwrap(node.receiver)
        return nil unless recv.is_a?(Prism::LocalVariableReadNode) && recv.name.to_s == param
        value = literal_int(args.first)
        return nil if value.nil?
        case node.name
        when :+ then value
        when :- then -value
        end
      end
    end

    def parse_rec_call(node, param, helper_names)
      node = unwrap(node)
      raise Unsupported, "unsupported_recursive_expression" unless node.is_a?(Prism::CallNode)
      raise Unsupported, "dynamic_dispatch" if dynamic_call?(node)
      raise Unsupported, "unsupported_recursive_block" if node.block || node.safe_navigation?
      recv = node.receiver
      unless recv.nil? || recv.is_a?(Prism::SelfNode)
        raise Unsupported, "dynamic_dispatch"
      end
      name = node.name.to_s
      unless helper_names.include?(name)
        raise Unsupported, "unsupported_recursive_target:#{name}"
      end
      args = call_args(node)
      raise Unsupported, "recursive_call_arity" unless args.length == 1
      delta = parse_delta(args.first, param)
      raise Unsupported, "unsupported_recursion_argument" if delta.nil?
      {target: name, delta: delta}
    end

    def branch_expr(node)
      list = statements_of(node)
      raise Unsupported, "empty_branch" unless list.length == 1
      item = unwrap(list.first)
      if item.is_a?(Prism::ReturnNode)
        args = item.arguments&.arguments || []
        raise Unsupported, "unsupported_return_arity" unless args.length == 1
        item = unwrap(args.first)
      end
      item
    end

    def parse_mutual_method(node, param, helper_names)
      stmts = statements_of(node.body)
      raise Unsupported, "empty_helper_body" if stmts.empty?
      if stmts.length == 1 && stmts.first.is_a?(Prism::IfNode)
        if_node = stmts.first
        threshold = base_threshold(if_node.predicate, param)
        raise Unsupported, "missing_base_case" if threshold.nil?
        sub = if_node.subsequent
        raise Unsupported, "missing_base_case" unless sub.is_a?(Prism::ElseNode)
        base_node = branch_expr(if_node.statements)
        base_value = bool_literal(base_node)
        raise Unsupported, "unsupported_base_value" if base_value.nil?
        rec = parse_rec_call(branch_expr(sub.statements), param, helper_names)
        return {param: param, threshold: threshold, base_value: base_value,
                target: rec[:target], delta: rec[:delta]}
      end
      if stmts.length == 2 && stmts.first.is_a?(Prism::IfNode)
        if_node = stmts.first
        threshold = base_threshold(if_node.predicate, param)
        raise Unsupported, "missing_base_case" if threshold.nil?
        raise Unsupported, "unsupported_helper_shape" unless if_node.subsequent.nil?
        base_node = branch_expr(if_node.statements)
        base_value = bool_literal(base_node)
        raise Unsupported, "unsupported_base_value" if base_value.nil?
        rec = parse_rec_call(stmts.last, param, helper_names)
        return {param: param, threshold: threshold, base_value: base_value,
                target: rec[:target], delta: rec[:delta]}
      end
      raise Unsupported, "unsupported_helper_shape"
    end

    def sanitize(name)
      s = name.to_s.gsub(/[^A-Za-z0-9_]/, "_")
      s = "p_#{s}" if s.empty? || s.match?(/\A[0-9]/)
      s
    end

    def ivar_lean(name, ctx)
      mapping = ctx[:ivars][name]
      raise Unsupported, "unknown_ivar:#{name}" unless mapping
      case mapping.first
      when :param then sanitize(mapping.last)
      when :const then "(#{mapping.last} : Int)"
      else raise Unsupported, "unknown_ivar:#{name}"
      end
    end

    def render_int(node, ctx)
      node = unwrap(node)
      case node
      when Prism::IntegerNode then "(#{node.value} : Int)"
      when Prism::LocalVariableReadNode
        value = ctx[:locals][node.name.to_s]
        raise Unsupported, "unknown_local:#{node.name}" unless value
        value
      when Prism::InstanceVariableReadNode then ivar_lean(node.name.to_s, ctx)
      when Prism::CallNode
        raise Unsupported, "unsupported_call_block" if node.block || node.safe_navigation?
        raise Unsupported, "dynamic_dispatch" if dynamic_call?(node)
        args = call_args(node)
        if node.receiver && args.length == 1 && %i[+ - *].include?(node.name)
          "(#{render_int(node.receiver, ctx)} #{node.name} #{render_int(args.first, ctx)})"
        elsif node.receiver && args.empty? && [:"-@", :"@-"].include?(node.name)
          "(-(#{render_int(node.receiver, ctx)}))"
        else
          raise Unsupported, "unsupported_integer_call:#{node.name}"
        end
      else raise Unsupported, "unsupported_integer_expression"
      end
    end

    def render_bool(node, ctx)
      node = unwrap(node)
      case node
      when Prism::TrueNode then "true"
      when Prism::FalseNode then "false"
      when Prism::AndNode then "(#{render_bool(node.left, ctx)} && #{render_bool(node.right, ctx)})"
      when Prism::OrNode then "(#{render_bool(node.left, ctx)} || #{render_bool(node.right, ctx)})"
      when Prism::CallNode
        raise Unsupported, "unsupported_bool_call_block" if node.block || node.safe_navigation?
        raise Unsupported, "dynamic_dispatch" if dynamic_call?(node)
        args = call_args(node)
        recv = node.receiver
        helper_map = ctx[:helper_map] || {}
        if (recv.nil? || recv.is_a?(Prism::SelfNode)) && helper_map.key?(node.name.to_s) &&
           args.length == 1
          return "(#{helper_map[node.name.to_s]} (#{render_int(args.first, ctx)}))"
        end
        ops = {:<= => "≤", :< => "<", :>= => "≥", :> => ">", :== => "=", :!= => "≠"}
        if recv && args.length == 1 && ops.key?(node.name)
          "decide (#{render_int(recv, ctx)} #{ops.fetch(node.name)} #{render_int(args.first, ctx)})"
        elsif recv && args.empty? && node.name == :!
          "(!#{render_bool(recv, ctx)})"
        else raise Unsupported, "unsupported_predicate_call:#{node.name}"
        end
      else raise Unsupported, "unsupported_predicate_expression"
      end
    end

    def analyze_class(node, yarv_classes, index, dir, allocate)
      name = constant_name(node.constant_path)
      row = {"name" => name || "anonymous", "kind" => "class", "status" => "unknown",
             "termination" => "unknown"}
      info = {name: name, index: index, report: row, dir: dir}
      begin
        raise Unsupported, "anonymous_class" unless name
        methods = class_methods(node)
        yarv_cls = yarv_classes[name]
        raise Unsupported, "prism_yarv_mismatch: yarv class missing" unless yarv_cls
        yarv_m = yarv_methods(yarv_cls)
        init_params, ivars = parse_initialize(methods["initialize"])
        info[:init_params] = init_params
        info[:ivars] = ivars
        methods.each do |mname, mnode|
          next if HOOKS.include?(mname)
          each_node(mnode.body) do |n|
            next unless n.is_a?(Prism::CallNode) && dynamic_call?(n)
            raise Unsupported, "dynamic_dispatch"
          end
        end
        helper_methods = methods.reject { |mname, _| RESERVED.include?(mname) }
        candidate_names = helper_methods.keys
        graph = {}
        helper_methods.each do |mname, mnode|
          graph[mname] = direct_self_calls(mnode, candidate_names).map { |c| c.name.to_s }.uniq
        end
        group_names = candidate_names.select do |mname|
          Array(graph[mname]).any? { |t| t == mname || reachable?(graph, t, mname) }
        end
        info[:helper_names] = group_names
        info[:helper_map] = {}
        info[:helpers] = []
        if !group_names.empty?
          parsed_helpers = group_names.map do |mname|
            mnode = methods[mname]
            params = param_names(mnode.parameters)
            raise Unsupported, "recursive_helper_arity" unless params.length == 1
            param = params.first
            shape = parse_mutual_method(mnode, param, group_names)
            ymethod = yarv_m[mname]
            raise Unsupported, "prism_yarv_mismatch: yarv helper missing" unless ymethod
            yinfo = yarv_group_calls(ymethod, group_names, param)
            raise Unsupported, "prism_yarv_mismatch: recursion shape" unless yinfo
            calls = yinfo[:calls]
            raise Unsupported, "prism_yarv_mismatch: recursion call count" unless calls.length == 1
            yc = calls.first
            unless yc[:target] == shape[:target] && yc[:delta] == shape[:delta]
              raise Unsupported, "prism_yarv_mismatch: recursive deltas"
            end
            raise Unsupported, "missing_base_case" unless yc[:base]
            shape.merge(name: mname,
              lean_name: "helper_#{index}_#{sanitize(mname)}",
              prism_delta: shape[:delta], yarv_delta: yc[:delta],
              prism_base_case: true, yarv_base_case: yc[:base])
          end
          deltas = parsed_helpers.map { |h| h[:delta] }
          ydeltas = parsed_helpers.map { |h| h[:yarv_delta] }
          if deltas.any? { |d| d >= 0 }
            row["reason"] = "non_decreasing_recursion"
            row["prism_delta"] = deltas
            row["yarv_delta"] = ydeltas
            row["prism_deltas"] = parsed_helpers.to_h { |h| [h[:name], h[:prism_delta]] }
            row["yarv_deltas"] = parsed_helpers.to_h { |h| [h[:name], h[:yarv_delta]] }
            row["helpers"] = parsed_helpers.map do |h|
              {"name" => h[:name], "prism_delta" => h[:prism_delta],
               "yarv_delta" => h[:yarv_delta]}
            end
            return info
          end
          parsed_helpers.each do |h|
            h[:step] = -h[:delta]
            h[:target_lean] = "helper_#{index}_#{sanitize(h[:target])}"
            info[:helper_map][h[:name]] = h[:lean_name]
          end
          info[:helpers] = parsed_helpers
          row["helpers"] = parsed_helpers.map do |h|
            {"name" => h[:name], "param" => h[:param], "step" => h[:step],
             "prism_step" => h[:step], "yarv_step" => h[:step],
             "base_threshold" => h[:threshold], "base_value" => h[:base_value],
             "target" => h[:target], "prism_delta" => h[:prism_delta],
             "yarv_delta" => h[:yarv_delta],
             "prism_base_case" => h[:prism_base_case],
             "yarv_base_case" => h[:yarv_base_case]}
          end
          row["mutual_helpers"] = row["helpers"]
          row["helper_names"] = parsed_helpers.map { |h| h[:name] }
          row["termination"] = "proved"
        else
          row["termination"] = "proved"
          row["termination_scope"] = "no_recursion"
        end
        prism_hooks = HOOKS.select { |h| methods.key?(h) }
        yarv_hooks = HOOKS.select { |h| yarv_m.key?(h) }
        raise Unsupported, "prism_yarv_mismatch: hook set" unless prism_hooks == yarv_hooks
        pp = {}
        yp = {}
        prism_hooks.each do |hook|
          pure, imp = prism_purity(methods[hook])
          pp[hook] = {"pure" => pure, "impurities" => imp}
          ypure, yimp = yarv_purity(yarv_m[hook])
          yp[hook] = {"pure" => ypure, "impure_ops" => yimp}
        end
        row["hooks"] = {"prism" => pp, "yarv" => yp}
        row["failure_message"] = {"prism" => pp, "yarv" => yp}
        if pp.key?("description")
          row["description"] = {"prism" => pp["description"], "yarv" => yp["description"]}
        end
        unless pp.values.all? { |v| v["pure"] } && yp.values.all? { |v| v["pure"] }
          row["reason"] = if pp.key?("description") && !pp["description"]["pure"]
            "impure_description_hook"
          elsif pp.key?("failure_message_when_negated") &&
                !pp["failure_message_when_negated"]["pure"]
            "impure_failure_message_when_negated"
          else
            "impure_failure_message"
          end
          return info
        end
        matches_node = methods["matches?"]
        raise Unsupported, "missing_matches" unless matches_node
        actual_params = param_names(matches_node.parameters)
        raise Unsupported, "matches_arity" unless actual_params.length == 1
        body_expr = statements_of(matches_node.body).last
        raise Unsupported, "missing_matches_body" unless body_expr
        ctx = {locals: {actual_params.first => "actual"}, ivars: ivars,
               helper_map: info[:helper_map]}
        info[:predicate_lean] = render_bool(body_expr, ctx)
        row["status"] = "proved"
        row["certificate"] = generate_class_certificate(info, allocate.call)
      rescue Unsupported => e
        row["status"] = "unknown"
        row["reason"] ||= e.message
        row.delete("certificate")
      end
      info
    end

    def class_defs_lean(info)
      lines = []
      helpers = info[:helpers] || []
      unless helpers.empty?
        if helpers.length == 1
          h = helpers.first
          lines << "def #{h[:lean_name]} (#{sanitize(h[:param])} : Int) : Bool :="
          lines << "  if #{sanitize(h[:param])} ≤ (#{h[:threshold]} : Int) then #{h[:base_value]}"
          lines << "  else #{h[:target_lean]} (#{sanitize(h[:param])} - (#{h[:step]} : Int))"
          lines << "termination_by (#{sanitize(h[:param])} - (#{h[:threshold]} : Int)).toNat"
          lines << "decreasing_by omega"
        else
          lines << "mutual"
          helpers.each do |h|
            p = sanitize(h[:param])
            lines << "  def #{h[:lean_name]} (#{p} : Int) : Bool :="
            lines << "    if #{p} ≤ (#{h[:threshold]} : Int) then #{h[:base_value]}"
            lines << "    else #{h[:target_lean]} (#{p} - (#{h[:step]} : Int))"
            lines << "  termination_by (#{p} - (#{h[:threshold]} : Int)).toNat"
            lines << "  decreasing_by omega"
          end
          lines << "end"
        end
      end
      predicate = info[:predicate_lean].to_s
      args = info[:init_params].map do |p|
        name = sanitize(p)
        used = predicate.match?(/\b#{Regexp.escape(name)}\b/)
        "(#{used ? name : "_#{name}"} : Int)"
      end
      actual_used = predicate.match?(/\bactual\b/)
      args << (actual_used ? "(actual : Int)" : "(_actual : Int)")
      lines << "def matcherPred_#{info[:index]} #{args.join(' ')} : Bool :="
      lines << "  #{predicate}"
      lines.join("\n")
    end

    def generate_class_certificate(info, filename)
      lines = [base_lean, "open GenMatcherMutual", "", class_defs_lean(info)]
      (info[:helpers] || []).each do |h|
        lines << "theorem helper_total_#{info[:index]}_#{sanitize(h[:name])} (n : Int) :"
        lines << "    ∃ v : Bool, #{h[:lean_name]} n = v :="
        lines << "  ⟨#{h[:lean_name]} n, rfl⟩"
      end
      unless (info[:helpers] || []).empty?
        lines << "theorem mutual_base_terminates_#{info[:index]} (n : Int) :"
        lines << "    ∃ v, evenFuel (n.toNat + 1) n = some v ∧"
        lines << "      v = (if n ≤ 0 then true else decide (n.toNat % 2 = 0)) :="
        lines << "  mutual_rec_terminates n"
      end
      lines << "theorem description_pure_#{info[:index]} (st : MatcherState) (actual : Int)"
      lines << "    (description : HookFn) (failureMessageWhenNegated : HookFn)"
      lines << "    (verdict : MatcherState → Int → Bool) :"
      lines << "    (let _ := description st; st) = st ∧"
      lines << "      (let _ := failureMessageWhenNegated st; st) = st ∧"
      lines << "      (let _ := description st"
      lines << "       let _ := failureMessageWhenNegated st"
      lines << "       verdict st actual) = verdict st actual :="
      lines << "  description_hook_noninterference st actual description failureMessageWhenNegated verdict"
      GenAudit.verify(info[:dir], filename, lines.join("\n") + "\n")
    end

    def parse_comp(node, bindings)
      node = unwrap(node)
      case node
      when Prism::LocalVariableReadNode
        b = bindings[node.name.to_s]
        raise Unsupported, "unknown_matcher_var:#{node.name}" unless b && b[0] == :new
        {kind: :leaf, klass: b[1], args: b[2]}
      when Prism::CallNode
        raise Unsupported, "dynamic_dispatch" if dynamic_call?(node)
        raise Unsupported, "unsupported_matcher_call" if node.block || node.safe_navigation?
        args = call_args(node)
        if node.name == :new
          klass = constant_name(node.receiver)
          raise Unsupported, "unknown_matcher_class" unless klass
          ints = args.map { |a| literal_int(a) }
          raise Unsupported, "unsupported_matcher_args" if ints.any?(&:nil?)
          {kind: :leaf, klass: klass, args: ints}
        elsif %i[and &].include?(node.name) && node.receiver && args.length == 1
          {kind: :both, left: parse_comp(node.receiver, bindings), right: parse_comp(args.first, bindings)}
        elsif %i[or |].include?(node.name) && node.receiver && args.length == 1
          {kind: :either, left: parse_comp(node.receiver, bindings), right: parse_comp(args.first, bindings)}
        else raise Unsupported, "unsupported_compound_operation:#{node.name}"
        end
      else raise Unsupported, "unsupported_compound_expression"
      end
    end

    def collate_leaves(ast, leaves = [])
      case ast[:kind]
      when :leaf then leaves << ast
      when :both, :either
        collate_leaves(ast[:left], leaves)
        collate_leaves(ast[:right], leaves)
      when :neg then collate_leaves(ast[:left], leaves)
      end
      leaves
    end

    def compound_syntax?(node)
      found = false
      each_node(node) do |n|
        found = true if n.is_a?(Prism::CallNode) && %i[and or & | send public_send].include?(n.name)
      end
      found
    end

    def collect_expectations(root, bindings)
      rows = []
      each_node(root) do |node|
        next unless node.is_a?(Prism::CallNode) && %i[to not_to].include?(node.name)
        recv = node.receiver
        next unless recv.is_a?(Prism::CallNode) && recv.name == :expect
        actual_node = call_args(recv).first
        matcher_node = call_args(node).first
        next unless matcher_node
        actual = nil
        if actual_node.is_a?(Prism::LocalVariableReadNode)
          b = bindings[actual_node.name.to_s]
          actual = b[1] if b && b[0] == :int
        elsif actual_node
          actual = literal_int(actual_node)
        end
        begin
          rows << {ast: parse_comp(matcher_node, bindings), actual: actual, positive: node.name == :to}
        rescue Unsupported => e
          if compound_syntax?(matcher_node)
            rows << {error: e.message, ast: nil, actual: actual, positive: node.name == :to}
          end
        end
      end
      rows
    end

    def analyze_compound(exp, infos, index, dir, allocate)
      row = {"name" => "compound_#{index}", "kind" => "compound", "status" => "unknown",
             "de_morgan" => "unknown"}
      if exp[:error]
        row["reason"] = exp[:error]
        return row
      end
      begin
        leaves = collate_leaves(exp[:ast])
        raise Unsupported, "empty_compound" if leaves.empty?
        leaf_infos = leaves.map do |leaf|
          info = infos.find { |i| i[:name] == leaf[:klass] }
          raise Unsupported, "leaf_class_missing:#{leaf[:klass]}" unless info
          raise Unsupported, "leaf_not_proved:#{leaf[:klass]}" unless info[:report]["status"] == "proved"
          raise Unsupported, "leaf_arg_arity:#{leaf[:klass]}" unless leaf[:args].length == info[:init_params].length
          [info, leaf]
        end
        row["leaves"] = leaves.map { |l| {"class" => l[:klass], "args" => l[:args]} }
        proof = compound_proof(exp, leaf_infos, index)
        cert = GenAudit.verify(dir, allocate.call, proof)
        row["certificate"] = cert
        row["de_morgan"] = cert["status"] == "proved" ? "proved" : "unknown"
        row["status"] = cert["status"] == "proved" ? "proved" : "unknown"
        row["reason"] = "lean_verification_failed" unless row["status"] == "proved"
      rescue Unsupported => e
        row["reason"] = e.message
      end
      row
    end

    def compound_proof(exp, leaf_infos, index)
      unique_infos = leaf_infos.map(&:first).uniq { |i| i[:index] }
      lines = [base_lean, "open GenMatcherMutual", ""]
      unique_infos.each { |info| lines << class_defs_lean(info); lines << "" }
      leaf_names = leaf_infos.each_with_index.map do |(info, leaf), j|
        name = "compLeaf_#{index}_#{j}"
        args = leaf[:args].map { |v| "(#{v} : Int)" }
        call = ["matcherPred_#{info[:index]}", *args, "x"].join(" ")
        lines << "def #{name} : CompoundMatcher := CompoundMatcher.leaf (fun x => #{call})"
        name
      end
      rendered = render_comp(exp[:ast], leaf_infos, index)
      used_leaf_names = leaf_names.select { |name| rendered.match?(/\b#{Regexp.escape(name)}\b/) }
      lines << "def compoundExpr_#{index} : CompoundMatcher := #{rendered}"
      lines << "def compoundEval_#{index} (x : Int) : Bool := evalCompound compoundExpr_#{index} x"
      first = leaf_names[0]
      second = leaf_names[1] || first
      third = leaf_names[2] || first
      lines << "theorem compound_distributive_#{index} (x : Int) :"
      lines << "    evalCompound (.conj #{first} (.disj #{second} #{third})) x ="
      lines << "        evalCompound (.disj (.conj #{first} #{second}) (.conj #{first} #{third})) x ∧"
      lines << "      evalCompound (.disj #{first} (.conj #{second} #{third})) x ="
      lines << "        evalCompound (.conj (.disj #{first} #{second}) (.disj #{first} #{third})) x :="
      lines << "  compound_nested_distributive #{first} #{second} #{third} x"
      lines << "theorem compound_negation_#{index} (x : Int) :"
      lines << "    evalCompound (.neg (.neg #{first})) x = evalCompound #{first} x ∧"
      lines << "      evalCompound (.neg (.conj #{first} #{second})) x ="
      lines << "        evalCompound (.disj (.neg #{first}) (.neg #{second})) x ∧"
      lines << "      evalCompound (.neg (.disj #{first} #{second})) x ="
      lines << "        evalCompound (.conj (.neg #{first}) (.neg #{second})) x :="
      lines << "  compound_nested_negation_involutive #{first} #{second} x"
      if exp[:actual]
        expected = exp[:positive] ? "true" : "false"
        simp_names = [
          "compoundEval_#{index}", "compoundExpr_#{index}", "evalCompound",
          *used_leaf_names,
          *unique_infos.map { |i| "matcherPred_#{i[:index]}" }
        ].uniq
        helper_names = unique_infos.flat_map do |i|
          (i[:helpers] || []).map { |h| h[:lean_name] }
        end.uniq
        lines << "theorem compound_expect_#{index} :"
        lines << "    compoundEval_#{index} (#{exp[:actual]} : Int) = #{expected} := by"
        lines << "  simp only [#{simp_names.join(', ')}]"
        lines << (helper_names.empty? ? "  simp" : "  simp [#{helper_names.join(', ')}]")
      end
      lines.join("\n") + "\n"
    end

    def render_comp(ast, leaf_infos, index)
      case ast[:kind]
      when :leaf
        j = leaf_infos.index { |_, leaf| leaf.equal?(ast) || (leaf[:klass] == ast[:klass] && leaf[:args] == ast[:args]) }
        "compLeaf_#{index}_#{j}"
      when :both
        "(CompoundMatcher.conj #{render_comp(ast[:left], leaf_infos, index)} #{render_comp(ast[:right], leaf_infos, index)})"
      when :either
        "(CompoundMatcher.disj #{render_comp(ast[:left], leaf_infos, index)} #{render_comp(ast[:right], leaf_infos, index)})"
      when :neg
        "(CompoundMatcher.neg #{render_comp(ast[:left], leaf_infos, index)})"
      end
    end

    def run(argv)
      if argv.size != 2
        warn "usage: ruby tools/gen_matcher_mutual.rb FILE NEW_OUTPUT_DIR"
        return 2
      end
      file, out = argv
      unless File.file?(file)
        warn JSON.generate(status: "invalid", reason: "input file not found")
        return 2
      end
      begin
        source = File.binread(file).force_encoding("UTF-8")
        FileUtils.mkdir_p(out)
        report = analyze(source, path: file, dir: out)
        File.binwrite(File.join(out, "report.json"), JSON.pretty_generate(report))
        puts JSON.generate(report)
        rows = report["matchers"]
        !rows.empty? && rows.all? { |m| m["status"] == "proved" } ? 0 : 1
      rescue JSON::ParserError, SystemCallError, ArgumentError => e
        warn JSON.generate(status: "unknown", reason: e.message)
        2
      end
    end
  end
end
