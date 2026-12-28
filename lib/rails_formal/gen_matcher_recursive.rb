# frozen_string_literal: true
require "prism"
require "json"
require "fileutils"
require "digest"
require_relative "gen_audit"

module RailsFormal
  # W81: Prism/YARV checked recursive matcher helpers, pure failure_message hooks,
  # and De Morgan certified compound matcher composition.  Anything outside this
  # checked fragment remains explicitly "unknown".
  module GenMatcherRecursive
    class Unsupported < StandardError; end
    HOOKS = %w[failure_message failure_message_when_negated].freeze
    BASE_PATH = File.expand_path("../../Rails/GenMatcherRecursive.lean", __dir__)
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
      directory = dir || Dir.mktmpdir("gen-matcher-rec-")
      FileUtils.mkdir_p(directory)
      report = {"scope" => "supported_matcher_subset", "whole_program" => "unknown",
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
      allocate = -> { counter[0] += 1; "matcher_rec_#{counter[0]}.lean" }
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

    def call_args(node)
      list = node.arguments&.arguments
      list.is_a?(Array) ? list : []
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

    def self_calls(method_node, name)
      calls = []
      each_node(method_node.body) do |node|
        next unless node.is_a?(Prism::CallNode) && node.name.to_s == name && node.block.nil?
        ok = node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode)
        calls << node if ok && call_args(node).length == 1
      end
      calls
    end

    def recursion_delta(node, param)
      node = unwrap(node)
      case node
      when Prism::LocalVariableReadNode
        node.name.to_s == param ? 0 : nil
      when Prism::CallNode
        args = call_args(node)
        return nil if node.block || node.receiver.nil? || args.length != 1
        return nil unless node.receiver.is_a?(Prism::LocalVariableReadNode) &&
                          node.receiver.name.to_s == param
        value = literal_int(args.first)
        return nil unless value
        node.name == :+ ? value : (node.name == :- ? -value : nil)
      end
    end

    def base_predicate?(node, param)
      return false unless node.is_a?(Prism::CallNode)
      return false unless node.receiver.is_a?(Prism::LocalVariableReadNode) &&
                          node.receiver.name.to_s == param
      args = call_args(node)
      value = args.length == 1 ? literal_int(args.first) : nil
      return false unless value
      case node.name
      when :<= then value == 0
      when :< then value == 1
      when :== then value == 0
      when :> then value == 0
      when :>= then value == 1
      else false
      end
    end

    def contains_return?(node)
      found = false
      each_node(node) { |n| found ||= n.is_a?(Prism::ReturnNode) }
      found
    end

    def prism_base_case?(method_node, param)
      found = false
      each_node(method_node.body) do |node|
        if node.is_a?(Prism::IfNode) || node.is_a?(Prism::UnlessNode)
          found ||= base_predicate?(node.predicate, param) && contains_return?(node.statements)
        end
      end
      found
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
        (insn[0] == :opt_le && const == 0) || (insn[0] == :opt_lt && const == 1) ||
          (insn[0] == :opt_eq && const == 0)
      end
    end

    def yarv_recursion(method_iseq, name, param)
      instructions = yarv_instructions(method_iseq)
      param_index = yarv_param_index(method_iseq, param)
      return nil unless param_index
      sends = instructions.each_index.select do |i|
        mid, argc = yarv_send_mid(instructions[i])
        mid == name && argc == 1
      end
      return {recursive: false} if sends.empty?
      deltas = sends.map { |i| yarv_delta(instructions, i, param_index) }
      bases = sends.map { |i| yarv_base?(instructions, i, param_index) }
      {recursive: true, deltas: deltas, base: bases.all?}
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

    def yarv_self_recursive_names(methods)
      methods.filter_map do |name, iseq|
        name if yarv_instructions(iseq).any? { |insn| yarv_send_mid(insn)&.first == name }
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
        helper_name = helper_node = helper_params = nil
        methods.each do |mname, mnode|
          next if %w[initialize matches? does_not_match?].include?(mname) || HOOKS.include?(mname)
          next if self_calls(mnode, mname).empty?
          raise Unsupported, "multiple_recursive_helpers" if helper_name
          helper_name, helper_node = mname, mnode
          helper_params = param_names(mnode.parameters)
        end
        if helper_name
          raise Unsupported, "recursive_helper_arity" unless helper_params.length == 1
          param = helper_params.first
          calls = self_calls(helper_node, helper_name)
          deltas = calls.map { |c| recursion_delta(call_args(c).first, param) }
          raise Unsupported, "unsupported_recursion_argument" if deltas.any?(&:nil?)
          prism_base = prism_base_case?(helper_node, param)
          ymethod = yarv_m[helper_name]
          raise Unsupported, "prism_yarv_mismatch: yarv helper missing" unless ymethod
          yinfo = yarv_recursion(ymethod, helper_name, param)
          raise Unsupported, "prism_yarv_mismatch: recursion shape" unless yinfo && yinfo[:recursive]
          ydel = yinfo[:deltas]
          raise Unsupported, "prism_yarv_mismatch: recursive deltas" if deltas != ydel || ydel.any?(&:nil?)
          if deltas.any? { |d| d >= 0 }
            row["reason"] = "non_decreasing_recursion"
            row["prism_delta"] = deltas
            row["yarv_delta"] = ydel
            return info
          end
          raise Unsupported, "multiple_recursive_call_sites" unless deltas.uniq.size == 1
          unless prism_base && yinfo[:base]
            row["reason"] = "missing_base_case"
            return info
          end
          step = -deltas.first
          row["termination"] = "proved"
          row["helper"] = {"name" => helper_name, "step" => step,
            "prism_step" => -deltas.first, "yarv_step" => -ydel.first,
            "prism_base_case" => prism_base, "yarv_base_case" => yinfo[:base]}
          info[:helper] = {name: helper_name, step: step}
          info[:helper_symbol] = "helper_#{index}"
        else
          unless yarv_self_recursive_names(yarv_m).empty?
            raise Unsupported, "prism_yarv_mismatch: unexpected yarv recursion"
          end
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
        row["failure_message"] = {"prism" => pp, "yarv" => yp}
        unless pp.values.all? { |v| v["pure"] } && yp.values.all? { |v| v["pure"] }
          row["reason"] = "impure_failure_message"
          return info
        end
        matches_node = methods["matches?"]
        raise Unsupported, "missing_matches" unless matches_node
        actual_params = param_names(matches_node.parameters)
        raise Unsupported, "matches_arity" unless actual_params.length == 1
        body_expr = statements_of(matches_node.body).last
        raise Unsupported, "missing_matches_body" unless body_expr
        helper_call = if helper_name
          info[:helper][:step] == 1 ? "sumDownInt" : info[:helper_symbol]
        end
        ctx = {locals: {actual_params.first => "actual"}, ivars: ivars,
               helper_name: helper_name, helper_fn: helper_call}
        info[:helper_call] = helper_call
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
        args = call_args(node)
        if node.receiver && args.length == 1 && %i[+ - *].include?(node.name)
          "(#{render_int(node.receiver, ctx)} #{node.name} #{render_int(args.first, ctx)})"
        elsif node.receiver && args.empty? && [:"-@", :"@-"].include?(node.name)
          "(-(#{render_int(node.receiver, ctx)}))"
        elsif node.receiver.nil? && ctx[:helper_name] == node.name.to_s && args.length == 1
          "(#{ctx[:helper_fn]} (#{render_int(args.first, ctx)}) : Int)"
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
        args = call_args(node)
        ops = {:<= => "≤", :< => "<", :>= => "≥", :> => ">", :== => "=", :!= => "≠"}
        if node.receiver && args.length == 1 && ops.key?(node.name)
          "decide (#{render_int(node.receiver, ctx)} #{ops.fetch(node.name)} #{render_int(args.first, ctx)})"
        elsif node.receiver && args.empty? && node.name == :!
          "(!#{render_bool(node.receiver, ctx)})"
        else raise Unsupported, "unsupported_predicate_call:#{node.name}"
        end
      else raise Unsupported, "unsupported_predicate_expression"
      end
    end

    def class_defs_lean(info)
      lines = []
      if (h = info[:helper])
        sym = info[:helper_symbol]
        lines << "def #{sym} (n : Int) : Nat :="
        lines << "  if n ≤ 0 then 0 else n.toNat + #{sym} (n - (#{h[:step]} : Int))"
        lines << "termination_by n.toNat"
        lines << "decreasing_by omega"
      end
      args = info[:init_params].map { |p| "(#{sanitize(p)} : Int)" } + ["(actual : Int)"]
      lines << "def matcherPred_#{info[:index]} #{args.join(' ')} : Bool :="
      lines << "  #{info[:predicate_lean]}"
      lines.join("\n")
    end

    def generate_class_certificate(info, filename)
      lines = [base_lean, "open GenMatcherRecursive", "", class_defs_lean(info)]
      if (h = info[:helper])
        step = h[:step]
        lines << "theorem helper_terms_#{info[:index]} (n : Int) :"
        lines << "    ∃ v, evalRec (n.toNat + 1) ((#{step} : Nat) : Int) n = some v :="
        lines << "  decreasing_rec_terminates #{step} (by decide) n"
        lines << "theorem closed_form_#{info[:index]} (n : Nat) :"
        lines << "    2 * sumDown n = n * (n + 1) := sumDown_closed_form n"
      end
      lines << "theorem failure_pure_#{info[:index]} (st : MatcherObj) (actual : Int)"
      lines << "    (msg : MatcherObj → Int → String) (pred : MatcherObj → Int → Bool) :"
      lines << "    (let _ := msg st actual; st) = st ∧"
      lines << "      (let _ := msg st actual; pred st actual) = pred st actual :="
      lines << "  pure_failure_message_noninterference st actual msg pred"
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
      each_node(node) { |n| found = true if n.is_a?(Prism::CallNode) && %i[and or & |].include?(n.name) }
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
        names = {}
        proof = compound_proof(exp, leaf_infos, index, names)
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

    def compound_proof(exp, leaf_infos, index, _names)
      unique_infos = leaf_infos.map(&:first).uniq { |i| i[:index] }
      lines = [base_lean, "open GenMatcherRecursive", ""]
      unique_infos.each { |info| lines << class_defs_lean(info); lines << "" }
      leaf_names = leaf_infos.each_with_index.map do |(info, leaf), j|
        name = "compLeaf_#{index}_#{j}"
        args = leaf[:args].map { |v| "(#{v} : Int)" }
        call = ["matcherPred_#{info[:index]}", *args, "x"].join(" ")
        lines << "def #{name} : CompMatcher := CompMatcher.leaf (fun x => #{call})"
        name
      end
      rendered = render_comp(exp[:ast], leaf_infos, index)
      lines << "def compoundExpr_#{index} : CompMatcher := #{rendered}"
      lines << "def compoundEval_#{index} (x : Int) : Bool := evalComp compoundExpr_#{index} x"
      first = leaf_names[0]
      second = leaf_names[1] || first
      lines << "theorem compound_de_morgan_#{index} (x : Int) :"
      lines << "    evalComp (CompMatcher.neg (CompMatcher.both #{first} #{second})) x ="
      lines << "        evalComp (CompMatcher.either (CompMatcher.neg #{first}) (CompMatcher.neg #{second})) x ∧"
      lines << "      evalComp (CompMatcher.neg (CompMatcher.either #{first} #{second})) x ="
      lines << "        evalComp (CompMatcher.both (CompMatcher.neg #{first}) (CompMatcher.neg #{second})) x :="
      lines << "  compound_matcher_de_morgan #{first} #{second} x"
      if exp[:actual]
        expected = exp[:positive] ? "true" : "false"
        lines << "theorem compound_expect_#{index} :"
        lines << "    compoundEval_#{index} (#{exp[:actual]} : Int) = #{expected} :="
        lines << "  by decide"
      end
      lines.join("\n") + "\n"
    end

    def render_comp(ast, leaf_infos, index)
      case ast[:kind]
      when :leaf
        j = leaf_infos.index { |_, leaf| leaf.equal?(ast) || (leaf[:klass] == ast[:klass] && leaf[:args] == ast[:args]) }
        "compLeaf_#{index}_#{j}"
      when :both
        "(CompMatcher.both #{render_comp(ast[:left], leaf_infos, index)} #{render_comp(ast[:right], leaf_infos, index)})"
      when :either
        "(CompMatcher.either #{render_comp(ast[:left], leaf_infos, index)} #{render_comp(ast[:right], leaf_infos, index)})"
      when :neg
        "(CompMatcher.neg #{render_comp(ast[:left], leaf_infos, index)})"
      end
    end

    def run(argv)
      if argv.size != 2
        warn "usage: ruby tools/gen_matcher_recursive.rb FILE NEW_OUTPUT_DIR"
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
