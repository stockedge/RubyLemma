# frozen_string_literal: true
require "json"
require "prism"
require_relative "gen_audit"

module RailsFormal
  # W88: Prism/YARV checks for closed-candidate instance_eval (string and
  # block), binding.eval, and multi-level exception rescue dispatch.
  class GenEvalInstanceHier
    MODEL = File.read(
      File.expand_path("../../Rails/GenEvalInstanceHier.lean", __dir__),
      encoding: "UTF-8"
    ).freeze

    EXCEPTION_CLASSES = {
      "Exception" => "exception",
      "StandardError" => "standardError",
      "RuntimeError" => "runtimeError",
      "NameError" => "nameError",
      "NoMethodError" => "noMethodError",
      "IndexError" => "indexError",
      "KeyError" => "keyError",
      "ArgumentError" => "argumentError",
      "ZeroDivisionError" => "zeroDivisionError",
      "TypeError" => "typeError",
      "IOError" => "ioError",
      "RangeError" => "rangeError",
      "FrozenError" => "frozenError"
    }.freeze

    OPAQUE_METHODS = %i[message backtrace full_message cause inspect to_s].freeze
    BINARY_OPS = { :+ => :add, :- => :sub, :* => :mul }.freeze

    def self.audit(source, path, dir, compiled: nil)
      scan = new
      scan.scan(source, path, compiled: compiled)
      scan.results(dir)
    end

    def scan(source, path, compiled: nil)
      @path = path
      @classes = {}
      @consts = Hash.new { |h, k| h[k] = {} }
      @ivar_values = Hash.new { |h, k| h[k] = Hash.new { |hh, kk| hh[kk] = [] } }
      @ivar_unknown = Hash.new { |h, k| h[k] = {} }
      @sites = []
      @parse_error = nil
      @source = source
      @compiled = compiled
      parsed = Prism.parse(source)
      unless parsed.success?
        @parse_error = "source_syntax_error"
        return
      end
      collect_decls(parsed.value, [], nil)
      @classes.each_value do |info|
        next unless info[:parent_ref]
        info[:parent] = resolve_class_ref(info[:parent_ref], info[:lexical])
      end
      scan_sites(parsed.value, new_context([], nil, nil, false))
      @compiled ||= RubyVM::InstructionSequence.compile(source, path, path, 1)
    rescue SyntaxError, ArgumentError, EncodingError => e
      @parse_error = "source_compile_error:#{e.class}"
    end

    def results(dir)
      return [unknown_row(nil, @parse_error)] if @parse_error
      @sites.each_with_index.map do |site, index|
        row = base_row(site)
        proof = catch(:unknown) { build_certificate(site, row) }
        if String === proof
          verified = GenAudit.verify(dir, "eval_instance_hier_#{index}.lean", proof)
          row["certificate"] = verified["file"]
          row["sha256"] = verified["sha256"]
          row["status"] = verified["status"]
          row["diagnostic"] = verified["diagnostic"] if verified["diagnostic"]
        else
          row["reason"] = proof.to_s
        end
        row
      end
    end

    private

    def new_context(lexical, owner, method_name, dead)
      {lexical: lexical, owner: owner, method_name: method_name, dead: dead,
       locals: {}, bindings: {}, class_locals: {}}
    end

    def base_row(site)
      {"kind" => site ? site[:kind].to_s : "unknown", "line" => site && site[:line],
       "status" => "unknown", "whole_program" => "unknown",
       "unexecuted_branch_reachability" => "unknown",
       "arbitrary_eval_soundness" => "unknown"}
    end

    def unknown_row(site, reason)
      base_row(site).merge("reason" => reason.to_s)
    end

    def fail_unknown(reason) = throw(:unknown, reason)

    def shape!(ok, reason = :unsupported_shape)
      fail_unknown(reason) unless ok
    end

    def const_ref(node)
      case node
      when Prism::ConstantReadNode
        node.name.to_s
      when Prism::ConstantPathNode
        text = node.slice.delete_prefix("::")
        text.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/) ? text : nil
      end
    end

    def qualify(lexical, name)
      name.include?("::") ? name : (lexical.empty? ? name : "#{lexical.last}::#{name}")
    end

    def unwrap_parens(node)
      while Prism::ParenthesesNode === node
        stmts = node.body
        shape!(Prism::StatementsNode === stmts && stmts.body.one?, :unsupported_parentheses)
        node = stmts.body.first
      end
      node
    end

    def single_statement(node)
      shape!(Prism::StatementsNode === node && node.body.one?, :unsupported_statements)
      node.body.first
    end

    def call_args(call)
      call.arguments && call.arguments.arguments
    end

    def collect_decls(node, lexical, owner)
      return unless node
      case node
      when Prism::ClassNode, Prism::ModuleNode
        name = const_ref(node.constant_path)
        if name
          path = qualify(lexical, name)
          parent_ref = Prism::ClassNode === node && node.superclass ? const_ref(node.superclass) : nil
          @classes[path] = {parent_ref: parent_ref, lexical: lexical.dup}
          Array(node.body&.compact_child_nodes).each do |child|
            collect_decls(child, lexical + [path], path)
          end
          return
        end
      when Prism::ConstantWriteNode
        if owner && Prism::IntegerNode === node.value
          @consts[owner][node.name.to_s] = node.value.value
        end
      when Prism::InstanceVariableWriteNode
        if owner
          if Prism::IntegerNode === node.value
            @ivar_values[owner][node.name.to_s] << node.value.value
          else
            @ivar_unknown[owner][node.name.to_s] = true
          end
        end
      end
      node.compact_child_nodes.each { |child| collect_decls(child, lexical, owner) }
    end

    def resolve_class_ref(ref, lexical)
      return nil unless ref
      return ref if @classes.key?(ref) && ref.include?("::")
      lexical.reverse_each do |prefix|
        candidate = "#{prefix}::#{ref}"
        return candidate if @classes.key?(candidate)
      end
      @classes.key?(ref) ? ref : nil
    end

    def resolve_target_const(target, name)
      direct = @consts[target][name]
      return {direct: direct, value: direct, found: :target} if direct
      seen = {target => true}
      parent = @classes[target][:parent]
      while parent && @classes.key?(parent) && !seen[parent]
        return {direct: nil, value: @consts[parent][name], found: :parent} if @consts[parent].key?(name)
        seen[parent] = true
        parent = @classes[parent][:parent]
      end
      {direct: nil, value: nil, found: nil}
    end

    def resolve_lexical_const(lexical, name)
      path = lexical.reverse.find { |candidate| @consts[candidate].key?(name) }
      path && @consts[path][name]
    end

    def binding_call?(node)
      Prism::CallNode === node && node.name == :binding && node.receiver.nil? &&
        node.block.nil? && (node.arguments.nil? || call_args(node).empty?)
    end

    def binding_receiver?(recv, ctx)
      return false unless recv
      if binding_call?(recv)
        true
      elsif Prism::LocalVariableReadNode === recv
        ctx[:bindings].key?(recv.name.to_s)
      else
        false
      end
    end

    def static_truthiness(node)
      node = unwrap_parens(node)
      case node
      when Prism::FalseNode, Prism::NilNode then false
      when Prism::TrueNode, Prism::IntegerNode, Prism::FloatNode,
           Prism::StringNode, Prism::SymbolNode then true
      else nil
      end
    end

    def parameter_names(params)
      return [] unless params
      names = []
      %i[requireds optionals posts].each do |key|
        Array(params.public_send(key)).each do |param|
          names << param.name.to_s if param.respond_to?(:name) && param.name
        end
      end
      rest = params.rest
      names << rest.name.to_s if rest && rest.respond_to?(:name) && rest.name
      Array(params.keywords).each do |param|
        names << param.name.to_s if param.respond_to?(:name) && param.name
      end
      kwrest = params.keyword_rest
      names << kwrest.name.to_s if kwrest && kwrest.respond_to?(:name) && kwrest.name
      block = params.block
      names << block.name.to_s if block && block.respond_to?(:name) && block.name
      names.uniq
    end

    def prepare_frame(node, ctx, method_name)
      frame = new_context(ctx[:lexical], ctx[:owner], method_name, ctx[:dead])
      parameter_names(node.parameters).each do |name|
        frame[:locals][name] = {known: false, value: nil}
      end
      frame
    end

    def scan_sites(node, ctx)
      return unless node
      case node
      when Prism::ClassNode, Prism::ModuleNode
        name = const_ref(node.constant_path)
        if name
          path = qualify(ctx[:lexical], name)
          inner = new_context(ctx[:lexical] + [path], path, nil, ctx[:dead])
          Array(node.body&.compact_child_nodes).each { |child| scan_sites(child, inner) }
          return
        end
      when Prism::DefNode
        frame = prepare_frame(node, ctx, node.name.to_s)
        scan_sites(node.parameters, frame) if node.parameters
        scan_sites(node.body, frame)
        return
      when Prism::LocalVariableWriteNode
        scan_sites(node.value, ctx)
        name = node.name.to_s
        value = begin
          unwrap_parens(node.value)
        rescue StandardError
          node.value
        end
        if Prism::IntegerNode === value
          ctx[:locals][name] = {known: true, value: value.value}
        else
          ctx[:locals][name] = {known: false, value: nil}
        end
        if binding_call?(value)
          ctx[:bindings][name] = true
        else
          ctx[:bindings].delete(name)
        end
        ref = local_class_ref(value)
        if ref
          ctx[:class_locals][name] = ref
        else
          ctx[:class_locals].delete(name)
        end
        return
      when Prism::IfNode
        scan_sites(node.predicate, ctx)
        truth = static_truthiness(node.predicate)
        if truth == false
          scan_sites(node.statements, branch_context(ctx, true))
          scan_sites(node.subsequent, branch_context(ctx, ctx[:dead]))
        elsif truth == true
          scan_sites(node.statements, branch_context(ctx, ctx[:dead]))
          scan_sites(node.subsequent, branch_context(ctx, true))
        else
          scan_sites(node.statements, branch_context(ctx, ctx[:dead]))
          scan_sites(node.subsequent, branch_context(ctx, ctx[:dead]))
        end
        return
      when Prism::UnlessNode
        scan_sites(node.predicate, ctx)
        truth = static_truthiness(node.predicate)
        if truth == true
          scan_sites(node.statements, branch_context(ctx, true))
          scan_sites(node.else_clause, branch_context(ctx, ctx[:dead]))
        elsif truth == false
          scan_sites(node.statements, branch_context(ctx, ctx[:dead]))
          scan_sites(node.else_clause, branch_context(ctx, true))
        else
          scan_sites(node.statements, branch_context(ctx, ctx[:dead]))
          scan_sites(node.else_clause, branch_context(ctx, ctx[:dead]))
        end
        return
      when Prism::BeginNode
        if node.rescue_clause
          @sites << {kind: :rescue, node: node, lexical: ctx[:lexical].dup,
                     owner: ctx[:owner], method: ctx[:method_name],
                     line: node.rescue_clause.location.start_line,
                     dead: ctx[:dead], from_eval_string: false}
        end
      when Prism::CallNode
        handle_call(node, ctx)
      end
      node.compact_child_nodes.each { |child| scan_sites(child, ctx) }
    end

    def branch_context(ctx, dead)
      ctx.merge(dead: dead, locals: ctx[:locals].dup, bindings: ctx[:bindings].dup,
                class_locals: ctx[:class_locals].dup)
    end

    def local_class_ref(value)
      return nil unless Prism::CallNode === value && value.name == :new &&
                        value.receiver && value.arguments.nil? && value.block.nil?
      const_ref(unwrap_parens(value.receiver))
    rescue StandardError
      nil
    end

    def snapshot_call_site(node, ctx, kind)
      {kind: kind, node: node, lexical: ctx[:lexical].dup, owner: ctx[:owner],
       method: ctx[:method_name], line: node.location.start_line, dead: ctx[:dead],
       locals: ctx[:locals].dup, bindings: ctx[:bindings].dup,
       class_locals: ctx[:class_locals].dup}
    end

    def handle_call(node, ctx)
      name = node.name
      args = call_args(node)
      if name == :instance_eval
        if node.block && contains_rescue_node?(node.block)
          nil
        elsif args&.one? && Prism::StringNode === args.first
          added = scan_literal_eval_string(args.first, node, ctx)
          @sites << snapshot_call_site(node, ctx, :instance_eval) unless added
        else
          @sites << snapshot_call_site(node, ctx, :instance_eval)
        end
      elsif name == :eval
        if binding_receiver?(node.receiver, ctx)
          @sites << snapshot_call_site(node, ctx, :binding_eval)
        elsif args&.one? && Prism::StringNode === args.first
          scan_literal_eval_string(args.first, node, ctx)
        else
          @sites << snapshot_call_site(node, ctx, :eval).merge(forced_reason: :dynamic_string_argument)
        end
      elsif %i[class_eval module_eval].include?(name)
        scan_literal_eval_string(args&.first, node, ctx) if args&.one? && Prism::StringNode === args.first
      end
    end

    def contains_rescue_node?(node)
      return false unless node
      return true if Prism::BeginNode === node && node.rescue_clause
      node.compact_child_nodes.any? { |child| contains_rescue_node?(child) }
    end

    def scan_literal_eval_string(string_node, call_node, ctx)
      text = string_node.unescaped
      return false unless String === text && text.valid_encoding?
      parsed = Prism.parse(text)
      return false unless parsed.success?
      before = @sites.size
      find_nested_rescue_sites(parsed.value, call_node, ctx)
      @sites.size > before
    rescue ArgumentError, EncodingError
      false
    end

    def find_nested_rescue_sites(node, call_node, ctx)
      return unless node
      if Prism::BeginNode === node && node.rescue_clause
        @sites << {kind: :rescue, node: node, lexical: ctx[:lexical].dup,
                   owner: ctx[:owner], method: ctx[:method_name],
                   line: call_node.location.start_line, dead: ctx[:dead],
                   from_eval_string: true}
      end
      node.compact_child_nodes.each { |child| find_nested_rescue_sites(child, call_node, ctx) }
    end

    def build_certificate(site, row)
      case site[:kind]
      when :instance_eval then build_instance_eval_certificate(site, row)
      when :binding_eval then build_binding_certificate(site, row)
      when :rescue then build_rescue_certificate(site, row)
      when :eval then fail_unknown(site[:forced_reason] || :unsupported_eval_call)
      else fail_unknown(:unsupported_site)
      end
    end

    def instance_target_class(call, site)
      receiver = call.receiver
      if receiver.nil? || Prism::SelfNode === receiver
        return site[:owner] || fail_unknown(:unresolved_target_class)
      end
      receiver = unwrap_parens(receiver) rescue receiver
      if (ref = const_ref(receiver))
        resolved = resolve_class_ref(ref, site[:lexical])
        shape!(resolved, :unresolved_target_class)
        return resolved
      end
      if Prism::CallNode === receiver && receiver.name == :new && receiver.receiver &&
         receiver.arguments.nil? && receiver.block.nil?
        ref = const_ref(unwrap_parens(receiver.receiver)) rescue nil
        resolved = ref && resolve_class_ref(ref, site[:lexical])
        shape!(resolved, :unresolved_target_class)
        return resolved
      end
      if Prism::LocalVariableReadNode === receiver
        ref = site[:class_locals][receiver.name.to_s]
        resolved = ref && resolve_class_ref(ref, site[:lexical])
        shape!(resolved, :unresolved_target_class)
        return resolved
      end
      fail_unknown(:unsupported_eval_receiver)
    end

    def parse_expression(node, mode, site)
      node = unwrap_parens(node)
      case node
      when Prism::IntegerNode
        shape!(node.value.bit_length <= 1024, :unsupported_integer_literal)
        [:lit, node.value]
      when Prism::InstanceVariableReadNode
        shape!(%i[string block].include?(mode), :unsupported_expression)
        [:ivar, node.name.to_s]
      when Prism::LocalVariableReadNode
        shape!(%i[block binding].include?(mode), :unsupported_expression)
        name = node.name.to_s
        shape!(site[:locals].key?(name), mode == :binding ? :unresolved_binding_local : :unresolved_outer_local)
        [:local, name]
      when Prism::ConstantReadNode, Prism::ConstantPathNode
        shape!(%i[string block].include?(mode), :unsupported_expression)
        name = const_ref(node)
        shape!(name, :unsupported_constant_expression)
        [:const, name]
      when Prism::CallNode
        op = BINARY_OPS[node.name]
        args = call_args(node)
        shape!(op && !node.block && !node.safe_navigation? && node.receiver &&
               args && args.one?, :unsupported_expression)
        [op, parse_expression(node.receiver, mode, site),
         parse_expression(args.first, mode, site)]
      else
        fail_unknown(:unsupported_expression)
      end
    end

    def expr_ivars(expr)
      case expr[0]
      when :ivar then [expr[1]]
      when :add, :sub, :mul then (expr_ivars(expr[1]) + expr_ivars(expr[2])).uniq
      else []
      end
    end

    def expr_locals(expr)
      case expr[0]
      when :local then [expr[1]]
      when :add, :sub, :mul then (expr_locals(expr[1]) + expr_locals(expr[2])).uniq
      else []
      end
    end

    def expr_consts(expr)
      case expr[0]
      when :const then [expr[1]]
      when :add, :sub, :mul then (expr_consts(expr[1]) + expr_consts(expr[2])).uniq
      else []
      end
    end

    def expr_term(expr)
      case expr[0]
      when :lit then "(.lit (#{expr[1]} : Int))"
      when :ivar then "(.ivar #{lean_string(expr[1])})"
      when :local then "(.local #{lean_string(expr[1])})"
      when :const then "(.const #{lean_string(expr[1])})"
      when :add, :sub, :mul
        op = {add: "add", sub: "sub", mul: "mul"}.fetch(expr[0])
        "(.#{op} #{expr_term(expr[1])} #{expr_term(expr[2])})"
      end
    end

    def eval_term(expr, var_names, const_values)
      case expr[0]
      when :lit then "(#{expr[1]} : Int)"
      when :ivar then var_names.fetch(expr[1])
      when :local then var_names.fetch(expr[1])
      when :const then "(#{const_values.fetch(expr[1])} : Int)"
      when :add then "(#{eval_term(expr[1], var_names, const_values)} + #{eval_term(expr[2], var_names, const_values)})"
      when :sub then "(#{eval_term(expr[1], var_names, const_values)} - #{eval_term(expr[2], var_names, const_values)})"
      when :mul then "(#{eval_term(expr[1], var_names, const_values)} * #{eval_term(expr[2], var_names, const_values)})"
      end
    end

    def eval_known(expr, ivar_values, local_values, const_values)
      case expr[0]
      when :lit then expr[1]
      when :ivar then ivar_values[expr[1]]
      when :local then local_values[expr[1]]
      when :const then const_values[expr[1]]
      when :add, :sub, :mul
        left = eval_known(expr[1], ivar_values, local_values, const_values)
        right = eval_known(expr[2], ivar_values, local_values, const_values)
        return nil if left.nil? || right.nil?
        case expr[0]
        when :add then left + right
        when :sub then left - right
        when :mul then left * right
        end
      end
    end

    def known_ivar(site, name)
      owner = site[:owner]
      return nil unless owner
      return nil if @ivar_unknown[owner][name]
      values = @ivar_values[owner][name] || []
      return nil unless values.uniq.size == 1
      values.first
    end

    def known_local(site, name)
      entry = site[:locals][name]
      entry && entry[:known] ? entry[:value] : nil
    end

    def lean_string(value) = JSON.generate(value.to_s)

    def build_env_table(name, mapping, params)
      # mapping keys are inserted in given order; each value expression uses params.
      if params.empty?
        header = "def #{name} : EnvTable :="
      else
        header = "def #{name} (#{params.join(' ')} : Int) : EnvTable :="
      end
      body = if mapping.empty?
               "fun _ => none"
             else
               pairs = mapping.to_a
               expr = "none"
               pairs.reverse_each do |key, value_expr|
                 expr = "if s = #{lean_string(key)} then some #{value_expr} else #{expr}"
               end
               "fun s => #{expr}"
             end
      "#{header}\n  #{body}"
    end

    def verify_yarv_method_ops!(source, method_name)
      iseq = RubyVM::InstructionSequence.compile(source, @path, @path, 1)
      seq = nil
      each_iseq(iseq.to_a) do |entry|
        seq ||= entry if entry[9] == :method && entry[5] == method_name
      end
      shape!(seq, :yarv_method_missing)
      ops = instruction_arrays(seq[13])
      shape!(!ops.empty? && ops.last.first == :leave, :yarv_method_shape)
      ops
    rescue SyntaxError, ArgumentError, EncodingError
      fail_unknown(:yarv_compile_error)
    end

    def each_iseq(value, &block)
      return unless Array === value
      if value.first == "YARVInstructionSequence/SimpleDataFormat"
        yield value
        each_iseq(value[12], &block)
        each_iseq(value[13], &block)
      else
        value.each { |child| each_iseq(child, &block) }
      end
    end

    def instruction_arrays(list)
      Array(list).select { |item| Array === item }
    end

    def has_getinstancevariable?(ops)
      ops.any? { |op| op.first.to_s.start_with?("getinstancevariable") }
    end

    def has_getlocal?(ops)
      ops.any? { |op| op.first.to_s.start_with?("getlocal") }
    end

    def has_constant_load?(ops)
      ops.any? do |op|
        %i[opt_getconstant_path getconstant].include?(op.first) ||
          (op.first == :send && Hash === op[1] && %i[const_get].include?(op[1][:mid]))
      end
    end

    def has_binary_op?(ops, expr)
      return false unless %i[add sub mul].include?(expr[0])
      expected = {add: :+, sub: :-, mul: :*}.fetch(expr[0])
      ops.any? do |op|
        case op.first
        when :opt_plus then expected == :+
        when :opt_minus then expected == :-
        when :opt_mult then expected == :*
        when :opt_send_without_block, :send
          Hash === op[1] && op[1][:mid] == expected
        else false
        end
      end
    end

    def verify_yarv_string_expr!(text, expr)
      wrapper = "def __w88_string_candidate\n#{text}\nend\n"
      ops = verify_yarv_method_ops!(wrapper, "__w88_string_candidate")
      shape!(has_getinstancevariable?(ops), :yarv_ivar_load) if expr_ivars(expr).any?
      shape!(has_constant_load?(ops), :yarv_constant_load) if expr_consts(expr).any?
      shape!(has_binary_op?(ops, expr), :yarv_binary_op) if %i[add sub mul].include?(expr[0])
      ops
    end

    def verify_yarv_block_expr!(text, expr, locals)
      params = locals.join(", ")
      signature = params.empty? ? "def __w88_block_candidate" : "def __w88_block_candidate(#{params})"
      wrapper = "#{signature}\n  proc { #{text} }\nend\n"
      iseq = RubyVM::InstructionSequence.compile(wrapper, @path, @path, 1)
      seq = nil
      each_iseq(iseq.to_a) do |entry|
        seq ||= entry if entry[9] == :block
      end
      shape!(seq, :yarv_block_missing)
      ops = instruction_arrays(seq[13])
      shape!(!ops.empty? && ops.last.first == :leave, :yarv_block_shape)
      shape!(has_getinstancevariable?(ops), :yarv_ivar_load) if expr_ivars(expr).any?
      shape!(has_getlocal?(ops), :yarv_local_load) if locals.any?
      shape!(has_binary_op?(ops, expr), :yarv_binary_op) if %i[add sub mul].include?(expr[0])
      ops
    rescue SyntaxError, ArgumentError, EncodingError
      fail_unknown(:yarv_compile_error)
    end

    def verify_yarv_binding_expr!(text, expr, locals)
      wrapper = "def __w88_binding_candidate(#{locals.join(', ')})\n#{text}\nend\n"
      ops = verify_yarv_method_ops!(wrapper, "__w88_binding_candidate")
      shape!(has_getlocal?(ops), :yarv_local_load) if locals.any?
      shape!(has_binary_op?(ops, expr), :yarv_binary_op) if %i[add sub mul].include?(expr[0])
      ops
    rescue SyntaxError, ArgumentError, EncodingError
      fail_unknown(:yarv_compile_error)
    end

    def rescue_matcher_names(ops)
      names = []
      ops.each_with_index do |op, index|
        next unless op.first == :checkmatch
        prev = index.positive? ? ops[index - 1] : nil
        shape!(prev, :yarv_rescue_matcher)
        name = case prev.first
               when :opt_getconstant_path
                 path = Array(prev[1])
                 shape!(!path.empty?, :yarv_rescue_matcher)
                 path.last.to_s
               when :putobject
                 prev[1].to_s
               when :getconstant
                 prev[1].to_s
               else
                 fail_unknown(:yarv_rescue_matcher)
               end
        names << name
      end
      names
    end

    def verify_yarv_rescue!(begin_slice, expected_names)
      wrappers = [
        "def __w88_rescue_candidate\n#{begin_slice}\nend\n",
        begin_slice,
        @source
      ].compact
      matched = false
      compiled_any = false
      wrappers.each do |source|
        iseq = begin
          RubyVM::InstructionSequence.compile(source, @path, @path, 1)
        rescue SyntaxError, ArgumentError, EncodingError
          nil
        end
        next unless iseq
        compiled_any = true
        rescues = []
        each_iseq(iseq.to_a) { |entry| rescues << entry if entry[9] == :rescue }
        rescues.each do |seq|
          ops = instruction_arrays(seq[13])
          shape!(!ops.empty? && ops.last == [:throw, 0], :yarv_rescue_shape)
          next unless rescue_matcher_names(ops) == expected_names
          matched = true
          break
        end
        break if matched
      end
      fail_unknown(:yarv_rescue_compile_error) unless compiled_any
      fail_unknown(:yarv_rescue_order) unless matched
      true
    end

    def parse_eval_code(text)
      shape!(String === text && text.valid_encoding? && text.bytesize <= 4096, :invalid_string_argument)
      parsed = Prism.parse(text)
      shape!(parsed.success?, :string_syntax_error)
      expr_node = single_statement(parsed.value.statements)
      expr_node
    end

    def build_instance_eval_certificate(site, row)
      call = site[:node]
      row["eval_method"] = "instance_eval"
      row["unexecuted_branch"] = site[:dead]
      if call.block
        args = call_args(call)
        shape!(!(call.block && args && !args.empty?), :unsupported_eval_call)
        build_instance_block_certificate(site, row, call)
      else
        args = call_args(call)
        shape!(args && args.one?, :unsupported_eval_arguments)
        arg = args.first
        fail_unknown(:dynamic_string_argument) unless Prism::StringNode === arg
        text = arg.unescaped
        expr_node = parse_eval_code(text)
        expr = parse_expression(expr_node, :string, site)
        build_expr_certificate(site, row, :string, expr, text)
      end
    end

    def build_instance_block_certificate(site, row, call)
      blk = call.block
      shape!(Prism::BlockNode === blk, :unsupported_block_shape)
      params = blk.parameters
      shape!(params.nil? ||
             (Prism::BlockParametersNode === params && params.parameters.nil?) ||
             (Prism::BlockParametersNode === params &&
              parameter_names(params.parameters).empty?), :unsupported_block_parameters)
      expr_node = single_statement(blk.body)
      expr = parse_expression(expr_node, :block, site)
      text = blk.body.slice
      build_expr_certificate(site, row, :block, expr, text)
    end

    def resolve_constants(expr, mode, site, call)
      consts = {}
      expr_consts(expr).each do |name|
        if mode == :string
          target = instance_target_class(call, site)
          resolved = resolve_target_const(target, name)
          if resolved[:found]
            consts[name] = {value: resolved[:value], origin: resolved[:found].to_s,
                            target_bucket: true}
          else
            lexical_value = resolve_lexical_const(site[:lexical], name)
            shape!(!lexical_value.nil?, :unresolved_constant)
            consts[name] = {value: lexical_value, origin: "lexical", target_bucket: false}
          end
        else
          lexical_value = resolve_lexical_const(site[:lexical], name)
          shape!(!lexical_value.nil?, :unresolved_constant)
          consts[name] = {value: lexical_value, origin: "lexical", target_bucket: false}
        end
      end
      consts
    end

    def build_expr_certificate(site, row, mode, expr, text)
      call = site[:node]
      if site[:dead]
        row["unexecuted_branch"] = true
      else
        row["unexecuted_branch"] = false
      end
      consts = resolve_constants(expr, mode, site, call) if %i[string block].include?(mode)
      consts ||= {}
      const_values = consts.transform_values { |info| info[:value] }
      ivars = expr_ivars(expr)
      locals = expr_locals(expr)

      if mode == :string
        verify_yarv_string_expr!(text, expr)
      elsif mode == :block
        verify_yarv_block_expr!(text, expr, locals)
      else
        verify_yarv_binding_expr!(text, expr, locals)
      end

      ivar_params = ivars.each_index.map { |i| "iv#{i}" }
      local_params = locals.each_index.map { |i| "lv#{i}" }
      var_names = {}
      ivars.each_with_index { |name, i| var_names[name] = ivar_params[i] }
      locals.each_with_index { |name, i| var_names[name] = local_params[i] }

      ivar_map = ivars.each_with_index.to_h { |name, i| [name, ivar_params[i]] }
      local_map = locals.each_with_index.to_h { |name, i| [name, local_params[i]] }

      lines = []
      target = mode == :string ? instance_target_class(call, site) : nil
      if mode == :string
        row["scope"] = "instance_eval_string"
        row["mode"] = "string"
        row["target"] = target
        row["receiver_ivar"] = ivars.first
        row["ivars"] = ivars
        unless consts.empty?
          first_name = consts.keys.first
          row["constant"] = first_name
          row["constant_value"] = consts[first_name][:value]
          row["constant_origin"] = consts[first_name][:origin]
        end
        row["constants"] = consts.transform_values { |v| v[:value] }
        row["expression"] = text
        lines << build_env_table("siteIvars", ivar_map, ivar_params)
        target_const_map = consts.select { |_, info| info[:target_bucket] }.transform_values { |info| "(#{info[:value]} : Int)" }
        lexical_const_map = consts.reject { |_, info| info[:target_bucket] }.transform_values { |info| "(#{info[:value]} : Int)" }
        lines << build_env_table("siteConstants", target_const_map, [])
        lines << build_env_table("siteLexical", lexical_const_map, [])
        inst_sig = ivar_params.empty? ? "" : " (#{ivar_params.join(' ')} : Int)"
        inst_ivars = ivar_params.empty? ? "siteIvars" : "siteIvars #{ivar_params.join(' ')}"
        lines << "def siteInstance#{inst_sig} : InstanceState :=\n  { ivars := #{inst_ivars}, constants := siteConstants }"
        lines << "def observedExpr : Expr := #{expr_term(expr)}"
        proof_theorem_params = ivar_params.map { |p| "(#{p} : Int)" }.join(" ")
        prefix = proof_theorem_params.empty? ? "" : " #{proof_theorem_params}"
        rhs = eval_term(expr, var_names, const_values)
        simp_names = %w[evalInstanceString evalWith observedExpr siteInstance siteIvars siteConstants siteLexical resolveConst]
        call_term = "evalInstanceString (siteInstance#{ivar_params.empty? ? '' : ' ' + ivar_params.join(' ')}) (fun _ => none) siteLexical observedExpr"
        lines << <<~LEAN.chomp
          theorem siteSemantics#{prefix} :
              #{call_term} = some (#{rhs}) := by
            simp [#{simp_names.join(', ')}]
        LEAN
      elsif mode == :block
        row["scope"] = "instance_eval_block"
        row["mode"] = "block"
        row["receiver_ivar"] = ivars.first
        row["ivars"] = ivars
        row["outer_locals"] = locals
        row["captured_locals"] = locals
        row["expression"] = text
        lines << build_env_table("siteIvars", ivar_map, ivar_params)
        lines << build_env_table("siteOuter", local_map, local_params)
        lexical_const_map = consts.transform_values { |info| "(#{info[:value]} : Int)" }
        lines << build_env_table("siteLexical", lexical_const_map, [])
        inst_sig = ivar_params.empty? ? "" : " (#{ivar_params.join(' ')} : Int)"
        inst_ivars = ivar_params.empty? ? "siteIvars" : "siteIvars #{ivar_params.join(' ')}"
        lines << "def siteInstance#{inst_sig} : InstanceState :=\n  { ivars := #{inst_ivars}, constants := (fun _ => none) }"
        lines << "def observedExpr : Expr := #{expr_term(expr)}"
        outer_sig = local_params.empty? ? "" : " (#{local_params.join(' ')} : Int)"
        outer_expr = local_params.empty? ? "siteOuter" : "siteOuter #{local_params.join(' ')}"
        all_params = ivar_params + local_params
        proof_params = all_params.map { |p| "(#{p} : Int)" }.join(" ")
        prefix = proof_params.empty? ? "" : " #{proof_params}"
        rhs = eval_term(expr, var_names, const_values)
        simp_names = %w[evalInstanceBlock evalWith observedExpr siteInstance siteIvars siteOuter siteLexical]
        call_term = "evalInstanceBlock (siteInstance#{ivar_params.empty? ? '' : ' ' + ivar_params.join(' ')}) (#{outer_expr}) siteLexical observedExpr"
        lines << <<~LEAN.chomp
          theorem siteSemantics#{prefix} :
              #{call_term} = some (#{rhs}) := by
            simp [#{simp_names.join(', ')}]
        LEAN
      else
        row["scope"] = "binding_eval"
        row["mode"] = "binding"
        row["captured_locals"] = locals
        row["expression"] = text
        lines << build_env_table("siteCaptured", local_map, local_params)
        lines << "def observedExpr : Expr := #{expr_term(expr)}"
        proof_params = local_params.map { |p| "(#{p} : Int)" }.join(" ")
        prefix = proof_params.empty? ? "" : " #{proof_params}"
        rhs = eval_term(expr, var_names, const_values)
        captured_expr = local_params.empty? ? "siteCaptured" : "siteCaptured #{local_params.join(' ')}"
        lines << <<~LEAN.chomp
          theorem siteSemantics#{prefix} :
              evalBindingExpr (#{captured_expr}) observedExpr = some (#{rhs}) := by
            simp [evalBindingExpr, evalWith, observedExpr, siteCaptured]
        LEAN
      end

      ivar_known = {}
      ivars.each do |name|
        value = known_ivar(site, name)
        ivar_known[name] = value unless value.nil?
      end
      local_known = {}
      locals.each do |name|
        value = known_local(site, name)
        local_known[name] = value unless value.nil?
      end
      if ivar_known.size == ivars.size && local_known.size == locals.size && const_values.size == consts.size
        computed = eval_known(expr, ivar_known, local_known, const_values)
        row["resolved_value"] = computed unless computed.nil?
      end

      body = lines.join("\n")
      <<~LEAN
        #{MODEL}
        open GenEvalInstanceHier
        set_option maxRecDepth 8192
        #{body}
      LEAN
    end

    def parse_binding_code(text, site)
      shape!(String === text && text.valid_encoding? && text.bytesize <= 4096, :invalid_string_argument)
      names = site[:locals].keys
      sig = names.empty? ? "def __w88_binding_parse()" : "def __w88_binding_parse(#{names.join(', ')})"
      parsed = Prism.parse("#{sig}\n#{text}\nend\n")
      shape!(parsed.success?, :string_syntax_error)
      stmts = parsed.value.statements
      shape!(Prism::StatementsNode === stmts && stmts.body.one?, :string_syntax_error)
      defn = stmts.body.first
      shape!(Prism::DefNode === defn, :string_syntax_error)
      single_statement(defn.body)
    end

    def build_binding_certificate(site, row)
      call = site[:node]
      args = call_args(call)
      shape!(args && args.one?, :unsupported_eval_arguments)
      arg = args.first
      fail_unknown(:dynamic_string_argument) unless Prism::StringNode === arg
      text = arg.unescaped
      expr_node = parse_binding_code(text, site)
      expr = parse_expression(expr_node, :binding, site)
      row["eval_method"] = "eval"
      build_expr_certificate(site, row, :binding, expr, text)
    end

    def find_opaque_message!(node)
      return unless node
      if Prism::CallNode === node && OPAQUE_METHODS.include?(node.name)
        fail_unknown(:opaque_exception_message)
      end
      node.compact_child_nodes.each { |child| find_opaque_message!(child) }
    end

    def exception_subclass?(sub, sup)
      return true if sub == sup
      case sup
      when "Exception" then true
      when "StandardError" then sub != "Exception"
      when "NameError" then sub == "NoMethodError"
      when "IndexError" then sub == "KeyError"
      else false
      end
    end

    def simulate_dispatch(clauses, ex_name)
      hit = clauses.find { |clause| exception_subclass?(ex_name, clause[:class_name]) }
      hit && hit[:value]
    end

    def rescue_clause_value(clause)
      find_opaque_message!(clause.statements)
      stmts = clause.statements
      shape!(Prism::StatementsNode === stmts && stmts.body.one?, :unsupported_rescue_body)
      expr = unwrap_parens(stmts.body.first)
      shape!(Prism::IntegerNode === expr && expr.value.bit_length <= 1024, :unsupported_rescue_body)
      expr.value
    end

    def extract_rescue_clauses(begin_node)
      clauses = []
      clause = begin_node.rescue_clause
      while clause
        shape!(Prism::RescueNode === clause && clauses.size < 32, :unsupported_rescue_clause)
        exceptions = Array(clause.exceptions)
        names = if exceptions.empty?
                  ["StandardError"]
                else
                  shape!(exceptions.size == 1, :unsupported_rescue_exceptions)
                  ref = const_ref(exceptions.first)
                  shape!(ref && EXCEPTION_CLASSES.key?(ref), :unsupported_exception_class)
                  [ref]
                end
        value = rescue_clause_value(clause)
        clauses << {class_name: names.first, lean_class: EXCEPTION_CLASSES.fetch(names.first),
                    value: value, line: clause.location.start_line}
        clause = clause.subsequent
      end
      clauses
    end

    def build_rescue_certificate(site, row)
      begin_node = site[:node]
      clauses = extract_rescue_clauses(begin_node)
      shape!(!clauses.empty?, :missing_rescue_clauses)
      verify_yarv_rescue!(begin_node.slice, clauses.map { |c| c[:class_name] })

      known_names = EXCEPTION_CLASSES.keys
      unreachable = clauses.each_index.select do |index|
        known_names.none? do |ex_name|
          earlier = clauses[0...index].any? { |clause| exception_subclass?(ex_name, clause[:class_name]) }
          !earlier && exception_subclass?(ex_name, clauses[index][:class_name])
        end
      end

      row["scope"] = site[:dead] ? "unexecuted_eval_rescue_hierarchy" : "rescue_hierarchy"
      row["unexecuted_branch"] = site[:dead]
      row["from_eval_string"] = site[:from_eval_string]
      row["clauses"] = clauses.map do |clause|
        {"class" => clause[:class_name], "value" => clause[:value], "line" => clause[:line]}
      end
      row["exception_classes"] = clauses.map { |clause| clause[:class_name] }
      row["shadowed_clauses"] = unreachable
      row["shadowed"] = !unreachable.empty?
      row["resolved_value"] = clauses.first[:value]

      handler_terms = clauses.map do |clause|
        "{ cls := .#{clause[:lean_class]}, result := (#{clause[:value]} : Int) }"
      end
      dispatch_terms = known_names.map do |name|
        lean_cls = EXCEPTION_CLASSES.fetch(name)
        result = simulate_dispatch(clauses, name)
        rhs = result.nil? ? "none" : "some (#{result} : Int)"
        "dispatch observedHandlers .#{lean_cls} = #{rhs}"
      end
      reachability_lines = unreachable.each_with_index.map do |index, k|
        terms = known_names.map do |name|
          lean_cls = EXCEPTION_CLASSES.fetch(name)
          "reachedClause observedHandlers #{index} .#{lean_cls} = false"
        end
        <<~LEAN
          theorem siteShadowedClause#{k} :
              #{terms.join(" ∧\n      ")} := by
            decide
        LEAN
      end.join("\n")

      <<~LEAN
        #{MODEL}
        open GenEvalInstanceHier
        set_option maxRecDepth 8192
        def observedHandlers : List Handler := [
          #{handler_terms.join(",\n  ")}
        ]
        theorem siteDispatchTable :
            #{dispatch_terms.join(" ∧\n    ")} := by
          decide
        #{reachability_lines}
      LEAN
    end
  end
end
