# frozen_string_literal: true
require_relative "gen_audit"

module RailsFormal
  # Certificates for an `eval` inside `begin ... rescue ... [else ...] [ensure ...] end`.
  # The outer catch table/instruction stream and every string candidate (including
  # the unexecuted branch) are compiled and checked separately against Prism.
  class GenEvalNestedException < GenSourceAudit
    MODEL = File.read(File.expand_path("../../Rails/GenEvalNestedException.lean", __dir__), encoding: "UTF-8").freeze
    OPS = {:+ => "add", :- => "sub", :* => "mul", :/ => "quot", :% => "rem"}.freeze
    REL = {:< => "lt", :<= => "le", :> => "gt", :>= => "ge", :== => "eq"}.freeze
    FAST = {opt_plus: :+, opt_minus: :-, opt_mult: :*, opt_div: :/, opt_mod: :%,
            opt_lt: :<, opt_le: :<=, opt_gt: :>, opt_ge: :>=, opt_eq: :==}.freeze
    MATCHING = %i[ZeroDivisionError StandardError Exception].freeze
    OTHER = %i[ArgumentError TypeError RuntimeError NameError NoMethodError
               IOError RangeError KeyError IndexError FrozenError].freeze

    def self.audit(source, path, dir, compiled: nil)
      scan = new
      scan.scan(source, path, compiled: compiled)
      scan.results(dir)
    end

    def visit_def_node(node)
      if @depth.zero? && Prism::StatementsNode === node.body
        loc = node.location
        seq = @methods[[loc.start_line, loc.start_column, loc.end_line, loc.end_column]]
        node.body.body.each do |stmt|
          next unless Prism::BeginNode === stmt
          stmts = stmt.statements
          next unless Prism::StatementsNode === stmts && stmts.body.one?
          call = stmts.body.first
          next unless Prism::CallNode === call && call.name == :eval
          (@sites ||= []) << [node, call, seq, stmt]
        end
      end
      super
    end

    def results(dir)
      unit = units.first
      return [{"status" => "unknown", "reason" => "source not compiled"}] unless unit && unit["status"] == "compiled"
      sites = Array(@sites).to_h { |tuple| [tuple[1].node_id, tuple] }
      unit.fetch("dynamic").select { |site| site["kind"] == "eval" }.each_with_index.map do |site, i|
        triple = sites[site["node_id"]]
        unless triple
          next {"line" => site["line"], "status" => "unknown", "reason" => "unsupported eval context",
                "whole_program" => "unknown", "unexecuted_branch_reachability" => "unknown",
                "arbitrary_eval_soundness" => "unknown"}
        end
        node, call, seq, begin_node = triple
        meta = metadata(begin_node)
        row = {"method" => node.name.to_s, "line" => call.location.start_line,
               "has_else" => meta[:has_else], "has_ensure" => meta[:has_ensure],
               "rescue_count" => meta[:rescue_count], "scope" => scope_for(meta),
               "status" => "unknown", "certificate" => nil,
               "whole_program" => "unknown", "unexecuted_branch_reachability" => "unknown",
               "arbitrary_eval_soundness" => "unknown"}
        proof = catch(:unsupported) { certificate(node, call, seq, begin_node) }
        if String === proof
          verified = GenAudit.verify(dir, "eval_nested_#{i}.lean", proof)
          row["file"] = verified["file"]
          row["certificate"] = verified["file"]
          row["sha256"] = verified["sha256"]
          row["status"] = verified["status"]
          row["diagnostic"] = verified["diagnostic"] if verified["diagnostic"]
          row["assumption"] = "standard Ruby exception constants and integer arithmetic" if verified["status"] == "proved"
        else
          row["reason"] = proof.to_s if proof
        end
        row
      end
    end

    private

    def fail_unknown(reason = :unsupported_shape)
      throw :unsupported, reason
    end

    def shape!(ok, reason = :unsupported_shape)
      fail_unknown(reason) unless ok
    end

    def only(body)
      shape!(Prism::StatementsNode === body && body.body.one?)
      body.body.first
    end

    def unwrap_parens(node)
      while Prism::ParenthesesNode === node
        node = only(node.body)
      end
      node
    end

    def argument(call)
      shape!(Prism::CallNode === call && !call.receiver && !call.block && !call.safe_navigation?)
      args = call.arguments&.arguments
      shape!(args && args.one?)
      args.first
    end

    def bytes(value)
      shape!(String === value && value.bytesize <= 8192)
      value.bytes.inspect
    end

    def string_value(node)
      shape!(Prism::StringNode === node)
      value = node.unescaped
      shape!(String === value && value.valid_encoding? && value.bytesize <= 4096)
      value
    end

    def metadata(begin_node)
      count = 0
      clause = begin_node.rescue_clause
      while clause
        count += 1
        clause = clause.subsequent
      end
      {has_else: !begin_node.else_clause.nil?, has_ensure: !begin_node.ensure_clause.nil?,
       rescue_count: count}
    end

    def scope_for(meta)
      if meta[:has_else] && meta[:has_ensure]
        "nested_eval_with_else_and_ensure"
      elsif meta[:has_else]
        "nested_eval_with_else"
      elsif meta[:has_ensure]
        "nested_eval_with_ensure"
      elsif meta[:rescue_count].positive?
        "nested_eval_with_rescue"
      else
        "nested_eval_argument_or_zero_division"
      end
    end

    def expr(node, depth = 0)
      shape!(depth < 64 && (@budget -= 1) >= 0)
      case node
      when Prism::ParenthesesNode
        expr(only(node.body), depth + 1)
      when Prism::IntegerNode
        shape!(node.value.bit_length <= 1024)
        "(.lit (#{node.value} : Int))"
      when Prism::LocalVariableReadNode
        index = @args.index(node.name)
        shape!(node.depth.zero? && index)
        "(.var #{index})"
      when Prism::CallNode
        shape!(OPS.key?(node.name) && !node.block && !node.safe_navigation? && node.receiver)
        args = node.arguments&.arguments
        shape!(args && args.one?)
        "(.bin .#{OPS[node.name]} #{expr(node.receiver, depth + 1)} #{expr(args.first, depth + 1)})"
      else
        fail_unknown(:unsupported_expression)
      end
    end

    def int_literal(node)
      node = unwrap_parens(node)
      shape!(Prism::IntegerNode === node && node.value.bit_length <= 1024)
      node.value
    end

    def parse_argument(node)
      node = unwrap_parens(node)
      if Prism::StringNode === node
        text = string_value(node)
        return {kind: :lit, bytes: bytes(text), text: text}
      end
      shape!(Prism::IfNode === node && Prism::ElseNode === node.subsequent)
      cmp = unwrap_parens(node.predicate)
      shape!(Prism::CallNode === cmp && !cmp.block && !cmp.safe_navigation? && REL.key?(cmp.name))
      cmp_args = cmp.arguments&.arguments
      shape!(cmp.receiver && cmp_args && cmp_args.one?)
      lhs = expr(cmp.receiver)
      rhs = expr(cmp_args.first)
      yes = only(node.statements)
      no = only(node.subsequent.statements)
      yes_text = string_value(yes)
      no_text = string_value(no)
      {kind: :cond, lhs: lhs, rhs: rhs, rel: REL[cmp.name],
       yes_text: yes_text, no_text: no_text,
       bytes: [bytes(yes_text), bytes(no_text)]}
    end

    def parse_handlers(begin_node)
      handlers = []
      clause = begin_node.rescue_clause
      has_rescue = !clause.nil?
      while clause
        shape!(Prism::RescueNode === clause && !clause.reference && handlers.size < 16,
               :unsupported_rescue_clause)
        handlers << handler_arm(clause)
        clause = clause.subsequent
      end
      shape!(!handlers.empty?, :missing_rescue_clause) if has_rescue
      [handlers, has_rescue]
    end

    def handler_arm(clause)
      value = int_literal(only(clause.statements))
      classes = Array(clause.exceptions)
      shape!(classes.size <= 16, :too_many_rescue_classes)
      if classes.empty?
        return {matchers: [[:putobject, StandardError]], hit: true, value: value, names: [:StandardError]}
      end
      hit = false
      matchers = []
      names = []
      classes.each do |klass|
        shape!(Prism::ConstantReadNode === klass ||
               (Prism::ConstantPathNode === klass && !klass.parent), :unsupported_exception_class)
        name = klass.name
        shape!(MATCHING.include?(name) || OTHER.include?(name), :unsupported_exception_class)
        hit ||= MATCHING.include?(name)
        path = Prism::ConstantReadNode === klass ? [name] : [:"", name]
        matchers << [:opt_getconstant_path, path]
        names << name
      end
      {matchers: matchers, hit: hit, value: value, names: names}
    end

    def parse_else(begin_node, has_rescue)
      clause = begin_node.else_clause
      return nil unless clause
      shape!(has_rescue, :else_without_rescue)
      expr(only(clause.statements))
    end

    def parse_ensure(begin_node)
      clause = begin_node.ensure_clause
      return nil unless clause
      expr(only(clause.statements))
    end

    def parse_candidate_source(text)
      shape!(String === text && text.valid_encoding? && text.bytesize <= 4096, :invalid_candidate_string)
      wrapper = "def __candidate(#{@args.join(', ')})\n#{text}\nend\n"
      parsed = Prism.parse(wrapper)
      shape!(parsed.success?, :candidate_syntax_error)
      stmts = parsed.value.statements
      shape!(Prism::StatementsNode === stmts && stmts.body.one?, :candidate_syntax_error)
      defn = stmts.body.first
      shape!(Prism::DefNode === defn && defn.parameters, :candidate_syntax_error)
      params = defn.parameters
      shape!(params.child_nodes.compact == params.requireds &&
             params.requireds.all?(Prism::RequiredParameterNode) &&
             params.requireds.map(&:name) == @args, :candidate_scope_mismatch)
      body = defn.body
      shape!(Prism::StatementsNode === body && body.body.one?, :candidate_shape)
      expr(body.body.first)
    end

    def linear_ops(seq13)
      ops = []
      seq13.each do |item|
        case item
        when Integer then next
        when Symbol
          next if item.to_s.start_with?("RUBY_EVENT_")
          fail_unknown(:unexpected_control_flow)
        when Array then ops << item
        else fail_unknown(:unexpected_instruction)
        end
      end
      ops
    end

    def compile_candidate_ins(text)
      wrapper = "proc { |#{@args.join(', ')}|\n#{text}\n}"
      compiled = RubyVM::InstructionSequence.compile(wrapper)
      blocks = []
      GenSourceAudit.sequences(compiled.to_a) { |seq| blocks << seq if seq[9] == :block }
      shape!(blocks.size == 1, :candidate_block_count)
      block = blocks.first
      shape!(block[10] == @args && block[11] == {lead_num: @args.size} &&
             Array(block[12]).empty? && block[9] == :block, :candidate_scope_mismatch)
      ops = linear_ops(block[13])
      shape!(!ops.empty? && ops.last == [:leave], :candidate_leave)
      ins_list(arithmetic_ops(ops[0...-1]))
    rescue SyntaxError, ArgumentError, EncodingError
      fail_unknown(:candidate_compile_error)
    end

    def send_mid(ins, flag)
      return nil unless Array === ins && ins.size >= 2
      op, info = ins
      return nil unless Hash === info
      return nil unless info == {mid: info[:mid], flag: flag, orig_argc: 1}
      generic = (op == :send && ins == [:send, info, nil]) ||
                (op == :opt_send_without_block && ins.size == 2)
      return info[:mid] if generic
      return info[:mid] if ins.size == 2 && FAST.key?(op) && FAST[op] == info[:mid]
      nil
    end

    def send_name(ins, flag)
      mid = send_mid(ins, flag)
      shape!(mid, :unsupported_send)
      mid
    end

    def arithmetic_ops(ops)
      ops.map do |ins|
        shape!(Array === ins && ins.size >= 1, :unsupported_arithmetic)
        op, value = ins
        case op
        when :getlocal_WC_0
          shape!(ins.size == 2 && Integer === value && value.between?(3, @args.size + 2), :unsupported_local)
          ".load #{@args.size + 2 - value}"
        when :putobject_INT2FIX_0_
          shape!(ins == [:putobject_INT2FIX_0_])
          ".push 0"
        when :putobject_INT2FIX_1_
          shape!(ins == [:putobject_INT2FIX_1_])
          ".push 1"
        when :putobject
          shape!(ins.size == 2 && Integer === value && value.bit_length <= 1024)
          ".push (#{value} : Int)"
        else
          name = OPS[send_name(ins, 16)]
          shape!(name, :unsupported_operator)
          ".calc .#{name}"
        end
      end
    end

    def instructions(body)
      ops = []
      labels = {}
      body.each do |item|
        case item
        when Integer then next
        when Symbol
          next if item.to_s.start_with?("RUBY_EVENT_")
          shape!(item.to_s.start_with?("label_") && !labels.key?(item), :unsupported_instruction)
          labels[item] = ops.length
        when Array then ops << item
        else fail_unknown(:unsupported_instruction)
        end
      end
      [ops, labels]
    end

    def literal_bytes(ins)
      shape!(Array === ins && ins.size == 2 &&
             [:putstring, :putchilledstring, :putobject].include?(ins[0]), :unsupported_literal)
      bytes(ins[1])
    end

    def literal_int(ins)
      shape!(Array === ins && ins.size >= 1, :unsupported_integer_literal)
      op, value = ins
      case op
      when :putobject_INT2FIX_0_
        shape!(ins.one?)
        0
      when :putobject_INT2FIX_1_
        shape!(ins.one?)
        1
      when :putobject
        shape!(ins.size == 2 && Integer === value && value.bit_length <= 1024)
        value
      else
        fail_unknown(:unsupported_integer_literal)
      end
    end

    def matcher_hit(ins)
      op, value = ins
      case op
      when :putobject
        shape!(value == StandardError, :unsupported_rescue_matcher)
        true
      when :opt_getconstant_path
        shape!(Array === value && value.size.between?(1, 2), :unsupported_rescue_matcher)
        name = value.last
        return true if MATCHING.include?(name)
        return false if OTHER.include?(name)
        fail_unknown(:unsupported_exception_class)
      else
        fail_unknown(:unsupported_rescue_matcher)
      end
    end

    def decode_rescue(child, handlers)
      shape!(Array === child && child[9..12] == [:rescue, [:$!], {}, []], :unsupported_rescue_iseq)
      body, targets = instructions(child[13])
      pc = 0
      observed = []
      handlers.each do |handler|
        matchers = handler[:matchers]
        literal = pc + 4 * matchers.length
        hit = false
        matchers.each_with_index do |matcher, i|
          shape!(body[pc] == [:getlocal_WC_0, 3] &&
                 body[pc + 1] == matcher &&
                 body[pc + 2] == [:checkmatch, 3], :rescue_matcher_bytecode)
          jump = body[pc + 3]
          last = i == matchers.length - 1
          shape!(Array === jump && jump.size == 2 &&
                 jump.first == (last ? :branchunless : :branchif), :rescue_branch)
          shape!(targets[jump.last] == (last ? literal + 2 : literal), :rescue_target)
          hit ||= matcher_hit(body[pc + 1])
          pc += 4
        end
        shape!(pc == literal, :rescue_layout)
        observed << [hit, literal_int(body[literal])]
        shape!(body[literal + 1] == [:leave], :rescue_leave)
        pc = literal + 2
      end
      shape!(body[pc..] == [[:getlocal_WC_0, 3], [:throw, 0]], :rescue_throw)
      observed
    end

    def ins_list(terms)
      "[" + terms.join(",") + "]"
    end

    def handlers_term(rows)
      "[" + rows.map { |hit, value| "(#{hit}, (#{value} : Int))" }.join(",") + "]"
    end

    def decode_outer(seq, arg_src, handlers, has_rescue, else_src, ensure_src)
      ops, labels = instructions(seq[13])
      table = Array(seq[12]).dup
      n = ops.size
      shape!(n >= 3 && ops.first == [:putself] && ops.last == [:leave], :outer_shape)

      start = 1
      if arg_src[:kind] == :lit
        shape!(literal_bytes(ops[start]) == arg_src[:bytes], :outer_literal)
        eval_idx = start + 1
        cond_ins = nil
        cond_rel = nil
      else
        pc = start
        cond_raw = []
        cond_rel = nil
        while pc < n && pc < 512
          mid = send_mid(ops[pc], 16)
          if mid && REL.key?(mid)
            cond_rel = REL[mid]
            break
          end
          cond_raw << ops[pc]
          pc += 1
        end
        shape!(cond_rel && cond_rel == arg_src[:rel], :outer_condition)
        shape!(pc + 4 <= n, :outer_branch)
        branch = ops[pc + 1]
        shape!(Array === branch && branch.size == 2 && branch.first == :branchunless, :outer_branch)
        shape!(literal_bytes(ops[pc + 2]) == arg_src[:bytes][0], :outer_yes_literal)
        jump = ops[pc + 3]
        shape!(Array === jump && jump.size == 2 && jump.first == :jump, :outer_jump)
        q = pc + 4
        if has_rescue
          shape!(q < n && ops[q] == [:pop], :outer_dead_pop)
          q += 1
        end
        shape!(literal_bytes(ops[q]) == arg_src[:bytes][1], :outer_no_literal)
        join = q + 1
        shape!(labels[branch[1]] == q && labels[jump[1]] == join, :outer_branch_labels)
        eval_idx = join
        cond_ins = arithmetic_ops(cond_raw)
        shape!(!cond_ins.empty?, :outer_condition)
      end
      shape!(eval_idx < n && send_name(ops[eval_idx], 20) == :eval, :outer_eval_call)
      eval_sites = ops.each_index.select { |i| send_mid(ops[i], 20) == :eval }
      shape!(eval_sites == [eval_idx], :outer_eval_count)

      ensure_entry = nil
      if ensure_src
        shape!(!table.empty?, :missing_ensure_entry)
        ensure_entry = table.pop
        shape!(Array === ensure_entry && ensure_entry.size == 6 && ensure_entry[0] == :ensure, :ensure_entry)
      end
      if has_rescue
        shape!(table.size == 2 && table[0].first == :rescue && table[1].first == :retry, :rescue_table)
        rescue_entry, retry_entry = table
      else
        shape!(table.empty?, :unexpected_catch_table)
        rescue_entry = nil
        retry_entry = nil
      end
      if has_rescue || ensure_entry
        start_lbl = has_rescue ? rescue_entry[2] : ensure_entry[2]
        shape!(labels[start_lbl] == 0, :outer_start_label)
      end

      after_eval = eval_idx + 1
      else_ins = nil
      if has_rescue
        shape!(rescue_entry.size == 6 && rescue_entry[0] == :rescue && rescue_entry[5] == 0, :rescue_entry)
        stop_lbl = rescue_entry[3]
        resume_lbl = rescue_entry[4]
        shape!(retry_entry == [:retry, nil, stop_lbl, resume_lbl, rescue_entry[2], 0], :retry_entry)
        shape!(labels[stop_lbl] == after_eval, :rescue_stop_label)
        if else_src
          shape!(ops[after_eval] == [:pop], :else_pop)
          q = after_eval + 1
          else_raw = []
          while q < n && ops[q] != [:nop]
            else_raw << ops[q]
            q += 1
          end
          shape!(q < n && ops[q] == [:nop] && !else_raw.empty?, :else_layout)
          shape!(labels[resume_lbl] == q + 1, :rescue_resume_label)
          else_ins = arithmetic_ops(else_raw)
          tail_pos = q + 1
        else
          shape!(ops[after_eval] == [:nop], :rescue_nop)
          shape!(labels[resume_lbl] == after_eval + 1, :rescue_resume_label)
          tail_pos = after_eval + 1
        end
      else
        shape!(else_src.nil?, :else_without_rescue)
        if ensure_entry
          shape!(labels[ensure_entry[3]] == after_eval, :ensure_stop_label)
        end
        tail_pos = after_eval
      end

      ensure_ins = nil
      if ensure_entry
        shape!(ensure_entry.size == 6 && ensure_entry[5] == 1, :ensure_entry)
        shape!(labels[ensure_entry[2]] == 0 && labels[ensure_entry[3]] == tail_pos, :ensure_labels)
        q = tail_pos
        ensure_raw = []
        while q < n && ops[q] != [:pop]
          ensure_raw << ops[q]
          q += 1
        end
        shape!(q < n && ops[q] == [:pop] && !ensure_raw.empty?, :ensure_layout)
        leave_idx = q + 1
        shape!(labels[ensure_entry[4]] == leave_idx && leave_idx == n - 1 &&
               ops[leave_idx] == [:leave], :ensure_resume_label)
        child = ensure_entry[1]
        shape!(Array === child && child[9..12] == [:ensure, [:$!], {}, []], :ensure_iseq)
        unwind, targets = instructions(child[13])
        shape!(targets.empty? && unwind.last(2) == [[:getlocal_WC_0, 3], [:throw, 0]], :ensure_unwind)
        normal = ops[tail_pos..q]
        outer = normal.map { |ins| ins.first == :getlocal_WC_0 ? [:getlocal_WC_1, ins[1]] : ins }
        shape!(unwind[0...-2] == outer, :ensure_unwind_match)
        ensure_ins = arithmetic_ops(ensure_raw)
      else
        shape!(tail_pos == n - 1 && ops[tail_pos] == [:leave], :outer_tail)
      end

      observed_rescue = has_rescue ? decode_rescue(rescue_entry[1], handlers) : []
      shape!(handlers.empty?, :unexpected_handlers) unless has_rescue

      {cond_ins: cond_ins, cond_rel: cond_rel, else_ins: else_ins,
       ensure_ins: ensure_ins, rescue_obs: observed_rescue}
    end

    def certificate(node, call, seq, begin_node)
      shape!(seq && seq[9] == :method && seq[5] == node.name.to_s && !node.receiver, :method_iseq)
      shape!(Prism::StatementsNode === node.body && node.body.body.one?, :method_body)
      shape!(node.body.body.first.equal?(begin_node) && begin_node.begin_keyword_loc, :outer_begin)
      shape!(only(begin_node.statements).equal?(call) && !call.receiver && !call.block &&
             !call.safe_navigation?, :eval_call)
      params = node.parameters
      shape!(params && params.child_nodes.compact == params.requireds &&
             params.requireds.all?(Prism::RequiredParameterNode), :parameters)
      @args = params.requireds.map(&:name)
      shape!(@args.size.between?(1, 32) && @args.uniq == @args &&
             seq[10] == @args && seq[11] == {lead_num: @args.size}, :argument_scope)
      arg_node = argument(call)
      @budget = 2048
      arg_src = parse_argument(arg_node)
      handlers, has_rescue = parse_handlers(begin_node)
      else_src = parse_else(begin_node, has_rescue)
      ensure_src = parse_ensure(begin_node)

      if arg_src[:kind] == :cond
        true_expr = parse_candidate_source(arg_src[:yes_text])
        false_expr = parse_candidate_source(arg_src[:no_text])
        obs_true = compile_candidate_ins(arg_src[:yes_text])
        obs_false = compile_candidate_ins(arg_src[:no_text])
        candidate_part = <<~LEAN
          def candidateTrueExpr : Expr := #{true_expr}
          def observedCandidateTrue : List Ins := #{obs_true}
          theorem candidateTrueTranslation : observedCandidateTrue = emit candidateTrueExpr := by rfl
          def candidateFalseExpr : Expr := #{false_expr}
          def observedCandidateFalse : List Ins := #{obs_false}
          theorem candidateFalseTranslation : observedCandidateFalse = emit candidateFalseExpr := by rfl
        LEAN
      else
        true_expr = parse_candidate_source(arg_src[:text])
        obs_true = compile_candidate_ins(arg_src[:text])
        candidate_part = <<~LEAN
          def candidateTrueExpr : Expr := #{true_expr}
          def observedCandidate : List Ins := #{obs_true}
          theorem candidateTranslation : observedCandidate = emit candidateTrueExpr := by rfl
          def candidateFalseExpr : Expr := candidateTrueExpr
        LEAN
      end

      decoded = decode_outer(seq, arg_src, handlers, has_rescue, else_src, ensure_src)
      expected_rescue = handlers.map { |h| [h[:hit], h[:value]] }
      cond_part = if arg_src[:kind] == :cond
                    <<~LEAN
                      def observedCondCode : List Ins := #{ins_list(decoded[:cond_ins])}
                      theorem conditionCodeTranslation :
                          observedCondCode = (emit (#{arg_src[:lhs]}) ++ emit (#{arg_src[:rhs]})) := by rfl
                      def observedRel : Rel := .#{decoded[:cond_rel]}
                      def expectedRel : Rel := .#{arg_src[:rel]}
                      theorem relationTranslation : observedRel = expectedRel := by rfl
                    LEAN
                  else
                    ""
                  end
      else_term = else_src ? "(some #{else_src})" : "none"
      else_obs = else_src ? "some #{ins_list(decoded[:else_ins])}" : "none"
      ensure_term = ensure_src ? "(some #{ensure_src})" : "none"
      ensure_obs = ensure_src ? "some #{ins_list(decoded[:ensure_ins])}" : "none"
      <<~LEAN
        #{MODEL}
        open GenEvalNestedException
        set_option maxRecDepth 8192
        #{candidate_part}
        #{cond_part}
        def observedRescue : Handlers := #{handlers_term(decoded[:rescue_obs])}
        def rescueHandlers : Handlers := #{handlers_term(expected_rescue)}
        theorem rescueTranslation : observedRescue = rescueHandlers := by rfl
        def elseExpr? : Option Expr := #{else_term}
        def observedElseCodes : Option (List Ins) := #{else_obs}
        theorem elseTranslation : observedElseCodes = elseExpr?.map emit := by rfl
        def ensureExpr? : Option Expr := #{ensure_term}
        def observedEnsureCodes : Option (List Ins) := #{ensure_obs}
        theorem ensureTranslation : observedEnsureCodes = ensureExpr?.map emit := by rfl
        theorem fullCorrespondence (env : Env) (cond : Bool) :
            execOuter env cond candidateTrueExpr candidateFalseExpr rescueHandlers elseExpr? ensureExpr? =
              evalOuter env cond candidateTrueExpr candidateFalseExpr rescueHandlers elseExpr? ensureExpr? := by
          exact selected_candidate_nested_correspondence env cond candidateTrueExpr candidateFalseExpr
            rescueHandlers elseExpr? ensureExpr?
      LEAN
    end
  end
end
