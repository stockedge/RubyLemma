# frozen_string_literal: true
require_relative "gen_audit"

module RailsFormal
  # Certificates for `eval(begin ... rescue ... [else ...] [ensure ...] end)`.
  # Prism supplies the source-level shape; the YARV catch table and instruction
  # stream are decoded independently so the generated Lean theorem checks both.
  class GenEvalElseEnsure < GenSourceAudit
    MODEL = File.read(File.expand_path("../../Rails/GenEvalElseEnsure.lean", __dir__), encoding: "UTF-8").freeze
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
        node.body.body.each do |call|
          next unless Prism::CallNode === call && call.name == :eval
          (@sites ||= []) << [node, call, seq]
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
        next {"line" => site["line"], "status" => "unknown", "reason" => "unsupported eval context"} unless triple
        node, call, seq = triple
        meta = metadata(call)
        row = {"method" => node.name.to_s, "line" => call.location.start_line,
               "has_else" => meta[:has_else], "has_ensure" => meta[:has_ensure],
               "rescue_count" => meta[:rescue_count],
               "scope" => scope_for(meta), "status" => "unknown", "certificate" => nil}
        proof = catch(:unsupported) { certificate(node, call, seq) }
        if proof
          verified = GenAudit.verify(dir, "eval_else_ensure_#{i}.lean", proof)
          row["file"] = verified["file"]
          row["certificate"] = verified["file"]
          row["sha256"] = verified["sha256"]
          row["status"] = verified["status"]
          row["diagnostic"] = verified["diagnostic"] if verified["diagnostic"]
          row["assumption"] = "standard Ruby exception constants and class matching" if verified["status"] == "proved"
        end
        row
      end
    end

    private

    def ensure_shape(ok)
      throw :unsupported, nil unless ok
    end

    def only(body)
      ensure_shape(Prism::StatementsNode === body && body.body.one?)
      body.body.first
    end

    def argument(call)
      ensure_shape(Prism::CallNode === call && !call.block && !call.safe_navigation? &&
                   call.arguments&.arguments&.one?)
      call.arguments.arguments.first
    end

    def bytes(value)
      ensure_shape(String === value && value.bytesize <= 8192)
      value.bytes.inspect
    end

    def unwrap_parens(node)
      while Prism::ParenthesesNode === node
        node = only(node.body)
      end
      node
    end

    def begin_argument(call)
      return nil unless Prism::CallNode === call && !call.block && !call.safe_navigation?
      args = call.arguments&.arguments
      return nil unless args && args.one?
      node = args.first
      while Prism::ParenthesesNode === node
        break unless Prism::StatementsNode === node.body && node.body.body.one?
        node = node.body.body.first
      end
      Prism::BeginNode === node ? node : nil
    rescue StandardError
      nil
    end

    def metadata(call)
      node = begin_argument(call)
      return {has_else: false, has_ensure: false, rescue_count: 0} unless node
      count = 0
      clause = node.rescue_clause
      while clause
        count += 1
        clause = clause.subsequent
      end
      {has_else: !node.else_clause.nil?, has_ensure: !node.ensure_clause.nil?,
       rescue_count: count}
    end

    def scope_for(meta)
      if meta[:has_else] && meta[:has_ensure]
        "integer_eval_argument_with_else_and_ensure"
      elsif meta[:has_else]
        "integer_eval_argument_with_else"
      elsif meta[:has_ensure]
        "integer_eval_argument_with_ensure"
      elsif meta[:rescue_count].positive?
        "integer_eval_argument_with_rescue"
      else
        "integer_eval_argument_or_zero_division"
      end
    end

    def expr(node, depth = 0)
      ensure_shape(depth < 64 && (@budget -= 1) >= 0)
      case node
      when Prism::ParenthesesNode then expr(only(node.body), depth + 1)
      when Prism::IntegerNode
        ensure_shape(node.value.bit_length <= 1024)
        "(.val (#{node.value} : Int))"
      when Prism::LocalVariableReadNode
        index = @args.index(node.name)
        ensure_shape(node.depth.zero? && index)
        "(.val _v#{index})"
      when Prism::CallNode
        rhs = argument(node)
        ensure_shape(OPS.key?(node.name))
        "(.bin .#{OPS[node.name]} #{expr(node.receiver, depth + 1)} #{expr(rhs, depth + 1)})"
      else throw :unsupported, nil
      end
    end

    def branch_source(node)
      node = unwrap_parens(node)
      if Prism::StringNode === node
        return {kind: :lit, bytes: bytes(node.unescaped)}
      end
      ensure_shape(Prism::IfNode === node && Prism::ElseNode === node.subsequent)
      cmp = node.predicate
      ensure_shape(Prism::CallNode === cmp && !cmp.block && !cmp.safe_navigation? &&
                   REL.key?(cmp.name))
      rhs = argument(cmp)
      diff = "(.bin .sub #{expr(cmp.receiver)} #{expr(rhs)})"
      yes, no = [node.statements, node.subsequent.statements].map do |statements|
        value = only(statements)
        ensure_shape(Prism::StringNode === value)
        bytes(value.unescaped)
      end
      {kind: :cond, expr: diff, rel: REL[cmp.name], yes: yes, no: no}
    end

    def handler_arm(classes, fallback)
      ensure_shape(Prism::StringNode === fallback && classes.size <= 16)
      value = bytes(fallback.unescaped)
      if classes.empty?
        return [[[:putobject, StandardError]], true, value, [:StandardError]]
      end
      hit = false
      matchers = []
      names = []
      classes.each do |klass|
        ensure_shape(Prism::ConstantReadNode === klass ||
                     (Prism::ConstantPathNode === klass && !klass.parent))
        name = klass.name
        ensure_shape(MATCHING.include?(name) || OTHER.include?(name))
        hit ||= MATCHING.include?(name)
        path = Prism::ConstantReadNode === klass ? [name] : [:"", name]
        matchers << [:opt_getconstant_path, path]
        names << name
      end
      [matchers, hit, value, names]
    end

    def certificate(node, call, seq)
      ensure_shape(seq && seq[9] == :method && seq[5] == node.name.to_s)
      ensure_shape(only(node.body).equal?(call) && !call.receiver && node.parameters)
      params = node.parameters
      ensure_shape(params.child_nodes.compact == params.requireds &&
                   params.requireds.all?(Prism::RequiredParameterNode))
      @args = params.requireds.map(&:name)
      ensure_shape(@args.size.between?(1, 32) && @args.uniq == @args &&
                   seq[10] == @args && seq[11] == {lead_num: @args.size})
      begin_node = begin_argument(call)
      ensure_shape(begin_node)
      @budget = 256
      body_src = branch_source(only(begin_node.statements))
      handlers = []
      clause = begin_node.rescue_clause
      while clause
        ensure_shape(Prism::RescueNode === clause && !clause.reference && handlers.size < 16)
        handlers << handler_arm(clause.exceptions, only(clause.statements))
        clause = clause.subsequent
      end
      has_rescue = !begin_node.rescue_clause.nil?
      ensure_shape(!handlers.empty?) if has_rescue
      else_src = if begin_node.else_clause
                   ensure_shape(has_rescue)
                   branch_source(only(begin_node.else_clause.statements))
                 end
      finalizer = begin_node.ensure_clause ? expr(only(begin_node.ensure_clause.statements)) : nil
      decoded = decode(seq[13], seq[12], handlers, has_rescue, body_src, else_src, finalizer)
      binders = @args.each_index.map { |i| "(_v#{i} : Int)" }.join(" ")
      argnames = @args.each_index.map { |i| "_v#{i}" }.join(" ")
      proof = <<~LEAN
        #{MODEL}
        open GenEvalElseEnsure
        set_option maxRecDepth 8192
        theorem translation #{binders} :
            (#{decoded[:obs_body]} : CompiledBranch) =
              compileBranch (#{decoded[:exp_body]} : BranchExpr) := by rfl
        theorem elseTranslation #{binders} :
            (#{decoded[:obs_else]} : Option CompiledBranch) =
              compileElse (#{decoded[:exp_else]} : Option BranchExpr) := by rfl
        theorem rescueTranslation #{binders} :
            (#{decoded[:obs_rescue]} : Handlers) =
              (#{decoded[:exp_rescue]} : Handlers) := by rfl
        theorem ensureTranslation #{binders} :
            (#{decoded[:obs_ensure]} : Option (List Ins)) =
              compileEnsure (#{decoded[:exp_ensure]} : Option Expr) := by rfl
        theorem fullCorrespondence #{binders} :
            execBlock
              { body := (#{decoded[:obs_body]} : CompiledBranch),
                rescueEntries := (#{decoded[:obs_rescue]} : Handlers),
                elseClause := (#{decoded[:obs_else]} : Option CompiledBranch),
                ensureCode := (#{decoded[:obs_ensure]} : Option (List Ins)) }
              = evalBlock (#{decoded[:exp_body]} : BranchExpr)
                  (#{decoded[:exp_rescue]} : Handlers)
                  (#{decoded[:exp_else]} : Option BranchExpr)
                  (#{decoded[:exp_ensure]} : Option Expr) := by
          rw [translation #{argnames}, elseTranslation #{argnames},
              rescueTranslation #{argnames}, ensureTranslation #{argnames}]
          exact correspondence (#{decoded[:exp_body]} : BranchExpr)
            (#{decoded[:exp_rescue]} : Handlers)
            (#{decoded[:exp_else]} : Option BranchExpr)
            (#{decoded[:exp_ensure]} : Option Expr)
      LEAN
      proof
    end

    def instructions(body)
      ops = []
      labels = {}
      body.each do |item|
        case item
        when Integer then next
        when Symbol
          next if item.to_s.start_with?("RUBY_EVENT_")
          ensure_shape(item.to_s.start_with?("label_") && !labels.key?(item))
          labels[item] = ops.length
        when Array then ops << item
        else throw :unsupported, nil
        end
      end
      [ops, labels]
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
      ensure_shape(mid)
      mid
    end

    def arithmetic(ops)
      ops.map do |ins|
        op, value = ins
        case op
        when :getlocal_WC_0
          ensure_shape(Array === ins && ins.size == 2 && Integer === value &&
                       value.between?(3, @args.size + 2))
          ".push _v#{@args.size + 2 - value}"
        when :putobject_INT2FIX_0_, :putobject_INT2FIX_1_
          ensure_shape(Array === ins && ins.one?)
          op == :putobject_INT2FIX_0_ ? ".push 0" : ".push 1"
        when :putobject
          ensure_shape(Array === ins && ins.size == 2 && Integer === value && value.bit_length <= 1024)
          ".push (#{value} : Int)"
        else
          name = OPS[send_name(ins, 16)]
          ensure_shape(name)
          ".calc .#{name}"
        end
      end
    end

    def literal_bytes(ins)
      ensure_shape(Array === ins && ins.size == 2 &&
                   [:putstring, :putchilledstring, :putobject].include?(ins[0]))
      bytes(ins[1])
    end

    def branch_term(src)
      if src[:kind] == :lit
        "(.lit #{src[:bytes]})"
      else
        "(.cond #{src[:expr]} .#{src[:rel]} #{src[:yes]} #{src[:no]})"
      end
    end

    def observed_branch_term(obs)
      if obs[:kind] == :lit
        "(CompiledBranch.literal #{obs[:bytes]})"
      else
        code = (obs[:code] + [".calc .sub"]).join(",")
        "(CompiledBranch.conditional ({ code := [#{code}], rel := .#{obs[:rel]}, " \
          "yes := #{obs[:yes]}, no := #{obs[:no]} } : Kernel))"
      end
    end

    def parse_branch(ops, labels, start, kind, dead_pop)
      if kind == :lit
        value = literal_bytes(ops[start])
        return {kind: :lit, bytes: value, end: start + 1}
      end
      pc = start
      code_ops = []
      rel = nil
      while pc < ops.length
        mid = send_mid(ops[pc], 16)
        if mid && REL.key?(mid)
          rel = REL[mid]
          break
        end
        code_ops << ops[pc]
        pc += 1
      end
      ensure_shape(rel)
      code = arithmetic(code_ops)
      branch = ops[pc + 1]
      ensure_shape(Array === branch && branch.size == 2 && branch.first == :branchunless)
      yes_b = literal_bytes(ops[pc + 2])
      jump = ops[pc + 3]
      ensure_shape(Array === jump && jump.size == 2 && jump.first == :jump)
      q = pc + 4
      if dead_pop
        ensure_shape(ops[q] == [:pop])
        q += 1
      end
      no_b = literal_bytes(ops[q])
      join = q + 1
      ensure_shape(labels[branch[1]] == q && labels[jump[1]] == join)
      {kind: :cond, code: code, rel: rel, yes: yes_b, no: no_b, end: join}
    end

    def matcher_hit(ins)
      op, value = ins
      case op
      when :putobject
        throw :unsupported, nil unless value == StandardError
        true
      when :opt_getconstant_path
        ensure_shape(Array === value && value.size.between?(1, 2))
        name = value.last
        return true if MATCHING.include?(name)
        return false if OTHER.include?(name)
        throw :unsupported, nil
      else
        throw :unsupported, nil
      end
    end

    def decode_rescue(child, handlers)
      ensure_shape(Array === child && child[9..12] == [:rescue, [:$!], {}, []])
      body, targets = instructions(child[13])
      pc = 0
      observed = []
      handlers.each do |matchers, _expected_hit, _expected_bytes, _names|
        literal = pc + 4 * matchers.length
        hit = false
        matchers.each_with_index do |matcher, i|
          ensure_shape(body[pc] == [:getlocal_WC_0, 3] &&
                       body[pc + 1] == matcher && body[pc + 2] == [:checkmatch, 3])
          jump = body[pc + 3]
          last = i == matchers.length - 1
          ensure_shape(Array === jump && jump.size == 2 &&
                       jump.first == (last ? :branchunless : :branchif))
          ensure_shape(targets[jump.last] == (last ? literal + 2 : literal))
          hit ||= matcher_hit(body[pc + 1])
          pc += 4
        end
        ensure_shape(pc == literal)
        value = literal_bytes(body[literal])
        ensure_shape(body[literal + 1] == [:leave])
        observed << [hit, value]
        pc = literal + 2
      end
      ensure_shape(body[pc..] == [[:getlocal_WC_0, 3], [:throw, 0]])
      observed
    end

    def handler_list(rows)
      "[" + rows.map { |hit, value| "(#{hit},#{value})" }.join(",") + "]"
    end

    def extract_ensure(ops, labels, entry, stop_pos, eval_idx)
      ensure_shape(Array === entry && entry.size == 6)
      kind, child, start_lbl, stop_lbl, resume_lbl, depth = entry
      ensure_shape(kind == :ensure && depth == 2)
      ensure_shape(labels[start_lbl] == 1 && labels[stop_lbl] == stop_pos &&
                   labels[resume_lbl] == eval_idx)
      ensure_shape(Array === child && child[9..12] == [:ensure, [:$!], {}, []])
      unwind, targets = instructions(child[13])
      ensure_shape(targets.empty? && unwind.last(2) == [[:getlocal_WC_0, 3], [:throw, 0]])
      normal = ops[stop_pos...eval_idx]
      ensure_shape(Array === normal && normal.size >= 2 && normal.last == [:pop])
      outer = normal.map { |ins| ins.first == :getlocal_WC_0 ? [:getlocal_WC_1, ins[1]] : ins }
      ensure_shape(unwind[0...-2] == outer)
      arithmetic(normal[0...-1])
    end

    def decode(body, table, handlers, has_rescue, body_src, else_src, finalizer)
      ops, labels = instructions(body)
      table = table.dup
      n = ops.size
      ensure_shape(n.between?(8, 512) && ops.first == [:putself] && ops.last == [:leave])
      eval_idx = n - 2
      ensure_shape(send_name(ops[eval_idx], 20) == :eval)

      ensure_entry = finalizer ? table.pop : nil
      ensure_shape(Array === ensure_entry && ensure_entry.first == :ensure) if finalizer
      if has_rescue
        ensure_shape(table.size == 2 && table[0].first == :rescue && table[1].first == :retry)
        rescue_entry, retry_entry = table
      else
        ensure_shape(table.empty?)
      end

      start_lbl = if has_rescue
                    rescue_entry[2]
                  elsif ensure_entry
                    ensure_entry[2]
                  else
                    :label_1
                  end
      ensure_shape(labels[start_lbl] == 1)
      body_obs = parse_branch(ops, labels, 1, body_src[:kind], has_rescue)
      body_end = body_obs[:end]

      else_obs = nil
      if has_rescue
        ensure_shape(rescue_entry.size == 6 && rescue_entry[0] == :rescue &&
                     rescue_entry[5] == 1)
        stop_lbl = rescue_entry[3]
        resume_lbl = rescue_entry[4]
        ensure_shape(retry_entry == [:retry, nil, stop_lbl, resume_lbl, rescue_entry[2], 1])
        ensure_shape(labels[stop_lbl] == body_end)
        if else_src
          ensure_shape(ops[body_end] == [:pop])
          else_obs = parse_branch(ops, labels, body_end + 1, else_src[:kind], false)
          else_end = else_obs[:end]
          ensure_shape(ops[else_end] == [:nop])
          ensure_shape(labels[resume_lbl] == else_end + 1)
          tail_pos = else_end + 1
        else
          ensure_shape(ops[body_end] == [:nop])
          ensure_shape(labels[resume_lbl] == body_end + 1)
          tail_pos = body_end + 1
        end
      elsif finalizer
        ensure_shape(else_src.nil?)
        tail_pos = body_end
      else
        ensure_shape(else_src.nil? && body_end == eval_idx)
        tail_pos = body_end
      end

      ensure_code = nil
      if finalizer
        ensure_shape(Array === ensure_entry && ensure_entry.size == 6 &&
                     ensure_entry[0] == :ensure && ensure_entry[5] == 2)
        ensure_shape(labels[ensure_entry[2]] == 1 && labels[ensure_entry[3]] == tail_pos &&
                     labels[ensure_entry[4]] == eval_idx)
        ensure_code = extract_ensure(ops, labels, ensure_entry, tail_pos, eval_idx)
        ensure_shape(tail_pos <= eval_idx)
      else
        ensure_shape(tail_pos == eval_idx)
      end

      observed_rescue = has_rescue ? decode_rescue(rescue_entry[1], handlers) : []
      ensure_shape(handlers.empty?) unless has_rescue
      expected_rescue = handlers.map { |_matchers, hit, value, _names| [hit, value] }

      obs_else = else_obs ? "some #{observed_branch_term(else_obs)}" : "none"
      exp_else = else_src ? "some #{branch_term(else_src)}" : "none"
      obs_ensure = finalizer ? "some [#{ensure_code.join(',')}]" : "none"
      exp_ensure = finalizer ? "some #{finalizer}" : "none"

      {
        obs_body: observed_branch_term(body_obs),
        exp_body: branch_term(body_src),
        obs_else: obs_else,
        exp_else: exp_else,
        obs_rescue: handler_list(observed_rescue),
        exp_rescue: handler_list(expected_rescue),
        obs_ensure: obs_ensure,
        exp_ensure: exp_ensure
      }
    end
  end
end
