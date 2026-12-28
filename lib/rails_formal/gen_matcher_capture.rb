# frozen_string_literal: true

require "json"
require "fileutils"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W76: verifies Ruby matchers whose CRuby 3.4.13 YARV sequence combines
  # captured outer block arguments, multi-argument chain assignments, and
  # conditional @ivar initialization. Unsupported shapes fail closed as unknown.
  module GenMatcherCapture
    class Unsupported < StandardError; end

    CMP_BY_OPCODE = { opt_le: "le", opt_lt: "lt", opt_ge: "ge", opt_gt: "gt", opt_eq: "eq", opt_neq: "ne" }.freeze
    CMP_LEAN = { "lt" => "Cmp.lt", "le" => "Cmp.le", "gt" => "Cmp.gt", "ge" => "Cmp.ge", "eq" => "Cmp.eq", "ne" => "Cmp.ne" }.freeze
    BINARY_OPCODES = { opt_plus: "add", opt_minus: "sub", opt_mult: "mul" }.freeze
    SAMPLE_VALUES = (-10..25).to_a.freeze
    CAP_VALUES = [5, 3, 2, 1].freeze
    INIT_ARG_VALUES = [5, 1, 2, 0].freeze
    CHAIN_ARG_VALUES = [3, 7, 1, 2].freeze

    module_function

    def analyze(source, path: "matcher.rb", dir: nil)
      rows = merge_matchers(yarv_matchers(source, path), dir: dir)
      { "whole_program" => "unknown", "dispatch" => "unknown",
        "arbitrary_matcher_equivalence" => "unknown", "matchers" => rows }
    end

    # --- YARV extraction --------------------------------------------------

    def yarv_iseq?(v)
      v.is_a?(Array) && v[0].is_a?(String) && v[0].start_with?("YARVInstructionSequence")
    end
    def iseq_local_size(i); i[4].is_a?(Hash) ? i[4].fetch(:local_size, 0) : 0; end
    def iseq_lead_num(i); i[11].is_a?(Hash) ? (i[11][:lead_num] || 0) : 0; end
    def iseq_body(i); i[13]; end

    def operand_index(iseq, operand)
      operand.is_a?(Integer) ? iseq_local_size(iseq) + 2 - operand : nil
    end

    def local_arg_index(iseq, operand)
      idx = operand_index(iseq, operand)
      raise Unsupported, "unsupported_yarv_local:#{operand}" unless idx && idx >= 0 && idx < iseq_lead_num(iseq)
      idx
    end

    def collect_defineclasses(iseq)
      iseq_body(iseq).flat_map do |ins|
        next [] unless ins.is_a?(Array)
        rows = ins[0] == :defineclass && yarv_iseq?(ins[2]) ? [[ins[1].to_s, ins[2]]] : []
        rows + ins.flat_map { |p| yarv_iseq?(p) && p != iseq ? collect_defineclasses(p) : [] }
      end
    end

    def collect_define_calls(iseq)
      body = iseq_body(iseq)
      rows = []
      body.each_with_index do |ins, index|
        next unless ins.is_a?(Array)
        if [:send, :opt_send_without_block].include?(ins[0]) && ins[1].is_a?(Hash) && ins[1][:mid] == :define
          nested = ins.drop(2).find { |p| yarv_iseq?(p) }
          rows << [preceding_symbol(body, index), nested] if nested
        end
        ins.each { |p| rows.concat(collect_define_calls(p)) if yarv_iseq?(p) && p != iseq }
      end
      rows
    end

    def preceding_symbol(body, index)
      (index - 1).downto(0) do |i|
        ins = body[i]
        return ins[1] if ins.is_a?(Array) && ins[0] == :putobject &&
                         (ins[1].is_a?(Symbol) || ins[1].is_a?(String))
      end
      nil
    end

    def yarv_matchers(source, path)
      p = path.to_s
      top = RubyVM::InstructionSequence.compile(source, p, File.expand_path(p)).to_a
      collect_defineclasses(top).map { |n, i| yarv_class(n, i) } +
        collect_define_calls(top).map { |n, i| yarv_define(n.to_s, i) }
    rescue SyntaxError => e
      [{ "name" => "parse_error", "kind" => "unknown",
         "error" => "yarv_syntax_error: #{e.message.lines.first.to_s.strip}" }]
    rescue StandardError => e
      [{ "name" => "parse_error", "kind" => "unknown", "error" => "yarv_error: #{e.message}" }]
    end

    def body_items(iseq)
      iseq_body(iseq).select { |x| x.is_a?(Array) || (x.is_a?(Symbol) && x.to_s.start_with?("label_")) }
    end

    def const_value(item)
      case item[0]
      when :putobject
        raise Unsupported, "unsupported_yarv_constant" unless item[1].is_a?(Integer)
        item[1]
      when :putobject_INT2FIX_0_ then 0
      when :putobject_INT2FIX_1_ then 1
      else raise Unsupported, "unsupported_yarv_constant"
      end
    end

    def yarv_chain_assignments(iseq, require_self:)
      stack = []
      steps = []
      saw_self = saw_leave = false
      iseq_body(iseq).each do |ins|
        next unless ins.is_a?(Array)
        case ins[0]
        when :getlocal_WC_0 then stack << [:arg, local_arg_index(iseq, ins[1])]
        when :putobject
          raise Unsupported, "unsupported_yarv_constant" unless ins[1].is_a?(Integer)
          stack << [:const, ins[1]]
        when :putobject_INT2FIX_0_ then stack << [:const, 0]
        when :putobject_INT2FIX_1_ then stack << [:const, 1]
        when :dup
          raise Unsupported, "yarv_dup_empty_stack" if stack.empty?
          stack << stack.last
        when :putself then saw_self = true; stack << [:self, nil]
        when :pop then stack.pop
        when :setinstancevariable
          value = stack.pop
          raise Unsupported, "unsupported_yarv_chain_value" unless value && value[0] == :arg
          steps << [ins[1].to_s, value[1]]
        when :leave then saw_leave = true; break
        else raise Unsupported, "unsupported_yarv_opcode:#{ins[0]}"
        end
      end
      raise Unsupported, "yarv_missing_leave" unless saw_leave
      raise Unsupported, "chain_must_return_self" if require_self && !saw_self
      steps
    end

    def yarv_init_branches(iseq)
      items = body_items(iseq)
      branches = []
      i = 0
      while i < items.length
        item = items[i]
        raise Unsupported, "unsupported_yarv_init_label" unless item.is_a?(Array)
        case item[0]
        when :getlocal_WC_0
          idx = local_arg_index(iseq, item[1])
          nxt = items[i + 1]
          raise Unsupported, "unsupported_yarv_init_statement" unless nxt.is_a?(Array)
          if nxt[0] == :setinstancevariable
            branches << { "kind" => "setIvar", "ivar" => nxt[1].to_s, "arg" => idx }
            i += 2
          elsif nxt[0] == :branchunless
            branch, i = parse_yarv_init_cond(items, i, idx, nxt[1])
            branches << branch
          else raise Unsupported, "unsupported_yarv_init_statement"
          end
        when :putobject, :putobject_INT2FIX_0_, :putobject_INT2FIX_1_
          value = const_value(item)
          nxt = items[i + 1]
          raise Unsupported, "unsupported_yarv_init_statement" unless nxt.is_a?(Array) && nxt[0] == :setinstancevariable
          branches << { "kind" => "setIvarConst", "ivar" => nxt[1].to_s, "value" => value }
          i += 2
        when :leave then break
        else raise Unsupported, "unsupported_yarv_init_opcode:#{item[0]}"
        end
      end
      branches
    end

    def parse_yarv_init_cond(items, i, flag_idx, false_label)
      j = i + 2
      raise Unsupported, "unsupported_partial_init_shape" unless items[j].is_a?(Array)
      yes_val = const_value(items[j])
      if items[j + 1].is_a?(Array) && items[j + 1][0] == :jump
        end_label = items[j + 1][1]
        unless items[j + 2] == false_label && items[j + 4] == end_label &&
               items[j + 5].is_a?(Array) && items[j + 5][0] == :dup &&
               items[j + 6].is_a?(Array) && items[j + 6][0] == :setinstancevariable &&
               items[j + 7].is_a?(Array) && items[j + 7][0] == :leave
          raise Unsupported, "unsupported_conditional_init_shape"
        end
        return [{ "kind" => "condSetIvar", "ivar" => items[j + 6][1].to_s,
                  "flag_arg" => flag_idx, "yes" => yes_val, "no" => const_value(items[j + 3]) }, j + 8]
      end
      unless items[j + 1].is_a?(Array) && items[j + 1][0] == :dup &&
             items[j + 2].is_a?(Array) && items[j + 2][0] == :setinstancevariable &&
             items[j + 3].is_a?(Array) && items[j + 3][0] == :leave && items[j + 4] == false_label &&
             items[j + 5].is_a?(Array) && items[j + 5][0] == :putnil &&
             items[j + 6].is_a?(Array) && items[j + 6][0] == :leave
        raise Unsupported, "unsupported_partial_init_shape"
      end
      [{ "kind" => "partialSetIvar", "ivar" => items[j + 2][1].to_s,
         "flag_arg" => flag_idx, "yes" => yes_val }, j + 7]
    end

    def yarv_class(name, iseq)
      rec = { "name" => name, "kind" => "class", "cap_count" => 0, "init_branches" => [],
              "chains" => [], "read_ivars" => [], "predicate" => nil, "error" => nil }
      methods = {}
      iseq_body(iseq).each do |ins|
        methods[ins[1].to_s] = ins[2] if ins.is_a?(Array) && ins[0] == :definemethod && yarv_iseq?(ins[2])
      end
      return rec.merge("error" => "missing_matches") unless methods.key?("matches?")
      rec["error"] = "unsupported_does_not_match" if methods.key?("does_not_match?")
      begin
        rec["init_branches"] = yarv_init_branches(methods["initialize"]) if methods["initialize"]
      rescue Unsupported => e
        rec["error"] ||= e.message
      end
      methods.each do |mname, miseq|
        next if %w[initialize matches? does_not_match?].include?(mname)
        next unless iseq_body(miseq).any? { |ins| ins.is_a?(Array) && ins[0] == :setinstancevariable }
        begin
          steps = yarv_chain_assignments(miseq, require_self: true)
          raise Unsupported, "empty_chain_steps:#{mname}" if steps.empty?
          rec["chains"] << { "name" => mname, "arity" => iseq_lead_num(miseq), "steps" => steps }
        rescue Unsupported => e
          rec["error"] ||= e.message
        end
      end
      begin
        pred = yarv_predicate(methods["matches?"], nil, 0)
        rec["predicate"] = pred["predicate"]
        rec["read_ivars"] |= pred["read_ivars"]
      rescue Unsupported => e
        rec["error"] ||= e.message
      end
      rec.merge("read_ivars" => rec["read_ivars"].uniq.sort)
    end

    def yarv_define(name, block_iseq)
      rec = { "name" => name, "kind" => "rspec_define", "cap_count" => iseq_lead_num(block_iseq),
              "init_branches" => [], "chains" => [], "read_ivars" => [],
              "predicate" => nil, "error" => nil }
      stack = []
      match_iseq = nil
      saw_leave = false
      iseq_body(block_iseq).each do |ins|
        next unless ins.is_a?(Array)
        case ins[0]
        when :getlocal_WC_0 then stack << [:arg, local_arg_index(block_iseq, ins[1])]
        when :putobject
          if ins[1].is_a?(Integer) then stack << [:const, ins[1]]
          elsif ins[1].is_a?(Symbol) || ins[1].is_a?(String) then stack << [:symbol, ins[1].to_s]
          else raise Unsupported, "unsupported_yarv_constant"
          end
        when :putobject_INT2FIX_0_ then stack << [:const, 0]
        when :putobject_INT2FIX_1_ then stack << [:const, 1]
        when :putself then stack << [:self, nil]
        when :dup
          raise Unsupported, "yarv_dup_empty_stack" if stack.empty?
          stack << stack.last
        when :setinstancevariable
          value = stack.pop
          raise Unsupported, "unsupported_yarv_ivar_value" unless value && [:arg, :const].include?(value[0])
          rec["init_branches"] << (value[0] == :arg ?
            { "kind" => "setIvar", "ivar" => ins[1].to_s, "arg" => value[1] } :
            { "kind" => "setIvarConst", "ivar" => ins[1].to_s, "value" => value[1] })
        when :send, :opt_send_without_block
          info = ins[1]
          raise Unsupported, "unsupported_yarv_send" unless info.is_a?(Hash)
          argc = info[:orig_argc] || 0
          args = argc.zero? ? [] : stack.pop(argc)
          receiver = stack.pop
          raise Unsupported, "unsupported_yarv_receiver" unless receiver
          nested = ins.drop(2).find { |p| yarv_iseq?(p) }
          case info[:mid]
          when :chain
            raise Unsupported, "unsupported_chain_shape" unless nested && args.length == 1 &&
              args[0][0] == :symbol && receiver[0] == :self
            steps = yarv_chain_assignments(nested, require_self: false)
            raise Unsupported, "empty_chain_steps" if steps.empty?
            rec["chains"] << { "name" => args[0][1], "arity" => iseq_lead_num(nested), "steps" => steps }
          when :match
            raise Unsupported, "unsupported_match_shape" unless nested && args.empty? && receiver[0] == :self
            match_iseq = nested
          else raise Unsupported, "unknown_method_call:#{info[:mid]}"
          end
          stack << [:other, nil]
        when :pop then stack.pop
        when :leave then saw_leave = true; break
        else raise Unsupported, "unsupported_yarv_opcode:#{ins[0]}"
        end
      end
      raise Unsupported, "yarv_missing_leave" unless saw_leave
      raise Unsupported, "missing_match" unless match_iseq
      pred = yarv_predicate(match_iseq, block_iseq, iseq_lead_num(block_iseq))
      rec.merge("predicate" => pred["predicate"], "read_ivars" => pred["read_ivars"].uniq.sort)
    rescue Unsupported => e
      rec["error"] ||= e.message
      rec.merge("read_ivars" => rec["read_ivars"].uniq.sort)
    end

    def yarv_predicate(iseq, parent_iseq, cap_count)
      items = body_items(iseq)
      reads = []
      i = 0
      atoms = []
      branches = []
      loop do
        atom, i = parse_yarv_atom(items, i, iseq, parent_iseq, cap_count, reads)
        atoms << atom
        a, b, c = items[i], items[i + 1], items[i + 2]
        if a.is_a?(Array) && a[0] == :dup && b.is_a?(Array) &&
           [:branchunless, :branchif].include?(b[0]) && c.is_a?(Array) && c[0] == :pop
          branches << [b[0] == :branchunless ? "conj" : "disj", b[1]]
          i += 3
        else
          break
        end
      end
      if branches.empty?
        raise Unsupported, "unsupported_predicate_tail" unless items[i].is_a?(Array) && items[i][0] == :leave
        pred = atoms.first
      else
        kinds = branches.map(&:first).uniq
        targets = branches.map(&:last).uniq
        raise Unsupported, "mixed_predicate_branches" unless kinds.length == 1 && targets.length == 1
        raise Unsupported, "unsupported_predicate_label" unless items[i] == targets.first
        raise Unsupported, "unsupported_predicate_tail" unless items[i + 1].is_a?(Array) && items[i + 1][0] == :leave
        pred = atoms.drop(1).reduce(atoms.first) { |acc, atom| [kinds.first, acc, atom] }
      end
      { "predicate" => pred, "read_ivars" => reads.uniq.sort }
    end

    def parse_yarv_atom(items, i, iseq, parent_iseq, cap_count, reads)
      stack = []
      while i < items.length
        item = items[i]
        raise Unsupported, "unsupported_predicate_label" unless item.is_a?(Array)
        case item[0]
        when :getlocal_WC_0
          idx = local_arg_index(iseq, item[1])
          raise Unsupported, "unsupported_yarv_local:#{item[1]}" unless idx.zero?
          stack << ["actual"]
        when :getlocal_WC_1
          raise Unsupported, "unsupported_capture_here" unless parent_iseq
          idx = operand_index(parent_iseq, item[1])
          raise Unsupported, "unsupported_yarv_local:#{item[1]}" unless idx && idx >= 0 && idx < cap_count
          stack << ["capture", idx]
        when :getinstancevariable
          name = item[1].to_s
          reads << name
          stack << ["ivar", name]
        when :putobject, :putobject_INT2FIX_0_, :putobject_INT2FIX_1_
          stack << ["lit", const_value(item)]
        when :opt_plus, :opt_minus, :opt_mult
          raise Unsupported, "yarv_binary_stack_underflow" if stack.length < 2
          rhs = stack.pop
          lhs = stack.pop
          stack << [BINARY_OPCODES.fetch(item[0]), lhs, rhs]
        when :opt_send_without_block
          info = item[1]
          raise Unsupported, "unsupported_yarv_send" unless info.is_a?(Hash)
          raise Unsupported, "yarv_unary_stack_underflow" if stack.empty?
          mid = info[:mid]
          raise Unsupported, "unknown_method_call:#{mid}" unless (info[:orig_argc] || 0).zero?
          case mid
          when :abs then stack << ["abs", stack.pop]
          when :"-@", :"@-" then stack << ["neg", stack.pop]
          when :"+@" then nil
          else raise Unsupported, "unknown_method_call:#{mid}"
          end
        when :opt_le, :opt_lt, :opt_ge, :opt_gt, :opt_eq, :opt_neq
          raise Unsupported, "yarv_cmp_stack_underflow" unless stack.length == 2
          rhs = stack.pop
          lhs = stack.pop
          return [["atom", CMP_BY_OPCODE.fetch(item[0]), lhs, rhs], i + 1]
        when :setlocal_WC_1 then raise Unsupported, "capture_write_in_matches"
        when :setlocal_WC_0 then raise Unsupported, "local_write_in_matches"
        when :setinstancevariable then raise Unsupported, "ivar_write_in_matches"
        else raise Unsupported, "unsupported_yarv_opcode:#{item[0]}"
        end
        i += 1
      end
      raise Unsupported, "yarv_missing_comparison"
    end

    # --- Result rows and certification ------------------------------------

    def merge_matchers(rows, dir:)
      rows.each_with_index.map do |row, index|
        out = { "name" => row["name"], "kind" => row["kind"], "ivars" => [], "chains" => [],
                "status" => "unknown", "certificate" => nil, "reason" => row["error"] }
        next out if row["error"]
        init = row["init_branches"]
        chains = row["chains"]
        ivars = (init.map { |b| b["ivar"] } | chains.flat_map { |c| c["steps"].map(&:first) } | row["read_ivars"]).uniq.sort
        out["ivars"] = ivars
        out["chains"] = chains.map { |c| c["name"] }
        next out.merge("reason" => "partial_init_ivar") if init.any? { |b| b["kind"] == "partialSetIvar" }
        guaranteed = init.map { |b| b["ivar"] } | chains.flat_map { |c| c["steps"].map(&:first) }
        unset = row["read_ivars"] - guaranteed
        next out.merge("reason" => "unset_ivar: #{unset.join(', ')}") unless unset.empty?
        next out.merge("reason" => "missing_predicate") if row["predicate"].nil?
        info = { ivars: ivars, caps: row["cap_count"], init: init, chains: chains, predicate: row["predicate"] }
        cert = certify(dir, index, info)
        if cert["status"] == "proved"
          out.merge("status" => "proved", "certificate" => cert, "reason" => "verified")
        else
          out.merge("certificate" => cert, "reason" => "certificate_failed: #{cert['status']}")
        end
      end
    end

    def certify(dir, index, info)
      filename = "matcher_capture_#{index}.lean"
      text = lean_certificate(info, index)
      if dir.nil?
        result = nil
        Dir.mktmpdir { |tmp| result = GenAudit.verify(tmp, filename, text) }
        return result
      end
      GenAudit.verify(dir, filename, text)
    end

    # --- Lean certificate generation --------------------------------------

    def lean_int(v); "(#{v} : Int)"; end

    def lean_expr(e, slot_of)
      case e[0]
      when "actual" then "Expr.actual"
      when "capture" then "(Expr.capture #{e[1]})"
      when "ivar" then "(Expr.ivar #{slot_of.call(e[1])})"
      when "lit" then "(Expr.lit #{lean_int(e[1])})"
      when "add", "sub", "mul"
        "(Expr.#{e[0]} #{lean_expr(e[1], slot_of)} #{lean_expr(e[2], slot_of)})"
      when "neg", "abs" then "(Expr.#{e[0]} #{lean_expr(e[1], slot_of)})"
      else raise Unsupported, "unsupported_expression_kind:#{e[0]}"
      end
    end

    def lean_pred(p, slot_of)
      case p[0]
      when "atom"
        "(Pred.atom #{CMP_LEAN.fetch(p[1])} #{lean_expr(p[2], slot_of)} #{lean_expr(p[3], slot_of)})"
      when "conj", "disj" then "(Pred.#{p[0]} #{lean_pred(p[1], slot_of)} #{lean_pred(p[2], slot_of)})"
      else raise Unsupported, "unsupported_predicate_kind:#{p[0]}"
      end
    end

    def lean_init_branch(b, slot_of)
      slot = slot_of.call(b["ivar"])
      case b["kind"]
      when "setIvar" then "InitBranch.setIvar #{slot} #{b['arg']}"
      when "setIvarConst" then "InitBranch.setIvarConst #{slot} #{lean_int(b['value'])}"
      when "condSetIvar"
        "InitBranch.condSetIvar #{b['flag_arg']} #{slot} #{lean_int(b['yes'])} #{lean_int(b['no'])}"
      else raise Unsupported, "unsupported_init_kind:#{b['kind']}"
      end
    end

    def lean_fun_env(values, max)
      return ["fun _ => 0"] if max.nil?
      ["fun i =>", "  match i with"] +
        (0..max).map { |i| "  | #{i} => #{values[i] || 0}" } + ["  | _ => 0"]
    end

    def lean_certificate(info, index)
      base = File.read(File.expand_path("../../Rails/GenMatcherCapture.lean", __dir__), encoding: "UTF-8")
      ivars = info.fetch(:ivars)
      slot_of = ->(name) { ivars.index(name) || raise(Unsupported, "unknown_ivar:#{name}") }
      init = info.fetch(:init)
      chain_steps = info.fetch(:chains).flat_map { |c| c["steps"] }
      init_max = init.filter_map do |b|
        case b["kind"]
        when "setIvar" then b["arg"]
        when "condSetIvar" then b["flag_arg"]
        end
      end.max
      chain_max = chain_steps.map { |s| s[1] }.max
      cond = init.select { |b| b["kind"] == "condSetIvar" }
      caps_count = info.fetch(:caps)
      lines = ["open GenMatcherCapture", "", "def matcherCaps#{index} : CapEnv :="]
      if caps_count.zero?
        lines << "  fun _ => 0"
      else
        lines += ["  fun i =>", "    match i with"] +
          (0...caps_count).map { |i| "    | #{i} => #{CAP_VALUES[i] || 0}" } + ["    | _ => 0"]
      end
      lines << "def matcherInitArgs#{index} : ArgEnv :="
      lines += lean_fun_env(INIT_ARG_VALUES, init_max).map { |l| "  #{l}" }
      lines << "def matcherChainArgs#{index} : ArgEnv :="
      lines += lean_fun_env(CHAIN_ARG_VALUES, chain_max).map { |l| "  #{l}" }
      lines << "def matcherInitBranches#{index} : List InitBranch := [" \
               "#{init.map { |b| lean_init_branch(b, slot_of) }.join(', ')}]"
      lines << "def matcherChainSpec#{index} : ChainSpec := [" \
               "#{chain_steps.map { |s| "(#{slot_of.call(s[0])}, #{s[1]})" }.join(', ')}]"
      lines << "def matcherEnv#{index} : IvarEnv :="
      lines << "  applyChain matcherChainArgs#{index} " \
               "(applyInitBranches matcherInitArgs#{index} (fun _ => none) matcherInitBranches#{index}) matcherChainSpec#{index}"
      lines << "def matcherPredicate#{index} : Pred := #{lean_pred(info.fetch(:predicate), slot_of)}"
      lines += [
        "theorem matcherTranslation#{index} (actualVal : Int) :",
        "    execPred matcherCaps#{index} matcherEnv#{index} actualVal (lowerPred matcherPredicate#{index}) =",
        "      evalPred matcherCaps#{index} matcherEnv#{index} actualVal matcherPredicate#{index} := by",
        "  exact conjunction_matcher_sound matcherPredicate#{index} matcherCaps#{index} matcherEnv#{index} actualVal"
      ]
      vals = SAMPLE_VALUES.map { |v| lean_int(v) }.join(", ")
      if cond.empty?
        expected = sample_expected(info, INIT_ARG_VALUES)
        lines += [
          "theorem matcherSamples#{index} :",
          "    ([#{vals}].map (fun x : Int => evalPred matcherCaps#{index} matcherEnv#{index} x matcherPredicate#{index})) =",
          "      [#{expected.map { |v| lean_option(v) }.join(', ')}] := by decide +kernel"
        ]
      else
        false_values = INIT_ARG_VALUES.dup
        cond.map { |b| b["flag_arg"] }.uniq.each { |i| false_values[i] = 0 if i < false_values.length }
        lines << "def matcherInitArgsFalse#{index} : ArgEnv :="
        lines += lean_fun_env(false_values, init_max).map { |l| "  #{l}" }
        lines << "def matcherEnvFalse#{index} : IvarEnv :="
        lines << "  applyChain matcherChainArgs#{index} " \
                 "(applyInitBranches matcherInitArgsFalse#{index} (fun _ => none) matcherInitBranches#{index}) matcherChainSpec#{index}"
        exp_t = sample_expected(info, INIT_ARG_VALUES)
        exp_f = sample_expected(info, false_values)
        lines += [
          "theorem matcherSamples#{index} :",
          "    (([#{vals}].map (fun x : Int => evalPred matcherCaps#{index} matcherEnv#{index} x matcherPredicate#{index})) =",
          "      [#{exp_t.map { |v| lean_option(v) }.join(', ')}]) ∧",
          "    (([#{vals}].map (fun x : Int => evalPred matcherCaps#{index} matcherEnvFalse#{index} x matcherPredicate#{index})) =",
          "      [#{exp_f.map { |v| lean_option(v) }.join(', ')}]) := by decide +kernel"
        ]
      end
      lines << "#print axioms matcherTranslation#{index}"
      lines << "#print axioms matcherSamples#{index}"
      base + "\n" + lines.join("\n") + "\n"
    end

    def lean_option(v)
      { nil => "none", true => "some true", false => "some false" }.fetch(v)
    end

    def sample_expected(info, init_values)
      ivars = info.fetch(:ivars)
      slot_of = ->(name) { ivars.index(name) }
      env = Array.new(ivars.length, nil)
      info.fetch(:init).each do |b|
        slot = slot_of.call(b["ivar"])
        env[slot] = case b["kind"]
                    when "setIvar" then init_values[b["arg"]] || 0
                    when "setIvarConst" then b["value"]
                    when "condSetIvar"
                      (init_values[b["flag_arg"]] || 0).zero? ? b["no"] : b["yes"]
                    end
      end
      info.fetch(:chains).each do |c|
        c["steps"].each { |ivar, arg| env[slot_of.call(ivar)] = CHAIN_ARG_VALUES[arg] || 0 }
      end
      pred = info.fetch(:predicate)
      caps = Array.new(info.fetch(:caps)) { |i| CAP_VALUES[i] || 0 }
      SAMPLE_VALUES.map { |actual| eval_pred_sample(pred, caps, env, ivars, actual) }
    end

    def eval_pred_sample(pred, caps, env, ivars, actual)
      case pred[0]
      when "conj"
        a = eval_pred_sample(pred[1], caps, env, ivars, actual)
        a == false || a.nil? ? a : eval_pred_sample(pred[2], caps, env, ivars, actual)
      when "disj"
        a = eval_pred_sample(pred[1], caps, env, ivars, actual)
        a == true || a.nil? ? a : eval_pred_sample(pred[2], caps, env, ivars, actual)
      when "atom"
        lhs = eval_expr_sample(pred[2], caps, env, ivars, actual)
        rhs = eval_expr_sample(pred[3], caps, env, ivars, actual)
        return nil if lhs.nil? || rhs.nil?
        { "lt" => lhs < rhs, "le" => lhs <= rhs, "gt" => lhs > rhs,
          "ge" => lhs >= rhs, "eq" => lhs == rhs, "ne" => lhs != rhs }.fetch(pred[1])
      end
    end

    def eval_expr_sample(e, caps, env, ivars, actual)
      case e[0]
      when "actual" then actual
      when "capture" then caps[e[1]]
      when "ivar" then env[ivars.index(e[1])]
      when "lit" then e[1]
      when "add", "sub", "mul"
        a = eval_expr_sample(e[1], caps, env, ivars, actual)
        b = eval_expr_sample(e[2], caps, env, ivars, actual)
        return nil if a.nil? || b.nil?
        { "add" => a + b, "sub" => a - b, "mul" => a * b }.fetch(e[0])
      when "neg"
        a = eval_expr_sample(e[1], caps, env, ivars, actual)
        a.nil? ? nil : -a
      when "abs"
        a = eval_expr_sample(e[1], caps, env, ivars, actual)
        a.nil? ? nil : a.abs
      end
    end
  end
end
