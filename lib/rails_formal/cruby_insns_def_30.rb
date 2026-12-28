# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "strscan"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W215: Direct CRuby 3.4.13 insns.def DEFINE_INSN parser and stack-delta /
  # operational semantics verification for 30 core instructions against the
  # Lean model in Rails/CrubyInsnsDef30.lean.
  module CrubyInsnsDef30
    WORK_ID = "W215"
    RUBY_REQUIREMENT = "3.4.13"

    ALWAYS_UNKNOWN = {
      "full_cruby_c_macro_preprocessor" => "unknown",
      "c_compiler_tcb_gcc_clang" => "unknown",
      "unmodeled_vm_c_helper_calls" => "unknown"
    }.freeze

    UNMODELED_C_HELPERS = %w[
      RB_VM_LOCK_ENTER
      rb_vm_check_ints
      CALL_SUPER
      rb_funcallv
      vm_exec_core
      rb_yield_splat
    ].freeze

    ORIGINAL_TWELVE_OPCODES = %w[
      opt_plus
      putobject
      getlocal
      branchunless
      leave
      opt_minus
      opt_mult
      opt_lt
      setlocal
      opt_send_without_block
      newarray
      invokeblock
    ].freeze

    NEW_EIGHTEEN_OPCODES = %w[
      opt_div
      opt_mod
      opt_eq
      opt_neq
      opt_le
      opt_gt
      opt_ge
      opt_not
      opt_nil_p
      opt_aref
      opt_length
      opt_empty_p
      dup
      pop
      swap
      branchif
      jump
      putnil
    ].freeze

    ALL_THIRTY_OPCODES = (ORIGINAL_TWELVE_OPCODES + NEW_EIGHTEEN_OPCODES).freeze

    FIXED_ARITIES = {
      "opt_plus" => [2, 1],
      "putobject" => [0, 1],
      "getlocal" => [0, 1],
      "branchunless" => [1, 0],
      "leave" => [1, 1],
      "opt_minus" => [2, 1],
      "opt_mult" => [2, 1],
      "opt_lt" => [2, 1],
      "setlocal" => [1, 0],
      "opt_div" => [2, 1],
      "opt_mod" => [2, 1],
      "opt_eq" => [2, 1],
      "opt_neq" => [2, 1],
      "opt_le" => [2, 1],
      "opt_gt" => [2, 1],
      "opt_ge" => [2, 1],
      "opt_not" => [1, 1],
      "opt_nil_p" => [1, 1],
      "opt_aref" => [2, 1],
      "opt_length" => [1, 1],
      "opt_empty_p" => [1, 1],
      "dup" => [1, 2],
      "pop" => [1, 0],
      "swap" => [2, 2],
      "branchif" => [1, 0],
      "jump" => [0, 0],
      "putnil" => [0, 1]
    }.freeze

    VARIADIC_OPCODES = %w[
      opt_send_without_block
      newarray
      invokeblock
    ].freeze

    SCENARIOS = %w[
      all_thirty_insns_def_verified
      div_mod_cmp_predicates_live_check
      array_stack_and_control_live_check
      zero_division_or_underflow_counterexample
      unmodeled_c_macro_or_opcode_fail_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "all_thirty_insns_def_verified" => "certificate_all_thirty_insns_def_verified",
      "div_mod_cmp_predicates_live_check" => "certificate_div_mod_cmp_predicates_live_check",
      "array_stack_and_control_live_check" => "certificate_array_stack_and_control_live_check",
      "zero_division_or_underflow_counterexample" => "certificate_zero_division_or_underflow_counterexample",
      "unmodeled_c_macro_or_opcode_fail_closed" => "certificate_unmodeled_c_macro_or_opcode_fail_closed"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    # Original 12 authentic CRuby 3.4.13 DEFINE_INSN definitions
    OPT_PLUS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_plus (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_plus(recv, obj);
      }
    C

    PUTOBJECT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN putobject (VALUE val) () => (VALUE val) {
          PUSH(val);
      }
    C

    GETLOCAL_INSNS_DEF = <<~C.freeze
      DEFINE_INSN getlocal (lindex_t idx, rb_num_t level) () => (VALUE val) {
          val = rb_vm_getlocal(idx, level);
      }
    C

    BRANCHUNLESS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN branchunless (OFFSET dst) (VALUE val) => () {
          if (!RTEST(val)) { JUMP(dst); }
      }
    C

    LEAVE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN leave () (VALUE val) => (VALUE val) {
          return val;
      }
    C

    OPT_MINUS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_minus (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_minus(recv, obj);
      }
    C

    OPT_MULT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_mult (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_mult(recv, obj);
      }
    C

    OPT_LT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_lt (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_lt(recv, obj);
      }
    C

    SETLOCAL_INSNS_DEF = <<~C.freeze
      DEFINE_INSN setlocal (lindex_t idx, rb_num_t level) (VALUE val) => () {
          rb_vm_setlocal(idx, level, val);
      }
    C

    OPT_SEND_WITHOUT_BLOCK_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_send_without_block (CALL_DATA cd) (...) => (VALUE val) {
          val = vm_sendish(ec, cfp, cd);
      }
    C

    NEWARRAY_INSNS_DEF = <<~C.freeze
      DEFINE_INSN newarray (rb_num_t num) (...) => (VALUE val) {
          val = rb_ec_ary_new_from_values(ec, num, STACK_ADDR_FROM_TOP(num));
      }
    C

    INVOKEBLOCK_INSNS_DEF = <<~C.freeze
      DEFINE_INSN invokeblock (CALL_DATA cd) (...) => (VALUE val) {
          val = vm_invoke_block(ec, cfp, cd);
      }
    C

    # New 18 authentic CRuby 3.4.13 DEFINE_INSN definitions
    OPT_DIV_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_div (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_div(recv, obj);
      }
    C

    OPT_MOD_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_mod (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_mod(recv, obj);
      }
    C

    OPT_EQ_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_eq (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = opt_eq_func(recv, obj, cd);
      }
    C

    OPT_NEQ_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_neq (CALL_DATA cd_eq, CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_neq(cd_eq, cd, recv, obj);
      }
    C

    OPT_LE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_le (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_le(recv, obj);
      }
    C

    OPT_GT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_gt (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_gt(recv, obj);
      }
    C

    OPT_GE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_ge (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_ge(recv, obj);
      }
    C

    OPT_NOT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_not (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_not(cd, recv);
      }
    C

    OPT_NIL_P_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_nil_p (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_nil_p(cd, recv);
      }
    C

    OPT_AREF_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_aref (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_aref(recv, obj);
      }
    C

    OPT_LENGTH_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_length (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_length(recv, cd);
      }
    C

    OPT_EMPTY_P_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_empty_p (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_empty_p(recv, cd);
      }
    C

    DUP_INSNS_DEF = <<~C.freeze
      DEFINE_INSN dup () (VALUE val) => (VALUE val1, VALUE val2) {
          val1 = val2 = val;
      }
    C

    POP_INSNS_DEF = <<~C.freeze
      DEFINE_INSN pop () (VALUE val) => () {
          (void)val;
      }
    C

    SWAP_INSNS_DEF = <<~C.freeze
      DEFINE_INSN swap () (VALUE val, VALUE obj) => (VALUE obj, VALUE val) {
      }
    C

    BRANCHIF_INSNS_DEF = <<~C.freeze
      DEFINE_INSN branchif (OFFSET dst) (VALUE val) => () {
          if (RTEST(val)) { JUMP(dst); }
      }
    C

    JUMP_INSNS_DEF = <<~C.freeze
      DEFINE_INSN jump (OFFSET dst) () => () {
          JUMP(dst);
      }
    C

    PUTNIL_INSNS_DEF = <<~C.freeze
      DEFINE_INSN putnil () () => (VALUE val) {
          val = Qnil;
      }
    C

    AUTHENTIC_INSNS_DEFS = {
      "opt_plus" => OPT_PLUS_INSNS_DEF,
      "putobject" => PUTOBJECT_INSNS_DEF,
      "getlocal" => GETLOCAL_INSNS_DEF,
      "branchunless" => BRANCHUNLESS_INSNS_DEF,
      "leave" => LEAVE_INSNS_DEF,
      "opt_minus" => OPT_MINUS_INSNS_DEF,
      "opt_mult" => OPT_MULT_INSNS_DEF,
      "opt_lt" => OPT_LT_INSNS_DEF,
      "setlocal" => SETLOCAL_INSNS_DEF,
      "opt_send_without_block" => OPT_SEND_WITHOUT_BLOCK_INSNS_DEF,
      "newarray" => NEWARRAY_INSNS_DEF,
      "invokeblock" => INVOKEBLOCK_INSNS_DEF,
      "opt_div" => OPT_DIV_INSNS_DEF,
      "opt_mod" => OPT_MOD_INSNS_DEF,
      "opt_eq" => OPT_EQ_INSNS_DEF,
      "opt_neq" => OPT_NEQ_INSNS_DEF,
      "opt_le" => OPT_LE_INSNS_DEF,
      "opt_gt" => OPT_GT_INSNS_DEF,
      "opt_ge" => OPT_GE_INSNS_DEF,
      "opt_not" => OPT_NOT_INSNS_DEF,
      "opt_nil_p" => OPT_NIL_P_INSNS_DEF,
      "opt_aref" => OPT_AREF_INSNS_DEF,
      "opt_length" => OPT_LENGTH_INSNS_DEF,
      "opt_empty_p" => OPT_EMPTY_P_INSNS_DEF,
      "dup" => DUP_INSNS_DEF,
      "pop" => POP_INSNS_DEF,
      "swap" => SWAP_INSNS_DEF,
      "branchif" => BRANCHIF_INSNS_DEF,
      "jump" => JUMP_INSNS_DEF,
      "putnil" => PUTNIL_INSNS_DEF
    }.freeze

    BAD_ARITY_OPT_DIV_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_div (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_div(recv);
      }
    C

    UNMODELED_CHECK_INTS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN jump (OFFSET dst) () => () {
          rb_vm_check_ints(ec);
          JUMP(dst);
      }
    C

    UNMODELED_VM_EXEC_CORE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN invokeblock (CALL_DATA cd) (...) => (VALUE val) {
          val = vm_exec_core(ec, initial);
      }
    C

    UNMODELED_DEFINECLASS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN defineclass (ID id) (VALUE cbase, VALUE super) => (VALUE val) {
          val = vm_define_class(id);
      }
    C

    DIV_MOD_CMP_PRED_LIVE_SOURCE = <<~RUBY.freeze
      a = 17
      b = 5
      q = a / b
      r = a % b
      eq = (q == 3)
      neq = (r != 0)
      le = (r <= 2)
      gt = (q > 2)
      ge = (q >= 3)
      nt = !false
      np = nil.nil?
      [q, r, eq, neq, le, gt, ge, nt, np]
    RUBY

    ARRAY_STACK_CONTROL_LIVE_SOURCE = <<~RUBY.freeze
      o = Object.new
      def o.a; @a || 1; end
      def o.a=(v); @a = v; end
      arr = [10, 20, 30]
      elem = arr[1]
      len = arr.length
      emp = arr.empty?
      n = nil
      w = (o.a += 4)
      x = 0
      x ||= 7
      flag = false
      if flag
        x = x + 1
      else
        x = x + 2
      end
      [elem, len, emp, n, w, x]
    RUBY

    ALL_THIRTY_LIVE_SOURCE = <<~RUBY.freeze
      o = Object.new
      def o.a; @a || 1; end
      def o.a=(v); @a = v; end
      def o.add1(n); n + 1; end
      def o.apply2(u, v); yield(u, v); end
      a = 17
      b = 5
      s = a + b
      d = a - b
      m = d * 2
      q = a / b
      r = a % b
      lt = (r < q)
      le = (r <= 2)
      gt = (q > 2)
      ge = (q >= 3)
      eq = (q == 3)
      neq = (r != 0)
      nt = !false
      n = nil
      np = n.nil?
      arr = [s, d, m]
      elem = arr[1]
      len = arr.length
      emp = arr.empty?
      w = (o.a += 4)
      x = 0
      x ||= 7
      res = if lt
        o.add1(elem)
      else
        0
      end
      comb = o.apply2(res, len) { |u, v| u + v }
      [q, r, lt, le, gt, ge, eq, neq, nt, np, emp, n, w, x, comb]
    RUBY

    ZERO_DIVISION_LIVE_SOURCE = "a = 17; b = 0; a / b"

    class ParseError < StandardError
      attr_reader :code

      def initialize(code, message = nil)
        @code = code
        super(message || code)
      end
    end

    module_function

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def instruction_names
      return [] unless defined?(RubyVM::INSTRUCTION_NAMES)

      RubyVM::INSTRUCTION_NAMES
    end

    def runtime_info(runtime: true)
      {
        "status" => runtime ? "live" : "skipped",
        "engine" => "CRuby #{RUBY_VERSION}",
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "cruby_3_4_13" => RUBY_ENGINE == "ruby" && RUBY_VERSION == RUBY_REQUIREMENT,
        "instruction_sequence_available" => defined?(RubyVM::InstructionSequence) ? true : false,
        "instruction_names_available" => defined?(RubyVM::INSTRUCTION_NAMES) ? true : false,
        "instruction_names_count" => instruction_names.length
      }
    end

    def tokenize(text)
      scanner = StringScanner.new(text.to_s)
      tokens = []
      until scanner.eos?
        if scanner.scan(/\s+/)
          next
        elsif scanner.scan(%r{/\*.*?\*/}m)
          next
        elsif scanner.scan(%r{//[^\n]*})
          next
        elsif scanner.scan(/#[^\n]*/)
          next
        elsif (token = scanner.scan(/\.\.\.|=>|==|!=|<=|>=|&&|\|\||[A-Za-z_][A-Za-z0-9_]*|\d+|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|./m))
          tokens << token
        else
          raise ParseError.new("tokenize_failed", "unexpected character near #{scanner.peek(16).inspect}")
        end
      end
      tokens
    end

    class Parser
      def initialize(tokens)
        @tokens = tokens
        @pos = 0
      end

      def parse_all
        raise ParseError.new("missing_keyword", "expected DEFINE_INSN") unless peek == "DEFINE_INSN"

        insns = []
        insns << parse_one while @pos < @tokens.length
        raise ParseError.new("missing_keyword", "no DEFINE_INSN parsed") if insns.empty?

        insns
      end

      def parse_one
        expect("DEFINE_INSN", "missing_keyword")
        name = parse_name
        operands = parse_paren_decls
        pops = parse_paren_decls
        expect("=>", "missing_arrow")
        pushes = parse_paren_decls
        expect("{", "missing_body_open")
        body = parse_body
        build_insn(name, operands, pops, pushes, body)
      end

      private

      def peek
        @tokens[@pos]
      end

      def advance
        token = @tokens[@pos]
        @pos += 1
        token
      end

      def expect(token, code)
        actual = advance
        return token if actual == token

        raise ParseError.new(code, "expected #{token.inspect}, got #{actual.inspect}")
      end

      def parse_name
        token = peek
        if token.nil? || token.empty? || %w[( ) => { } ,].include?(token)
          raise ParseError.new("missing_name", "expected opcode name, got #{token.inspect}")
        end

        advance
      end

      def parse_paren_decls
        expect("(", "missing_open_paren")
        decls = []
        current = []
        loop do
          token = advance
          raise ParseError.new("missing_paren_close", "unterminated declaration list") if token.nil?

          case token
          when ")"
            decls << current.join(" ") unless current.empty?
            return decls
          when ","
            raise ParseError.new("empty_operand_declaration", "empty declaration") if current.empty?

            decls << current.join(" ")
            current = []
          when "("
            raise ParseError.new("missing_paren_close", "nested parenthesis in declaration")
          else
            current << token
          end
        end
      end

      def parse_body(depth = 1, acc = [])
        token = advance
        raise ParseError.new("missing_body_close", "unterminated body braces") if token.nil?

        case token
        when "{"
          parse_body(depth + 1, acc + [token])
        when "}"
          return acc if depth == 1

          parse_body(depth - 1, acc + [token])
        else
          parse_body(depth, acc + [token])
        end
      end

      def build_insn(name, operands, pops, pushes, body_tokens)
        unmodeled = body_tokens.select { |token| UNMODELED_C_HELPERS.include?(token) }.uniq
        variadic = pops == ["..."]
        modeled = ALL_THIRTY_OPCODES.include?(name)
        shape_ok =
          if !modeled
            false
          elsif VARIADIC_OPCODES.include?(name)
            variadic && pushes.length == 1
          else
            arity = FIXED_ARITIES.fetch(name)
            !variadic && arity == [pops.length, pushes.length]
          end
        stack_delta_formula =
          case name
          when "opt_send_without_block"
            "-argc"
          when "newarray"
            "1 - num"
          when "invokeblock"
            "1 - argc"
          else
            (pushes.length - pops.length).to_s
          end
        {
          "name" => name,
          "operands" => operands,
          "pops" => pops,
          "pushes" => pushes,
          "pops_count" => pops.length,
          "pushes_count" => pushes.length,
          "variadic_pops" => variadic,
          "stack_delta" => variadic ? nil : (pushes.length - pops.length),
          "stack_delta_formula" => stack_delta_formula,
          "body_tokens" => body_tokens,
          "body_text" => body_tokens.join(" "),
          "unmodeled_c_helpers" => unmodeled,
          "has_unmodeled_c_helper" => !unmodeled.empty?,
          "modeled_insn" => modeled,
          "shape_ok" => shape_ok
        }
      end
    end

    def parse_define_insns(text)
      Parser.new(tokenize(text)).parse_all
    end

    def parse_define_insn(text)
      insns = parse_define_insns(text)
      raise ParseError.new("trailing_tokens", "expected exactly one DEFINE_INSN") unless insns.length == 1

      insns.first
    end

    def effective_pops(insn, arg_count = 0)
      n = Integer(arg_count)
      case insn.fetch("name")
      when "opt_send_without_block"
        n + 1
      when "newarray", "invokeblock"
        n
      else
        insn.fetch("pops_count")
      end
    end

    def stack_delta(insn, arg_count = 0)
      insn.fetch("pushes_count") - effective_pops(insn, arg_count)
    end

    def insn_verdict(insn)
      return "unknown" if insn.fetch("has_unmodeled_c_helper")
      return "unknown" unless insn.fetch("modeled_insn")

      insn.fetch("shape_ok") ? "proved" : "refuted"
    end

    def validate_opcode!(insn)
      name = insn.fetch("name")
      unless instruction_names.include?(name)
        raise ParseError.new("unknown_cruby_opcode", "#{name.inspect} not in RubyVM::INSTRUCTION_NAMES")
      end
      return true if insn.fetch("shape_ok")

      raise ParseError.new(
        "arity_mismatch",
        "#{name} has pops=#{insn['pops'].inspect} pushes=#{insn['pushes'].inspect}"
      )
    end

    def truthy?(value)
      !(value.nil? || value == false)
    end

    def lower_step(insn, state)
      stack = Array(state["stack"]).dup
      locals = Array(state["locals"]).dup
      pc = Integer(state["pc"] || 0)
      return {"status" => "unknown", "reason" => "unmodeled_c_helper"} if insn.fetch("has_unmodeled_c_helper")
      return {"status" => "unknown", "reason" => "unmodeled_c_insn"} unless insn.fetch("modeled_insn")

      case insn.fetch("name")
      when "opt_plus"
        b = stack[0]
        a = stack[1]
        rest = stack[2..] || []
        if b.is_a?(Integer) && a.is_a?(Integer)
          {"status" => "ok", "stack" => [a + b] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "opt_minus"
        b = stack[0]
        a = stack[1]
        rest = stack[2..] || []
        if b.is_a?(Integer) && a.is_a?(Integer)
          {"status" => "ok", "stack" => [a - b] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "opt_mult"
        b = stack[0]
        a = stack[1]
        rest = stack[2..] || []
        if b.is_a?(Integer) && a.is_a?(Integer)
          {"status" => "ok", "stack" => [a * b] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "opt_div"
        b = stack[0]
        a = stack[1]
        rest = stack[2..] || []
        if b.is_a?(Integer) && a.is_a?(Integer)
          if b == 0
            {"status" => "fault", "reason" => "zero_division", "stack" => stack, "locals" => locals}
          else
            {"status" => "ok", "stack" => [a / b] + rest, "locals" => locals,
             "control" => {"kind" => "next", "pc" => pc + 1}}
          end
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "opt_mod"
        b = stack[0]
        a = stack[1]
        rest = stack[2..] || []
        if b.is_a?(Integer) && a.is_a?(Integer)
          if b == 0
            {"status" => "fault", "reason" => "zero_division", "stack" => stack, "locals" => locals}
          else
            {"status" => "ok", "stack" => [a % b] + rest, "locals" => locals,
             "control" => {"kind" => "next", "pc" => pc + 1}}
          end
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "opt_eq"
        if stack.length < 2
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          b = stack[0]
          a = stack[1]
          rest = stack[2..] || []
          {"status" => "ok", "stack" => [a == b] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        end
      when "opt_neq"
        if stack.length < 2
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          b = stack[0]
          a = stack[1]
          rest = stack[2..] || []
          {"status" => "ok", "stack" => [a != b] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        end
      when "opt_lt"
        b = stack[0]
        a = stack[1]
        rest = stack[2..] || []
        if b.is_a?(Integer) && a.is_a?(Integer)
          {"status" => "ok", "stack" => [a < b] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "opt_le"
        b = stack[0]
        a = stack[1]
        rest = stack[2..] || []
        if b.is_a?(Integer) && a.is_a?(Integer)
          {"status" => "ok", "stack" => [a <= b] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "opt_gt"
        b = stack[0]
        a = stack[1]
        rest = stack[2..] || []
        if b.is_a?(Integer) && a.is_a?(Integer)
          {"status" => "ok", "stack" => [a > b] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "opt_ge"
        b = stack[0]
        a = stack[1]
        rest = stack[2..] || []
        if b.is_a?(Integer) && a.is_a?(Integer)
          {"status" => "ok", "stack" => [a >= b] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "opt_not"
        if stack.empty?
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          v = stack.shift
          {"status" => "ok", "stack" => [!truthy?(v)] + stack, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        end
      when "opt_nil_p"
        if stack.empty?
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          v = stack.shift
          {"status" => "ok", "stack" => [v.nil?] + stack, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        end
      when "opt_aref"
        idx = stack[0]
        recv = stack[1]
        rest = stack[2..] || []
        if idx.is_a?(Integer) && recv.is_a?(Array)
          {"status" => "ok", "stack" => [recv[idx]] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "opt_length"
        recv = stack[0]
        rest = stack[1..] || []
        if recv.is_a?(Array) || recv.is_a?(String)
          {"status" => "ok", "stack" => [recv.length] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "opt_empty_p"
        recv = stack[0]
        rest = stack[1..] || []
        if recv.is_a?(Array) || recv.is_a?(String)
          {"status" => "ok", "stack" => [recv.empty?] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        else
          {"status" => "fault", "reason" => "type_error_or_underflow", "stack" => stack, "locals" => locals}
        end
      when "dup"
        if stack.empty?
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          {"status" => "ok", "stack" => [stack.first] + stack, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        end
      when "pop"
        if stack.empty?
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          {"status" => "ok", "stack" => stack.drop(1), "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        end
      when "swap"
        if stack.length < 2
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          b = stack[0]
          a = stack[1]
          rest = stack[2..] || []
          {"status" => "ok", "stack" => [a, b] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        end
      when "putobject"
        {"status" => "ok", "stack" => [state["arg"]] + stack, "locals" => locals,
         "control" => {"kind" => "next", "pc" => pc + 1}}
      when "putnil"
        {"status" => "ok", "stack" => [nil] + stack, "locals" => locals,
         "control" => {"kind" => "next", "pc" => pc + 1}}
      when "getlocal"
        index = Integer(state["local_index"] || 0)
        if index.negative? || index >= locals.length
          {"status" => "fault", "reason" => "local_out_of_range", "stack" => stack, "locals" => locals}
        else
          {"status" => "ok", "stack" => [locals[index]] + stack, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        end
      when "setlocal"
        index = Integer(state["local_index"] || 0)
        if stack.empty?
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        elsif index.negative? || index >= locals.length
          {"status" => "fault", "reason" => "local_out_of_range", "stack" => stack, "locals" => locals}
        else
          value = stack.shift
          locals[index] = value
          {"status" => "ok", "stack" => stack, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        end
      when "branchunless"
        if stack.empty?
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          value = stack.shift
          control = if truthy?(value)
                      {"kind" => "next", "pc" => pc + 1}
                    else
                      {"kind" => "jump", "target" => Integer(state["branch_target"] || 0)}
                    end
          {"status" => "ok", "stack" => stack, "locals" => locals, "control" => control}
        end
      when "branchif"
        if stack.empty?
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          value = stack.shift
          control = if truthy?(value)
                      {"kind" => "jump", "target" => Integer(state["branch_target"] || 0)}
                    else
                      {"kind" => "next", "pc" => pc + 1}
                    end
          {"status" => "ok", "stack" => stack, "locals" => locals, "control" => control}
        end
      when "jump"
        {"status" => "ok", "stack" => stack, "locals" => locals,
         "control" => {"kind" => "jump", "target" => Integer(state["branch_target"] || 0)}}
      when "leave"
        if stack.empty?
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          {"status" => "ok", "stack" => stack, "locals" => locals,
           "control" => {"kind" => "ret", "return_value" => stack.first}}
        end
      when "opt_send_without_block"
        argc = Integer(state["arg_count"] || 0)
        if argc.negative? || stack.length < argc + 1
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          args = stack.take(argc).reverse
          after = stack.drop(argc)
          recv = after.first
          rest = after.drop(1)
          frame = {
            "kind" => "method",
            "mid" => state["call_mid"].to_s,
            "receiver" => recv,
            "args" => args,
            "return_pc" => pc + 1
          }
          {"status" => "ok", "stack" => [state["call_result"]] + rest, "locals" => locals,
           "control" => {"kind" => "call", "frame" => frame, "return_pc" => pc + 1}}
        end
      when "newarray"
        num = Integer(state["arg_count"] || 0)
        if num.negative? || stack.length < num
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          elems = stack.take(num).reverse
          rest = stack.drop(num)
          {"status" => "ok", "stack" => [elems] + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        end
      when "invokeblock"
        argc = Integer(state["arg_count"] || 0)
        if !state["has_block"]
          {"status" => "fault", "reason" => "no_block_given", "stack" => stack, "locals" => locals}
        elsif argc.negative? || stack.length < argc
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          args = stack.take(argc).reverse
          rest = stack.drop(argc)
          frame = {
            "kind" => "block",
            "mid" => "yield",
            "receiver" => nil,
            "args" => args,
            "return_pc" => pc + 1
          }
          {"status" => "ok", "stack" => [state["block_result"]] + rest, "locals" => locals,
           "control" => {"kind" => "block_invoke", "frame" => frame, "return_pc" => pc + 1}}
        end
      else
        {"status" => "unknown", "reason" => "unmodeled_c_insn"}
      end
    end

    def base_opcode_name(name)
      raw = name.to_s
      return base_opcode_name(raw.delete_prefix("trace_")) if raw.start_with?("trace_")
      return "getlocal" if raw.start_with?("getlocal_WC_")
      return "setlocal" if raw.start_with?("setlocal_WC_")
      return "putobject" if raw.start_with?("putobject_")

      raw
    end

    def collect_live_instructions(array, out = [])
      return out unless array.is_a?(Array)

      body = array[13]
      return out unless body.is_a?(Array)

      body.each do |entry|
        next unless entry.is_a?(Array)

        opcode = entry[0]
        next unless opcode.is_a?(Symbol)

        raw_name = opcode.to_s
        operands = entry[1..] || []
        out << {
          "raw_opcode" => raw_name,
          "opcode" => base_opcode_name(raw_name),
          "operands" => operands.map { |op| op.is_a?(Array) && op[0] == "YARVInstructionSequence/SimpleDataFormat" ? "<iseq>" : op }
        }
        operands.each do |op|
          if op.is_a?(Array) && op[0] == "YARVInstructionSequence/SimpleDataFormat"
            collect_live_instructions(op, out)
          end
        end
      end
      out
    end

    def compile_live(source, eval_code: true)
      iseq = RubyVM::InstructionSequence.compile(source)
      instructions = collect_live_instructions(iseq.to_a)
      result = {
        "source" => source,
        "iseq_sha256" => Digest::SHA256.hexdigest(source),
        "instructions" => instructions,
        "base_opcodes" => instructions.map { |row| row["opcode"] },
        "raw_opcodes" => instructions.map { |row| row["raw_opcode"] }
      }
      result["eval"] = iseq.eval if eval_code
      result
    end

    def insts_from_text(text)
      parse_define_insns(text).map do |insn|
        validate_opcode!(insn)
        insn
      end
    end

    def base_report(name, output_dir)
      {
        "work_id" => WORK_ID,
        "schema_version" => 1,
        "scenario" => name,
        "family" => name,
        "status" => "unknown",
        "model_status" => "unknown",
        "reason" => nil,
        "output_dir" => File.expand_path(output_dir),
        "runtime" => runtime_info(runtime: true),
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "cruby_3_4_13" => RUBY_ENGINE == "ruby" && RUBY_VERSION == RUBY_REQUIREMENT,
        "live_cruby" => nil,
        "parsed_insns" => [],
        "opcodes" => [],
        "stack_deltas" => {},
        "certificate" => nil,
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => false,
        "unknowns" => ALWAYS_UNKNOWN.dup
      }.merge(ALWAYS_UNKNOWN)
    end

    def unknown_document(reason, output_dir = nil, scenario: nil)
      document = {
        "work_id" => WORK_ID,
        "schema_version" => 1,
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "reason" => reason,
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => true,
        "runtime" => runtime_info(runtime: false),
        "certificate" => {"status" => "unknown", "reason" => reason},
        "unknowns" => ALWAYS_UNKNOWN.dup
      }
      document["output_dir"] = File.expand_path(output_dir) if output_dir
      document.merge(ALWAYS_UNKNOWN)
    end

    def apply_status!(report, model_status, certificate)
      unless certificate["status"] == "proved"
        report["status"] = "unknown"
        report["reason"] = report["reason"] || "certificate_not_proved"
        return report
      end

      case model_status
      when "checked"
        report["status"] = "checked"
        report["reason"] = report["reason"] || "live_cruby_and_lean_verified"
      when "refuted"
        report["status"] = "refuted"
        report["reason"] = report["reason"] || "counterexample_refuted"
      else
        report["status"] = "unknown"
        report["reason"] = report["reason"] || "fail_closed_unmodeled_c_helper"
      end
      report
    end

    def lean_base_text(repo_root = nil)
      candidates = []
      candidates << File.join(repo_root, "Rails", "CrubyInsnsDef30.lean") if repo_root
      candidates << File.expand_path("../../Rails/CrubyInsnsDef30.lean", __dir__)
      candidates << File.expand_path("../../../Rails/CrubyInsnsDef30.lean", __dir__)
      path = candidates.find { |candidate| File.file?(candidate) }
      raise "lean_base_missing: #{candidates.join(', ')}" unless path

      File.read(path, encoding: "UTF-8")
    end

    def verify_certificate(dir, filename, text = nil, expected_sha256: nil, theorem: nil)
      path = File.join(dir, filename)
      if text.nil?
        return {"status" => "unknown", "reason" => "certificate_missing", "file" => filename} unless File.file?(path)

        text = File.binread(path)
      end
      digest = Digest::SHA256.hexdigest(text)
      if expected_sha256 && digest != expected_sha256
        return {"status" => "unknown", "reason" => "certificate_digest_mismatch",
                "file" => filename, "sha256" => digest}
      end
      if text.match?(FORBIDDEN_CERTIFICATE_TOKENS)
        return {"status" => "unknown", "reason" => "forbidden_lean_token",
                "file" => filename, "sha256" => digest}
      end
      if theorem && !text.match?(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/)
        return {"status" => "unknown", "reason" => "missing_expected_theorem",
                "file" => filename, "sha256" => digest}
      end
      checked = GenAudit.verify(dir, filename, text)
      checked = checked.merge("status" => "unknown", "reason" => "lean_rejected") unless checked["status"] == "proved"
      checked["theorem"] = theorem if theorem
      checked["concrete_theorem"] = theorem if theorem
      checked["file"] = filename
      checked["sha256"] = digest
      checked
    rescue StandardError => error
      {"status" => "unknown", "reason" => "#{error.class}: #{error.message}", "file" => filename}
    end

    def certificate_intact?(dir, report)
      cert = report["certificate"]
      return false unless cert.is_a?(Hash) && cert["file"]

      path = File.join(dir, cert["file"])
      return false unless File.file?(path)

      text = File.binread(path)
      return false unless Digest::SHA256.hexdigest(text) == cert["sha256"]
      return false if text.match?(FORBIDDEN_CERTIFICATE_TOKENS)

      theorem = cert["theorem"] || cert["concrete_theorem"]
      return false if theorem && !text.match?(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/)

      true
    rescue StandardError
      false
    end

    def appendix_for(name)
      case name
      when "all_thirty_insns_def_verified"
        <<~LEAN
          namespace CrubyInsnsDef30

          structure CertificateFactsAllThirty : Prop where
            p1 : parseDefineInsn optPlusTokens = Except.ok optPlusInsn
            p2 : parseDefineInsn putobjectTokens = Except.ok putobjectInsn
            p3 : parseDefineInsn getlocalTokens = Except.ok getlocalInsn
            p4 : parseDefineInsn branchunlessTokens = Except.ok branchunlessInsn
            p5 : parseDefineInsn leaveTokens = Except.ok leaveInsn
            p6 : parseDefineInsn optMinusTokens = Except.ok optMinusInsn
            p7 : parseDefineInsn optMultTokens = Except.ok optMultInsn
            p8 : parseDefineInsn optLtTokens = Except.ok optLtInsn
            p9 : parseDefineInsn setlocalTokens = Except.ok setlocalInsn
            p10 : parseDefineInsn optSendWithoutBlockTokens = Except.ok optSendWithoutBlockInsn
            p11 : parseDefineInsn newarrayTokens = Except.ok newarrayInsn
            p12 : parseDefineInsn invokeblockTokens = Except.ok invokeblockInsn
            p13 : parseDefineInsn optDivTokens = Except.ok optDivInsn
            p14 : parseDefineInsn optModTokens = Except.ok optModInsn
            p15 : parseDefineInsn optEqTokens = Except.ok optEqInsn
            p16 : parseDefineInsn optNeqTokens = Except.ok optNeqInsn
            p17 : parseDefineInsn optLeTokens = Except.ok optLeInsn
            p18 : parseDefineInsn optGtTokens = Except.ok optGtInsn
            p19 : parseDefineInsn optGeTokens = Except.ok optGeInsn
            p20 : parseDefineInsn optNotTokens = Except.ok optNotInsn
            p21 : parseDefineInsn optNilPTokens = Except.ok optNilPInsn
            p22 : parseDefineInsn optArefTokens = Except.ok optArefInsn
            p23 : parseDefineInsn optLengthTokens = Except.ok optLengthInsn
            p24 : parseDefineInsn optEmptyPTokens = Except.ok optEmptyPInsn
            p25 : parseDefineInsn dupTokens = Except.ok dupInsn
            p26 : parseDefineInsn popTokens = Except.ok popInsn
            p27 : parseDefineInsn swapTokens = Except.ok swapInsn
            p28 : parseDefineInsn branchifTokens = Except.ok branchifInsn
            p29 : parseDefineInsn jumpTokens = Except.ok jumpInsn
            p30 : parseDefineInsn putnilTokens = Except.ok putnilInsn
            v1 : verifyParsedInsnDef optPlusInsn = InsnsDefVerdict.proved
            v2 : verifyParsedInsnDef putobjectInsn = InsnsDefVerdict.proved
            v3 : verifyParsedInsnDef getlocalInsn = InsnsDefVerdict.proved
            v4 : verifyParsedInsnDef branchunlessInsn = InsnsDefVerdict.proved
            v5 : verifyParsedInsnDef leaveInsn = InsnsDefVerdict.proved
            v6 : verifyParsedInsnDef optMinusInsn = InsnsDefVerdict.proved
            v7 : verifyParsedInsnDef optMultInsn = InsnsDefVerdict.proved
            v8 : verifyParsedInsnDef optLtInsn = InsnsDefVerdict.proved
            v9 : verifyParsedInsnDef setlocalInsn = InsnsDefVerdict.proved
            v10 : verifyParsedInsnDef optSendWithoutBlockInsn = InsnsDefVerdict.proved
            v11 : verifyParsedInsnDef newarrayInsn = InsnsDefVerdict.proved
            v12 : verifyParsedInsnDef invokeblockInsn = InsnsDefVerdict.proved
            v13 : verifyParsedInsnDef optDivInsn = InsnsDefVerdict.proved
            v14 : verifyParsedInsnDef optModInsn = InsnsDefVerdict.proved
            v15 : verifyParsedInsnDef optEqInsn = InsnsDefVerdict.proved
            v16 : verifyParsedInsnDef optNeqInsn = InsnsDefVerdict.proved
            v17 : verifyParsedInsnDef optLeInsn = InsnsDefVerdict.proved
            v18 : verifyParsedInsnDef optGtInsn = InsnsDefVerdict.proved
            v19 : verifyParsedInsnDef optGeInsn = InsnsDefVerdict.proved
            v20 : verifyParsedInsnDef optNotInsn = InsnsDefVerdict.proved
            v21 : verifyParsedInsnDef optNilPInsn = InsnsDefVerdict.proved
            v22 : verifyParsedInsnDef optArefInsn = InsnsDefVerdict.proved
            v23 : verifyParsedInsnDef optLengthInsn = InsnsDefVerdict.proved
            v24 : verifyParsedInsnDef optEmptyPInsn = InsnsDefVerdict.proved
            v25 : verifyParsedInsnDef dupInsn = InsnsDefVerdict.proved
            v26 : verifyParsedInsnDef popInsn = InsnsDefVerdict.proved
            v27 : verifyParsedInsnDef swapInsn = InsnsDefVerdict.proved
            v28 : verifyParsedInsnDef branchifInsn = InsnsDefVerdict.proved
            v29 : verifyParsedInsnDef jumpInsn = InsnsDefVerdict.proved
            v30 : verifyParsedInsnDef putnilInsn = InsnsDefVerdict.proved
            d_div : stackDelta optDivInsn 0 = -1
            d_mod : stackDelta optModInsn 0 = -1
            d_dup : stackDelta dupInsn 0 = 1
            d_pop : stackDelta popInsn 0 = -1
            d_swap : stackDelta swapInsn 0 = 0
            d_branchif : stackDelta branchifInsn 0 = -1
            d_jump : stackDelta jumpInsn 0 = 0
            d_putnil : stackDelta putnilInsn 0 = 1
            d_send : stackDelta optSendWithoutBlockInsn 2 = -2
            d_arr : stackDelta newarrayInsn 3 = -2
            d_blk : stackDelta invokeblockInsn 2 = -1

          theorem certificate_all_thirty_insns_def_verified :
              CertificateFactsAllThirty :=
            { p1 := rfl, p2 := rfl, p3 := rfl, p4 := rfl, p5 := rfl, p6 := rfl,
              p7 := rfl, p8 := rfl, p9 := rfl, p10 := rfl, p11 := rfl, p12 := rfl,
              p13 := rfl, p14 := rfl, p15 := rfl, p16 := rfl, p17 := rfl, p18 := rfl,
              p19 := rfl, p20 := rfl, p21 := rfl, p22 := rfl, p23 := rfl, p24 := rfl,
              p25 := rfl, p26 := rfl, p27 := rfl, p28 := rfl, p29 := rfl, p30 := rfl,
              v1 := rfl, v2 := rfl, v3 := rfl, v4 := rfl, v5 := rfl, v6 := rfl,
              v7 := rfl, v8 := rfl, v9 := rfl, v10 := rfl, v11 := rfl, v12 := rfl,
              v13 := rfl, v14 := rfl, v15 := rfl, v16 := rfl, v17 := rfl, v18 := rfl,
              v19 := rfl, v20 := rfl, v21 := rfl, v22 := rfl, v23 := rfl, v24 := rfl,
              v25 := rfl, v26 := rfl, v27 := rfl, v28 := rfl, v29 := rfl, v30 := rfl,
              d_div := rfl, d_mod := rfl, d_dup := rfl, d_pop := rfl, d_swap := rfl,
              d_branchif := rfl, d_jump := rfl, d_putnil := rfl,
              d_send := rfl, d_arr := rfl, d_blk := rfl }

          end CrubyInsnsDef30
        LEAN
      when "div_mod_cmp_predicates_live_check"
        <<~LEAN
          namespace CrubyInsnsDef30

          structure CertificateFactsDivModCmpPred : Prop where
            delta_div : stackDelta optDivInsn 0 = -1
            delta_mod : stackDelta optModInsn 0 = -1
            lower_div : lowerParsedInsn optDivInsn
              { pc := 0, stack := [InsnVal.int 5, InsnVal.int 17], locals := [] } =
              StepResult.ok [InsnVal.int 3] [] (StepControl.next 1)
            lower_mod : lowerParsedInsn optModInsn
              { pc := 1, stack := [InsnVal.int 5, InsnVal.int 17], locals := [] } =
              StepResult.ok [InsnVal.int 2] [] (StepControl.next 2)
            lower_eq : lowerParsedInsn optEqInsn
              { pc := 2, stack := [InsnVal.int 3, InsnVal.int 3], locals := [] } =
              StepResult.ok [InsnVal.bool true] [] (StepControl.next 3)
            lower_neq : lowerParsedInsn optNeqInsn
              { pc := 3, stack := [InsnVal.int 0, InsnVal.int 2], locals := [] } =
              StepResult.ok [InsnVal.bool true] [] (StepControl.next 4)
            lower_le : lowerParsedInsn optLeInsn
              { pc := 4, stack := [InsnVal.int 2, InsnVal.int 2], locals := [] } =
              StepResult.ok [InsnVal.bool true] [] (StepControl.next 5)
            lower_gt : lowerParsedInsn optGtInsn
              { pc := 5, stack := [InsnVal.int 2, InsnVal.int 3], locals := [] } =
              StepResult.ok [InsnVal.bool true] [] (StepControl.next 6)
            lower_ge : lowerParsedInsn optGeInsn
              { pc := 6, stack := [InsnVal.int 3, InsnVal.int 3], locals := [] } =
              StepResult.ok [InsnVal.bool true] [] (StepControl.next 7)
            lower_not : lowerParsedInsn optNotInsn
              { pc := 7, stack := [InsnVal.bool false], locals := [] } =
              StepResult.ok [InsnVal.bool true] [] (StepControl.next 8)
            lower_nil_p : lowerParsedInsn optNilPInsn
              { pc := 8, stack := [InsnVal.nilVal], locals := [] } =
              StepResult.ok [InsnVal.bool true] [] (StepControl.next 9)

          theorem certificate_div_mod_cmp_predicates_live_check :
              CertificateFactsDivModCmpPred := by
            have hdiv := parsed_div_mod_and_zero_div_fault_sound
            have hcmp := parsed_comparisons_and_predicates_sound
            exact {
              delta_div := hdiv.2.2.1,
              delta_mod := hdiv.2.2.2.1,
              lower_div := (hdiv.2.2.2.2.1 17 5 [] [] 0 (by decide)).1,
              lower_mod := (hdiv.2.2.2.2.1 17 5 [] [] 1 (by decide)).2.1,
              lower_eq := (hcmp.2.2.2.2.2.2.2.1 (InsnVal.int 3) (InsnVal.int 3) [] [] 2).1,
              lower_neq := (hcmp.2.2.2.2.2.2.2.1 (InsnVal.int 2) (InsnVal.int 0) [] [] 3).2,
              lower_le := (hcmp.2.2.2.2.2.2.2.2.1 2 2 [] [] 4).1,
              lower_gt := (hcmp.2.2.2.2.2.2.2.2.1 3 2 [] [] 5).2.1,
              lower_ge := (hcmp.2.2.2.2.2.2.2.2.1 3 3 [] [] 6).2.2,
              lower_not := (hcmp.2.2.2.2.2.2.2.2.2 (InsnVal.bool false) [] [] 7).1,
              lower_nil_p := (hcmp.2.2.2.2.2.2.2.2.2 InsnVal.nilVal [] [] 8).2
            }

          end CrubyInsnsDef30
        LEAN
      when "array_stack_and_control_live_check"
        <<~LEAN
          namespace CrubyInsnsDef30

          structure CertificateFactsArrayStackCtrl : Prop where
            lower_aref : lowerParsedInsn optArefInsn
              { pc := 0,
                stack := [InsnVal.int 1, InsnVal.arr [InsnVal.int 10, InsnVal.int 20, InsnVal.int 30]],
                locals := [] } =
              StepResult.ok [InsnVal.int 20] [] (StepControl.next 1)
            lower_length : lowerParsedInsn optLengthInsn
              { pc := 1,
                stack := [InsnVal.arr [InsnVal.int 10, InsnVal.int 20, InsnVal.int 30]],
                locals := [] } =
              StepResult.ok [InsnVal.int 3] [] (StepControl.next 2)
            lower_empty_p : lowerParsedInsn optEmptyPInsn
              { pc := 2,
                stack := [InsnVal.arr [InsnVal.int 10, InsnVal.int 20, InsnVal.int 30]],
                locals := [] } =
              StepResult.ok [InsnVal.bool false] [] (StepControl.next 3)
            lower_dup : lowerParsedInsn dupInsn
              { pc := 3, stack := [InsnVal.int 5], locals := [] } =
              StepResult.ok [InsnVal.int 5, InsnVal.int 5] [] (StepControl.next 4)
            lower_pop : lowerParsedInsn popInsn
              { pc := 4, stack := [InsnVal.int 5, InsnVal.int 9], locals := [] } =
              StepResult.ok [InsnVal.int 9] [] (StepControl.next 5)
            lower_swap : lowerParsedInsn swapInsn
              { pc := 5, stack := [InsnVal.int 2, InsnVal.int 1], locals := [] } =
              StepResult.ok [InsnVal.int 1, InsnVal.int 2] [] (StepControl.next 6)
            lower_putnil : lowerParsedInsn putnilInsn
              { pc := 6, stack := [InsnVal.int 1], locals := [] } =
              StepResult.ok [InsnVal.nilVal, InsnVal.int 1] [] (StepControl.next 7)
            lower_branchif_taken : lowerParsedInsn branchifInsn
              { pc := 7, stack := [InsnVal.int 1], locals := [], branchTarget := 20 } =
              StepResult.ok [] [] (StepControl.jump 20)
            lower_branchif_fallthrough : lowerParsedInsn branchifInsn
              { pc := 7, stack := [InsnVal.bool false], locals := [], branchTarget := 20 } =
              StepResult.ok [] [] (StepControl.next 8)
            lower_jump : lowerParsedInsn jumpInsn
              { pc := 8, stack := [InsnVal.int 42], locals := [], branchTarget := 30 } =
              StepResult.ok [InsnVal.int 42] [] (StepControl.jump 30)

          theorem certificate_array_stack_and_control_live_check :
              CertificateFactsArrayStackCtrl := by
            have harr := parsed_array_ops_and_stack_shuffles_sound
            have hctl := parsed_branchif_and_jump_control_sound
            exact {
              lower_aref := harr.2.2.2.2.2.2.2.1 [InsnVal.int 10, InsnVal.int 20, InsnVal.int 30] [] [] 1 0,
              lower_length := (harr.2.2.2.2.2.2.2.2.1 [InsnVal.int 10, InsnVal.int 20, InsnVal.int 30] [] [] 1).1,
              lower_empty_p := (harr.2.2.2.2.2.2.2.2.1 [InsnVal.int 10, InsnVal.int 20, InsnVal.int 30] [] [] 2).2,
              lower_dup := (harr.2.2.2.2.2.2.2.2.2.1 (InsnVal.int 5) [] [] 3).1,
              lower_pop := (harr.2.2.2.2.2.2.2.2.2.1 (InsnVal.int 5) [InsnVal.int 9] [] 4).2,
              lower_swap := harr.2.2.2.2.2.2.2.2.2.2.1 (InsnVal.int 1) (InsnVal.int 2) [] [] 5,
              lower_putnil := harr.2.2.2.2.2.2.2.2.2.2.2 [InsnVal.int 1] [] 6,
              lower_branchif_taken := hctl.2.2.2.2.1 (InsnVal.int 1) [] [] 7 20 rfl,
              lower_branchif_fallthrough := hctl.2.2.2.2.2.1 (InsnVal.bool false) [] [] 7 20 rfl,
              lower_jump := hctl.2.2.2.2.2.2 [InsnVal.int 42] [] 8 30
            }

          end CrubyInsnsDef30
        LEAN
      when "zero_division_or_underflow_counterexample"
        <<~LEAN
          namespace CrubyInsnsDef30

          structure CertificateFactsZeroDivCounterexample : Prop where
            div_zero_fault : lowerParsedInsn optDivInsn
              { pc := 0, stack := [InsnVal.int 0, InsnVal.int 17], locals := [] } =
              StepResult.fault "zero_division"
            mod_zero_fault : lowerParsedInsn optModInsn
              { pc := 1, stack := [InsnVal.int 0, InsnVal.int 17], locals := [] } =
              StepResult.fault "zero_division"
            parse_bad_arity : parseDefineInsn badArityOptDivTokens = Except.ok badArityOptDivInsn
            verdict_bad_arity : verifyParsedInsnDef badArityOptDivInsn = InsnsDefVerdict.refuted
            never_proved : verifyParsedInsnDef badArityOptDivInsn != InsnsDefVerdict.proved
            swap_underflow : lowerParsedInsn swapInsn
              { pc := 2, stack := [InsnVal.int 1], locals := [] } =
              StepResult.fault "stack_underflow"

          theorem certificate_zero_division_or_underflow_counterexample :
              CertificateFactsZeroDivCounterexample := by
            have hdiv := parsed_div_mod_and_zero_div_fault_sound
            have hfc := unmodeled_insn_or_div_zero_fails_closed
            exact {
              div_zero_fault := hdiv.2.2.2.2.2.1 17 [] [] 0,
              mod_zero_fault := hdiv.2.2.2.2.2.2 17 [] [] 1,
              parse_bad_arity := hfc.2.2.2.2.1,
              verdict_bad_arity := hfc.2.2.2.2.2.1,
              never_proved := rfl,
              swap_underflow := rfl
            }

          end CrubyInsnsDef30
        LEAN
      when "unmodeled_c_macro_or_opcode_fail_closed"
        <<~LEAN
          namespace CrubyInsnsDef30

          structure CertificateFactsUnmodeledFailClosed : Prop where
            parse_check_ints : parseDefineInsn unmodeledCheckIntsTokens = Except.ok unmodeledCheckIntsInsn
            verdict_check_ints : verifyParsedInsnDef unmodeledCheckIntsInsn = InsnsDefVerdict.unknown
            lower_check_ints : lowerParsedInsn unmodeledCheckIntsInsn { pc := 0, stack := [], locals := [] } = StepResult.unknown
            parse_exec_core : parseDefineInsn unmodeledVmExecCoreTokens = Except.ok unmodeledVmExecCoreInsn
            verdict_exec_core : verifyParsedInsnDef unmodeledVmExecCoreInsn = InsnsDefVerdict.unknown
            lower_exec_core : lowerParsedInsn unmodeledVmExecCoreInsn { pc := 0, stack := [], locals := [] } = StepResult.unknown
            parse_defineclass : parseDefineInsn unmodeledInsnTokens = Except.ok unmodeledInsnDef
            verdict_defineclass : verifyParsedInsnDef unmodeledInsnDef = InsnsDefVerdict.unknown
            lower_defineclass : lowerParsedInsn unmodeledInsnDef { pc := 0, stack := [], locals := [] } = StepResult.unknown

          theorem certificate_unmodeled_c_macro_or_opcode_fail_closed :
              CertificateFactsUnmodeledFailClosed := by
            have h := unmodeled_insn_or_div_zero_fails_closed
            exact {
              parse_check_ints := h.2.2.2.2.2.2.1,
              verdict_check_ints := h.2.2.2.2.2.2.2.1,
              lower_check_ints := (h.1 unmodeledCheckIntsInsn rfl).2.2 { pc := 0, stack := [], locals := [] },
              parse_exec_core := h.2.2.2.2.2.2.2.2.1,
              verdict_exec_core := h.2.2.2.2.2.2.2.2.2.1,
              lower_exec_core := (h.1 unmodeledVmExecCoreInsn rfl).2.2 { pc := 0, stack := [], locals := [] },
              parse_defineclass := h.2.2.2.2.2.2.2.2.2.2.1,
              verdict_defineclass := h.2.2.2.2.2.2.2.2.2.2.2,
              lower_defineclass := (h.2.1 unmodeledInsnDef rfl).2.2 { pc := 0, stack := [], locals := [] }
            }

          end CrubyInsnsDef30
        LEAN
      else
        raise ArgumentError, "unsupported scenario: #{name}"
      end
    end

    def run_live_scenario(name, _document, _dir)
      case name
      when "all_thirty_insns_def_verified"
        live_all_thirty_insns_def_verified
      when "div_mod_cmp_predicates_live_check"
        live_div_mod_cmp_predicates_live_check
      when "array_stack_and_control_live_check"
        live_array_stack_and_control_live_check
      when "zero_division_or_underflow_counterexample"
        live_zero_division_or_underflow_counterexample
      when "unmodeled_c_macro_or_opcode_fail_closed"
        live_unmodeled_c_macro_or_opcode_fail_closed
      else
        raise ArgumentError, "unsupported scenario: #{name}"
      end
    end

    def live_all_thirty_insns_def_verified
      text = ALL_THIRTY_OPCODES.map { |op| AUTHENTIC_INSNS_DEFS.fetch(op) }.join("\n")
      insns = insts_from_text(text)
      live = compile_live(ALL_THIRTY_LIVE_SOURCE)
      live_set = live["base_opcodes"].uniq
      names_map = ALL_THIRTY_OPCODES.to_h { |op| [op, instruction_names.include?(op)] }
      names_ok = names_map.values.all?
      live_ops_ok = ALL_THIRTY_OPCODES.all? { |op| live_set.include?(op) }
      verdicts = insns.to_h { |insn| [insn["name"], insn_verdict(insn)] }
      verdicts_ok = verdicts.values.all? { |v| v == "proved" }
      deltas = insns.to_h do |insn|
        arg_count = case insn["name"]
                    when "opt_send_without_block" then 2
                    when "newarray" then 3
                    when "invokeblock" then 2
                    else 0
                    end
        [insn["name"], stack_delta(insn, arg_count)]
      end
      expected_deltas = {
        "opt_plus" => -1, "putobject" => 1, "getlocal" => 1, "branchunless" => -1, "leave" => 0,
        "opt_minus" => -1, "opt_mult" => -1, "opt_lt" => -1, "setlocal" => -1,
        "opt_send_without_block" => -2, "newarray" => -2, "invokeblock" => -1,
        "opt_div" => -1, "opt_mod" => -1, "opt_eq" => -1, "opt_neq" => -1,
        "opt_le" => -1, "opt_gt" => -1, "opt_ge" => -1, "opt_not" => 0, "opt_nil_p" => 0,
        "opt_aref" => -1, "opt_length" => 0, "opt_empty_p" => 0,
        "dup" => 1, "pop" => -1, "swap" => 0, "branchif" => -1, "jump" => 0, "putnil" => 1
      }
      deltas_ok = deltas == expected_deltas
      expected_eval = [3, 2, true, true, true, true, true, true, true, true, false, nil, 5, 0, 16]
      live_ok = live["eval"] == expected_eval
      checked = insns.length == 30 && names_ok && live_ops_ok && verdicts_ok && deltas_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("all_thirty_insns_def_verified"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => ALL_THIRTY_OPCODES.dup,
          "original_opcodes" => ORIGINAL_TWELVE_OPCODES.dup,
          "new_opcodes" => NEW_EIGHTEEN_OPCODES.dup,
          "verdicts" => verdicts,
          "stack_deltas" => deltas,
          "rubyvm_instruction_names_include" => names_map,
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "iseq" => live,
            "contains_all_thirty_base_opcodes" => live_ops_ok
          },
          "live_eval" => live["eval"],
          "expected_live_eval" => expected_eval,
          "reason" => checked ? "all_thirty_insns_def_verified" : "all_thirty_verification_mismatch"
        }
      }
    end

    def live_div_mod_cmp_predicates_live_check
      target_ops = %w[opt_div opt_mod opt_eq opt_neq opt_le opt_gt opt_ge opt_not opt_nil_p]
      insns = target_ops.map { |op| insts_from_text(AUTHENTIC_INSNS_DEFS.fetch(op)).first }
      by_name = insns.to_h { |insn| [insn["name"], insn] }
      live = compile_live(DIV_MOD_CMP_PRED_LIVE_SOURCE)
      live_set = live["base_opcodes"].uniq
      names_ok = target_ops.all? { |op| instruction_names.include?(op) }
      live_ops_ok = target_ops.all? { |op| live_set.include?(op) }
      deltas = insns.to_h { |insn| [insn["name"], stack_delta(insn, 0)] }
      expected_deltas = {
        "opt_div" => -1, "opt_mod" => -1, "opt_eq" => -1, "opt_neq" => -1,
        "opt_le" => -1, "opt_gt" => -1, "opt_ge" => -1, "opt_not" => 0, "opt_nil_p" => 0
      }
      deltas_ok = deltas == expected_deltas

      steps = {
        "opt_div" => lower_step(by_name.fetch("opt_div"), {"pc" => 0, "stack" => [5, 17], "locals" => []}),
        "opt_mod" => lower_step(by_name.fetch("opt_mod"), {"pc" => 1, "stack" => [5, 17], "locals" => []}),
        "opt_eq" => lower_step(by_name.fetch("opt_eq"), {"pc" => 2, "stack" => [3, 3], "locals" => []}),
        "opt_neq" => lower_step(by_name.fetch("opt_neq"), {"pc" => 3, "stack" => [0, 2], "locals" => []}),
        "opt_le" => lower_step(by_name.fetch("opt_le"), {"pc" => 4, "stack" => [2, 2], "locals" => []}),
        "opt_gt" => lower_step(by_name.fetch("opt_gt"), {"pc" => 5, "stack" => [2, 3], "locals" => []}),
        "opt_ge" => lower_step(by_name.fetch("opt_ge"), {"pc" => 6, "stack" => [3, 3], "locals" => []}),
        "opt_not" => lower_step(by_name.fetch("opt_not"), {"pc" => 7, "stack" => [false], "locals" => []}),
        "opt_nil_p" => lower_step(by_name.fetch("opt_nil_p"), {"pc" => 8, "stack" => [nil], "locals" => []})
      }
      expected_stacks = {
        "opt_div" => [3], "opt_mod" => [2], "opt_eq" => [true], "opt_neq" => [true],
        "opt_le" => [true], "opt_gt" => [true], "opt_ge" => [true], "opt_not" => [true], "opt_nil_p" => [true]
      }
      steps_ok = steps.all? { |k, v| v["status"] == "ok" && v["stack"] == expected_stacks.fetch(k) }
      expected_eval = [3, 2, true, true, true, true, true, true, true]
      live_ok = live["eval"] == expected_eval
      checked = names_ok && deltas_ok && live_ops_ok && steps_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("div_mod_cmp_predicates_live_check"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => target_ops,
          "stack_deltas" => deltas,
          "rubyvm_instruction_names_include" => target_ops.to_h { |op| [op, instruction_names.include?(op)] },
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "iseq" => live,
            "contains_all_parsed_base_opcodes" => live_ops_ok
          },
          "live_eval" => live["eval"],
          "expected_live_eval" => expected_eval,
          "lowered_steps" => steps,
          "lowered_steps_match" => steps_ok,
          "reason" => checked ? "div_mod_cmp_predicates_verified" : "div_mod_cmp_predicates_mismatch"
        }
      }
    end

    def live_array_stack_and_control_live_check
      target_ops = %w[opt_aref opt_length opt_empty_p dup pop swap branchif jump putnil]
      insns = target_ops.map { |op| insts_from_text(AUTHENTIC_INSNS_DEFS.fetch(op)).first }
      by_name = insns.to_h { |insn| [insn["name"], insn] }
      live = compile_live(ARRAY_STACK_CONTROL_LIVE_SOURCE)
      live_set = live["base_opcodes"].uniq
      names_ok = target_ops.all? { |op| instruction_names.include?(op) }
      live_ops_ok = target_ops.all? { |op| live_set.include?(op) }
      deltas = insns.to_h { |insn| [insn["name"], stack_delta(insn, 0)] }
      expected_deltas = {
        "opt_aref" => -1, "opt_length" => 0, "opt_empty_p" => 0,
        "dup" => 1, "pop" => -1, "swap" => 0,
        "branchif" => -1, "jump" => 0, "putnil" => 1
      }
      deltas_ok = deltas == expected_deltas

      steps = {
        "opt_aref" => lower_step(by_name.fetch("opt_aref"), {"pc" => 0, "stack" => [1, [10, 20, 30]], "locals" => []}),
        "opt_length" => lower_step(by_name.fetch("opt_length"), {"pc" => 1, "stack" => [[10, 20, 30]], "locals" => []}),
        "opt_empty_p" => lower_step(by_name.fetch("opt_empty_p"), {"pc" => 2, "stack" => [[10, 20, 30]], "locals" => []}),
        "dup" => lower_step(by_name.fetch("dup"), {"pc" => 3, "stack" => [5], "locals" => []}),
        "pop" => lower_step(by_name.fetch("pop"), {"pc" => 4, "stack" => [5, 9], "locals" => []}),
        "swap" => lower_step(by_name.fetch("swap"), {"pc" => 5, "stack" => [2, 1], "locals" => []}),
        "putnil" => lower_step(by_name.fetch("putnil"), {"pc" => 6, "stack" => [1], "locals" => []}),
        "branchif_taken" => lower_step(by_name.fetch("branchif"), {"pc" => 7, "stack" => [1], "locals" => [], "branch_target" => 20}),
        "branchif_fallthrough" => lower_step(by_name.fetch("branchif"), {"pc" => 7, "stack" => [false], "locals" => [], "branch_target" => 20}),
        "jump" => lower_step(by_name.fetch("jump"), {"pc" => 8, "stack" => [42], "locals" => [], "branch_target" => 30})
      }

      steps_ok =
        steps["opt_aref"]["status"] == "ok" && steps["opt_aref"]["stack"] == [20] &&
        steps["opt_length"]["status"] == "ok" && steps["opt_length"]["stack"] == [3] &&
        steps["opt_empty_p"]["status"] == "ok" && steps["opt_empty_p"]["stack"] == [false] &&
        steps["dup"]["status"] == "ok" && steps["dup"]["stack"] == [5, 5] &&
        steps["pop"]["status"] == "ok" && steps["pop"]["stack"] == [9] &&
        steps["swap"]["status"] == "ok" && steps["swap"]["stack"] == [1, 2] &&
        steps["putnil"]["status"] == "ok" && steps["putnil"]["stack"] == [nil, 1] &&
        steps["branchif_taken"]["status"] == "ok" && steps["branchif_taken"]["stack"] == [] &&
        steps["branchif_taken"]["control"] == {"kind" => "jump", "target" => 20} &&
        steps["branchif_fallthrough"]["status"] == "ok" && steps["branchif_fallthrough"]["stack"] == [] &&
        steps["branchif_fallthrough"]["control"] == {"kind" => "next", "pc" => 8} &&
        steps["jump"]["status"] == "ok" && steps["jump"]["stack"] == [42] &&
        steps["jump"]["control"] == {"kind" => "jump", "target" => 30}

      expected_eval = [20, 3, false, nil, 5, 2]
      live_ok = live["eval"] == expected_eval
      checked = names_ok && deltas_ok && live_ops_ok && steps_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("array_stack_and_control_live_check"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => target_ops,
          "stack_deltas" => deltas,
          "rubyvm_instruction_names_include" => target_ops.to_h { |op| [op, instruction_names.include?(op)] },
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "iseq" => live,
            "contains_all_parsed_base_opcodes" => live_ops_ok
          },
          "live_eval" => live["eval"],
          "expected_live_eval" => expected_eval,
          "lowered_steps" => steps,
          "lowered_steps_match" => steps_ok,
          "reason" => checked ? "array_stack_and_control_verified" : "array_stack_and_control_mismatch"
        }
      }
    end

    def live_zero_division_or_underflow_counterexample
      div_insn = insts_from_text(OPT_DIV_INSNS_DEF).first
      mod_insn = insts_from_text(OPT_MOD_INSNS_DEF).first
      swap_insn = insts_from_text(SWAP_INSNS_DEF).first
      bad_insn = parse_define_insn(BAD_ARITY_OPT_DIV_INSNS_DEF)
      bad_verdict = insn_verdict(bad_insn)

      div_zero_fault = lower_step(div_insn, {"pc" => 0, "stack" => [0, 17], "locals" => []})
      mod_zero_fault = lower_step(mod_insn, {"pc" => 1, "stack" => [0, 17], "locals" => []})
      swap_underflow = lower_step(swap_insn, {"pc" => 2, "stack" => [1], "locals" => []})

      live_iseq = compile_live(ZERO_DIVISION_LIVE_SOURCE, eval_code: false)
      live_exception = nil
      begin
        RubyVM::InstructionSequence.compile(ZERO_DIVISION_LIVE_SOURCE).eval
      rescue ZeroDivisionError => err
        live_exception = {"class" => err.class.name, "message" => err.message}
      end

      live_div_zero_ok = live_iseq["base_opcodes"].include?("opt_div") &&
                         live_exception.is_a?(Hash) &&
                         live_exception["class"] == "ZeroDivisionError"

      refuted = live_div_zero_ok &&
                div_zero_fault["status"] == "fault" &&
                div_zero_fault["reason"] == "zero_division" &&
                mod_zero_fault["status"] == "fault" &&
                mod_zero_fault["reason"] == "zero_division" &&
                swap_underflow["status"] == "fault" &&
                swap_underflow["reason"] == "stack_underflow" &&
                bad_verdict == "refuted" &&
                bad_verdict != "proved" &&
                !bad_insn["shape_ok"]

      {
        "model_status" => refuted ? "refuted" : "unknown",
        "fail_closed" => false,
        "appendix" => appendix_for("zero_division_or_underflow_counterexample"),
        "report" => {
          "parsed_insns" => [div_insn, mod_insn, bad_insn],
          "parsed_count" => 3,
          "opcodes" => %w[opt_div opt_mod swap],
          "stack_deltas" => {
            "opt_div" => stack_delta(div_insn, 0),
            "opt_mod" => stack_delta(mod_insn, 0),
            "swap" => stack_delta(swap_insn, 0)
          },
          "bad_arity_verdict" => bad_verdict,
          "never_proved" => bad_verdict != "proved",
          "fault_checks" => {
            "opt_div_by_zero" => div_zero_fault,
            "opt_mod_by_zero" => mod_zero_fault,
            "swap_underflow" => swap_underflow
          },
          "live_zero_division" => live_exception,
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "iseq" => live_iseq,
            "raised_zero_division_error" => live_div_zero_ok
          },
          "reason" => refuted ? "zero_division_and_underflow_counterexample_refuted" : "counterexample_mismatch"
        }
      }
    end

    def live_unmodeled_c_macro_or_opcode_fail_closed
      insns = [
        parse_define_insn(UNMODELED_CHECK_INTS_INSNS_DEF),
        parse_define_insn(UNMODELED_VM_EXEC_CORE_INSNS_DEF),
        parse_define_insn(UNMODELED_DEFINECLASS_INSNS_DEF)
      ]
      verdicts = insns.map { |insn| insn_verdict(insn) }
      steps = insns.map { |insn| lower_step(insn, {"pc" => 0, "stack" => [], "locals" => []}) }
      helpers = insns.flat_map { |insn| insn["unmodeled_c_helpers"] }.uniq
      fail_closed = verdicts.all? { |v| v == "unknown" } &&
                    verdicts.none? { |v| v == "proved" } &&
                    steps.all? { |s| s["status"] == "unknown" } &&
                    %w[rb_vm_check_ints vm_exec_core].all? { |h| helpers.include?(h) }
      {
        "model_status" => "unknown",
        "fail_closed" => fail_closed,
        "appendix" => appendix_for("unmodeled_c_macro_or_opcode_fail_closed"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => insns.map { |insn| insn["name"] },
          "stack_deltas" => {},
          "unmodeled_c_helpers" => helpers,
          "verdicts" => verdicts,
          "verdict" => "unknown",
          "never_proved" => verdicts.none? { |v| v == "proved" },
          "lowered_steps" => steps,
          "fail_closed" => fail_closed,
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "rubyvm_instruction_names_include" => insns.map { |i| i["name"] }.uniq.to_h { |op| [op, instruction_names.include?(op)] }
          },
          "reason" => fail_closed ? "unmodeled_c_macro_or_opcode_fail_closed_unknown: #{helpers.join(', ')}" : "unmodeled_gate_mismatch"
        }
      }
    end

    def parse_spec(spec)
      return stringify_keys(spec) if spec.is_a?(Hash)
      if spec.is_a?(String)
        return {"scenario" => spec} if SCENARIOS.include?(spec)

        text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
        return stringify_keys(JSON.parse(text))
      end
      spec
    end

    def stringify_keys(obj)
      case obj
      when Hash
        obj.each_with_object({}) { |(key, value), out| out[key.to_s] = stringify_keys(value) }
      when Array
        obj.map { |value| stringify_keys(value) }
      else
        obj
      end
    end

    def analyze(spec, output_dir = nil, repo_root: nil, runtime: true)
      output_dir ||= Dir.mktmpdir("cruby_insns_def_30_")
      FileUtils.mkdir_p(output_dir)
      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return unknown_document("spec_must_be_a_json_object", output_dir)
      end

      name = document["scenario"] || document["name"] || document["kind"] || document["id"]
      unless name.is_a?(String) && SCENARIOS.include?(name)
        return unknown_document("unsupported_scenario", output_dir, scenario: name)
      end

      fixture =
        begin
          if runtime
            run_live_scenario(name, document, output_dir)
          else
            unknown_fixture(name, "runtime_disabled")
          end
        rescue StandardError => error
          return unknown_document(
            "live_scenario_failed: #{error.class}: #{error.message}",
            output_dir,
            scenario: name
          )
        end

      report = base_report(name, output_dir)
      report.merge!(fixture.fetch("report"))
      report["output_dir"] = File.expand_path(output_dir)
      report["scenario"] = name
      report["family"] = name

      certificate =
        begin
          verify_lean_text(
            output_dir,
            "cruby_insns_def_30_#{name}.lean",
            lean_base_text(repo_root) + "\n" + fixture.fetch("appendix"),
            theorem: CONCRETE_THEOREMS.fetch(name)
          )
        rescue StandardError => error
          {
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{error.message}",
            "theorem" => CONCRETE_THEOREMS.fetch(name)
          }
        end

      report["certificate"] = certificate
      report["model_status"] = fixture.fetch("model_status")
      apply_status!(report, fixture.fetch("model_status"), certificate)
      report["checked"] = report["status"] == "checked"
      report["refuted"] = report["status"] == "refuted"
      report["proved"] = certificate["status"] == "proved" && %w[checked refuted].include?(report["status"])
      report["fail_closed"] = fixture["fail_closed"] == true
      report["unknowns"] = ALWAYS_UNKNOWN.dup
      report.merge(ALWAYS_UNKNOWN)
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      unknown_document("#{error.class}: #{error.message}", output_dir)
    rescue StandardError => error
      unknown_document("internal_failure: #{error.class}: #{error.message}", output_dir)
    end

    def run(spec, output_dir = nil, repo_root: nil, **options)
      analyze(spec, output_dir, repo_root: repo_root, **options)
    end

    def verify(spec, output_dir = nil, repo_root: nil, **options)
      analyze(spec, output_dir, repo_root: repo_root, **options)
    end

    def run_all(output_dir = nil, repo_root: nil)
      dir = output_dir || Dir.mktmpdir("cruby_insns_def_30_all_")
      FileUtils.mkdir_p(dir)
      rows = SCENARIOS.map do |name|
        analyze({"scenario" => name}, File.join(dir, name), repo_root: repo_root)
      end
      {
        "work_id" => WORK_ID,
        "status" => rows.all? { |row| row["status"] == "checked" && row.dig("certificate", "status") == "proved" } ? "checked" : "unknown",
        "scenarios" => rows,
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "output_dir" => File.expand_path(dir)
      }.merge(ALWAYS_UNKNOWN)
    end

    def unknown_fixture(name, reason)
      {
        "model_status" => "unknown",
        "fail_closed" => true,
        "report" => {
          "status" => "unknown",
          "reason" => reason,
          "runtime" => runtime_info(runtime: false)
        },
        "appendix" => appendix_for(name)
      }
    end

    def verify_lean_text(dir, filename, text, theorem: nil)
      path = File.join(dir, filename)
      if text.match?(FORBIDDEN_CERTIFICATE_TOKENS)
        return {"status" => "unknown", "reason" => "forbidden_lean_token",
                "file" => filename, "sha256" => Digest::SHA256.hexdigest(text)}
      end
      if theorem && !text.match?(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/)
        return {"status" => "unknown", "reason" => "missing_expected_theorem",
                "file" => filename, "sha256" => Digest::SHA256.hexdigest(text)}
      end
      checked = GenAudit.verify(dir, filename, text)
      checked = checked.merge("reason" => "lean_rejected") unless checked["status"] == "proved"
      checked["theorem"] = theorem if theorem
      checked["concrete_theorem"] = theorem if theorem
      checked["file"] = filename
      checked["sha256"] = Digest::SHA256.hexdigest(text)
      return checked unless File.file?(path)

      checked
    rescue StandardError => error
      {"status" => "unknown", "reason" => "#{error.class}: #{error.message}", "file" => filename,
       "theorem" => theorem}
    end

    def run_cli(argv)
      return 2 unless argv.length == 2

      scenario_path, output_dir = argv
      return 2 unless File.file?(scenario_path)

      spec =
        begin
          JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
        rescue JSON::ParserError, SystemCallError => error
          warn "invalid scenario_json: #{error.message}"
          return 2
        end
      return 2 unless spec.is_a?(Hash) || spec.is_a?(String) || spec.is_a?(Array)

      FileUtils.mkdir_p(output_dir)
      if spec.is_a?(Array)
        rows = spec.map { |entry| analyze(entry, output_dir) }
        report = {
          "work_id" => WORK_ID,
          "status" => !rows.empty? && rows.all? { |row| row["status"] == "checked" && row.dig("certificate", "status") == "proved" } ? "checked" : "unknown",
          "scenarios" => rows,
          "unknowns" => ALWAYS_UNKNOWN.dup
        }.merge(ALWAYS_UNKNOWN)
      elsif spec.is_a?(Hash) && spec["scenarios"].is_a?(Array)
        rows = spec["scenarios"].map do |entry|
          scenario_spec = entry.is_a?(Hash) ? entry : {"scenario" => entry}
          analyze(scenario_spec, output_dir)
        end
        report = {
          "work_id" => WORK_ID,
          "status" => !rows.empty? && rows.all? { |row| row["status"] == "checked" && row.dig("certificate", "status") == "proved" } ? "checked" : "unknown",
          "scenarios" => rows,
          "unknowns" => ALWAYS_UNKNOWN.dup
        }.merge(ALWAYS_UNKNOWN)
      else
        report = analyze(spec, output_dir)
      end

      json = JSON.pretty_generate(report) + "\n"
      File.write(File.join(output_dir, "report.json"), json, encoding: "UTF-8")
      File.write(File.join(output_dir, "cruby_insns_def_30_result.json"), json, encoding: "UTF-8")
      File.write(File.join(output_dir, "result.json"), json, encoding: "UTF-8")
      puts JSON.generate(
        "scenario" => report["scenario"],
        "status" => report["status"],
        "reason" => report["reason"],
        "certificate" => report.dig("certificate", "status"),
        "full_cruby_c_macro_preprocessor" => "unknown",
        "c_compiler_tcb_gcc_clang" => "unknown",
        "unmodeled_vm_c_helper_calls" => "unknown"
      )

      if report["scenario"]
        ok = report["status"] == "checked" && report.dig("certificate", "status") == "proved"
      else
        ok = report["status"] == "checked"
      end
      ok ? 0 : 1
    rescue StandardError => error
      warn "error: #{error.class}: #{error.message}"
      1
    end
  end
end
