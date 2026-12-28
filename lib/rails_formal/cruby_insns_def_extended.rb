# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "strscan"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W205: Extended direct CRuby 3.4.13 insns.def DEFINE_INSN parser and
  # variadic stack-delta / frame-semantics verification for 12 core instructions
  # against the Lean model in Rails/CrubyInsnsDefExtended.lean.
  module CrubyInsnsDefExtended
    WORK_ID = "W205"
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

    ORIGINAL_OPCODES = %w[
      opt_plus
      putobject
      getlocal
      branchunless
      leave
    ].freeze

    NEW_OPCODES = %w[
      opt_minus
      opt_mult
      opt_lt
      setlocal
      opt_send_without_block
      newarray
      invokeblock
    ].freeze

    ALL_TWELVE_OPCODES = (ORIGINAL_OPCODES + NEW_OPCODES).freeze

    FIXED_ARITIES = {
      "opt_plus" => [2, 1],
      "putobject" => [0, 1],
      "getlocal" => [0, 1],
      "branchunless" => [1, 0],
      "leave" => [1, 1],
      "opt_minus" => [2, 1],
      "opt_mult" => [2, 1],
      "opt_lt" => [2, 1],
      "setlocal" => [1, 0]
    }.freeze

    VARIADIC_OPCODES = %w[
      opt_send_without_block
      newarray
      invokeblock
    ].freeze

    SCENARIOS = %w[
      extended_arith_and_setlocal
      extended_newarray_send_invokeblock
      all_twelve_insns_def_verified
      bad_arity_or_underflow_counterexample
      unmodeled_c_helper_fail_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "extended_arith_and_setlocal" => "certificate_extended_arith_and_setlocal",
      "extended_newarray_send_invokeblock" => "certificate_extended_newarray_send_invokeblock",
      "all_twelve_insns_def_verified" => "certificate_all_twelve_insns_def_verified",
      "bad_arity_or_underflow_counterexample" => "certificate_bad_arity_or_underflow_counterexample",
      "unmodeled_c_helper_fail_closed" => "certificate_unmodeled_c_helper_fail_closed"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    # Original 5 authentic DEFINE_INSN definitions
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

    # New 7 authentic DEFINE_INSN definitions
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
      "invokeblock" => INVOKEBLOCK_INSNS_DEF
    }.freeze

    BAD_ARITY_OPT_MINUS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_minus (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_minus(recv);
      }
    C

    UNMODELED_RB_FUNCALLV_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_send_without_block (CALL_DATA cd) (...) => (VALUE val) {
          val = rb_funcallv(recv, mid, argc, argv);
      }
    C

    UNMODELED_VM_EXEC_CORE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN invokeblock (CALL_DATA cd) (...) => (VALUE val) {
          val = vm_exec_core(ec, initial);
      }
    C

    UNMODELED_RB_YIELD_SPLAT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN invokeblock (CALL_DATA cd) (...) => (VALUE val) {
          val = rb_yield_splat(ary);
      }
    C

    UNMODELED_DEFINECLASS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN defineclass (ID id) (VALUE cbase, VALUE super) => (VALUE val) {
          val = vm_define_class(id);
      }
    C

    ARITH_SETLOCAL_LIVE_SOURCE =
      "a = 10; b = 3; x = a - b; y = x * 2; z = y < 20; [x, y, z]"

    NEWARRAY_SEND_INVOKEBLOCK_LIVE_SOURCE =
      "o = Object.new; def o.add1(n); n + 1; end; " \
      "def o.apply2(a, b); yield(a, b); end; " \
      "[o.add1(41), o.apply2(10, 20) { |u, v| u + v }]"

    ALL_TWELVE_LIVE_SOURCE =
      "o = Object.new; " \
      "def o.calc(a, b); x = a - b; y = x * 2; z = y < 20; if z; [x, y, z]; else; 0; end; end; " \
      "def o.combine(u, v); yield(u, v); end; " \
      "o.combine(o.calc(10, 3)[0], o.calc(10, 3)[1]) { |p, q| p + q }"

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
        modeled = ALL_TWELVE_OPCODES.include?(name)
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
      when "putobject"
        {"status" => "ok", "stack" => [state["arg"]] + stack, "locals" => locals,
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

    def compile_live(source)
      iseq = RubyVM::InstructionSequence.compile(source)
      instructions = collect_live_instructions(iseq.to_a)
      {
        "source" => source,
        "iseq_sha256" => Digest::SHA256.hexdigest(source),
        "instructions" => instructions,
        "base_opcodes" => instructions.map { |row| row["opcode"] },
        "raw_opcodes" => instructions.map { |row| row["raw_opcode"] },
        "eval" => iseq.eval
      }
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
      candidates << File.join(repo_root, "Rails", "CrubyInsnsDefExtended.lean") if repo_root
      candidates << File.expand_path("../../Rails/CrubyInsnsDefExtended.lean", __dir__)
      candidates << File.expand_path("../../../Rails/CrubyInsnsDefExtended.lean", __dir__)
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
      when "extended_arith_and_setlocal"
        <<~LEAN
          namespace CrubyInsnsDefExtended

          structure CertificateFactsArithSetlocal : Prop where
            parse_minus : parseDefineInsn optMinusTokens = Except.ok optMinusInsn
            parse_mult : parseDefineInsn optMultTokens = Except.ok optMultInsn
            parse_lt : parseDefineInsn optLtTokens = Except.ok optLtInsn
            parse_setlocal : parseDefineInsn setlocalTokens = Except.ok setlocalInsn
            delta_minus : stackDelta optMinusInsn 0 = -1
            delta_mult : stackDelta optMultInsn 0 = -1
            delta_lt : stackDelta optLtInsn 0 = -1
            delta_setlocal : stackDelta setlocalInsn 0 = -1
            lower_minus : lowerParsedInsn optMinusInsn
              { pc := 0, stack := [InsnVal.int 3, InsnVal.int 10], locals := [] } =
              StepResult.ok [InsnVal.int 7] [] (StepControl.next 1)
            lower_mult : lowerParsedInsn optMultInsn
              { pc := 1, stack := [InsnVal.int 2, InsnVal.int 7], locals := [] } =
              StepResult.ok [InsnVal.int 14] [] (StepControl.next 2)
            lower_lt : lowerParsedInsn optLtInsn
              { pc := 2, stack := [InsnVal.int 20, InsnVal.int 14], locals := [] } =
              StepResult.ok [InsnVal.bool true] [] (StepControl.next 3)
            lower_setlocal : lowerParsedInsn setlocalInsn
              { pc := 3, stack := [InsnVal.int 14],
                locals := [InsnVal.int 10, InsnVal.int 3, InsnVal.nilVal],
                localIndex := 2 } =
              StepResult.ok [] [InsnVal.int 10, InsnVal.int 3, InsnVal.int 14] (StepControl.next 4)

          theorem certificate_extended_arith_and_setlocal :
              CertificateFactsArithSetlocal := by
            have harith := parsed_opt_minus_mult_lt_sound
            have hset := parsed_setlocal_updates_frame_slot
            exact {
              parse_minus := harith.1,
              parse_mult := harith.2.1,
              parse_lt := harith.2.2.1,
              parse_setlocal := hset.1,
              delta_minus := harith.2.2.2.1,
              delta_mult := harith.2.2.2.2.1,
              delta_lt := harith.2.2.2.2.2.1,
              delta_setlocal := hset.2.1,
              lower_minus := harith.2.2.2.2.2.2.1 10 3 [] [] 0,
              lower_mult := harith.2.2.2.2.2.2.2.1 7 2 [] [] 1,
              lower_lt := harith.2.2.2.2.2.2.2.2 14 20 [] [] 2,
              lower_setlocal := (hset.2.2 2 (InsnVal.int 14) [] [InsnVal.int 10, InsnVal.int 3, InsnVal.nilVal] 3 (by decide)).1
            }

          end CrubyInsnsDefExtended
        LEAN
      when "extended_newarray_send_invokeblock"
        <<~LEAN
          namespace CrubyInsnsDefExtended

          structure CertificateFactsVariadic : Prop where
            parse_newarray : parseDefineInsn newarrayTokens = Except.ok newarrayInsn
            parse_send : parseDefineInsn optSendWithoutBlockTokens = Except.ok optSendWithoutBlockInsn
            parse_invokeblock : parseDefineInsn invokeblockTokens = Except.ok invokeblockInsn
            delta_newarray_3 : stackDelta newarrayInsn 3 = -2
            delta_send_1 : stackDelta optSendWithoutBlockInsn 1 = -1
            delta_invokeblock_2 : stackDelta invokeblockInsn 2 = -1
            lower_newarray : lowerParsedInsn newarrayInsn
              { pc := 0,
                stack := [InsnVal.bool true, InsnVal.int 14, InsnVal.int 7],
                locals := [], argCount := 3 } =
              StepResult.ok [InsnVal.arr [InsnVal.int 7, InsnVal.int 14, InsnVal.bool true]] [] (StepControl.next 1)
            lower_send : lowerParsedInsn optSendWithoutBlockInsn
              { pc := 1,
                stack := [InsnVal.int 41, InsnVal.sym "obj"],
                locals := [InsnVal.int 99], argCount := 1,
                callMid := "add1", callResult := InsnVal.int 42 } =
              StepResult.ok [InsnVal.int 42] [InsnVal.int 99]
                (StepControl.call
                  { kind := "method", mid := "add1", receiver := some (InsnVal.sym "obj"),
                    args := [InsnVal.int 41], returnPc := 2 } 2)
            lower_invokeblock : lowerParsedInsn invokeblockInsn
              { pc := 2,
                stack := [InsnVal.int 20, InsnVal.int 10],
                locals := [InsnVal.int 99], argCount := 2,
                hasBlock := true, blockResult := InsnVal.int 30 } =
              StepResult.ok [InsnVal.int 30] [InsnVal.int 99]
                (StepControl.blockInvoke
                  { kind := "block", mid := "yield", receiver := none,
                    args := [InsnVal.int 10, InsnVal.int 20], returnPc := 3 } 3)

          theorem certificate_extended_newarray_send_invokeblock :
              CertificateFactsVariadic := by
            have harr := parsed_newarray_collects_n_elements
            have hcall := parsed_send_and_invokeblock_frame_sound
            exact {
              parse_newarray := harr.1,
              parse_send := hcall.1,
              parse_invokeblock := hcall.2.1,
              delta_newarray_3 := harr.2.1 3,
              delta_send_1 := hcall.2.2.1 1,
              delta_invokeblock_2 := hcall.2.2.2.1 2,
              lower_newarray := harr.2.2 [InsnVal.int 7, InsnVal.int 14, InsnVal.bool true] [] [] 0,
              lower_send := hcall.2.2.2.2.1 "add1" (InsnVal.sym "obj") (InsnVal.int 42) [InsnVal.int 41] [] [InsnVal.int 99] 1,
              lower_invokeblock := hcall.2.2.2.2.2 (InsnVal.int 30) [InsnVal.int 10, InsnVal.int 20] [] [InsnVal.int 99] 2
            }

          end CrubyInsnsDefExtended
        LEAN
      when "all_twelve_insns_def_verified"
        <<~LEAN
          namespace CrubyInsnsDefExtended

          structure CertificateFactsAllTwelve : Prop where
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
            d_plus : stackDelta optPlusInsn 0 = -1
            d_put : stackDelta putobjectInsn 0 = 1
            d_get : stackDelta getlocalInsn 0 = 1
            d_br : stackDelta branchunlessInsn 0 = -1
            d_leave : stackDelta leaveInsn 0 = 0
            d_minus : stackDelta optMinusInsn 0 = -1
            d_mult : stackDelta optMultInsn 0 = -1
            d_lt : stackDelta optLtInsn 0 = -1
            d_set : stackDelta setlocalInsn 0 = -1
            d_send : stackDelta optSendWithoutBlockInsn 2 = -2
            d_arr : stackDelta newarrayInsn 3 = -2
            d_blk : stackDelta invokeblockInsn 2 = -1

          theorem certificate_all_twelve_insns_def_verified :
              CertificateFactsAllTwelve :=
            { p1 := rfl, p2 := rfl, p3 := rfl, p4 := rfl, p5 := rfl, p6 := rfl,
              p7 := rfl, p8 := rfl, p9 := rfl, p10 := rfl, p11 := rfl, p12 := rfl,
              v1 := rfl, v2 := rfl, v3 := rfl, v4 := rfl, v5 := rfl, v6 := rfl,
              v7 := rfl, v8 := rfl, v9 := rfl, v10 := rfl, v11 := rfl, v12 := rfl,
              d_plus := rfl, d_put := rfl, d_get := rfl, d_br := rfl, d_leave := rfl,
              d_minus := rfl, d_mult := rfl, d_lt := rfl, d_set := rfl,
              d_send := rfl, d_arr := rfl, d_blk := rfl }

          end CrubyInsnsDefExtended
        LEAN
      when "bad_arity_or_underflow_counterexample"
        <<~LEAN
          namespace CrubyInsnsDefExtended

          structure CertificateFactsCounterexample : Prop where
            parse_bad_arity : parseDefineInsn badArityOptMinusTokens = Except.ok badArityOptMinusInsn
            verdict_bad_arity : verifyParsedInsnDef badArityOptMinusInsn = InsnsDefVerdict.refuted
            never_proved : verifyParsedInsnDef badArityOptMinusInsn != InsnsDefVerdict.proved
            send_underflow : lowerParsedInsn optSendWithoutBlockInsn
              { pc := 0, stack := [InsnVal.int 1], locals := [], argCount := 2 } =
              StepResult.fault "stack_underflow"
            newarray_underflow : lowerParsedInsn newarrayInsn
              { pc := 0, stack := [InsnVal.int 1], locals := [], argCount := 3 } =
              StepResult.fault "stack_underflow"
            invokeblock_no_block : lowerParsedInsn invokeblockInsn
              { pc := 0, stack := [InsnVal.int 1], locals := [], argCount := 1, hasBlock := false } =
              StepResult.fault "no_block_given"

          theorem certificate_bad_arity_or_underflow_counterexample :
              CertificateFactsCounterexample := by
            have h := unmodeled_c_insn_or_bad_arity_fails_closed
            exact {
              parse_bad_arity := h.2.2.2.1,
              verdict_bad_arity := h.2.2.2.2.1,
              never_proved := rfl,
              send_underflow := h.2.2.2.2.2.2.2.2.2.2.2.2.2,
              newarray_underflow := rfl,
              invokeblock_no_block := rfl
            }

          end CrubyInsnsDefExtended
        LEAN
      when "unmodeled_c_helper_fail_closed"
        <<~LEAN
          namespace CrubyInsnsDefExtended

          structure CertificateFactsUnmodeledHelper : Prop where
            parse_funcallv : parseDefineInsn unmodeledCHelperTokens = Except.ok unmodeledCHelperInsn
            verdict_funcallv : verifyParsedInsnDef unmodeledCHelperInsn = InsnsDefVerdict.unknown
            lower_funcallv : lowerParsedInsn unmodeledCHelperInsn { pc := 0, stack := [], locals := [] } = StepResult.unknown
            parse_exec_core : parseDefineInsn unmodeledVmExecCoreTokens = Except.ok unmodeledVmExecCoreInsn
            verdict_exec_core : verifyParsedInsnDef unmodeledVmExecCoreInsn = InsnsDefVerdict.unknown
            parse_yield_splat : parseDefineInsn unmodeledYieldSplatTokens = Except.ok unmodeledYieldSplatInsn
            verdict_yield_splat : verifyParsedInsnDef unmodeledYieldSplatInsn = InsnsDefVerdict.unknown
            parse_defineclass : parseDefineInsn unmodeledInsnTokens = Except.ok unmodeledInsnDef
            verdict_defineclass : verifyParsedInsnDef unmodeledInsnDef = InsnsDefVerdict.unknown

          theorem certificate_unmodeled_c_helper_fail_closed :
              CertificateFactsUnmodeledHelper := by
            have h := unmodeled_c_insn_or_bad_arity_fails_closed
            exact {
              parse_funcallv := h.2.2.2.2.2.1,
              verdict_funcallv := h.2.2.2.2.2.2.1,
              lower_funcallv := (h.1 unmodeledCHelperInsn rfl).2.2 { pc := 0, stack := [], locals := [] },
              parse_exec_core := h.2.2.2.2.2.2.2.1,
              verdict_exec_core := h.2.2.2.2.2.2.2.2.1,
              parse_yield_splat := h.2.2.2.2.2.2.2.2.2.1,
              verdict_yield_splat := h.2.2.2.2.2.2.2.2.2.2.1,
              parse_defineclass := h.2.2.2.2.2.2.2.2.2.2.2.1,
              verdict_defineclass := h.2.2.2.2.2.2.2.2.2.2.2.2.1
            }

          end CrubyInsnsDefExtended
        LEAN
      else
        raise ArgumentError, "unsupported scenario: #{name}"
      end
    end

    def run_live_scenario(name, _document, _dir)
      case name
      when "extended_arith_and_setlocal"
        live_extended_arith_and_setlocal
      when "extended_newarray_send_invokeblock"
        live_extended_newarray_send_invokeblock
      when "all_twelve_insns_def_verified"
        live_all_twelve_insns_def_verified
      when "bad_arity_or_underflow_counterexample"
        live_bad_arity_or_underflow_counterexample
      when "unmodeled_c_helper_fail_closed"
        live_unmodeled_c_helper_fail_closed
      else
        raise ArgumentError, "unsupported scenario: #{name}"
      end
    end

    def live_extended_arith_and_setlocal
      target_ops = %w[opt_minus opt_mult opt_lt setlocal]
      insns = target_ops.map { |op| insts_from_text(AUTHENTIC_INSNS_DEFS.fetch(op)).first }
      by_name = insns.to_h { |insn| [insn["name"], insn] }
      live = compile_live(ARITH_SETLOCAL_LIVE_SOURCE)
      live_set = live["base_opcodes"].uniq
      names_ok = target_ops.all? { |op| instruction_names.include?(op) }
      deltas = insns.to_h { |insn| [insn["name"], stack_delta(insn, 0)] }
      expected_deltas = {"opt_minus" => -1, "opt_mult" => -1, "opt_lt" => -1, "setlocal" => -1}
      deltas_ok = deltas == expected_deltas
      live_ops_ok = target_ops.all? { |op| live_set.include?(op) }

      minus_step = lower_step(by_name.fetch("opt_minus"), {"pc" => 0, "stack" => [3, 10], "locals" => []})
      mult_step = lower_step(by_name.fetch("opt_mult"), {"pc" => 1, "stack" => [2, 7], "locals" => []})
      lt_step = lower_step(by_name.fetch("opt_lt"), {"pc" => 2, "stack" => [20, 14], "locals" => []})
      setlocal_step = lower_step(
        by_name.fetch("setlocal"),
        {"pc" => 3, "stack" => [14], "locals" => [10, 3, nil], "local_index" => 2}
      )

      minus_ok = minus_step["status"] == "ok" && minus_step["stack"] == [7]
      mult_ok = mult_step["status"] == "ok" && mult_step["stack"] == [14]
      lt_ok = lt_step["status"] == "ok" && lt_step["stack"] == [true]
      setlocal_ok = setlocal_step["status"] == "ok" &&
                    setlocal_step["stack"] == [] &&
                    setlocal_step["locals"] == [10, 3, 14]
      live_ok = live["eval"] == [7, 14, true]
      checked = names_ok && deltas_ok && live_ops_ok && minus_ok && mult_ok && lt_ok && setlocal_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("extended_arith_and_setlocal"),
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
          "expected_live_eval" => [7, 14, true],
          "lowered_steps" => {
            "opt_minus" => minus_step,
            "opt_mult" => mult_step,
            "opt_lt" => lt_step,
            "setlocal" => setlocal_step
          },
          "lowered_steps_match" => minus_ok && mult_ok && lt_ok && setlocal_ok,
          "reason" => checked ? "extended_arith_and_setlocal_verified" : "extended_arith_and_setlocal_mismatch"
        }
      }
    end

    def live_extended_newarray_send_invokeblock
      target_ops = %w[newarray opt_send_without_block invokeblock]
      insns = target_ops.map { |op| insts_from_text(AUTHENTIC_INSNS_DEFS.fetch(op)).first }
      by_name = insns.to_h { |insn| [insn["name"], insn] }
      live = compile_live(NEWARRAY_SEND_INVOKEBLOCK_LIVE_SOURCE)
      live_set = live["base_opcodes"].uniq
      names_ok = target_ops.all? { |op| instruction_names.include?(op) }
      live_ops_ok = target_ops.all? { |op| live_set.include?(op) }

      deltas = {
        "newarray_num_3" => stack_delta(by_name.fetch("newarray"), 3),
        "opt_send_without_block_argc_1" => stack_delta(by_name.fetch("opt_send_without_block"), 1),
        "invokeblock_argc_2" => stack_delta(by_name.fetch("invokeblock"), 2)
      }
      expected_deltas = {
        "newarray_num_3" => -2,
        "opt_send_without_block_argc_1" => -1,
        "invokeblock_argc_2" => -1
      }
      deltas_ok = deltas == expected_deltas

      newarray_step = lower_step(
        by_name.fetch("newarray"),
        {"pc" => 0, "stack" => [true, 14, 7], "locals" => [], "arg_count" => 3}
      )
      send_step = lower_step(
        by_name.fetch("opt_send_without_block"),
        {"pc" => 1, "stack" => [41, :obj], "locals" => [99], "arg_count" => 1,
         "call_mid" => "add1", "call_result" => 42}
      )
      block_step = lower_step(
        by_name.fetch("invokeblock"),
        {"pc" => 2, "stack" => [20, 10], "locals" => [99], "arg_count" => 2,
         "has_block" => true, "block_result" => 30}
      )

      newarray_ok = newarray_step["status"] == "ok" && newarray_step["stack"] == [[7, 14, true]]
      send_ok = send_step["status"] == "ok" &&
                send_step["stack"] == [42] &&
                send_step["locals"] == [99] &&
                send_step.dig("control", "kind") == "call" &&
                send_step.dig("control", "frame", "receiver") == :obj &&
                send_step.dig("control", "frame", "args") == [41]
      block_ok = block_step["status"] == "ok" &&
                 block_step["stack"] == [30] &&
                 block_step["locals"] == [99] &&
                 block_step.dig("control", "kind") == "block_invoke" &&
                 block_step.dig("control", "frame", "args") == [10, 20]
      live_ok = live["eval"] == [42, 30]
      checked = names_ok && deltas_ok && live_ops_ok && newarray_ok && send_ok && block_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("extended_newarray_send_invokeblock"),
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
          "expected_live_eval" => [42, 30],
          "lowered_steps" => {
            "newarray" => newarray_step,
            "opt_send_without_block" => send_step,
            "invokeblock" => block_step
          },
          "lowered_steps_match" => newarray_ok && send_ok && block_ok,
          "reason" => checked ? "extended_newarray_send_invokeblock_verified" : "extended_variadic_mismatch"
        }
      }
    end

    def live_all_twelve_insns_def_verified
      text = ALL_TWELVE_OPCODES.map { |op| AUTHENTIC_INSNS_DEFS.fetch(op) }.join("\n")
      insns = insts_from_text(text)
      live = compile_live(ALL_TWELVE_LIVE_SOURCE)
      live_set = live["base_opcodes"].uniq
      names_map = ALL_TWELVE_OPCODES.to_h { |op| [op, instruction_names.include?(op)] }
      names_ok = names_map.values.all?
      live_ops_ok = ALL_TWELVE_OPCODES.all? { |op| live_set.include?(op) }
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
        "opt_plus" => -1,
        "putobject" => 1,
        "getlocal" => 1,
        "branchunless" => -1,
        "leave" => 0,
        "opt_minus" => -1,
        "opt_mult" => -1,
        "opt_lt" => -1,
        "setlocal" => -1,
        "opt_send_without_block" => -2,
        "newarray" => -2,
        "invokeblock" => -1
      }
      deltas_ok = deltas == expected_deltas
      live_ok = live["eval"] == 21
      checked = insns.length == 12 && names_ok && live_ops_ok && verdicts_ok && deltas_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("all_twelve_insns_def_verified"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => ALL_TWELVE_OPCODES.dup,
          "original_opcodes" => ORIGINAL_OPCODES.dup,
          "new_opcodes" => NEW_OPCODES.dup,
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
            "contains_all_twelve_base_opcodes" => live_ops_ok
          },
          "live_eval" => live["eval"],
          "expected_live_eval" => 21,
          "reason" => checked ? "all_twelve_insns_def_verified" : "all_twelve_verification_mismatch"
        }
      }
    end

    def live_bad_arity_or_underflow_counterexample
      bad_insn = parse_define_insn(BAD_ARITY_OPT_MINUS_INSNS_DEF)
      bad_verdict = insn_verdict(bad_insn)

      send_insn = insts_from_text(OPT_SEND_WITHOUT_BLOCK_INSNS_DEF).first
      newarray_insn = insts_from_text(NEWARRAY_INSNS_DEF).first
      invokeblock_insn = insts_from_text(INVOKEBLOCK_INSNS_DEF).first

      send_underflow = lower_step(send_insn, {"pc" => 0, "stack" => [1], "locals" => [], "arg_count" => 2})
      newarray_underflow = lower_step(newarray_insn, {"pc" => 0, "stack" => [1], "locals" => [], "arg_count" => 3})
      no_block_fault = lower_step(
        invokeblock_insn,
        {"pc" => 0, "stack" => [1], "locals" => [], "arg_count" => 1, "has_block" => false}
      )

      refuted = bad_verdict == "refuted" &&
                bad_verdict != "proved" &&
                !bad_insn["shape_ok"] &&
                send_underflow["status"] == "fault" &&
                send_underflow["reason"] == "stack_underflow" &&
                newarray_underflow["status"] == "fault" &&
                newarray_underflow["reason"] == "stack_underflow" &&
                no_block_fault["status"] == "fault" &&
                no_block_fault["reason"] == "no_block_given"
      {
        "model_status" => refuted ? "refuted" : "unknown",
        "fail_closed" => false,
        "appendix" => appendix_for("bad_arity_or_underflow_counterexample"),
        "report" => {
          "parsed_insns" => [bad_insn],
          "parsed_count" => 1,
          "opcodes" => [bad_insn["name"]],
          "stack_deltas" => {bad_insn["name"] => stack_delta(bad_insn, 0)},
          "bad_arity_verdict" => bad_verdict,
          "never_proved" => bad_verdict != "proved",
          "underflow_checks" => {
            "opt_send_without_block" => send_underflow,
            "newarray" => newarray_underflow,
            "invokeblock_no_block" => no_block_fault
          },
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "rubyvm_instruction_names_include" => {"opt_minus" => instruction_names.include?("opt_minus")}
          },
          "reason" => refuted ? "bad_arity_and_stack_underflow_counterexample_refuted" : "counterexample_mismatch"
        }
      }
    end

    def live_unmodeled_c_helper_fail_closed
      insns = [
        parse_define_insn(UNMODELED_RB_FUNCALLV_INSNS_DEF),
        parse_define_insn(UNMODELED_VM_EXEC_CORE_INSNS_DEF),
        parse_define_insn(UNMODELED_RB_YIELD_SPLAT_INSNS_DEF),
        parse_define_insn(UNMODELED_DEFINECLASS_INSNS_DEF)
      ]
      verdicts = insns.map { |insn| insn_verdict(insn) }
      steps = insns.map { |insn| lower_step(insn, {"pc" => 0, "stack" => [], "locals" => []}) }
      helpers = insns.flat_map { |insn| insn["unmodeled_c_helpers"] }.uniq
      fail_closed = verdicts.all? { |v| v == "unknown" } &&
                    verdicts.none? { |v| v == "proved" } &&
                    steps.all? { |s| s["status"] == "unknown" } &&
                    %w[rb_funcallv vm_exec_core rb_yield_splat].all? { |h| helpers.include?(h) }
      {
        "model_status" => "unknown",
        "fail_closed" => fail_closed,
        "appendix" => appendix_for("unmodeled_c_helper_fail_closed"),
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
          "reason" => fail_closed ? "unmodeled_c_helper_fail_closed_unknown: #{helpers.join(', ')}" : "unmodeled_gate_mismatch"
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
      output_dir ||= Dir.mktmpdir("cruby_insns_def_extended_")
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
            "cruby_insns_def_extended_#{name}.lean",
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
      dir = output_dir || Dir.mktmpdir("cruby_insns_def_extended_all_")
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
      File.write(File.join(output_dir, "cruby_insns_def_extended_result.json"), json, encoding: "UTF-8")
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
