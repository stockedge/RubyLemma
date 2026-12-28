# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require_relative "gen_audit"

module RailsFormal
  # W172: restricted Lean -> Ruby compilation bridge with four explicit IR layers:
  # LCNF -> Core -> Ruby AST (canonical total printer/parser) -> YARV.
  #
  # The Lean module Rails/CapCompilerBridge.lean proves the total refinement
  # theorems. This Ruby module compiles structured LCNF JSON/Hash expressions
  # into the exact canonical printed Ruby source of that Lean printer, verifies
  # the printed source's parser roundtrip, compiles it with the real CRuby
  # RubyVM::InstructionSequence compiler, executes it with a minimal __cap_*
  # runtime, and generates a Lean certificate extending
  # Rails/CapCompilerBridge.lean which is checked by GenAudit.verify.
  #
  # Explicit research boundaries are always reported as "unknown".
  module CapCompilerBridge
    SCHEMA_VERSION = 1
    ISSUE_ID = 172
    BASE_LEAN_RELPATH = "Rails/CapCompilerBridge.lean"
    CERTIFICATE_FILENAME = "cap_compiler_bridge.lean"
    REPORT_FILENAME = "report.json"

    UNKNOWN_BOUNDARIES = {
      "full_lean_kernel_compilation" => "unknown",
      "partial_emit_print_expr_soundness" => "unknown",
      "cruby_c_vm_internals" => "unknown"
    }.freeze

    UNIVERSAL_THEOREMS = [
      "CapCompilerBridge.lcnf_to_core_refinement",
      "CapCompilerBridge.core_to_ruby_ast_refinement",
      "CapCompilerBridge.total_printer_parser_roundtrip_adt_str_let",
      "CapCompilerBridge.ruby_ast_to_yarv_simulation",
      "CapCompilerBridge.end_to_end_lcnf_to_yarv_sound"
    ].freeze

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze

    MAX_NESTING = 512
    MAX_NODES = 5000
    MAX_INT_ABS = 100_000
    MAX_ENCODED_CHARS = 400_000

    class InputError < StandardError; end

    # Minimal CRuby runtime for the canonical printed Ruby expressions.
    module Runtime
      class EvalFailure < StandardError; end

      module_function

      def env_stack
        Thread.current[:__cap_env_stack] ||= []
      end

      def current_env
        env_stack.last || []
      end

      def with_env(env)
        stack = env_stack
        stack.push(env)
        yield
      ensure
        stack.pop
      end

      def lookup(env, name)
        pair = env.find { |candidate_name, _value| candidate_name == name }
        raise EvalFailure, "unbound_variable" unless pair

        pair[1]
      end

      def decode_int(encoded)
        raise EvalFailure, "invalid_int_encoding" unless encoded.is_a?(String)

        sign = encoded[0]
        body = encoded[1..]
        raise EvalFailure, "invalid_int_encoding" if body.nil? || body.empty?

        raise EvalFailure, "invalid_int_encoding" unless body.each_char.all? { |c| c == "x" }

        if sign == "+"
          body.length
        elsif sign == "-"
          -body.length
        else
          raise EvalFailure, "invalid_int_encoding"
        end
      end

      def decode_encoded_text(encoded)
        raise EvalFailure, "invalid_string_encoding" unless encoded.is_a?(String)

        chars = encoded.chars
        out = +""
        code = 0
        index = 0
        ended = false
        while index < chars.length
          ch = chars[index]
          index += 1
          case ch
          when "x"
            code += 1
          when ","
            out << decode_char(code)
            code = 0
          when "."
            ended = true
            break
          else
            raise EvalFailure, "invalid_string_encoding"
          end
        end
        raise EvalFailure, "invalid_string_encoding" unless ended && index == chars.length

        out
      end

      def decode_char(code)
        unless code.between?(0, 0x10FFFF) && !(0xD800..0xDFFF).cover?(code)
          raise EvalFailure, "invalid_char_code"
        end

        code.chr(Encoding::UTF_8)
      end

      def require_bool(value)
        raise EvalFailure, "expected_bool" unless value == true || value == false

        value
      end

      def require_int(value)
        raise EvalFailure, "expected_int" unless value.is_a?(Integer)

        value
      end

      def __cap_int(encoded)
        decode_int(encoded)
      end

      def __cap_bool(value)
        require_bool(value)
      end

      def __cap_str(encoded)
        decode_encoded_text(encoded)
      end

      def __cap_none
        [:none]
      end

      def __cap_some(value)
        [:some, value]
      end

      def __cap_pair(a, b)
        [:pair, a, b]
      end

      def __cap_nil
        [:nil]
      end

      def __cap_cons(head, tail)
        [:cons, head, tail]
      end

      def __cap_var(name)
        lookup(current_env, decode_encoded_text(name))
      end

      def __cap_let(name, value, body)
        env = current_env
        new_env = [[decode_encoded_text(name), value]] + env
        with_env(new_env) { body.call(new_env) }
      end

      def __cap_if(condition, then_branch, else_branch)
        require_bool(condition)
        branch = condition ? then_branch : else_branch
        branch.call(current_env)
      end

      def __cap_cases(scrutinee, name, none_branch, some_branch)
        if scrutinee == [:none]
          none_branch.call(current_env)
        elsif scrutinee.is_a?(Array) && scrutinee.length == 2 && scrutinee[0] == :some
          new_env = [[decode_encoded_text(name), scrutinee[1]]] + current_env
          with_env(new_env) { some_branch.call(new_env) }
        else
          raise EvalFailure, "expected_option"
        end
      end

      def __cap_add(a, b)
        require_int(a) + require_int(b)
      end

      def __cap_sub(a, b)
        require_int(a) - require_int(b)
      end

      def __cap_mul(a, b)
        require_int(a) * require_int(b)
      end

      def __cap_eq(a, b)
        a == b
      end

      def __cap_lt(a, b)
        require_int(a) < require_int(b)
      end

      def __cap_le(a, b)
        require_int(a) <= require_int(b)
      end

      def __cap_gt(a, b)
        require_int(a) > require_int(b)
      end

      def __cap_ge(a, b)
        require_int(a) >= require_int(b)
      end

      def __cap_and(a, b)
        left = require_bool(a)
        right = require_bool(b)
        left && right
      end

      def __cap_or(a, b)
        left = require_bool(a)
        right = require_bool(b)
        left || right
      end

      def __cap_not(value)
        !require_bool(value)
      end
    end

    HELPER_NAMES = %i[
      __cap_int __cap_bool __cap_str __cap_none __cap_some __cap_pair
      __cap_nil __cap_cons __cap_var __cap_let __cap_if __cap_cases
      __cap_add __cap_sub __cap_mul __cap_eq __cap_lt __cap_le __cap_gt
      __cap_ge __cap_and __cap_or __cap_not
    ].freeze

    module_function

    # ------------------------------------------------------------------
    # Public entry points
    # ------------------------------------------------------------------

    def cli(argv)
      unless argv.is_a?(Array) && argv.length == 2
        warn "usage: ruby tools/cap_compiler_bridge.rb <spec_json> <output_dir>"
        return 2
      end

      spec_path, output_dir = argv
      unless File.file?(spec_path) && File.readable?(spec_path)
        warn "spec file does not exist or is not readable: #{spec_path}"
        return 2
      end

      begin
        FileUtils.mkdir_p(output_dir)
      rescue SystemCallError, ArgumentError => error
        warn "cannot create output directory: #{error.message}"
        return 2
      end

      spec = begin
        JSON.parse(File.binread(spec_path))
      rescue JSON::ParserError, EncodingError => error
        report = base_report
        report["status"] = "unknown"
        report["reason"] = "invalid_json:#{error.class}: #{error.message}"
        report["certificate"] = unknown_certificate("invalid_json")
        write_report(output_dir, report)
        puts JSON.generate(report)
        return 1
      end

      report = verify(spec, output_dir)
      puts JSON.generate(report)
      case report["status"]
      when "proved" then 0
      when "unknown", "refuted" then 1
      else 1
      end
    rescue SystemCallError, ArgumentError => error
      warn error.message
      2
    end

    def verify(spec, output_dir)
      raise ArgumentError, "output_dir must be a String path" unless output_dir.is_a?(String) && !output_dir.empty?

      report = base_report
      FileUtils.mkdir_p(output_dir)
      begin
        cases = normalize_spec(spec)
      rescue InputError => error
        report["status"] = "unknown"
        report["reason"] = "invalid_input:#{error.message}"
        report["certificate"] = unknown_certificate("invalid_input")
        write_report(output_dir, report)
        return report
      rescue SystemStackError
        report["status"] = "unknown"
        report["reason"] = "invalid_input:nesting_too_deep"
        report["certificate"] = unknown_certificate("invalid_input")
        write_report(output_dir, report)
        return report
      end

      rows = []
      all_stage_matched = true
      expected_mismatch = false
      case_error = nil

      cases.each_with_index do |case_spec, index|
        begin
          row = verify_case(case_spec, index)
        rescue InputError => error
          case_error ||= error.message
          row = {
            "id" => case_spec["id"],
            "index" => index,
            "matched" => false,
            "error" => error.message
          }
          all_stage_matched = false
          rows << row
          next
        end
        rows << row
        all_stage_matched &&= row["matched"]
        expected_mismatch ||= row["expected_present"] && !row["expected_matched"]
      end

      report["cases"] = rows
      report["case_count"] = rows.length

      if case_error
        report["status"] = "unknown"
        report["reason"] = "invalid_case:#{case_error}"
        report["certificate"] = unknown_certificate("invalid_case")
        write_report(output_dir, report)
        return report
      end

      unless all_stage_matched
        report["status"] = "refuted"
        report["reason"] = expected_mismatch ? "expected_mismatch" : "stage_mismatch"
        report["certificate"] = unknown_certificate(report["reason"])
        write_report(output_dir, report)
        return report
      end

      certificate_cases = cases.each_with_index.map do |case_spec, index|
        row = rows.find { |candidate| candidate["index"] == index }
        result =
          if row.dig("result", "ok")
            [:ok, normalize_value(row.dig("result", "value"))]
          else
            [:fail]
          end
        case_spec.merge("actual_result" => result)
      end
      certificate_text = build_certificate(rows, certificate_cases)
      certificate = verify_certificate(
        output_dir,
        CERTIFICATE_FILENAME,
        text: certificate_text
      )
      report["certificate"] = certificate
      if certificate["status"] == "proved"
        report["status"] = "proved"
        report["reason"] = "all_four_stages_and_cruby_iseq_agree"
      else
        report["status"] = "unknown"
        report["reason"] = "certificate_#{certificate['status']}"
      end
      write_report(output_dir, report)
      report
    rescue StandardError => error
      report["status"] = "unknown"
      report["reason"] = "unexpected_error:#{error.class}: #{error.message}"
      report["certificate"] = unknown_certificate("unexpected_error")
      write_report(output_dir, report)
      report
    end

    def verify_certificate(output_dir, filename, text: nil, expected_sha256: nil)
      path = File.join(output_dir, filename)
      if text.nil?
        unless File.file?(path)
          return { "file" => filename, "status" => "unknown", "reason" => "certificate_missing" }
        end
        text = File.binread(path)
      else
        File.binwrite(path, text)
      end
      digest = Digest::SHA256.hexdigest(text)
      if expected_sha256 && digest != expected_sha256
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "certificate_digest_mismatch",
          "sha256" => digest,
          "expected_sha256" => expected_sha256
        }
      end

      cached = certificate_cache[digest]
      if cached
        return cached.merge("file" => filename, "sha256" => digest)
      end

      checked = GenAudit.verify(output_dir, filename, text)
      result = {
        "file" => filename,
        "sha256" => checked["sha256"] || digest,
        "status" => checked["status"] == "proved" ? "proved" : "unknown"
      }
      result["reason"] = checked["diagnostic"] || "lean_rejected" if result["status"] != "proved"
      certificate_cache[digest] = result.reject { |key, _| key == "file" }
      result
    end

    def verify_certificate_file(output_dir, filename, expected_sha256: nil)
      verify_certificate(output_dir, filename, expected_sha256: expected_sha256)
    end

    # ------------------------------------------------------------------
    # Stage functions (LCNF -> Core -> Ruby AST -> printed/reparsed -> YARV)
    # ------------------------------------------------------------------

    def lower_lcnf_to_core(ast)
      raise InputError, "invalid_lcnf_node" unless ast.is_a?(Array)

      tag = ast[0]
      case tag
      when :litInt, :litBool, :litStr
        [tag, ast[1]]
      when :optNone, :listNil
        [tag]
      when :optSome, :notBool
        [tag, lower_lcnf_to_core(ast[1])]
      when :varRef
        [tag, ast[1]]
      when :mkPair, :listCons
        [tag, lower_lcnf_to_core(ast[1]), lower_lcnf_to_core(ast[2])]
      when :letBind
        [tag, ast[1], lower_lcnf_to_core(ast[2]), lower_lcnf_to_core(ast[3])]
      when :ifThenElse
        [
          tag,
          lower_lcnf_to_core(ast[1]),
          lower_lcnf_to_core(ast[2]),
          lower_lcnf_to_core(ast[3])
        ]
      when :optCases
        [
          tag,
          lower_lcnf_to_core(ast[1]),
          lower_lcnf_to_core(ast[2]),
          ast[3],
          lower_lcnf_to_core(ast[4])
        ]
      when :addInt, :subInt, :mulInt, :eqVal, :ltInt, :leInt, :gtInt, :geInt,
           :andBool, :orBool
        [tag, lower_lcnf_to_core(ast[1]), lower_lcnf_to_core(ast[2])]
      else
        raise InputError, "unsupported_lcnf_constructor:#{tag}"
      end
    end

    def compile_core_to_ruby(ast)
      raise InputError, "invalid_core_node" unless ast.is_a?(Array)

      tag = ast[0]
      case tag
      when :litInt, :litBool, :litStr
        [tag, ast[1]]
      when :optNone, :listNil
        [tag]
      when :optSome, :notBool
        [tag, compile_core_to_ruby(ast[1])]
      when :varRef
        [tag, ast[1]]
      when :mkPair, :listCons
        [tag, compile_core_to_ruby(ast[1]), compile_core_to_ruby(ast[2])]
      when :letBind
        [tag, ast[1], compile_core_to_ruby(ast[2]), compile_core_to_ruby(ast[3])]
      when :ifThenElse
        [
          tag,
          compile_core_to_ruby(ast[1]),
          compile_core_to_ruby(ast[2]),
          compile_core_to_ruby(ast[3])
        ]
      when :optCases
        [
          tag,
          compile_core_to_ruby(ast[1]),
          compile_core_to_ruby(ast[2]),
          ast[3],
          compile_core_to_ruby(ast[4])
        ]
      when :addInt, :subInt, :mulInt, :eqVal, :ltInt, :leInt, :gtInt, :geInt,
           :andBool, :orBool
        [tag, compile_core_to_ruby(ast[1]), compile_core_to_ruby(ast[2])]
      else
        raise InputError, "unsupported_core_constructor:#{tag}"
      end
    end

    def compile_lcnf(expr)
      normalized = normalize_expr(expr, 0, { count: 0 })
      lower_lcnf_to_core(normalized)
    end

    def print_expr(expr)
      ast = compile_lcnf(expr)
      print_ruby(ast)
    end

    def lower_and_print(expr)
      ast = compile_lcnf(expr)
      core = lower_lcnf_to_core(ast)
      ruby_ast = compile_core_to_ruby(core)
      [ast, core, ruby_ast, print_ruby(ruby_ast)]
    end

    def encode_int(n)
      if n >= 0
        "+#{'x' * n}"
      else
        "-#{'x' * -n}"
      end
    end

    def encode_chars(string)
      string.each_codepoint.map { |code| "#{'x' * code}," }.join
    end

    def quote_encoded(string)
      %("#{encode_chars(string)}.")
    end

    def print_ruby(ast)
      raise InputError, "invalid_ruby_ast" unless ast.is_a?(Array)

      tag = ast[0]
      case tag
      when :litInt
        %(__cap_int("#{encode_int(ast[1])}"))
      when :litBool
        "__cap_bool(#{ast[1] ? 'true' : 'false'})"
      when :litStr
        "__cap_str(#{quote_encoded(ast[1])})"
      when :optNone
        "__cap_none()"
      when :optSome
        "__cap_some(#{print_ruby(ast[1])})"
      when :mkPair
        "__cap_pair(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :listNil
        "__cap_nil()"
      when :listCons
        "__cap_cons(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :varRef
        "__cap_var(#{quote_encoded(ast[1])})"
      when :letBind
        "__cap_let(#{quote_encoded(ast[1])}, #{print_ruby(ast[2])}, ->(__env) { #{print_ruby(ast[3])} })"
      when :ifThenElse
        "__cap_if(#{print_ruby(ast[1])}, ->(__env) { #{print_ruby(ast[2])} }, ->(__env) { #{print_ruby(ast[3])} })"
      when :optCases
        "__cap_cases(#{print_ruby(ast[1])}, #{quote_encoded(ast[3])}, ->(__env) { #{print_ruby(ast[2])} }, ->(__env) { #{print_ruby(ast[4])} })"
      when :addInt
        "__cap_add(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :subInt
        "__cap_sub(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :mulInt
        "__cap_mul(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :eqVal
        "__cap_eq(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :ltInt
        "__cap_lt(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :leInt
        "__cap_le(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :gtInt
        "__cap_gt(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :geInt
        "__cap_ge(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :andBool
        "__cap_and(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :orBool
        "__cap_or(#{print_ruby(ast[1])}, #{print_ruby(ast[2])})"
      when :notBool
        "__cap_not(#{print_ruby(ast[1])})"
      else
        raise InputError, "unsupported_ruby_ast_constructor:#{tag}"
      end
    end

    # Total parser for the canonical printed Ruby grammar. Returns nil on any
    # malformed, unclosed, or unsupported construct instead of raising.
    def parse_ruby(source)
      return nil unless source.is_a?(String)

      PrintedRubyParser.new(source).parse
    rescue PrintedRubyParser::ParseError, ArgumentError, EncodingError
      nil
    end

    # Ruby-side mirror of Rails/CapCompilerBridge.lean's compileRubyToYarv.
    def compile_ruby_to_yarv(ast)
      raise InputError, "invalid_ruby_ast" unless ast.is_a?(Array)

      tag = ast[0]
      case tag
      when :litInt
        [:op, [:pushInt, ast[1]], [:halt]]
      when :litBool
        [:op, [:pushBool, ast[1]], [:halt]]
      when :litStr
        [:op, [:pushStr, ast[1]], [:halt]]
      when :optNone
        [:op, :pushNone, [:halt]]
      when :optSome
        [:seq, compile_ruby_to_yarv(ast[1]), [:op, :makeSome, [:halt]]]
      when :mkPair
        [
          :seq,
          compile_ruby_to_yarv(ast[1]),
          [:seq, compile_ruby_to_yarv(ast[2]), [:op, :makePair, [:halt]]]
        ]
      when :listNil
        [:op, :pushNil, [:halt]]
      when :listCons
        [
          :seq,
          compile_ruby_to_yarv(ast[1]),
          [:seq, compile_ruby_to_yarv(ast[2]), [:op, :makeCons, [:halt]]]
        ]
      when :varRef
        [:op, [:loadVar, ast[1]], [:halt]]
      when :letBind
        [:letBlock, ast[1], compile_ruby_to_yarv(ast[2]), compile_ruby_to_yarv(ast[3])]
      when :ifThenElse
        [
          :ifBlock,
          compile_ruby_to_yarv(ast[1]),
          compile_ruby_to_yarv(ast[2]),
          compile_ruby_to_yarv(ast[3])
        ]
      when :optCases
        [
          :optBlock,
          ast[3],
          compile_ruby_to_yarv(ast[1]),
          compile_ruby_to_yarv(ast[2]),
          compile_ruby_to_yarv(ast[4])
        ]
      when :addInt
        binary_yarv(ast, :add)
      when :subInt
        binary_yarv(ast, :sub)
      when :mulInt
        binary_yarv(ast, :mul)
      when :eqVal
        binary_yarv(ast, :eq)
      when :ltInt
        binary_yarv(ast, :lt)
      when :leInt
        binary_yarv(ast, :le)
      when :gtInt
        binary_yarv(ast, :gt)
      when :geInt
        binary_yarv(ast, :ge)
      when :andBool
        binary_yarv(ast, :and)
      when :orBool
        binary_yarv(ast, :or)
      when :notBool
        [:seq, compile_ruby_to_yarv(ast[1]), [:op, :not, [:halt]]]
      else
        raise InputError, "unsupported_ruby_ast_constructor:#{tag}"
      end
    end

    def binary_yarv(ast, op)
      [
        :seq,
        compile_ruby_to_yarv(ast[1]),
        [:seq, compile_ruby_to_yarv(ast[2]), [:op, op, [:halt]]]
      ]
    end

    def run_op(env, stack, op)
      return nil unless stack.is_a?(Array)

      case op
      when :pushNone
        [[:none]] + stack
      when :pushNil
        [[:nil]] + stack
      when :makeSome
        return nil if stack.empty?

        [[:some, stack[0]]] + stack.drop(1)
      when :makePair
        return nil if stack.length < 2

        [[:pair, stack[1], stack[0]]] + stack.drop(2)
      when :makeCons
        return nil if stack.length < 2

        [[:cons, stack[1], stack[0]]] + stack.drop(2)
      when :add
        return nil if stack.length < 2

        a = stack[1]
        b = stack[0]
        return nil unless a.is_a?(Integer) && b.is_a?(Integer)

        [a + b] + stack.drop(2)
      when :sub
        return nil if stack.length < 2

        a = stack[1]
        b = stack[0]
        return nil unless a.is_a?(Integer) && b.is_a?(Integer)

        [a - b] + stack.drop(2)
      when :mul
        return nil if stack.length < 2

        a = stack[1]
        b = stack[0]
        return nil unless a.is_a?(Integer) && b.is_a?(Integer)

        [a * b] + stack.drop(2)
      when :eq
        return nil if stack.length < 2

        [stack[1] == stack[0]] + stack.drop(2)
      when :lt, :le, :gt, :ge
        return nil if stack.length < 2

        a = stack[1]
        b = stack[0]
        return nil unless a.is_a?(Integer) && b.is_a?(Integer)

        result =
          case op
          when :lt then a < b
          when :le then a <= b
          when :gt then a > b
          when :ge then a >= b
          end
        [result] + stack.drop(2)
      when :and, :or
        return nil if stack.length < 2

        a = stack[1]
        b = stack[0]
        unless (a == true || a == false) && (b == true || b == false)
          return nil
        end

        [op == :and ? (a && b) : (a || b)] + stack.drop(2)
      when :not
        return nil if stack.empty?

        value = stack[0]
        return nil unless value == true || value == false

        [!value] + stack.drop(1)
      when Array
        case op[0]
        when :pushInt, :pushBool, :pushStr
          [op[1]] + stack
        when :loadVar
          value = lookup_env(env, op[1])
          value.nil? ? nil : [value] + stack
        else
          nil
        end
      else
        nil
      end
    end

    def run_prog(prog, stack, env)
      return nil unless prog.is_a?(Array)

      case prog[0]
      when :halt
        stack
      when :op
        new_stack = run_op(env, stack, prog[1])
        return nil if new_stack.nil?

        run_prog(prog[2], new_stack, env)
      when :seq
        first_stack = run_prog(prog[1], stack, env)
        return nil if first_stack.nil?

        run_prog(prog[2], first_stack, env)
      when :letBlock
        value_stack = run_prog(prog[2], stack, env)
        return nil unless value_stack.is_a?(Array) && !value_stack.empty?

        value = value_stack[0]
        rest = value_stack.drop(1)
        run_prog(prog[3], rest, [[prog[1], value]] + env)
      when :ifBlock
        condition_stack = run_prog(prog[1], stack, env)
        return nil unless condition_stack.is_a?(Array) && !condition_stack.empty?

        condition = condition_stack[0]
        rest = condition_stack.drop(1)
        branch = if condition == true
                   prog[2]
                 elsif condition == false
                   prog[3]
                 end
        return nil if branch.nil?

        run_prog(branch, rest, env)
      when :optBlock
        scrutinee_stack = run_prog(prog[2], stack, env)
        return nil unless scrutinee_stack.is_a?(Array) && !scrutinee_stack.empty?

        scrutinee = scrutinee_stack[0]
        rest = scrutinee_stack.drop(1)
        if scrutinee == [:none]
          run_prog(prog[3], rest, env)
        elsif scrutinee.is_a?(Array) && scrutinee.length == 2 && scrutinee[0] == :some
          run_prog(prog[4], rest, [[prog[1], scrutinee[1]]] + env)
        else
          nil
        end
      else
        nil
      end
    end

    def yarv_exec(env, ast)
      prog = compile_ruby_to_yarv(ast)
      stack = run_prog(prog, [], env)
      return nil unless stack.is_a?(Array) && stack.length == 1

      stack[0]
    end

    # ------------------------------------------------------------------
    # Evaluation on the separate IR layers
    # ------------------------------------------------------------------

    def eval_lcnf(env, ast)
      eval_ast(env, ast)
    end

    def eval_core(env, ast)
      eval_ast(env, ast)
    end

    def eval_ruby(env, ast)
      eval_ast(env, ast)
    end

    def lookup_env(env, name)
      pair = env.find { |candidate_name, _value| candidate_name == name }
      pair && pair[1]
    end

    def eval_ast(env, ast)
      return nil unless ast.is_a?(Array)

      tag = ast[0]
      case tag
      when :litInt, :litBool, :litStr
        ast[1]
      when :optNone
        [:none]
      when :optSome
        value = eval_ast(env, ast[1])
        value.nil? ? nil : [:some, value]
      when :mkPair
        a = eval_ast(env, ast[1])
        return nil if a.nil?

        b = eval_ast(env, ast[2])
        b.nil? ? nil : [:pair, a, b]
      when :listNil
        [:nil]
      when :listCons
        head = eval_ast(env, ast[1])
        return nil if head.nil?

        tail = eval_ast(env, ast[2])
        tail.nil? ? nil : [:cons, head, tail]
      when :varRef
        lookup_env(env, ast[1])
      when :letBind
        value = eval_ast(env, ast[2])
        value.nil? ? nil : eval_ast([[ast[1], value]] + env, ast[3])
      when :ifThenElse
        condition = eval_ast(env, ast[1])
        if condition == true
          eval_ast(env, ast[2])
        elsif condition == false
          eval_ast(env, ast[3])
        else
          nil
        end
      when :optCases
        scrutinee = eval_ast(env, ast[1])
        if scrutinee == [:none]
          eval_ast(env, ast[2])
        elsif scrutinee.is_a?(Array) && scrutinee.length == 2 && scrutinee[0] == :some
          eval_ast([[ast[3], scrutinee[1]]] + env, ast[4])
        else
          nil
        end
      when :addInt
        a = eval_ast(env, ast[1])
        b = eval_ast(env, ast[2])
        return nil unless a.is_a?(Integer) && b.is_a?(Integer)

        a + b
      when :subInt
        a = eval_ast(env, ast[1])
        b = eval_ast(env, ast[2])
        return nil unless a.is_a?(Integer) && b.is_a?(Integer)

        a - b
      when :mulInt
        a = eval_ast(env, ast[1])
        b = eval_ast(env, ast[2])
        return nil unless a.is_a?(Integer) && b.is_a?(Integer)

        a * b
      when :eqVal
        a = eval_ast(env, ast[1])
        b = eval_ast(env, ast[2])
        return nil if a.nil? || b.nil?

        a == b
      when :ltInt, :leInt, :gtInt, :geInt
        a = eval_ast(env, ast[1])
        b = eval_ast(env, ast[2])
        return nil unless a.is_a?(Integer) && b.is_a?(Integer)

        case tag
        when :ltInt then a < b
        when :leInt then a <= b
        when :gtInt then a > b
        when :geInt then a >= b
        end
      when :andBool, :orBool
        a = eval_ast(env, ast[1])
        b = eval_ast(env, ast[2])
        unless (a == true || a == false) && (b == true || b == false)
          return nil
        end

        tag == :andBool ? (a && b) : (a || b)
      when :notBool
        value = eval_ast(env, ast[1])
        (value == true || value == false) ? !value : nil
      else
        nil
      end
    end

    # ------------------------------------------------------------------
    # Input normalization
    # ------------------------------------------------------------------

    def stringify_keys(hash)
      unless hash.is_a?(Hash)
        raise InputError, "expected_object"
      end

      out = {}
      hash.each do |key, value|
        unless key.is_a?(String) || key.is_a?(Symbol)
          raise InputError, "invalid_key"
        end
        string_key = key.to_s
        raise InputError, "duplicate_key:#{string_key}" if out.key?(string_key)

        out[string_key] = value
      end
      out
    end

    def require_exact_keys(hash, expected)
      actual = hash.keys.sort
      wanted = expected.sort
      unless actual == wanted
        raise InputError, "unexpected_keys:expected=#{wanted.join(',')},actual=#{actual.join(',')}"
      end
    end

    def check_depth(depth)
      raise InputError, "nesting_limit_exceeded" if depth > MAX_NESTING
    end

    def check_node_budget(budget)
      budget[:count] += 1
      raise InputError, "node_limit_exceeded" if budget[:count] > MAX_NODES
    end

    def validate_int(value)
      unless value.is_a?(Integer) && value.abs <= MAX_INT_ABS
        raise InputError, "invalid_int"
      end

      value
    end

    def validate_bool(value)
      unless value == true || value == false
        raise InputError, "invalid_bool"
      end

      value
    end

    def validate_string(value)
      raise InputError, "invalid_string" unless value.is_a?(String)

      encoded = value.each_codepoint.sum { |code| code + 1 }
      raise InputError, "encoded_size_limit_exceeded" if encoded > MAX_ENCODED_CHARS

      value
    rescue EncodingError
      raise InputError, "invalid_string_encoding"
    end

    def normalize_expr(expr, depth, budget)
      check_depth(depth)
      check_node_budget(budget)
      hash = stringify_keys(expr)
      op = hash["op"]
      raise InputError, "missing_op" unless op.is_a?(String)

      case op
      when "litInt"
        require_exact_keys(hash, %w[op n])
        [:litInt, validate_int(hash["n"])]
      when "litBool"
        require_exact_keys(hash, %w[op b])
        [:litBool, validate_bool(hash["b"])]
      when "litStr"
        require_exact_keys(hash, %w[op s])
        [:litStr, validate_string(hash["s"])]
      when "optNone"
        require_exact_keys(hash, %w[op])
        [:optNone]
      when "optSome"
        require_exact_keys(hash, %w[op e])
        [:optSome, normalize_expr(hash["e"], depth + 1, budget)]
      when "mkPair"
        require_exact_keys(hash, %w[op a b])
        [
          :mkPair,
          normalize_expr(hash["a"], depth + 1, budget),
          normalize_expr(hash["b"], depth + 1, budget)
        ]
      when "listNil"
        require_exact_keys(hash, %w[op])
        [:listNil]
      when "listCons"
        require_exact_keys(hash, %w[op h t])
        [
          :listCons,
          normalize_expr(hash["h"], depth + 1, budget),
          normalize_expr(hash["t"], depth + 1, budget)
        ]
      when "varRef"
        require_exact_keys(hash, %w[op name])
        [:varRef, validate_string(hash["name"])]
      when "letBind"
        require_exact_keys(hash, %w[op name value body])
        [
          :letBind,
          validate_string(hash["name"]),
          normalize_expr(hash["value"], depth + 1, budget),
          normalize_expr(hash["body"], depth + 1, budget)
        ]
      when "ifThenElse"
        require_exact_keys(hash, %w[op c t f])
        [
          :ifThenElse,
          normalize_expr(hash["c"], depth + 1, budget),
          normalize_expr(hash["t"], depth + 1, budget),
          normalize_expr(hash["f"], depth + 1, budget)
        ]
      when "optCases"
        require_exact_keys(hash, %w[op scrut noneBranch name someBranch])
        [
          :optCases,
          normalize_expr(hash["scrut"], depth + 1, budget),
          normalize_expr(hash["noneBranch"], depth + 1, budget),
          validate_string(hash["name"]),
          normalize_expr(hash["someBranch"], depth + 1, budget)
        ]
      when "addInt", "subInt", "mulInt", "eqVal", "ltInt", "leInt", "gtInt",
           "geInt", "andBool", "orBool"
        require_exact_keys(hash, %w[op a b])
        [
          op.to_sym,
          normalize_expr(hash["a"], depth + 1, budget),
          normalize_expr(hash["b"], depth + 1, budget)
        ]
      when "notBool"
        require_exact_keys(hash, %w[op e])
        [:notBool, normalize_expr(hash["e"], depth + 1, budget)]
      else
        raise InputError, "unsupported_op:#{op}"
      end
    end

    def normalize_value(value, depth = 0)
      check_depth(depth)
      case value
      when Integer
        validate_int(value)
      when true, false
        value
      when String
        validate_string(value)
      when Hash
        hash = stringify_keys(value)
        kind = hash["kind"]
        raise InputError, "missing_value_kind" unless kind.is_a?(String)

        case kind
        when "int"
          require_exact_keys(hash, %w[kind n])
          validate_int(hash["n"])
        when "bool"
          require_exact_keys(hash, %w[kind b])
          validate_bool(hash["b"])
        when "str"
          require_exact_keys(hash, %w[kind s])
          validate_string(hash["s"])
        when "none"
          require_exact_keys(hash, %w[kind])
          [:none]
        when "some"
          require_exact_keys(hash, %w[kind v])
          [:some, normalize_value(hash["v"], depth + 1)]
        when "pair"
          require_exact_keys(hash, %w[kind a b])
          [
            :pair,
            normalize_value(hash["a"], depth + 1),
            normalize_value(hash["b"], depth + 1)
          ]
        when "nil"
          require_exact_keys(hash, %w[kind])
          [:nil]
        when "cons"
          require_exact_keys(hash, %w[kind h t])
          [
            :cons,
            normalize_value(hash["h"], depth + 1),
            normalize_value(hash["t"], depth + 1)
          ]
        else
          raise InputError, "unsupported_value_kind:#{kind}"
        end
      else
        raise InputError, "invalid_value"
      end
    end

    def normalize_env(env)
      return [] if env.nil?

      case env
      when Array
        env.map do |entry|
          if entry.is_a?(Array) && entry.length == 2
            name = entry[0]
            raise InputError, "invalid_env_name" unless name.is_a?(String)

            [validate_string(name), normalize_value(entry[1])]
          elsif entry.is_a?(Hash)
            hash = stringify_keys(entry)
            require_exact_keys(hash, %w[name value])
            name = hash["name"]
            raise InputError, "invalid_env_name" unless name.is_a?(String)

            [validate_string(name), normalize_value(hash["value"])]
          else
            raise InputError, "invalid_env_entry"
          end
        end
      when Hash
        stringify_keys(env).map do |name, value|
          [validate_string(name), normalize_value(value)]
        end
      else
        raise InputError, "invalid_env"
      end
    end

    def normalize_case(case_spec, index)
      hash = stringify_keys(case_spec)
      if hash.key?("op")
        expr_hash = hash
        wrapper = {}
      else
        wrapper = hash
        allowed = %w[id expr env expected]
        extra = wrapper.keys - allowed
        raise InputError, "unexpected_keys:#{extra.join(',')}" unless extra.empty?
        raise InputError, "missing_expr" unless wrapper.key?("expr")

        expr_hash = wrapper["expr"]
      end

      id = wrapper.key?("id") ? wrapper["id"] : "case#{index}"
      raise InputError, "invalid_case_id" unless id.is_a?(String)

      env = normalize_env(wrapper["env"])
      expr = normalize_expr(expr_hash, 0, { count: 0 })
      expected_present = wrapper.key?("expected")
      expected = expected_present ? normalize_value(wrapper["expected"]) : nil
      {
        "id" => id,
        "expr" => expr,
        "env" => env,
        "expected_present" => expected_present,
        "expected" => expected
      }
    end

    def normalize_spec(spec)
      raise InputError, "spec_must_be_object" unless spec.is_a?(Hash)

      hash = stringify_keys(spec)
      if hash.key?("op")
        raise InputError, "mixed_spec_keys" if hash.key?("cases") || hash.key?("expr")

        return [normalize_case(hash, 0)]
      end

      if hash.key?("cases")
        require_exact_keys(hash, %w[cases])
        cases = hash["cases"]
        unless cases.is_a?(Array) && !cases.empty?
          raise InputError, "cases_must_be_nonempty_array"
        end

        ids = {}
        cases.each_with_index.map do |case_spec, index|
          normalized = normalize_case(case_spec, index)
          if ids.key?(normalized["id"])
            raise InputError, "duplicate_case_id:#{normalized['id']}"
          end

          ids[normalized["id"]] = true
          normalized
        end
      else
        [normalize_case(hash, 0)]
      end
    end

    # ------------------------------------------------------------------
    # Report helpers and value encoding
    # ------------------------------------------------------------------

    def base_report
      {
        "schema_version" => SCHEMA_VERSION,
        "issue_id" => ISSUE_ID,
        "kind" => "rails_formal_cap_compiler_bridge",
        "status" => "unknown",
        "reason" => nil,
        "runtime_version" => RUBY_VERSION,
        "ruby_description" => RUBY_DESCRIPTION,
        "stages" => %w[lcnf core ruby_ast printed_reparsed yarv cruby_iseq],
        "universal_theorems" => UNIVERSAL_THEOREMS.dup,
        "allowed_axioms" => ALLOWED_AXIOMS.dup,
        "cases" => [],
        "certificate" => unknown_certificate("not_generated"),
        "theorem_scope" => "restricted_lcnf_core_ruby_ast_printer_parser_yarv",
        "tcb_boundary" => {
          "proved_in_lean_kernel_for_all_inputs" => UNIVERSAL_THEOREMS.dup,
          "explicit_tcb_not_proved_in_lean" => [
            "Ruby canonical printer implementation in this bridge",
            "Ruby printed-source parser implementation in this bridge",
            "CRuby 3.4.13 RubyVM::InstructionSequence compiler and executor",
            "CRuby C VM internals"
          ]
        }
      }.merge(UNKNOWN_BOUNDARIES)
    end

    def unknown_certificate(reason)
      {
        "file" => nil,
        "status" => "unknown",
        "reason" => reason
      }
    end

    def write_report(output_dir, report)
      File.binwrite(
        File.join(output_dir, REPORT_FILENAME),
        JSON.pretty_generate(report) + "\n"
      )
    end

    def value_to_json(value)
      case value
      when Integer
        { "kind" => "int", "n" => value }
      when true, false
        { "kind" => "bool", "b" => value }
      when String
        { "kind" => "str", "s" => value }
      when Array
        case value[0]
        when :none
          { "kind" => "none" }
        when :some
          { "kind" => "some", "v" => value_to_json(value[1]) }
        when :pair
          {
            "kind" => "pair",
            "a" => value_to_json(value[1]),
            "b" => value_to_json(value[2])
          }
        when :nil
          { "kind" => "nil" }
        when :cons
          {
            "kind" => "cons",
            "h" => value_to_json(value[1]),
            "t" => value_to_json(value[2])
          }
        else
          raise InputError, "invalid_value_tag:#{value[0]}"
        end
      else
        raise InputError, "invalid_value:#{value.class}"
      end
    end

    def result_to_json(result)
      case result[0]
      when :ok
        { "ok" => true, "value" => value_to_json(result[1]) }
      when :fail
        { "ok" => false, "reason" => "eval_failure" }
      else
        { "ok" => false, "reason" => "unknown_result" }
      end
    end

    def normalize_result(value)
      value.nil? ? [:fail] : [:ok, value]
    end

    # ------------------------------------------------------------------
    # Case verification across all stages
    # ------------------------------------------------------------------

    def install_runtime_helpers!
      return if @runtime_helpers_installed

      runtime = Runtime
      main = TOPLEVEL_BINDING.receiver
      HELPER_NAMES.each do |name|
        main.define_singleton_method(name) do |*args|
          runtime.public_send(name, *args)
        end
        main.singleton_class.send(:private, name)
      end
      @runtime_helpers_installed = true
    end

    def execute_cruby(printed, env)
      install_runtime_helpers!
      iseq = RubyVM::InstructionSequence.compile(printed)
      metadata = {
        "class" => iseq.class.name,
        "disasm_sha256" => Digest::SHA256.hexdigest(iseq.disasm),
        "disasm_length" => iseq.disasm.length,
        "to_a_sha256" => Digest::SHA256.hexdigest(Marshal.dump(iseq.to_a))
      }
      result = begin
        [:ok, Runtime.with_env(env) { iseq.eval }]
      rescue Runtime::EvalFailure
        [:fail]
      end
      [result, metadata]
    end

    def verify_case(case_spec, index)
      env = case_spec.fetch("env")
      lcnf = case_spec.fetch("expr")

      core = lower_lcnf_to_core(lcnf)
      ruby_ast = compile_core_to_ruby(core)
      printed = print_ruby(ruby_ast)
      reparsed = parse_ruby(printed)
      raise InputError, "printer_parser_roundtrip_failed" unless reparsed == ruby_ast

      lcnf_result = normalize_result(eval_lcnf(env, lcnf))
      core_result = normalize_result(eval_core(env, core))
      ruby_ast_result = normalize_result(eval_ruby(env, ruby_ast))
      reparsed_result = normalize_result(eval_ruby(env, reparsed))
      yarv_result = normalize_result(yarv_exec(env, reparsed))
      cruby_result, iseq_metadata = execute_cruby(printed, env)

      results = {
        "lcnf" => lcnf_result,
        "core" => core_result,
        "ruby_ast" => ruby_ast_result,
        "printed_reparsed" => reparsed_result,
        "yarv" => yarv_result,
        "cruby_iseq" => cruby_result
      }
      stage_agreement = results.values.uniq.length == 1

      actual_result = lcnf_result
      expected_present = case_spec.fetch("expected_present")
      expected_result = expected_present ? [:ok, case_spec.fetch("expected")] : nil
      expected_matched = !expected_present || actual_result == expected_result
      matched = stage_agreement && expected_matched

      stages_json = {}
      results.each { |name, result| stages_json[name] = result_to_json(result) }

      {
        "id" => case_spec.fetch("id"),
        "index" => index,
        "printed" => printed,
        "printed_sha256" => Digest::SHA256.hexdigest(printed),
        "reparsed_ast_matches" => reparsed == ruby_ast,
        "stages" => stages_json,
        "result" => result_to_json(actual_result),
        "expected_present" => expected_present,
        "expected" => expected_present ? result_to_json(expected_result) : nil,
        "expected_matched" => expected_matched,
        "stage_agreement" => stage_agreement,
        "matched" => matched,
        "yarv_iseq" => iseq_metadata,
        "runtime_version" => RUBY_VERSION,
        "theorem" => "capCase#{index}_end_to_end"
      }
    end

    # ------------------------------------------------------------------
    # Lean certificate generation (extends Rails/CapCompilerBridge.lean)
    # ------------------------------------------------------------------

    def base_lean_source
      @base_lean_source ||= File.read(
        File.expand_path("../../#{BASE_LEAN_RELPATH}", __dir__),
        encoding: "UTF-8"
      )
    end

    def lean_string_literal(string)
      escaped = string.to_s.each_char.map do |ch|
        case ch
        when "\\" then "\\\\"
        when '"' then '\\"'
        when "\n" then "\\n"
        when "\r" then "\\r"
        when "\t" then "\\t"
        else
          code = ch.ord
          if code < 0x20 || code == 0x7F
            format("\\u{%x}", code)
          else
            ch
          end
        end
      end.join
      %("#{escaped}")
    end

    def lean_int_literal(n)
      n.negative? ? "(#{n})" : n.to_s
    end

    def lean_expr_term(ast)
      tag = ast[0]
      case tag
      when :litInt
        ".litInt #{lean_int_literal(ast[1])}"
      when :litBool
        ".litBool #{ast[1] ? 'true' : 'false'}"
      when :litStr
        ".litStr #{lean_string_literal(ast[1])}"
      when :optNone
        ".optNone"
      when :optSome
        ".optSome (#{lean_expr_term(ast[1])})"
      when :mkPair
        ".mkPair (#{lean_expr_term(ast[1])}) (#{lean_expr_term(ast[2])})"
      when :listNil
        ".listNil"
      when :listCons
        ".listCons (#{lean_expr_term(ast[1])}) (#{lean_expr_term(ast[2])})"
      when :varRef
        ".varRef #{lean_string_literal(ast[1])}"
      when :letBind
        ".letBind #{lean_string_literal(ast[1])} (#{lean_expr_term(ast[2])}) (#{lean_expr_term(ast[3])})"
      when :ifThenElse
        ".ifThenElse (#{lean_expr_term(ast[1])}) (#{lean_expr_term(ast[2])}) (#{lean_expr_term(ast[3])})"
      when :optCases
        ".optCases (#{lean_expr_term(ast[1])}) (#{lean_expr_term(ast[2])}) " \
          "#{lean_string_literal(ast[3])} (#{lean_expr_term(ast[4])})"
      when :addInt, :subInt, :mulInt, :eqVal, :ltInt, :leInt, :gtInt, :geInt,
           :andBool, :orBool
        ".#{tag} (#{lean_expr_term(ast[1])}) (#{lean_expr_term(ast[2])})"
      when :notBool
        ".notBool (#{lean_expr_term(ast[1])})"
      else
        raise InputError, "cannot_render_lean_expr:#{tag}"
      end
    end

    def lean_value_term(value)
      case value
      when Integer
        ".int #{lean_int_literal(value)}"
      when true, false
        ".bool #{value ? 'true' : 'false'}"
      when String
        ".str #{lean_string_literal(value)}"
      when Array
        case value[0]
        when :none
          ".none"
        when :some
          ".some (#{lean_value_term(value[1])})"
        when :pair
          ".pair (#{lean_value_term(value[1])}) (#{lean_value_term(value[2])})"
        when :nil
          ".nil"
        when :cons
          ".cons (#{lean_value_term(value[1])}) (#{lean_value_term(value[2])})"
        else
          raise InputError, "cannot_render_lean_value:#{value[0]}"
        end
      else
        raise InputError, "cannot_render_lean_value:#{value.class}"
      end
    end

    def lean_env_term(env)
      pairs = env.map do |name, value|
        "(#{lean_string_literal(name)}, #{lean_value_term(value)})"
      end
      "[#{pairs.join(', ')}]"
    end

    def build_certificate(rows, certificate_cases)
      lines = [
        base_lean_source,
        "",
        "open CapCompilerBridge",
        "",
        "set_option maxRecDepth 200000",
        ""
      ]
      rows.each do |row|
        index = row.fetch("index")
        id_comment = row["id"].to_s.gsub(/[^A-Za-z0-9_.-]/, "_")
        case_spec = certificate_cases.fetch(index)

        env = case_spec.fetch("env")
        expr = case_spec.fetch("expr")
        actual = case_spec.fetch("actual_result")
        printed = row.fetch("printed")

        lines << "-- case #{index}: #{id_comment}"
        lines << "def capCase#{index} : LcnfExpr := #{lean_expr_term(expr)}"
        lines << "def capEnv#{index} : Env := #{lean_env_term(env)}"
        lines << "def capAst#{index} : RubyAst := compileCoreToRuby (lowerLcnfToCore capCase#{index})"
        lines << "def capPrinted#{index} : String := printRuby capAst#{index}"
        lines << ""
        lines << "theorem capCase#{index}_stage_lcnf_core :"
        lines << "    evalCore capEnv#{index} (lowerLcnfToCore capCase#{index}) ="
        lines << "      evalLcnf capEnv#{index} capCase#{index} :="
        lines << "  lcnf_to_core_refinement capEnv#{index} capCase#{index}"
        lines << ""
        lines << "theorem capCase#{index}_stage_core_ruby :"
        lines << "    evalRuby capEnv#{index} capAst#{index} ="
        lines << "      evalLcnf capEnv#{index} capCase#{index} := by"
        lines << "  change evalRuby capEnv#{index}"
        lines << "    (compileCoreToRuby (lowerLcnfToCore capCase#{index})) ="
        lines << "    evalLcnf capEnv#{index} capCase#{index}"
        lines << "  rw [core_to_ruby_ast_refinement, lcnf_to_core_refinement]"
        lines << ""
        lines << "theorem capCase#{index}_stage_print_parse :"
        lines << "    parseRuby capPrinted#{index} = some capAst#{index} :="
        lines << "  total_printer_parser_roundtrip_adt_str_let capAst#{index}"
        lines << ""
        lines << "theorem capCase#{index}_print_exact :"
        lines << "    printRuby capAst#{index} = #{lean_string_literal(printed)} := by"
        lines << "  rfl"
        lines << ""
        lines << "theorem capCase#{index}_stage_ast_yarv :"
        lines << "    execYarv capEnv#{index} (compileRubyToYarv capAst#{index}) ="
        lines << "      evalLcnf capEnv#{index} capCase#{index} := by"
        lines << "  change execYarv capEnv#{index}"
        lines << "    (compileRubyToYarv (compileCoreToRuby (lowerLcnfToCore capCase#{index}))) ="
        lines << "    evalLcnf capEnv#{index} capCase#{index}"
        lines << "  exact end_to_end_lcnf_to_yarv_sound capEnv#{index} capCase#{index}"
        lines << ""
        if actual[0] == :ok
          value_term = lean_value_term(actual[1])
          lines << "theorem capCase#{index}_eval :"
          lines << "    evalLcnf capEnv#{index} capCase#{index} = some (#{value_term}) := by"
          lines << "  decide"
          lines << ""
          lines << "theorem capCase#{index}_end_to_end :"
          lines << "    execYarv capEnv#{index}"
          lines << "      (compileRubyToYarv (compileCoreToRuby (lowerLcnfToCore capCase#{index}))) ="
          lines << "      some (#{value_term}) := by"
          lines << "  rw [end_to_end_lcnf_to_yarv_sound]"
          lines << "  exact capCase#{index}_eval"
        else
          lines << "theorem capCase#{index}_eval :"
          lines << "    evalLcnf capEnv#{index} capCase#{index} = none := by"
          lines << "  decide"
          lines << ""
          lines << "theorem capCase#{index}_end_to_end :"
          lines << "    execYarv capEnv#{index}"
          lines << "      (compileRubyToYarv (compileCoreToRuby (lowerLcnfToCore capCase#{index}))) ="
          lines << "      none := by"
          lines << "  rw [end_to_end_lcnf_to_yarv_sound]"
          lines << "  exact capCase#{index}_eval"
        end
        lines << ""
      end
      lines.join("\n") + "\n"
    end


    def certificate_cache
      @certificate_cache ||= {}
    end
  end
end

# Total parser implementation kept in a separate class so the bridge module
# surface stays small and parse failures are uniformly reported as nil.
module RailsFormal
  module CapCompilerBridge
    class PrintedRubyParser
      class ParseError < StandardError; end

      TAGS = {
        "__cap_int" => :intT,
        "__cap_bool" => :boolT,
        "__cap_str" => :strT,
        "__cap_none" => :noneT,
        "__cap_some" => :someT,
        "__cap_pair" => :pairT,
        "__cap_nil" => :nilT,
        "__cap_cons" => :consT,
        "__cap_var" => :varT,
        "__cap_let" => :letT,
        "__cap_if" => :ifT,
        "__cap_cases" => :casesT,
        "__cap_add" => :addT,
        "__cap_sub" => :subT,
        "__cap_mul" => :mulT,
        "__cap_eq" => :eqT,
        "__cap_lt" => :ltT,
        "__cap_le" => :leT,
        "__cap_gt" => :gtT,
        "__cap_ge" => :geT,
        "__cap_and" => :andT,
        "__cap_or" => :orT,
        "__cap_not" => :notT
      }.freeze

      def initialize(source)
        @chars = source.to_s.chars
        @pos = 0
      end

      def parse
        ast = parse_expr(@chars.length + 1)
        raise ParseError, "trailing_input" unless @pos == @chars.length

        ast
      end

      private

      def parse_expr(fuel)
        raise ParseError, "fuel_exhausted" if fuel <= 0

        tag = read_tag
        next_fuel = fuel - 1
        case tag
        when :intT
          [:litInt, parse_int_field]
        when :boolT
          [:litBool, parse_bool_field]
        when :strT
          string = parse_quoted_chars
          consume(")")
          [:litStr, string]
        when :noneT
          consume(")")
          [:optNone]
        when :someT
          expr = parse_expr(next_fuel)
          consume(")")
          [:optSome, expr]
        when :pairT
          a = parse_expr(next_fuel)
          consume(", ")
          b = parse_expr(next_fuel)
          consume(")")
          [:mkPair, a, b]
        when :nilT
          consume(")")
          [:listNil]
        when :consT
          head = parse_expr(next_fuel)
          consume(", ")
          tail = parse_expr(next_fuel)
          consume(")")
          [:listCons, head, tail]
        when :varT
          name = parse_quoted_chars
          consume(")")
          [:varRef, name]
        when :letT
          name = parse_quoted_chars
          consume(", ")
          value = parse_expr(next_fuel)
          consume(", ->(__env) { ")
          body = parse_expr(next_fuel)
          consume(" })")
          [:letBind, name, value, body]
        when :ifT
          condition = parse_expr(next_fuel)
          consume(", ->(__env) { ")
          then_branch = parse_expr(next_fuel)
          consume(" }, ->(__env) { ")
          else_branch = parse_expr(next_fuel)
          consume(" })")
          [:ifThenElse, condition, then_branch, else_branch]
        when :casesT
          scrutinee = parse_expr(next_fuel)
          consume(", ")
          name = parse_quoted_chars
          consume(", ->(__env) { ")
          none_branch = parse_expr(next_fuel)
          consume(" }, ->(__env) { ")
          some_branch = parse_expr(next_fuel)
          consume(" })")
          [:optCases, scrutinee, none_branch, name, some_branch]
        when :addT, :subT, :mulT, :eqT, :ltT, :leT, :gtT, :geT, :andT, :orT
          a = parse_expr(next_fuel)
          consume(", ")
          b = parse_expr(next_fuel)
          consume(")")
          [tag_to_ast_sym(tag), a, b]
        when :notT
          expr = parse_expr(next_fuel)
          consume(")")
          [:notBool, expr]
        else
          raise ParseError, "unsupported_tag"
        end
      end

      def tag_to_ast_sym(tag)
        {
          addT: :addInt,
          subT: :subInt,
          mulT: :mulInt,
          eqT: :eqVal,
          ltT: :ltInt,
          leT: :leInt,
          gtT: :gtInt,
          geT: :geInt,
          andT: :andBool,
          orT: :orBool
        }.fetch(tag)
      end

      def read_tag
        start = @pos
        while @pos < @chars.length
          if @chars[@pos] == "("
            tag_text = @chars[start...@pos].join
            @pos += 1
            tag = TAGS[tag_text]
            raise ParseError, "unknown_tag" unless tag

            return tag
          end
          @pos += 1
        end
        raise ParseError, "unclosed_tag"
      end

      def consume(literal)
        literal_chars = literal.chars
        slice = @chars[@pos, literal_chars.length]
        unless slice == literal_chars
          raise ParseError, "expected_literal"
        end

        @pos += literal_chars.length
      end

      def parse_int_field
        consume('"')
        sign = @chars[@pos]
        raise ParseError, "missing_int_sign" unless sign == "+" || sign == "-"

        @pos += 1
        count = 0
        while @pos < @chars.length && @chars[@pos] == "x"
          count += 1
          @pos += 1
        end
        raise ParseError, "negative_zero_encoding" if sign == "-" && count.zero?

        consume('"')
        consume(")")
        sign == "-" ? -count : count
      end

      def parse_bool_field
        if consume_if("true)")
          true
        elsif consume_if("false)")
          false
        else
          raise ParseError, "invalid_bool_field"
        end
      end

      def consume_if(literal)
        literal_chars = literal.chars
        return false unless @chars[@pos, literal_chars.length] == literal_chars

        @pos += literal_chars.length
        true
      end

      def parse_quoted_chars
        consume('"')
        out = +""
        code = 0
        terminated = false
        while @pos < @chars.length
          ch = @chars[@pos]
          @pos += 1
          case ch
          when "x"
            code += 1
          when ","
            unless code.between?(0, 0x10FFFF) && !(0xD800..0xDFFF).cover?(code)
              raise ParseError, "invalid_char_code"
            end

            out << code.chr(Encoding::UTF_8)
            code = 0
          when "."
            terminated = true
            break
          else
            raise ParseError, "invalid_encoded_char"
          end
        end
        raise ParseError, "unclosed_string" unless terminated

        consume('"')
        out
      rescue RangeError
        raise ParseError, "invalid_char_code"
      end
    end
  end
end
