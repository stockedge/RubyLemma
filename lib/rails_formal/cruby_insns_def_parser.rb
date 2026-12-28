# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "strscan"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W200: Direct CRuby 3.4.13 insns.def DEFINE_INSN parser and
  # stack-delta / semantics verification against the Lean model in
  # Rails/CrubyInsnsDefParser.lean.
  module CrubyInsnsDefParser
    RUBY_REQUIREMENT = "3.4.13"

    ALWAYS_UNKNOWN = {
      "full_cruby_c_macro_preprocessor" => "unknown",
      "c_compiler_tcb_gcc_clang" => "unknown",
      "unmodeled_vm_c_helper_calls" => "unknown"
    }.freeze

    UNMODELED_MACROS = %w[
      RB_VM_LOCK_ENTER
      rb_vm_check_ints
      CALL_SUPER
    ].freeze

    KNOWN_ARITIES = {
      "opt_plus" => [2, 1],
      "putobject" => [0, 1],
      "getlocal" => [0, 1],
      "branchunless" => [1, 0],
      "leave" => [1, 1]
    }.freeze

    SCENARIOS = %w[
      authentic_opt_plus_insns_def
      authentic_putobject_getlocal_branchunless_leave
      malformed_insns_def_syntax_rejected
      unmodeled_c_macro_fail_closed
      stack_delta_composition_program_check
    ].freeze

    CONCRETE_THEOREMS = {
      "authentic_opt_plus_insns_def" => "certificate_authentic_opt_plus_insns_def",
      "authentic_putobject_getlocal_branchunless_leave" => "certificate_authentic_putobject_getlocal_branchunless_leave",
      "malformed_insns_def_syntax_rejected" => "certificate_malformed_insns_def_syntax_rejected",
      "unmodeled_c_macro_fail_closed" => "certificate_unmodeled_c_macro_fail_closed",
      "stack_delta_composition_program_check" => "certificate_stack_delta_composition_program_check"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    OPT_PLUS_INSNS_DEF = <<~RUBY.freeze
      DEFINE_INSN opt_plus (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_plus(recv, obj);
      }
    RUBY

    PUTOBJECT_INSNS_DEF = <<~RUBY.freeze
      DEFINE_INSN putobject (VALUE val) () => (VALUE val) {
          PUSH(val);
      }
    RUBY

    GETLOCAL_INSNS_DEF = <<~RUBY.freeze
      DEFINE_INSN getlocal (lindex_t idx, rb_num_t level) () => (VALUE val) {
          val = rb_vm_getlocal(idx, level);
      }
    RUBY

    BRANCHUNLESS_INSNS_DEF = <<~RUBY.freeze
      DEFINE_INSN branchunless (OFFSET dst) (VALUE val) => () {
          if (!RTEST(val)) { JUMP(dst); }
      }
    RUBY

    LEAVE_INSNS_DEF = <<~RUBY.freeze
      DEFINE_INSN leave () (VALUE val) => (VALUE val) {
          return val;
      }
    RUBY

    MALFORMED_MISSING_ARROW_INSNS_DEF = <<~RUBY.freeze
      DEFINE_INSN opt_plus (CALL_DATA cd) (VALUE recv, VALUE obj) (VALUE val) {
          val = vm_opt_plus(recv, obj);
      }
    RUBY

    MALFORMED_MISSING_BODY_INSNS_DEF = <<~RUBY.freeze
      DEFINE_INSN putobject (VALUE val) () => (VALUE val) {
          PUSH(val);
    RUBY

    UNMODELED_C_MACRO_INSNS_DEF = <<~RUBY.freeze
      DEFINE_INSN opt_plus (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          rb_vm_check_ints(ec);
          val = vm_opt_plus(recv, obj);
      }
    RUBY

    OPT_PLUS_LIVE_SOURCE = "2 + 3"
    SET_LIVE_SOURCE = "a = 2; b = 3; c = a + b; if c; c; else; 0; end"
    COMPOSITION_LIVE_SOURCE = "2 + 3"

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

    def instruction_names
      return [] unless defined?(RubyVM::INSTRUCTION_NAMES)

      RubyVM::INSTRUCTION_NAMES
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
        elsif (token = scanner.scan(/=>|==|!=|<=|>=|&&|\|\||[A-Za-z_][A-Za-z0-9_]*|\d+|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|./m))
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
        unmodeled = body_tokens.select { |token| UNMODELED_MACROS.include?(token) }.uniq
        stack_delta = pushes.length - pops.length
        arity = KNOWN_ARITIES[name]
        shape_ok = arity.nil? || arity == [pops.length, pushes.length]
        {
          "name" => name,
          "operands" => operands,
          "pops" => pops,
          "pushes" => pushes,
          "pops_count" => pops.length,
          "pushes_count" => pushes.length,
          "stack_delta" => stack_delta,
          "body_tokens" => body_tokens,
          "body_text" => body_tokens.join(" "),
          "unmodeled_macros" => unmodeled,
          "has_unmodeled_c_macro" => !unmodeled.empty?,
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

    def validate_opcode!(insn)
      name = insn.fetch("name")
      unless instruction_names.include?(name)
        raise ParseError.new("unknown_cruby_opcode", "#{name.inspect} not in RubyVM::INSTRUCTION_NAMES")
      end
      return true if insn.fetch("shape_ok")

      raise ParseError.new(
        "arity_mismatch",
        "#{name} has pops=#{insn['pops_count']} pushes=#{insn['pushes_count']}"
      )
    end

    def insn_verdict(insn)
      return "unknown" if insn.fetch("has_unmodeled_c_macro")

      insn.fetch("shape_ok") ? "proved" : "refuted"
    end

    def truthy?(value)
      !(value.nil? || value == false)
    end

    def lower_step(insn, state)
      stack = Array(state["stack"]).dup
      locals = Array(state["locals"]).dup
      pc = Integer(state["pc"] || 0)
      return {"status" => "unknown", "reason" => "unmodeled_c_macro"} if insn.fetch("has_unmodeled_c_macro")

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
      else
        pops = insn.fetch("pops_count")
        pushes = insn.fetch("pushes_count")
        if stack.length < pops
          {"status" => "fault", "reason" => "stack_underflow", "stack" => stack, "locals" => locals}
        else
          rest = stack.drop(pops)
          {"status" => "ok", "stack" => Array.new(pushes, nil) + rest, "locals" => locals,
           "control" => {"kind" => "next", "pc" => pc + 1}}
        end
      end
    end

    def base_opcode_name(name)
      raw = name.to_s
      return base_opcode_name(raw.delete_prefix("trace_")) if raw.start_with?("trace_")
      return "getlocal" if raw.start_with?("getlocal_WC_")
      return "setlocal" if raw.start_with?("setlocal_WC_")
      return "putobject" if raw.start_with?("putobject_")
      return "branchunless" if raw == "branchunless"
      return "leave" if raw == "leave"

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

        nested = entry[2]
        if nested.is_a?(Array) && nested[0] == "YARVInstructionSequence/SimpleDataFormat"
          collect_live_instructions(nested, out)
        else
          raw_name = opcode.to_s
          out << {
            "raw_opcode" => raw_name,
            "opcode" => base_opcode_name(raw_name),
            "operands" => entry[1..] || []
          }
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
        "work_id" => "W200",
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
        "work_id" => "W200",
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
        report["reason"] = report["reason"] || "malformed_definition_rejected"
      else
        report["status"] = "unknown"
        report["reason"] = report["reason"] || "fail_closed_unmodeled_c_macro"
      end
      report
    end

    def lean_base_text(repo_root = nil)
      candidates = []
      if repo_root
        candidates << File.join(repo_root, "Rails", "CrubyInsnsDefParser.lean")
      end
      candidates << File.expand_path("../../Rails/CrubyInsnsDefParser.lean", __dir__)
      candidates << File.expand_path("../../../Rails/CrubyInsnsDefParser.lean", __dir__)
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
      when "authentic_opt_plus_insns_def"
        <<~LEAN
          namespace CrubyInsnsDefParser

          theorem certificate_authentic_opt_plus_insns_def :
              And (parseDefineInsn optPlusTokens = Except.ok optPlusInsn)
              (And (stackDelta optPlusInsn = -1)
              (lowerParsedInsn optPlusInsn
                { pc := 0, stack := [InsnVal.int 3, InsnVal.int 2], locals := [],
                  argVal := InsnVal.nilVal, localIndex := 0, branchTarget := 0 } =
                StepResult.ok [InsnVal.int 5] [] (StepControl.next 1))) := by
            have h := parsed_opt_plus_matches_cvm_semantics
            have hp := h.left
            have hd := h.right.left
            have hs := h.right.right 2 3 [] [] 0
            exact And.intro hp (And.intro hd hs)

          end CrubyInsnsDefParser
        LEAN
      when "authentic_putobject_getlocal_branchunless_leave"
        <<~LEAN
          namespace CrubyInsnsDefParser

          structure CertificateFactsAuthenticSet : Prop where
            parse_putobject : parseDefineInsn putobjectTokens = Except.ok putobjectInsn
            parse_getlocal : parseDefineInsn getlocalTokens = Except.ok getlocalInsn
            parse_branchunless : parseDefineInsn branchunlessTokens = Except.ok branchunlessInsn
            parse_leave : parseDefineInsn leaveTokens = Except.ok leaveInsn
            delta_putobject : stackDelta putobjectInsn = 1
            delta_getlocal : stackDelta getlocalInsn = 1
            delta_branchunless : stackDelta branchunlessInsn = -1
            delta_leave : stackDelta leaveInsn = 0
            lower_putobject : lowerParsedInsn putobjectInsn
              { pc := 0, stack := [], locals := [], argVal := InsnVal.int 42,
                localIndex := 0, branchTarget := 0 } =
              StepResult.ok [InsnVal.int 42] [] (StepControl.next 1)
            lower_getlocal : lowerParsedInsn getlocalInsn
              { pc := 0, stack := [], locals := [InsnVal.int 10, InsnVal.int 20],
                argVal := InsnVal.nilVal, localIndex := 1, branchTarget := 0 } =
              StepResult.ok [InsnVal.int 20] [InsnVal.int 10, InsnVal.int 20] (StepControl.next 1)
            lower_branchunless_truthy : lowerParsedInsn branchunlessInsn
              { pc := 0, stack := [InsnVal.int 7], locals := [], argVal := InsnVal.nilVal,
                localIndex := 0, branchTarget := 9 } =
              StepResult.ok [] [] (StepControl.next 1)
            lower_branchunless_falsey : lowerParsedInsn branchunlessInsn
              { pc := 0, stack := [InsnVal.nilVal], locals := [], argVal := InsnVal.nilVal,
                localIndex := 0, branchTarget := 9 } =
              StepResult.ok [] [] (StepControl.jump 9)
            lower_leave : lowerParsedInsn leaveInsn
              { pc := 0, stack := [InsnVal.int 42], locals := [], argVal := InsnVal.nilVal,
                localIndex := 0, branchTarget := 0 } =
              StepResult.ok [InsnVal.int 42] [] StepControl.ret

          theorem certificate_authentic_putobject_getlocal_branchunless_leave :
              CertificateFactsAuthenticSet :=
            { parse_putobject := rfl,
              parse_getlocal := rfl,
              parse_branchunless := rfl,
              parse_leave := rfl,
              delta_putobject := rfl,
              delta_getlocal := rfl,
              delta_branchunless := rfl,
              delta_leave := rfl,
              lower_putobject := rfl,
              lower_getlocal := rfl,
              lower_branchunless_truthy := rfl,
              lower_branchunless_falsey := rfl,
              lower_leave := rfl }

          end CrubyInsnsDefParser
        LEAN
      when "malformed_insns_def_syntax_rejected"
        <<~LEAN
          namespace CrubyInsnsDefParser

          theorem certificate_malformed_insns_def_syntax_rejected :
              And (parseDefineInsn malformedMissingArrowTokens = Except.error ParseError.missingArrow)
              (And (parseDefineInsn malformedMissingBodyTokens = Except.error ParseError.missingBodyClose)
                   (verifyTokens malformedMissingArrowTokens = InsnsDefVerdict.refuted)) := by
            constructor
            case left => exact malformed_insns_def_rejected.left
            case right =>
              constructor
              case left => exact malformed_insns_def_rejected.right
              case right => rfl

          end CrubyInsnsDefParser
        LEAN
      when "unmodeled_c_macro_fail_closed"
        <<~LEAN
          namespace CrubyInsnsDefParser

          theorem certificate_unmodeled_c_macro_fail_closed :
              And (parseDefineInsn unmodeledTokens = Except.ok unmodeledInsn)
              (And (hasUnmodeledCMacro unmodeledInsn = true)
              (And (verifyParsedInsnDef unmodeledInsn = InsnsDefVerdict.unknown)
                   (verifyParsedInsnDef unmodeledInsn != InsnsDefVerdict.proved))) := by
            exact unmodeled_c_macro_in_insns_def_fails_closed.right

          end CrubyInsnsDefParser
        LEAN
      when "stack_delta_composition_program_check"
        <<~LEAN
          namespace CrubyInsnsDefParser

          structure CertificateFactsComposition : Prop where
            parse_putobject : parseDefineInsn putobjectTokens = Except.ok putobjectInsn
            parse_opt_plus : parseDefineInsn optPlusTokens = Except.ok optPlusInsn
            parse_leave : parseDefineInsn leaveTokens = Except.ok leaveInsn
            delta_putobject : stackDelta putobjectInsn = 1
            delta_opt_plus : stackDelta optPlusInsn = -1
            delta_leave : stackDelta leaveInsn = 0
            sum_delta : stackDelta putobjectInsn + stackDelta putobjectInsn + stackDelta optPlusInsn + stackDelta leaveInsn = 1
            lower_step : lowerParsedInsn optPlusInsn
              { pc := 2, stack := [InsnVal.int 3, InsnVal.int 2], locals := [],
                argVal := InsnVal.nilVal, localIndex := 0, branchTarget := 0 } =
              StepResult.ok [InsnVal.int 5] [] (StepControl.next 3)

          theorem certificate_stack_delta_composition_program_check :
              CertificateFactsComposition :=
            { parse_putobject := rfl,
              parse_opt_plus := rfl,
              parse_leave := rfl,
              delta_putobject := rfl,
              delta_opt_plus := rfl,
              delta_leave := rfl,
              sum_delta := rfl,
              lower_step := rfl }

          end CrubyInsnsDefParser
        LEAN
      else
        raise ArgumentError, "unsupported scenario: #{name}"
      end
    end

    def run_live_scenario(name, _document, _dir)
      case name
      when "authentic_opt_plus_insns_def"
        live_opt_plus
      when "authentic_putobject_getlocal_branchunless_leave"
        live_putobject_getlocal_branchunless_leave
      when "malformed_insns_def_syntax_rejected"
        live_malformed_rejected
      when "unmodeled_c_macro_fail_closed"
        live_unmodeled_fail_closed
      when "stack_delta_composition_program_check"
        live_stack_delta_composition
      else
        raise ArgumentError, "unsupported scenario: #{name}"
      end
    end

    def live_opt_plus
      insn = insts_from_text(OPT_PLUS_INSNS_DEF).first
      live = compile_live(OPT_PLUS_LIVE_SOURCE)
      lowered = lower_step(insn, {"pc" => 0, "stack" => [3, 2], "locals" => []})
      lower_ok = lowered["status"] == "ok" && lowered["stack"] == [5]
      name_ok = instruction_names.include?("opt_plus")
      delta_ok = insn["stack_delta"] == -1
      live_ok = live["eval"] == 5 && live["base_opcodes"].include?("opt_plus")
      checked = name_ok && delta_ok && lower_ok && live_ok && insn["shape_ok"] && !insn["has_unmodeled_c_macro"]
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("authentic_opt_plus_insns_def"),
        "report" => {
          "parsed_insns" => [insn],
          "parsed_count" => 1,
          "opcodes" => [insn["name"]],
          "stack_deltas" => {insn["name"] => insn["stack_delta"]},
          "stack_delta" => insn["stack_delta"],
          "stack_delta_ok" => delta_ok,
          "rubyvm_instruction_names_include" => {insn["name"] => name_ok},
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "iseq" => live
          },
          "live_eval" => live["eval"],
          "expected_live_eval" => 5,
          "lowered_step" => lowered,
          "lowered_step_matches" => lower_ok,
          "reason" => checked ? "authentic_opt_plus_insns_def_verified" : "opt_plus_verification_mismatch"
        }
      }
    end

    def live_putobject_getlocal_branchunless_leave
      insns = [PUTOBJECT_INSNS_DEF, GETLOCAL_INSNS_DEF, BRANCHUNLESS_INSNS_DEF, LEAVE_INSNS_DEF].map do |text|
        insts_from_text(text).first
      end
      by_name = insns.to_h { |insn| [insn["name"], insn] }
      live = compile_live(SET_LIVE_SOURCE)
      live_set = live["base_opcodes"].uniq
      names_ok = insns.all? { |insn| instruction_names.include?(insn["name"]) }
      deltas = insns.to_h { |insn| [insn["name"], insn["stack_delta"]] }
      expected_deltas = {"putobject" => 1, "getlocal" => 1, "branchunless" => -1, "leave" => 0}
      deltas_ok = deltas == expected_deltas
      live_ops_ok = expected_deltas.keys.all? { |op| live_set.include?(op) }

      put_step = lower_step(by_name.fetch("putobject"),
                            {"pc" => 0, "stack" => [], "locals" => [], "arg" => 42})
      get_step = lower_step(by_name.fetch("getlocal"),
                            {"pc" => 0, "stack" => [], "locals" => [10, 20], "local_index" => 1})
      branch_truthy = lower_step(by_name.fetch("branchunless"),
                                 {"pc" => 0, "stack" => [7], "locals" => [], "branch_target" => 9})
      branch_falsey = lower_step(by_name.fetch("branchunless"),
                                 {"pc" => 0, "stack" => [nil], "locals" => [], "branch_target" => 9})
      leave_step = lower_step(by_name.fetch("leave"),
                              {"pc" => 0, "stack" => [42], "locals" => []})
      put_ok = put_step["status"] == "ok" && put_step["stack"] == [42]
      get_ok = get_step["status"] == "ok" && get_step["stack"] == [20]
      truthy_ok = branch_truthy["status"] == "ok" &&
                  branch_truthy["stack"] == [] &&
                  branch_truthy.dig("control", "kind") == "next"
      falsey_ok = branch_falsey["status"] == "ok" &&
                  branch_falsey["stack"] == [] &&
                  branch_falsey.dig("control", "kind") == "jump" &&
                  branch_falsey.dig("control", "target") == 9
      leave_ok = leave_step["status"] == "ok" &&
                 leave_step["stack"] == [42] &&
                 leave_step.dig("control", "kind") == "ret" &&
                 leave_step.dig("control", "return_value") == 42
      live_ok = live["eval"] == 5
      checked = names_ok && deltas_ok && live_ops_ok && put_ok && get_ok &&
                truthy_ok && falsey_ok && leave_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("authentic_putobject_getlocal_branchunless_leave"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => insns.map { |insn| insn["name"] },
          "stack_deltas" => deltas,
          "rubyvm_instruction_names_include" => insns.to_h { |insn| [insn["name"], instruction_names.include?(insn["name"])] },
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
          "expected_live_eval" => 5,
          "lowered_steps" => {
            "putobject" => put_step,
            "getlocal" => get_step,
            "branchunless_truthy" => branch_truthy,
            "branchunless_falsey" => branch_falsey,
            "leave" => leave_step
          },
          "lowered_steps_match" => put_ok && get_ok && truthy_ok && falsey_ok && leave_ok,
          "reason" => checked ? "authentic_instruction_set_verified" : "instruction_set_mismatch"
        }
      }
    end

    def live_malformed_rejected
      errors = []
      parsed_any = false
      begin
        parse_define_insn(MALFORMED_MISSING_ARROW_INSNS_DEF)
        parsed_any = true
      rescue ParseError => error
        errors << error.code
      end
      begin
        parse_define_insn(MALFORMED_MISSING_BODY_INSNS_DEF)
        parsed_any = true
      rescue ParseError => error
        errors << error.code
      end
      rejected = !parsed_any && errors == %w[missing_arrow missing_body_close]
      {
        "model_status" => rejected ? "refuted" : "unknown",
        "fail_closed" => false,
        "appendix" => appendix_for("malformed_insns_def_syntax_rejected"),
        "report" => {
          "parsed_insns" => [],
          "parsed_count" => 0,
          "opcodes" => [],
          "stack_deltas" => {},
          "parse_rejected" => !parsed_any,
          "rejected_errors" => errors,
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length
          },
          "reason" => rejected ? "malformed_insns_def_rejected: missing_arrow, missing_body_close" : "malformed_rejection_mismatch"
        }
      }
    end

    def live_unmodeled_fail_closed
      insn = insts_from_text(UNMODELED_C_MACRO_INSNS_DEF).first
      verdict = insn_verdict(insn)
      fail_closed = insn["has_unmodeled_c_macro"] &&
                    insn["unmodeled_macros"].include?("rb_vm_check_ints") &&
                    verdict == "unknown" &&
                    verdict != "proved"
      {
        "model_status" => "unknown",
        "fail_closed" => fail_closed,
        "appendix" => appendix_for("unmodeled_c_macro_fail_closed"),
        "report" => {
          "parsed_insns" => [insn],
          "parsed_count" => 1,
          "opcodes" => [insn["name"]],
          "stack_deltas" => {insn["name"] => insn["stack_delta"]},
          "has_unmodeled_c_macro" => insn["has_unmodeled_c_macro"],
          "unmodeled_macros" => insn["unmodeled_macros"],
          "verdict" => verdict,
          "fail_closed" => fail_closed,
          "never_proved" => verdict != "proved",
          "lowest_verdict" => insn_verdict(insn),
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "rubyvm_instruction_names_include" => {insn["name"] => instruction_names.include?(insn["name"])}
          },
          "reason" => fail_closed ? "unmodeled_c_macro_fail_closed_unknown: rb_vm_check_ints" : "unmodeled_gate_mismatch"
        }
      }
    end

    def live_stack_delta_composition
      text = [PUTOBJECT_INSNS_DEF, PUTOBJECT_INSNS_DEF, OPT_PLUS_INSNS_DEF, LEAVE_INSNS_DEF].join("\n")
      insns = insts_from_text(text)
      by_name = insns.to_h { |insn| [insn["name"], insn] }
      live = compile_live(COMPOSITION_LIVE_SOURCE)
      live_ops = live["instructions"]
      modeled = live_ops.all? { |row| by_name.key?(row["opcode"]) }
      sum_delta = 0
      depth = 0
      depth_trace = []
      delta_trace = []
      final_stack = []
      final_control = nil
      state = {"pc" => 0, "stack" => [], "locals" => []}
      lowered_ok = true
      live_ops.each_with_index do |row, index|
        insn = by_name[row["opcode"]]
        if insn.nil?
          modeled = false
          lowered_ok = false
          break
        end
        sum_delta += insn["stack_delta"]
        delta_trace << insn["stack_delta"]
        depth += insn["stack_delta"]
        depth_trace << depth
        next if !modeled || !lowered_ok

        operand = row["operands"].first
        state["arg"] = operand.is_a?(Integer) ? operand : nil
        state["local_index"] = operand.is_a?(Integer) ? operand : 0
        state["branch_target"] = 0
        step = lower_step(insn, state)
        if step["status"] != "ok"
          lowered_ok = false
          break
        end
        state["stack"] = step["stack"]
        state["locals"] = step["locals"]
        control = step["control"]
        if control["kind"] == "next"
          state["pc"] = control["pc"]
        elsif control["kind"] == "ret"
          final_control = control
          final_stack = step["stack"]
          break
        else
          lowered_ok = false
          break
        end
        final_stack = step["stack"] if index == live_ops.length - 1
      end
      final_stack = state["stack"] if final_stack.empty? && !state["stack"].empty?
      net_depth_change = depth_trace.last || 0
      live_eval = live["eval"]
      lowered_return = final_control && final_control["return_value"]
      checked = modeled && lowered_ok && live_eval == 5 && lowered_return == live_eval &&
                sum_delta == net_depth_change && sum_delta == final_stack.length &&
                live["base_opcodes"] == %w[putobject putobject opt_plus leave]
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("stack_delta_composition_program_check"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => insns.map { |insn| insn["name"] },
          "stack_deltas" => insns.to_h { |insn| [insn["name"], insn["stack_delta"]] },
          "delta_trace" => delta_trace,
          "depth_trace" => depth_trace,
          "sum_stack_delta" => sum_delta,
          "net_stack_depth_change" => net_depth_change,
          "composition_matches" => sum_delta == net_depth_change,
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "iseq" => live,
            "modeled_all_live_instructions" => modeled
          },
          "live_eval" => live_eval,
          "lowered_return_value" => lowered_return,
          "lowered_final_stack" => final_stack,
          "live_eval_matches" => lowered_return == live_eval,
          "reason" => checked ? "stack_delta_composition_verified" : "composition_mismatch"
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
      output_dir ||= Dir.mktmpdir("cruby_insns_def_parser_")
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
            "cruby_insns_def_parser_#{name}.lean",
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
      dir = output_dir || Dir.mktmpdir("cruby_insns_def_parser_all_")
      FileUtils.mkdir_p(dir)
      rows = SCENARIOS.map do |name|
        analyze({"scenario" => name}, File.join(dir, name), repo_root: repo_root)
      end
      {
        "work_id" => "W200",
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
          "work_id" => "W200",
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
          "work_id" => "W200",
          "status" => !rows.empty? && rows.all? { |row| row["status"] == "checked" && row.dig("certificate", "status") == "proved" } ? "checked" : "unknown",
          "scenarios" => rows,
          "unknowns" => ALWAYS_UNKNOWN.dup
        }.merge(ALWAYS_UNKNOWN)
      else
        report = analyze(spec, output_dir)
      end

      json = JSON.pretty_generate(report) + "\n"
      File.write(File.join(output_dir, "report.json"), json, encoding: "UTF-8")
      File.write(File.join(output_dir, "cruby_insns_def_parser_result.json"), json, encoding: "UTF-8")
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
