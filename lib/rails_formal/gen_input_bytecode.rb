# frozen_string_literal: true
require_relative "gen_source_expectations"

module RailsFormal
  module GenInputBytecode
    module_function

    STACK = <<~LEAN
      inductive InputOp where
        | push (n : Int)
        | add
        | sub
        | mul
        | div
        | mod
        | neg
        | pos
      deriving Repr, DecidableEq

      def runInput : List InputOp → List (Option Int) → Option Int
        | [], [result] => result
        | .push n :: ops, stack => runInput ops (some n :: stack)
        | .pos :: ops, x :: stack => runInput ops (sourcePos x :: stack)
        | .neg :: ops, x :: stack => runInput ops (sourceNeg x :: stack)
        | .add :: ops, x :: y :: stack => runInput ops (sourceAdd y x :: stack)
        | .sub :: ops, x :: y :: stack => runInput ops (sourceSub y x :: stack)
        | .mul :: ops, x :: y :: stack => runInput ops (sourceMul y x :: stack)
        | .div :: ops, x :: y :: stack => runInput ops (sourceDiv y x :: stack)
        | .mod :: ops, x :: y :: stack => runInput ops (sourceMod y x :: stack)
        | _, _ => none
    LEAN

    def check(expressions,dir,compiled:nil)
      unknown = {"status"=>"unknown","reason"=>"unsupported_integer_program"}
      return unknown if expressions.empty? || (compiled && compiled.length != expressions.length)
      scanner = GenSourceExpectations.new
      scanner.scan(Prism.parse("").value,"","")
      claims = expressions.each_with_index.map do |src,i|
        parsed = Prism.parse(src)
        return unknown unless parsed.success? && parsed.value.statements.body.one?
        node = parsed.value.statements.body.first
        value = scanner.integer_input(node)
        term = GenSourceArithmetic.term(node,{})
        return unknown unless value && term
        iseq = compiled ? compiled[i] : RubyVM::InstructionSequence.compile(src)
        return unknown unless RubyVM::InstructionSequence === iseq
        frame = iseq.to_a
        return unknown unless frame[9] == :top && frame[12].empty?
        ops = frame.last.reject { |v| Integer === v || v == :RUBY_EVENT_LINE }
        return unknown unless ops.pop == [:leave] && ops.size.between?(1,512)
        program = ops.map { |op| decode(op) }
        return unknown if program.any?(&:nil?)
        <<~LEAN
          def runtimeInput#{i} : Int := #{value}
          theorem inputCompilation#{i} :
              (#{term} : Option Int) = some runtimeInput#{i} ∧
              runInput [#{program.join(", ")}] [] = some runtimeInput#{i} := by decide
        LEAN
      end
      GenAudit.verify(dir,"input_bytecode.lean",GenSourceArithmetic::PRELUDE + STACK + claims.join("\n"))
    rescue SyntaxError, ArgumentError, EncodingError
      unknown
    end

    def decode(insn)
      return nil unless insn.is_a?(Array)

      case insn[0]
      when :putobject
        return nil unless insn.length == 2 && insn[1].is_a?(Integer)
        ".push (#{insn[1]})"
      when :putobject_INT2FIX_0_
        return nil unless insn.length == 1
        ".push (0)"
      when :putobject_INT2FIX_1_
        return nil unless insn.length == 1
        ".push (1)"
      when :opt_plus, :opt_minus, :opt_mult, :opt_div, :opt_mod
        return nil unless insn.length == 2
        calldata = insn[1]
        return nil unless calldata.is_a?(Hash) &&
          calldata.keys.sort == [:flag, :mid, :orig_argc].sort &&
          calldata[:flag] == 16 &&
          calldata[:orig_argc] == 1

        expected_mid = {
          opt_plus: :+,
          opt_minus: :-,
          opt_mult: :*,
          opt_div: :/,
          opt_mod: :%
        }[insn[0]]
        return nil unless calldata[:mid] == expected_mid

        {
          opt_plus: ".add",
          opt_minus: ".sub",
          opt_mult: ".mul",
          opt_div: ".div",
          opt_mod: ".mod"
        }[insn[0]]
      when :opt_send_without_block
        return nil unless insn.length == 2
        calldata = insn[1]
        return nil unless calldata.is_a?(Hash) &&
          calldata.keys.sort == [:flag, :mid, :orig_argc].sort &&
          calldata[:flag] == 16 &&
          calldata[:orig_argc] == 0

        case calldata[:mid]
        when :+@
          ".pos"
        when :-@
          ".neg"
        else
          nil
        end
      else
        nil
      end
    end
  end
end
