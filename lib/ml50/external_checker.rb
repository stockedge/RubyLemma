# frozen_string_literal: true

require "digest"
require_relative "sdk/evidence"

module ML50
  module ExternalChecker
    class Unsupported < ArgumentError; end

    OPS = { "mul" => "bvmul", "add" => "bvadd", "xor" => "bvxor" }.freeze
    REG = /%[A-Za-z_0-9.]+/
    ARG = /(?:#{REG}|-?\d+)/
    SIGNATURE = /\Adefine (?:dso_local )?(?:noundef )?i32 @score\(i32 (?:noundef )?(#{REG}), i32 (?:noundef )?(#{REG})\)(?: (?:local_)?unnamed_addr)?(?: #\d+)? \{\z/
    BIN = /\A(#{REG}) = (mul|add|xor) i32 (#{ARG}), (#{ARG})\z/
    SPEC = "(bvxor (bvadd (bvmul x (_ bv13 32)) y) (_ bv37 32))"

    module_function

    def operand(token, names)
      return names.fetch(token) { raise Unsupported, "unknown register #{token}" } if token.start_with?("%")
      number = Integer(token, 10)
      raise Unsupported, "invalid i32" unless (-2**31...2**32).cover?(number)
      "(_ bv#{number % 2**32} 32)"
    end

    # Consume only freshly emitted compiler output. Module metadata is
    # outside this body checker and is retained in the evidence.
    def translate(ir)
      lines = ir.lines.map(&:strip).reject { |line| line.empty? || line.start_with?(";") }
      indices = lines.each_index.select { |i| lines[i].start_with?("define ") }
      raise Unsupported, "expected one definition" unless indices.size == 1
      body = lines.drop(indices.first)
      signature = SIGNATURE.match(body.shift) or raise Unsupported, "wrong ABI"
      names = { signature[1] => "x", signature[2] => "y" }
      raise Unsupported, "aliased registers" if names.size != 2
      body.shift if body.first&.match?(/\A(?:start|entry):\z/)
      smt = ["(set-logic QF_BV)", "(declare-const x (_ BitVec 32))", "(declare-const y (_ BitVec 32))"]
      while (m = BIN.match(body.first.to_s))
        body.shift
        dst, op, a, b = m.captures
        raise Unsupported, "SSA redefinition" if names.key?(dst)
        value = "(#{OPS.fetch(op)} #{operand(a, names)} #{operand(b, names)})"
        register = "v#{names.size}"
        smt << "(define-fun #{register} () (_ BitVec 32) #{value})"
        names[dst] = register
      end
      ret = /\Aret i32 (#{ARG})\z/.match(body.shift.to_s)
      raise Unsupported, "unsupported instruction or extra block" unless ret && body.shift == "}"
      result = operand(ret[1], names)
      smt << "(assert (distinct #{result} #{SPEC}))" << "(check-sat)"
      smt.join("\n") + "\n"
    end

    def verdict(result)
      return "timeout" if result.timed_out?
      return "unavailable" unless result.spawned?
      return "failure" unless result.exit_code == 0 && !result.signal && result.stderr.empty? &&
                              !result.stdout_truncated && !result.stderr_truncated
      case result.stdout.strip
      when "unsat" then "equivalent"
      when "sat" then "counterexample"
      when "unknown" then "unknown"
      else "failure"
      end
    end

    def binding(source, ir, query)
      raise Unsupported, "query does not match LLVM" unless translate(ir) == query
      [source, ir, query].map { |text| Digest::SHA256.hexdigest(text) }
    end
  end
end
