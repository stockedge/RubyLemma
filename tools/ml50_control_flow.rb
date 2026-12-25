#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "digest"
require "tmpdir"
require_relative "../lib/ml50/control_flow"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/sdk/process_runner"

module ML50
  class ControlFlowReplay
    ROOT = File.expand_path("..", __dir__)
    DIR = "test/fixtures/ml50/cfg"
    CASES = %w[transfer exits spin].freeze
    THEOREMS = %w[compile_step compile_loop Transfer.init Transfer.preserve Transfer.exit_value
                  Transfer.terminates Transfer.total transfer_source spin_source
                  exit_paths fuel_boundary].freeze
    INPUTS = (-2..32).to_a.product([-4, 0, 1, 8, 9, 15]).freeze

    def initialize
      @sources = CASES.to_h { |name| [name, File.read(File.join(ROOT, DIR, "#{name}.rb"))] }
      @commands = []
    end

    def lean_program
      functions = @sources.map do |name, source|
        "def #{name}Run := #{ControlFlow.new(source).lean}"
      end.join("\n")
      <<~LEAN
        import ML50.ControlFlow
        open ML50.ExtendedIR.CFG

        #{functions}

        theorem transfer_source (n : Nat) :
            transferRun n (pair n 0) = .done (2 * (n : Int)) :=
          Transfer.total n

        theorem spin_source (fuel : Nat) (s : State) :
            spinRun fuel s = .unknown := by
          unfold spinRun
          rw [compile_loop]
          induction fuel generalizing s with
          | zero => rfl
          | succ k ih => exact ih _

        theorem exit_paths :
            exitsRun 1 (pair 7 9) = .done (-91) ∧
            exitsRun 1 (pair 6 9) = .done 10 ∧
            exitsRun 1 (pair 1 0) = .done 1 := by decide

        theorem fuel_boundary :
            transferRun 0 (pair 1 0) = .unknown ∧
            transferRun 0 (pair 0 5) = .done 5 := by decide

        -- A test is not a numeric return register. A reference introduced
        -- in one branch cannot escape to the sibling's smaller context.
        example (c : Test (Fin 2)) (newReg : Fin 3) : True := by
          have _valid : Block 2 := .branch c
            (.bind (.lit 1) (.ret (.ref newReg))) (.ret (.lit 0))
          fail_if_success
            have _bad : Block 2 := .ret c
          fail_if_success
            have _bad : Block 2 := .branch .always
              (.bind (.lit 1) (.ret (.ref newReg))) (.ret (.ref newReg))
          trivial

        #{THEOREMS.map { |name| "#print axioms #{name}" }.join("\n")}
        #{THEOREMS.map { |name| "#check #{name}" }.join("\n")}

        def render : Result → String
          | .unknown => "unknown"
          | .done v => toString v

        def main : IO Unit := do
          for i in [:35] do
            let x := Int.ofNat i - 2
            for y in ([-4, 0, 1, 8, 9, 15] : List Int) do
              let s := pair x y
              IO.println s!"{x},{y},{render (transferRun 32 s)},{render (exitsRun 32 s)},{render (spinRun 32 s)}"
          IO.println (render (transferRun 31 (pair 32 0)))
      LEAN
    end

    def invoke(argv, cwd: ROOT)
      result = @runner.run(argv, cwd: cwd, timeout_ms: 120_000)
      unless result.spawned? && result.exit_code == 0 && !result.timed_out? &&
             !result.stderr_truncated && !result.stdout_truncated
        raise "CFG command failed: #{result.spawn_error} #{result.stderr[0,250]} #{result.stdout[0,600]}"
      end
      @commands << { argv: argv.map { |arg| File.basename(arg) }, exit_code: result.exit_code,
                     stdout_sha256: Digest::SHA256.hexdigest(result.stdout),
                     stderr_sha256: Digest::SHA256.hexdigest(result.stderr) }
      result.stdout
    end

    def native(tmp, source)
      script = source + <<~RUBY

        (-2..32).each do |x|
          [-4, 0, 1, 8, 9, 15].each do |y|
            puts [x, y, evaluate(x,y)].join(",")
          end
        end
      RUBY
      File.binwrite(File.join(tmp, "loop.rb"), script)
      lines = invoke([RbConfig.ruby, "--disable-gems", "loop.rb"], cwd: tmp).lines(chomp: true)
      raise "incomplete native trace" unless lines.size == INPUTS.size
      lines.zip(INPUTS).map do |line, (x,y)|
        raise "bad native record" unless line.match?(/\A#{x},#{y},-?\d+\z/)
        Integer(line.split(",").last)
      end
    end

    def run
      Dir.mktmpdir("cfg96") do |tmp|
        @runner = SDK::ProcessRunner.new(stdout_path: File.join(tmp, "out"), stderr_path: File.join(tmp, "err"))
        commit = invoke(%w[git rev-parse HEAD]).strip
        version = invoke(%w[lake env lean --version]).strip
        invoke(%w[lake build ML50.ControlFlow])
        proof = lean_program
        path = File.join(tmp, "ControlFlowReplay.lean")
        File.binwrite(path, proof)
        lines = invoke(["lake", "env", "lean", "--run", path]).lines(chomp: true)
        axioms, statements = LeanAudit.consume(lines, THEOREMS, namespace: "ML50.ExtendedIR.CFG")
        raise "missing fuel boundary" unless lines.pop == "unknown"
        a, b = %w[transfer exits].map { |name| native(tmp, @sources.fetch(name)) }
        expected = INPUTS.each_with_index.map { |(x,y), i| [x,y,a[i],b[i],"unknown"].join(",") }
        raise "SSA/native disagreement" unless lines == expected
        mutant = native(tmp, @sources.fetch("exits").sub("y = y + x", "y = y + x + 1"))
        i = b.each_index.find { |index| b[index] != mutant[index] } or raise "mutation survived"
        files = %w[formal/ML50/ControlFlow.lean formal/ML50/ExtendedIR.lean lib/ml50/control_flow.rb
                   lib/ml50/sdk/process_runner.rb lib/ml50/lean_audit.rb tools/ml50_control_flow.rb test/ml50_control_flow_test.rb lean-toolchain] +
                CASES.map { |name| "#{DIR}/#{name}.rb" }
        { commit: commit, criteria: %w[96.C1 96.C2 96.C3 96.C4], ruby: RUBY_DESCRIPTION,
          lean: version, prism: Prism::VERSION, commands: @commands, axioms: axioms, statements: statements,
          files: files.to_h { |file| [file, Digest::SHA256.file(File.join(ROOT, file)).hexdigest] },
          generated_lean_sha256: Digest::SHA256.hexdigest(proof), domain: "x=-2..32, y=-4,0,1,8,9,15",
          finite_native_comparisons: 2 * INPUTS.size, infinite_model: "unknown for all fuel",
          counterexample: { input: INPUTS[i], original: b[i], mutant: mutant[i] },
          limitations: %w[scalar_two_local_subset prism_translation_trusted native_finite_inputs_only],
          trusted: %w[Lean.kernel Lean.runtime Prism Ruby SDK.ProcessRunner] }
      end
    end
  end
end

puts JSON.pretty_generate(ML50::ControlFlowReplay.new.run) if $PROGRAM_NAME == __FILE__
