# frozen_string_literal: true

require "open3"
require "tempfile"
require "digest"
require "json"

module RailsFormal
  module ML50Kernel
    ROOT = File.expand_path("../..", __dir__)
    IDENTIFIER = /\A[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*\z/
    class Failure < ArgumentError; end
    module_function

    def run(*command)
      output, status = Open3.capture2e(*command, chdir: ROOT)
      raise Failure, "#{command.first} failed: #{output[0, 300]}" unless status.success?
      output
    rescue SystemCallError => e
      raise Failure, e.message
    end

    def inspect_theorem(mod, name)
      raise Failure, "invalid Lean identifier" unless [mod, name].all? { |s| s.is_a?(String) && IDENTIFIER.match?(s) }
      Tempfile.create(["ml50-audit", ".lean"]) do |file|
        file.binmode
        file.write(<<~LEAN)
          import Lean
          import #{mod}
          open Lean
          run_cmd do
            let .thmInfo info := (← getConstInfo ``#{name}) | throwError "expected theorem"
            let env ← getEnv
            let some idx := env.getModuleIdxFor? info.name | throwError "unknown owner"
            IO.println (env.header.moduleNames[idx.toNat]!)
            IO.println (Json.str (reprStr info.type)).compress
          #print axioms #{name}
        LEAN
        file.close
        lines = run("lake", "env", "lean", "-DwarningAsError=true", file.path).lines.map(&:strip)
        raise Failure, "wrong theorem module or unexpected output" unless lines.size == 3 && lines.first == mod
        type = JSON.parse(lines[1])
        raise Failure, "empty theorem type" unless type.is_a?(String) && !type.empty?
        match = /\A'#{Regexp.escape(name)}' (?:does not depend on any axioms|depends on axioms: \[([\w., ]+)\])\z/.match(lines.last)
        raise Failure, "invalid axiom audit" unless match
        axioms = match[1].to_s.split(", ").sort
        raise Failure, "unapproved axioms" unless (axioms - %w[propext Classical.choice Quot.sound]).empty?
        { "lean_type_sha256" => Digest::SHA256.hexdigest(type), "axioms" => axioms }
      end
    rescue JSON::ParserError => e
      raise Failure, e.message
    end

    def verify!(expected, version)
      mod = expected.fetch("lean_module")
      raise Failure, "invalid module" unless mod.is_a?(String) && IDENTIFIER.match?(mod)
      actual = run("lake", "env", "lean", "--version")
      raise Failure, "Lean version mismatch" unless actual.start_with?("Lean (version #{version},")
      run("lake", "build", mod)
      result = inspect_theorem(mod, expected.fetch("name"))
      raise Failure, "unexpected Lean type" unless result["lean_type_sha256"] == expected["lean_type_sha256"]
      raise Failure, "axiom closure mismatch" unless result["axioms"] == expected.fetch("axioms").sort
      run("lake", "env", "leanchecker", "--fresh", mod)
      result
    end
  end
end
