# frozen_string_literal: true

require "digest"
require "json"
require "tmpdir"
require_relative "../../tools/rails_formal"

module RailsFormal
  module FeeModelReplay
    module_function

    SOURCE = File.expand_path("../../formal/ML50/DogfoodPolicy.lean", __dir__)
    THEOREMS = %w[correct shared_fee null_output range_preserves incompatible_751 fallback_correct word_refines].freeze
    STANDARD = %w[propext Classical.choice Quot.sound].freeze

    def axioms(lines)
      THEOREMS.to_h do |name|
        prefix = "'ML50.DogfoodPolicy.#{name}' "
        matches = lines.select { |line| line.start_with?(prefix) }
        raise ArgumentError, "missing or duplicate theorem #{name}" unless matches.one?

        message = matches.first.delete_prefix(prefix)
        if message == "does not depend on any axioms"
          [name, []]
        else
          match = /\Adepends on axioms: \[([^\]]+)\]\z/.match(message)
          raise ArgumentError, "invalid axiom list for #{name}" unless match
          names = match[1].split(", ")
          raise ArgumentError, "unexpected axiom for #{name}" unless (names - STANDARD).empty?

          [name, names]
        end
      end
    end

    def run(policy, abi)
      result = { status: "incomplete", scope: "pure_model_only", runs: {} }
      source = File.binread(SOURCE)
      result[:source_sha256] = Digest::SHA256.hexdigest(source)
      Dir.mktmpdir("fee-model") do |dir|
        File.binwrite(File.join(dir, "DogfoodPolicy.lean"), source)
        lean = ENV.fetch("LEAN_BIN", "lean")
        version, _, code = RailsFormalCLI.capture([lean, "--version"], chdir: dir, timeout: 30)
        raise ArgumentError, "Lean version unavailable" unless code.zero? && version.start_with?("Lean (version ")
        result[:version] = version.strip
        { policy: policy, abi: abi }.each do |kind, expected|
          argv = [lean, "--run", "DogfoodPolicy.lean"]
          argv << "--abi" if kind == :abi
          entry = result[:runs][kind] = { argv: argv }
          out, err, code = RailsFormalCLI.capture(argv, chdir: dir, timeout: 120)
          entry.merge!(exit: code, stdout_sha256: Digest::SHA256.hexdigest(out),
                       stderr_sha256: Digest::SHA256.hexdigest(err))
          unless code.zero?
            entry[:diagnostic] = (err.empty? ? out : err).lines.first(4).join.strip
            raise ArgumentError, "Lean #{kind} failed (#{code})"
          end
          raise ArgumentError, "unexpected Lean diagnostics" unless err.empty? && !out.include?("sorryAx")

          messages, data = out.lines.map(&:strip).partition { |line| line.start_with?("'ML50.DogfoodPolicy.") }
          entry[:axioms] = axioms(messages)
          rows = data.map { |line| kind == :abi ? JSON.parse(line) : line.split(",", -1).map { |n| Integer(n, 10) } }
          entry[:count] = rows.size
          raise ArgumentError, "incomplete #{kind} enumeration" unless rows.size == expected.size
          entry[:differences] = expected.zip(rows).reject { |reference, actual| reference.eql?(actual) }
        end
      end
      result[:status] = result[:runs].values.all? { |row| row[:differences].empty? } ? "model_agrees" : "model_differs"
      result
    rescue SystemCallError, ArgumentError, JSON::ParserError, Timeout::Error => e
      result.merge(error: e.message)
    end
  end
end
