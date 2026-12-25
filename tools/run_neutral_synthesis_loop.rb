#!/usr/bin/env ruby
# frozen_string_literal: true

# #59 R3/R5 evidence run: SMT witness -> neutral Ruby implementation execution
# -> measured observation -> resynthesis -> version-space exclusion. The tool
# writes the per-step digests and the final version-space status. A missing
# solver is a tool error, never a fabricated observation.
require "json"
require "optparse"
require "rbconfig"
require_relative "../lib/rails_formal/domain_synthesis"
require_relative "../lib/rails_formal/policy_expression_synthesizer"
require_relative "../lib/rails_formal/policy_witness_concretizer"
require_relative "../test/fixtures/synthesis/neutral_policy"

module RunNeutralSynthesisLoop
  module_function

  def run(argv)
    options = {}
    OptionParser.new do |parser|
      parser.on("--output PATH") { |value| options[:output] = value }
      parser.on("--markdown PATH") { |value| options[:markdown] = value }
      parser.on("--archive DIR") { |value| options[:archive] = value }
    end.parse!(argv)
    executable = ENV["Z3_BIN"] || RailsFormal::PolicyExpressionDistinguisher::Z3_EXECUTABLE
    unless system(executable, "--version", out: File::NULL, err: File::NULL)
      warn "run_neutral_synthesis_loop: z3 is not available; no loop was run"
      return 2
    end

    archive = options[:archive] ? RailsFormal::PolicyWitnessConcretizer::RegressionArchive.new(options[:archive]) : nil
    loop_result = run_loop(archive:)
    observations = loop_result.fetch("observations")
    version_space = RailsFormal::DomainSynthesis::VersionSpace.new(
      expressions: ["admin", "admin and active"], rows: observations
    ).analyze
    report = {
      "schema_version" => 1,
      "kind" => "rails_formal_neutral_synthesis_loop_evidence",
      "environment" => {
        "ruby" => RUBY_VERSION,
        "platform" => RbConfig::CONFIG["host_os"],
        "z3_version" => z3_version(executable)
      },
      "loop" => loop_result,
      "version_space" => {
        "status" => version_space.fetch("status"),
        "combined_status" => version_space.fetch("combined_status"),
        "minimal_candidates" => version_space.fetch("minimal_candidates"),
        "inconsistent" => version_space.fetch("inconsistent"),
        "semantic_uniqueness" => {
          "status" => version_space.dig("semantic_uniqueness", "status"),
          "pairs" => version_space.dig("semantic_uniqueness", "pairs").map do |pair|
            pair.slice("left", "right", "status", "witness", "witness_verification", "script_sha256")
          end
        },
        "allowed_domain" => version_space.fetch("allowed_domain"),
        "trust_boundary" => version_space.fetch("trust_boundary")
      }
    }
    text = JSON.pretty_generate(report)
    options[:output] ? File.write(options.fetch(:output), text + "\n") : puts(text)
    File.write(options.fetch(:markdown), markdown(report)) if options[:markdown]
    0
  rescue ArgumentError, KeyError, Errno::ENOENT => error
    warn "run_neutral_synthesis_loop: #{error.message}"
    2
  end

  def run_loop(archive:)
    implementation = NeutralSynthesisFixture::AllowByAdmin
    facts = {
      "variables" => [{ "name" => "admin", "type" => "bool" }, { "name" => "active", "type" => "bool" }],
      "insufficient_observation_groups" => [],
      "rows" => [
        { "values" => { "admin" => "false", "active" => "true" }, "result" => false },
        { "values" => { "admin" => "true", "active" => "true" }, "result" => true }
      ]
    }
    pair = { "policy" => "NeutralAdminPolicy", "predicate" => "allow?", "pair" => "admin vs admin and active",
             "left" => "admin", "right" => "admin and active" }
    executor = lambda do |witness, _pair, plan: nil|
      admin = witness.fetch("admin")
      active = witness.fetch("active")
      result = implementation.allow?(admin:, active:)
      {
        "status" => "observed",
        "row_values" => { "admin" => admin.to_s, "active" => active.to_s },
        "result" => result,
        "trace" => { "module" => implementation.name, "implementation" => implementation::IMPLEMENTATION,
                     "inputs" => { "admin" => admin, "active" => active }, "result" => result },
        "implementation_digest" => implementation.digest
      }
    end
    RailsFormal::PolicyWitnessConcretizer::ResynthesisLoop.new(
      facts:, pairs: [pair],
      smt_provider: ->(current_facts, current_pair) do
        RailsFormal::PolicyExpressionDistinguisher.distinguish(
          current_facts, current_pair.fetch("left"), current_pair.fetch("right"), integer_domain: :full
        )
      end,
      executor:, archive:,
      synthesizer: ->(current_facts) { RailsFormal::PolicyExpressionSynthesizer.synthesize(current_facts, max_size: 4) }
    ).run(max_rounds: 2)
  end

  def z3_version(executable)
    IO.popen([executable, "--version"], err: File::NULL, &:read).to_s.lines.first.to_s.strip
  rescue SystemCallError
    nil
  end

  def markdown(report)
    result = report.dig("loop", "pairs", 0)
    attempt = result.fetch("attempts").first
    lines = ["# Neutral synthesis closed loop", ""]
    lines << "Real Z3 witness: `#{JSON.generate(attempt.fetch('witness'))}`"
    lines << ""
    lines << "| step | value |"
    lines << "| --- | --- |"
    lines << "| implementation | `#{attempt.dig('digests', 'implementation_sha256')}` |"
    lines << "| SMT script | `#{attempt.dig('digests', 'smt_script_sha256')}` |"
    lines << "| witness | `#{attempt.dig('digests', 'witness_sha256')}` |"
    lines << "| measured row | `#{JSON.generate(attempt.dig('judgement', 'actual_result'))}` |"
    lines << "| resynthesized expression | `#{result['expression']}` |"
    lines << "| classification | `#{result['classification']}` |"
    lines << "| version-space outcome | `#{report.dig('version_space', 'combined_status')}` |"
    lines << ""
    lines << "The observation was produced by executing `#{report.dig('loop', 'pairs', 0, 'policy')}` and was not supplied by the test."
    lines.join("\n") + "\n"
  end
end

exit RunNeutralSynthesisLoop.run(ARGV) if $PROGRAM_NAME == __FILE__
