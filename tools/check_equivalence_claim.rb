#!/usr/bin/env ruby
# frozen_string_literal: true

# Run the pinned Lean kernel over an approved equivalence claim. The expected
# proposition is constructed from the claim file, then embedded with the
# claim's source files and elaborated. The output log records the elaborated
# theorem type, definitional-equality result, axiom closure, target commit, and
# dependency digests. This command writes the saved kernel log used by the
# proof-carrying positive fixture; it never upgrades a failed check.
require "json"
require "optparse"
require_relative "../lib/rails_formal/proof_carrying"

module CheckEquivalenceClaim
  P = RailsFormal::ProofCarrying
  ROOT = File.expand_path("..", __dir__)

  module_function

  def run(argv)
    options = { root: ROOT, lean_root: ROOT }
    OptionParser.new do |parser|
      parser.banner = "Usage: check_equivalence_claim.rb --claim CLAIM.json --commit COMMIT --output LOG.json"
      parser.on("--claim PATH") { |value| options[:claim] = File.expand_path(value) }
      parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      parser.on("--lean-root PATH") { |value| options[:lean_root] = File.expand_path(value) }
      parser.on("--commit HEX") { |value| options[:commit] = value }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    end.parse!(argv)

    raise OptionParser::MissingArgument, "--claim is required" unless options[:claim]
    raise OptionParser::MissingArgument, "--commit is required" unless options[:commit]

    claim = JSON.parse(File.read(options.fetch(:claim), encoding: "utf-8"))
    property = { "id" => claim.fetch("property"), "proof" => { "equivalence_claim" => {
      "path" => options.fetch(:claim), "sha256" => P.digest_file(options.fetch(:claim))
    } } }
    P.verify_equivalence_claim_document!(claim, property, options.fetch(:root))
    expected = P.equivalence_expected_proposition(claim)
    toolchain = P.toolchain_digest(options.fetch(:root))
    raise ArgumentError, "toolchain digest is unavailable" unless toolchain

    log = P.run_equivalence_kernel_check(
      claim: claim,
      claim_sha256: P.digest_file(options.fetch(:claim)),
      expected: expected,
      theorem: claim.dig("theorem", "name"),
      root: options.fetch(:root),
      lean_root: options.fetch(:lean_root),
      commit: options.fetch(:commit),
      toolchain_sha256: toolchain
    )
    log["claim_source"] = options.fetch(:claim)
    if options[:output]
      File.write(options[:output], JSON.pretty_generate(log) + "\n")
      warn "wrote kernel log to #{options[:output]}"
    else
      puts JSON.pretty_generate(log)
    end
    log.fetch("definitional_equality") == true ? 0 : 1
  rescue OptionParser::ParseError, ArgumentError, KeyError, JSON::ParserError,
         RailsFormal::ProofCarrying::InvalidSpec => error
    warn "check_equivalence_claim: #{error.message}"
    2
  end
end

exit CheckEquivalenceClaim.run(ARGV) if $PROGRAM_NAME == __FILE__
