#!/usr/bin/env ruby
# frozen_string_literal: true

# Regenerate the neutral full-equivalence fixture used by
# test/proof_integrity_test.rb. The fixture is deliberately small and neutral:
# it contains no customer data and no production claim. The kernel log is
# produced by the real Lean elaborator, not written by hand.
require "json"
require "time"
require_relative "../lib/rails_formal/proof_carrying"

module GenerateProofIntegrityFixture
  ROOT = File.expand_path("..", __dir__)
  P = RailsFormal::ProofCarrying
  COMMIT = "a" * 40
  DIR = File.join(ROOT, "test/fixtures/proof_integrity")
  SOURCE = "Examples/NeutralBusiness.lean"
  THEOREM = "Examples.NeutralBusiness.specTotal_eq_implTotal"
  MODULE = "Examples.NeutralBusiness"

  module_function

  def write(path, value)
    full = File.join(ROOT, path)
    FileUtils.mkdir_p(File.dirname(full))
    File.write(full, value.is_a?(String) ? value : JSON.pretty_generate(value) + "\n")
  end

  def run
    FileUtils.mkdir_p(DIR)
    source_digest = P.digest_file(File.join(ROOT, SOURCE))
    claim = {
      "schema_version" => 1,
      "kind" => "rails_formal_equivalence_claim",
      "property" => "neutral_business_total",
      "target_commit" => COMMIT,
      "spec" => {
        "module" => MODULE, "source" => SOURCE, "sha256" => source_digest,
        "function" => "#{MODULE}.specTotal"
      },
      "implementation" => {
        "module" => MODULE, "source" => SOURCE, "sha256" => source_digest,
        "function" => "#{MODULE}.implTotal",
        "ast" => { "format" => "lean_named_definitions", "function" => "#{MODULE}.implTotal" }
      },
      "theorem" => {
        "name" => THEOREM, "module" => MODULE, "source" => SOURCE, "sha256" => source_digest
      },
      "semantics" => {
        "kind" => "total_function_equality",
        "version" => 1,
        "observation_scope" => "all_inputs",
        "binder" => "o",
        "allowed_inputs" => { "kind" => "all_values_of_type", "type" => "#{MODULE}.Order" },
        "observations" => [{
          "name" => "net_total",
          "spec_function" => "#{MODULE}.specTotal",
          "implementation_function" => "#{MODULE}.implTotal",
          "result_type" => "Nat"
        }],
        "assumptions" => []
      },
      "kernel" => { "mode" => "embedded_source" }
    }
    claim_path = "test/fixtures/proof_integrity/equivalence_claim.json"
    write(claim_path, claim)
    claim_digest = P.digest_file(File.join(ROOT, claim_path))

    toolchain = P.toolchain_digest(ROOT)
    raise "toolchain digest is unavailable" unless toolchain

    log = P.run_equivalence_kernel_check(
      claim: claim, claim_sha256: claim_digest,
      expected: P.equivalence_expected_proposition(claim),
      theorem: THEOREM, root: ROOT, commit: COMMIT, toolchain_sha256: toolchain
    )
    raise "fixture theorem is not definitionally equal" unless log["definitional_equality"] == true

    log_path = "test/fixtures/proof_integrity/kernel_log.json"
    write(log_path, log)
    log_digest = P.digest_file(File.join(ROOT, log_path))

    evidence = { "observed" => "neutral order totals", "status" => "passed" }
    write("test/fixtures/proof_integrity/evidence.json", evidence)
    contract = { "property" => "neutral_business_total", "observation" => "net_total" }
    write("test/fixtures/proof_integrity/contract.json", contract)

    extraction_path = "test/fixtures/proof_integrity/theorem_evidence.json"
    _out, err, status = Open3.capture3(
      "ruby", "tools/extract_theorem_evidence.rb", "--theorems", THEOREM,
      "--output", File.join(ROOT, extraction_path), chdir: ROOT
    )
    raise "theorem extraction failed: #{err}" unless status.success?

    property = {
      "id" => "neutral_business_total",
      "descriptive_spec" => "the sample observes the neutral net total for one order",
      "normative_spec" => "for every order, the approved specification and implementation return the same net total",
      "assumptions" => [],
      "evidence" => [{
        "kind" => "test", "path" => "test/fixtures/proof_integrity/evidence.json",
        "sha256" => P.digest_file(File.join(ROOT, "test/fixtures/proof_integrity/evidence.json")),
        "commit" => COMMIT
      }],
      "contract" => "test/fixtures/proof_integrity/contract.json",
      "implementation" => {
        "status" => "passed",
        "files" => [SOURCE],
        "run" => { "path" => "test/fixtures/proof_integrity/run.json", "sha256" => nil }
      },
      "proof" => {
        "kind" => "lean",
        "strength" => "full_equivalence",
        "theorem" => THEOREM,
        "source" => SOURCE,
        "source_sha256" => source_digest,
        "proposition" => P.equivalence_expected_proposition(claim),
        "proposition_sha256" => P.equivalence_claim_binding({ "id" => "neutral_business_total", "proof" => {
          "equivalence_claim" => { "path" => claim_path, "sha256" => claim_digest }
        } }, ROOT).fetch("expected_proposition_sha256"),
        "axioms" => Array(log["axioms"]),
        "extraction" => { "path" => extraction_path, "sha256" => P.digest_file(File.join(ROOT, extraction_path)) },
        "equivalence_claim" => { "path" => claim_path, "sha256" => claim_digest },
        "kernel" => {
          "checker" => P::KERNEL_CHECKER,
          "replay" => "saved",
          "log" => { "path" => log_path, "sha256" => log_digest },
          "claim_sha256" => claim_digest,
          "theorem_type_sha256" => log["theorem_type_sha256"],
          "expected_proposition_sha256" => log["expected_proposition_sha256"],
          "axioms" => Array(log["axioms"]),
          "target_commit" => COMMIT,
          "toolchain" => { "lean" => "4.36.0" }
        },
        "commit" => COMMIT
      },
      "approval" => {
        "status" => "approved",
        "reviewer" => "repository reviewer",
        "reason" => "approved neutral business observation",
        "expires_at" => "2027-12-31T00:00:00Z"
      },
      "binding" => { "commit" => COMMIT },
      "boundary" => "neutral synthetic Lean fixture; not a production business claim"
    }

    binding = P.compute_binding(property, root: ROOT)
    property["implementation"]["run"]["sha256"] = begin
      path = "test/fixtures/proof_integrity/run.json"
      write(path, {
        "command" => "ruby tools/generate_proof_integrity_fixture.rb",
        "result" => "passed", "exit_code" => 0, "commit" => COMMIT,
        "input_sha256" => binding.fetch("implementation_sha256"),
        "equivalence_claim_sha256" => binding.fetch("equivalence_claim_sha256"),
        "expected_proposition_sha256" => binding.fetch("expected_proposition_sha256")
      })
      P.digest_file(File.join(ROOT, path))
    end

    %w[spec_sha256 implementation_sha256 contract_sha256 toolchain_sha256
       equivalence_claim_sha256 expected_proposition_sha256 kernel_log_sha256].each do |field|
      property["proof"][field] = binding.fetch(field)
      property["approval"][field] = binding.fetch(field)
    end
    property["approval"]["commit"] = COMMIT

    document = {
      "schema_version" => 2,
      "workflow" => "proof_integrity",
      "trust_base" => ["Lean 4.36 kernel", "approved neutral claim"],
      "properties" => [property]
    }
    write("test/fixtures/proof_integrity/proof_carrying.json", document)
    puts "wrote proof-integrity fixture to #{DIR}"
  end
end

require "fileutils"
GenerateProofIntegrityFixture.run if $PROGRAM_NAME == __FILE__
