#!/usr/bin/env ruby
# frozen_string_literal: true

# Audits the Lean proofs that PolicyExpressionLeanSemantics generates at runtime.
#
# The generator itself decides whether a proof compiled and parses `#print axioms`
# from its output. This tool re-drives every generated source through
# `test/verify_proofs.lean`, which:
#   * re-elaborates the source in a fresh frontend environment,
#   * appends an independent `#check (theorem_name : expected_statement)`,
#   * recomputes the kernel axiom closure and compares it with the recorded result,
#   * rejects sorryAx, user axioms, unrestricted bv_decide axioms, unknown statuses,
#     and generated files that do not import the audited root module.
#
# The `--self-test` mode drives positive and negative fixture sources through the
# same gate. It is deterministic, needs no network, and is run by
# `test/audit_proofs_test.sh` and by `scripts/audit_proofs.sh`.
require "fileutils"
require "json"
require "open3"
require "optparse"
require "tmpdir"
require_relative "../lib/rails_formal/policy_expression_lean_semantics"
require_relative "../lib/rails_formal/policy_expression_domain"

module AuditGeneratedLeanProofs
  ROOT = File.expand_path("..", __dir__)
  Semantics = RailsFormal::PolicyExpressionLeanSemantics
  PE = RailsFormal::PolicyExpression
  Domain = RailsFormal::PolicyExpressionDomain
  PROVED_STATUSES = %w[
    proved_propositionally proved_in_semantics proved_under_domain_constraints
    proved_by_kernel_decide proved_by_bv_decide
  ].freeze
  THEOREM_NAME = "policy_expressions_equivalent"
  REQUIRED_IMPORTS = ["Rails.PolicyExpression"].freeze

  Case = Struct.new(:id, :left, :right, :types, :facts, keyword_init: true)
  Scenario = Struct.new(:id, :source, :fixture, :scan_root, :scan_roots, :expect_failure,
                        :expected_message, keyword_init: true)

  module_function

  def dynamic_cases
    count = "sql_role_rows_0a1b2c_count"
    domain_facts = {
      "variables" => [{ "name" => count, "type" => "int" },
                      { "name" => "#{count}_is_nil", "type" => "bool" }],
      "rows" => [
        { "example" => "row-0", "values" => { count => "1", "#{count}_is_nil" => "false" }, "result" => true },
        { "example" => "row-1", "values" => { count => "0", "#{count}_is_nil" => "false" }, "result" => false }
      ]
    }
    [
      Case.new(id: "propositional", left: "(admin and operator) or (admin and not(operator))",
               right: "admin", types: { "admin" => "bool", "operator" => "bool" }),
      Case.new(id: "semantic-int", left: "x > 0", right: "0 < x", types: { "x" => "int" }),
      Case.new(id: "semantic-set", left: "s.contains(0) and s.size() > 0", right: "s.contains(0)",
               types: { "s" => "Set[int]" }),
      Case.new(id: "domain-constraints", left: "not(#{count}_is_nil) and #{count} > 0", right: "#{count} > 0",
               types: { count => "int", "#{count}_is_nil" => "bool" }, facts: domain_facts)
    ]
  end

  # The expected full theorem type is rebuilt from the two Ruby ASTs with the
  # public Lean-expression printer, independently of the generator's statement
  # assembly. The generated source is also asked to elaborate
  # `#check (theorem : this_type)`; a mismatch is a hard failure.
  def expected_statement(kase, result)
    left = PE.parse(kase.left)
    right = PE.parse(kase.right)
    left_lean = Semantics.lean_expr(left, kase.types)
    right_lean = Semantics.lean_expr(right, kase.types)
    invariant, = Semantics.set_invariants(left, right, kase.types)
    conclusion = "#{invariant}WellTyped policyTypes #{left_lean} ∧ " \
                 "WellTyped policyTypes #{right_lean} ∧ " \
                 "(evalBool env #{left_lean}).isSome = true ∧ " \
                 "(evalBool env #{right_lean}).isSome = true ∧ " \
                 "evalBool env #{left_lean} = evalBool env #{right_lean}"
    case result.fetch("method")
    when "propositional"
      "(env : Env) → (hl : AtomsOk env #{left_lean}) → (hr : AtomsOk env #{right_lean}) → " \
        "#{conclusion}"
    when "semantic", "semantic_under_domain"
      constraints = if result.fetch("method") == "semantic_under_domain"
        Domain.constraints_for(kase.facts, (PE.variables(left) + PE.variables(right)).uniq)
      else
        []
      end
      names = (PE.variables(left) + PE.variables(right) + constraints.flat_map(&:variables)).uniq.sort
      index = names.each_with_index.to_h
      binders = names.map do |name|
        lean_type, constructor = Semantics::LEAN_TYPE_BY_FACT_TYPE.fetch(kase.types.fetch(name))
        "(v#{index.fetch(name)} : #{lean_type}) → " \
          "(h#{index.fetch(name)} : env #{Semantics.lean_string(name)} = some (.#{constructor} v#{index.fetch(name)}))"
      end
      domain_binders = constraints.each_with_index.map do |constraint, position|
        "(d#{position} : #{Semantics.lean_constraint(constraint, index, kase.types)})"
      end
      (["(env : Env)"] + binders + domain_binders).join(" → ") + " → " + conclusion
    else
      raise "unsupported proof method #{result.fetch('method').inspect}"
    end
  end

  def expected_binders(kase, result)
    return 3 if result.fetch("method") == "propositional"

    left = PE.parse(kase.left)
    right = PE.parse(kase.right)
    constraints = result.fetch("method") == "semantic_under_domain" ?
      Domain.constraints_for(kase.facts, (PE.variables(left) + PE.variables(right)).uniq) : []
    names = (PE.variables(left) + PE.variables(right) + constraints.flat_map(&:variables)).uniq
    # Each free variable contributes a value binder and an `env name = some ...` binder.
    1 + (2 * names.length) + constraints.length
  end

  def fixture_entry(kase, result, path)
    {
      "path" => path,
      "theorem_name" => THEOREM_NAME,
      "statement" => expected_statement(kase, result),
      "expected_status" => result.fetch("status"),
      "expected_axioms" => Array(result["axioms"]),
      "expected_binders" => expected_binders(kase, result),
      "allowed_bv_decide" => result.fetch("lean_source").include?("bv_decide")
    }
  end

  def generated_entries(directory)
    dynamic_cases.map do |kase|
      result = Semantics.prove(kase.left, kase.right, kase.types, facts: kase.facts)
      unless PROVED_STATUSES.include?(result.fetch("status"))
        raise "case #{kase.id} was not proved: #{result.fetch('status')} #{result['reason'] || result['attempts']}"
      end
      path = File.join(directory, "#{kase.id}.lean")
      File.write(path, result.fetch("lean_source"))
      fixture_entry(kase, result, path).merge("case" => kase.id)
    end
  end

  def run_verify_proofs(environment)
    Open3.capture2e(environment, "lake", "env", "lean", "test/verify_proofs.lean", chdir: ROOT)
  end

  def write_manifest(directory, entries, required_imports: REQUIRED_IMPORTS)
    path = File.join(directory, "generated-proof-manifest.json")
    File.write(path, JSON.pretty_generate({ "required_imports" => required_imports, "sources" => entries }) + "\n")
    path
  end

  def audit(directory, json_output: nil, artifacts: nil)
    entries = generated_entries(directory)
    manifest = write_manifest(directory, entries)
    environment = { "PROOF_AUDIT_FIXTURE_MANIFEST" => manifest }
    output, status = run_verify_proofs(environment)
    report = {
      "status" => status.success? ? "passed" : "failed",
      "cases" => entries.map { |entry| entry.reject { |key, _| key == "statement" } },
      "lean_output" => output.lines.last(40).join
    }
    File.write(json_output, JSON.pretty_generate(report) + "\n") if json_output
    unless status.success?
      preserve(artifacts, directory)
      warn output
      raise "generated proof audit failed (#{entries.length} cases)"
    end
    puts "Audited #{entries.length} generated Lean proofs through test/verify_proofs.lean: " \
         "#{entries.map { |entry| entry.fetch('case') }.join(', ')}"
    report
  end

  def fixture_source(imports: true, body:)
    prefix = imports ? "import Rails.PolicyExpression\nopen Rails.PolicyExpression\n\n" : ""
    "#{prefix}#{body}\n"
  end

  # Deterministic positive and negative scenarios. Each is fed to the real
  # test/verify_proofs.lean gate; the expectation is part of the fixture.
  def scenarios
    truth = "True"
    true_body = "theorem #{THEOREM_NAME} : True := trivial\n"
    bad_axiom_body = "axiom auditFixtureAxiom : False\ntheorem #{THEOREM_NAME} : True := auditFixtureAxiom.elim\n"
    unused_axiom_body = "axiom auditFixtureUnused : False\ntheorem #{THEOREM_NAME} : True := trivial\n"
    sorry_body = "theorem #{THEOREM_NAME} : True := by sorry\n"
    real_statement = "(env : Env) (hl : AtomsOk env (.var \"a\")) (hr : AtomsOk env (.var \"b\")) :\n" \
                     "  evalBool env (.var \"a\") = evalBool env (.var \"b\")"
    base = {
      "theorem_name" => THEOREM_NAME, "statement" => truth, "expected_status" => "proved_by_kernel_decide",
      "expected_axioms" => [], "expected_binders" => 0, "allowed_bv_decide" => false
    }
    [
      Scenario.new(id: "positive-imported", source: fixture_source(body: true_body),
                   fixture: base, expect_failure: false),
      Scenario.new(id: "negative-unimported", source: fixture_source(imports: false, body: true_body),
                   fixture: base, expect_failure: true,
                   expected_message: "not tied to the audited root import"),
      Scenario.new(id: "negative-bad-axiom", source: fixture_source(body: bad_axiom_body),
                   fixture: base.merge("expected_axioms" => ["auditFixtureAxiom"]), expect_failure: true,
                   expected_message: "depends on disallowed axioms"),
      Scenario.new(id: "negative-unused-axiom", source: fixture_source(body: unused_axiom_body),
                   fixture: base, expect_failure: true, expected_message: "User-declared axioms"),
      Scenario.new(id: "negative-unevaluated-rhs", source: fixture_source(body: true_body),
                   fixture: base.merge("statement" => real_statement, "expected_binders" => 3),
                   expect_failure: true, expected_message: "did not elaborate"),
      Scenario.new(id: "negative-sorry", source: fixture_source(body: sorry_body),
                   fixture: base.merge("expected_axioms" => ["sorryAx"]), expect_failure: true,
                   expected_message: "disallowed axioms"),
      Scenario.new(id: "negative-unverified-status", source: fixture_source(body: true_body),
                   fixture: base.merge("expected_status" => "not_proved"), expect_failure: true,
                   expected_message: "is not a proved status"),
      Scenario.new(id: "negative-mismatched-axioms", source: fixture_source(body: true_body),
                   fixture: base.merge("expected_axioms" => ["propext"]), expect_failure: true,
                   expected_message: "does not match the recorded audit result")
    ]
  end

  def self_test(directory, json_output: nil)
    failures = []
    results = scenarios.map do |scenario|
      scenario_dir = File.join(directory, scenario.id)
      FileUtils.mkdir_p(File.join(scenario_dir, "Rails"))
      source_path = File.join(scenario_dir, "Fixture.lean")
      File.write(source_path, scenario.source)
      fixture = scenario.fixture.merge("path" => source_path)
      manifest = write_manifest(scenario_dir, [fixture])
      environment = { "PROOF_AUDIT_FIXTURE_MANIFEST" => manifest, "PROOF_AUDIT_SKIP_STATIC" => "1" }
      if scenario.scan_roots
        environment["PROOF_AUDIT_SCAN_ROOT"] = scenario_dir
        environment["PROOF_AUDIT_PROJECT_ROOTS"] = scenario.scan_roots
        environment.delete("PROOF_AUDIT_SKIP_STATIC")
      end
      output, status = run_verify_proofs(environment)
      matched = scenario.expect_failure ? !status.success? : status.success?
      message_matched = !scenario.expected_message || output.include?(scenario.expected_message)
      failures << [scenario.id, status.exitstatus, output] unless matched && message_matched
      { "id" => scenario.id, "expectation" => scenario.expect_failure ? "rejected" : "accepted",
        "result" => status.success? ? "accepted" : "rejected",
        "message_matched" => message_matched }
    end
    unimported_source = File.join(directory, "unimported-project", "Rails", "Orphan.lean")
    FileUtils.mkdir_p(File.dirname(unimported_source))
    File.write(unimported_source, "-- intentionally not imported by Rails.lean\n")
    environment = {
      "PROOF_AUDIT_SCAN_ROOT" => File.join(directory, "unimported-project"),
      "PROOF_AUDIT_PROJECT_ROOTS" => "Rails"
    }
    output, status = run_verify_proofs(environment)
    matched = !status.success? && output.include?("not imported")
    failures << ["negative-unimported-project-module", status.exitstatus, output] unless matched
    results << { "id" => "negative-unimported-project-module", "expectation" => "rejected",
                 "result" => status.success? ? "accepted" : "rejected", "message_matched" => matched }

    output, status = run_verify_proofs({})
    matched = status.success? && output.include?("Verified") && output.include?("Rails.PolicyExpression")
    failures << ["positive-static-audit", status.exitstatus, output] unless matched
    results << { "id" => "positive-static-audit", "expectation" => "accepted",
                 "result" => status.success? ? "accepted" : "rejected", "message_matched" => matched }

    report = { "status" => failures.empty? ? "passed" : "failed", "scenarios" => results }
    File.write(json_output, JSON.pretty_generate(report) + "\n") if json_output
    failures.each { |id, code, output| warn "FAILED self-test #{id} (exit #{code})\n#{output}" }
    raise "proof-audit fixture self-test failed: #{failures.map(&:first).join(', ')}" unless failures.empty?

    puts "Proof-audit fixture self-test passed (#{results.length} scenarios)."
    report
  end

  def preserve(artifacts, directory)
    return unless artifacts

    FileUtils.mkdir_p(artifacts)
    FileUtils.cp_r(Dir.glob(File.join(directory, "*")), artifacts)
    warn "Preserved generated proof artifacts in #{artifacts}"
  end

  def run(argv)
    options = {}
    OptionParser.new do |parser|
      parser.banner = "Usage: audit_generated_lean_proofs.rb [--self-test] [--json PATH] [--artifacts DIR]"
      parser.on("--self-test") { options[:self_test] = true }
      parser.on("--json PATH") { |value| options[:json] = value }
      parser.on("--artifacts DIR") { |value| options[:artifacts] = value }
    end.parse!(argv)
    Dir.mktmpdir("generated-proof-audit") do |directory|
      if options[:self_test]
        self_test(directory, json_output: options[:json])
      else
        audit(directory, json_output: options[:json], artifacts: options[:artifacts])
      end
    end
    0
  rescue StandardError => error
    warn "audit_generated_lean_proofs: #{error.message}"
    1
  end
end

exit AuditGeneratedLeanProofs.run(ARGV) if $PROGRAM_NAME == __FILE__
