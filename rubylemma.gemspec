# frozen_string_literal: true

Gem::Specification.new do |spec|
  spec.name = "rubylemma"
  spec.version = "0.2.0"
  spec.authors = ["RubyLemma Contributors"]
  spec.summary = "Recover specifications from Ruby/Rails tests with OGIS distinguishing inputs, Lean 4 proofs, and polyglot verification"
  spec.description = <<~DESC
    RubyLemma extracts specification candidates from example-based Ruby/Rails tests,
    verifies subsumption, distinguishing inputs, and general properties in Lean 4,
    generates executable Ruby property-based tests with stale-digest tracking, and
    cross-verifies bounded semantics across Ruby, Python, Java, Kotlin, and Rust.
  DESC
  spec.homepage = "https://github.com/stockedge/RubyLemma"
  spec.license = "MIT"
  spec.required_ruby_version = ">= 3.4.0"

  spec.bindir = "bin"
  spec.executables = ["rubylemma"]
  spec.require_paths = ["lib"]
  spec.files = Dir.glob(%w[
    LICENSE
    README.md
    README.ja.md
    .agents/skills/rubylemma-spec-advisor/SKILL.md
    .agents/skills/rubylemma-spec-advisor/agents/openai.yaml
    bin/rubylemma
    lib/**/*.rb
    lib/**/*.lean
    tools/*.rb
    rails_formal/rules/catalog.json
    rails_formal/schemas/{read-only-inventory,workflow-manifest,evidence,business-rule-inventory,business-rule-catalog}.schema.json
    rails_example/app/effects/rails_effect_contract.rb
    rails_example/app/effects/lean_contract.json
    test/rf36_native_test.rb
    test/rf36_shared_error_test.rb
    test/fixtures/rf36/{reference.rs,approval.policy,rails_probe.rb,LeaveEffects.lean,leave_effects.qnt,effects_probe.rb,database_probe.rb,leave_service.rb}
    test/rf36_lean_test.rb
    test/rf36_quint_policy_test.rb
    test/fixtures/rf36/{REQUIREMENTS.md,independent_expectation.json,leave_policy.qnt,NeutralPolicy.lean,pbt_contract.json,find_minimum.rb,policy_probe.rb,run_rspec.rb,run_pbt.rb,trace_calls.rb,neutral_policy_test.rb,neutral_policy.rb}
  ]).sort
end
