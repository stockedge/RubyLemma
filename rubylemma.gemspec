# frozen_string_literal: true

require_relative "lib/rails_formal/request_sample"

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
  spec.add_runtime_dependency "json-schema", "= 6.2.1"
  spec.files = Dir.glob(%w[
    LICENSE
    README.md
    README.ja.md
    lean-toolchain
    .agents/skills/rubylemma-spec-advisor/SKILL.md
    .agents/skills/rubylemma-spec-advisor/agents/openai.yaml
    bin/rubylemma
    lib/**/*.rb
    lib/**/*.lean
    Rails/OgisLlmSubsumption.lean
    Rails/RspecFactoryStubAssumptions.lean
    formal/ML50/DogfoodPolicy.lean
    tools/*.rb
    tools/rf36_quint_evaluator.cjs
    rails_formal/rules/catalog.json
    rails_formal/assurance/{neutral_rails_demo_expectations,spec_model,verification_plan}.json
    rails_formal/assurance/trusted_runners.json
    rails_formal/schemas/neutral-rails-demo.schema.json
    rails_formal/schemas/defect-registry.schema.json
    rails_example/formal/refinement.json
    rails_example/test/support/action_controller_shim.rb
    rails_example/app/controllers/{application,leave_requests}_controller.rb
    rails_example/app/models/{employee,document,leave_audit_log}.rb
    test/fixtures/defect_regression/{neutral_buggy_fixed_app.rb,Approval.lean,approval.qnt,transactions.qnt}
    test/fixtures/rails_demo/neutral_rails_consumer/{Gemfile,Gemfile.lock,README.md}
    test/fixtures/rails_demo/neutral_rails_consumer/app/controllers/{application,requests,syncs}_controller.rb
    test/fixtures/rails_demo/neutral_rails_consumer/app/jobs/sync_job.rb
    test/fixtures/rails_demo/neutral_rails_consumer/app/models/{application_record,approval_request,audit_event,sync_record,tenant,user}.rb
    test/fixtures/rails_demo/neutral_rails_consumer/app/policies/approval_policy.rb
    test/fixtures/rails_demo/neutral_rails_consumer/app/services/{approval,sync}_service.rb
    test/fixtures/rails_demo/neutral_rails_consumer/app/verified/approval_authorization.rb
    test/fixtures/rails_demo/neutral_rails_consumer/config/{application.rb,boot.rb,database.yml,environment.rb,routes.rb}
    test/fixtures/rails_demo/neutral_rails_consumer/db/{schema.rb,migrate/20261215000001_create_approval_workflow.rb}
    test/fixtures/rails_demo/neutral_rails_consumer/sig/approval_request.rbs
    test/fixtures/rails_demo/neutral_rails_consumer/spec/approval_spec.rb
    test/fixtures/rails_demo/neutral_rails_consumer/test/approval_test.rb
    rails_formal/schemas/{read-only-inventory,workflow-manifest,workflow-normative-input,evidence,business-rule-inventory,business-rule-catalog}.schema.json
    rails_example/app/effects/rails_effect_contract.rb
    rails_example/app/effects/lean_contract.json
    test/rf33_concurrent_request_test.rb
    test/rf36_native_test.rb
    test/rf36_shared_error_test.rb
    test/fixtures/rf36/{reference.rs,approval.policy,rails_probe.rb,LeaveEffects.lean,RailsD03.lean,leave_effects.qnt,effects_probe.rb,database_probe.rb,database_expectation.json,leave_service.rb}
    test/rf36_lean_test.rb
    test/rf36_quint_policy_test.rb
    test/fixtures/rf36/{REQUIREMENTS.md,independent_expectation.json,leave_policy.qnt,NeutralPolicy.lean,pbt_contract.json,find_minimum.rb,policy_probe.rb,run_rspec.rb,run_pbt.rb,trace_calls.rb,neutral_policy_test.rb,neutral_policy.rb}
  ]).sort | RailsFormal::RequestSample::FILES
end
