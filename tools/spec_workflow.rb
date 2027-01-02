#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "optparse"
require "pathname"
require "tempfile"
require "time"
require_relative "../lib/rails_formal/rspec_expectation_extractor"
require_relative "../lib/rails_formal/spec_candidate_generator"
require_relative "../lib/rails_formal/string_candidate_ambiguity"
require_relative "../lib/rails_formal/underspecified_semantics_extractor"
require_relative "../lib/rails_formal/impl_spec_correspondence"
require_relative "../lib/rails_formal/spec_answerability_gate"
require_relative "../lib/rails_formal/spec_change_support"
require_relative "verify_rspec_expectation_evidence"
require_relative "../lib/rails_formal/approval_cli"
require_relative "../lib/rails_formal/model_rule_query"
require_relative "../lib/rails_formal/runtime_source_manifest"
require_relative "../lib/rails_formal/integer_polynomial"
require_relative "../lib/rails_formal/predicate_rules"
require_relative "../lib/rails_formal/integer_bounds"
require_relative "../lib/rails_formal/integer_parity"
require_relative "../lib/rails_formal/include_rules"
require_relative "../lib/rails_formal/prefix_rules"
require_relative "../lib/rails_formal/exclude_prefix_rules"
require_relative "../lib/rails_formal/hash_key_rules"
require_relative "../lib/rails_formal/substring_rules"
require_relative "../lib/rails_formal/exclude_substring_rules"
require_relative "../lib/rails_formal/include_odd_rules"
require_relative "../lib/rails_formal/include_even_rules"
require_relative "../lib/rails_formal/include_odd_even_rules"
require_relative "../lib/rails_formal/include_positive_negative_rules"
require_relative "../lib/rails_formal/include_false_nil_rules"
require_relative "../lib/rails_formal/include_false_nil_literals_rules"
require_relative "../lib/rails_formal/include_true_nil_rules"
require_relative "../lib/rails_formal/include_true_nil_literals_rules"
require_relative "../lib/rails_formal/include_true_false_rules"
require_relative "../lib/rails_formal/include_true_falsey_rules"
require_relative "../lib/rails_formal/include_nil_truthy_rules"
require_relative "../lib/rails_formal/include_false_truthy_rules"
require_relative "../lib/rails_formal/include_truthy_falsey_rules"
require_relative "../lib/rails_formal/include_be_nil_truthy_rules"
require_relative "../lib/rails_formal/include_literal_nil_rules"
require_relative "../lib/rails_formal/include_literal_falsey_rules"
require_relative "../lib/rails_formal/include_literal_nil_literals_rules"
require_relative "../lib/rails_formal/include_literal_false_literals_rules"
require_relative "../lib/rails_formal/include_literal_true_literals_rules"
require_relative "../lib/rails_formal/include_literal_string_rules"
require_relative "../lib/rails_formal/include_literal_strings_rules"
require_relative "../lib/rails_formal/include_literal_int_string_rules"
require_relative "../lib/rails_formal/include_literal_symbol_rules"
require_relative "../lib/rails_formal/include_literal_symbols_rules"
require_relative "../lib/rails_formal/include_literal_int_symbol_rules"
require_relative "../lib/rails_formal/include_literal_str_symbol_rules"
require_relative "../lib/rails_formal/include_literal_true_string_rules"
require_relative "../lib/rails_formal/include_literal_false_string_rules"
require_relative "../lib/rails_formal/include_literal_nil_string_rules"
require_relative "../lib/rails_formal/include_literal_true_symbol_rules"
require_relative "../lib/rails_formal/include_literal_false_symbol_rules"
require_relative "../lib/rails_formal/include_literal_nil_symbol_rules"
require_relative "../lib/rails_formal/include_literal_true_rules"
require_relative "../lib/rails_formal/include_literal_false_rules"
require_relative "../lib/rails_formal/include_nil_literal_rules"
require_relative "../lib/rails_formal/include_odd_zero_rules"
require_relative "../lib/rails_formal/include_positive_zero_rules"
require_relative "../lib/rails_formal/include_negative_zero_rules"
require_relative "../lib/rails_formal/include_positive_negative_zero_rules"
require_relative "../lib/rails_formal/include_odd_even_zero_rules"
require_relative "../lib/rails_formal/include_odd_positive_zero_rules"
require_relative "../lib/rails_formal/include_odd_negative_zero_rules"
require_relative "../lib/rails_formal/include_even_positive_zero_rules"
require_relative "../lib/rails_formal/include_even_negative_zero_rules"
require_relative "../lib/rails_formal/include_odd_even_positive_rules"
require_relative "../lib/rails_formal/include_odd_even_negative_rules"
require_relative "../lib/rails_formal/include_odd_positive_negative_rules"
require_relative "../lib/rails_formal/include_even_positive_negative_rules"
require_relative "../lib/rails_formal/cover_rules"
require_relative "../lib/rails_formal/respond_to_rules"
require_relative "../lib/rails_formal/contain_odd_even_rules"
require_relative "../lib/rails_formal/contain_odd_positive_rules"
require_relative "../lib/rails_formal/contain_odd_odd_rules"
require_relative "../lib/rails_formal/contain_even_even_rules"
require_relative "../lib/rails_formal/contain_positive_negative_rules"
require_relative "../lib/rails_formal/contain_positive_positive_rules"
require_relative "../lib/rails_formal/contain_negative_negative_rules"
require_relative "../lib/rails_formal/contain_zero_zero_rules"
require_relative "../lib/rails_formal/contain_positive_zero_rules"
require_relative "../lib/rails_formal/contain_negative_zero_rules"
require_relative "../lib/rails_formal/contain_odd_zero_rules"
require_relative "../lib/rails_formal/contain_even_zero_rules"
require_relative "../lib/rails_formal/contain_literal_even_rules"
require_relative "../lib/rails_formal/contain_literal_zero_rules"
require_relative "../lib/rails_formal/contain_literal_odd_rules"
require_relative "../lib/rails_formal/contain_literal_positive_rules"
require_relative "../lib/rails_formal/contain_literal_negative_rules"
require_relative "../lib/rails_formal/contain_literal_nil_rules"
require_relative "../lib/rails_formal/contain_nil_be_nil_rules"
require_relative "../lib/rails_formal/contain_be_nil_be_nil_rules"
require_relative "../lib/rails_formal/contain_literal_falsey_rules"
require_relative "../lib/rails_formal/contain_false_falsey_rules"
require_relative "../lib/rails_formal/contain_false_nil_rules"
require_relative "../lib/rails_formal/contain_true_nil_rules"
require_relative "../lib/rails_formal/contain_true_falsey_rules"
require_relative "../lib/rails_formal/contain_true_truthy_rules"
require_relative "../lib/rails_formal/contain_nil_truthy_rules"
require_relative "../lib/rails_formal/contain_false_truthy_rules"
require_relative "../lib/rails_formal/contain_truthy_falsey_rules"
require_relative "../lib/rails_formal/contain_truthy_truthy_rules"
require_relative "../lib/rails_formal/contain_be_nil_truthy_rules"
require_relative "../lib/rails_formal/contain_nil_falsey_rules"
require_relative "../lib/rails_formal/contain_be_nil_falsey_rules"
require_relative "../lib/rails_formal/contain_falsey_falsey_rules"
require_relative "../lib/rails_formal/contain_literal_truthy_rules"
require_relative "../lib/rails_formal/nil_rules"
require_relative "../lib/rails_formal/falsey_rules"
require_relative "../lib/rails_formal/include_positive_rules"
require_relative "../lib/rails_formal/include_negative_rules"
require_relative "../lib/rails_formal/include_zero_rules"
require_relative "../lib/rails_formal/all_odd_rules"
require_relative "../lib/rails_formal/all_even_rules"
require_relative "../lib/rails_formal/all_positive_rules"
require_relative "../lib/rails_formal/all_negative_rules"
require_relative "../lib/rails_formal/all_zero_rules"
require_relative "../lib/rails_formal/exclude_negative_rules"
require_relative "../lib/rails_formal/exclude_positive_rules"
require_relative "../lib/rails_formal/exclude_even_rules"
require_relative "../lib/rails_formal/exclude_zero_rules"
require_relative "../lib/rails_formal/exclude_odd_rules"
require_relative "../lib/rails_formal/exclude_odd_even_rules"
require_relative "../lib/rails_formal/exclude_positive_negative_rules"
require_relative "../lib/rails_formal/exclude_even_zero_rules"
require_relative "../lib/rails_formal/exclude_odd_zero_rules"
require_relative "../lib/rails_formal/exclude_positive_zero_rules"
require_relative "../lib/rails_formal/exclude_negative_zero_rules"
require_relative "../lib/rails_formal/exclude_odd_positive_rules"
require_relative "../lib/rails_formal/exclude_odd_negative_rules"
require_relative "../lib/rails_formal/exclude_even_positive_rules"
require_relative "../lib/rails_formal/exclude_even_negative_rules"
require_relative "../lib/rails_formal/exclude_rules"
require_relative "../lib/rails_formal/affine_bounds"
require_relative "../lib/rails_formal/lookup_rules"
require_relative "../lib/rails_formal/collection_rules"
require_relative "../lib/rails_formal/non_nil_rules"
require_relative "../lib/rails_formal/truthy_rules"
require_relative "../lib/rails_formal/empty_rules"
require_relative "../lib/rails_formal/frozen_rules"
require_relative "../lib/rails_formal/exist_rules"
require_relative "../lib/rails_formal/class_check_rules"
require_relative "../lib/rails_formal/have_attributes_rules"
require_relative "../lib/rails_formal/generated_rule_replay"
require_relative "../lib/rails_formal/version_space_cegis"

Encoding.default_external = Encoding::UTF_8 if Encoding.default_external == Encoding::US_ASCII

module SpecWorkflowCli
  extend self

  REPO_ROOT = File.expand_path("..", __dir__)
  SUBCOMMANDS = %w[
    extract
    generalize
    subsumption
    distinguish
    correspond
    view
    replay
    ask
    diff
    reverify
    verify-contract-graph
    review-bundle
  ].freeze

  STAGE_ORDER = %w[extract generalize subsumption distinguish correspond replay view ask diff reverify].freeze

  HELP_TEXT = <<~HELP
    Usage: ruby tools/spec_workflow.rb <subcommand> [options]

    Resumable test-to-specification workflow CLI (Work 7):
      extract      Extract RSpec or Minitest expectations (--spec PATH or --minitest PATH, --class NAME --method NAME, --extended)
      audit-rspec  Audit Ruby translation, RSpec execution and finite schedules (see audit-rspec --help)
      prove-rspec  Prove recorded candidates against literal RSpec examples (see prove-rspec --help)
      generalize   Infer specifications (--domain ...; --holdout-ratio R reserves complete example groups for finite evaluation)
      subsumption  Check generated rule proofs or a Lean module (--check)
      distinguish  Find an input where surviving candidates disagree
      correspond   Compare a trusted Ruby implementation with the inferred rule (--impl-file)
      view         Render the candidate set and decision rows
      replay       Execute a structured Rails runtime-validation request (--spec PATH --rails-root APP --impl-file PATH --class NAME --method NAME --allow-execution)
      ask          Mechanically evaluate whether a typed query is answerable from spec (--price --rate | --input JSON)
                   Query a saved application report with --app-report PATH --class CLASS --method METHOD --input JSON
                   Use --question-kind point_observation for the recorded return value
                   Approval narrowing requires an externally signed Ed25519 approval record
                   (--approval-record PATH --approval-public-key PATH) or inline metadata with
                   --approval-signature PATH --approval-public-key PATH; unsigned typed metadata is rejected.
      diff         Evaluate PR impact (impl-only / spec-only / test-only) (--impl-changed/--spec-changed/--test-changed)
      reverify     Re-check freshness digests, invalidate stale evidence, or resume from a stage (--state PATH --from STAGE)
      verify-contract-graph  Validate a versioned contract graph and Lean-check its edges (--input PATH [--repo-root PATH])
      review-bundle  Export a human review bundle from an application report (--app-report PATH [--output PATH])
                     or verify a signed review bundle (--bundle PATH --approval PATH --public-key PATH --verify)
                     or diff two review bundles (--diff --previous-bundle PATH --bundle PATH [--output PATH])

    Common resumable-state options:
      --state PATH   Load/save versioned workflow state (stage artifacts, approvals, evidence digests)
      --output PATH  Write the subcommand JSON result to PATH as well as stdout
      --help         Show this help listing every stage

    G1 discount end-to-end runbook:
      ruby tools/spec_workflow.rb extract --domain discount --state STATE
      ruby tools/spec_workflow.rb generalize --domain discount --state STATE
      ruby tools/spec_workflow.rb subsumption --file Rails/UnderspecifiedSemantics.lean --check --state STATE
      ruby tools/spec_workflow.rb distinguish --domain discount --state STATE
      ruby tools/spec_workflow.rb ask --domain discount --state STATE --price 101 --rate 10
      # sign a typed approval record with an out-of-band Ed25519 key, then:
      ruby tools/spec_workflow.rb ask --domain discount --state STATE --approval-record SIGNED_APPROVAL.json --approval-public-key PUBLIC_KEY.pem
      ruby tools/spec_workflow.rb correspond --domain discount --state STATE --impl-file PATH
      ruby tools/spec_workflow.rb reverify --domain discount --state STATE
      # or run the whole reproducible artifact generator:
      ruby tools/run_g1_discount_e2e.rb
  HELP

  RULE_FAMILIES = RailsFormal::IntegerPolynomial::DOMAINS.to_h { |domain| [domain, RailsFormal::IntegerPolynomial] }
                                                         .merge("predicate" => RailsFormal::PredicateRules, "bounds" => RailsFormal::IntegerBounds,
                                                                "affine_bounds" => RailsFormal::AffineBounds,
                                                                "lookup" => RailsFormal::LookupRules,
                                                                "collection" => RailsFormal::CollectionRules,
                                                                "non_nil" => RailsFormal::NonNilRules,
                                                                "truthy" => RailsFormal::TruthyRules,
                                                                "empty" => RailsFormal::EmptyRules,
                                                                "frozen" => RailsFormal::FrozenRules,
                                                                "exist" => RailsFormal::ExistRules,
                                                                "instance_of" => RailsFormal::InstanceOfRules,
                                                                "kind_of" => RailsFormal::KindOfRules,
                                                                "cover" => RailsFormal::CoverRules,
                                                                "respond_to" => RailsFormal::RespondToRules,
                                                                "have_attributes" => RailsFormal::HaveAttributesRules,
                                                                "parity" => RailsFormal::IntegerParity,
                                                                "include" => RailsFormal::IncludeRules,
                                                                "prefix" => RailsFormal::PrefixRules,
                                                                "exclude_prefix" => RailsFormal::ExcludePrefixRules,
                                                                "hash_keys" => RailsFormal::HashKeyRules,
                                                                "substring" => RailsFormal::SubstringRules,
                                                                "exclude_substring" => RailsFormal::ExcludeSubstringRules,
                                                                "include_odd" => RailsFormal::IncludeOddRules,
                                                                "include_even" => RailsFormal::IncludeEvenRules,
                                                                "include_odd_even" => RailsFormal::IncludeOddEvenRules,
                                                                "include_positive_negative" => RailsFormal::IncludePositiveNegativeRules,
                                                                "include_false_nil" => RailsFormal::IncludeFalseNilRules,
                                                                "include_false_nil_literals" => RailsFormal::IncludeFalseNilLiteralsRules,
                                                                "include_true_nil" => RailsFormal::IncludeTrueNilRules,
                                                                "include_true_nil_literals" => RailsFormal::IncludeTrueNilLiteralsRules,
                                                                "include_true_false" => RailsFormal::IncludeTrueFalseRules,
                                                                "include_true_falsey" => RailsFormal::IncludeTrueFalseyRules,
                                                                "include_nil_truthy" => RailsFormal::IncludeNilTruthyRules,
                                                                "include_false_truthy" => RailsFormal::IncludeFalseTruthyRules,
                                                                "include_truthy_falsey" => RailsFormal::IncludeTruthyFalseyRules,
                                                                "include_be_nil_truthy" => RailsFormal::IncludeBeNilTruthyRules,
                                                                "include_literal_nil" => RailsFormal::IncludeLiteralNilRules,
                                                                "include_literal_falsey" => RailsFormal::IncludeLiteralFalseyRules,
                                                                "include_literal_nil_literals" => RailsFormal::IncludeLiteralNilLiteralsRules,
                                                                "include_literal_false_literals" => RailsFormal::IncludeLiteralFalseLiteralsRules,
                                                                "include_literal_true_literals" => RailsFormal::IncludeLiteralTrueLiteralsRules,
                                                                "include_literal_string" => RailsFormal::IncludeLiteralStringRules,
                                                                "include_literal_strings" => RailsFormal::IncludeLiteralStringsRules,
                                                                "include_literal_int_string" => RailsFormal::IncludeLiteralIntStringRules,
                                                                "include_literal_symbol" => RailsFormal::IncludeLiteralSymbolRules,
                                                                "include_literal_symbols" => RailsFormal::IncludeLiteralSymbolsRules,
                                                                "include_literal_int_symbol" => RailsFormal::IncludeLiteralIntSymbolRules,
                                                                "include_literal_str_symbol" => RailsFormal::IncludeLiteralStrSymbolRules,
                                                                "include_literal_true_string" => RailsFormal::IncludeLiteralTrueStringRules,
                                                                "include_literal_false_string" => RailsFormal::IncludeLiteralFalseStringRules,
                                                                "include_literal_nil_string" => RailsFormal::IncludeLiteralNilStringRules,
                                                                "include_literal_true_symbol" => RailsFormal::IncludeLiteralTrueSymbolRules,
                                                                "include_literal_false_symbol" => RailsFormal::IncludeLiteralFalseSymbolRules,
                                                                "include_literal_nil_symbol" => RailsFormal::IncludeLiteralNilSymbolRules,
                                                                "include_literal_true" => RailsFormal::IncludeLiteralTrueRules,
                                                                "include_literal_false" => RailsFormal::IncludeLiteralFalseRules,
                                                                "include_nil_literal" => RailsFormal::IncludeNilLiteralRules,
                                                                "include_odd_zero" => RailsFormal::IncludeOddZeroRules,
                                                                "include_positive_zero" => RailsFormal::IncludePositiveZeroRules,
                                                                "include_negative_zero" => RailsFormal::IncludeNegativeZeroRules,
                                                                "include_positive_negative_zero" => RailsFormal::IncludePositiveNegativeZeroRules,
                                                                "include_odd_even_zero" => RailsFormal::IncludeOddEvenZeroRules,
                                                                "include_odd_positive_zero" => RailsFormal::IncludeOddPositiveZeroRules,
                                                                "include_odd_negative_zero" => RailsFormal::IncludeOddNegativeZeroRules,
                                                                "include_even_positive_zero" => RailsFormal::IncludeEvenPositiveZeroRules,
                                                                "include_even_negative_zero" => RailsFormal::IncludeEvenNegativeZeroRules,
                                                                "include_odd_even_positive" => RailsFormal::IncludeOddEvenPositiveRules,
                                                                "include_odd_even_negative" => RailsFormal::IncludeOddEvenNegativeRules,
                                                                "include_odd_positive_negative" => RailsFormal::IncludeOddPositiveNegativeRules,
                                                                "include_even_positive_negative" => RailsFormal::IncludeEvenPositiveNegativeRules,
                                                                "contain_odd_even" => RailsFormal::ContainOddEvenRules,
                                                                "contain_odd_positive" => RailsFormal::ContainOddPositiveRules,
                                                                "contain_odd_odd" => RailsFormal::ContainOddOddRules,
                                                                "contain_even_even" => RailsFormal::ContainEvenEvenRules,
                                                                "contain_positive_negative" => RailsFormal::ContainPositiveNegativeRules,
                                                                "contain_positive_positive" => RailsFormal::ContainPositivePositiveRules,
                                                                "contain_negative_negative" => RailsFormal::ContainNegativeNegativeRules,
                                                                "contain_zero_zero" => RailsFormal::ContainZeroZeroRules,
                                                                "contain_positive_zero" => RailsFormal::ContainPositiveZeroRules,
                                                                "contain_negative_zero" => RailsFormal::ContainNegativeZeroRules,
                                                                "contain_odd_zero" => RailsFormal::ContainOddZeroRules,
                                                                "contain_even_zero" => RailsFormal::ContainEvenZeroRules,
                                                                "contain_literal_even" => RailsFormal::ContainLiteralEvenRules,
                                                                "contain_literal_zero" => RailsFormal::ContainLiteralZeroRules,
                                                                "contain_literal_odd" => RailsFormal::ContainLiteralOddRules,
                                                                "contain_literal_positive" => RailsFormal::ContainLiteralPositiveRules,
                                                                "contain_literal_negative" => RailsFormal::ContainLiteralNegativeRules,
                                                                "contain_literal_nil" => RailsFormal::ContainLiteralNilRules,
                                                                "contain_nil_be_nil" => RailsFormal::ContainNilBeNilRules,
                                                                "contain_be_nil_be_nil" => RailsFormal::ContainBeNilBeNilRules,
                                                                "contain_literal_falsey" => RailsFormal::ContainLiteralFalseyRules,
                                                                "contain_false_falsey" => RailsFormal::ContainFalseFalseyRules,
                                                                "contain_false_nil" => RailsFormal::ContainFalseNilRules,
                                                                "contain_true_nil" => RailsFormal::ContainTrueNilRules,
                                                                "contain_true_falsey" => RailsFormal::ContainTrueFalseyRules,
                                                                "contain_true_truthy" => RailsFormal::ContainTrueTruthyRules,
                                                                "contain_nil_truthy" => RailsFormal::ContainNilTruthyRules,
                                                                "contain_false_truthy" => RailsFormal::ContainFalseTruthyRules,
                                                                "contain_truthy_falsey" => RailsFormal::ContainTruthyFalseyRules,
                                                                "contain_truthy_truthy" => RailsFormal::ContainTruthyTruthyRules,
                                                                "contain_be_nil_truthy" => RailsFormal::ContainBeNilTruthyRules,
                                                                "contain_nil_falsey" => RailsFormal::ContainNilFalseyRules,
                                                                "contain_be_nil_falsey" => RailsFormal::ContainBeNilFalseyRules,
                                                                "contain_falsey_falsey" => RailsFormal::ContainFalseyFalseyRules,
                                                                "contain_literal_truthy" => RailsFormal::ContainLiteralTruthyRules,
                                                                "nil" => RailsFormal::NilRules,
                                                                "falsey" => RailsFormal::FalseyRules,
                                                                "include_positive" => RailsFormal::IncludePositiveRules,
                                                                "include_negative" => RailsFormal::IncludeNegativeRules,
                                                                "include_zero" => RailsFormal::IncludeZeroRules,
                                                                "all_odd" => RailsFormal::AllOddRules,
                                                                "all_even" => RailsFormal::AllEvenRules,
                                                                "all_positive" => RailsFormal::AllPositiveRules,
                                                                "all_negative" => RailsFormal::AllNegativeRules,
                                                                "all_zero" => RailsFormal::AllZeroRules,
                                                                "exclude_negative" => RailsFormal::ExcludeNegativeRules,
                                                                "exclude_positive" => RailsFormal::ExcludePositiveRules,
                                                                "exclude_even" => RailsFormal::ExcludeEvenRules,
                                                                "exclude_zero" => RailsFormal::ExcludeZeroRules,
                                                                "exclude_odd" => RailsFormal::ExcludeOddRules,
                                                                "exclude_odd_even" => RailsFormal::ExcludeOddEvenRules,
                                                                "exclude_positive_negative" => RailsFormal::ExcludePositiveNegativeRules,
                                                                "exclude_even_zero" => RailsFormal::ExcludeEvenZeroRules,
                                                                "exclude_odd_zero" => RailsFormal::ExcludeOddZeroRules,
                                                                "exclude_positive_zero" => RailsFormal::ExcludePositiveZeroRules,
                                                                "exclude_negative_zero" => RailsFormal::ExcludeNegativeZeroRules,
                                                                "exclude_odd_positive" => RailsFormal::ExcludeOddPositiveRules,
                                                                "exclude_odd_negative" => RailsFormal::ExcludeOddNegativeRules,
                                                                "exclude_even_positive" => RailsFormal::ExcludeEvenPositiveRules,
                                                                "exclude_even_negative" => RailsFormal::ExcludeEvenNegativeRules,
                                                                "exclude" => RailsFormal::ExcludeRules).freeze
  CONSTRAINT_DOMAINS = %w[bounds affine_bounds parity include prefix exclude_prefix hash_keys substring exclude_substring include_odd include_even include_odd_even include_positive_negative include_false_nil include_false_nil_literals include_true_nil include_true_nil_literals include_true_false include_true_falsey include_nil_truthy include_false_truthy include_truthy_falsey include_be_nil_truthy include_literal_nil include_literal_falsey include_literal_nil_literals include_literal_false_literals include_literal_true_literals include_literal_string include_literal_strings include_literal_int_string include_literal_symbol include_literal_symbols include_literal_int_symbol include_literal_str_symbol include_literal_true_string include_literal_false_string include_literal_nil_string include_literal_true_symbol include_literal_false_symbol include_literal_nil_symbol include_literal_true include_literal_false include_nil_literal include_odd_zero include_positive_zero include_negative_zero include_positive_negative_zero include_odd_even_zero include_odd_positive_zero include_odd_negative_zero include_even_positive_zero include_even_negative_zero include_odd_even_positive include_odd_even_negative include_odd_positive_negative include_even_positive_negative contain_odd_even contain_odd_positive contain_odd_odd contain_even_even contain_positive_negative contain_positive_positive contain_negative_negative contain_zero_zero contain_positive_zero contain_negative_zero contain_odd_zero contain_even_zero contain_literal_even contain_literal_zero contain_literal_odd contain_literal_positive contain_literal_negative contain_literal_nil contain_nil_be_nil contain_be_nil_be_nil contain_literal_falsey contain_false_falsey contain_false_nil contain_true_nil contain_true_falsey contain_true_truthy contain_nil_truthy contain_false_truthy contain_truthy_falsey contain_truthy_truthy contain_be_nil_truthy contain_nil_falsey contain_be_nil_falsey contain_falsey_falsey contain_literal_truthy nil non_nil truthy empty frozen exist instance_of kind_of cover respond_to have_attributes falsey include_positive include_negative include_zero all_odd all_even all_positive all_negative all_zero exclude_negative exclude_positive exclude_even exclude_zero exclude_odd exclude_odd_even exclude_positive_negative exclude_even_zero exclude_odd_zero exclude_positive_zero exclude_negative_zero exclude_odd_positive exclude_odd_negative exclude_even_positive exclude_even_negative exclude].freeze
  AUTO_APPROVERS = %w[system ci bot automated auto agent].freeze
  FRESHNESS_KEYS = RailsFormal::SpecAnswerabilityGate::FRESHNESS_ARTIFACT_KEYS

  DESCRIPTOR_DOMAIN_KINDS = {
    "length" => :string,
    "string" => :string,
    "string_predicate" => :string,
    "string_ambiguity" => :string,
    "length_ambiguity" => :string,
    "enum" => :enum,
    "enum_member" => :enum,
    "enum_ambiguity" => :enum
  }.freeze

  DISCOUNT_DOMAIN = {
    "type" => "record",
    "fields" => {
      "price" => { "type" => "int", "min" => 0, "max" => 500 },
      "rate" => { "type" => "int", "min" => 0, "max" => 100 }
    }
  }.freeze

  DISCOUNT_CANDIDATE_SPECS = [
    {
      "id" => "discount_A_floor_after",
      "candidate_id" => "discount_A_floor_after",
      "label_ja" => "支払額切捨て",
      "rounding_stage" => "floor_after_discount",
      "postcondition_expr" => "floor(price * (100 - rate) / 100)",
      "formula" => "price * (100 - rate) / 100"
    },
    {
      "id" => "discount_B_floor_discount",
      "candidate_id" => "discount_B_floor_discount",
      "label_ja" => "割引額切捨て",
      "rounding_stage" => "floor_discount_amount",
      "postcondition_expr" => "price - floor(price * rate / 100)",
      "formula" => "price - ((price * rate) / 100)"
    }
  ].freeze

  DISCOUNT_FIXTURE_DIR = File.join(REPO_ROOT, "test", "fixtures", "g1_discount")
  DISCOUNT_IMPL_FIXTURE = File.join(DISCOUNT_FIXTURE_DIR, "discount_pricing.rb")
  DISCOUNT_SPEC_FIXTURE = File.join(DISCOUNT_FIXTURE_DIR, "discount_pricing_spec.rb")
  AMOUNT_SPEC_FIXTURE = File.join(REPO_ROOT, "test", "fixtures", "rspec_expectation_extractor", "amount_approval_rule_spec.rb")

  def run(argv)
    @exit_code = 0
    if argv.first == "audit-rspec"
      require_relative "../lib/rails_formal/gen_audit"
      return RailsFormal::GenAudit.run(argv.drop(1))
    end
    if argv.first == "prove-rspec"
      if argv.include?("--app") || argv.any? { |arg| arg.start_with?("--app=") }
        require_relative "../lib/rails_formal/gen_app"
        return RailsFormal::GenApp.run(argv.drop(1))
      end
      require_relative "../lib/rails_formal/gen08"
      return RailsFormal::Gen08.run(argv.drop(1))
    end
    if argv.empty? || argv.include?("--help") || argv.include?("-h")
      puts HELP_TEXT
      return 0
    end

    external_cmd = argv.shift
    unless SUBCOMMANDS.include?(external_cmd)
      warn "Unknown subcommand: #{external_cmd}\n#{HELP_TEXT}"
      return 2
    end
    cmd = external_cmd.tr("-", "_")

    opts = send("parse_#{cmd}", argv)
    allowed_domains = %w[amount discount] + RULE_FAMILIES.keys
    allowed_domains += DESCRIPTOR_DOMAIN_KINDS.keys if cmd == "distinguish"
    if opts[:domain] && !allowed_domains.include?(opts[:domain])
      raise ArgumentError, "unknown domain #{opts[:domain]}"
    end
    state_path = opts[:state] ? File.expand_path(opts[:state]) : nil
    state = load_state(state_path)
    if opts[:domain] && state["domain"] && opts[:domain] != state["domain"] && !%w[extract generalize].include?(cmd)
      raise ArgumentError, "domain differs from saved workflow"
    end
    family = opts[:domain] || state["domain"]
    uses_saved_examples = cmd == "generalize" && !opts[:input] && (family == "auto" || RULE_FAMILIES.key?(family))
    if uses_saved_examples || (RULE_FAMILIES.key?(state["domain"]) && %w[subsumption distinguish view correspond].include?(cmd))
      recorded = state["digests"].slice("spec_sha256", "test_sha256")
      current = current_digests(state).slice("spec_sha256", "test_sha256")
      stale = recorded.keys.reject { |key| recorded[key] == current[key] }
      result = { "status" => "evidence_stale", "stale_artifacts" => stale } unless stale.empty?
    end
    result ||= send("cmd_#{cmd}", opts, state, state_path)
    save_state(state_path, state) if state_path
    write_output(opts[:output], result) if opts[:output]
    puts JSON.pretty_generate(result)
    @exit_code || 0
  rescue OptionParser::ParseError, ArgumentError, JSON::ParserError => error
    warn "spec_workflow: #{error.message}"
    2
  end

  # ---------------------------------------------------------------------------
  # Shared option parsing / state helpers
  # ---------------------------------------------------------------------------

  def add_common_options(parser, opts)
    parser.on("--state PATH", "Load/save resumable workflow state") { |v| opts[:state] = v }
    parser.on("--output PATH", "Also write result JSON to PATH") { |v| opts[:output] = v }
  end

  def check_no_leftover!(argv)
    raise ArgumentError, "unexpected arguments: #{argv.join(' ')}" unless argv.empty?
  end

  def parse_extract(argv)
    opts = {}
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--domain DOMAIN", "Domain: discount, amount, affine, polynomial, cubic, predicate, bounds, affine_bounds, lookup or collection") { |v| opts[:domain] = v }
      o.on("--minitest PATH", "Path to Minitest file") { |v| opts[:minitest] = v }
      o.on("--spec PATH", "Path to RSpec file") { |v| opts[:spec] = v }
      o.on("--class NAME", "Target class name") { |v| opts[:klass] = v }
      o.on("--method NAME", "Target method name") { |v| opts[:method] = v }
      o.on("--input-types JSON", "Input types and units JSON") { |v| opts[:input_types] = v }
      o.on("--extended", "Extract extended RSpec matchers such as change, raise_error and truthiness") { opts[:extended] = true }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    opts
  end

  def parse_generalize(argv)
    opts = {}
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--domain DOMAIN", "Domain: discount, amount, affine, polynomial, cubic, predicate, bounds, affine_bounds, lookup or collection") { |v| opts[:domain] = v }
      o.on("--input PATH", "Expectation IR JSON path") { |v| opts[:input] = v }
      o.on("--training-examples JSON", "Explicit training examples array JSON") { |v| opts[:training_examples] = v }
      o.on("--extra-example JSON", "Additional example object JSON") { |v| opts[:extra_example] = v }
      o.on("--holdout-ratio RATIO", Float, "Reserve complete examples for finite candidate evaluation") { |v| opts[:holdout_ratio] = v }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    opts
  end

  def parse_subsumption(argv)
    opts = {}
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--file PATH", "Lean file path") { |v| opts[:file] = v }
      o.on("--module NAME", "Lean module name") { |v| opts[:module] = v }
      o.on("--check", "Run lean directly on the file and record exit code") { opts[:check] = true }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    opts
  end

  def parse_distinguish(argv)
    opts = { domain: nil, seed: 7, trials: 40 }
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--domain DOMAIN", "Domain: discount, amount, affine, polynomial, cubic, predicate, bounds, affine_bounds, lookup or collection") { |v| opts[:domain] = v }
      o.on("--input PATH", "Candidate descriptor JSON for string/enum ambiguity checks") { |v| opts[:input] = v }
      o.on("--candidates PATH", "Alias for --input candidate descriptor JSON") { |v| opts[:candidates] = v }
      o.on("--seed N", Integer) { |v| opts[:seed] = v }
      o.on("--trials N", Integer) { |v| opts[:trials] = v }
      o.on("--approval-public-key PATH", "Trusted Ed25519 key or keyring for a saved discount narrowing") { |v| opts[:approval_public_key] = v }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    opts
  end

  def parse_correspond(argv)
    opts = { domain: nil, seed: 7, trials: 60 }
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--domain DOMAIN", "Domain: discount, amount, affine, polynomial, predicate, bounds, affine_bounds, lookup or collection") { |v| opts[:domain] = v }
      o.on("--impl-file PATH", "Implementation Ruby file to load and verify") { |v| opts[:impl_file] = v }
      o.on("--impl-class NAME", "Implementation class name") { |v| opts[:impl_class] = v }
      o.on("--impl-method NAME", "Implementation method name") { |v| opts[:impl_method] = v }
      o.on("--spec-min N", Integer, "Amount spec lower bound") { |v| opts[:spec_min] = v }
      o.on("--spec-max N", Integer, "Amount spec upper bound") { |v| opts[:spec_max] = v }
      o.on("--seed N", Integer) { |v| opts[:seed] = v }
      o.on("--trials N", Integer) { |v| opts[:trials] = v }
      o.on("--approval-public-key PATH", "Trusted Ed25519 key or keyring for a saved discount narrowing") { |v| opts[:approval_public_key] = v }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    opts
  end

  def parse_view(argv)
    opts = { domain: nil, min: 0, max: 100_000, unit: "JPY" }
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--domain DOMAIN", "Domain: discount, amount, affine, polynomial, predicate, bounds, affine_bounds, lookup or collection") { |v| opts[:domain] = v }
      o.on("--spec-id ID", "Specification id") { |v| opts[:spec_id] = v }
      o.on("--min N", Integer) { |v| opts[:min] = v }
      o.on("--max N", Integer) { |v| opts[:max] = v }
      o.on("--unit UNIT") { |v| opts[:unit] = v }
      o.on("--approval-public-key PATH", "Trusted Ed25519 key or keyring for a saved discount narrowing") { |v| opts[:approval_public_key] = v }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    opts
  end

  def parse_replay(argv)
    opts = {}
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--spec PATH", "Unified specification JSON with runtime_validation") { |v| opts[:spec] = v }
      o.on("--rails-root PATH", "Rails application root for ActiveRecord witness checks") { |v| opts[:rails_root] = v }
      o.on("--impl-file PATH", "Trusted runtime oracle source file") { |v| opts[:impl_file] = v }
      o.on("--class NAME", "Runtime oracle class") { |v| opts[:impl_class] = v }
      o.on("--method NAME", "Runtime oracle method") { |v| opts[:impl_method] = v }
      o.on("--max-rounds N", Integer, "Maximum runtime witness rounds (default 8)") { |v| opts[:max_rounds] = v }
      o.on("--allow-execution", "Authorize loading the selected implementation in an isolated subprocess") { opts[:allow_execution] = true }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    opts
  end

  def parse_ask(argv)
    opts = { question_kind: "business_norm" }
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--domain DOMAIN", "Domain: discount, amount, affine, polynomial, predicate, bounds, affine_bounds, lookup or collection") { |v| opts[:domain] = v }
      o.on("--app-report PATH", "Read a saved application recovery report") { |v| opts[:app_report] = v }
      o.on("--source-root PATH", "Re-hash recovery test sources under this application root") { |v| opts[:source_root] = v }
      o.on("--class CLASS", "Recovered class") { |v| opts[:klass] = v }
      o.on("--method METHOD", "Recovered method") { |v| opts[:method] = v }
      o.on("--model-report PATH", "Read a saved ActiveRecord replay report") { |v| opts[:model_report] = v }
      o.on("--model CLASS", "Model in the saved replay report") { |v| opts[:model] = v }
      o.on("--input JSON", "Typed query input JSON") { |v| opts[:input] = v }
      o.on("--price N", Integer, "Discount price in JPY") { |v| opts[:price] = v }
      o.on("--rate N", Integer, "Discount rate percent") { |v| opts[:rate] = v }
      o.on("--question-kind KIND", "business_norm | current_implementation | point_observation | pr_diff") { |v| opts[:question_kind] = v }
      o.on("--observed-target TARGET", "Observed target name") { |v| opts[:observed_target] = v }
      o.on("--proof-search-status STATUS", "proved | refuted | unknown (unknown never treated as false/true)") { |v| opts[:proof_search_status] = v }
      o.on("--approve-example JSON", "Additional independent example input JSON") { |v| opts[:approve_example] = v }
      o.on("--approved-output N", Integer, "Independent expected output for the approved example") { |v| opts[:approved_output] = v }
      o.on("--decision-kind KIND", "single_point_answer | general_rule_approval") { |v| opts[:decision_kind] = v }
      o.on("--approved-rule-id ID", "Candidate id for general_rule_approval") { |v| opts[:approved_rule_id] = v }
      o.on("--approver NAME", "Independent human approver") { |v| opts[:approver] = v }
      o.on("--rationale TEXT", "Approval rationale") { |v| opts[:rationale] = v }
      o.on("--approved-at TIME", "Approval timestamp") { |v| opts[:approved_at] = v }
      o.on("--opened-eval-id ID", "Evaluation example id opened by this approval") { |v| (opts[:opened_eval_ids] ||= []) << v }
      o.on("--approval-record PATH", "Signed JSON approval record with embedded Ed25519 signature") { |v| opts[:approval_record] = v }
      o.on("--approval-signature PATH", "Detached Ed25519 signature JSON for inline approval metadata") { |v| opts[:approval_signature] = v }
      o.on("--approval-public-key PATH", "Trusted Ed25519 public key PEM or JSON keyring") { |v| opts[:approval_public_key] = v }
      o.on("--approval-id ID", "Optional signed approval id") { |v| opts[:approval_id] = v }
      o.on("--approval-expires-at TIME", "Optional signed approval expiry timestamp") { |v| opts[:approval_expires_at] = v }
      o.on("--contract-graph PATH", "Verify a saved contract graph and report evidence binding status") { |v| opts[:contract_graph] = v }
      o.on("--repo-root PATH", "Root for resolving relative evidence_binding paths (default: repository root)") { |v| opts[:repo_root] = v }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    opts
  end

  def parse_diff(argv)
    opts = { impl_changed: nil, spec_changed: false, test_changed: false, auto_rewrite: false }
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--impl-changed", "Implementation changed") { opts[:impl_changed] = true }
      o.on("--spec-changed", "Specification changed") { opts[:spec_changed] = true }
      o.on("--test-changed", "Test changed") { opts[:test_changed] = true }
      o.on("--spec-approval JSON", "Independent spec approval record JSON") { |v| opts[:spec_approval] = v }
      o.on("--auto-rewrite-expectations", "Request auto rewrite (must be rejected)") { opts[:auto_rewrite] = true }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    opts
  end

  def parse_reverify(argv)
    opts = {}
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--from STAGE", "Invalidate stages from STAGE onward for resumable re-run") { |v| opts[:from] = v }
      o.on("--recorded-digests JSON") { |v| opts[:recorded_digests] = v }
      o.on("--current-digests JSON") { |v| opts[:current_digests] = v }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    opts
  end

  def parse_verify_contract_graph(argv)
    opts = {}
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--input PATH", "Contract graph JSON") { |v| opts[:input] = v }
      o.on("--current-digests JSON", "Current contract digests JSON object") { |v| opts[:current_digests] = v }
      o.on("--previous-proof-environment-sha256 SHA256", "Compare with a previously stored proof environment receipt") { |v| opts[:previous_proof_environment_sha256] = v }
      o.on("--receipt PATH", "Read the previous proof environment receipt and write the refreshed report") { |v| opts[:receipt] = v }
      o.on("--repo-root PATH", "Root for resolving relative evidence_binding paths (default: repository root)") { |v| opts[:repo_root] = v }
      o.on("--verify-evidence-integrity", "Run independent evidence verifiers for bound evidence files") { opts[:verify_evidence_integrity] = true }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    raise ArgumentError, "verify-contract-graph requires --input" unless opts[:input]
    opts[:current_digests] = parse_json_arg(opts[:current_digests], "current digests") if opts[:current_digests]
    raise ArgumentError, "current digests must be a JSON object" if opts[:current_digests] && !opts[:current_digests].is_a?(Hash)
    previous = opts[:previous_proof_environment_sha256]
    if opts[:receipt] && File.file?(opts[:receipt])
      saved_receipt = JSON.parse(File.read(opts[:receipt], encoding: "utf-8"))
      unless saved_receipt.is_a?(Hash) && saved_receipt["proof_environment_sha256"].is_a?(String)
        raise ArgumentError, "receipt must be a JSON object containing proof_environment_sha256"
      end
      previous ||= saved_receipt.fetch("proof_environment_sha256")
    end
    raise ArgumentError, "previous proof environment digest must be a lowercase SHA-256" if previous && !previous.match?(/\A[0-9a-f]{64}\z/)
    opts[:previous_proof_environment_sha256] = previous
    opts
  end

  def parse_review_bundle(argv)
    opts = { verify: false, diff: false }
    parser = OptionParser.new do |o|
      add_common_options(o, opts)
      o.on("--app-report PATH", "Application rule recovery report JSON to export") { |v| opts[:app_report] = v }
      o.on("--bundle PATH", "Signed human review bundle JSON to verify or compare") { |v| opts[:bundle] = v }
      o.on("--previous-bundle PATH", "Previous review bundle JSON for --diff") { |v| opts[:previous_bundle] = v }
      o.on("--approval PATH", "Signed Ed25519 approval record JSON") { |v| opts[:approval] = v }
      o.on("--public-key PATH", "Trusted Ed25519 public key PEM or JSON keyring") { |v| opts[:public_key] = v }
      o.on("--verify", "Verify a review bundle against a signed approval record") { opts[:verify] = true }
      o.on("--diff", "Diff a previous review bundle against the current bundle") { opts[:diff] = true }
    end
    parser.parse!(argv)
    check_no_leftover!(argv)
    if opts[:diff]
      conflicting = %i[verify app_report approval public_key].select { |key| opts[key] }
      unless conflicting.empty?
        raise ArgumentError, "review-bundle --diff cannot be combined with --verify, --app-report, --approval, or --public-key"
      end
      missing = %i[previous_bundle bundle].select { |key| opts[key].to_s.empty? }
      raise ArgumentError, "review-bundle --diff requires --previous-bundle and --bundle" unless missing.empty?
    elsif opts[:verify]
      missing = %i[bundle approval public_key].select { |key| opts[key].to_s.empty? }
      raise ArgumentError, "review-bundle --verify requires --bundle, --approval, and --public-key" unless missing.empty?
      raise ArgumentError, "review-bundle --verify does not accept --app-report" if opts[:app_report]
      raise ArgumentError, "review-bundle --verify does not accept --previous-bundle without --diff" if opts[:previous_bundle]
    else
      raise ArgumentError, "review-bundle requires --app-report PATH, --verify, or --diff" if
        opts[:app_report].to_s.empty?
      raise ArgumentError, "review-bundle export mode does not accept --previous-bundle without --diff" if opts[:previous_bundle]
      if opts[:bundle] || opts[:approval] || opts[:public_key]
        raise ArgumentError, "review-bundle export mode does not accept --bundle, --approval, or --public-key without --verify"
      end
    end
    opts
  end

  def default_state
    {
      "schema_version" => 1,
      "kind" => "rails_formal_spec_workflow_state",
      "created_at" => Time.now.utc.iso8601,
      "updated_at" => Time.now.utc.iso8601,
      "stages" => {},
      "digests" => {},
      "digest_sources" => {},
      "approval_history" => [],
      "ask_history" => [],
      "invalidations" => [],
      "active_candidate_ids" => []
    }
  end

  def load_state(path)
    return default_state if path.nil? || !File.file?(path)

    parsed = JSON.parse(File.read(path, encoding: "utf-8"))
    raise ArgumentError, "state file must contain a JSON object" unless parsed.is_a?(Hash)

    base = default_state.merge(parsed)
    base["stages"] = parsed["stages"].is_a?(Hash) ? parsed["stages"] : {}
    base["digests"] = parsed["digests"].is_a?(Hash) ? parsed["digests"] : {}
    base["digest_sources"] = parsed["digest_sources"].is_a?(Hash) ? parsed["digest_sources"] : {}
    base["approval_history"] = Array(parsed["approval_history"])
    base["ask_history"] = Array(parsed["ask_history"])
    base["invalidations"] = Array(parsed["invalidations"])
    base["active_candidate_ids"] = Array(parsed["active_candidate_ids"])
    base
  end

  def save_state(path, state)
    return if path.nil?

    state["updated_at"] = Time.now.utc.iso8601
    FileUtils.mkdir_p(File.dirname(File.expand_path(path)))
    File.write(path, JSON.pretty_generate(state) + "\n", encoding: "utf-8")
  end

  def write_output(path, result)
    destination = File.expand_path(path)
    directory = File.dirname(destination)
    FileUtils.mkdir_p(directory)
    tempfile = Tempfile.new([".#{File.basename(destination)}.", ".tmp"], directory)
    begin
      tempfile.write(JSON.pretty_generate(result) + "\n")
      tempfile.flush
      tempfile.fsync
      tempfile.close
      File.rename(tempfile.path, destination)
    ensure
      tempfile.close!
    end
  end

  def record_stage(state, stage, artifact, extra = {})
    state["stages"][stage] = {
      "stage" => stage,
      "status" => artifact["status"] || "completed",
      "completed_at" => Time.now.utc.iso8601,
      "artifact_sha256" => Digest::SHA256.hexdigest(JSON.generate(artifact)),
      "artifact" => artifact
    }.merge(extra)
  end

  def record_digest(state, key, path)
    return unless path && File.file?(path)

    absolute = File.expand_path(path)
    state["digests"][key] = Digest::SHA256.file(absolute).hexdigest
    state["digest_sources"][key] = absolute
  end

  def current_digests(state)
    state["digests"].keys.each_with_object({}) do |key, memo|
      source = state["digest_sources"][key]
      next unless source && File.file?(source)

      memo[key] = Digest::SHA256.file(source).hexdigest
    end
  end

  def verified_correspondence_current?(state)
    stage = state.dig("stages", "correspond")
    return false unless stage.is_a?(Hash)

    artifact = stage["artifact"]
    return false unless artifact.is_a?(Hash)
    return false unless artifact["diagnosis"] == "correspondence_verified_within_declared_tcb"
    return false unless stage["artifact_sha256"] == Digest::SHA256.hexdigest(JSON.generate(artifact))

    recorded_source = state.dig("digests", "source_sha256")
    source_path = state.dig("digest_sources", "source_sha256")
    return false unless recorded_source.is_a?(String) && recorded_source.match?(/\A[0-9a-f]{64}\z/)
    return false unless source_path.is_a?(String) && File.file?(source_path)
    return false unless artifact["source_sha256"] == recorded_source

    Digest::SHA256.file(source_path).hexdigest == recorded_source
  rescue SystemCallError, TypeError
    false
  end

  def parse_json_arg(value, label)
    return nil if value.nil?
    return value if value.is_a?(Hash) || value.is_a?(Array)

    JSON.parse(value)
  rescue JSON::ParserError => error
    raise ArgumentError, "#{label} is not valid JSON: #{error.message}"
  end

  # ---------------------------------------------------------------------------
  # Discount domain helpers
  # ---------------------------------------------------------------------------

  def discount_candidate_eval(id)
    case id
    when "discount_A_floor_after"
      ->(input) { (input["price"] * (100 - input["rate"])) / 100 }
    when "discount_B_floor_discount"
      ->(input) { input["price"] - ((input["price"] * input["rate"]) / 100) }
    end
  end

  def discount_candidate(id)
    spec = DISCOUNT_CANDIDATE_SPECS.find { |c| c["id"] == id }
    return nil unless spec

    eval_fn = discount_candidate_eval(id)
    return nil unless eval_fn

    spec.merge("eval" => eval_fn)
  end

  def discount_examples_from_expectations(expectations)
    Array(expectations).filter_map do |exp|
      next unless exp["extraction_status"] == "extracted" && !exp["hypothesis_only"]

      args = exp.dig("operation", "args")
      next unless args.is_a?(Array) && args.length == 2 && args.all? { |a| a.is_a?(Integer) }

      matcher = exp["matcher"] || {}
      next unless matcher["polarity"] == "to" && %w[eq be eql ==].include?(matcher["name"])
      next unless exp["expected_value"].is_a?(Integer)

      {
        "price" => args[0],
        "rate" => args[1],
        "output" => exp["expected_value"],
        "evidence_ids" => [exp["expectation_id"]]
      }
    end
  end

  def normalize_discount_example(raw, source:)
    h = raw.transform_keys(&:to_s)
    price = h["price"]
    rate = h["rate"]
    output = h.key?("output") ? h["output"] : h["expected"]
    unless price.is_a?(Integer) && rate.is_a?(Integer) && output.is_a?(Integer)
      raise ArgumentError, "#{source} example must contain integer price, rate, output"
    end

    {
      "price" => price,
      "rate" => rate,
      "output" => output,
      "evidence_ids" => Array(h["evidence_ids"]) | [source]
    }
  end

  def active_discount_ids(state, default_both: true, trusted_public_key: nil)
    ids = Array(state["active_candidate_ids"])
    ids = DISCOUNT_CANDIDATE_SPECS.map { |c| c["id"] } if ids.empty? && default_both && !state["stages"].key?("generalize") && !state["stages"].key?("extract")
    return ids unless state["stages"].key?("generalize") || state["stages"].key?("extract")

    stage = state.dig("stages", "generalize")
    artifact = stage.is_a?(Hash) && stage["artifact"]
    return [] unless stage.is_a?(Hash) && stage["status"] == "candidates_generated" && artifact.is_a?(Hash)
    return [] unless artifact["domain"] == "discount" &&
                     stage["artifact_sha256"] == Digest::SHA256.hexdigest(JSON.generate(artifact))

    artifact_ids = Array(artifact["candidates"]).map { |candidate| candidate.is_a?(Hash) && candidate["candidate_id"] }.compact
    return [] if artifact_ids.empty? || artifact_ids.uniq.length != artifact_ids.length
    return [] unless artifact_ids.all? { |id| DISCOUNT_CANDIDATE_SPECS.any? { |spec| spec["id"] == id } }
    return [] unless artifact_ids.sort == Array(artifact["surviving_candidate_ids"]).sort

    if state.dig("stages", "extract")
      extract_stage = state.dig("stages", "extract")
      extract_artifact = extract_stage.is_a?(Hash) && extract_stage["artifact"]
      return [] unless extract_artifact.is_a?(Hash) &&
                       extract_stage["artifact_sha256"] == Digest::SHA256.hexdigest(JSON.generate(extract_artifact))

      fresh, = fresh_extractor_evidence?(extract_artifact, source_path: extract_stage["source_path"])
      return [] unless fresh
    end

    return [] unless ids.all? { |id| artifact_ids.include?(id) }
    return ids if ids.sort == artifact_ids.sort

    narrowing = state["narrowing"]
    return [] unless narrowing.is_a?(Hash) && narrowing["approval_verified"] == true &&
                     narrowing.dig("approval_verification", "verified") == true &&
                     Array(narrowing["prior_surviving_candidate_ids"]).sort == artifact_ids.sort &&
                     Array(narrowing["surviving_candidate_ids"]).sort == ids.sort

    return [] if trusted_public_key.nil?

    approval = narrowing["signed_approval_record"] || narrowing["approval_record"]
    return [] unless approval.is_a?(Hash)

    pre_narrowing_state = state.merge("active_candidate_ids" => artifact_ids)
    binding = RailsFormal::ApprovalCli.approval_binding_for_record(
      domain: "discount", state: pre_narrowing_state, record: approval
    )
    verified_approval = RailsFormal::ApprovalCli.verify_record(
      approval,
      public_key: trusted_public_key,
      expected_binding: binding,
      required_authority: RailsFormal::ApprovalCli::REQUIRED_AUTHORITY,
      subject_scope: "discount"
    )
    approved_example = verified_approval["approved_example"]
    approved_input = approved_example.is_a?(Hash) ? approved_example["input"] : nil
    approved_output = approved_example.is_a?(Hash) ? approved_example["output"] : nil
    opened_ids = Array(verified_approval["opened_eval_ids"])
    if approved_input && opened_ids.empty?
      approved_input = approved_input.transform_keys(&:to_s) if approved_input.is_a?(Hash)
      opened_ids = ["approved_example:price=#{approved_input['price']},rate=#{approved_input['rate']}"]
    end
    recomputed = RailsFormal::UnderspecifiedSemanticsExtractor.narrow_candidates(
      candidates: artifact_ids.filter_map { |id| discount_candidate(id) },
      decision_kind: verified_approval.fetch("decision_kind"),
      approved_input: approved_input,
      approved_output: approved_output,
      approved_rule_id: verified_approval["approved_rule_id"],
      opened_eval_ids: opened_ids
    )
    return [] unless Array(recomputed["surviving_candidate_ids"]).sort == ids.sort

    ids
  rescue RailsFormal::ApprovalCli::Invalid, ArgumentError, KeyError, TypeError
    []
  end

  # ---------------------------------------------------------------------------
  # Subcommands
  # ---------------------------------------------------------------------------

  def cmd_extract(opts, state, _state_path)
    inferred = if opts[:spec].to_s.include?("g1_discount") || opts[:klass] == "DiscountPricing"
      "discount"
    elsif (opts[:spec] || opts[:minitest]) && opts[:klass] && opts[:method] && opts[:klass] != "NeutralAmountApprovalRule"
      "auto"
    else
      "amount"
    end
    domain = opts[:domain] || inferred
    raise ArgumentError, "choose either --minitest or --spec" if opts[:minitest] && opts[:spec]
    spec_path = opts[:minitest] || opts[:spec]
    target_class = opts[:klass]
    target_method = opts[:method]
    input_types = parse_json_arg(opts[:input_types], "--input-types") if opts[:input_types]

    if RULE_FAMILIES.key?(domain) || domain == "auto"
      raise ArgumentError, "provide --class, --method and --spec or --minitest" unless target_class && target_method && spec_path
      input_types ||= {}
    elsif opts[:minitest]
      raise ArgumentError, "provide both --class and --method or neither" if target_class.nil? != target_method.nil?
      input_types ||= {}
    elsif domain == "discount"
      spec_path ||= DISCOUNT_SPEC_FIXTURE
      target_class ||= "DiscountPricing"
      target_method ||= "discounted_price"
      input_types ||= {
        "price" => { "type" => "integer", "unit" => "JPY" },
        "rate" => { "type" => "integer", "unit" => "percent" }
      }
    else
      spec_path ||= AMOUNT_SPEC_FIXTURE
      target_class ||= "NeutralAmountApprovalRule"
      target_method ||= "approvable?"
      input_types ||= { "amount_yen" => { "type" => "integer", "unit" => "JPY" } }
    end
    raise ArgumentError, "spec file does not exist: #{spec_path}" unless File.file?(spec_path)

    if opts[:minitest]
      result = RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: File.expand_path(spec_path), input_types_and_units: input_types, repo_root: REPO_ROOT,
        target_class: target_class, target_method: target_method
      )
      result["target"] = { "class" => target_class, "method" => target_method } if target_class
    elsif opts[:extended]
      raise ArgumentError, "--extended requires --spec" unless opts[:spec] || spec_path
      result = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: File.expand_path(spec_path), input_types_and_units: input_types, repo_root: REPO_ROOT
      )
      result["target"] = { "class" => target_class, "method" => target_method } if target_class && target_method
    else
      result = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: File.expand_path(spec_path),
        target_class: target_class,
        target_method: target_method,
        input_types_and_units: input_types,
        repo_root: REPO_ROOT
      )
    end

    state["stages"].clear
    state["digests"].clear
    state["digest_sources"].clear
    state.delete("training_examples")
    state["active_candidate_ids"] = []
    state["narrowing"] = nil
    state["domain"] = domain
    state["target"] = result["target"]
    record_digest(state, "spec_sha256", spec_path)
    record_digest(state, "test_sha256", spec_path)
    record_stage(state, "extract", result, "source_path" => File.expand_path(spec_path))
    result
  end

  def fresh_extractor_evidence?(artifact, source_path: nil)
    return [false, "missing_source_digest"] unless artifact.is_a?(Hash)
    return [false, "missing_extractor_framework"] unless artifact["framework"].is_a?(String)
    return [false, "unsupported_extractor_framework"] unless %w[minitest rspec].include?(artifact["framework"])

    extractor_digest = artifact["extractor_sha256"]
    return [false, "missing_extractor_digest"] unless extractor_digest.is_a?(String)
    return [false, "invalid_extractor_digest"] unless extractor_digest.match?(/\A[0-9a-f]{64}\z/)
    current_extractor_digest = Digest::SHA256.file(File.join(REPO_ROOT, "lib/rails_formal/rspec_expectation_extractor.rb")).hexdigest
    return [false, "extractor_source_stale"] unless extractor_digest == current_extractor_digest

    source_digest = artifact["source_digest"]
    runtime_probe = artifact["runtime_probe"]
    trace_digest = runtime_probe.is_a?(Hash) ? runtime_probe["trace_digest"] : nil
    return [false, "invalid_source_digest"] unless source_digest.is_a?(String) && source_digest.match?(/\A[0-9a-f]{64}\z/)
    return [false, "runtime_observation_incomplete"] unless runtime_probe.is_a?(Hash) && runtime_probe["observer_complete"] == true
    return [false, "runtime_source_digest_mismatch"] unless runtime_probe["source_digest_after_runtime"] == source_digest
    return [false, "runtime_source_changed"] unless runtime_probe["observation_status"] == "source_unchanged"
    return [false, "invalid_runtime_trace_digest"] unless trace_digest.is_a?(String) && trace_digest.match?(/\A[0-9a-f]{64}\z/)
    if artifact["framework"] == "minitest"
      trace_payload = runtime_probe["trace_payload"]
      return [false, "minitest_runtime_trace_payload_missing"] unless trace_payload.is_a?(Hash)
      return [false, "minitest_runtime_trace_payload_digest_mismatch"] unless
        Digest::SHA256.hexdigest(JSON.pretty_generate(trace_payload)) == trace_digest
    else
      trace_payload = runtime_probe["trace_payload"]
      return [false, "rspec_runtime_trace_payload_missing"] unless trace_payload.is_a?(Hash)
      return [false, "rspec_runtime_trace_payload_digest_mismatch"] unless
        Digest::SHA256.hexdigest(JSON.pretty_generate(trace_payload)) == trace_digest
    end

    path = source_path || artifact["spec_path"]
    return [false, "missing_source_path"] unless path.is_a?(String) && !path.empty?

    absolute_path = File.expand_path(path, REPO_ROOT)
    return [false, "source_file_missing"] unless File.file?(absolute_path)
    actual_source_digest = begin
      Digest::SHA256.file(absolute_path).hexdigest
    rescue Errno::ENOENT, Errno::EACCES
      return [false, "source_digest_stale"]
    end
    return [false, "source_digest_stale"] unless actual_source_digest == source_digest

    if artifact["framework"] == "minitest"
      current_environment = RailsFormal::RSpecExpectationExtractor.minitest_runtime_environment_binding(
        test_path: absolute_path, repo_root: REPO_ROOT
      )
      return [false, "minitest_runtime_environment_changed_during_observation"] unless
        runtime_probe["runtime_environment_status"] == "unchanged"
      observed_environment = runtime_probe["runtime_environment"]
      trace_environment = runtime_probe.dig("trace_payload", "runtime_environment")
      return [false, "minitest_runtime_environment_mismatch"] unless
        trace_environment.is_a?(Hash) && trace_environment["minitest_version"].is_a?(String) &&
        %w[ruby_engine ruby_version ruby_patchlevel ruby_description ruby_executable_sha256].all? do |key|
          trace_environment[key] == current_environment[key]
        end && observed_environment == current_environment.merge("minitest_version" => trace_environment["minitest_version"])

      rows = artifact["expectations"]
      return [false, "minitest_expectations_missing"] unless rows.is_a?(Array) && !rows.empty?
      input_types = rows.first.is_a?(Hash) ? rows.first["input_types_and_units"] : nil
      return [false, "minitest_input_types_invalid"] unless input_types.is_a?(Hash)

      static_rows = RailsFormal::RSpecExpectationExtractor.extract_minitest_static_expectations(
        test_path: absolute_path, input_types_and_units: input_types
      )
      return [false, "minitest_static_expectation_ids_mismatch"] unless
        static_rows.map { |row| row["expectation_id"] } == rows.map { |row| row.is_a?(Hash) ? row["expectation_id"] : nil }

      static_rows.zip(rows).each do |static_row, observed_row|
        runtime_resolved = observed_row.is_a?(Hash) &&
          observed_row["expected_value_source"] == "source_bound_runtime_assertion_argument"
        runtime_resolution_valid = runtime_resolved &&
          static_row["extraction_status"] == "unsupported_expected_expression" &&
          %w[assert_equal refute_equal].include?(static_row.dig("matcher", "name")) &&
          observed_row.dig("matcher", "supported") == true &&
          observed_row["runtime_expected_value_status"] == "observed" &&
          observed_row["expected_value"] == observed_row["runtime_expected_value"]
        mismatched_fields = static_row.filter_map do |key, value|
          matches = if runtime_resolution_valid && %w[expected_value extraction_status unsupported_reason].include?(key)
                      true
                    elsif runtime_resolution_valid && key == "matcher"
                      observed_row[key].is_a?(Hash) && observed_row[key].merge("supported" => value["supported"]) == value
                    else
                      observed_row[key] == value
                    end
          key unless matches
        end
        return [false, "minitest_static_expectation_mismatch"] unless mismatched_fields.empty?
      end
    elsif artifact["framework"] == "rspec"
      current_environment = RailsFormal::RSpecExpectationExtractor.rspec_runtime_environment_binding(
        ruby_executable: RbConfig.ruby, gemfile: File.join(REPO_ROOT, "rails_example", "Gemfile")
      )
      return [false, "rspec_runtime_environment_changed_during_observation"] unless
        runtime_probe["runtime_environment_status"] == "unchanged"
      observed_environment = runtime_probe["runtime_environment"]
      trace_environment = runtime_probe.dig("trace_payload", "runtime_environment")
      child_ruby_environment_matches = trace_environment.is_a?(Hash) &&
        %w[ruby_engine ruby_version ruby_patchlevel ruby_description ruby_executable_sha256].all? { |key|
          trace_environment[key] == current_environment[key]
        }
      runtime_environment_matches = trace_environment.is_a?(Hash) &&
        trace_environment["rspec_version"].is_a?(String) &&
        current_environment["locked_rspec_core_version"].is_a?(String) &&
        trace_environment["rspec_version"] == current_environment["locked_rspec_core_version"] &&
        child_ruby_environment_matches &&
        observed_environment == current_environment.merge("rspec_version" => trace_environment["rspec_version"])
      return [false, "rspec_runtime_environment_mismatch"] unless runtime_environment_matches
    end

    rows = Array(artifact["expectations"])
    eligible = rows.select do |expectation|
      expectation.is_a?(Hash) && expectation["execution_status"] == "passed" &&
        expectation["observation_status"] == "observed" && expectation["runtime_match_status"] == "matched"
    end
    eligible.each do |expectation|
      events = expectation["runtime_evidence"]
      unless expectation["source_digest"] == source_digest && expectation["runtime_trace_digest"] == trace_digest &&
             events.is_a?(Array) && !events.empty? && events.all? do |event|
               event.is_a?(Hash) && event["source_digest"] == source_digest && event["trace_digest"] == trace_digest
             end
        return [false, "expectation_runtime_evidence_mismatch"]
      end
    end

    if artifact["framework"] == "minitest" && !minitest_runtime_trace_bindings_valid?(rows, runtime_probe["trace_payload"])
      return [false, "minitest_runtime_evidence_not_bound_to_trace"]
    end

    [true, nil]
  end

  def minitest_runtime_trace_bindings_valid?(expectations, trace_payload)
    assertions = trace_payload.is_a?(Hash) ? trace_payload["assertions"] : nil
    return false unless assertions.is_a?(Array)

    claimed = {}
    Array(expectations).select do |expectation|
      expectation.is_a?(Hash) && expectation["execution_status"] == "passed" &&
        expectation["extraction_status"] == "extracted" && expectation["runtime_match_status"] == "matched"
    end.all? do |expectation|
      events = expectation["runtime_evidence"]
      next false unless events.is_a?(Array) && !events.empty?
      first_serializable_event = events.find do |event|
        event.is_a?(Hash) && event["target_serializable"] == true
      end
      next false unless first_serializable_event &&
        expectation["observed_value"] == first_serializable_event["observed_value"] &&
        expectation["runtime_expected_value"] == first_serializable_event["expected_argument"]

      if expectation["expected_value_source"] == "source_bound_runtime_assertion_argument"
        next false unless %w[assert_equal refute_equal].include?(expectation.dig("matcher", "name")) &&
          expectation["expected_value"] == first_serializable_event["expected_argument"] &&
          first_serializable_event["expected_argument_serializable"] == true
      elsif expectation.key?("expected_value_source") && expectation["expected_value_source"] != "static_source"
        next false
      end

      events.all? do |event|
        next false unless event.is_a?(Hash)

        site = event["call_site"]
        trace_index = assertions.each_index.find do |index|
          next false if claimed[index]

          assertion = assertions[index]
          trace_site = assertion.is_a?(Hash) ? assertion["call_site"] : nil
          trace_site.is_a?(Hash) && site.is_a?(Hash) &&
            trace_site["file"] == RailsFormal::RSpecExpectationExtractor.runtime_trace_path(site["file"]) &&
            trace_site["line"] == site["line"] &&
            assertion["method"] == event["matcher_class"] &&
            assertion["expected_arg"] == event["expected_argument"] &&
            assertion["actual_arg"] == event["observed_value"] &&
            assertion["outcome"] == event["outcome"]
        end
        next false unless trace_index

        claimed[trace_index] = true
        true
      end
    end
  end

  def frozen_event_flag(event)
    return event["observed_frozen"] if [true, false].include?(event["observed_frozen"])

    event["observed_value"] if [true, false].include?(event["observed_value"])
  end

  def dropped_passed_include_expectations?(raw_expectations, classified, target)
    return false unless target.is_a?(Hash)

    classified_ids = Array(classified).map { |exp| exp["expectation_id"] }
    Array(raw_expectations).any? do |exp|
      operation = exp["operation"] || {}
      matcher = exp["matcher"] || {}
      operation["receiver"] == target["class"] && operation["method"] == target["method"] &&
        exp["execution_status"] == "passed" && %w[include assert_includes].include?(matcher["name"]) &&
        matcher["polarity"] == "to" && !classified_ids.include?(exp["expectation_id"])
    end
  end

  def training_expectations(expectations, target)
    classified = expectations.flat_map do |exp|
      operation = exp.fetch("operation")
      next [] unless operation["receiver"] == target["class"] && operation["method"] == target["method"]
      next [] unless exp["execution_status"] == "passed" && exp["observation_status"] == "observed"
      next [] unless exp["runtime_match_status"] == "matched" && Array(exp["stubs_and_mocks"]).empty?
      next [] if exp["hypothesis_only"]
      matcher = exp.fetch("matcher")
      if matcher["name"] == "be_between"
        bounds = exp["expected_value"]
        floatish = bounds.is_a?(Hash) && [bounds["min"], bounds["max"], exp["observed_value"]].any? do |value|
          value.is_a?(Float) || (value.is_a?(Numeric) && !value.is_a?(Integer))
        end
        if floatish
          events = Array(exp["runtime_evidence"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless %w[to not_to].include?(matcher["polarity"])
          next [] unless events.any? && events.all? do |event|
            value = event["observed_value"]
            value.is_a?(Numeric) && (!value.is_a?(Float) || value.finite?) &&
              event["outcome"] == "passed" && event["target_serializable"]
          end

          next events.map do |event|
            exp.merge("expectation_id" => event.fetch("execution_id"),
                      "observed_value" => event.fetch("observed_value"),
                      "runtime_evidence" => [event])
          end
        end
        integer_between = bounds.is_a?(Hash) && bounds["min"].is_a?(Integer) && bounds["max"].is_a?(Integer) &&
                          matcher["polarity"] == "to"
        next [] unless integer_between
      end
      if (parity = RailsFormal::IntegerParity.constraint(matcher["name"], matcher["polarity"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] && event["observed_value"].is_a?(Integer)
        end

        next [exp.merge("expected_value" => parity, "parity" => parity)]
      end
      substring_events = Array(exp["runtime_evidence"])
      if (needle = RailsFormal::SubstringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], substring_events.dig(0, "observed_value")))
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless substring_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::SubstringRules.accepts?(needle, event["observed_value"])
        end

        next [exp.merge("substring_needle" => needle)]
      end
      if (needle = RailsFormal::ExcludeSubstringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], substring_events.dig(0, "observed_value")))
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless substring_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeSubstringRules.accepts?(needle, event["observed_value"])
        end

        next [exp.merge("exclude_substring_needle" => needle)]
      end
      string_include_events = Array(exp["runtime_evidence"])
      needle = RailsFormal::IncludeLiteralStringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], string_include_events.dig(0, "observed_value"))
      if needle.is_a?(String)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless string_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralStringRules.accepts?(event["observed_value"], needle)
        end

        next [exp.merge("include_literal_string" => needle)]
      end
      strings_include_events = Array(exp["runtime_evidence"])
      needles = RailsFormal::IncludeLiteralStringsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], strings_include_events.dig(0, "observed_value"))
      if needles.is_a?(Array)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless strings_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralStringsRules.accepts?(event["observed_value"], needles)
        end

        next [exp.merge("include_literal_strings" => needles)]
      end
      mixed_include_events = Array(exp["runtime_evidence"])
      mixed = RailsFormal::IncludeLiteralIntStringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], mixed_include_events.dig(0, "observed_value"))
      if mixed.is_a?(Hash)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless mixed_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralIntStringRules.accepts?(event["observed_value"], mixed["literal"], mixed["needle"])
        end

        next [exp.merge("include_literal_int_string" => mixed)]
      end
      symbol_include_events = Array(exp["runtime_evidence"])
      symbol_needle = RailsFormal::IncludeLiteralSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], symbol_include_events.dig(0, "observed_value"))
      if symbol_needle.is_a?(Hash)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless symbol_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralSymbolRules.accepts?(event["observed_value"], symbol_needle)
        end

        next [exp.merge("include_literal_symbol" => symbol_needle)]
      end
      symbols_include_events = Array(exp["runtime_evidence"])
      symbol_needles = RailsFormal::IncludeLiteralSymbolsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], symbols_include_events.dig(0, "observed_value"))
      if symbol_needles.is_a?(Array)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless symbols_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralSymbolsRules.accepts?(event["observed_value"], symbol_needles)
        end

        next [exp.merge("include_literal_symbols" => symbol_needles)]
      end
      int_symbol_include_events = Array(exp["runtime_evidence"])
      int_symbol = RailsFormal::IncludeLiteralIntSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], int_symbol_include_events.dig(0, "observed_value"))
      if int_symbol.is_a?(Hash)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless int_symbol_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralIntSymbolRules.accepts?(event["observed_value"], int_symbol["literal"], int_symbol["needle"])
        end

        next [exp.merge("include_literal_int_symbol" => int_symbol)]
      end
      str_symbol_include_events = Array(exp["runtime_evidence"])
      str_symbol = RailsFormal::IncludeLiteralStrSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], str_symbol_include_events.dig(0, "observed_value"))
      if str_symbol.is_a?(Hash)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless str_symbol_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralStrSymbolRules.accepts?(event["observed_value"], str_symbol["literal"], str_symbol["needle"])
        end

        next [exp.merge("include_literal_str_symbol" => str_symbol)]
      end
      true_string_include_events = Array(exp["runtime_evidence"])
      true_string = RailsFormal::IncludeLiteralTrueStringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], true_string_include_events.dig(0, "observed_value"))
      if true_string.is_a?(Hash)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless true_string_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralTrueStringRules.accepts?(event["observed_value"], true_string["literal"], true_string["needle"])
        end

        next [exp.merge("include_literal_true_string" => true_string)]
      end
      false_string_include_events = Array(exp["runtime_evidence"])
      false_string = RailsFormal::IncludeLiteralFalseStringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], false_string_include_events.dig(0, "observed_value"))
      if false_string.is_a?(Hash)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless false_string_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralFalseStringRules.accepts?(event["observed_value"], false_string["literal"], false_string["needle"])
        end

        next [exp.merge("include_literal_false_string" => false_string)]
      end
      nil_string_include_events = Array(exp["runtime_evidence"])
      nil_string = RailsFormal::IncludeLiteralNilStringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], nil_string_include_events.dig(0, "observed_value"))
      if nil_string.is_a?(Hash)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless nil_string_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralNilStringRules.accepts?(event["observed_value"], nil_string["literal"], nil_string["needle"])
        end

        next [exp.merge("include_literal_nil_string" => nil_string)]
      end
      true_symbol_include_events = Array(exp["runtime_evidence"])
      true_symbol = RailsFormal::IncludeLiteralTrueSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], true_symbol_include_events.dig(0, "observed_value"))
      if true_symbol.is_a?(Hash)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless true_symbol_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralTrueSymbolRules.accepts?(event["observed_value"], true_symbol["literal"], true_symbol["needle"])
        end

        next [exp.merge("include_literal_true_symbol" => true_symbol)]
      end
      false_symbol_include_events = Array(exp["runtime_evidence"])
      false_symbol = RailsFormal::IncludeLiteralFalseSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], false_symbol_include_events.dig(0, "observed_value"))
      if false_symbol.is_a?(Hash)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless false_symbol_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralFalseSymbolRules.accepts?(event["observed_value"], false_symbol["literal"], false_symbol["needle"])
        end

        next [exp.merge("include_literal_false_symbol" => false_symbol)]
      end
      nil_symbol_include_events = Array(exp["runtime_evidence"])
      nil_symbol = RailsFormal::IncludeLiteralNilSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], nil_symbol_include_events.dig(0, "observed_value"))
      if nil_symbol.is_a?(Hash)
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless nil_symbol_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralNilSymbolRules.accepts?(event["observed_value"], nil_symbol["literal"], nil_symbol["needle"])
        end

        next [exp.merge("include_literal_nil_symbol" => nil_symbol)]
      end
      true_include_events = Array(exp["runtime_evidence"])
      true_needle = RailsFormal::IncludeLiteralTrueRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], true_include_events.dig(0, "observed_value"))
      if true_needle == true
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless true_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralTrueRules.accepts?(event["observed_value"], true_needle)
        end

        next [exp.merge("include_literal_true" => true)]
      end
      false_include_events = Array(exp["runtime_evidence"])
      false_needle = RailsFormal::IncludeLiteralFalseRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], false_include_events.dig(0, "observed_value"))
      if false_needle == false
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless false_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralFalseRules.accepts?(event["observed_value"], false_needle)
        end

        next [exp.merge("include_literal_false" => true)]
      end
      nil_include_events = Array(exp["runtime_evidence"])
      if RailsFormal::IncludeNilLiteralRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], nil_include_events.dig(0, "observed_value"))
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless nil_include_events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeNilLiteralRules.accepts?(event["observed_value"], nil)
        end

        next [exp.merge("include_nil_literal" => true)]
      end
      if (parity = RailsFormal::IncludeOddEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeOddEvenRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_odd_even" => parity)]
      end
      if (parity = RailsFormal::IncludePositiveNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludePositiveNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_positive_negative" => parity)]
      end
      if (parity = RailsFormal::IncludeFalseNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeFalseNilRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_false_nil" => parity)]
      end
      if (parity = RailsFormal::IncludeFalseNilLiteralsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeFalseNilLiteralsRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_false_nil_literals" => parity)]
      end
      if (parity = RailsFormal::IncludeLiteralNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::IncludeLiteralNilRules.literal_of(exp["expected_members"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralNilRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("include_literal_nil" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::IncludeLiteralFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::IncludeLiteralFalseyRules.literal_of(exp["expected_members"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralFalseyRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("include_literal_falsey" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::IncludeLiteralNilLiteralsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::IncludeLiteralNilLiteralsRules.literal_of(exp["expected_members"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralNilLiteralsRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("include_literal_nil_literals" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::IncludeLiteralFalseLiteralsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::IncludeLiteralFalseLiteralsRules.literal_of(exp["expected_members"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralFalseLiteralsRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("include_literal_false_literals" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::IncludeLiteralTrueLiteralsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::IncludeLiteralTrueLiteralsRules.literal_of(exp["expected_members"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralTrueLiteralsRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("include_literal_true_literals" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::IncludeTrueNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeTrueNilRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_true_nil" => parity)]
      end
      if (parity = RailsFormal::IncludeTrueNilLiteralsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeTrueNilLiteralsRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_true_nil_literals" => parity)]
      end
      if (parity = RailsFormal::IncludeTrueFalseRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeTrueFalseRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_true_false" => parity)]
      end
      if (parity = RailsFormal::IncludeTrueFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeTrueFalseyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_true_falsey" => parity)]
      end
      if (parity = RailsFormal::IncludeNilTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeNilTruthyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_nil_truthy" => parity)]
      end
      if (parity = RailsFormal::IncludeFalseTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeFalseTruthyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_false_truthy" => parity)]
      end
      if (parity = RailsFormal::IncludeTruthyFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeTruthyFalseyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_truthy_falsey" => parity)]
      end
      if (parity = RailsFormal::IncludeBeNilTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeBeNilTruthyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_be_nil_truthy" => parity)]
      end
      if (parity = RailsFormal::IncludeOddZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeOddZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_odd_zero" => parity)]
      end
      if (parity = RailsFormal::IncludePositiveZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludePositiveZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_positive_zero" => parity)]
      end
      if (parity = RailsFormal::IncludeNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeNegativeZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_negative_zero" => parity)]
      end
      if (parity = RailsFormal::IncludePositiveNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludePositiveNegativeZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_positive_negative_zero" => parity)]
      end
      if (parity = RailsFormal::IncludeOddEvenZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeOddEvenZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_odd_even_zero" => parity)]
      end
      if (parity = RailsFormal::IncludeOddPositiveZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeOddPositiveZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_odd_positive_zero" => parity)]
      end
      if (parity = RailsFormal::IncludeOddNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeOddNegativeZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_odd_negative_zero" => parity)]
      end
      if (parity = RailsFormal::IncludeEvenPositiveZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeEvenPositiveZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_even_positive_zero" => parity)]
      end
      if (parity = RailsFormal::IncludeEvenNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeEvenNegativeZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_even_negative_zero" => parity)]
      end
      if (parity = RailsFormal::IncludeOddEvenPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeOddEvenPositiveRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_odd_even_positive" => parity)]
      end
      if (parity = RailsFormal::IncludeOddEvenNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeOddEvenNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_odd_even_negative" => parity)]
      end
      if (parity = RailsFormal::IncludeOddPositiveNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeOddPositiveNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_odd_positive_negative" => parity)]
      end
      if (parity = RailsFormal::IncludeEvenPositiveNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeEvenPositiveNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_even_positive_negative" => parity)]
      end
      if (parity = RailsFormal::IncludeOddRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeOddRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_odd" => parity)]
      end
      if (parity = RailsFormal::IncludeEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeEvenRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_even" => parity)]
      end
      if (parity = RailsFormal::IncludePositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludePositiveRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_positive" => parity)]
      end
      if (parity = RailsFormal::IncludeNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_negative" => parity)]
      end
      if (parity = RailsFormal::IncludeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("include_zero" => parity)]
      end
      if (parity = RailsFormal::AllOddRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::AllOddRules.accepts?(event["observed_value"])
        end

        next [exp.merge("all_odd" => parity)]
      end
      if (parity = RailsFormal::AllEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::AllEvenRules.accepts?(event["observed_value"])
        end

        next [exp.merge("all_even" => parity)]
      end
      if (parity = RailsFormal::AllPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::AllPositiveRules.accepts?(event["observed_value"])
        end

        next [exp.merge("all_positive" => parity)]
      end
      if (parity = RailsFormal::AllNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::AllNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("all_negative" => parity)]
      end
      if (parity = RailsFormal::AllZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::AllZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("all_zero" => parity)]
      end
      if (parity = RailsFormal::ExcludeNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_negative" => parity)]
      end
      if (parity = RailsFormal::ExcludePositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludePositiveRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_positive" => parity)]
      end
      if (parity = RailsFormal::ExcludeEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeEvenRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_even" => parity)]
      end
      if (parity = RailsFormal::ExcludeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_zero" => parity)]
      end
      if (parity = RailsFormal::ExcludePositiveNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludePositiveNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_positive_negative" => parity)]
      end
      if (parity = RailsFormal::ExcludeEvenZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeEvenZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_even_zero" => parity)]
      end
      if (parity = RailsFormal::ExcludeOddZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeOddZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_odd_zero" => parity)]
      end
      if (parity = RailsFormal::ExcludePositiveZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludePositiveZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_positive_zero" => parity)]
      end
      if (parity = RailsFormal::ExcludeNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeNegativeZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_negative_zero" => parity)]
      end
      if (parity = RailsFormal::ExcludeOddPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeOddPositiveRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_odd_positive" => parity)]
      end
      if (parity = RailsFormal::ExcludeOddNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeOddNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_odd_negative" => parity)]
      end
      if (parity = RailsFormal::ExcludeEvenPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeEvenPositiveRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_even_positive" => parity)]
      end
      if (parity = RailsFormal::ExcludeEvenNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeEvenNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_even_negative" => parity)]
      end
      if (parity = RailsFormal::ExcludeOddEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeOddEvenRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_odd_even" => parity)]
      end
      if (parity = RailsFormal::ExcludeOddRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeOddRules.accepts?(event["observed_value"])
        end

        next [exp.merge("exclude_odd" => parity)]
      end
      if (hash = RailsFormal::HashKeyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::HashKeyRules.accepts_row?(hash, event["observed_value"])
        end

        next [exp.merge("hash_keys" => hash["keys"], "hash_pairs" => hash["pairs"], "hash_values" => hash["values"],
                        "hash_excluded_keys" => hash["excluded_keys"], "hash_excluded_pairs" => hash["excluded_pairs"],
                        "hash_excluded_values" => hash["excluded_values"])]
      end
      if (excluded = RailsFormal::ExcludeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludeRules.accepts?(excluded, event["observed_value"])
        end

        next [exp.merge("exclude_members" => excluded)]
      end
      if %w[include assert_includes refute_includes].include?(matcher["name"]) &&
         %w[to not_to].include?(matcher["polarity"])
        events = Array(exp["runtime_evidence"])
        members = RailsFormal::IncludeRules.members_of(exp["expected_members"], exp["expected_value"])
        next [] unless members && exp["extraction_status"] == "extracted"
        polarity = matcher["name"] == "refute_includes" ? "not_to" : matcher["polarity"]
        integer_array_ok = events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            (polarity == "to" ? RailsFormal::IncludeRules.accepts?(members, event["observed_value"]) :
              members.none? { |member| RailsFormal::IncludeRules.accepts?([member], event["observed_value"]) })
        end
        if integer_array_ok
          next [exp.merge("matcher" => matcher.merge("polarity" => polarity),
                          (polarity == "to" ? "include_members" : "exclude_members") => members)]
        end
        extras_allowed_singleton = polarity == "to" && members.size == 1 && events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::IncludeLiteralIntStringRules.extras_allowed_integer_member?(event["observed_value"], members.first)
        end
        next [exp.merge("include_singleton_integer" => members.first)] if extras_allowed_singleton

        next []
      end
      if (affix = RailsFormal::PrefixRules.constraint(matcher["name"], matcher["polarity"]))
        events = Array(exp["runtime_evidence"])
        needle = exp["expected_value"]
        next [] unless needle.is_a?(String) && exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::PrefixRules.accepts?(affix, needle, event["observed_value"])
        end

        next [exp.merge("prefix_affix" => affix, "prefix_needle" => needle)]
      end
      if (affix = RailsFormal::ExcludePrefixRules.constraint(matcher["name"], matcher["polarity"]))
        events = Array(exp["runtime_evidence"])
        needle = exp["expected_value"]
        next [] unless RailsFormal::ExcludePrefixRules.literal_needle?(needle) && exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ExcludePrefixRules.accepts?(affix, needle, event["observed_value"])
        end

        next [exp.merge("exclude_prefix_affix" => affix, "exclude_prefix_needle" => needle)]
      end
      if (constraints = RailsFormal::IntegerBounds.predicate_constraints(matcher["name"], matcher["polarity"]) ||
                       RailsFormal::IntegerBounds.between_constraints(exp["expected_value"], matcher["polarity"]) ||
                       RailsFormal::IntegerBounds.within_constraints(matcher["name"], matcher["modifier"], exp["expected_value"], matcher["polarity"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] && event["observed_value"].is_a?(Integer)
        end

        next constraints.map do |operator, bound|
          exp.merge(
            "expected_value" => bound,
            "matcher" => matcher.merge("operator" => operator, "polarity" => "to")
          )
        end
      end
      if matcher["operator"] &&
         (RailsFormal::IntegerBounds::NEGATED.key?(matcher["operator"]) ||
          %w[assert_operator refute_operator].include?(matcher["name"]))
        events = Array(exp["runtime_evidence"])
        op = matcher["operator"]
        next [] unless RailsFormal::IntegerBounds::NEGATED.key?(op)
        next [] unless matcher["supported"] || exp["extraction_status"] == "unsupported_expected_expression"
        next [] unless events.all? do |event|
          sample = event["sample"]
          event["outcome"] == "passed" && sample && sample["operator"] == op &&
            event["target_serializable"] && sample["expected"].is_a?(Integer) && event["observed_value"].is_a?(Integer)
        end

        next events.map do |event|
          sample = event.fetch("sample")
          exp.merge("expectation_id" => event.fetch("execution_id"), "runtime_evidence" => [event],
                    "operation" => operation.merge("args" => sample.fetch("args")), "expected_value" => sample.fetch("expected"),
                    "expectation_value_source" => (exp["extraction_status"] == "extracted" ? "static_expected_value" : "runtime_assertion_argument"))
        end
      end
      if (parity = RailsFormal::FalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::FalseyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("be_falsey" => parity)]
      end
      if (attrs = RailsFormal::HaveAttributesRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        attributes = RailsFormal::HaveAttributesRules.attributes_from(exp["expected_value"])
        next [] unless exp["extraction_status"] == "extracted" && attributes
        next [] unless events.all? do |event|
          event["outcome"] == "passed" &&
            RailsFormal::HaveAttributesRules.accepts?(attributes, event["observed_attributes"] || exp["observed_attributes"])
        end

        next [exp.merge("have_attributes" => attrs, "attributes" => attributes)]
      end
      if (parity = RailsFormal::NonNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::NonNilRules.accepts?(event["observed_value"])
        end

        next [exp.merge("non_nil" => parity)]
      end
      if (parity = RailsFormal::TruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::TruthyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("truthy" => parity)]
      end
      if (parity = RailsFormal::EmptyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::EmptyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("empty" => parity)]
      end
      frozen_constraint = RailsFormal::FrozenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"])
      minitest_frozen = matcher["name"] == "assert_predicate" && matcher["polarity"] == "to" &&
        matcher["operator"] == "frozen?" && exp["expected_value"] == true
      frozen_constraint ||= "frozen" if minitest_frozen
      if frozen_constraint
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && frozen_event_flag(event) == true
        end

        next [exp.merge("frozen" => frozen_constraint)]
      end
      if (parity = RailsFormal::ExistRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["observed_exist"] == true
        end

        next [exp.merge("exist" => parity)]
      end
      if (class_name = RailsFormal::InstanceOfRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["observed_class"] == class_name
        end

        next [exp.merge("instance_of" => class_name)]
      end
      if (class_name = RailsFormal::KindOfRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && Array(event["observed_ancestors"]).include?(class_name)
        end

        next [exp.merge("kind_of" => class_name)]
      end
      if (covered = RailsFormal::CoverRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::CoverRules.accepts?(event["observed_value"], covered)
        end

        next [exp.merge("cover" => covered)]
      end
      if (respond_method = RailsFormal::RespondToRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::RespondToRules.accepts?(event["observed_value"], respond_method)
        end

        next [exp.merge("respond_to" => respond_method)]
      end
      if (parity = RailsFormal::NilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::NilRules.accepts?(event["observed_value"])
        end

        next [exp.merge("be_nil" => parity)]
      end
      if (parity = RailsFormal::ContainOddEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainOddEvenRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_odd_even" => parity)]
      end
      if (parity = RailsFormal::ContainOddPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainOddPositiveRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_odd_positive" => parity)]
      end
      if (parity = RailsFormal::ContainOddOddRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainOddOddRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_odd_odd" => parity)]
      end
      if (parity = RailsFormal::ContainEvenEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainEvenEvenRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_even_even" => parity)]
      end
      if (parity = RailsFormal::ContainPositiveNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainPositiveNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_positive_negative" => parity)]
      end
      if (parity = RailsFormal::ContainPositivePositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainPositivePositiveRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_positive_positive" => parity)]
      end
      if (parity = RailsFormal::ContainNegativeNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainNegativeNegativeRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_negative_negative" => parity)]
      end
      if (parity = RailsFormal::ContainZeroZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainZeroZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_zero_zero" => parity)]
      end
      if (parity = RailsFormal::ContainPositiveZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainPositiveZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_positive_zero" => parity)]
      end
      if (parity = RailsFormal::ContainNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainNegativeZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_negative_zero" => parity)]
      end
      if (parity = RailsFormal::ContainOddZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainOddZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_odd_zero" => parity)]
      end
      if (parity = RailsFormal::ContainEvenZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainEvenZeroRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_even_zero" => parity)]
      end
      if (parity = RailsFormal::ContainLiteralEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::ContainLiteralEvenRules.literal_of(exp["expected_value"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainLiteralEvenRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("contain_literal_even" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::ContainLiteralZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::ContainLiteralZeroRules.literal_of(exp["expected_value"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainLiteralZeroRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("contain_literal_zero" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::ContainLiteralOddRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::ContainLiteralOddRules.literal_of(exp["expected_value"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainLiteralOddRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("contain_literal_odd" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::ContainLiteralPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::ContainLiteralPositiveRules.literal_of(exp["expected_value"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainLiteralPositiveRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("contain_literal_positive" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::ContainLiteralNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::ContainLiteralNegativeRules.literal_of(exp["expected_value"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainLiteralNegativeRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("contain_literal_negative" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::ContainLiteralNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::ContainLiteralNilRules.literal_of(exp["expected_value"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainLiteralNilRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("contain_literal_nil" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::ContainNilBeNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainNilBeNilRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_nil_be_nil" => parity)]
      end
      if (parity = RailsFormal::ContainBeNilBeNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainBeNilBeNilRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_be_nil_be_nil" => parity)]
      end
      if (parity = RailsFormal::ContainLiteralFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::ContainLiteralFalseyRules.literal_of(exp["expected_value"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainLiteralFalseyRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("contain_literal_falsey" => parity, "contain_literal" => literal)]
      end
      if (parity = RailsFormal::ContainFalseFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainFalseFalseyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_false_falsey" => parity)]
      end
      if (parity = RailsFormal::ContainFalseNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainFalseNilRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_false_nil" => parity)]
      end
      if (parity = RailsFormal::ContainTrueNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainTrueNilRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_true_nil" => parity)]
      end
      if (parity = RailsFormal::ContainTrueFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainTrueFalseyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_true_falsey" => parity)]
      end
      if (parity = RailsFormal::ContainTrueTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainTrueTruthyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_true_truthy" => parity)]
      end
      if (parity = RailsFormal::ContainNilTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainNilTruthyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_nil_truthy" => parity)]
      end
      if (parity = RailsFormal::ContainFalseTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainFalseTruthyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_false_truthy" => parity)]
      end
      if (parity = RailsFormal::ContainTruthyFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainTruthyFalseyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_truthy_falsey" => parity)]
      end
      if (parity = RailsFormal::ContainTruthyTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainTruthyTruthyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_truthy_truthy" => parity)]
      end
      if (parity = RailsFormal::ContainBeNilTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainBeNilTruthyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_be_nil_truthy" => parity)]
      end
      if (parity = RailsFormal::ContainNilFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainNilFalseyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_nil_falsey" => parity)]
      end
      if (parity = RailsFormal::ContainBeNilFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainBeNilFalseyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_be_nil_falsey" => parity)]
      end
      if (parity = RailsFormal::ContainFalseyFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainFalseyFalseyRules.accepts?(event["observed_value"])
        end

        next [exp.merge("contain_falsey_falsey" => parity)]
      end
      if (parity = RailsFormal::ContainLiteralTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        literal = RailsFormal::ContainLiteralTruthyRules.literal_of(exp["expected_value"])
        next [] unless exp["extraction_status"] == "extracted"
        next [] unless events.all? do |event|
          event["outcome"] == "passed" && event["target_serializable"] &&
            RailsFormal::ContainLiteralTruthyRules.accepts?(event["observed_value"], literal)
        end

        next [exp.merge("contain_literal_truthy" => parity, "contain_literal" => literal)]
      end
      if %w[contain_exactly match_array].include?(matcher["name"])
        events = Array(exp["runtime_evidence"])
        next [] if events.empty? || events.any? { |event| event["outcome"] != "passed" }
        next [] unless matcher["polarity"] != "not_to" && exp["extraction_status"] == "extracted"
        next [] unless RailsFormal::CollectionRules.serializable_array?(exp["expected_value"]) &&
                       RailsFormal::CollectionRules.serializable_array?(exp["observed_value"])
        next [] unless RailsFormal::CollectionRules.same_members?(exp["observed_value"], exp["expected_value"])
        next [exp]
      end
      if (attributes = RailsFormal::HaveAttributesRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        observed_attributes = exp["observed_attributes"] || events.filter_map { |event| event["observed_attributes"] }.first
        next [] unless exp["extraction_status"] == "extracted" && events.any? && events.all? do |event|
          event["outcome"] == "passed" && RailsFormal::HaveAttributesRules.accepts?(attributes, event["observed_attributes"] || observed_attributes)
        end

        next [exp.merge("have_attributes" => attributes,
                        "attributes" => RailsFormal::HaveAttributesRules.attributes_from(exp["expected_value"]),
                        "observed_attributes" => observed_attributes)]
      end
      if %w[eq eql be == assert_equal refute_equal assert refute assert_nil].include?(matcher["name"]) &&
         RailsFormal::CollectionRules.serializable_array?(exp["expected_value"]) &&
         RailsFormal::CollectionRules.serializable_array?(exp["observed_value"])
        events = Array(exp["runtime_evidence"])
        next [] unless matcher["polarity"] != "not_to" && exp["extraction_status"] == "extracted" &&
                       events.any? && events.all? { |event| event["outcome"] == "passed" && event["observed_value"] == exp["expected_value"] }

        next [exp.merge("matcher" => matcher.merge("name" => "eq"))]
      end
      if %w[eq eql be == assert_equal].include?(matcher["name"]) &&
         RailsFormal::CollectionRules.serializable_array?(exp["expected_value"]) &&
         RailsFormal::CollectionRules.serializable_array?(exp["observed_value"])
        events = Array(exp["runtime_evidence"])
        next [] unless matcher["polarity"] == "to" && exp["extraction_status"] == "extracted" &&
                       events.any? && events.all? { |event| event["outcome"] == "passed" && event["observed_value"] == exp["expected_value"] }

        next [exp.merge("matcher" => matcher.merge("name" => "eq"))]
      end
      if (attributes = RailsFormal::HaveAttributesRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
        events = Array(exp["runtime_evidence"])
        observed_attributes = exp["observed_attributes"] || events.filter_map { |event| event["observed_attributes"] }.first
        next [] unless exp["extraction_status"] == "extracted" && events.any? && events.all? do |event|
          event["outcome"] == "passed" && RailsFormal::HaveAttributesRules.accepts?(attributes, event["observed_attributes"] || observed_attributes)
        end

        next [exp.merge("have_attributes" => attributes,
                        "attributes" => RailsFormal::HaveAttributesRules.attributes_from(exp["expected_value"]),
                        "observed_attributes" => observed_attributes)]
      end
      next [] unless %w[eq eql be == assert_equal refute_equal assert refute assert_nil].include?(matcher["name"])

      normalized = exp.merge("matcher" => matcher.merge("name" => "eq"))
      events = Array(exp["runtime_evidence"])
      next [] if events.empty? || events.any? { |event| event["outcome"] != "passed" }
      if %w[assert refute].include?(matcher["name"])
        next [] unless events.all? { |event| event["target_serializable"] && [true, false].include?(event["observed_value"]) }
      end
      if operation["all_args_literal"] && exp["extraction_status"] == "extracted" &&
         [Integer, TrueClass, FalseClass].include?(exp["expected_value"].class)
        next [] if operation["args"].any? { |arg| arg.is_a?(String) } &&
                   !events.all? { |event| event.dig("sample", "args") == operation["args"] }
        next [normalized]
      end
      if operation["all_args_literal"] && exp["extraction_status"] == "extracted" &&
         RailsFormal::LookupRules.serializable?(exp["expected_value"])
        next [] unless events.all? { |event| event["target_serializable"] && event["observed_value"].eql?(exp["expected_value"]) }
        next [normalized]
      end
      next [] unless %w[extracted unsupported_input unsupported_expected_expression].include?(exp["extraction_status"])
      next [] unless events.all? { |event| event["sample"] }

      events.map do |event|
        sample = event.fetch("sample")
        normalized.merge(
          "expectation_id" => event.fetch("execution_id"), "runtime_evidence" => [event],
          "operation" => operation.merge("args" => sample.fetch("args")),
          "expected_value" => sample.fetch("expected"),
          "extraction_status" => "extracted", "unsupported_reason" => nil
        )
      end
    end
    classified = RailsFormal::IncludeLiteralStringsRules.combine_singleton_string_expectations(classified)
    classified = RailsFormal::IncludeLiteralSymbolsRules.combine_singleton_symbol_expectations(classified)
    classified = RailsFormal::IncludeLiteralIntStringRules.combine_singleton_int_string_expectations(classified)
    classified = RailsFormal::IncludeLiteralIntSymbolRules.combine_singleton_int_symbol_expectations(classified)
    classified = RailsFormal::IncludeLiteralStrSymbolRules.combine_singleton_str_symbol_expectations(classified)
    classified = RailsFormal::IncludeLiteralTrueStringRules.combine_singleton_true_string_expectations(classified)
    classified = RailsFormal::IncludeLiteralFalseStringRules.combine_singleton_false_string_expectations(classified)
    classified = RailsFormal::IncludeLiteralNilStringRules.combine_singleton_nil_string_expectations(classified)
    classified = RailsFormal::IncludeLiteralTrueSymbolRules.combine_singleton_true_symbol_expectations(classified)
    classified = RailsFormal::IncludeLiteralFalseSymbolRules.combine_singleton_false_symbol_expectations(classified)
    classified = RailsFormal::IncludeLiteralNilSymbolRules.combine_singleton_nil_symbol_expectations(classified)
    classified = RailsFormal::IncludeFalseNilLiteralsRules.combine_singleton_false_nil_expectations(classified)
    classified = RailsFormal::IncludeTrueFalseRules.combine_singleton_true_false_expectations(classified)
    classified = RailsFormal::IncludeTrueNilLiteralsRules.combine_singleton_true_nil_expectations(classified)
    classified = RailsFormal::IncludeLiteralTrueLiteralsRules.combine_singleton_int_true_expectations(classified)
    classified = RailsFormal::IncludeLiteralFalseLiteralsRules.combine_singleton_int_false_expectations(classified)
    classified = RailsFormal::IncludeLiteralNilLiteralsRules.combine_singleton_int_nil_expectations(classified)
    RailsFormal::IncludeLiteralIntStringRules.drop_uncombined_singleton_integers(classified, "include_singleton_integer")
  end

  def apply_holdout_with_partition(candidate_set, expectations:, target:, partition:, candidate_family: nil)
    groups = partition.is_a?(Hash) ? Array(partition["train_example_ids"]) : []
    complete = groups.any? && groups.all? { |group| group.is_a?(String) && !group.empty? } && groups.uniq == groups
    candidate_set["training_example_group_ids"] = groups if candidate_set.is_a?(Hash)
    candidate_set["training_example_groups_complete"] = complete if candidate_set.is_a?(Hash)
    RailsFormal::SpecCandidateGenerator.apply_finite_holdout(
      candidate_set, expectations: expectations, target: target, candidate_family: candidate_family
    )
  end

  def training_row(row, id)
    raise ArgumentError, "expected input and output" unless row.is_a?(Hash) && row.key?("input") && row.key?("output")

    row.slice("input", "output", "operator").merge("polarity" => "to", "evidence_id" => id)
  end

  def inferred_artifact(state)
    stage = state.dig("stages", "generalize")
    return unless stage && stage["status"] != "invalidated"

    artifact = stage.fetch("artifact")
    return unless artifact["domain"] == state["domain"] && RULE_FAMILIES.key?(artifact["domain"])
    return unless Digest::SHA256.hexdigest(JSON.generate(artifact)) == stage["artifact_sha256"]
    return unless Array(artifact["surviving_candidate_ids"]) == state["active_candidate_ids"]

    extract_stage = state.dig("stages", "extract")
    extract_artifact = extract_stage && extract_stage["artifact"]
    if extract_artifact.is_a?(Hash) && extract_artifact["kind"] == RailsFormal::RSpecExpectationExtractor::KIND
      fresh, = fresh_extractor_evidence?(extract_artifact, source_path: extract_stage["source_path"])
      return unless fresh
      return if extract_artifact["framework"] != "minitest" && !verify_rspec_evidence_document(extract_artifact)
      return unless extract_artifact["target"] == artifact["target"]
      return unless artifact["holdout_partition"] || candidate_training_rows_bind_to_extraction?(artifact, extract_artifact)
    end

    if artifact["holdout_partition"]
      return unless extract_artifact.is_a?(Hash) && extract_artifact["kind"] == RailsFormal::RSpecExpectationExtractor::KIND
      return unless verify_partitioned_holdout_artifact(state, artifact, extract_artifact)
    elsif artifact.key?("holdout_ratio") || artifact.key?("holdout_evaluation") ||
          artifact.key?("holdout_inconclusive_candidate_ids")
      return
    end

    if !artifact["holdout_partition"] &&
       (artifact["status"] == "candidates_generated" ||
        (artifact["domain"] == "affine_bounds" && artifact["status"] == "no_candidates_found"))
      recovered = if artifact["candidate_family"] == "integer_collection_return"
                    return unless extract_artifact.is_a?(Hash)

                    RailsFormal::SpecCandidateGenerator.synthesize_candidates(
                      expectations: training_expectations(Array(extract_artifact["expectations"]), artifact.fetch("target")),
                      target: artifact.fetch("target")
                    ).merge("domain" => artifact["domain"], "target" => artifact["target"])
                  else
                    RULE_FAMILIES.fetch(artifact["domain"]).synthesize(artifact.fetch("training_examples_checked"), artifact["domain"], artifact["target"])
                  end
      if artifact["domain"] == "bounds" && extract_artifact.is_a?(Hash)
        expectations = training_expectations(Array(extract_artifact["expectations"]), artifact.fetch("target"))
        parity_rows = expectations.filter_map do |expectation|
          next unless expectation["parity"]

          observed = Array(expectation["runtime_evidence"]).map { |event| event["observed_value"] }.uniq
          { "input" => expectation.dig("operation", "args"), "parity" => expectation["parity"],
            "output" => expectation["parity"], "observed" => observed.first,
            "evidence_id" => expectation["expectation_id"] }
        end
        recovered = RailsFormal::IntegerBounds.refine_with_parity(recovered, parity_rows)
      end
      return unless recovered == artifact
    end
    artifact
  end

  def verify_partitioned_holdout_artifact(state, artifact, extract_artifact)
    ratio = artifact["holdout_ratio"]
    partition = artifact["holdout_partition"]
    return false unless ratio.is_a?(Numeric) && ratio.positive? && ratio < 1
    return false unless partition.is_a?(Hash) && partition["salt"].is_a?(String)
    extract_stage = state.dig("stages", "extract")
    fresh, = fresh_extractor_evidence?(extract_artifact, source_path: extract_stage && extract_stage["source_path"])
    return false unless fresh
    return false if extract_artifact["framework"] != "minitest" && !verify_rspec_evidence_document(extract_artifact)
    return false unless extract_artifact["target"] == artifact["target"]

    expectations = training_expectations(Array(extract_artifact["expectations"]), artifact.fetch("target"))
    split = RailsFormal::SpecCandidateGenerator.split_by_example_group(
      expectations, holdout_ratio: ratio, salt: partition.fetch("salt")
    )
    return false unless split["status"] == "partitioned"
    return false unless partition == split.slice("salt", "train_example_ids", "eval_example_ids")
    train_ids = split.fetch("train_expectations").map { |row| row.fetch("expectation_id") }
    training_extract = extract_artifact.merge("expectations" => split.fetch("train_expectations").map do |expectation|
      expectations.find { |row| row["expectation_id"] == expectation["expectation_id"] }
    end)
    return false unless candidate_training_rows_bind_to_extraction?(artifact, training_extract)
    rows = Array(artifact.fetch("training_examples_checked")).select { |row| train_ids.include?(row["evidence_id"]) }
    if artifact["domain"] == "bounds"
      train_expectations = split.fetch("train_expectations")
      parity_expectations = train_expectations.select { |expectation| expectation["parity"] }
      comparison_ids = train_expectations.reject { |expectation| expectation["parity"] }.map { |expectation| expectation["expectation_id"] }
      rows = rows.select { |row| comparison_ids.include?(row["evidence_id"]) }
      return false unless rows.length == comparison_ids.length
    else
      return false unless rows.length == train_ids.length
    end

    regenerated = if artifact["candidate_family"] == "integer_collection_return"
                    RailsFormal::SpecCandidateGenerator.synthesize_candidates(
                      expectations: split.fetch("train_expectations"), target: artifact.fetch("target")
                    ).merge("domain" => artifact.fetch("domain"), "target" => artifact.fetch("target"))
                  else
                    family = RULE_FAMILIES.fetch(artifact.fetch("domain"))
                    family.synthesize(rows, artifact.fetch("domain"), artifact.fetch("target"))
                  end
    if artifact["domain"] == "bounds" && parity_expectations.any?
      parity_rows = parity_expectations.map do |expectation|
        observed = Array(expectation["runtime_evidence"]).map { |event| event["observed_value"] }.uniq
        { "input" => expectation.dig("operation", "args"), "parity" => expectation["parity"],
          "output" => expectation["parity"], "observed" => observed.first,
          "evidence_id" => expectation["expectation_id"] }
      end
      regenerated = RailsFormal::IntegerBounds.refine_with_parity(regenerated, parity_rows)
    end
    return false unless regenerated["status"] == "candidates_generated"
    candidate_family = case artifact.fetch("domain")
                       when "affine", "polynomial", "cubic" then "integer_polynomial"
                       when "affine_bounds" then "affine_bounds"
                       when "bounds" then "integer_bounds"
                       when "instance_of", "kind_of" then "class_predicate"
                       when "non_nil", "truthy", "falsey", "empty", "respond_to", "exist", "frozen"
                         "return_predicate"
                       else artifact.fetch("domain")
                       end
    candidate_family = "integer_collection_return" if artifact["candidate_family"] == "integer_collection_return"
    expected = apply_holdout_with_partition(
      regenerated, expectations: split.fetch("eval_expectations"), target: artifact.fetch("target"),
      partition: split, candidate_family: candidate_family
    )
    keys = %w[schema_version kind domain target status scope training_examples_checked intervals candidates
              surviving_candidate_ids ambiguity normative_approved candidate_family holdout_evaluation holdout_rejected_candidate_ids
              holdout_rejected_candidates holdout_inconclusive_candidate_ids candidates_before_holdout
              training_example_group_ids training_example_groups_complete provenance]
    keys.all? { |key| expected[key] == artifact[key] }
  rescue KeyError, TypeError, NoMethodError, ArgumentError
    false
  end

  def candidate_training_rows_bind_to_extraction?(artifact, extract_artifact)
    expectations = training_expectations(Array(extract_artifact["expectations"]), artifact.fetch("target"))
    if artifact["candidate_family"] == "integer_collection_return"
      regenerated = RailsFormal::SpecCandidateGenerator.synthesize_candidates(
        expectations: expectations, target: artifact.fetch("target")
      )
      if artifact["holdout_partition"]
        return regenerated["candidate_family"] == "integer_collection_return" &&
          regenerated["training_examples_checked"] == artifact["training_examples_checked"] &&
          regenerated["candidates"].map { |candidate| candidate["candidate_id"] } == artifact["candidates_before_holdout"]
      end
      return regenerated["candidate_family"] == "integer_collection_return" &&
        regenerated["training_examples_checked"] == artifact["training_examples_checked"] &&
        regenerated["candidates"] == artifact["candidates"]
    end
    if artifact["domain"] == "bounds"
      expected_rows = []
      parity_rows = []
      expectations.each do |expectation|
        events = Array(expectation["runtime_evidence"])
        observed = events.map { |event| event["observed_value"] }.uniq
        if expectation["parity"]
          return false unless observed.one? && RailsFormal::IntegerParity.accepts?(expectation["parity"], observed.first)

          parity_rows << { "input" => expectation.dig("operation", "args"),
                           "parity" => expectation["parity"], "output" => expectation["parity"],
                           "observed" => observed.first, "evidence_id" => expectation["expectation_id"] }
          next
        end

        matcher = expectation.fetch("matcher")
        if matcher["operator"] && !%w[be_between be_within].include?(matcher["name"])
          raw_operator = matcher["operator"]
          raw_bound = expectation["expected_value"]
          return false unless events.any? && events.all? do |event|
            sample = event["sample"]
            sample.is_a?(Hash) && sample["operator"] == raw_operator && sample["expected"] == raw_bound &&
              sample["args"] == expectation.dig("operation", "args")
          end
        end
        operator = matcher["operator"] || "=="
        operator = RailsFormal::IntegerBounds::NEGATED[operator] if matcher["polarity"] == "not_to"
        bound = expectation["expected_value"]
        valid = RailsFormal::IntegerBounds::LEAN.key?(operator) && observed.one? && observed.first.is_a?(Integer) && bound.is_a?(Integer) &&
          events.all? { |event| event["outcome"] == "passed" && event["target_serializable"] }
        expected_rows << { "input" => expectation.dig("operation", "args"), "output" => valid ? bound : nil,
                           "operator" => operator, "observed" => observed.first, "polarity" => "to",
                           "evidence_id" => expectation["expectation_id"] }
      end
      return false if expected_rows.any? { |row| row["output"].nil? }

      reconstructed = RailsFormal::IntegerBounds.synthesize(expected_rows, "bounds", artifact.fetch("target"))
      reconstructed = RailsFormal::IntegerBounds.refine_with_parity(reconstructed, parity_rows)
      return reconstructed["training_examples_checked"] == artifact["training_examples_checked"]
    end
    by_id = expectations.to_h { |expectation| [expectation.fetch("expectation_id"), expectation] }
    rows = artifact.fetch("training_examples_checked")
    return false unless rows.is_a?(Array) && rows.length == expectations.length

    seen = []
    rows.all? do |row|
      next false unless row.is_a?(Hash)

      id = row["evidence_id"]
      expectation = by_id[id]
      next false unless expectation && !seen.include?(id)

      seen << id
      input_matches = row["input"] == expectation.dig("operation", "args")
      observed_matches = if artifact["domain"] == "have_attributes" || !row.key?("observed")
                           true
                         elsif artifact["domain"] == "parity"
                           Array(expectation["runtime_evidence"]).map { |event| event["observed_value"] }.uniq == [row["observed"]]
                         else
                           row["observed"] == expectation["observed_value"]
                         end
      domain_fields_match = case artifact["domain"]
                            when "affine_bounds"
                              events = Array(expectation["runtime_evidence"])
                              matcher = expectation.fetch("matcher")
                              operator = matcher["operator"] || "=="
                              polarity = matcher["polarity"]
                              operator = RailsFormal::IntegerBounds::NEGATED[operator] if polarity == "not_to"
                              samples = events.map { |event| event["sample"] }
                              expected = expectation["expected_value"]
                              operator && expected.is_a?(Integer) && samples.length.positive? &&
                                samples.all? do |sample|
                                  sample.is_a?(Hash) && sample["operator"] == operator &&
                                    sample["expected"] == expected && sample["expected"].is_a?(Integer)
                                end && row["operator"] == operator && row["output"] == expected &&
                                row["polarity"] == "to"
                            when "parity"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              parity = expectation["parity"] || expectation["expected_value"]
                              valid = observed.one? && RailsFormal::IntegerParity.accepts?(parity, observed.first)
                              valid && row["observed"] == observed.first &&
                                row["output"] == parity && row["polarity"] == "to"
                            when "non_nil"
                              values = Array(expectation["runtime_evidence"]).map { |event| event["observed_value"] }
                              expectation["non_nil"] == "non_nil" && row["parity"] == "non_nil" &&
                                row["polarity"] == "not_to" && row["output"] == true &&
                                row["observed_values"] == values
                            when "truthy"
                              values = Array(expectation["runtime_evidence"]).map { |event| event["observed_value"] }
                              expectation["truthy"] == "truthy" && row["parity"] == "truthy" &&
                                row["polarity"] == expectation.dig("matcher", "polarity") &&
                                row["output"] == true && row["observed_values"] == values
                            when "falsey"
                              observed = expectation.dig("runtime_evidence", 0, "observed_value")
                              expectation["be_falsey"] == "be_falsey" && row["parity"] == "be_falsey" &&
                                row["polarity"] == "to" && row["observed"] == observed &&
                                row["output"] == "be_falsey"
                            when "empty"
                              observed = Array(expectation["runtime_evidence"]).map { |event| event["observed_value"] }.uniq
                              valid = observed.length == 1 && RailsFormal::EmptyRules.accepts?(observed.first)
                              expectation["empty"] == "empty" && row["parity"] == "empty" &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? "empty" : nil)
                            when "frozen"
                              events = Array(expectation["runtime_evidence"])
                              flags = events.map { |event| frozen_event_flag(event) }.uniq
                              valid = flags == [true]
                              expectation["frozen"] == "frozen" && row["parity"] == "frozen" &&
                                row["polarity"] == "to" && row["observed"] == events.dig(0, "observed_value") &&
                                row["observed_frozen"] == valid && row["output"] == (valid ? "frozen" : nil)
                            when "exist"
                              events = Array(expectation["runtime_evidence"])
                              flags = events.map { |event| event["observed_exist"] }.uniq
                              valid = flags == [true]
                              expectation["exist"] == "exist" && row["parity"] == "exist" &&
                                row["polarity"] == "to" && row["observed"] == events.dig(0, "observed_value") &&
                                row["observed_exist"] == valid && row["output"] == (valid ? "exist" : nil)
                            when "instance_of"
                              events = Array(expectation["runtime_evidence"])
                              class_name = expectation["instance_of"]
                              classes = events.map { |event| event["observed_class"] }.uniq
                              valid = classes == [class_name]
                              expectation["instance_of"] == class_name && row["class_name"] == class_name &&
                                row["polarity"] == "to" && row["observed"] == events.dig(0, "observed_value") &&
                                row["observed_class"] == classes.first && row["output"] == (valid ? "instance_of" : nil)
                            when "kind_of"
                              events = Array(expectation["runtime_evidence"])
                              class_name = expectation["kind_of"]
                              classes = events.map { |event| event["observed_class"] }.uniq
                              ancestors = events.map { |event| Array(event["observed_ancestors"]) }
                              valid = classes.one? && ancestors.all? { |names| names.include?(class_name) }
                              expectation["kind_of"] == class_name && row["class_name"] == class_name &&
                                row["polarity"] == "to" && row["observed"] == events.dig(0, "observed_value") &&
                                row["observed_class"] == classes.first && row["observed_ancestors"] == ancestors.first &&
                                row["output"] == (valid ? "kind_of" : nil)
                            when "respond_to"
                              events = Array(expectation["runtime_evidence"])
                              method_name = expectation["respond_to"]
                              observed = events.map { |event| event["observed_value"] }.uniq
                              valid = observed.length == 1 && RailsFormal::RespondToRules.accepts?(observed.first, method_name)
                              expectation["respond_to"] == method_name && row["method"] == method_name &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? method_name : nil)
                            when "nil"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              valid = observed.length == 1 && RailsFormal::NilRules.accepts?(observed.first)
                              expectation["be_nil"] == "be_nil" && row["parity"] == "be_nil" &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? "be_nil" : nil)
                            when "include_odd", "include_even", "include_positive", "include_negative", "include_zero",
                                 "all_odd", "all_even", "all_positive", "all_negative", "all_zero"
                              family = {
                                "include_odd" => [RailsFormal::IncludeOddRules, "odd"],
                                "include_even" => [RailsFormal::IncludeEvenRules, "even"],
                                "include_positive" => [RailsFormal::IncludePositiveRules, "positive"],
                                "include_negative" => [RailsFormal::IncludeNegativeRules, "negative"],
                                "include_zero" => [RailsFormal::IncludeZeroRules, "zero"],
                                "all_odd" => [RailsFormal::AllOddRules, "all_odd"],
                                "all_even" => [RailsFormal::AllEvenRules, "all_even"],
                                "all_positive" => [RailsFormal::AllPositiveRules, "all_positive"],
                                "all_negative" => [RailsFormal::AllNegativeRules, "all_negative"],
                                "all_zero" => [RailsFormal::AllZeroRules, "all_zero"]
                              }.fetch(artifact["domain"])
                              rule, parity = family
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              valid = observed.length == 1 && rule.accepts?(observed.first)
                              expectation[artifact["domain"]] == parity && row["parity"] == parity &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? observed.first : nil)
                            when "exclude_negative", "exclude_positive", "exclude_even", "exclude_zero", "exclude_odd",
                                 "exclude_odd_even", "exclude_positive_negative", "exclude_even_zero", "exclude_odd_zero",
                                 "exclude_positive_zero", "exclude_negative_zero", "exclude_odd_positive", "exclude_odd_negative",
                                 "exclude_even_positive", "exclude_even_negative"
                              family = {
                                "exclude_negative" => [RailsFormal::ExcludeNegativeRules, "no_negative", "to", nil],
                                "exclude_positive" => [RailsFormal::ExcludePositiveRules, "no_positive", "to", nil],
                                "exclude_even" => [RailsFormal::ExcludeEvenRules, "no_even", "to", nil],
                                "exclude_zero" => [RailsFormal::ExcludeZeroRules, "no_zero", "to", nil],
                                "exclude_odd" => [RailsFormal::ExcludeOddRules, "no_odd", "to", nil],
                                "exclude_odd_even" => [RailsFormal::ExcludeOddEvenRules, "no_odd_even", "not_to", "no_odd_even"],
                                "exclude_positive_negative" => [RailsFormal::ExcludePositiveNegativeRules, "no_positive_negative", "not_to", "no_positive_negative"],
                                "exclude_even_zero" => [RailsFormal::ExcludeEvenZeroRules, "no_even_zero", "not_to", "no_even_zero"],
                                "exclude_odd_zero" => [RailsFormal::ExcludeOddZeroRules, "no_odd_zero", "not_to", "no_odd_zero"],
                                "exclude_positive_zero" => [RailsFormal::ExcludePositiveZeroRules, "no_positive_zero", "not_to", "no_positive_zero"],
                                "exclude_negative_zero" => [RailsFormal::ExcludeNegativeZeroRules, "no_negative_zero", "not_to", "no_negative_zero"],
                                "exclude_odd_positive" => [RailsFormal::ExcludeOddPositiveRules, "no_odd_positive", "not_to", "no_odd_positive"],
                                "exclude_odd_negative" => [RailsFormal::ExcludeOddNegativeRules, "no_odd_negative", "not_to", "no_odd_negative"],
                                "exclude_even_positive" => [RailsFormal::ExcludeEvenPositiveRules, "no_even_positive", "not_to", "no_even_positive"],
                                "exclude_even_negative" => [RailsFormal::ExcludeEvenNegativeRules, "no_even_negative", "not_to", "no_even_negative"]
                              }.fetch(artifact["domain"])
                              rule, parity, polarity, output_tag = family
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              valid = observed.length == 1 && rule.accepts?(observed.first)
                              output = output_tag || observed.first
                              expectation[artifact["domain"]] == parity && row["parity"] == parity &&
                                row["polarity"] == polarity && row["observed"] == observed.first &&
                                row["output"] == (valid ? output : nil)
                            when "prefix", "exclude_prefix", "substring", "exclude_substring"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              if artifact["domain"] == "prefix"
                                affix = expectation["prefix_affix"]
                                needle = expectation["prefix_needle"]
                                valid = observed.length == 1 && RailsFormal::PrefixRules.accepts?(affix, needle, observed.first)
                                expectation.key?("prefix_affix") && expectation.key?("prefix_needle") &&
                                  row["affix"] == affix && row["needle"] == needle && row["polarity"] == "to" &&
                                  row["observed"] == observed.first && row["output"] == (valid ? observed.first : nil)
                              elsif artifact["domain"] == "exclude_prefix"
                                affix = expectation["exclude_prefix_affix"]
                                needle = expectation["exclude_prefix_needle"]
                                valid = observed.length == 1 && RailsFormal::ExcludePrefixRules.accepts?(affix, needle, observed.first)
                                expectation.key?("exclude_prefix_affix") && expectation.key?("exclude_prefix_needle") &&
                                  row["affix"] == affix && row["needle"] == needle && row["polarity"] == "to" &&
                                  row["observed"] == observed.first && row["output"] == (valid ? observed.first : nil)
                              elsif artifact["domain"] == "substring"
                                needle = expectation["substring_needle"]
                                valid = observed.length == 1 && RailsFormal::SubstringRules.accepts?(needle, observed.first)
                                expectation.key?("substring_needle") && row["needle"] == needle && row["polarity"] == "to" &&
                                  row["observed"] == observed.first && row["output"] == (valid ? observed.first : nil)
                              else
                                needle = expectation["exclude_substring_needle"]
                                valid = observed.length == 1 && RailsFormal::ExcludeSubstringRules.accepts?(needle, observed.first)
                                expectation.key?("exclude_substring_needle") && row["needle"] == needle && row["polarity"] == "to" &&
                                  row["observed"] == observed.first && row["output"] == (valid ? observed.first : nil)
                              end
                            when "include"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              members = expectation["include_members"]
                              valid = observed.length == 1 && RailsFormal::IncludeRules.accepts?(members, observed.first)
                              expectation.key?("include_members") && row["members"] == members && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? observed.first : nil)
                            when "exclude"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              members = expectation["exclude_members"]
                              valid = observed.length == 1 && RailsFormal::ExcludeRules.accepts?(members, observed.first)
                              expectation.key?("exclude_members") && row["excluded"] == members && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? observed.first : nil)
                            when "hash_keys"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              fields = {
                                "keys" => expectation["hash_keys"], "pairs" => expectation["hash_pairs"],
                                "values" => expectation["hash_values"], "excluded_keys" => expectation["hash_excluded_keys"],
                                "excluded_pairs" => expectation["hash_excluded_pairs"], "excluded_values" => expectation["hash_excluded_values"]
                              }
                              valid = observed.length == 1 && RailsFormal::HashKeyRules.accepts_row?(fields, observed.first)
                              fields.all? { |key, value| row[key] == value } && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? observed.first : nil)
                            when "collection"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              exact_matcher = %w[contain_exactly match_array].include?(expectation.dig("matcher", "name"))
                              members = exact_matcher ? expectation["expected_value"] : observed.first
                              valid = observed.length == 1 && RailsFormal::CollectionRules.serializable_array?(observed.first) &&
                                RailsFormal::CollectionRules.serializable_array?(members)
                              constraint = exact_matcher ? "contain_exactly" : "eq"
                              expectation["extraction_status"] == "extracted" &&
                                (exact_matcher ? expectation["execution_status"] == "passed" &&
                                                  RailsFormal::CollectionRules.same_members?(observed.first, members) :
                                                expectation.dig("matcher", "polarity") != "not_to" && observed.length == 1 && observed.first == members) &&
                                row["members"] == (valid ? members : nil) && row["constraint"] == constraint &&
                                row["polarity"] == "to" && row["output"] == (valid ? observed.first : nil)
                            when "have_attributes"
                              events = Array(expectation["runtime_evidence"])
                              attributes = expectation["attributes"] || RailsFormal::HaveAttributesRules.attributes_from(expectation["expected_value"])
                              observed_attributes = expectation["observed_attributes"] || events.filter_map { |event| event["observed_attributes"] }.first
                              valid = RailsFormal::HaveAttributesRules.accepts?(attributes, observed_attributes)
                              expectation["extraction_status"] == "extracted" &&
                                expectation["have_attributes"] == "have_attributes" && expectation["attributes"] == attributes &&
                                row["attributes"] == attributes &&
                                row["observed_attributes"] == observed_attributes && row["observed"] == observed_attributes &&
                                row["parity"] == "have_attributes" && row["polarity"] == "to" &&
                                row["output"] == (valid ? attributes : nil)
                            when "cover"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              covered = expectation["cover"]
                              valid = observed.length == 1 && RailsFormal::CoverRules.accepts?(observed.first, covered)
                              expectation["cover"] == covered && row["covered"] == covered && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? covered : nil)
                            when "contain_odd_even", "contain_odd_positive", "contain_odd_odd", "contain_even_even",
                                 "contain_positive_negative", "contain_positive_positive", "contain_negative_negative",
                                 "contain_zero_zero", "contain_positive_zero", "contain_negative_zero", "contain_odd_zero",
                                 "contain_even_zero", "contain_literal_even", "contain_literal_zero", "contain_literal_odd",
                                 "contain_literal_positive", "contain_literal_negative", "contain_literal_nil",
                                 "contain_nil_be_nil", "contain_be_nil_be_nil", "contain_literal_falsey", "contain_literal_truthy"
                              families = {
                                "contain_odd_even" => RailsFormal::ContainOddEvenRules,
                                "contain_odd_positive" => RailsFormal::ContainOddPositiveRules,
                                "contain_odd_odd" => RailsFormal::ContainOddOddRules,
                                "contain_even_even" => RailsFormal::ContainEvenEvenRules,
                                "contain_positive_negative" => RailsFormal::ContainPositiveNegativeRules,
                                "contain_positive_positive" => RailsFormal::ContainPositivePositiveRules,
                                "contain_negative_negative" => RailsFormal::ContainNegativeNegativeRules,
                                "contain_zero_zero" => RailsFormal::ContainZeroZeroRules,
                                "contain_positive_zero" => RailsFormal::ContainPositiveZeroRules,
                                "contain_negative_zero" => RailsFormal::ContainNegativeZeroRules,
                                "contain_odd_zero" => RailsFormal::ContainOddZeroRules,
                                "contain_even_zero" => RailsFormal::ContainEvenZeroRules,
                                "contain_literal_even" => RailsFormal::ContainLiteralEvenRules,
                                "contain_literal_zero" => RailsFormal::ContainLiteralZeroRules,
                                "contain_literal_odd" => RailsFormal::ContainLiteralOddRules,
                                "contain_literal_positive" => RailsFormal::ContainLiteralPositiveRules,
                                "contain_literal_negative" => RailsFormal::ContainLiteralNegativeRules,
                                "contain_literal_nil" => RailsFormal::ContainLiteralNilRules,
                                "contain_nil_be_nil" => RailsFormal::ContainNilBeNilRules,
                                "contain_be_nil_be_nil" => RailsFormal::ContainBeNilBeNilRules,
                                "contain_literal_falsey" => RailsFormal::ContainLiteralFalseyRules,
                                "contain_literal_truthy" => RailsFormal::ContainLiteralTruthyRules
                              }
                              domain = artifact["domain"]
                              family = families.fetch(domain)
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              literal_domain = domain.start_with?("contain_literal_")
                              literal = literal_domain ? (expectation["contain_literal"] || family.literal_of(expectation["expected_value"])) : nil
                              valid = observed.length == 1 && (literal_domain ? family.accepts?(observed.first, literal) : family.accepts?(observed.first))
                              marker_matches = expectation[domain] == domain && row["parity"] == domain
                              literal_matches = !literal_domain || row["literal"] == literal
                              marker_matches && literal_matches && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? observed.first : nil)
                            when "contain_false_falsey", "contain_false_nil", "contain_true_nil",
                                 "contain_nil_falsey", "contain_be_nil_falsey", "contain_falsey_falsey"
                              families = {
                                "contain_false_falsey" => RailsFormal::ContainFalseFalseyRules,
                                "contain_false_nil" => RailsFormal::ContainFalseNilRules,
                                "contain_true_nil" => RailsFormal::ContainTrueNilRules,
                                "contain_nil_falsey" => RailsFormal::ContainNilFalseyRules,
                                "contain_be_nil_falsey" => RailsFormal::ContainBeNilFalseyRules,
                                "contain_falsey_falsey" => RailsFormal::ContainFalseyFalseyRules
                              }
                              domain = artifact["domain"]
                              family = families.fetch(domain)
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              valid = observed.length == 1 && family.accepts?(observed.first)
                              expectation[domain] == domain && row["parity"] == domain &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? observed.first : nil)
                            when "include_false_nil", "include_false_nil_literals", "include_true_nil",
                                 "include_true_nil_literals", "include_true_false", "include_true_falsey",
                                 "include_nil_truthy", "include_false_truthy", "include_truthy_falsey",
                                 "include_be_nil_truthy"
                              families = {
                                "include_false_nil" => [RailsFormal::IncludeFalseNilRules, "false_nil"],
                                "include_false_nil_literals" => [RailsFormal::IncludeFalseNilLiteralsRules, "false_nil_literals"],
                                "include_true_nil" => [RailsFormal::IncludeTrueNilRules, "true_nil"],
                                "include_true_nil_literals" => [RailsFormal::IncludeTrueNilLiteralsRules, "true_nil_literals"],
                                "include_true_false" => [RailsFormal::IncludeTrueFalseRules, "true_false"],
                                "include_true_falsey" => [RailsFormal::IncludeTrueFalseyRules, "true_falsey"],
                                "include_nil_truthy" => [RailsFormal::IncludeNilTruthyRules, "include_nil_truthy"],
                                "include_false_truthy" => [RailsFormal::IncludeFalseTruthyRules, "include_false_truthy"],
                                "include_truthy_falsey" => [RailsFormal::IncludeTruthyFalseyRules, "include_truthy_falsey"],
                                "include_be_nil_truthy" => [RailsFormal::IncludeBeNilTruthyRules, "include_be_nil_truthy"]
                              }
                              domain = artifact["domain"]
                              family, tag = families.fetch(domain)
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              valid = observed.length == 1 && family.accepts?(observed.first)
                              expectation[domain] == tag && row["parity"] == tag && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? tag : nil)
                            when "include_literal_string"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              needle = expectation["include_literal_string"]
                              valid = observed.length == 1 && RailsFormal::IncludeLiteralStringRules.accepts?(observed.first, needle)
                              needle.is_a?(String) && row["needle"] == needle && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? needle : nil)
                            when "include_literal_strings"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              needles = expectation["include_literal_strings"]
                              valid = observed.length == 1 && RailsFormal::IncludeLiteralStringsRules.accepts?(observed.first, needles)
                              needles.is_a?(Array) && row["needles"] == needles && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? needles : nil)
                            when "include_literal_int_string"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              mixed = expectation["include_literal_int_string"]
                              valid = mixed.is_a?(Hash) && observed.length == 1 &&
                                      RailsFormal::IncludeLiteralIntStringRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
                              mixed.is_a?(Hash) && row["literal"] == mixed["literal"] && row["needle"] == mixed["needle"] &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? [mixed["literal"], mixed["needle"]] : nil)
                            when "include_literal_symbol"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              needle = expectation["include_literal_symbol"]
                              valid = observed.length == 1 && RailsFormal::IncludeLiteralSymbolRules.accepts?(observed.first, needle)
                              RailsFormal::IncludeLiteralSymbolRules.symbol?(needle) && row["needle"] == needle && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? needle : nil)
                            when "include_literal_symbols"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              needles = expectation["include_literal_symbols"]
                              valid = observed.length == 1 && RailsFormal::IncludeLiteralSymbolsRules.accepts?(observed.first, needles)
                              needles.is_a?(Array) && row["needles"] == needles && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? needles : nil)
                            when "include_literal_int_symbol"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              mixed = expectation["include_literal_int_symbol"]
                              valid = mixed.is_a?(Hash) && observed.length == 1 &&
                                      RailsFormal::IncludeLiteralIntSymbolRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
                              mixed.is_a?(Hash) && row["literal"] == mixed["literal"] && row["needle"] == mixed["needle"] &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? [mixed["literal"], mixed["needle"]] : nil)
                            when "include_literal_str_symbol"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              mixed = expectation["include_literal_str_symbol"]
                              valid = mixed.is_a?(Hash) && observed.length == 1 &&
                                      RailsFormal::IncludeLiteralStrSymbolRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
                              mixed.is_a?(Hash) && row["literal"] == mixed["literal"] && row["needle"] == mixed["needle"] &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? [mixed["literal"], mixed["needle"]] : nil)
                            when "include_literal_true_string"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              mixed = expectation["include_literal_true_string"]
                              valid = mixed.is_a?(Hash) && observed.length == 1 &&
                                      RailsFormal::IncludeLiteralTrueStringRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
                              mixed.is_a?(Hash) && row["literal"] == true && mixed["literal"] == true && row["needle"] == mixed["needle"] &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? [true, mixed["needle"]] : nil)
                            when "include_literal_false_string"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              mixed = expectation["include_literal_false_string"]
                              valid = mixed.is_a?(Hash) && observed.length == 1 &&
                                      RailsFormal::IncludeLiteralFalseStringRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
                              mixed.is_a?(Hash) && row["literal"] == false && mixed["literal"] == false && row["needle"] == mixed["needle"] &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? [false, mixed["needle"]] : nil)
                            when "include_literal_nil_string"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              mixed = expectation["include_literal_nil_string"]
                              valid = mixed.is_a?(Hash) && observed.length == 1 &&
                                      RailsFormal::IncludeLiteralNilStringRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
                              mixed.is_a?(Hash) && row["literal"].nil? && mixed["literal"].nil? && row["needle"] == mixed["needle"] &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? [nil, mixed["needle"]] : nil)
                            when "include_literal_true_symbol"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              mixed = expectation["include_literal_true_symbol"]
                              valid = mixed.is_a?(Hash) && observed.length == 1 &&
                                      RailsFormal::IncludeLiteralTrueSymbolRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
                              mixed.is_a?(Hash) && row["literal"] == true && mixed["literal"] == true && row["needle"] == mixed["needle"] &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? [true, mixed["needle"]] : nil)
                            when "include_literal_false_symbol"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              mixed = expectation["include_literal_false_symbol"]
                              valid = mixed.is_a?(Hash) && observed.length == 1 &&
                                      RailsFormal::IncludeLiteralFalseSymbolRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
                              mixed.is_a?(Hash) && row["literal"] == false && mixed["literal"] == false && row["needle"] == mixed["needle"] &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? [false, mixed["needle"]] : nil)
                            when "include_literal_nil_symbol"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              mixed = expectation["include_literal_nil_symbol"]
                              valid = mixed.is_a?(Hash) && observed.length == 1 &&
                                      RailsFormal::IncludeLiteralNilSymbolRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
                              mixed.is_a?(Hash) && row["literal"].nil? && mixed["literal"].nil? && row["needle"] == mixed["needle"] &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? [nil, mixed["needle"]] : nil)
                            when "include_literal_true"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              needle = expectation["include_literal_true"]
                              valid = observed.length == 1 && RailsFormal::IncludeLiteralTrueRules.accepts?(observed.first, needle)
                              needle == true && row["needle"] == true && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? true : nil)
                            when "include_literal_false"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              flagged = expectation["include_literal_false"]
                              valid = observed.length == 1 && RailsFormal::IncludeLiteralFalseRules.accepts?(observed.first, false)
                              flagged == true && row["needle"] == false && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? false : nil)
                            when "include_nil_literal"
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              flagged = expectation["include_nil_literal"]
                              valid = observed.length == 1 && RailsFormal::IncludeNilLiteralRules.accepts?(observed.first, nil)
                              flagged == true && row["needle"].nil? && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? "include_nil_literal" : nil)
                            when "include_literal_nil", "include_literal_falsey", "include_literal_nil_literals",
                                 "include_literal_false_literals", "include_literal_true_literals"
                              families = {
                                "include_literal_nil" => RailsFormal::IncludeLiteralNilRules,
                                "include_literal_falsey" => RailsFormal::IncludeLiteralFalseyRules,
                                "include_literal_nil_literals" => RailsFormal::IncludeLiteralNilLiteralsRules,
                                "include_literal_false_literals" => RailsFormal::IncludeLiteralFalseLiteralsRules,
                                "include_literal_true_literals" => RailsFormal::IncludeLiteralTrueLiteralsRules
                              }
                              domain = artifact["domain"]
                              family = families.fetch(domain)
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              literal = expectation["contain_literal"] || family.literal_of(expectation["expected_members"])
                              valid = observed.length == 1 && family.accepts?(observed.first, literal)
                              expectation[domain] == domain && row["parity"] == domain && row["literal"] == literal &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? domain : nil)
                            when "contain_true_falsey", "contain_true_truthy", "contain_nil_truthy",
                                 "contain_false_truthy", "contain_truthy_falsey", "contain_truthy_truthy",
                                 "contain_be_nil_truthy"
                              families = {
                                "contain_true_falsey" => RailsFormal::ContainTrueFalseyRules,
                                "contain_true_truthy" => RailsFormal::ContainTrueTruthyRules,
                                "contain_nil_truthy" => RailsFormal::ContainNilTruthyRules,
                                "contain_false_truthy" => RailsFormal::ContainFalseTruthyRules,
                                "contain_truthy_falsey" => RailsFormal::ContainTruthyFalseyRules,
                                "contain_truthy_truthy" => RailsFormal::ContainTruthyTruthyRules,
                                "contain_be_nil_truthy" => RailsFormal::ContainBeNilTruthyRules
                              }
                              domain = artifact["domain"]
                              family = families.fetch(domain)
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              valid = observed.length == 1 && family.accepts?(observed.first)
                              expectation[domain] == domain && row["parity"] == domain &&
                                row["polarity"] == "to" && row["observed"] == observed.first &&
                                row["output"] == (valid ? observed.first : nil)
                            when "include_odd_even", "include_positive_negative", "include_odd_zero", "include_positive_zero",
                                 "include_negative_zero", "include_positive_negative_zero", "include_odd_even_zero",
                                 "include_odd_positive_zero", "include_odd_negative_zero", "include_even_positive_zero",
                                 "include_even_negative_zero", "include_odd_even_positive", "include_odd_even_negative",
                                 "include_odd_positive_negative", "include_even_positive_negative"
                              families = {
                                "include_odd_even" => [RailsFormal::IncludeOddEvenRules, "odd_even", nil],
                                "include_positive_negative" => [RailsFormal::IncludePositiveNegativeRules, "positive_negative", "positive_negative"],
                                "include_odd_zero" => [RailsFormal::IncludeOddZeroRules, "odd_zero", "odd_zero"],
                                "include_positive_zero" => [RailsFormal::IncludePositiveZeroRules, "positive_zero", "positive_zero"],
                                "include_negative_zero" => [RailsFormal::IncludeNegativeZeroRules, "negative_zero", "negative_zero"],
                                "include_positive_negative_zero" => [RailsFormal::IncludePositiveNegativeZeroRules, "positive_negative_zero", "positive_negative_zero"],
                                "include_odd_even_zero" => [RailsFormal::IncludeOddEvenZeroRules, "odd_even_zero", "odd_even_zero"],
                                "include_odd_positive_zero" => [RailsFormal::IncludeOddPositiveZeroRules, "odd_positive_zero", "odd_positive_zero"],
                                "include_odd_negative_zero" => [RailsFormal::IncludeOddNegativeZeroRules, "odd_negative_zero", "odd_negative_zero"],
                                "include_even_positive_zero" => [RailsFormal::IncludeEvenPositiveZeroRules, "even_positive_zero", "even_positive_zero"],
                                "include_even_negative_zero" => [RailsFormal::IncludeEvenNegativeZeroRules, "even_negative_zero", "even_negative_zero"],
                                "include_odd_even_positive" => [RailsFormal::IncludeOddEvenPositiveRules, "odd_even_positive", "odd_even_positive"],
                                "include_odd_even_negative" => [RailsFormal::IncludeOddEvenNegativeRules, "odd_even_negative", "odd_even_negative"],
                                "include_odd_positive_negative" => [RailsFormal::IncludeOddPositiveNegativeRules, "odd_positive_negative", "odd_positive_negative"],
                                "include_even_positive_negative" => [RailsFormal::IncludeEvenPositiveNegativeRules, "even_positive_negative", "even_positive_negative"]
                              }
                              domain = artifact["domain"]
                              rule, tag, output_tag = families.fetch(domain)
                              events = Array(expectation["runtime_evidence"])
                              observed = events.map { |event| event["observed_value"] }.uniq
                              valid = observed.length == 1 && rule.accepts?(observed.first)
                              expectation[domain] == tag && row["parity"] == tag && row["polarity"] == "to" &&
                                row["observed"] == observed.first && row["output"] == (valid ? (output_tag || observed.first) : nil)
                            else
                              !CONSTRAINT_DOMAINS.include?(artifact["domain"])
                            end
      input_matches && observed_matches && domain_fields_match
    end && seen.length == expectations.length
  rescue KeyError, TypeError, NoMethodError
    false
  end

  def integer_collection_include_expectations?(expectations)
    rows = Array(expectations)
    return false if rows.empty?

    eligible = rows.all? do |expectation|
      next false unless expectation.is_a?(Hash)

      members = expectation["expected_members"]
      members = expectation["expected_value"].is_a?(Array) ? expectation["expected_value"] : [expectation["expected_value"]] unless members.is_a?(Array)
      operation = expectation["operation"]
      matcher = expectation["matcher"]
      operation.is_a?(Hash) && matcher.is_a?(Hash) &&
        %w[include assert_includes refute_includes].include?(matcher["name"]) &&
        %w[to not_to].include?(matcher["polarity"]) && members.any? && members.all?(Integer) &&
        expectation["observed_value"].is_a?(Array) && expectation["observed_value"].all?(Integer) &&
        operation["args"].is_a?(Array) && operation["args"].all? { |value| RailsFormal::LookupRules.serializable?(value) } &&
        expectation["extraction_status"] == "extracted" && expectation["execution_status"] == "passed" &&
        expectation["runtime_match_status"] == "matched"
    end
    return false unless eligible

    first_operation = rows.first.fetch("operation")
    receiver = first_operation["receiver"]
    method = first_operation["method"]
    return false unless receiver.is_a?(String) && !receiver.empty? && method.is_a?(String) && !method.empty?
    return false unless rows.all? do |expectation|
      operation = expectation.fetch("operation")
      operation["receiver"] == receiver && operation["method"] == method
    end

    candidate_set = RailsFormal::SpecCandidateGenerator.synthesize_candidates(
      expectations: rows, target: { "class" => receiver, "method" => method }
    )
    candidate_set["status"] == "candidates_generated" &&
      candidate_set["candidate_family"] == "integer_collection_return" && Array(candidate_set["candidates"]).any?
  rescue TypeError, ArgumentError, KeyError
    false
  end

  # Membership recovery stays first when IncludeRules/ExcludeRules can synthesize.
  # Collection-return hypotheses apply when membership cannot, or when a
  # non-constant integer-array function template is present.
  def prefer_integer_collection_return?(expectations, rows, domain, target)
    return false unless %w[include exclude].include?(domain)
    return false unless integer_collection_include_expectations?(expectations)

    collection = RailsFormal::SpecCandidateGenerator.synthesize_candidates(
      expectations: expectations, target: target
    )
    return false unless collection["candidate_family"] == "integer_collection_return" &&
                        Array(collection["candidates"]).any?

    kinds = Array(collection["candidates"]).map { |candidate| candidate["candidate_kind"] }
    return true if kinds.any? { |kind| kind != "constant_integer_collection_return" }

    RULE_FAMILIES.fetch(domain).synthesize(rows, domain, target)["status"] != "candidates_generated"
  end

  def integer_collection_should_auto_route?(expectations, target)
    return false unless integer_collection_include_expectations?(expectations)

    collection = RailsFormal::SpecCandidateGenerator.synthesize_candidates(
      expectations: expectations, target: target
    )
    kinds = Array(collection["candidates"]).map { |candidate| candidate["candidate_kind"] }
    return true if kinds.any? { |kind| kind != "constant_integer_collection_return" }

    include_only = expectations.all? { |expectation| expectation["include_members"] }
    exclude_only = expectations.all? { |expectation| expectation["exclude_members"] }
    return true unless include_only || exclude_only

    domain = include_only ? "include" : "exclude"
    rows = expectations.map do |expectation|
      observed = Array(expectation["runtime_evidence"]).map { |event| event["observed_value"] }.uniq
      if include_only
        members = expectation["include_members"]
        valid = observed.size == 1 && RailsFormal::IncludeRules.accepts?(members, observed.first)
        { "input" => expectation.dig("operation", "args"), "output" => valid ? observed.first : nil,
          "members" => members, "observed" => observed.first, "polarity" => "to",
          "evidence_id" => expectation["expectation_id"] }
      else
        excluded = expectation["exclude_members"]
        valid = observed.size == 1 && RailsFormal::ExcludeRules.accepts?(excluded, observed.first)
        { "input" => expectation.dig("operation", "args"), "output" => valid ? observed.first : nil,
          "excluded" => excluded, "observed" => observed.first, "polarity" => "to",
          "evidence_id" => expectation["expectation_id"] }
      end
    end
    RULE_FAMILIES.fetch(domain).synthesize(rows, domain, target)["status"] != "candidates_generated"
  end

  def inferred_string_artifact(state)
    stage = state.dig("stages", "generalize")
    return unless stage && stage["status"] != "invalidated"

    artifact = stage.fetch("artifact")
    return unless %w[prefix exclude_prefix substring exclude_substring].include?(artifact["domain"])
    return unless Digest::SHA256.hexdigest(JSON.generate(artifact)) == stage["artifact_sha256"]
    return unless Array(artifact["surviving_candidate_ids"]) == state["active_candidate_ids"]

    # The state digest only detects accidental edits when the state document
    # itself is trusted. Rebuild string candidates from their recorded rows so
    # a rewritten artifact plus rewritten digest cannot inject new outputs.
    family = RULE_FAMILIES.fetch(artifact.fetch("domain"))
    rows = artifact.fetch("training_examples_checked")
    extract_stage = state.dig("stages", "extract")
    extract_artifact = extract_stage && extract_stage["artifact"]
    return unless extract_artifact.is_a?(Hash) && extract_artifact["kind"] == RailsFormal::RSpecExpectationExtractor::KIND
    fresh, = fresh_extractor_evidence?(extract_artifact, source_path: extract_stage["source_path"])
    return unless fresh && verify_rspec_evidence_document(extract_artifact)
    return unless extract_artifact["target"] == artifact["target"]
    if artifact["holdout_partition"]
      return unless verify_string_holdout_artifact(state, artifact, family, rows, artifact["holdout_partition"])
    else
      source_expectations = training_expectations(Array(extract_artifact["expectations"]), artifact.fetch("target"))
      return unless string_training_rows(source_expectations, artifact.fetch("domain"), family) == rows
    end

    regenerated = family.synthesize(rows, artifact.fetch("domain"), artifact.fetch("target"))
    return unless regenerated["status"] == "candidates_generated"
    return unless regenerated["training_examples_checked"] == rows
    return unless regenerated["constraints"] == artifact["constraints"]
    generated_by_id = regenerated.fetch("candidates").to_h { |candidate| [candidate.fetch("candidate_id"), candidate] }
    return unless artifact.fetch("candidates").all? do |candidate|
      generated_by_id[candidate["candidate_id"]] == candidate
    end
    return unless Array(artifact["candidates_before_holdout"]).all? do |candidate_id|
      generated_by_id.key?(candidate_id)
    end

    partition = artifact["holdout_partition"]
    if partition
      return unless verify_string_holdout_artifact(state, artifact, family, rows, partition)
    elsif artifact.key?("holdout_ratio") || artifact.key?("holdout_evaluation") ||
          artifact.key?("holdout_inconclusive_candidate_ids")
      return
    end

    artifact
  rescue KeyError, TypeError, NoMethodError, ArgumentError
    nil
  end

  def verify_string_holdout_artifact(state, artifact, family, rows, partition)
    ratio = artifact["holdout_ratio"]
    return false unless ratio.is_a?(Numeric) && ratio.positive? && ratio < 1
    return false unless partition.is_a?(Hash) && partition["salt"].is_a?(String)

    extract_stage = state.dig("stages", "extract")
    extract_artifact = extract_stage && extract_stage["artifact"]
    source_path = extract_stage && extract_stage["source_path"]
    return false unless extract_artifact.is_a?(Hash) && extract_artifact["kind"] == RailsFormal::RSpecExpectationExtractor::KIND
    fresh, = fresh_extractor_evidence?(extract_artifact, source_path: source_path)
    return false unless fresh
    return false unless verify_rspec_evidence_document(extract_artifact)
    return false unless extract_artifact["target"] == artifact["target"]

    all_expectations = training_expectations(Array(extract_artifact["expectations"]), artifact.fetch("target"))
    split = RailsFormal::SpecCandidateGenerator.split_by_example_group(
      all_expectations, holdout_ratio: ratio, salt: partition.fetch("salt")
    )
    return false unless split["status"] == "partitioned"
    return false unless partition == split.slice("salt", "train_example_ids", "eval_example_ids")

    expected_rows = string_training_rows(split.fetch("train_expectations"), artifact.fetch("domain"), family)
    return false unless expected_rows == rows

    regenerated = family.synthesize(expected_rows, artifact.fetch("domain"), artifact.fetch("target"))
    return false unless regenerated["status"] == "candidates_generated"
    expected = apply_holdout_with_partition(
      regenerated, expectations: split.fetch("eval_expectations"), target: artifact.fetch("target"),
      partition: split, candidate_family: artifact.fetch("domain")
    )
    %w[status candidates ambiguity holdout_evaluation holdout_rejected_candidate_ids
       holdout_rejected_candidates holdout_inconclusive_candidate_ids candidates_before_holdout].all? do |key|
      expected[key] == artifact[key]
    end
  rescue KeyError, TypeError, NoMethodError, ArgumentError
    false
  end

  def verify_rspec_evidence_document(artifact)
    rspec_evidence_report(artifact)["valid"] == true
  end

  def rspec_evidence_report(artifact)
    Tempfile.create(["ruby_lemma-rspec-evidence-", ".json"]) do |file|
      file.write(JSON.generate(artifact))
      file.flush
      RSpecEvidenceVerifier.new(evidence_path: file.path, repo_root: REPO_ROOT).verify
    end
  rescue IOError, SystemCallError
    { "valid" => false, "errors" => ["rspec_evidence_io_error"] }
  end

  def string_training_rows(expectations, domain, family)
    expectations.map do |expectation|
      events = Array(expectation["runtime_evidence"])
      observed_values = events.map { |event| event["observed_value"] }.uniq
      observed = observed_values.first
      case domain
      when "prefix"
        affix = expectation["prefix_affix"]
        needle = expectation["prefix_needle"]
        valid = observed_values.one? && family.accepts?(affix, needle, observed)
        { "input" => expectation.dig("operation", "args"), "output" => valid ? observed : nil,
          "affix" => affix, "needle" => needle, "observed" => observed, "polarity" => "to",
          "evidence_id" => expectation["expectation_id"] }
      when "exclude_prefix"
        affix = expectation["exclude_prefix_affix"]
        needle = expectation["exclude_prefix_needle"]
        valid = observed_values.one? && family.accepts?(affix, needle, observed)
        { "input" => expectation.dig("operation", "args"), "output" => valid ? observed : nil,
          "affix" => affix, "needle" => needle, "observed" => observed, "polarity" => "to",
          "evidence_id" => expectation["expectation_id"] }
      when "substring"
        needle = expectation["substring_needle"]
        valid = observed_values.one? && family.accepts?(needle, observed)
        { "input" => expectation.dig("operation", "args"), "output" => valid ? observed : nil,
          "needle" => needle, "observed" => observed, "polarity" => "to",
          "evidence_id" => expectation["expectation_id"] }
      when "exclude_substring"
        needle = expectation["exclude_substring_needle"]
        valid = observed_values.one? && family.accepts?(needle, observed)
        { "input" => expectation.dig("operation", "args"), "output" => valid ? observed : nil,
          "needle" => needle, "observed" => observed, "polarity" => "to",
          "evidence_id" => expectation["expectation_id"] }
      else
        raise ArgumentError, "unsupported string candidate family"
      end
    end
  end

  def verified_amount_candidate_artifact(state)
    stage = state.dig("stages", "generalize")
    return unless stage && stage["status"] == "candidates_generated"

    artifact = stage["artifact"]
    return unless artifact.is_a?(Hash) && artifact["domain"] == "amount" && artifact["target"] == state["target"]
    return unless Digest::SHA256.hexdigest(JSON.generate(artifact)) == stage["artifact_sha256"]

    extract_stage = state.dig("stages", "extract")
    extract_artifact = extract_stage && extract_stage["artifact"]
    return unless extract_artifact.is_a?(Hash) && extract_stage["source_path"].is_a?(String)
    return unless Digest::SHA256.hexdigest(JSON.generate(extract_artifact)) == extract_stage["artifact_sha256"]
    fresh, = fresh_extractor_evidence?(extract_artifact, source_path: extract_stage["source_path"])
    return unless fresh
    return unless extract_artifact["target"] == state["target"]

    regenerated = RailsFormal::SpecCandidateGenerator.synthesize_candidates(
      expectations: training_expectations(Array(extract_artifact["expectations"]), state["target"]),
      target: state["target"]
    ).merge("domain" => "amount", "target" => state["target"])
    regenerated.delete("generated_at")
    replayed = artifact.dup
    replayed.delete("generated_at")
    return unless regenerated == replayed

    candidate_ids = Array(artifact["candidates"]).map { |candidate| candidate["candidate_id"] }
    return if candidate_ids.empty? || candidate_ids.any? { |candidate_id| !candidate_id.is_a?(String) || candidate_id.empty? }
    return unless candidate_ids == state["active_candidate_ids"]

    examples = Array(artifact["training_examples_checked"])
    if artifact["candidate_family"] == "integer_collection_return"
      return unless RailsFormal::SpecCandidateGenerator.valid_integer_collection_return_holdout_set?(
        artifact, Array(artifact["candidates"])
      )

      return artifact
    end
    return if examples.empty? || examples.any? do |example|
      !example.is_a?(Hash) || !example["input"].is_a?(Integer) || ![true, false].include?(example["output"]) ||
        !example["evidence_id"].is_a?(String) || example["evidence_id"].empty?
    end

    artifact
  end

  def verified_numeric_range_candidate_artifact(state)
    stage = state.dig("stages", "generalize")
    return unless stage && stage["status"] == "candidates_generated"

    artifact = stage["artifact"]
    return unless artifact.is_a?(Hash) && artifact["domain"] == "numeric_range" &&
                  artifact["candidate_family"] == "rational_range_predicate" && artifact["target"] == state["target"]
    return unless Digest::SHA256.hexdigest(JSON.generate(artifact)) == stage["artifact_sha256"]

    extract_stage = state.dig("stages", "extract")
    extract_artifact = extract_stage && extract_stage["artifact"]
    return unless extract_artifact.is_a?(Hash) && extract_stage["source_path"].is_a?(String)
    return unless Digest::SHA256.hexdigest(JSON.generate(extract_artifact)) == extract_stage["artifact_sha256"]
    fresh, = fresh_extractor_evidence?(extract_artifact, source_path: extract_stage["source_path"])
    return unless fresh
    return unless extract_artifact["target"] == state["target"]

    regenerated = RailsFormal::SpecCandidateGenerator.synthesize_candidates(
      expectations: training_expectations(Array(extract_artifact["expectations"]), state["target"]),
      target: state["target"]
    ).merge("domain" => "numeric_range", "target" => state["target"], "normative_approved" => false)
    regenerated.delete("generated_at")
    replayed = artifact.dup
    replayed.delete("generated_at")
    return unless regenerated == replayed

    candidate_ids = Array(artifact["candidates"]).map { |candidate| candidate["candidate_id"] }
    return if candidate_ids.empty? || candidate_ids.any? { |candidate_id| !candidate_id.is_a?(String) || candidate_id.empty? }
    return unless candidate_ids == state["active_candidate_ids"]

    examples = Array(artifact["training_examples_checked"])
    return if examples.empty? || examples.any? do |example|
      pair = example.is_a?(Hash) && example["input"]
      !pair.is_a?(Array) || pair.length != 2 || !pair.all? { |part| part.is_a?(Integer) } ||
        !pair[1].positive? || ![true, false].include?(example["output"]) ||
        !RailsFormal::SpecCandidateGenerator.rational_pair(example["observed_return_value"]).eql?(pair) ||
        !example["evidence_id"].is_a?(String) || example["evidence_id"].empty?
    end

    artifact
  end

  def cmd_generalize(opts, state, _state_path)
    if opts[:holdout_ratio] && !(opts[:holdout_ratio].positive? && opts[:holdout_ratio] < 1)
      return { "status" => "unsupported_input", "reason" => "holdout_ratio_must_be_between_zero_and_one" }
    end

    input_artifact = if opts[:input]
      JSON.parse(File.read(File.expand_path(opts[:input]), encoding: "utf-8"))
    else
      state.dig("stages", "extract", "artifact")
    end

    expectations = Array(input_artifact && input_artifact["expectations"])
    target = (input_artifact && input_artifact["target"]) || state["target"]
    holdout_expectations = nil
    holdout_partition = nil
    if opts[:holdout_ratio] && input_artifact&.dig("kind") != RailsFormal::RSpecExpectationExtractor::KIND
      return { "status" => "unsupported_input", "reason" => "holdout_requires_grouped_extractor_expectations" }
    end

    if input_artifact && input_artifact["kind"] == RailsFormal::RSpecExpectationExtractor::KIND
      target = input_artifact["target"]
      raise ArgumentError, "generalization requires an extraction with --class and --method" unless target

      source_path = if opts[:input]
                      input_artifact["spec_path"]
                    else
                      state.dig("stages", "extract", "source_path") || input_artifact["spec_path"]
                    end
      fresh, reason = fresh_extractor_evidence?(input_artifact, source_path: source_path)
      return { "status" => "evidence_stale", "stale_artifacts" => [reason] } unless fresh
      if input_artifact["framework"] != "minitest"
        verification = rspec_evidence_report(input_artifact)
        unless verification["valid"] == true
          # Omit temporary paths and expectation IDs from the CLI diagnostics.
          codes = verification.fetch("errors").map { |error| error.partition(":").first }.uniq
          return { "status" => "evidence_stale", "stale_artifacts" => ["rspec_evidence_document_invalid"],
                   "verification_errors" => codes, "normative_approved" => false }
        end
      end

      raw_expectations = expectations
      expectations = training_expectations(expectations, target)
      if dropped_passed_include_expectations?(raw_expectations, expectations, target)
        return { "status" => "missing_example", "reason" => "dropped_include_expectation",
                 "normative_approved" => false }
      end
      if opts[:holdout_ratio]
        split = RailsFormal::SpecCandidateGenerator.split_by_example_group(
          expectations, holdout_ratio: opts[:holdout_ratio]
        )
        unless split["status"] == "partitioned"
          return { "status" => "unknown", "reason" => split["reason"],
                   "invalid_row_indexes" => split["invalid_row_indexes"], "normative_approved" => false }
        end
        expectations = split.fetch("train_expectations")
        holdout_expectations = split.fetch("eval_expectations")
        holdout_partition = split.slice("salt", "train_example_ids", "eval_example_ids")
      end
      parity_rows = expectations.select { |exp| exp["parity"] }
      pinned_rows = expectations.filter_map do |exp|
        next unless exp["expected_value"].is_a?(Integer) && %w[eq eql be == assert_equal].include?(exp.dig("matcher", "name"))

        { "input" => exp.dig("operation", "args"), "output" => exp["expected_value"] }
      end
      if parity_rows.any? && pinned_rows.any?
        mapped = parity_rows.map { |exp| { "input" => exp.dig("operation", "args"), "parity" => exp["parity"] } }
        if RailsFormal::IntegerParity.pinned_conflict?(mapped, pinned_rows)
          return { "status" => "contradictory_expectations", "normative_approved" => false }
        end

        expectations -= parity_rows
      end
      prefix_rows = expectations.select { |exp| exp["prefix_affix"] }
      pinned_strings = expectations.filter_map do |exp|
        next unless exp["expected_value"].is_a?(String) && %w[eq eql be == assert_equal].include?(exp.dig("matcher", "name"))

        { "input" => exp.dig("operation", "args"), "output" => exp["expected_value"] }
      end
      if prefix_rows.any? && pinned_strings.any?
        conflict = prefix_rows.any? do |prefix|
          pinned_strings.any? do |pinned|
            pinned["input"] == prefix.dig("operation", "args") &&
              !RailsFormal::PrefixRules.accepts?(prefix["prefix_affix"], prefix["prefix_needle"], pinned["output"])
          end
        end
        return { "status" => "contradictory_expectations", "normative_approved" => false } if conflict

        expectations -= prefix_rows
      end
      substring_rows = expectations.select { |exp| exp["substring_needle"] }
      if substring_rows.any? && pinned_strings.any?
        conflict = substring_rows.any? do |substr|
          pinned_strings.any? do |pinned|
            pinned["input"] == substr.dig("operation", "args") &&
              !RailsFormal::SubstringRules.accepts?(substr["substring_needle"], pinned["output"])
          end
        end
        return { "status" => "contradictory_expectations", "normative_approved" => false } if conflict

        expectations -= substring_rows
      end
    end
    domain = opts[:domain] || state["domain"]
    if domain.nil? || domain == "auto"
      integer_constraints = expectations.any? do |exp|
        next false if exp["exclude_members"] || exp.key?("hash_keys")

        exp.dig("matcher", "operator") || (exp.dig("matcher", "polarity") == "not_to" && exp["expected_value"].is_a?(Integer))
      end
      domain = if expectations.any? && expectations.all? do |exp|
        bounds = exp["expected_value"]
        exp.dig("matcher", "name") == "be_between" &&
          exp["observed_value"].is_a?(Numeric) &&
          (!exp["observed_value"].is_a?(Float) || exp["observed_value"].finite?) &&
          bounds.is_a?(Hash)
      end && expectations.any? { |exp| exp.dig("matcher", "polarity") == "to" } &&
         expectations.any? do |exp|
           bounds = exp["expected_value"]
           [exp["observed_value"], bounds["min"], bounds["max"]].any? { |value| value.is_a?(Float) }
         end
                 "numeric_range"
               elsif integer_constraints
                 "bounds"
               elsif expectations.any? && expectations.all? { |exp| %w[odd even].include?(exp["parity"] || exp["expected_value"]) }
                 "parity"
               elsif integer_collection_should_auto_route?(expectations, target)
                 "include"
               elsif expectations.any? && expectations.all? { |exp| exp["include_members"] }
                 "include"
               elsif expectations.any? && expectations.all? { |exp| exp["prefix_affix"] }
                 "prefix"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_prefix_affix"] }
                 "exclude_prefix"
               elsif expectations.any? && expectations.all? { |exp| exp.key?("hash_keys") }
                 "hash_keys"
               elsif expectations.any? && expectations.all? { |exp| exp["substring_needle"] }
                 "substring"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_substring_needle"] }
                 "exclude_substring"
               elsif expectations.any? && expectations.all? { |exp| exp["include_odd"] }
                 "include_odd"
               elsif expectations.any? && expectations.all? { |exp| exp["include_odd_even"] }
                 "include_odd_even"
               elsif expectations.any? && expectations.all? { |exp| exp["include_positive_negative"] }
                 "include_positive_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["include_false_nil"] }
                 "include_false_nil"
               elsif expectations.any? && expectations.all? { |exp| exp["include_false_nil_literals"] }
                 "include_false_nil_literals"
               elsif expectations.any? && expectations.all? { |exp| exp["include_true_nil"] }
                 "include_true_nil"
               elsif expectations.any? && expectations.all? { |exp| exp["include_true_nil_literals"] }
                 "include_true_nil_literals"
               elsif expectations.any? && expectations.all? { |exp| exp["include_true_false"] }
                 "include_true_false"
               elsif expectations.any? && expectations.all? { |exp| exp["include_true_falsey"] }
                 "include_true_falsey"
               elsif expectations.any? && expectations.all? { |exp| exp["include_nil_truthy"] }
                 "include_nil_truthy"
               elsif expectations.any? && expectations.all? { |exp| exp["include_false_truthy"] }
                 "include_false_truthy"
               elsif expectations.any? && expectations.all? { |exp| exp["include_truthy_falsey"] }
                 "include_truthy_falsey"
               elsif expectations.any? && expectations.all? { |exp| exp["include_be_nil_truthy"] }
                 "include_be_nil_truthy"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_nil"] }
                 "include_literal_nil"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_falsey"] }
                 "include_literal_falsey"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_nil_literals"] }
                 "include_literal_nil_literals"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_false_literals"] }
                 "include_literal_false_literals"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_true_literals"] }
                 "include_literal_true_literals"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_string"].is_a?(String) }
                 "include_literal_string"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_strings"].is_a?(Array) }
                 "include_literal_strings"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_int_string"].is_a?(Hash) }
                 "include_literal_int_string"
               elsif expectations.any? && expectations.all? { |exp| RailsFormal::IncludeLiteralSymbolRules.symbol?(exp["include_literal_symbol"]) }
                 "include_literal_symbol"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_symbols"].is_a?(Array) }
                 "include_literal_symbols"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_int_symbol"].is_a?(Hash) }
                 "include_literal_int_symbol"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_str_symbol"].is_a?(Hash) }
                 "include_literal_str_symbol"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_true_string"].is_a?(Hash) }
                 "include_literal_true_string"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_false_string"].is_a?(Hash) }
                 "include_literal_false_string"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_nil_string"].is_a?(Hash) }
                 "include_literal_nil_string"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_true_symbol"].is_a?(Hash) }
                 "include_literal_true_symbol"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_false_symbol"].is_a?(Hash) }
                 "include_literal_false_symbol"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_nil_symbol"].is_a?(Hash) }
                 "include_literal_nil_symbol"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_true"] == true }
                 "include_literal_true"
               elsif expectations.any? && expectations.all? { |exp| exp["include_literal_false"] == true }
                 "include_literal_false"
               elsif expectations.any? && expectations.all? { |exp| exp["include_nil_literal"] == true }
                 "include_nil_literal"
               elsif expectations.any? && expectations.all? { |exp| exp["include_odd_zero"] }
                 "include_odd_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["include_positive_zero"] }
                 "include_positive_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["include_negative_zero"] }
                 "include_negative_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["include_positive_negative_zero"] }
                 "include_positive_negative_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["include_odd_even_zero"] }
                 "include_odd_even_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["include_odd_positive_zero"] }
                 "include_odd_positive_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["include_odd_negative_zero"] }
                 "include_odd_negative_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["include_even_positive_zero"] }
                 "include_even_positive_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["include_even_negative_zero"] }
                 "include_even_negative_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["include_odd_even_positive"] }
                 "include_odd_even_positive"
               elsif expectations.any? && expectations.all? { |exp| exp["include_odd_even_negative"] }
                 "include_odd_even_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["include_odd_positive_negative"] }
                 "include_odd_positive_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["include_even_positive_negative"] }
                 "include_even_positive_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_odd_even"] }
                 "contain_odd_even"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_odd_positive"] }
                 "contain_odd_positive"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_odd_odd"] }
                 "contain_odd_odd"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_even_even"] }
                 "contain_even_even"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_positive_negative"] }
                 "contain_positive_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_positive_positive"] }
                 "contain_positive_positive"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_negative_negative"] }
                 "contain_negative_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_zero_zero"] }
                 "contain_zero_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_positive_zero"] }
                 "contain_positive_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_negative_zero"] }
                 "contain_negative_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_odd_zero"] }
                 "contain_odd_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_even_zero"] }
                 "contain_even_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_literal_even"] }
                 "contain_literal_even"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_literal_zero"] }
                 "contain_literal_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_literal_odd"] }
                 "contain_literal_odd"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_literal_positive"] }
                 "contain_literal_positive"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_literal_negative"] }
                 "contain_literal_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_literal_nil"] }
                 "contain_literal_nil"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_nil_be_nil"] }
                 "contain_nil_be_nil"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_be_nil_be_nil"] }
                 "contain_be_nil_be_nil"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_literal_falsey"] }
                 "contain_literal_falsey"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_false_falsey"] }
                 "contain_false_falsey"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_false_nil"] }
                 "contain_false_nil"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_true_nil"] }
                 "contain_true_nil"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_true_falsey"] }
                 "contain_true_falsey"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_true_truthy"] }
                 "contain_true_truthy"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_nil_truthy"] }
                 "contain_nil_truthy"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_false_truthy"] }
                 "contain_false_truthy"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_truthy_falsey"] }
                 "contain_truthy_falsey"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_truthy_truthy"] }
                 "contain_truthy_truthy"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_be_nil_truthy"] }
                 "contain_be_nil_truthy"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_nil_falsey"] }
                 "contain_nil_falsey"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_be_nil_falsey"] }
                 "contain_be_nil_falsey"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_falsey_falsey"] }
                 "contain_falsey_falsey"
               elsif expectations.any? && expectations.all? { |exp| exp["contain_literal_truthy"] }
                 "contain_literal_truthy"
               elsif expectations.any? && expectations.all? { |exp| exp["have_attributes"] }
                 "have_attributes"
               elsif expectations.any? { |exp| %w[contain_exactly match_array].include?(exp.dig("matcher", "name")) } &&
                     expectations.all? { |exp| %w[contain_exactly match_array eq eql be == assert_equal].include?(exp.dig("matcher", "name")) &&
                       RailsFormal::CollectionRules.serializable_array?(exp["expected_value"]) }
                 "collection"
               elsif expectations.any? && expectations.all? { |exp| exp["non_nil"] }
                 "non_nil"
               elsif expectations.any? && expectations.all? { |exp| exp["truthy"] }
                 "truthy"
               elsif expectations.any? && expectations.all? { |exp| exp["empty"] }
                 "empty"
               elsif expectations.any? && expectations.all? { |exp| exp["frozen"] }
                 "frozen"
               elsif expectations.any? && expectations.all? { |exp| exp["exist"] }
                 "exist"
               elsif expectations.any? && expectations.all? { |exp| exp["instance_of"] }
                 "instance_of"
               elsif expectations.any? && expectations.all? { |exp| exp["kind_of"] }
                 "kind_of"
               elsif expectations.any? && expectations.all? { |exp| exp["cover"] }
                 "cover"
               elsif expectations.any? && expectations.all? { |exp| exp["respond_to"] }
                 "respond_to"
               elsif expectations.any? && expectations.all? { |exp| exp["be_nil"] }
                 "nil"
               elsif expectations.any? && expectations.all? { |exp| exp["be_falsey"] }
                 "falsey"
               elsif expectations.any? && expectations.all? { |exp| exp["include_even"] }
                 "include_even"
               elsif expectations.any? && expectations.all? { |exp| exp["include_positive"] }
                 "include_positive"
               elsif expectations.any? && expectations.all? { |exp| exp["include_negative"] }
                 "include_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["include_zero"] }
                 "include_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["all_odd"] }
                 "all_odd"
               elsif expectations.any? && expectations.all? { |exp| exp["all_even"] }
                 "all_even"
               elsif expectations.any? && expectations.all? { |exp| exp["all_positive"] }
                 "all_positive"
               elsif expectations.any? && expectations.all? { |exp| exp["all_negative"] }
                 "all_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["all_zero"] }
                 "all_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_negative"] }
                 "exclude_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_positive"] }
                 "exclude_positive"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_even"] }
                 "exclude_even"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_zero"] }
                 "exclude_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_odd"] }
                 "exclude_odd"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_odd_even"] }
                 "exclude_odd_even"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_positive_negative"] }
                 "exclude_positive_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_even_zero"] }
                 "exclude_even_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_odd_zero"] }
                 "exclude_odd_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_positive_zero"] }
                 "exclude_positive_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_negative_zero"] }
                 "exclude_negative_zero"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_odd_positive"] }
                 "exclude_odd_positive"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_odd_negative"] }
                 "exclude_odd_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_even_positive"] }
                 "exclude_even_positive"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_even_negative"] }
                 "exclude_even_negative"
               elsif expectations.any? && expectations.all? { |exp| exp["exclude_members"] }
                 "exclude"
               elsif target && target["class"] == "DiscountPricing"
                 "discount"
      elsif expectations.any? && expectations.all? { |exp| [true, false].include?(exp["expected_value"]) }
        integer_boolean_rule = expectations.all? do |e|
          e.dig("operation", "args")&.then { |args| args.size == 1 && args.first.is_a?(Integer) }
        end
        typed_boolean_rule = expectations.all? do |e|
          args = e.dig("operation", "args")
          args.is_a?(Array) && args.any? && args.all? { |value| RailsFormal::PredicateRules.type(value) }
        end
        integer_boolean_rule ? "amount" : (typed_boolean_rule ? "predicate" : "lookup")
               elsif expectations.any? && expectations.all? { |exp|
                 RailsFormal::LookupRules.serializable?(exp["expected_value"]) &&
                   Array(exp.dig("operation", "args")).all? { |value| RailsFormal::LookupRules.serializable?(value) }
               } && expectations.any? { |exp| !exp["expected_value"].is_a?(Integer) }
                 "lookup"
               else
                 "polynomial"
               end
    end
    if %w[lookup polynomial amount predicate].include?(domain) && expectations.any? do |exp|
         %w[include assert_includes].include?(exp.dig("matcher", "name")) && exp.dig("matcher", "polarity") == "to"
       end
      return { "status" => "missing_example", "reason" => "uncombined_include_expectations",
               "normative_approved" => false }
    end

    if holdout_expectations && !%w[amount numeric_range predicate affine polynomial cubic affine_bounds bounds non_nil truthy falsey empty instance_of kind_of respond_to exist frozen prefix exclude_prefix substring exclude_substring include].include?(domain)
      return { "status" => "unsupported_input", "reason" => "holdout_evaluation_not_supported_for_domain",
               "domain" => domain, "evaluation_example_count" => holdout_expectations.length }
    end

    coverage = {}
    if domain == "predicate"
      symbols, remaining = expectations.partition do |exp|
        Array(exp.dig("operation", "args")).any? { |arg| arg.is_a?(Hash) && arg["type"] == "symbol" }
      end
      if symbols.any? && remaining.any?
        coverage["excluded_symbol_evidence_ids"] = symbols.map { |exp| exp.fetch("expectation_id") }
        expectations = remaining
      end
    end
    if !CONSTRAINT_DOMAINS.include?(domain) && expectations.any? { |exp| exp.dig("matcher", "operator") }
      return { "status" => "unsupported_input", "reason" => "integer comparisons require --domain bounds" }
    end
    artifact =
      if domain == "numeric_range"
        RailsFormal::SpecCandidateGenerator.synthesize_candidates(
          expectations: expectations, target: target, holdout_expectations: holdout_expectations
        ).merge("domain" => "numeric_range", "target" => target, "normative_approved" => false)
      elsif RULE_FAMILIES.key?(domain)
        parity_expectations = domain == "bounds" ? expectations.select { |exp| exp["parity"] } : []
        mapped_expectations = domain == "bounds" ? expectations.reject { |exp| exp["parity"] } : expectations
        rows = mapped_expectations.map do |exp|
          events = Array(exp["runtime_evidence"])
          expected = exp["expected_value"]
          polarity = exp.dig("matcher", "polarity")
          if domain == "parity"
            observed = events.map { |event| event["observed_value"] }.uniq
            parity = exp["parity"] || exp["expected_value"]
            valid = observed.size == 1 && RailsFormal::IntegerParity.accepts?(parity, observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? parity : nil,
                   "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include"
            observed = events.map { |event| event["observed_value"] }.uniq
            members = exp["include_members"]
            valid = observed.size == 1 && RailsFormal::IncludeRules.accepts?(members, observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "members" => members, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "prefix"
            observed = events.map { |event| event["observed_value"] }.uniq
            affix = exp["prefix_affix"]
            needle = exp["prefix_needle"]
            valid = observed.size == 1 && RailsFormal::PrefixRules.accepts?(affix, needle, observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "affix" => affix, "needle" => needle, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_prefix"
            observed = events.map { |event| event["observed_value"] }.uniq
            affix = exp["exclude_prefix_affix"]
            needle = exp["exclude_prefix_needle"]
            valid = observed.size == 1 && RailsFormal::ExcludePrefixRules.accepts?(affix, needle, observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "affix" => affix, "needle" => needle, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "substring"
            observed = events.map { |event| event["observed_value"] }.uniq
            needle = exp["substring_needle"]
            valid = observed.size == 1 && RailsFormal::SubstringRules.accepts?(needle, observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "needle" => needle, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_substring"
            observed = events.map { |event| event["observed_value"] }.uniq
            needle = exp["exclude_substring_needle"]
            valid = observed.size == 1 && RailsFormal::ExcludeSubstringRules.accepts?(needle, observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "needle" => needle, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude"
            observed = events.map { |event| event["observed_value"] }.uniq
            excluded = exp["exclude_members"]
            valid = observed.size == 1 && RailsFormal::ExcludeRules.accepts?(excluded, observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "excluded" => excluded, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_odd"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeOddRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "odd", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_odd_even"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeOddEvenRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "odd_even", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_positive_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludePositiveNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "positive_negative" : nil,
                   "parity" => "positive_negative", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_false_nil"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeFalseNilRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "false_nil" : nil,
                   "parity" => "false_nil", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_false_nil_literals"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeFalseNilLiteralsRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "false_nil_literals" : nil,
                   "parity" => "false_nil_literals", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_true_nil"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeTrueNilRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "true_nil" : nil,
                   "parity" => "true_nil", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_true_nil_literals"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeTrueNilLiteralsRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "true_nil_literals" : nil,
                   "parity" => "true_nil_literals", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_true_false"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeTrueFalseRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "true_false" : nil,
                   "parity" => "true_false", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_true_falsey"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeTrueFalseyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "true_falsey" : nil,
                   "parity" => "true_falsey", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_nil_truthy"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeNilTruthyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "include_nil_truthy" : nil,
                   "parity" => "include_nil_truthy", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_false_truthy"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeFalseTruthyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "include_false_truthy" : nil,
                   "parity" => "include_false_truthy", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_truthy_falsey"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeTruthyFalseyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "include_truthy_falsey" : nil,
                   "parity" => "include_truthy_falsey", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_be_nil_truthy"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeBeNilTruthyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "include_be_nil_truthy" : nil,
                   "parity" => "include_be_nil_truthy", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_nil"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::IncludeLiteralNilRules.literal_of(exp["expected_members"])
            valid = observed.size == 1 && RailsFormal::IncludeLiteralNilRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "include_literal_nil" : nil,
                   "parity" => "include_literal_nil", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_falsey"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::IncludeLiteralFalseyRules.literal_of(exp["expected_members"])
            valid = observed.size == 1 && RailsFormal::IncludeLiteralFalseyRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "include_literal_falsey" : nil,
                   "parity" => "include_literal_falsey", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_nil_literals"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::IncludeLiteralNilLiteralsRules.literal_of(exp["expected_members"])
            valid = observed.size == 1 && RailsFormal::IncludeLiteralNilLiteralsRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "include_literal_nil_literals" : nil,
                   "parity" => "include_literal_nil_literals", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_false_literals"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::IncludeLiteralFalseLiteralsRules.literal_of(exp["expected_members"])
            valid = observed.size == 1 && RailsFormal::IncludeLiteralFalseLiteralsRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "include_literal_false_literals" : nil,
                   "parity" => "include_literal_false_literals", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_true_literals"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::IncludeLiteralTrueLiteralsRules.literal_of(exp["expected_members"])
            valid = observed.size == 1 && RailsFormal::IncludeLiteralTrueLiteralsRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "include_literal_true_literals" : nil,
                   "parity" => "include_literal_true_literals", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_string"
            observed = events.map { |event| event["observed_value"] }.uniq
            needle = exp["include_literal_string"]
            valid = observed.size == 1 && RailsFormal::IncludeLiteralStringRules.accepts?(observed.first, needle)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? needle : nil,
                   "needle" => needle, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_strings"
            observed = events.map { |event| event["observed_value"] }.uniq
            needles = exp["include_literal_strings"]
            valid = observed.size == 1 && RailsFormal::IncludeLiteralStringsRules.accepts?(observed.first, needles)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? needles : nil,
                   "needles" => needles, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_int_string"
            observed = events.map { |event| event["observed_value"] }.uniq
            mixed = exp["include_literal_int_string"]
            valid = mixed.is_a?(Hash) && observed.size == 1 &&
                    RailsFormal::IncludeLiteralIntStringRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
            next { "input" => exp.dig("operation", "args"),
                   "output" => valid ? [mixed["literal"], mixed["needle"]] : nil,
                   "literal" => mixed["literal"], "needle" => mixed["needle"],
                   "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_symbol"
            observed = events.map { |event| event["observed_value"] }.uniq
            needle = exp["include_literal_symbol"]
            valid = observed.size == 1 && RailsFormal::IncludeLiteralSymbolRules.accepts?(observed.first, needle)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? needle : nil,
                   "needle" => needle, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_symbols"
            observed = events.map { |event| event["observed_value"] }.uniq
            needles = exp["include_literal_symbols"]
            valid = observed.size == 1 && RailsFormal::IncludeLiteralSymbolsRules.accepts?(observed.first, needles)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? needles : nil,
                   "needles" => needles, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_int_symbol"
            observed = events.map { |event| event["observed_value"] }.uniq
            mixed = exp["include_literal_int_symbol"]
            valid = mixed.is_a?(Hash) && observed.size == 1 &&
                    RailsFormal::IncludeLiteralIntSymbolRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
            next { "input" => exp.dig("operation", "args"),
                   "output" => valid ? [mixed["literal"], mixed["needle"]] : nil,
                   "literal" => mixed["literal"], "needle" => mixed["needle"],
                   "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_str_symbol"
            observed = events.map { |event| event["observed_value"] }.uniq
            mixed = exp["include_literal_str_symbol"]
            valid = mixed.is_a?(Hash) && observed.size == 1 &&
                    RailsFormal::IncludeLiteralStrSymbolRules.accepts?(observed.first, mixed["literal"], mixed["needle"])
            next { "input" => exp.dig("operation", "args"),
                   "output" => valid ? [mixed["literal"], mixed["needle"]] : nil,
                   "literal" => mixed["literal"], "needle" => mixed["needle"],
                   "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_true_string"
            observed = events.map { |event| event["observed_value"] }.uniq
            mixed = exp["include_literal_true_string"]
            valid = mixed.is_a?(Hash) && mixed["literal"] == true && observed.size == 1 &&
                    RailsFormal::IncludeLiteralTrueStringRules.accepts?(observed.first, true, mixed["needle"])
            next { "input" => exp.dig("operation", "args"),
                   "output" => valid ? [true, mixed["needle"]] : nil,
                   "literal" => true, "needle" => mixed["needle"],
                   "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_false_string"
            observed = events.map { |event| event["observed_value"] }.uniq
            mixed = exp["include_literal_false_string"]
            valid = mixed.is_a?(Hash) && mixed["literal"] == false && observed.size == 1 &&
                    RailsFormal::IncludeLiteralFalseStringRules.accepts?(observed.first, false, mixed["needle"])
            next { "input" => exp.dig("operation", "args"),
                   "output" => valid ? [false, mixed["needle"]] : nil,
                   "literal" => false, "needle" => mixed["needle"],
                   "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_nil_string"
            observed = events.map { |event| event["observed_value"] }.uniq
            mixed = exp["include_literal_nil_string"]
            valid = mixed.is_a?(Hash) && mixed["literal"].nil? && observed.size == 1 &&
                    RailsFormal::IncludeLiteralNilStringRules.accepts?(observed.first, nil, mixed["needle"])
            next { "input" => exp.dig("operation", "args"),
                   "output" => valid ? [nil, mixed["needle"]] : nil,
                   "literal" => nil, "needle" => mixed["needle"],
                   "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_true_symbol"
            observed = events.map { |event| event["observed_value"] }.uniq
            mixed = exp["include_literal_true_symbol"]
            valid = mixed.is_a?(Hash) && mixed["literal"] == true && observed.size == 1 &&
                    RailsFormal::IncludeLiteralTrueSymbolRules.accepts?(observed.first, true, mixed["needle"])
            next { "input" => exp.dig("operation", "args"),
                   "output" => valid ? [true, mixed["needle"]] : nil,
                   "literal" => true, "needle" => mixed["needle"],
                   "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_false_symbol"
            observed = events.map { |event| event["observed_value"] }.uniq
            mixed = exp["include_literal_false_symbol"]
            valid = mixed.is_a?(Hash) && mixed["literal"] == false && observed.size == 1 &&
                    RailsFormal::IncludeLiteralFalseSymbolRules.accepts?(observed.first, false, mixed["needle"])
            next { "input" => exp.dig("operation", "args"),
                   "output" => valid ? [false, mixed["needle"]] : nil,
                   "literal" => false, "needle" => mixed["needle"],
                   "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_nil_symbol"
            observed = events.map { |event| event["observed_value"] }.uniq
            mixed = exp["include_literal_nil_symbol"]
            valid = mixed.is_a?(Hash) && mixed["literal"].nil? && observed.size == 1 &&
                    RailsFormal::IncludeLiteralNilSymbolRules.accepts?(observed.first, nil, mixed["needle"])
            next { "input" => exp.dig("operation", "args"),
                   "output" => valid ? [nil, mixed["needle"]] : nil,
                   "literal" => nil, "needle" => mixed["needle"],
                   "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_true"
            observed = events.map { |event| event["observed_value"] }.uniq
            needle = exp["include_literal_true"]
            valid = observed.size == 1 && RailsFormal::IncludeLiteralTrueRules.accepts?(observed.first, needle)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? true : nil,
                   "needle" => true, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_literal_false"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = exp["include_literal_false"] == true && observed.size == 1 &&
                    RailsFormal::IncludeLiteralFalseRules.accepts?(observed.first, false)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? false : nil,
                   "needle" => false, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_nil_literal"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = exp["include_nil_literal"] == true && observed.size == 1 &&
                    RailsFormal::IncludeNilLiteralRules.accepts?(observed.first, nil)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "include_nil_literal" : nil,
                   "needle" => nil, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_odd_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeOddZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "odd_zero" : nil,
                   "parity" => "odd_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_positive_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludePositiveZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "positive_zero" : nil,
                   "parity" => "positive_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_negative_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeNegativeZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "negative_zero" : nil,
                   "parity" => "negative_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_positive_negative_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludePositiveNegativeZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "positive_negative_zero" : nil,
                   "parity" => "positive_negative_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_odd_even_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeOddEvenZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "odd_even_zero" : nil,
                   "parity" => "odd_even_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_odd_positive_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeOddPositiveZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "odd_positive_zero" : nil,
                   "parity" => "odd_positive_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_odd_negative_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeOddNegativeZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "odd_negative_zero" : nil,
                   "parity" => "odd_negative_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_even_positive_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeEvenPositiveZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "even_positive_zero" : nil,
                   "parity" => "even_positive_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_even_negative_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeEvenNegativeZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "even_negative_zero" : nil,
                   "parity" => "even_negative_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_odd_even_positive"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeOddEvenPositiveRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "odd_even_positive" : nil,
                   "parity" => "odd_even_positive", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_odd_even_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeOddEvenNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "odd_even_negative" : nil,
                   "parity" => "odd_even_negative", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_odd_positive_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeOddPositiveNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "odd_positive_negative" : nil,
                   "parity" => "odd_positive_negative", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_even_positive_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeEvenPositiveNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "even_positive_negative" : nil,
                   "parity" => "even_positive_negative", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_odd_even"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainOddEvenRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_odd_even", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_odd_positive"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainOddPositiveRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_odd_positive", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_odd_odd"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainOddOddRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_odd_odd", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_even_even"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainEvenEvenRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_even_even", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_positive_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainPositiveNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_positive_negative", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_positive_positive"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainPositivePositiveRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_positive_positive", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_negative_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainNegativeNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_negative_negative", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_zero_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainZeroZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_zero_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_positive_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainPositiveZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_positive_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_negative_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainNegativeZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_negative_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_odd_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainOddZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_odd_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_even_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainEvenZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_even_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_literal_even"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::ContainLiteralEvenRules.literal_of(exp["expected_value"])
            valid = observed.size == 1 && RailsFormal::ContainLiteralEvenRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_literal_even", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_literal_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::ContainLiteralZeroRules.literal_of(exp["expected_value"])
            valid = observed.size == 1 && RailsFormal::ContainLiteralZeroRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_literal_zero", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_literal_odd"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::ContainLiteralOddRules.literal_of(exp["expected_value"])
            valid = observed.size == 1 && RailsFormal::ContainLiteralOddRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_literal_odd", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_literal_positive"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::ContainLiteralPositiveRules.literal_of(exp["expected_value"])
            valid = observed.size == 1 && RailsFormal::ContainLiteralPositiveRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_literal_positive", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_literal_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::ContainLiteralNegativeRules.literal_of(exp["expected_value"])
            valid = observed.size == 1 && RailsFormal::ContainLiteralNegativeRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_literal_negative", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_literal_nil"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::ContainLiteralNilRules.literal_of(exp["expected_value"])
            valid = observed.size == 1 && RailsFormal::ContainLiteralNilRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_literal_nil", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_nil_be_nil"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainNilBeNilRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_nil_be_nil", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_be_nil_be_nil"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainBeNilBeNilRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_be_nil_be_nil", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_literal_falsey"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::ContainLiteralFalseyRules.literal_of(exp["expected_value"])
            valid = observed.size == 1 && RailsFormal::ContainLiteralFalseyRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_literal_falsey", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_false_falsey"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainFalseFalseyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_false_falsey", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_false_nil"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainFalseNilRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_false_nil", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_true_nil"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainTrueNilRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_true_nil", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_true_falsey"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainTrueFalseyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_true_falsey", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_true_truthy"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainTrueTruthyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_true_truthy", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_nil_truthy"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainNilTruthyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_nil_truthy", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_false_truthy"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainFalseTruthyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_false_truthy", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_truthy_falsey"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainTruthyFalseyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_truthy_falsey", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_truthy_truthy"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainTruthyTruthyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_truthy_truthy", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_be_nil_truthy"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainBeNilTruthyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_be_nil_truthy", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_nil_falsey"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainNilFalseyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_nil_falsey", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_be_nil_falsey"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainBeNilFalseyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_be_nil_falsey", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_falsey_falsey"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ContainFalseyFalseyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_falsey_falsey", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "contain_literal_truthy"
            observed = events.map { |event| event["observed_value"] }.uniq
            literal = exp["contain_literal"] || RailsFormal::ContainLiteralTruthyRules.literal_of(exp["expected_value"])
            valid = observed.size == 1 && RailsFormal::ContainLiteralTruthyRules.accepts?(observed.first, literal)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "contain_literal_truthy", "literal" => literal, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "nil"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::NilRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "be_nil" : nil,
                   "parity" => "be_nil", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "have_attributes"
            attributes = exp["attributes"] || RailsFormal::HaveAttributesRules.attributes_from(exp["expected_value"])
            observed_attributes = exp["observed_attributes"] || Array(exp["runtime_evidence"]).filter_map { |event| event["observed_attributes"] }.first
            valid = RailsFormal::HaveAttributesRules.accepts?(attributes, observed_attributes)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? attributes : nil,
                   "parity" => "have_attributes", "attributes" => attributes,
                   "observed" => observed_attributes, "observed_attributes" => observed_attributes,
                   "polarity" => "to", "evidence_id" => exp["expectation_id"] }
          end
          if domain == "non_nil"
            observed = events.map { |event| event["observed_value"] }
            valid = !observed.empty? && observed.all? { |value| RailsFormal::NonNilRules.accepts?(value) }
            next { "input" => exp.dig("operation", "args"), "output" => valid,
                   "parity" => "non_nil", "observed" => observed.first, "observed_values" => observed,
                   "polarity" => "not_to", "evidence_id" => exp["expectation_id"] }
          end
          if domain == "truthy"
            observed = events.map { |event| event["observed_value"] }
            valid = !observed.empty? && observed.all? { |value| RailsFormal::TruthyRules.accepts?(value) }
            next { "input" => exp.dig("operation", "args"), "output" => valid,
                   "parity" => "truthy", "observed" => observed.first, "observed_values" => observed,
                   "polarity" => exp.dig("matcher", "polarity"), "evidence_id" => exp["expectation_id"] }
          end
          if domain == "empty"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::EmptyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "empty" : nil,
                   "parity" => "empty", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "frozen"
            frozen = events.map { |event| frozen_event_flag(event) }.uniq
            valid = frozen == [true]
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "frozen" : nil,
                   "parity" => "frozen", "observed" => events.first["observed_value"],
                   "observed_frozen" => valid, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exist"
            exist = events.map { |event| event["observed_exist"] }.uniq
            valid = exist == [true]
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "exist" : nil,
                   "parity" => "exist", "observed" => events.first["observed_value"],
                   "observed_exist" => valid, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "instance_of"
            classes = events.map { |event| event["observed_class"] }.uniq
            class_name = exp["instance_of"]
            valid = classes == [class_name]
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "instance_of" : nil,
                   "class_name" => class_name, "observed_class" => classes.first,
                   "observed_ancestors" => events.first["observed_ancestors"],
                   "observed" => events.first["observed_value"], "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "kind_of"
            classes = events.map { |event| event["observed_class"] }.uniq
            ancestors = events.map { |event| Array(event["observed_ancestors"]) }
            class_name = exp["kind_of"]
            valid = classes.size == 1 && ancestors.all? { |names| names.include?(class_name) }
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "kind_of" : nil,
                   "class_name" => class_name, "observed_class" => classes.first,
                   "observed_ancestors" => ancestors.first,
                   "observed" => events.first["observed_value"], "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "respond_to"
            observed = events.map { |event| event["observed_value"] }.uniq
            respond_method = exp["respond_to"]
            valid = observed.size == 1 && RailsFormal::RespondToRules.accepts?(observed.first, respond_method)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? respond_method : nil,
                   "method" => respond_method, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "cover"
            observed = events.map { |event| event["observed_value"] }.uniq
            covered = exp["cover"]
            valid = observed.size == 1 && RailsFormal::CoverRules.accepts?(observed.first, covered)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? covered : nil,
                   "covered" => covered, "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "falsey"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::FalseyRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "be_falsey" : nil,
                   "parity" => "be_falsey", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_even"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeEvenRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "even", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_positive"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludePositiveRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "positive", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "negative", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "include_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::IncludeZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "all_odd"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::AllOddRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "all_odd", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "all_even"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::AllEvenRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "all_even", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "all_positive"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::AllPositiveRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "all_positive", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "all_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::AllNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "all_negative", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "all_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::AllZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "all_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "no_negative", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_positive"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludePositiveRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "no_positive", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_even"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeEvenRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "no_even", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "no_zero", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_odd"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeOddRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "parity" => "no_odd", "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_odd_even"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeOddEvenRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "no_odd_even" : nil,
                   "parity" => "no_odd_even", "observed" => observed.first, "polarity" => "not_to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_positive_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludePositiveNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "no_positive_negative" : nil,
                   "parity" => "no_positive_negative", "observed" => observed.first, "polarity" => "not_to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_even_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeEvenZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "no_even_zero" : nil,
                   "parity" => "no_even_zero", "observed" => observed.first, "polarity" => "not_to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_odd_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeOddZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "no_odd_zero" : nil,
                   "parity" => "no_odd_zero", "observed" => observed.first, "polarity" => "not_to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_positive_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludePositiveZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "no_positive_zero" : nil,
                   "parity" => "no_positive_zero", "observed" => observed.first, "polarity" => "not_to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_negative_zero"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeNegativeZeroRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "no_negative_zero" : nil,
                   "parity" => "no_negative_zero", "observed" => observed.first, "polarity" => "not_to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_odd_positive"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeOddPositiveRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "no_odd_positive" : nil,
                   "parity" => "no_odd_positive", "observed" => observed.first, "polarity" => "not_to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_odd_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeOddNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "no_odd_negative" : nil,
                   "parity" => "no_odd_negative", "observed" => observed.first, "polarity" => "not_to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_even_positive"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeEvenPositiveRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "no_even_positive" : nil,
                   "parity" => "no_even_positive", "observed" => observed.first, "polarity" => "not_to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "exclude_even_negative"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = observed.size == 1 && RailsFormal::ExcludeEvenNegativeRules.accepts?(observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? "no_even_negative" : nil,
                   "parity" => "no_even_negative", "observed" => observed.first, "polarity" => "not_to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if domain == "hash_keys"
            observed = events.map { |event| event["observed_value"] }.uniq
            keys = exp["hash_keys"]
            pairs = exp["hash_pairs"]
            values = exp["hash_values"]
            excluded_keys = exp["hash_excluded_keys"]
            excluded_pairs = exp["hash_excluded_pairs"]
            excluded_values = exp["hash_excluded_values"]
            row = { "keys" => keys, "pairs" => pairs, "values" => values, "excluded_keys" => excluded_keys,
                    "excluded_pairs" => excluded_pairs, "excluded_values" => excluded_values }
            valid = observed.size == 1 && RailsFormal::HashKeyRules.accepts_row?(row, observed.first)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                   "keys" => keys, "pairs" => pairs, "values" => values,
                   "excluded_keys" => excluded_keys, "excluded_pairs" => excluded_pairs, "excluded_values" => excluded_values,
                   "observed" => observed.first, "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          if CONSTRAINT_DOMAINS.include?(domain)
            op = exp.dig("matcher", "operator") || "=="
            op = RailsFormal::IntegerBounds::NEGATED[op] if polarity == "not_to"
            observed = events.map { |event| event["observed_value"] }.uniq
            valid = op && observed.size == 1 && observed.first.is_a?(Integer) && expected.is_a?(Integer) &&
              RailsFormal::IntegerBounds::LEAN.key?(op) && observed.first.public_send(op, expected)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? expected : nil,
                   "operator" => op, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }
          end
          if domain == "predicate" && polarity == "not_to" && [true, false].include?(expected)
            expected = !expected
            polarity = "to"
          end
          if domain == "collection"
            observed = events.map { |event| event["observed_value"] }.uniq
            members = %w[contain_exactly match_array].include?(exp.dig("matcher", "name")) ? expected : observed.first
            valid = observed.size == 1 && RailsFormal::CollectionRules.serializable_array?(observed.first) &&
                    RailsFormal::CollectionRules.serializable_array?(members)
            return_row = { "input" => exp.dig("operation", "args"), "output" => valid ? observed.first : nil,
                           "members" => valid ? members : nil,
                           "constraint" => %w[contain_exactly match_array].include?(exp.dig("matcher", "name")) ? "contain_exactly" : "eq",
                           "polarity" => "to", "evidence_id" => exp["expectation_id"] }
            next return_row
          end
          if domain == "have_attributes"
            attributes = exp["attributes"] || RailsFormal::HaveAttributesRules.attributes_from(exp["expected_value"])
            observed_attributes = exp["observed_attributes"] || events.filter_map { |event| event["observed_attributes"] }.first
            valid = RailsFormal::HaveAttributesRules.accepts?(attributes, observed_attributes)
            next { "input" => exp.dig("operation", "args"), "output" => valid ? attributes : nil,
                   "attributes" => attributes, "observed_attributes" => observed_attributes,
                   "observed" => observed_attributes, "parity" => "have_attributes", "polarity" => "to",
                   "evidence_id" => exp["expectation_id"] }
          end
          consistent = events.any? && events.all? do |event|
            event["target_serializable"] && event["observed_value"].eql?(expected)
          end
          { "input" => exp.dig("operation", "args"), "output" => consistent ? expected : nil,
            "polarity" => polarity, "evidence_id" => exp["expectation_id"] }
        end
        if opts[:training_examples]
          examples = parse_json_arg(opts[:training_examples], "--training-examples")
          raise ArgumentError, "expected an array of examples" unless examples.is_a?(Array)
          examples.each_with_index { |row, i| rows << training_row(row, "training_example[#{i}]") }
        end
        if opts[:extra_example]
          if !opts[:training_examples] && !opts[:input] && state.dig("stages", "generalize") && state["domain"] == domain
            prior = inferred_artifact(state)
            raise ArgumentError, "regenerate the candidate set before adding examples" unless prior
            raise ArgumentError, "target differs from saved workflow" unless prior["target"] == target

            rows = prior.fetch("training_examples_checked").dup
          end
          id = "extra_example[#{rows.size}]"
          rows << training_row(parse_json_arg(opts[:extra_example], "--extra-example"), id)
        end
        if !CONSTRAINT_DOMAINS.include?(domain) && rows.any? { |row| row.key?("operator") }
          return { "status" => "unsupported_input", "reason" => "comparison examples require --domain bounds" }
        end
        candidate_set = if prefer_integer_collection_return?(expectations, rows, domain, target)
                          RailsFormal::SpecCandidateGenerator.synthesize_candidates(
                            expectations: expectations, target: target
                          ).merge("domain" => domain, "target" => target)
                        else
                          RULE_FAMILIES.fetch(domain).synthesize(rows, domain, target)
                        end
        if domain == "bounds" && parity_expectations.any?
          parity_rows = parity_expectations.map do |exp|
            { "input" => exp.dig("operation", "args"), "parity" => exp["parity"],
              "output" => exp["parity"], "observed" => Array(exp["runtime_evidence"]).map { |event| event["observed_value"] }.uniq.first,
              "evidence_id" => exp["expectation_id"] }
          end
          candidate_set = RailsFormal::IntegerBounds.refine_with_parity(candidate_set, parity_rows)
        end
        if candidate_set["candidate_family"] == "integer_collection_return" && holdout_expectations
          candidate_set = apply_holdout_with_partition(
            candidate_set, expectations: holdout_expectations, target: target, partition: holdout_partition,
            candidate_family: "integer_collection_return"
          )
        elsif domain == "predicate" && holdout_expectations
          candidate_set = apply_holdout_with_partition(
            candidate_set, expectations: holdout_expectations, target: target, partition: holdout_partition,
            candidate_family: "predicate"
          )
        elsif %w[affine polynomial cubic].include?(domain) && holdout_expectations
          candidate_set = apply_holdout_with_partition(
            candidate_set, expectations: holdout_expectations, target: target, partition: holdout_partition,
            candidate_family: "integer_polynomial"
          )
        elsif domain == "affine_bounds" && holdout_expectations
          candidate_set = apply_holdout_with_partition(
            candidate_set, expectations: holdout_expectations, target: target, partition: holdout_partition,
            candidate_family: "affine_bounds"
          )
        elsif domain == "bounds" && holdout_expectations
          candidate_set = apply_holdout_with_partition(
            candidate_set, expectations: holdout_expectations, target: target, partition: holdout_partition,
            candidate_family: "integer_bounds"
          )
        elsif %w[non_nil truthy falsey empty respond_to exist frozen].include?(domain) && holdout_expectations
          candidate_set = apply_holdout_with_partition(
            candidate_set, expectations: holdout_expectations, target: target, partition: holdout_partition,
            candidate_family: "return_predicate"
          )
        elsif %w[instance_of kind_of].include?(domain) && holdout_expectations
          candidate_set = apply_holdout_with_partition(
            candidate_set, expectations: holdout_expectations, target: target, partition: holdout_partition,
            candidate_family: "class_predicate"
          )
        elsif %w[prefix exclude_prefix substring exclude_substring].include?(domain) && holdout_expectations
          candidate_set = apply_holdout_with_partition(
            candidate_set, expectations: holdout_expectations, target: target, partition: holdout_partition,
            candidate_family: domain
          )
        end
        return candidate_set.merge("state_updated" => false) if prior && candidate_set["status"] == "unsupported_input"

        candidate_set
      elsif domain == "discount"
        target ||= { "class" => "DiscountPricing", "method" => "discounted_price" }
        synth_discount_artifact(opts, state, expectations, target)
      else
        target ||= { "class" => "NeutralAmountApprovalRule", "method" => "approvable?" }
        RailsFormal::SpecCandidateGenerator.synthesize_candidates(
          expectations: expectations,
          target: target,
          holdout_expectations: holdout_expectations
        ).merge("domain" => "amount", "target" => target)
      end

    if holdout_partition
      artifact["holdout_partition"] = holdout_partition
      artifact["holdout_ratio"] = opts[:holdout_ratio]
    end
    state["domain"] = domain
    state["target"] = target
    %w[subsumption distinguish correspond view ask diff reverify].each { |stage| state["stages"].delete(stage) }
    state["active_candidate_ids"] = Array(artifact["candidates"]).map { |c| c["candidate_id"] || c["id"] }.compact
    state["narrowing"] = nil
    record_stage(state, "generalize", artifact, coverage)
    artifact.merge(coverage)
  end

  def synth_discount_artifact(opts, state, expectations, target)
    examples =
      if opts.key?(:training_examples)
        parsed = parse_json_arg(opts[:training_examples], "--training-examples")
        raise ArgumentError, "--training-examples must be a JSON array" unless parsed.is_a?(Array)

        parsed.each_with_index.map { |raw, i| normalize_discount_example(raw, source: "training_example[#{i}]") }
      else
        discount_examples_from_expectations(expectations)
      end

    if opts[:extra_example]
      extra = parse_json_arg(opts[:extra_example], "--extra-example")
      examples << normalize_discount_example(extra, source: "extra_example")
    end

    if examples.empty?
      return {
        "schema_version" => 1,
        "kind" => "rails_formal_spec_candidate_set",
        "domain" => "discount",
        "status" => "missing_example",
        "reason" => "no training example is available; discount candidates cannot be claimed to include a missing example",
        "candidates" => [],
        "rejected_candidates" => [],
        "surviving_candidate_ids" => [],
        "training_examples_checked" => [],
        "provenance" => {
          "source_kind" => "deterministic_synthesis",
          "model" => "deterministic-discount-candidate-generator-v1",
          "cost_usd" => 0.0
        }
      }
    end

    accepted = []
    rejected = []
    evidence_ids = examples.flat_map { |e| Array(e["evidence_ids"]) }.uniq
    DISCOUNT_CANDIDATE_SPECS.each do |spec|
      eval_fn = discount_candidate_eval(spec["id"])
      coverage = []
      mismatches = []
      examples.each do |example|
        input = { "price" => example["price"], "rate" => example["rate"] }
        observed = eval_fn.call(input)
        row = {
          "input" => input,
          "expected" => example["output"],
          "observed" => observed,
          "matches" => observed == example["output"]
        }
        coverage << row
        unless row["matches"]
          mismatches << "missing_training_example_coverage:price=#{example['price']},rate=#{example['rate']} expected=#{example['output']} observed=#{observed}"
        end
      end

      if mismatches.empty?
        accepted << {
          "candidate_id" => spec["id"],
          "id" => spec["id"],
          "source_kind" => "deterministic_synthesis",
          "domain" => "discount",
          "operation" => "#{target['class']}.#{target['method']}",
          "types" => {
            "price" => "integer>=0 JPY",
            "rate" => "integer 0..100 percent",
            "return" => "integer JPY"
          },
          "precondition" => "price.is_a?(Integer) && price >= 0 && rate.is_a?(Integer) && rate >= 0 && rate <= 100",
          "postcondition_expr" => spec["postcondition_expr"],
          "formula" => spec["formula"],
          "rounding_stage" => spec["rounding_stage"],
          "label_ja" => spec["label_ja"],
          "evidence_ids" => evidence_ids,
          "includes_training_examples" => true,
          "training_example_coverage" => coverage,
          "exceptions" => ["ArgumentError on out-of-domain inputs in fixture implementation"],
          "invariants" => ["pure deterministic integer function"],
          "observed_target" => "discounted_price",
          "assumptions" => ["price is non-negative Integer JPY", "rate is Integer percent in 0..100"],
          "underspecified_regions" => ["inputs where floor after discount differs from floor discount amount"],
          "falsifiable_prediction" => {
            "input" => { "price" => 1, "rate" => 1 },
            "predicted_output" => eval_fn.call({ "price" => 1, "rate" => 1 })
          },
          "normative_approved" => false
        }
      else
        rejected << {
          "candidate_id" => spec["id"],
          "id" => spec["id"],
          "accepted" => false,
          "rejection_reasons" => mismatches,
          "training_example_coverage" => coverage
        }
      end
    end

    {
      "schema_version" => 1,
      "kind" => "rails_formal_spec_candidate_set",
      "domain" => "discount",
      "status" => accepted.empty? ? "no_candidates_found" : "candidates_generated",
      "target" => target,
      "candidates" => accepted,
      "rejected_candidates" => rejected,
      "surviving_candidate_ids" => accepted.map { |c| c["id"] },
      "training_examples_checked" => examples,
      "both_discount_candidates_survive" => accepted.map { |c| c["id"] }.sort == DISCOUNT_CANDIDATE_SPECS.map { |c| c["id"] }.sort,
      "provenance" => {
        "source_kind" => "deterministic_synthesis",
        "model" => "deterministic-discount-candidate-generator-v1",
        "input_digest" => Digest::SHA256.hexdigest(JSON.generate(examples)),
        "output_digest" => Digest::SHA256.hexdigest(JSON.generate(accepted)),
        "cost_usd" => 0.0
      }
    }
  end

  def cmd_subsumption(opts, state, _state_path)
    if state["domain"] == "numeric_range" && !opts[:file] && !opts[:module]
      artifact = verified_numeric_range_candidate_artifact(state)
      unless artifact && artifact["status"] == "candidates_generated"
        return { "status" => "unsupported", "checked_assertions" => 0,
                 "reason" => "no verified numeric return-range candidate set with training examples" }
      end

      generated = RailsFormal::SpecCandidateGenerator.candidate_consistency_lean_source(artifact)
      unless generated
        return { "status" => "unknown", "checked_assertions" => 0,
                 "reason" => "candidate set is outside the supported rational-range Lean subset" }
      end
      source, theorem_names = generated
      result = {
        "kind" => "rails_formal_lean_subsumption_check",
        "status" => "generated_unchecked",
        "assurance_label" => "finite_training_example_consistency_only",
        "scope" => "training_example_consistency_only",
        "candidate_ids" => Array(artifact["candidates"]).map { |candidate| candidate["candidate_id"] },
        "theorem_names" => theorem_names,
        "checked_assertions" => 0,
        "lean_source" => source,
        "lean_sha256" => Digest::SHA256.hexdigest(source),
        "candidate_set_sha256" => Digest::SHA256.hexdigest(JSON.generate(artifact))
      }
      result.merge!(RailsFormal::SpecCandidateGenerator.prove_candidate_training_consistency(artifact)) if opts[:check]
      result["checked_assertions"] = theorem_names.length if result["status"] == "lean_checked"
      record_stage(state, "subsumption", result)
      return result
    end

    if state["domain"] == "amount" && !opts[:file] && !opts[:module]
      artifact = verified_amount_candidate_artifact(state)
      unless artifact && artifact["status"] == "candidates_generated"
        return { "status" => "unsupported", "checked_assertions" => 0,
                 "reason" => "no generated amount candidate set with training examples" }
      end

      generated = RailsFormal::SpecCandidateGenerator.candidate_consistency_lean_source(artifact)
      unless generated
        return { "status" => "unknown", "checked_assertions" => 0,
                 "reason" => "candidate set is outside the supported Lean consistency-check subset" }
      end
      source, theorem_names = generated
      result = {
        "kind" => "rails_formal_lean_subsumption_check",
        "status" => "generated_unchecked",
        "assurance_label" => "finite_training_example_consistency_only",
        "scope" => "training_example_consistency_only",
        "candidate_ids" => Array(artifact["candidates"]).map { |candidate| candidate["candidate_id"] },
        "theorem_names" => theorem_names,
        "checked_assertions" => 0,
        "lean_source" => source,
        "lean_sha256" => Digest::SHA256.hexdigest(source),
        "candidate_set_sha256" => Digest::SHA256.hexdigest(JSON.generate(artifact))
      }
      result.merge!(RailsFormal::SpecCandidateGenerator.prove_candidate_training_consistency(artifact)) if opts[:check]
      result["checked_assertions"] = theorem_names.length if result["status"] == "lean_checked"
      record_stage(state, "subsumption", result)
      return result
    end

    if state["domain"] == "have_attributes" && !opts[:file] && !opts[:module]
      artifact = inferred_artifact(state)
      return { "status" => "unsupported", "checked_assertions" => 0 } unless artifact && artifact["status"] == "candidates_generated"

      source = RULE_FAMILIES.fetch("have_attributes").lean_source(artifact)
      stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: source, chdir: REPO_ROOT)
      result = { "status" => status.success? ? "lean_checked" : "lean_check_failed", "checked_assertions" => artifact.fetch("training_examples_checked").length,
                 "lean_source" => source, "lean" => { "command" => "lake env lean --stdin", "exit_code" => status.exitstatus,
                   "stdout" => stdout, "stderr" => stderr }, "candidate_ids" => artifact["surviving_candidate_ids"] }
      record_stage(state, "subsumption", result)
      return result
    end

    if RULE_FAMILIES.key?(state["domain"]) && !opts[:file] && !opts[:module]
      artifact = if %w[prefix exclude_prefix substring exclude_substring].include?(state["domain"])
                   inferred_string_artifact(state)
                 else
                   inferred_artifact(state)
                 end
      if artifact && artifact["candidate_family"] == "integer_collection_return"
        generated = RailsFormal::SpecCandidateGenerator.candidate_consistency_lean_source(artifact)
        unless generated
          return { "status" => "unknown", "checked_assertions" => 0,
                   "reason" => "integer collection candidate is outside the supported Lean consistency subset" }
        end
        source, theorem_names = generated
        result = {
          "kind" => "rails_formal_lean_subsumption_check", "status" => "generated_unchecked",
          "assurance_label" => "finite_training_example_consistency_only",
          "scope" => "training_example_consistency_only",
          "candidate_ids" => Array(artifact["candidates"]).map { |candidate| candidate["candidate_id"] },
          "theorem_names" => theorem_names, "checked_assertions" => 0,
          "lean_source" => source, "lean_sha256" => Digest::SHA256.hexdigest(source),
          "candidate_set_sha256" => Digest::SHA256.hexdigest(JSON.generate(artifact))
        }
        result.merge!(RailsFormal::SpecCandidateGenerator.prove_candidate_training_consistency(artifact)) if opts[:check]
        result["checked_assertions"] = theorem_names.length if result["status"] == "lean_checked"
        record_stage(state, "subsumption", result)
        return result
      end
      infeasible = state["domain"] == "affine_bounds" && artifact&.fetch("status") == "no_candidates_found"
      supported_candidate_status = %w[candidates_generated holdout_inconclusive].include?(artifact&.fetch("status"))
      return { "status" => "unsupported", "checked_assertions" => 0,
               "reason" => "no_supported_candidate_artifact", "domain" => state["domain"],
               "candidate_status" => artifact && artifact["status"],
               "candidate_family" => artifact && artifact["candidate_family"] } unless infeasible || supported_candidate_status

      source = RULE_FAMILIES.fetch(state["domain"]).lean_source(artifact)
      result = {
        "kind" => "rails_formal_lean_subsumption_check", "status" => "generated_unchecked",
        "assurance_label" => "formalized_expectation_subsumption_only", "checked_assertions" => 0,
        "lean_source" => source, "lean_sha256" => Digest::SHA256.hexdigest(source),
        "candidate_ids" => artifact["surviving_candidate_ids"],
        "pairwise_distinction_theorems" => source.scan(/^theorem candidates_\d+_\d+_differ\b/).length,
        "checked_pairwise_distinctions" => 0
      }
      if opts[:check]
        stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: source, chdir: REPO_ROOT)
        lean_audit = audit_generated_lean(source, stdout, stderr, status)
        result["lean"] = { "command" => "lake env lean --stdin", "exit_code" => status.exitstatus,
                           "stdout" => stdout, "stderr" => stderr, "audit" => lean_audit }
        result["status"] = lean_audit.fetch("status") == "lean_checked" ? "lean_checked" : "lean_check_failed"
        if lean_audit.fetch("status") == "lean_checked" && infeasible
          result["status"] = "lean_infeasible"
          result["assurance_label"] = "no_integer_affine_fit"
        elsif lean_audit.fetch("status") == "lean_checked"
          result["checked_assertions"] = artifact["candidates"].size * artifact["training_examples_checked"].size
          result["checked_relations"] = artifact.fetch("intervals").size if state["domain"] == "bounds"
          result["checked_pairwise_distinctions"] = result.fetch("pairwise_distinction_theorems")
        end
      end
      record_stage(state, "subsumption", result)
      return result
    end
    file = opts[:file] || File.join(REPO_ROOT, "Rails", "TestSubsumption.lean")
    module_name = opts[:module] ||
                  (file.end_with?("UnderspecifiedSemantics.lean") ? "Rails.UnderspecifiedSemantics" : "Rails.TestSubsumption")
    absolute = File.expand_path(file)
    exists = File.file?(absolute)
    source = exists ? File.read(absolute, encoding: "utf-8") : ""
    theorem_names = source.scan(/^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)/).flatten

    result = {
      "schema_version" => 1,
      "kind" => "rails_formal_lean_subsumption_check",
      "module" => module_name,
      "file" => absolute,
      "exists" => exists,
      "theorem_names" => theorem_names,
      "assurance_label" => "formalized_expectation_subsumption_only"
    }

    if opts[:check]
      raise ArgumentError, "Lean file does not exist: #{absolute}" unless exists

      stdout, stderr, status = Open3.capture3("lean", absolute, chdir: REPO_ROOT)
      result = result.merge(
        "status" => status.success? ? "lean_checked" : "lean_check_failed",
        "lean" => {
          "command" => "lean #{File.basename(absolute)}",
          "exit_code" => status.exitstatus,
          "stdout" => stdout,
          "stderr" => stderr
        }
      )
      if exists
        state["digests"]["lean_sha256"] = Digest::SHA256.file(absolute).hexdigest
        state["digest_sources"]["lean_sha256"] = absolute
      end
    else
      result = result.merge("status" => exists ? "module_present_unchecked" : "module_missing")
    end

    record_stage(state, "subsumption", result, "source_path" => absolute)
    result
  end

  def amount_candidates(state)
    artifact = verified_amount_candidate_artifact(state)
    return [] unless artifact && artifact["status"] == "candidates_generated"

    rows = Array(artifact["candidates"])
    Array(state["active_candidate_ids"]).map do |id|
      row = rows.find { |candidate| candidate["candidate_id"] == id }
      candidate = row && RailsFormal::SpecCandidateGenerator.amount_candidate(row)
      return [] unless candidate

      candidate.merge(row.slice("candidate_id", "precondition", "postcondition_expr"))
    end
  end

  def enum_descriptor_raw?(raw)
    op = case raw
         when Hash
           raw["op"] || raw[:op] || raw["kind"] || raw[:kind] ||
             raw["type"] || raw[:type] || raw["name"] || raw[:name]
         when Array
           raw.first
         end
    op = op.to_s if op.is_a?(String) || op.is_a?(Symbol)
    op == "enumMember" || op == "enum_member"
  end

  def standalone_string_predicate_descriptor?(candidate)
    return false unless candidate.is_a?(Hash)
    return false if RailsFormal::StringCandidateAmbiguity::PREDICATE_DESCRIPTOR_KEYS.any? { |key| candidate.key?(key) }

    op = candidate["op"] || candidate[:op] || candidate["kind"] || candidate[:kind] ||
         candidate["type"] || candidate[:type] || candidate["name"] || candidate[:name]
    op = op.to_s if op.is_a?(String) || op.is_a?(Symbol)
    allowed = RailsFormal::StringCandidateAmbiguity::UNARY_STRING_PREDICATE_OPS +
      RailsFormal::StringCandidateAmbiguity::LENGTH_PREDICATE_OPS +
      %w[and or not lengthBetween const constBool constFalse constTrue]
    allowed.include?(op)
  end

  def candidate_exposes_descriptor?(candidate)
    return false unless candidate.is_a?(Hash)

    RailsFormal::StringCandidateAmbiguity::ENUM_DESCRIPTOR_KEYS.any? do |key|
      candidate.key?(key)
    end || standalone_string_predicate_descriptor?(candidate)
  end

  def descriptor_candidate_kind(candidates)
    predicate_keys = RailsFormal::StringCandidateAmbiguity::PREDICATE_DESCRIPTOR_KEYS
    enum_keys = %w[enum_member enum_predicate membership_predicate]
    enum_present = candidates.any? do |candidate|
      next false unless candidate.is_a?(Hash)
      next true if enum_keys.any? { |key| candidate.key?(key) }

      predicate_keys.any? { |key| candidate.key?(key) && enum_descriptor_raw?(candidate[key]) }
    end
    return :enum if enum_present

    string_present = candidates.any? do |candidate|
      candidate.is_a?(Hash) &&
        (predicate_keys.any? { |key| candidate.key?(key) } ||
          standalone_string_predicate_descriptor?(candidate))
    end
    string_present ? :string : nil
  end

  def descriptor_state_candidates(state)
    stage = state.dig("stages", "generalize")
    return nil unless stage.is_a?(Hash)

    artifact = stage["artifact"]
    return nil unless artifact.is_a?(Hash)

    recorded_digest = stage["artifact_sha256"]
    if recorded_digest.is_a?(String)
      return nil unless Digest::SHA256.hexdigest(JSON.generate(artifact)) == recorded_digest
    end

    rows = Array(artifact["candidates"])
    return nil unless rows.any? { |row| candidate_exposes_descriptor?(row) }

    rows
  end

  def descriptor_candidate_context(opts, state, domain_name)
    path = opts[:candidates] || opts[:input]
    if path
      raw = JSON.parse(File.read(File.expand_path(path), encoding: "utf-8"))
      rows = if raw.is_a?(Array)
               raw
             elsif raw.is_a?(Hash) && raw["candidates"].is_a?(Array)
               raw["candidates"]
             end
      return {
        "candidates" => rows || [],
        "source" => "input_file",
        "domain_kind" => DESCRIPTOR_DOMAIN_KINDS[domain_name],
        "invalid_shape" => rows.nil?
      }
    end

    domain_kind = DESCRIPTOR_DOMAIN_KINDS[domain_name]
    rows = descriptor_state_candidates(state)
    if rows
      return {
        "candidates" => rows,
        "source" => "state_generalize_artifact",
        "domain_kind" => domain_kind
      }
    end
    return { "candidates" => [], "source" => "empty", "domain_kind" => domain_kind } if domain_kind

    nil
  end

  def distinguish_descriptor_candidates(context, domain_name, state)
    rows = context.fetch("candidates").map do |candidate|
      if standalone_string_predicate_descriptor?(candidate)
        candidate.merge("string_predicate" => candidate)
      else
        candidate
      end
    end
    kind = context["domain_kind"] || descriptor_candidate_kind(rows)
    result = if context["invalid_shape"]
               {
                 "status" => "unknown",
                 "scope" => "unsupported_or_unproved",
                 "reason" => "candidate_input_shape_unsupported"
               }
             elsif rows.length < 2
               {
                 "status" => "no_candidates_to_distinguish",
                 "surviving_candidate_ids" => rows.filter_map do |candidate|
                   next unless candidate.is_a?(Hash)

                   candidate["candidate_id"] || candidate["id"]
                 end
               }
             elsif kind == :enum
               RailsFormal::StringCandidateAmbiguity.check_enum_members_lean(rows, repo_root: REPO_ROOT)
             elsif kind == :string
               RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(rows, repo_root: REPO_ROOT)
             else
               {
                 "status" => "unknown",
                 "scope" => "unsupported_or_unproved",
                 "reason" => "unsupported_candidate_descriptor"
               }
             end
    result = result.merge("check_family" => kind == :enum ? "enum_members" : "string_predicate") if
      %i[enum string].include?(kind)
    display_domain = domain_name
    if context["domain_kind"].nil?
      display_domain = kind == :enum ? "enum" : (kind == :string ? "length" : domain_name)
    end
    output = {
      "schema_version" => 1,
      "kind" => "rails_formal_distinguishing_input",
      "domain" => display_domain,
      "candidate_source" => context.fetch("source")
    }.merge(result)
    record_stage(state, "distinguish", output)
    output
  end

  def cmd_distinguish(opts, state, _state_path)
    domain_name = opts[:domain] || state["domain"] || "discount"
    if RULE_FAMILIES.key?(domain_name)
      artifact = inferred_artifact(state)
      result = artifact ? RULE_FAMILIES.fetch(domain_name).distinguish(artifact) : {
        "schema_version" => 1, "kind" => "rails_formal_distinguishing_input",
        "status" => "no_candidates_to_distinguish", "surviving_candidate_ids" => []
      }
      record_stage(state, "distinguish", result)
      return result
    end
    descriptor_context = descriptor_candidate_context(opts, state, domain_name)
    if descriptor_context
      return distinguish_descriptor_candidates(descriptor_context, domain_name, state)
    end
    candidates =
      if domain_name == "discount"
        ids = active_discount_ids(state, trusted_public_key: opts[:approval_public_key])
        ids.filter_map { |id| discount_candidate(id) }
      else
        amount_candidates(state)
      end

    if candidates.length < 2
      result = {
        "schema_version" => 1,
        "kind" => "rails_formal_distinguishing_input",
        "status" => "no_candidates_to_distinguish",
        "surviving_candidate_ids" => candidates.map { |c| c["id"] }
      }
      record_stage(state, "distinguish", result)
      return result
    end

    candidate_domains = candidates.filter_map { |candidate| candidate["candidate_search_domain"] }
    search_domain = domain_name == "discount" ? DISCOUNT_DOMAIN : {
      "type" => "int", "min" => candidates.map { |c| c["min"] }.min,
      "max" => candidates.map { |c| c["max"] }.max
    }
    if domain_name != "discount" && candidate_domains.length == candidates.length
      neighborhood_min = candidate_domains.map { |domain| domain.fetch("min") }.min
      neighborhood_max = candidate_domains.map { |domain| domain.fetch("max") }.max
      search_domain["min"] = neighborhood_min - 64
      search_domain["max"] = neighborhood_max + 64
      critical_values = candidates.flat_map do |candidate|
        candidate_id = candidate.fetch("id")
        candidate_row = Array(state.dig("stages", "generalize", "artifact", "candidates"))
          .find { |row| row["candidate_id"] == candidate_id }
        next [] unless candidate_row

        RailsFormal::SpecCandidateGenerator.integer_candidate_critical_values(
          candidate_row, min: search_domain.fetch("min"), max: search_domain.fetch("max")
        )
      end
      search_domain["critical_values"] = critical_values.uniq
    end
    pairwise = RailsFormal::UnderspecifiedSemanticsExtractor.find_all_distinguishing_inputs(
      domain: search_domain,
      candidates: candidates,
      seed: opts[:seed],
      trials: opts[:trials]
    )
    primary = pairwise.fetch("pair_results").find { |pair| pair["status"] == "distinguishing_input_found" } ||
      pairwise.fetch("pair_results").first
    candidate_search_scope = domain_name == "discount" ? nil : {
      "type" => "int",
      "min" => candidate_domains.map { |domain| domain.fetch("min") }.min,
      "max" => candidate_domains.map { |domain| domain.fetch("max") }.max
    }
    result = primary.merge(
      "pairwise_search" => pairwise.reject { |key, _value| key == "pair_results" },
      "pair_results" => pairwise.fetch("pair_results"),
      "search_scope" => candidate_search_scope ? "bounded_candidate_training_neighborhood_search" : "bounded_declared_domain_search",
      "search_is_exhaustive" => false,
      "candidate_training_neighborhood" => candidate_search_scope,
      "candidate_critical_points" => search_domain.fetch("critical_values", []),
      "search_domain" => search_domain
    )

    if result["status"] == "distinguishing_input_found" && result["distinguishing_input"].is_a?(Hash)
      input = result["distinguishing_input"]
      if input["price"].is_a?(Integer) && input["rate"].is_a?(Integer)
        result = result.merge(
          "clarification_prompt_ja" => RailsFormal::UnderspecifiedSemanticsExtractor.format_discount_clarification(
            price: input["price"],
            rate: input["rate"],
            output_a: result["output_a"],
            output_b: result["output_b"]
          )
        )
      end
    end

    record_stage(state, "distinguish", result)
    result
  end

  def cmd_view(opts, state, _state_path)
    domain_name = opts[:domain] || state["domain"] || "amount"
    if RULE_FAMILIES.key?(domain_name)
      artifact = inferred_artifact(state)
      return { "status" => "unsupported", "rows" => [] } unless artifact

      result = { "status" => artifact["status"], "domain" => domain_name,
                 "rows" => artifact["training_examples_checked"], "candidates" => artifact["candidates"],
                 "distinction" => RULE_FAMILIES.fetch(domain_name).distinguish(artifact) }
      result["intervals"] = artifact.fetch("intervals", []) if domain_name == "bounds"
      record_stage(state, "view", result)
      return result
    end
    if domain_name == "discount"
      return discount_view(opts, state)
    end

    doc = RailsFormal::SpecAnswerabilityGate.render_decision_table_and_json(
      spec_id: opts[:spec_id] || "SPEC-NEUTRAL-AMOUNT-01",
      min_inclusive: opts[:min],
      max_inclusive: opts[:max],
      unit: opts[:unit]
    )
    record_stage(state, "view", doc)
    doc
  end

  def cmd_verify_contract_graph(opts, _state, _state_path)
    graph = JSON.parse(File.read(File.realpath(opts.fetch(:input)), encoding: "utf-8"))
    repo_root = opts[:repo_root] ? File.expand_path(opts[:repo_root]) : REPO_ROOT
    report = RailsFormal::SpecAnswerabilityGate.verify_contract_graph(
      graph,
      current_digests: opts.fetch(:current_digests, {}),
      repo_root: repo_root,
      verify_evidence_integrity: opts[:verify_evidence_integrity] == true
    )
    schema_path = File.expand_path("../schema/contract_graph.schema.json", __dir__)
    verifier_path = File.expand_path("../lib/rails_formal/spec_answerability_gate.rb", __dir__)
    schema_digest = Digest::SHA256.file(schema_path).hexdigest if File.file?(schema_path)
    verifier_digest = Digest::SHA256.file(verifier_path).hexdigest if File.file?(verifier_path)
    canonicalize = lambda do |value|
      case value
      when Hash
        value.keys.sort_by(&:to_s).to_h { |key| [key.to_s, canonicalize.call(value.fetch(key))] }
      when Array
        value.map { |entry| canonicalize.call(entry) }
      else
        value
      end
    end
    graph_digest = Digest::SHA256.hexdigest(JSON.generate(canonicalize.call(graph)))
    supplied_current_digests = opts.fetch(:current_digests, {})
    current_digest_input = Digest::SHA256.hexdigest(JSON.generate(canonicalize.call(supplied_current_digests)))
    edge_receipts = Array(report["edges"]).map do |edge|
      proof = edge.fetch("implication_verification", {})
      {
        "edge_id" => edge.fetch("id"),
        "status" => proof["status"],
        "lean_version" => proof["lean_version"],
        "lean_source_sha256" => proof["source_sha256"],
        "theorem_names" => proof["theorem_names"],
        "axiom_dependencies" => proof["axiom_dependencies"]
      }
    end
    proof_environment = {
      "contract_graph_schema_version" => RailsFormal::SpecAnswerabilityGate::CONTRACT_GRAPH_SCHEMA_VERSION,
      "input_graph_sha256" => graph_digest,
      "current_digest_input_sha256" => current_digest_input,
      "schema_artifact_sha256" => schema_digest,
      "verifier_source_sha256" => verifier_digest,
      "edge_receipts" => edge_receipts
    }
    environment_digest = Digest::SHA256.hexdigest(JSON.generate(proof_environment))
    previous_digest = opts[:previous_proof_environment_sha256]
    result = report.merge(
      "schema_artifact_sha256" => schema_digest,
      "schema_artifact_present" => !schema_digest.nil?,
      "verifier_source_sha256" => verifier_digest,
      "proof_environment" => proof_environment,
      "proof_environment_sha256" => environment_digest,
      "previous_proof_environment_sha256" => previous_digest,
      "previous_environment_match" => (previous_digest == environment_digest if previous_digest),
      "verification_reran" => true
    )
    result["evidence_binding_status"] = report["evidence_binding_status"] if report.key?("evidence_binding_status")
    result["evidence_verifier_results"] = report["evidence_verifier_results"] if report.key?("evidence_verifier_results")
    result["stale_evidence_nodes"] = report["stale_evidence_nodes"] if report.key?("stale_evidence_nodes")
    @exit_code = 1 if report["status"] == "evidence_stale" || report["evidence_binding_status"] == "stale"
    write_output(opts[:receipt], result) if opts[:receipt]
    result
  end

  def cmd_review_bundle(opts, _state, _state_path)
    require_relative "../lib/rails_formal/app_rule_recovery"
    if opts[:diff]
      previous_path = File.expand_path(opts.fetch(:previous_bundle))
      current_path = File.expand_path(opts.fetch(:bundle))
      raise ArgumentError, "previous review bundle missing: #{previous_path}" unless File.file?(previous_path)
      raise ArgumentError, "review bundle missing: #{current_path}" unless File.file?(current_path)

      reject = lambda do |reason|
        @exit_code = 1
        { "valid" => false, "normative_approved" => false, "reason" => reason }
      end
      previous_bundle = begin
        JSON.parse(File.read(previous_path, encoding: "utf-8"))
      rescue JSON::ParserError => error
        return reject.call("previous review bundle is not valid JSON: #{error.message}")
      end
      current_bundle = begin
        JSON.parse(File.read(current_path, encoding: "utf-8"))
      rescue JSON::ParserError => error
        return reject.call("review bundle is not valid JSON: #{error.message}")
      end
      begin
        return RailsFormal::AppRuleRecovery.diff_review_bundles(previous_bundle, current_bundle)
      rescue ArgumentError => error
        return reject.call(error.message)
      end
    end
    if opts[:verify]
      bundle_path = File.expand_path(opts.fetch(:bundle))
      approval_path = File.expand_path(opts.fetch(:approval))
      public_key_path = File.expand_path(opts.fetch(:public_key))
      raise ArgumentError, "review bundle missing: #{bundle_path}" unless File.file?(bundle_path)
      raise ArgumentError, "approval record missing: #{approval_path}" unless File.file?(approval_path)
      raise ArgumentError, "public key missing: #{public_key_path}" unless File.file?(public_key_path)

      reject = lambda do |reason|
        { "verified" => false, "normative_approved" => false, "reason" => reason }
      end
      bundle = begin
        JSON.parse(File.read(bundle_path, encoding: "utf-8"))
      rescue JSON::ParserError => error
        result = reject.call("review bundle is not valid JSON: #{error.message}")
        @exit_code = 1
        return result
      end
      approval = begin
        JSON.parse(File.read(approval_path, encoding: "utf-8"))
      rescue JSON::ParserError => error
        result = reject.call("approval record is not valid JSON: #{error.message}")
        @exit_code = 1
        return result
      end
      public_key = File.read(public_key_path, encoding: "utf-8")
      result = RailsFormal::AppRuleRecovery.verify_signed_review_bundle(
        bundle, approval_record: approval, public_key: public_key
      )
      @exit_code = 1 unless result["verified"] == true
      return result
    end

    report_path = File.expand_path(opts.fetch(:app_report))
    raise ArgumentError, "application report missing: #{report_path}" unless File.file?(report_path)

    report = JSON.parse(File.read(report_path, encoding: "utf-8"))
    RailsFormal::AppRuleRecovery.export_review_bundle(report)
  end

  def cmd_replay(opts, state, _state_path)
    required = %i[spec rails_root impl_file impl_class impl_method]
    raise ArgumentError, "replay requires --spec, --rails-root, --impl-file, --class, and --method" unless
      required.all? { |key| opts[key] }
    raise ArgumentError, "replay requires explicit --allow-execution" unless opts[:allow_execution]

    spec_path = File.realpath(opts.fetch(:spec))
    rails_root = File.realpath(opts.fetch(:rails_root))
    impl_file = File.realpath(opts.fetch(:impl_file))
    unified_spec = JSON.parse(File.read(spec_path, encoding: "utf-8"))
    validation = RailsFormal::SpecAnswerabilityGate.validate_unified_spec(unified_spec)
    raise ArgumentError, "invalid unified spec: #{validation.fetch('errors').join('; ')}" unless validation.fetch("valid")
    runtime_request = unified_spec.fetch("runtime_validation")
    raise ArgumentError, "replay requires runtime_validation.witness_adapter" unless runtime_request["witness_adapter"]
    runtime_spec = runtime_request.slice(*%w[
      expressions rows grammar budget allowed_domain constraints assumptions runtime_arguments witness_adapter
    ])
    runtime_report = RailsFormal::VersionSpaceCEGIS.run(
      spec: runtime_spec,
      impl_file: impl_file,
      impl_class: opts.fetch(:impl_class),
      impl_method: opts.fetch(:impl_method),
      max_rounds: opts.fetch(:max_rounds, 8),
      rails_root: rails_root
    )
    result = {
      "schema_version" => 1,
      "kind" => "rails_formal_unified_spec_runtime_validation",
      "status" => runtime_report.fetch("status"),
      "converged" => runtime_report.fetch("converged"),
      "spec_id" => unified_spec.fetch("spec_id"),
      "spec_version" => unified_spec.fetch("version"),
      "unified_spec_sha256" => RailsFormal::SpecAnswerabilityGate.unified_spec_digest(unified_spec),
      "spec_path" => spec_path,
      "runtime_report" => runtime_report,
      "semantic_binding" => {
        "status" => "not_established",
        "scope" => "runtime observations apply only to the embedded candidate expressions, rows, witness adapter, and supplied implementation; no proof maps every unified-spec requirement to that runtime request"
      },
      "normative_approved" => false
    }
    record_digest(state, "spec_sha256", spec_path)
    record_digest(state, "source_sha256", impl_file)
    record_stage(state, "replay", result, "source_path" => impl_file, "spec_path" => spec_path)
    result
  end

  def discount_view(opts, state)
    candidate_ids = active_discount_ids(state, trusted_public_key: opts[:approval_public_key])
    training = Array(state["training_examples"])
    if training.empty?
      training = Array(state.dig("stages", "generalize", "artifact", "training_examples_checked"))
    end
    inputs = training.map { |e| { "price" => e["price"], "rate" => e["rate"] } }
    distinguishing = state.dig("stages", "distinguish", "artifact", "distinguishing_input")
    inputs << distinguishing if distinguishing.is_a?(Hash)
    inputs = inputs.uniq
    inputs = [{ "price" => 0, "rate" => 0 }, { "price" => 1, "rate" => 1 }] if inputs.empty?

    rows = inputs.each_with_index.map do |input, index|
      outputs = candidate_ids.to_h do |id|
        fn = discount_candidate_eval(id)
        [id, fn ? fn.call(input) : nil]
      end
      agreed = outputs.values.uniq.length == 1
      {
        "row_id" => "R#{index + 1}",
        "condition" => "input == #{JSON.generate(input)}",
        "result" => agreed ? outputs.values.first : "underspecified",
        "label" => agreed ? "agreed_output" : "underspecified_candidates_disagree",
        "input" => input,
        "candidate_outputs" => outputs,
        "status" => agreed ? "agreed" : "underspecified",
        "question" => "#{input['price']}円を#{input['rate']}%引きにしたら何円か"
      }
    end

    formulas = candidate_ids.map do |id|
      spec = DISCOUNT_CANDIDATE_SPECS.find { |c| c["id"] == id }
      {
        "candidate_id" => id,
        "id" => id,
        "formula" => spec && spec["formula"],
        "postcondition_expr" => spec && spec["postcondition_expr"],
        "rounding_stage" => spec && spec["rounding_stage"],
        "label_ja" => spec && spec["label_ja"]
      }
    end

    generalize_artifact = state.dig("stages", "generalize", "artifact") || {}
    narrowing = state["narrowing"]
    subsumption = state.dig("stages", "subsumption", "artifact")
    proof_status =
      if subsumption && subsumption["status"] == "lean_checked" && subsumption.dig("lean", "exit_code") == 0
        "proved"
      elsif subsumption
        "unproved"
      else
        "not_run"
      end
    theorems = Array(subsumption && subsumption["theorem_names"])
    correspond_artifact = state.dig("stages", "correspond", "artifact")
    execution_status =
      if correspond_artifact
        correspond_artifact["diagnosis"] == "correspondence_verified_within_declared_tcb" ? "observed" : "failed"
      elsif state.dig("stages", "extract", "artifact")
        "observed"
      else
        "not_run"
      end
    approval_record = narrowing && narrowing["approval_record"]
    approval_status = narrowing && narrowing["general_rule_normatively_approved"] == true ? "approved" : "unapproved"
    signature_verified = approval_record.is_a?(Hash) && approval_record["signature_verified"] == true
    transitions = []
    if rows.any? { |row| row["status"] == "underspecified" }
      transitions << {
        "id" => "T1",
        "from" => "pending_request",
        "event" => "evaluate_surviving_candidates",
        "guard" => "candidates_disagree",
        "to" => "underspecified_needs_clarification",
        "effects" => ["emit_minimal_distinguishing_input"]
      }
    end
    if rows.any? { |row| row["status"] == "agreed" } || rows.empty?
      transitions << {
        "id" => "T2",
        "from" => "pending_request",
        "event" => "evaluate_surviving_candidates",
        "guard" => "candidates_agree",
        "to" => "answerable_output",
        "effects" => ["return_common_candidate_output"]
      }
    end

    input_types = {
      "price" => { "type" => "integer", "unit" => "JPY", "min" => 0, "max" => 500 },
      "rate" => { "type" => "integer", "unit" => "percent", "min" => 0, "max" => 100 }
    }
    exceptions = Array(generalize_artifact["candidates"]).flat_map { |candidate| Array(candidate["exceptions"]) }.uniq
    exceptions = ["out_of_domain_input_rejected_by_typed_precondition"] if exceptions.empty?
    underspecified = if candidate_ids.length > 1 || rows.any? { |row| row["status"] == "underspecified" }
      ["inputs where surviving candidates disagree on rounding stage"]
    else
      []
    end
    spec = {
      "schema_version" => RailsFormal::SpecAnswerabilityGate::UNIFIED_SPEC_SCHEMA_VERSION,
      "kind" => RailsFormal::SpecAnswerabilityGate::UNIFIED_SPEC_KIND,
      "spec_id" => opts[:spec_id] || "SPEC-DISCOUNT-FLOOR-01",
      "version" => "1.0.0",
      "provenance" => {
        "kind" => "deterministic_synthesis",
        "source_kind" => generalize_artifact.dig("provenance", "source_kind") || "deterministic_synthesis",
        "generator" => generalize_artifact.dig("provenance", "model") || "deterministic-discount-candidate-generator-v1",
        "candidate_ids" => candidate_ids,
        "input_digest" => generalize_artifact.dig("provenance", "input_digest"),
        "output_digest" => generalize_artifact.dig("provenance", "output_digest"),
        "source_spec_path" => state.dig("stages", "extract", "source_path")
      },
      "applicability" => {
        "precondition" => "price is Integer JPY >= 0 and rate is Integer percent in 0..100",
        "input_domain" => RailsFormal::SpecAnswerabilityGate.stringify_keys_deep(DISCOUNT_DOMAIN)
      },
      "exceptions" => exceptions,
      "inputs" => input_types,
      "outputs" => {
        "discounted_price" => { "type" => "integer", "unit" => "JPY" }
      },
      "db_changes" => [],
      "external_side_effects" => [],
      "underspecified_regions" => underspecified,
      "approval" => {
        "status" => approval_status,
        "signature_verified" => signature_verified,
        "single_point_approval" => approval_record ? {
          "approver" => approval_record["approver"],
          "decision_kind" => narrowing["single_point_vs_general_rule"],
          "signature_verified" => signature_verified,
          "signature_scheme" => approval_record.dig("external_signature", "scheme"),
          "payload_sha256" => approval_record.dig("external_signature", "payload_sha256")
        } : nil
      },
      "proof" => {
        "status" => proof_status,
        "scope" => theorems,
        "assurance_label" => "formalized_expectation_subsumption_only_not_cruby_refinement"
      },
      "execution" => {
        "status" => execution_status,
        "scope" => [
          "isolated RSpec extraction observations",
          "CRuby PBT/boundary correspondence when verified within declared TCB"
        ]
      },
      "unit" => "JPY",
      "candidate_rules" => formulas,
      "decision_rows" => rows,
      "state_transitions" => transitions
    }
    rendered = RailsFormal::SpecAnswerabilityGate.render_unified_spec(spec)

    graph_module = RailsFormal::SpecAnswerabilityGate
    price = { "var" => "price" }
    rate = { "var" => "rate" }
    result_value = { "var" => "result" }
    zero = { "int" => 0 }
    hundred = { "int" => 100 }
    candidate_result_terms = formulas.map do |candidate|
      case candidate["rounding_stage"]
      when "floor_after_discount"
        { "div" => [{ "mul" => [price, { "sub" => [hundred, rate] }] }, hundred] }
      when "floor_discount_amount"
        { "sub" => [price, { "div" => [{ "mul" => [price, rate] }, hundred] }] }
      end
    end
    candidate_result_terms.uniq! { |term| JSON.generate(term) }
    formal_graph_supported = candidate_result_terms.any? && candidate_result_terms.none?(&:nil?)
    input_domain = { "and" => [
      { "ge" => [price, zero] },
      { "and" => [{ "ge" => [rate, zero] }, { "le" => [rate, hundred] }] }
    ] }
    candidate_relations = candidate_result_terms.map { |term| { "eq" => [result_value, term] } }
    output_relation = candidate_relations.reduce do |left, right|
      { "or" => [left, right] }
    end
    output_relation ||= { "bool" => false }
    domain_text = graph_module.render_contract_formula(input_domain)
    formula_text = graph_module.render_contract_formula(output_relation)
    formal_contract = formal_graph_supported ? {
      "precondition" => input_domain, "guarantee" => output_relation, "conclusion" => output_relation
    } : nil

    child_contract = {
      "id" => "integer_floor_arithmetic_contract",
      "version" => "1.0.0",
      "precondition" => formal_graph_supported ? domain_text : "price and rate are Integers within the declared domain",
      "guarantee" => formal_graph_supported ? formula_text : "result matches one of the surviving candidate formulas",
      "conclusion" => formal_graph_supported ? formula_text : "result matches one of the surviving candidate formulas",
      "db_changes" => [],
      "external_side_effects" => [],
      "approval" => { "status" => "approved" },
      "proof" => { "status" => "proved", "scope" => ["integer arithmetic model"] },
      "execution" => { "status" => "observed", "scope" => ["CRuby arithmetic boundary probes"] }
    }
    child_contract["formal"] = formal_contract if formal_graph_supported
    parent_contract = {
      "id" => "discount_pricing_rule",
      "version" => "1.0.0",
      "precondition" => formal_graph_supported ? domain_text : "price is Integer JPY and rate is Integer percent",
      "guarantee" => formal_graph_supported ? formula_text : "result matches one of the surviving candidate formulas",
      "conclusion" => formal_graph_supported ? formula_text : "result is governed by the surviving candidate specification",
      "db_changes" => [],
      "external_side_effects" => [],
      "approval" => { "status" => approval_status },
      "proof" => { "status" => proof_status, "scope" => theorems },
      "execution" => { "status" => execution_status, "scope" => ["isolated extraction and CRuby correspondence scope"] }
    }
    parent_contract["formal"] = formal_contract if formal_graph_supported
    graph = {
      "schema_version" => RailsFormal::SpecAnswerabilityGate::CONTRACT_GRAPH_SCHEMA_VERSION,
      "kind" => RailsFormal::SpecAnswerabilityGate::CONTRACT_GRAPH_KIND,
      "root_id" => parent_contract["id"],
      "contracts" => [parent_contract, child_contract],
      "edges" => [{
        "id" => "E1",
        "parent" => parent_contract["id"],
        "child" => child_contract["id"],
        "parent_precondition_implies_child_requirement" => true,
        "child_guarantee_implies_parent_conclusion" => true,
        "child_contract_sha256" => RailsFormal::SpecAnswerabilityGate.contract_sha256(child_contract),
        "unresolved_dependencies" => []
      }]
    }
    graph["formal_context"] = { "variables" => { "price" => "Int", "rate" => "Int", "result" => "Int" } } if formal_graph_supported
    graph_report = RailsFormal::SpecAnswerabilityGate.verify_contract_graph(graph, repo_root: REPO_ROOT)

    doc = {
      "schema_version" => 1,
      "kind" => "rails_formal_discount_spec_view",
      "spec_id" => spec["spec_id"],
      "domain" => "discount",
      "unit" => "JPY",
      "unified_spec_schema_version" => RailsFormal::SpecAnswerabilityGate::UNIFIED_SPEC_SCHEMA_VERSION,
      "surviving_candidate_ids" => candidate_ids,
      "candidate_formulas" => formulas,
      "human_short_text_ja" => rendered["human_short_text_ja"],
      "human_short_text" => rendered["human_short_text"],
      "state_transition" => rendered["state_transition"],
      "machine_output" => {
        "operation" => "#{state.dig('target', 'class') || 'DiscountPricing'}.#{state.dig('target', 'method') || 'discounted_price'}",
        "spec_id" => spec["spec_id"],
        "version" => spec["version"],
        "input_types" => input_types,
        "unified_spec" => rendered["machine_json"]
      },
      "rows" => rendered.dig("decision_table", "rows"),
      "markdown_table" => rendered.dig("decision_table", "markdown"),
      "unified_spec" => rendered["machine_json"],
      "unified_render" => rendered,
      "contract_graph" => graph,
      "contract_graph_report" => graph_report
    }
    doc.merge("render_sha256" => Digest::SHA256.hexdigest(JSON.generate(doc)))
  end

  def ask_app_report(opts)
    require_relative "../lib/rails_formal/app_rule_recovery"
    required = %i[app_report klass method input]
    unless required.all? { |key| opts[key] } && (opts.keys - required - %i[question_kind output source_root]).empty?
      raise ArgumentError, "use --app-report PATH --class CLASS --method METHOD --input JSON --source-root APP"
    end
    input = parse_json_arg(opts[:input], "--input")
    raise ArgumentError, "application report missing" unless File.file?(opts[:app_report])

    raw = File.read(opts[:app_report], encoding: "utf-8")
    report = JSON.parse(raw)
    target = { "class" => opts[:klass], "method" => opts[:method], "normative_approved" => false }
    context = { "target" => target, "report_sha256" => Digest::SHA256.hexdigest(raw),
                "normative_approved" => false, "impl_correspondence_verified" => false }
    stale = context.merge("status" => "evidence_stale", "answer" => nil)
    return stale unless report["kind"] == "ruby_lemma_app_rule_recovery" && report["normative_approved"] == false
    return stale.merge("stale_reason" => "source_verification_required") unless opts[:source_root]

    matches = ->(row) { row["class"] == opts[:klass] && row["method"] == opts[:method] }
    source_files = report.fetch("tests")
    return stale unless source_files.all? do |file|
      digest = file["source_digest"]
      digest.is_a?(String) && digest.match?(/\A[0-9a-f]{64}\z/) &&
        Array(file["targets"]).all? { |target_row| target_row["source_digest"] == digest }
    end
    begin
      root = File.realpath(opts[:source_root])
      return stale unless source_files.all? do |file|
        relative = file.fetch("path")
        next false unless relative.is_a?(String) && !relative.empty? && !Pathname.new(relative).absolute?

        candidate = File.realpath(File.join(root, relative))
        candidate.start_with?(root + File::SEPARATOR) && File.file?(candidate) &&
          Digest::SHA256.file(candidate).hexdigest == file.fetch("source_digest")
      rescue Errno::ENOENT, Errno::EACCES, KeyError, TypeError
        false
      end
    rescue Errno::ENOENT, Errno::EACCES
      return stale
    end
    entries = report.fetch("tests").flat_map do |file|
      file.fetch("targets").select(&matches).map { |t| [file.fetch("path"), t] }
    end
    return context.merge("status" => "unsupported", "answer" => nil) if entries.empty?

    joint = report.fetch("cross_file_targets").select(&matches)
    return stale unless joint.size == (entries.one? ? 0 : 1)
    if joint.any?
      expected_sources = entries.map do |path, target_row|
        { "path" => path, "sha256" => target_row.fetch("source_digest") }
      end.uniq
      return stale unless joint.first["source_digests"] == expected_sources
    end

    row = joint.first || entries.first.last
    return context.merge("status" => "incomplete", "answer" => nil) unless %w[candidates_generated contradictory_expectations].include?(row["status"])

    domain = row.fetch("domain")
    family = RailsFormal::AppRuleRecovery::FAMILIES.fetch(domain)
    rows = row.fetch("training_examples")
    excluded = Array(row["excluded_training_examples"])
    return stale unless Digest::SHA256.hexdigest(JSON.generate(excluded)) == row.fetch("excluded_training_examples_sha256")
    if joint.any?
      combined = RailsFormal::AppRuleRecovery.joint_rows(entries)
      return stale unless RailsFormal::AppRuleRecovery.normalize_rows(combined) == rows
      combined_excluded = RailsFormal::AppRuleRecovery.joint_excluded_rows(entries)
      return stale unless combined_excluded == excluded
    end
    artifact = family.synthesize(rows, domain, target)
    return stale unless Digest::SHA256.hexdigest(JSON.generate(artifact)) == row.fetch("candidate_set_sha256")
    return stale unless %w[status candidates surviving_candidate_ids contradiction_subset].all? { |key| row[key] == artifact[key] }
    proof_reverification = nil
    if artifact["status"] != "contradictory_expectations"
      return context.merge("status" => "incomplete", "answer" => nil) unless report["status"] == "recovered_hypotheses"

      proof_reverification = verify_app_report_lean(family, artifact)
      unless proof_reverification["status"] == "lean_checked"
        return context.merge("status" => "proof_search_unknown", "answer" => nil,
          "proof_reverification" => proof_reverification,
          "out_of_scope" => ["candidate_lean_proof_not_reverified"])
      end
    end

    if domain == "transition"
      return stale unless %w[state_fields components].all? { |key| row[key].eql?(artifact[key]) }

      return RailsFormal::TransitionRules.replay(artifact, input, opts[:question_kind]).merge(context)
        .merge("proof_reverification" => proof_reverification)
    end

    ids = Array(artifact["surviving_candidate_ids"])
    state = default_state.merge("domain" => domain, "active_candidate_ids" => ids)
    record_stage(state, "generalize", artifact)
    answer = answer_query_for_state(opts, state, domain, ids, input).merge(context)
    answer["proof_reverification"] = proof_reverification
    if answer["common_candidate_conclusion"] && answer["status"] == "underspecified"
      answer["hypothetical_output"] = answer["answer"]
      answer["answer"] = nil
    end
    answer
  rescue KeyError, TypeError, NoMethodError
    raise ArgumentError, "malformed recovery report" unless stale
    stale
  end

  # The report's `lean_status` is an editable claim. Re-run the generated proof
  # obligations at query time and reject unknown/failed proofs before exposing
  # candidate conclusions. This still does not authenticate the report's test
  # provenance or establish that extracted tests capture business intent.
  def verify_app_report_lean(family, artifact)
    source = family.lean_source(artifact)
    theorem_names = source.scan(/^#print axioms ([A-Za-z0-9_.]+)/).flatten
    return { "status" => "unknown", "reason" => "generated Lean source contains no audited theorem" } if theorem_names.empty?

    diagnostic, process = Open3.capture2e("lean", "--stdin", stdin_data: source, chdir: File.expand_path("..", __dir__))
    reported = diagnostic.scan(/'([^']+)' (?:depends on axioms:|does not depend on any axioms)/).flatten
    axioms = diagnostic.scan(/depends on axioms:\s*\[([^\]]*)\]/).flatten.flat_map do |names|
      names.split(",").map(&:strip)
    end.uniq
    reported_remaining = reported.dup
    missing = theorem_names.filter_map do |name|
      index = reported_remaining.index do |reported_name|
        reported_name == name || reported_name.end_with?(".#{name}")
      end
      if index
        reported_remaining.delete_at(index)
        nil
      else
        name
      end
    end
    forbidden = axioms - %w[propext Classical.choice Quot.sound]
    # A successful process exit alone is insufficient: Lean can emit a valid
    # prefix of #print output before a later command fails. Require exactly one
    # axiom report per requested theorem and reject any sorry marker anywhere
    # in the generated source or diagnostics.
    status = if process.success? && missing.empty? && reported.length == theorem_names.length &&
               forbidden.empty? && !source.match?(/\bsorry(?:Ax)?\b/) &&
               !diagnostic.match?(/\bsorry(?:Ax)?\b/)
               "lean_checked"
             else
               "unknown"
             end
    result = { "status" => status, "theorem_count" => theorem_names.length,
      "reported_theorem_count" => reported.length,
      "lean_sha256" => Digest::SHA256.hexdigest(source), "axioms" => axioms,
      "unreported_theorems" => missing, "forbidden_axioms" => forbidden,
      "reported_theorem_count_matches" => reported.length == theorem_names.length,
      "exit_code" => process.exitstatus }
    result["diagnostic_excerpt"] = diagnostic[0, 1_200] unless status == "lean_checked"
    result["reported_theorems"] = reported if status != "lean_checked"
    if artifact["domain"] == "transition" && status == "lean_checked"
      steps = RailsFormal::TransitionRules.verify_recorded_steps(artifact)
      components = RailsFormal::TransitionRules.verify_component_evaluators(artifact)
      result["recorded_steps"] = steps.slice("status", "checked", "reason")
      result["component_evaluators"] = components.slice("status", "reason")
      result["status"] = "unknown" unless steps["status"] == "lean_checked" &&
        %w[lean_checked not_applicable].include?(components["status"])
    end
    result
  rescue Errno::ENOENT
    { "status" => "unknown", "reason" => "Lean executable is unavailable" }
  end

  def audit_generated_lean(source, stdout, stderr, process)
    theorem_names = source.scan(/^#print axioms ([A-Za-z0-9_.]+)/).flatten
    diagnostic = "#{stdout}\n#{stderr}"
    reported = diagnostic.scan(/'([^']+)' (?:depends on axioms:|does not depend on any axioms)/).flatten
    axioms = diagnostic.scan(/depends on axioms:\s*\[([^\]]*)\]/).flatten.flat_map do |names|
      names.split(",").map(&:strip)
    end.uniq
    remaining = reported.dup
    missing = theorem_names.filter_map do |name|
      index = remaining.index { |reported_name| reported_name == name || reported_name.end_with?(".#{name}") }
      if index
        remaining.delete_at(index)
        nil
      else
        name
      end
    end
    forbidden = axioms - %w[propext Classical.choice Quot.sound]
    complete = reported.length == theorem_names.length && missing.empty?
    clean = !source.match?(/\bsorry(?:Ax)?\b/) && !diagnostic.match?(/\bsorry(?:Ax)?\b/)
    {
      "status" => process.success? && complete && forbidden.empty? && clean ? "lean_checked" : "unknown",
      "theorem_count" => theorem_names.length,
      "reported_theorem_count" => reported.length,
      "unreported_theorems" => missing,
      "forbidden_axioms" => forbidden,
      "axioms" => axioms
    }
  end

  def cmd_ask(opts, state, _state_path)
    return cmd_verify_contract_graph(opts.merge(input: opts[:contract_graph]), state, _state_path) if opts[:contract_graph]
    return ask_app_report(opts) if opts[:app_report]
    raise ArgumentError, "--class and --method require --app-report" if opts[:klass] || opts[:method]

    if opts[:model_report] || opts[:model]
      allowed = %i[model_report model question_kind input output observed_target source_root]
      unless opts[:model_report] && opts[:model] && opts[:input] && (opts.keys - allowed).empty?
        raise ArgumentError, "use --model-report PATH --model CLASS --input JSON with optional --observed-target save|update|uniqueness_update|committed_update, --question-kind, --output, and --source-root APP"
      end
      raise ArgumentError, "model report missing" unless File.file?(opts[:model_report])

      report_source = File.read(opts[:model_report], encoding: "utf-8")
      provenance = nil
      if opts[:source_root]
        begin
          report_doc = JSON.parse(report_source)
          provenance = RailsFormal::RuntimeSourceManifest.verify_report(
            report_doc, root: File.realpath(opts[:source_root]),
            replay_tool: File.expand_path("replay_model_rules.rb", __dir__),
            replay_library: File.expand_path("../lib/rails_formal/active_record_rule_replay.rb", __dir__)
          )
        rescue SystemCallError, JSON::ParserError => error
          provenance = { "status" => "provenance_stale", "errors" => ["source root or report unavailable: #{error.class}"] }
        end
        unless provenance["status"] == "provenance_verified"
          @exit_code = 1
          return {
            "status" => "evidence_stale",
            "answer" => nil,
            "reason" => "model_report_#{provenance['status']}: #{Array(provenance['errors']).join('; ')}",
            "provenance" => provenance
          }
        end
      end

      answer = RailsFormal::ModelRuleQuery.answer(
        report_source, opts[:model], parse_json_arg(opts[:input], "--input"), opts[:question_kind],
        opts.fetch(:observed_target, "save")
      )
      if provenance && answer.is_a?(Hash)
        answer = answer.merge("source_provenance" => provenance, "provenance" => provenance)
      end
      return answer
    end
    domain_name = opts[:domain] || state["domain"] || "discount"
    active_ids = if domain_name == "discount"
      active_discount_ids(state, trusted_public_key: opts[:approval_public_key])
    else
      Array(state["active_candidate_ids"])
    end

    if opts[:approve_example] || opts[:approved_rule_id] || opts[:decision_kind] == "general_rule_approval" ||
       opts[:approval_record] || opts[:approval_signature]
      return narrow_via_ask(opts, state, domain_name, active_ids)
    end

    input = resolve_query_input(opts, domain_name)
    if input.nil?
      return {
        "schema_version" => 1,
        "kind" => RailsFormal::SpecAnswerabilityGate::KIND,
        "status" => "missing_input",
        "reason" => "provide --input JSON or --price/--rate for discount queries"
      }
    end

    answer = answer_query_for_state(opts, state, domain_name, active_ids, input)
    state["ask_history"] = Array(state["ask_history"]) + [{
      "at" => Time.now.utc.iso8601,
      "kind" => "query",
      "input" => input,
      "status" => answer["status"],
      "artifact_sha256" => Digest::SHA256.hexdigest(JSON.generate(answer))
    }]
    record_stage(state, "ask", answer)
    answer
  end

  def resolve_query_input(opts, domain_name)
    return parse_json_arg(opts[:input], "--input") if opts[:input]

    if domain_name == "discount" && !opts[:price].nil? && !opts[:rate].nil?
      return { "price" => opts[:price], "rate" => opts[:rate] }
    end

    nil
  end

  def load_approval_json_object(value, label)
    return nil if value.nil?

    path = File.expand_path(value)
    content = File.file?(path) ? File.read(path, encoding: "utf-8") : value
    parsed = JSON.parse(content)
    raise ArgumentError, "#{label} must contain a JSON object" unless parsed.is_a?(Hash)

    parsed
  rescue JSON::ParserError => error
    raise ArgumentError, "#{label} is not valid JSON: #{error.message}"
  end

  def approval_failure_status(message, signature_present:)
    return "approval_required" unless signature_present
    return "approval_required" if message.match?(/trusted approval public key or keyring is required/i)

    "approval_rejected"
  end

  def resolve_signed_approval(opts, state, domain_name)
    binding = RailsFormal::ApprovalCli.approval_binding(domain: domain_name, state: state)
    public_key = opts[:approval_public_key]

    if opts[:approval_record]
      record = load_approval_json_object(opts[:approval_record], "--approval-record")
      signature_present = record["signature"].is_a?(Hash)
      expected_fields = { "domain" => domain_name }
      expected_fields["approver"] = opts[:approver].to_s unless opts[:approver].nil?
      expected_fields["rationale"] = opts[:rationale].to_s unless opts[:rationale].nil?
      expected_fields["approved_at"] = opts[:approved_at].to_s unless opts[:approved_at].nil?
      expected_fields["decision_kind"] = opts[:decision_kind].to_s unless opts[:decision_kind].nil?
      expected_fields["approved_rule_id"] = opts[:approved_rule_id] unless opts[:approved_rule_id].nil?
      expected_fields["opened_eval_ids"] = Array(opts[:opened_eval_ids]).map(&:to_s) if opts[:opened_eval_ids]
      expected_fields["approval_id"] = opts[:approval_id].to_s unless opts[:approval_id].nil?
      expected_fields["expires_at"] = opts[:approval_expires_at].to_s unless opts[:approval_expires_at].nil?
      if opts[:approve_example] || !opts[:approved_output].nil?
        input = opts[:approve_example] ? parse_json_arg(opts[:approve_example], "--approve-example") : nil
        expected_fields["approved_example"] = { "input" => input, "output" => opts[:approved_output] }
      end
      begin
        verified = RailsFormal::ApprovalCli.verify_record(
          record,
          public_key: public_key,
          expected_binding: binding,
          expected_fields: expected_fields,
          required_authority: RailsFormal::ApprovalCli::REQUIRED_AUTHORITY,
          subject_scope: domain_name
        )
        { "ok" => true, "record" => verified, "signed_record" => record }
      rescue RailsFormal::ApprovalCli::Invalid => error
        {
          "ok" => false,
          "status" => approval_failure_status(error.message, signature_present: signature_present),
          "reason" => error.message
        }
      end
    else
      approver = opts[:approver].to_s.strip
      rationale = opts[:rationale].to_s.strip
      if approver.empty? || rationale.empty? || AUTO_APPROVERS.include?(approver.downcase)
        return {
          "ok" => false,
          "status" => "approval_required",
          "reason" => "independent human approver and rationale are required; automated or empty approvals are rejected"
        }
      end
      if opts[:approval_signature].nil?
        return {
          "ok" => false,
          "status" => "approval_required",
          "reason" => "externally signed Ed25519 approval is required; unsigned typed CLI metadata is rejected"
        }
      end

      signature = load_approval_json_object(opts[:approval_signature], "--approval-signature")
      decision_kind = opts[:decision_kind] || "single_point_answer"
      approved_input = opts[:approve_example] ? parse_json_arg(opts[:approve_example], "--approve-example") : nil
      approved_input = approved_input.transform_keys(&:to_s) if approved_input.is_a?(Hash)
      record = RailsFormal::ApprovalCli.build_record(
        approver: opts[:approver],
        rationale: opts[:rationale],
        approved_at: opts[:approved_at] || Time.now.utc.iso8601,
        decision_kind: decision_kind,
        domain: domain_name,
        subject_binding: binding,
        approved_input: approved_input,
        approved_output: opts[:approved_output],
        approved_rule_id: opts[:approved_rule_id],
        opened_eval_ids: opts[:opened_eval_ids] || [],
        approval_id: opts[:approval_id],
        expires_at: opts[:approval_expires_at]
      )
      begin
        verified = RailsFormal::ApprovalCli.verify_detached(
          record,
          signature: signature,
          public_key: public_key,
          expected_binding: binding,
          required_authority: RailsFormal::ApprovalCli::REQUIRED_AUTHORITY,
          subject_scope: domain_name
        )
        { "ok" => true, "record" => verified, "signed_record" => record.merge("signature" => signature) }
      rescue RailsFormal::ApprovalCli::Invalid => error
        {
          "ok" => false,
          "status" => approval_failure_status(error.message, signature_present: true),
          "reason" => error.message
        }
      end
    end
  end

  def narrow_via_ask(opts, state, domain_name, active_ids)
    if RULE_FAMILIES.key?(domain_name)
      return { "status" => "unsupported", "approval_verified" => false, "reason" => "Approval of inferred rules is not supported." }
    end
    resolved = resolve_signed_approval(opts, state, domain_name)
    unless resolved["ok"]
      return {
        "schema_version" => 1,
        "kind" => "rails_formal_spec_narrowing",
        "status" => resolved["status"],
        "reason" => resolved["reason"],
        "approval_verified" => false,
        "surviving_candidate_ids" => active_ids
      }
    end

    approval = resolved["record"]
    decision_kind = approval["decision_kind"].to_s
    unless %w[single_point_answer general_rule_approval].include?(decision_kind)
      raise ArgumentError, "--decision-kind must be single_point_answer or general_rule_approval"
    end

    candidates = active_ids.filter_map { |id| discount_candidate(id) }
    raise ArgumentError, "no evaluable discount candidates in state" if candidates.empty?

    approved_example = approval["approved_example"]
    approved_input = approved_example.is_a?(Hash) ? approved_example["input"] : nil
    approved_output = approved_example.is_a?(Hash) ? approved_example["output"] : nil
    if decision_kind == "single_point_answer"
      approved_input = approved_input.transform_keys(&:to_s) if approved_input.is_a?(Hash)
      raise ArgumentError, "--approve-example JSON object is required" unless approved_input.is_a?(Hash)
      raise ArgumentError, "--approved-output INTEGER is required" if approved_output.nil?
    end
    approved_rule_id = approval["approved_rule_id"]

    opened_ids = Array(approval["opened_eval_ids"])
    if approved_input && opened_ids.empty?
      opened_ids = ["approved_example:price=#{approved_input['price']},rate=#{approved_input['rate']}"]
    end

    narrowing = RailsFormal::UnderspecifiedSemanticsExtractor.narrow_candidates(
      candidates: candidates,
      decision_kind: decision_kind,
      approved_input: approved_input,
      approved_output: approved_output,
      approved_rule_id: approved_rule_id,
      opened_eval_ids: opened_ids
    )

    result = narrowing.merge(
      "schema_version" => 1,
      "kind" => "rails_formal_spec_narrowing",
      "status" => "candidates_narrowed",
      "domain" => domain_name,
      "prior_surviving_candidate_ids" => active_ids,
      "approval_record" => approval,
      "signed_approval_record" => resolved["signed_record"],
      "approval_verified" => true,
      "approval_verification" => {
        "verified" => true,
        "method" => "ed25519_detached_signature",
        "external_signature" => approval["external_signature"]
      },
      "approved_example" => approved_input ? { "input" => approved_input, "output" => approved_output } : nil,
      "single_point_vs_general_rule" => decision_kind
    )

    state["active_candidate_ids"] = narrowing["surviving_candidate_ids"]
    state["narrowing"] = result
    state["approval_history"] = Array(state["approval_history"]) + [{
      "at" => Time.now.utc.iso8601,
      "approval_record" => approval,
      "decision_kind" => decision_kind,
      "approved_example" => result["approved_example"],
      "approved_rule_id" => approved_rule_id,
      "surviving_candidate_ids" => narrowing["surviving_candidate_ids"],
      "rejected_candidates" => narrowing["rejected_candidates"],
      "general_rule_normatively_approved" => narrowing["general_rule_normatively_approved"],
      "excluded_from_future_holdout_eval" => narrowing["excluded_from_future_holdout_eval"]
    }]
    state["ask_history"] = Array(state["ask_history"]) + [{
      "at" => Time.now.utc.iso8601,
      "kind" => "narrowing",
      "decision_kind" => decision_kind,
      "approved_example" => result["approved_example"],
      "surviving_candidate_ids" => narrowing["surviving_candidate_ids"]
    }]
    record_stage(state, "ask", result)
    result
  end

  def answer_query_for_state(opts, state, domain_name, active_ids, input)
    family = RULE_FAMILIES[domain_name]
    artifact = if %w[prefix exclude_prefix substring exclude_substring].include?(domain_name)
                 inferred_string_artifact(state)
               elsif family
                 inferred_artifact(state)
               end
    amount_artifact = verified_amount_candidate_artifact(state) if domain_name == "amount"
    numeric_range_artifact = verified_numeric_range_candidate_artifact(state) if domain_name == "numeric_range"
    if artifact && artifact["status"] == "contradictory_expectations"
      return RailsFormal::SpecAnswerabilityGate.build_response(
        status: "contradictory", answer: nil, guarantee_scope: [], evidence: artifact["contradiction_subset"],
        out_of_scope: [], minimal_check_needed: "Resolve conflicting outputs for the same input."
      )
    end
    candidate_artifact_tampered = domain_name == "discount" &&
                                  state.dig("stages", "generalize", "status") == "candidates_generated" &&
                                  state.dig("stages", "generalize", "artifact").is_a?(Hash) &&
                                  state.dig("stages", "generalize", "artifact_sha256") !=
                                    Digest::SHA256.hexdigest(JSON.generate(state.dig("stages", "generalize", "artifact")))
    candidates =
      if domain_name == "numeric_range" && numeric_range_artifact
        Array(numeric_range_artifact["candidates"]).filter_map do |candidate|
          next unless active_ids.include?(candidate["candidate_id"])

          range = candidate.fetch("range")
          {
            "id" => candidate.fetch("candidate_id"),
            "evidence_ids" => candidate.fetch("evidence_ids"),
            "eval" => ->(value) do
              rational = value.is_a?(Array) && value.length == 2 ? Rational(*value) : value
              RailsFormal::SpecCandidateGenerator.rational_range_accepts?(range, rational)
            end
          }
        end
      elsif %w[prefix exclude_prefix substring exclude_substring].include?(domain_name) && artifact
        family.evaluators(artifact)
      elsif family
        family.evaluators(artifact)
      elsif domain_name == "discount" && candidate_artifact_tampered
        []
      elsif domain_name == "discount"
        active_ids.filter_map { |id| discount_candidate(id) }
      else
        amount_candidates(state)
      end

    if candidates.empty?
      if candidate_artifact_tampered
        return RailsFormal::SpecAnswerabilityGate.build_response(
          status: "underspecified", answer: nil, guarantee_scope: [], evidence: [],
          out_of_scope: ["candidate_artifact_digest_stale", "signed_approval_not_applied"],
          minimal_check_needed: "Regenerate the candidate artifact and obtain approval bound to its current digest."
        )
      end
      return RailsFormal::SpecAnswerabilityGate.build_response(
        status: "unsupported",
        answer: nil,
        guarantee_scope: [],
        evidence: [],
        out_of_scope: ["unregistered_candidate_evaluator"],
        minimal_check_needed: "Register a typed evaluator for the active candidate IDs before answering."
      )
    end

    precondition_fn =
      if family
        ->(value) { family.applicable?(artifact, value) }
      elsif domain_name == "discount"
        lambda do |value|
          value.is_a?(Hash) &&
            value["price"].is_a?(Integer) && value["price"] >= 0 &&
            value["rate"].is_a?(Integer) && value["rate"] >= 0 && value["rate"] <= 100
        end
      elsif domain_name == "numeric_range"
        ->(value) do
          RailsFormal::SpecCandidateGenerator.finite_rational(value) != nil ||
            (value.is_a?(Array) && value.length == 2 && value.all? { |part| part.is_a?(Integer) } && value[1].positive?)
        end
      else
        ->(value) { value.is_a?(Integer) }
      end

    narrowing = state["narrowing"]
    recorded_digests = state["digests"].slice(*FRESHNESS_KEYS)
    fresh_current = current_digests(state).slice(*FRESHNESS_KEYS)
    correspond_fresh = verified_correspondence_current?(state)

    if domain_name == "discount"
      target = "discounted_price"
      exclusions = %w[non_integer_or_negative_price rate_outside_0_100]
      evidence_ids = [
        "Rails.UnderspecifiedSemantics.discount_candidates_both_include_g1_training_example",
        "Rails.UnderspecifiedSemantics.discount_candidates_differ_at_101_10"
      ]
      lean_theorems = Array(state.dig("stages", "subsumption", "artifact", "theorem_names"))
      evidence_ids.concat(lean_theorems.map { |name| "Rails.UnderspecifiedSemantics.#{name}" })
    else
      if domain_name == "numeric_range"
        target = "return_value_in_specified_range"
        exclusions = ["non_numeric_or_non_finite_return"]
        evidence_ids = candidates.flat_map { |candidate| candidate["evidence_ids"] }
      else
      output_interpretation = artifact && artifact["output_interpretation"]
      target = if output_interpretation == "non_nil_predicate"
                 "return_value_is_non_nil"
               elsif output_interpretation == "truthy_predicate"
                 "return_value_is_truthy"
               elsif output_interpretation == "empty_predicate"
                 "return_value_is_empty"
               elsif output_interpretation == "frozen_predicate"
                 "return_value_is_frozen"
               elsif output_interpretation == "exist_predicate"
                 "return_value_exists"
               elsif output_interpretation == "instance_of_predicate"
                 "return_value_is_instance_of"
               elsif output_interpretation == "kind_of_predicate"
                 "return_value_is_kind_of"
               elsif output_interpretation == "cover_predicate"
                 "return_value_covers_integer"
               elsif output_interpretation == "respond_to_predicate"
                 "return_value_responds_to_method"
               else
                 "return_value"
               end
      exclusions = family ? ["wrong_arity_or_argument_types", "outside_fitted_family"] : ["non_integer_amount"]
      evidence_ids = candidates.flat_map { |candidate| candidate["evidence_ids"] }
      end
    end

    bundle = {
      "status" => artifact.is_a?(Hash) ? artifact["status"] : nil,
      "holdout_evaluation" => artifact.is_a?(Hash) ? artifact["holdout_evaluation"] : nil,
      "holdout_inconclusive_candidate_ids" => artifact.is_a?(Hash) ? artifact["holdout_inconclusive_candidate_ids"] : [],
      "covered_observed_targets" => [target],
      "out_of_scope" => exclusions + ["general_business_norm_without_general_rule_approval"],
      "evidence_ids" => evidence_ids.uniq,
      "normative_approved" => !family && !!(narrowing && narrowing["general_rule_normatively_approved"] == true),
      "impl_correspondence_verified" => !family && !!correspond_fresh,
      "output_unique_proved" => (candidates.length == 1),
      "precondition_fn" => precondition_fn,
      "candidates" => candidates,
      "artifact_digests" => recorded_digests,
      "tcb" => [
        "Prism AST extractor",
        "CRuby runtime",
        "Lean theorem checks formalized expectation inclusion only"
      ]
    }
    if amount_artifact
      active_rows = active_ids.filter_map do |candidate_id|
        Array(amount_artifact["candidates"]).find { |candidate| candidate["candidate_id"] == candidate_id }
      end
      bundle["ambiguity"] = RailsFormal::SpecCandidateGenerator.candidate_set_ambiguity(active_rows)
    elsif family && artifact.is_a?(Hash) && artifact["ambiguity"].is_a?(Hash)
      bundle["ambiguity"] = artifact["ambiguity"]
    end
    if domain_name == "numeric_range" && numeric_range_artifact
      bundle["point_observations"] = numeric_range_artifact.fetch("training_examples_checked").map do |row|
        { "input" => row.fetch("observed_return_value"), "output" => row.fetch("output"),
          "observation_id" => row.fetch("evidence_id") }
      end
      groups = bundle["point_observations"].group_by { |row| row["input"] }
      bundle["point_observations"] = groups.values.select { |rows| rows.map { |row| row["output"] }.uniq.length == 1 }.flatten(1)
    elsif family
      bundle["point_observations"] = artifact["training_examples_checked"].filter_map do |row|
        next if row["evidence_id"].start_with?("training_example[", "extra_example")
        row.merge("observation_id" => row["evidence_id"], "output" => row.fetch("observed", row["output"]))
      end
      if CONSTRAINT_DOMAINS.include?(domain_name)
        groups = bundle["point_observations"].group_by { |row| row["input"] }
        bundle["point_observations"] = groups.values.select { |rows| rows.map { |r| r["output"] }.uniq.size == 1 }.flatten(1)
      end
    end
    extract_artifact = state.dig("stages", "extract", "artifact")
    if extract_artifact.is_a?(Hash) && extract_artifact.dig("runtime_probe", "observer_complete") == true
      extracted_observations = Array(extract_artifact["expectations"]).filter_map do |expectation|
        next unless expectation.is_a?(Hash) && expectation["extraction_status"] == "extracted" &&
                    expectation["execution_status"] == "passed" && expectation["runtime_match_status"] == "matched"
        next unless expectation["observed_value"].is_a?(String) || expectation.key?("observed_value")

        args = expectation.dig("operation", "args")
        observation_id = expectation["expectation_id"]
        next unless args.is_a?(Array) && observation_id.is_a?(String) && !observation_id.empty?

        { "input" => args, "output" => expectation["observed_value"], "observation_id" => observation_id }
      end
      existing_ids = Array(bundle["point_observations"]).filter_map { |row| row["observation_id"] if row.is_a?(Hash) }
      bundle["point_observations"] = Array(bundle["point_observations"]) +
                                     extracted_observations.reject { |row| existing_ids.include?(row["observation_id"]) }
    end
    bundle["proof_search_status"] = opts[:proof_search_status] if opts[:proof_search_status]

    normative_approval_context = if domain_name == "discount" && opts[:approval_public_key] &&
                                    state.dig("stages", "generalize", "status") == "candidates_generated" &&
                                    narrowing.is_a?(Hash) && narrowing["approval_verified"] == true
                                   {
                                     "state" => state,
                                     "domain" => domain_name,
                                     "public_key" => opts[:approval_public_key],
                                     "record" => narrowing["signed_approval_record"] || narrowing["approval_record"]
                                   }
                                 end

    query = {
      "question_kind" => opts[:question_kind],
      "observed_target" => opts[:observed_target] || target,
      "input" => input
    }
    response = RailsFormal::SpecAnswerabilityGate.answer_query(
      query: query,
      spec_bundle: bundle,
      current_digests: recorded_digests.empty? ? nil : fresh_current,
      normative_approval_context: normative_approval_context
    )

    response = response.merge(
      "domain" => domain_name,
      "question_kind" => opts[:question_kind],
      "observed_target" => opts[:observed_target] || target,
      "input" => input,
      "surviving_candidate_ids" => active_ids,
      "candidate_outputs" => %w[proof_search_unknown unsupported evidence_stale evidence_freshness_unknown].include?(response["status"]) ? [] : candidates.map do |cand|
        { "candidate_id" => cand["id"], "output" => cand["eval"].call(input),
          "output_interpretation" => cand["output_interpretation"] || output_interpretation }.compact
      end
    )
    response["answer_interpretation"] = output_interpretation if output_interpretation

    if domain_name == "affine_bounds"
      response["assumption"] = "output = slope * input[0] + intercept with integer coefficients"
    end
    if domain_name == "bounds" && !%w[unsupported evidence_stale evidence_freshness_unknown proof_search_unknown].include?(response["status"])
      response["output_interval"] = artifact.fetch("intervals").find { |row| row["input"] == input }
    end
    if domain_name == "discount" &&
       response["status"] == "underspecified" &&
       response["distinguishing_example"].is_a?(Hash) &&
       input.is_a?(Hash) && input["price"].is_a?(Integer) && input["rate"].is_a?(Integer)
      out_a = discount_candidate_eval("discount_A_floor_after").call(input)
      out_b = discount_candidate_eval("discount_B_floor_discount").call(input)
      clarification = RailsFormal::UnderspecifiedSemanticsExtractor.format_discount_clarification(
        price: input["price"],
        rate: input["rate"],
        output_a: out_a,
        output_b: out_b
      )
      response = response.merge(
        "clarification_prompt_ja" => clarification,
        "clarification" => clarification
      )
    end
    response
  end

  def cmd_correspond(opts, state, _state_path)
    domain_name = opts[:domain] || state["domain"] || "discount"
    if RULE_FAMILIES.key?(domain_name)
      result = RailsFormal::GeneratedRuleReplay.run(inferred_artifact(state), opts, RULE_FAMILIES.fetch(domain_name))
      record_digest(state, "source_sha256", opts[:impl_file]) if result["source_sha256"]
      record_stage(state, "correspond", result)
      return result
    end
    if domain_name == "discount"
      correspond_discount(opts, state)
    else
      correspond_amount(opts, state)
    end
  end

  def load_implementation(path, class_name)
    absolute = File.expand_path(path)
    raise ArgumentError, "implementation file does not exist: #{absolute}" unless File.file?(absolute)

    short = class_name.to_s.split("::").last
    if short && Object.const_defined?(short, false)
      Object.send(:remove_const, short)
    end
    load absolute
    Object.const_get(class_name)
  end

  def correspond_discount(opts, state)
    active_ids = active_discount_ids(state, trusted_public_key: opts[:approval_public_key])
    if active_ids.length != 1
      result = {
        "schema_version" => 1,
        "kind" => RailsFormal::ImplSpecCorrespondence::KIND,
        "status" => "blocked_underspecified",
        "diagnosis" => "specification_not_unique",
        "surviving_candidate_ids" => active_ids,
        "minimal_check_needed" => "Narrow surviving candidates with an independently approved example before verifying implementation correspondence."
      }
      record_stage(state, "correspond", result)
      return result
    end

    candidate_id = active_ids.first
    candidate = discount_candidate(candidate_id)
    raise ArgumentError, "unknown discount candidate id: #{candidate_id}" unless candidate

    impl_file = opts[:impl_file] || DISCOUNT_IMPL_FIXTURE
    klass = opts[:impl_class] || "DiscountPricing"
    method_name = opts[:impl_method] || "discounted_price"
    klass_obj = load_implementation(impl_file, klass)
    impl_fn = lambda do |input|
      klass_obj.public_send(method_name, input["price"], input["rate"])
    end
    spec_fn = candidate["eval"]

    source = File.read(File.expand_path(impl_file), encoding: "utf-8")
    ast_info = RailsFormal::ImplSpecCorrespondence.extract_symbol_constant_from_source(
      source, constant_name: "ROUNDING_MODE"
    )

    approved_example = state.dig("narrowing", "approved_example")
    probes = [
      { "price" => 100, "rate" => 10 },
      { "price" => 101, "rate" => 10 },
      { "price" => 0, "rate" => 0 },
      { "price" => 100, "rate" => 0 },
      { "price" => 100, "rate" => 100 },
      { "price" => 1, "rate" => 1 },
      { "price" => 101, "rate" => 0 },
      { "price" => 999, "rate" => 37 }
    ]
    probes.unshift(approved_example["input"]) if approved_example && approved_example["input"]
    probes = probes.uniq

    norm_checks = []
    if approved_example && approved_example["input"]
      norm_checks << { "input" => approved_example["input"], "expected" => approved_example["output"] }
    end

    verified = RailsFormal::ImplSpecCorrespondence.verify_generic(
      source_path: impl_file,
      domain: DISCOUNT_DOMAIN,
      impl_fn: impl_fn,
      spec_fn: spec_fn,
      spec_approved: !!(state["narrowing"] && state["narrowing"]["approval_record"]),
      boundary_probes: probes,
      independent_norm_checks: norm_checks,
      seed: opts[:seed],
      trials: opts[:trials],
      ast_info: ast_info
    )

    ast_mode = ast_info["symbol"]
    result = verified.merge(
      "domain" => "discount",
      "status" => verified["impl_matches_spec_on_pbt_and_boundaries"] ? "correspondence_verified" : "impl_violation_detected",
      "spec_candidate_id" => candidate_id,
      "spec_formula" => candidate["formula"],
      "approved_example" => approved_example,
      "implementation_file" => File.expand_path(impl_file),
      "implementation_class" => klass,
      "implementation_method" => method_name,
      "ast_mode_matches_candidate" =>
        if ast_mode.nil?
          nil
        else
          (candidate_id == "discount_A_floor_after" && ast_mode == "floor_after") ||
            (candidate_id == "discount_B_floor_discount" && ast_mode == "floor_discount")
        end,
      "invalidates_prior_correspondence" => !verified["impl_matches_spec_on_pbt_and_boundaries"]
    )

    record_digest(state, "source_sha256", impl_file)
    record_stage(state, "correspond", result, "source_path" => File.expand_path(impl_file))
    result
  end

  def correspond_amount(opts, state)
    if opts[:spec_min].nil? || opts[:spec_max].nil?
      result = {
        "schema_version" => 1,
        "kind" => RailsFormal::ImplSpecCorrespondence::KIND,
        "status" => "needs_spec_bounds",
        "reason" => "amount-domain correspondence requires --spec-min and --spec-max (or use --domain discount)"
      }
      record_stage(state, "correspond", result)
      return result
    end

    impl_file = opts[:impl_file] || File.join(REPO_ROOT, "test", "fixtures", "rspec_expectation_extractor", "amount_approval_rule.rb")
    klass = opts[:impl_class] || "NeutralAmountApprovalRule"
    method_name = opts[:impl_method] || "approvable?"
    klass_obj = load_implementation(impl_file, klass)
    min = opts[:spec_min]
    max = opts[:spec_max]
    result = RailsFormal::ImplSpecCorrespondence.verify(
      source_path: impl_file,
      impl_fn: ->(x) { klass_obj.public_send(method_name, x) },
      spec_fn: ->(x) { x >= min && x <= max },
      spec_approved: true,
      seed: opts[:seed] * 1_000_003,
      trials: opts[:trials]
    )
    record_digest(state, "source_sha256", impl_file)
    record_stage(state, "correspond", result, "source_path" => File.expand_path(impl_file))
    result
  end

  def cmd_diff(opts, state, _state_path)
    impl_changed = opts[:impl_changed]
    if impl_changed.nil? && !opts[:spec_changed] && !opts[:test_changed]
      impl_changed = true
    end
    approval = parse_json_arg(opts[:spec_approval], "--spec-approval") if opts[:spec_approval]
    result = RailsFormal::SpecChangeSupport.analyze_pr_impact(
      impl_changed: impl_changed == true,
      spec_changed: opts[:spec_changed],
      test_changed: opts[:test_changed],
      spec_approval_record: approval,
      auto_rewrite_expectations_requested: opts[:auto_rewrite]
    )
    record_stage(state, "diff", result)
    result
  end

  def cmd_reverify(opts, state, _state_path)
    if opts[:state].nil? && opts[:recorded_digests].nil? && opts[:current_digests].nil? && opts[:from].nil?
      return RailsFormal::SpecAnswerabilityGate.check_freshness(
        recorded_digests: { "source_sha256" => "old" },
        current_digests: { "source_sha256" => "new" }
      )
    end

    if opts[:recorded_digests] && opts[:current_digests]
      recorded = parse_json_arg(opts[:recorded_digests], "--recorded-digests")
      current = parse_json_arg(opts[:current_digests], "--current-digests")
      return RailsFormal::SpecAnswerabilityGate.check_freshness(
        recorded_digests: recorded,
        current_digests: current
      )
    end

    if opts[:from] && !STAGE_ORDER.include?(opts[:from])
      raise ArgumentError, "--from must be one of #{STAGE_ORDER.join(', ')}"
    end

    recorded = state["digests"]
    current = current_digests(state)
    stale = recorded.keys.select { |key| recorded[key] != current[key] }
    missing_sources = recorded.keys - current.keys

    affected = []
    affected << "generalize" if stale.any? { |k| %w[spec_sha256 test_sha256].include?(k) }
    affected << "correspond" if stale.any? { |k| %w[source_sha256 spec_sha256].include?(k) }
    affected << "ask" unless stale.empty?
    affected.uniq!

    if opts[:from]
      start_index = STAGE_ORDER.index(opts[:from])
      order_invalidated = STAGE_ORDER[start_index..].select { |stage| state["stages"].key?(stage) }
      order_invalidated.each do |stage|
        state["stages"][stage]["status"] = "invalidated"
        state["stages"][stage]["invalidated_at"] = Time.now.utc.iso8601
      end
      affected = (affected + order_invalidated).uniq
    elsif stale.any?
      affected.each do |stage|
        next unless state["stages"].key?(stage)

        state["stages"][stage]["status"] = "invalidated"
        state["stages"][stage]["invalidated_at"] = Time.now.utc.iso8601
      end
    end

    result = {
      "schema_version" => 1,
      "kind" => "rails_formal_workflow_reverification",
      "status" => (stale.empty? && opts[:from].nil?) ? "fresh" : "stale_or_invalidated",
      "fresh" => stale.empty? && opts[:from].nil?,
      "stale_artifacts" => stale,
      "missing_digest_sources" => missing_sources,
      "recorded_digests" => recorded,
      "current_digests" => current,
      "invalidated_stages" => affected,
      "invalidate_from" => opts[:from],
      "checked_at" => Time.now.utc.iso8601
    }

    if stale.any? || opts[:from]
      state["invalidations"] = Array(state["invalidations"]) + [{
        "at" => Time.now.utc.iso8601,
        "stale_artifacts" => stale,
        "invalidated_stages" => affected,
        "invalidate_from" => opts[:from]
      }]
    end
    record_stage(state, "reverify", result)
    result
  end
end

exit SpecWorkflowCli.run(ARGV) if $PROGRAM_NAME == __FILE__
