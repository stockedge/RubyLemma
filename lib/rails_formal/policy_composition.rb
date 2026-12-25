# frozen_string_literal: true

require "digest"
require "json"
require_relative "policy_certificate"

module RailsFormal
  # AXON-02: composition of Policy IR normalization and Ruby target AST
  # conversion certificates, plus evidence invalidation on intermediate
  # artifact changes.
  #
  # `check_document` independently checks each stage document from its bound
  # input/output ASTs and digests, then composes them only when the recorded
  # intermediate artifact matches exactly, the semantics versions chain, the
  # observation maps compose without dropping an item, every proof is a kernel
  # theorem (never finite tests only), and the relation direction is not
  # upgraded from one-way refinement to equivalence.
  #
  # Cross-stage axioms, assumptions, and external dependencies are propagated
  # transitively into the final report.  `invalidate_evidence` re-evaluates an
  # evidence bundle after artifact digests change: evidence whose input/output
  # digest changed or which depends on invalidated evidence is invalidated,
  # while independent branches with unchanged artifacts remain reusable.
  module PolicyComposition
    PC = PolicyCertificate
    PE = PolicyExpression

    REPOSITORY_ROOT = File.expand_path("../..", __dir__)
    SCHEMA_VERSION = 1
    STAGE_KIND = "axon_policy_stage_certificate"
    PATH_KIND = "axon_policy_composition_path"
    CHECK_KIND = "axon_policy_composition_check"
    BUNDLE_KIND = "axon_evidence_bundle"
    INVALIDATION_KIND = "axon_evidence_invalidation_report"
    STAGE_IDS = %w[policy_ir_normalize ruby_ast_convert].freeze
    RELATION_DIRECTIONS = %w[equiv forward_refinement].freeze
    STANDARD_AXIOMS = PC::STANDARD_AXIOMS
    LEAN_TIMEOUT_SECONDS = Integer(ENV.fetch("LEAN_TIMEOUT_SECONDS", "180"))
    BASE_STAGE_KEYS = %w[
      schema_version kind stage_id input_ast output_ast type_env
      preconditions postconditions semantics observation_map
      relation_direction input_sha256 output_sha256 proof
    ].freeze
    STAGE_KEYS = (BASE_STAGE_KEYS + %w[translation_certificate]).freeze
    PROOF_KEYS = %w[
      system theorem theorem_type basis axioms assumptions
      external_dependencies
    ].freeze
    PROOF_BASIS_KERNEL = "kernel_theorem"
    FINITE_EVIDENCE_BASIS = %w[
      finite_tests finite_observations test_only empirical finite_examples
    ].freeze

    SEMANTICS = {
      "policy_ir_normalize" => {
        "source_version" => "rails.policy_expression.boolean.v1",
        "target_version" => "rails.policy_expression.boolean.normalized.v1"
      },
      "ruby_ast_convert" => {
        "source_version" => "rails.policy_expression.boolean.normalized.v1",
        "target_version" => "rails.policy_translation.target_expr.boolean.v1"
      }
    }.freeze

    PRECONDITIONS = {
      "policy_ir_normalize" => [
        {
          "id" => "boolean_fragment",
          "description" => "input is Boolean var/lit/not/short-circuit-and/short-circuit-or"
        },
        {
          "id" => "eligible_environment",
          "description" => "types.valid = true and EnvCompatible env types.toVarTypes"
        }
      ],
      "ruby_ast_convert" => [
        {
          "id" => "normalized_boolean_fragment",
          "description" => "input is the normalized Boolean fragment produced by policy_ir_normalize"
        },
        {
          "id" => "eligible_environment",
          "description" => "types.valid = true and EnvCompatible env types.toVarTypes"
        }
      ]
    }.freeze

    POSTCONDITIONS = {
      "policy_ir_normalize" => [
        {
          "id" => "semantic_equivalence",
          "description" => "evalBool env input = evalBool env normalize(input) for every eligible environment"
        },
        {
          "id" => "double_negation_normal_form",
          "description" => "output contains no adjacent not(not x) in the Boolean fragment"
        }
      ],
      "ruby_ast_convert" => [
        {
          "id" => "boolean_observation_preserved",
          "description" => "exists b, evalBool env normalized = some b and targetEvalBool (targetEnvOf env) output = some b"
        }
      ]
    }.freeze

    OBSERVATION_MAPS = {
      "policy_ir_normalize" => {
        "source" => %w[policy_ir.bool.value policy_ir.bool.definedness],
        "target" => %w[policy_ir_normalized.bool.value policy_ir_normalized.bool.definedness],
        "pairs" => [
          { "source" => "policy_ir.bool.value", "target" => "policy_ir_normalized.bool.value" },
          { "source" => "policy_ir.bool.definedness", "target" => "policy_ir_normalized.bool.definedness" }
        ]
      },
      "ruby_ast_convert" => {
        "source" => %w[policy_ir_normalized.bool.value policy_ir_normalized.bool.definedness],
        "target" => %w[ruby_ast.bool.value ruby_ast.bool.definedness],
        "pairs" => [
          { "source" => "policy_ir_normalized.bool.value", "target" => "ruby_ast.bool.value" },
          { "source" => "policy_ir_normalized.bool.definedness", "target" => "ruby_ast.bool.definedness" }
        ]
      }
    }.freeze

    THEOREM_TYPES = {
      "Rails.PolicyComposition.normalize_evalBool" =>
        "(env : Rails.PolicyExpression.Env) (expression : Rails.PolicyExpression.Expr) : " \
        "Rails.PolicyExpression.evalBool env (normalize expression) = " \
        "Rails.PolicyExpression.evalBool env expression",
      "Rails.PolicyCertificate.check_sound_eq" =>
        "(types : Rails.PolicyCertificate.TypeEnv) (input : Rails.PolicyExpression.Expr) " \
        "(output : Rails.PolicyExpression.TargetExpr) (cert : Rails.PolicyCertificate.Certificate) " \
        "(hcheck : Rails.PolicyCertificate.check types input output cert = true) " \
        "(env : Rails.PolicyExpression.Env) " \
        "(heligible : Rails.PolicyCertificate.EligibleEnv types env) : " \
        "Rails.PolicyExpression.evalBool env input = " \
        "Rails.PolicyCertificate.targetEvalBool (Rails.PolicyExpression.targetEnvOf env) output",
      "Rails.PolicyComposition.check_sound_forward" =>
        "(types : Rails.PolicyCertificate.TypeEnv) (input : Rails.PolicyExpression.Expr) " \
        "(output : Rails.PolicyExpression.TargetExpr) (cert : Rails.PolicyCertificate.Certificate) " \
        "(hcheck : Rails.PolicyCertificate.check types input output cert = true) " \
        "(env : Rails.PolicyExpression.Env) " \
        "(heligible : Rails.PolicyCertificate.EligibleEnv types env) (b : Bool) : " \
        "Rails.PolicyCertificate.targetEvalBool (Rails.PolicyExpression.targetEnvOf env) output = some b -> " \
        "Rails.PolicyExpression.evalBool env input = some b"
    }.freeze

    THEOREM_RULES = {
      "policy_ir_normalize" => {
        "equiv" => {
          "theorem" => "Rails.PolicyComposition.normalize_evalBool"
        },
        "forward_refinement" => {
          "theorem" => "Rails.PolicyComposition.normalize_evalBool"
        }
      },
      "ruby_ast_convert" => {
        "equiv" => {
          "theorem" => "Rails.PolicyCertificate.check_sound_eq"
        },
        "forward_refinement" => {
          "theorem" => "Rails.PolicyComposition.check_sound_forward"
        }
      }
    }.freeze

    ONE_WAY_THEOREMS = %w[Rails.PolicyComposition.check_sound_forward].freeze

    class CheckError < StandardError
      attr_reader :reason

      def initialize(reason, detail)
        @reason = reason
        super(detail)
      end
    end

    module_function

    # ---- Strict schema helpers -----------------------------------------------------------

    def validate_object!(value, allowed_keys:, context:, required_keys: allowed_keys)
      PC.validate_object!(value, allowed_keys: allowed_keys, context: context,
                                 required_keys: required_keys)
    end

    def require_string!(value, context)
      unless value.is_a?(String) && !value.empty?
        raise CheckError.new("invalid_schema", "#{context} must be a non-empty string")
      end

      value
    end

    def require_sha256!(value, context)
      unless value.is_a?(String) && value.match?(/\A[0-9a-f]{64}\z/)
        raise CheckError.new("invalid_schema", "#{context} must be a 64-character lowercase SHA-256 digest")
      end

      value
    end

    def decode_string_list!(value, context, allow_empty: true)
      unless value.is_a?(Array)
        raise CheckError.new("invalid_schema", "#{context} must be an array")
      end
      if !allow_empty && value.empty?
        raise CheckError.new("invalid_schema", "#{context} must not be empty")
      end
      unless value.all? { |entry| entry.is_a?(String) && !entry.empty? }
        raise CheckError.new("invalid_schema", "#{context} entries must be non-empty strings")
      end

      value.dup
    end

    def decode_conditions!(value, context)
      unless value.is_a?(Array) && !value.empty?
        raise CheckError.new("invalid_schema", "#{context} must be a non-empty array")
      end

      value.each_with_index.map do |entry, index|
        validate_object!(entry, allowed_keys: %w[id description],
                                context: "#{context}[#{index}]")
        {
          "id" => require_string!(entry["id"], "#{context}[#{index}].id"),
          "description" => require_string!(entry["description"], "#{context}[#{index}].description")
        }
      end
    end

    def decode_semantics!(value, context)
      validate_object!(value, allowed_keys: %w[source_version target_version], context: context)
      {
        "source_version" => require_string!(value["source_version"], "#{context}.source_version"),
        "target_version" => require_string!(value["target_version"], "#{context}.target_version")
      }
    end

    def decode_observation_map!(value, context)
      validate_object!(value, allowed_keys: %w[source target pairs], context: context)
      sources = decode_string_list!(value["source"], "#{context}.source", allow_empty: false)
      targets = decode_string_list!(value["target"], "#{context}.target", allow_empty: false)
      unless value["pairs"].is_a?(Array) && !value["pairs"].empty?
        raise CheckError.new("invalid_schema", "#{context}.pairs must be a non-empty array")
      end

      pairs = value["pairs"].each_with_index.map do |pair, index|
        validate_object!(pair, allowed_keys: %w[source target], context: "#{context}.pairs[#{index}]")
        {
          "source" => require_string!(pair["source"], "#{context}.pairs[#{index}].source"),
          "target" => require_string!(pair["target"], "#{context}.pairs[#{index}].target")
        }
      end
      if pairs.map { |pair| pair["source"] }.uniq.length != pairs.length
        raise CheckError.new("invalid_observation_map", "#{context} has duplicate source mapping")
      end
      unless pairs.map { |pair| pair["source"] } == sources
        raise CheckError.new("invalid_observation_map", "#{context}.source does not match pair sources")
      end
      unless pairs.map { |pair| pair["target"] } == targets
        raise CheckError.new("invalid_observation_map", "#{context}.target does not match pair targets")
      end

      { "source" => sources, "target" => targets, "pairs" => pairs }
    end

    def decode_proof!(value, context)
      validate_object!(value, allowed_keys: PROOF_KEYS, context: context)
      {
        "system" => require_string!(value["system"], "#{context}.system"),
        "theorem" => require_string!(value["theorem"], "#{context}.theorem"),
        "theorem_type" => require_string!(value["theorem_type"], "#{context}.theorem_type"),
        "basis" => require_string!(value["basis"], "#{context}.basis"),
        "axioms" => decode_string_list!(value["axioms"], "#{context}.axioms"),
        "assumptions" => decode_string_list!(value["assumptions"], "#{context}.assumptions"),
        "external_dependencies" =>
          decode_string_list!(value["external_dependencies"], "#{context}.external_dependencies")
      }
    end

    def check_condition_binding!(actual, expected, context)
      unless PC.canonical_json(actual) == PC.canonical_json(expected)
        raise CheckError.new("condition_mismatch",
                             "#{context} does not match the recorded pipeline contract")
      end
      actual
    end

    def check_observation_binding!(actual, expected, context)
      expected.each do |expected_pair|
        source = expected_pair.fetch("source")
        target = expected_pair.fetch("target")
        pair = actual.fetch("pairs").find { |entry| entry.fetch("source") == source }
        unless pair && actual.fetch("source").include?(source)
          raise CheckError.new("observation_dropped",
                               "#{context} is missing observation #{source.inspect}")
        end
        unless pair.fetch("target") == target && actual.fetch("target").include?(target)
          raise CheckError.new("observation_target_mismatch",
                               "#{context} maps #{source.inspect} to #{pair['target'].inspect}, expected #{target.inspect}")
        end
      end
      actual.fetch("pairs").each do |pair|
        unless expected.any? { |entry| entry.fetch("source") == pair.fetch("source") }
          raise CheckError.new("unexpected_observation",
                               "#{context} declares unexpected observation #{pair['source'].inspect}")
        end
      end
      actual
    end

    def check_proof!(proof, stage_id, direction, context)
      unless proof.fetch("system") == "lean"
        raise CheckError.new("unsupported_proof_system",
                             "#{context}.system must be \"lean\"")
      end
      basis = proof.fetch("basis")
      if FINITE_EVIDENCE_BASIS.include?(basis)
        raise CheckError.new("finite_evidence_only",
                             "#{context}.basis #{basis.inspect} is finite tests/observations, not a kernel theorem")
      end
      unless basis == PROOF_BASIS_KERNEL
        raise CheckError.new("unsupported_proof_basis",
                             "#{context}.basis must be #{PROOF_BASIS_KERNEL.inspect}")
      end

      theorem = proof.fetch("theorem")
      allowed = THEOREM_RULES.fetch(stage_id).fetch(direction)
      if direction == "equiv" && ONE_WAY_THEOREMS.include?(theorem) &&
         allowed.fetch("theorem") != theorem
        raise CheckError.new("reverse_refinement_as_equiv",
                             "#{context}: one-way theorem #{theorem.inspect} cannot be reported as equivalence")
      end
      unless THEOREM_TYPES.key?(theorem)
        raise CheckError.new("unknown_theorem",
                             "#{context}: unknown Lean theorem #{theorem.inspect}")
      end
      unless theorem == allowed.fetch("theorem")
        raise CheckError.new("theorem_mismatch",
                             "#{context}: theorem #{theorem.inspect} does not prove #{stage_id}/#{direction}")
      end
      unless proof.fetch("theorem_type") == THEOREM_TYPES.fetch(theorem)
        raise CheckError.new("theorem_type_mismatch",
                             "#{context}.theorem_type does not match the declared theorem")
      end

      axioms = proof.fetch("axioms")
      disallowed = axioms - STANDARD_AXIOMS
      unless disallowed.empty?
        reason = axioms.any? { |axiom| axiom.include?("sorry") } ? "sorry_or_unapproved_axiom" : "unsafe_axioms"
        raise CheckError.new(reason,
                             "#{context}.axioms contains disallowed axioms: #{disallowed.join(', ')}")
      end
      proof
    end

    # ---- Independent normalization verifier (separate from generator) --------------------

    def verifier_normal_form(node)
      kind = node.fetch("kind")
      case kind
      when "var"
        { "kind" => "var", "name" => node.fetch("name") }
      when "lit"
        { "kind" => "lit", "value" => node.fetch("value") }
      when "not"
        child = verifier_normal_form(node.fetch("operand"))
        if child.fetch("kind") == "not"
          child.fetch("operand")
        else
          { "kind" => "not", "operand" => child }
        end
      when "and", "or"
        {
          "kind" => kind,
          "left" => verifier_normal_form(node.fetch("left")),
          "right" => verifier_normal_form(node.fetch("right"))
        }
      else
        raise CheckError.new("unsupported_syntax",
                             "normalization only accepts Boolean var/lit/not/and/or, got #{kind.inspect}")
      end
    end

    def normal_form?(node)
      kind = node.fetch("kind")
      case kind
      when "var", "lit" then true
      when "not"
        child = node.fetch("operand")
        return false if child.fetch("kind") == "not"

        normal_form?(child)
      when "and", "or"
        normal_form?(node.fetch("left")) && normal_form?(node.fetch("right"))
      else false
      end
    end

    def variables_in_ast(node)
      kind = node.fetch("kind")
      case kind
      when "var" then [node.fetch("name")]
      when "lit" then []
      when "not" then variables_in_ast(node.fetch("operand"))
      when "and", "or"
        (variables_in_ast(node.fetch("left")) + variables_in_ast(node.fetch("right"))).uniq.sort
      else
        raise CheckError.new("unknown_node", "unknown AST kind #{kind.inspect}")
      end
    end

    # ---- Stage checking ------------------------------------------------------------------

    def check_stage!(document, index)
      context = "stages[#{index}]"
      validate_object!(document, allowed_keys: STAGE_KEYS, required_keys: BASE_STAGE_KEYS,
                               context: context)
      unless document["schema_version"] == SCHEMA_VERSION
        raise CheckError.new("unsupported_schema_version",
                             "#{context}.schema_version must be #{SCHEMA_VERSION}")
      end
      unless document["kind"] == STAGE_KIND
        raise CheckError.new("invalid_schema", "#{context}.kind must be #{STAGE_KIND.inspect}")
      end

      stage_id = document["stage_id"]
      unless STAGE_IDS.include?(stage_id)
        raise CheckError.new("unknown_stage", "#{context}.stage_id #{stage_id.inspect} is unknown")
      end
      stage_context = "#{stage_id}"
      if stage_id == "policy_ir_normalize" && document.key?("translation_certificate")
        raise CheckError.new("unexpected_field",
                             "#{stage_context} must not contain translation_certificate")
      end

      semantics = decode_semantics!(document["semantics"], "#{stage_context}.semantics")
      unless semantics == SEMANTICS.fetch(stage_id)
        raise CheckError.new("semantics_version_mismatch",
                             "#{stage_context}.semantics must be #{SEMANTICS.fetch(stage_id).inspect}")
      end

      preconditions = check_condition_binding!(
        decode_conditions!(document["preconditions"], "#{stage_context}.preconditions"),
        PRECONDITIONS.fetch(stage_id), "#{stage_context}.preconditions"
      )
      postconditions = check_condition_binding!(
        decode_conditions!(document["postconditions"], "#{stage_context}.postconditions"),
        POSTCONDITIONS.fetch(stage_id), "#{stage_context}.postconditions"
      )

      direction = document["relation_direction"]
      unless RELATION_DIRECTIONS.include?(direction)
        raise CheckError.new("invalid_relation_direction",
                             "#{stage_context}.relation_direction must be one of #{RELATION_DIRECTIONS.join(', ')}")
      end

      entries = PC.normalize_types(document["type_env"])
      lookup = entries.to_h { |entry| [entry.fetch("name"), entry.fetch("type")] }
      input_ast = PC.decode_input_ast!(document["input_ast"])
      output_ast = if stage_id == "policy_ir_normalize"
                     PC.decode_input_ast!(document["output_ast"])
                   else
                     PC.decode_output_ast!(document["output_ast"])
                   end

      input_sha = PC.digest_json(input_ast)
      output_sha = PC.digest_json(output_ast)
      unless document["input_sha256"] == input_sha
        raise CheckError.new("input_digest_mismatch",
                             "#{stage_context}.input_sha256 does not match the decoded input AST")
      end
      unless document["output_sha256"] == output_sha
        raise CheckError.new("output_digest_mismatch",
                             "#{stage_context}.output_sha256 does not match the decoded output AST")
      end

      references = (variables_in_ast(input_ast) + variables_in_ast(output_ast)).uniq.sort
      missing = references.reject { |name| lookup[name] == "bool" }
      unless missing.empty?
        raise CheckError.new("invalid_reference",
                             "#{stage_context} references variables missing Boolean type entries: #{missing.join(', ')}")
      end

      observation_map = check_observation_binding!(
        decode_observation_map!(document["observation_map"], "#{stage_context}.observation_map"),
        OBSERVATION_MAPS.fetch(stage_id).fetch("pairs"),
        "#{stage_context}.observation_map"
      )

      proof = check_proof!(decode_proof!(document["proof"], "#{stage_context}.proof"),
                           stage_id, direction, "#{stage_context}.proof")

      if stage_id == "policy_ir_normalize"
        expected_output = verifier_normal_form(input_ast)
        unless PC.canonical_json(output_ast) == PC.canonical_json(expected_output)
          raise CheckError.new("normalization_mismatch",
                               "normalized output AST does not match the independent normalization relation")
        end
        unless normal_form?(output_ast)
          raise CheckError.new("not_normal_form",
                               "normalized output AST still contains adjacent double negation")
        end
      else
        unless document.key?("translation_certificate")
          raise CheckError.new("invalid_schema",
                               "#{stage_context} is missing translation_certificate")
        end
        translation = PC.check_document(document["translation_certificate"],
                                        expected_input: input_ast,
                                        expected_output: output_ast,
                                        expected_types: entries)
        unless translation.fetch("status") == "accepted"
          raise CheckError.new(translation.fetch("reason"),
                               "translation certificate rejected: #{translation['detail']}")
        end
      end

      {
        "stage_id" => stage_id,
        "input_ast" => input_ast,
        "output_ast" => output_ast,
        "type_env" => entries,
        "semantics" => semantics,
        "preconditions" => preconditions,
        "postconditions" => postconditions,
        "observation_map" => observation_map,
        "relation_direction" => direction,
        "input_sha256" => input_sha,
        "output_sha256" => output_sha,
        "proof" => proof,
        "translation_certificate" => document["translation_certificate"]
      }
    end

    # ---- Generator side (kept separate from check_document) ------------------------------

    def normalize_ast(node)
      case node.fetch("kind")
      when "var"
        { "kind" => "var", "name" => node.fetch("name") }
      when "lit"
        { "kind" => "lit", "value" => node.fetch("value") }
      when "not"
        inner = normalize_ast(node.fetch("operand"))
        inner.fetch("kind") == "not" ? inner.fetch("operand") : { "kind" => "not", "operand" => inner }
      when "and", "or"
        {
          "kind" => node.fetch("kind"),
          "left" => normalize_ast(node.fetch("left")),
          "right" => normalize_ast(node.fetch("right"))
        }
      else
        raise CheckError.new("unsupported_syntax",
                             "normalization only accepts Boolean var/lit/not/and/or, got #{node['kind'].inspect}")
      end
    end

    def expression_from_ast(node)
      case node.fetch("kind")
      when "var" then PE::Variable.new(node.fetch("name"))
      when "lit" then PE::Literal.new(node.fetch("value"))
      when "not" then PE::Not.new(expression_from_ast(node.fetch("operand")))
      when "and" then PE::And.new(expression_from_ast(node.fetch("left")),
                                  expression_from_ast(node.fetch("right")))
      when "or" then PE::Or.new(expression_from_ast(node.fetch("left")),
                                expression_from_ast(node.fetch("right")))
      else
        raise CheckError.new("unsupported_syntax",
                             "cannot construct canonical expression from #{node['kind'].inspect}")
      end
    end

    def stage1_proof(direction)
      rule = THEOREM_RULES.fetch("policy_ir_normalize").fetch(direction)
      {
        "system" => "lean",
        "theorem" => rule.fetch("theorem"),
        "theorem_type" => THEOREM_TYPES.fetch(rule.fetch("theorem")),
        "basis" => PROOF_BASIS_KERNEL,
        "axioms" => STANDARD_AXIOMS.dup,
        "assumptions" => [
          "Only the Boolean var/lit/not/short-circuit-and/or fragment is normalized.",
          "Eligible environments satisfy types.valid = true and EnvCompatible env types.toVarTypes."
        ],
        "external_dependencies" => [
          "Rails.PolicyExpression.evalBool (canonical evaluator definition)",
          "Lean 4 kernel (toolchain dependency)"
        ]
      }
    end

    def stage2_proof(direction)
      rule = THEOREM_RULES.fetch("ruby_ast_convert").fetch(direction)
      {
        "system" => "lean",
        "theorem" => rule.fetch("theorem"),
        "theorem_type" => THEOREM_TYPES.fetch(rule.fetch("theorem")),
        "basis" => PROOF_BASIS_KERNEL,
        "axioms" => STANDARD_AXIOMS.dup,
        "assumptions" => [
          "Only the Boolean var/lit/not/short-circuit-and/or fragment is accepted.",
          "Eligible environments satisfy types.valid = true and EnvCompatible env types.toVarTypes.",
          "The Lean theorem relates only canonical and target AST evaluators; printer, Ripper readback, parser, and MRI are not proved."
        ],
        "external_dependencies" => [
          "Rails.PolicyCertificate.check_sound_eq (AXON-01 certificate checker)",
          "PolicyExpressionBackends.to_ruby and Ripper RubyReadback (structurally bound, not proved)",
          "MRI Ruby runtime (not proved)"
        ]
      }
    end

    def build_stage_normalize(input_ast, output_ast, entries)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => STAGE_KIND,
        "stage_id" => "policy_ir_normalize",
        "input_ast" => input_ast,
        "output_ast" => output_ast,
        "type_env" => entries,
        "preconditions" => PRECONDITIONS.fetch("policy_ir_normalize"),
        "postconditions" => POSTCONDITIONS.fetch("policy_ir_normalize"),
        "semantics" => SEMANTICS.fetch("policy_ir_normalize"),
        "observation_map" => OBSERVATION_MAPS.fetch("policy_ir_normalize"),
        "relation_direction" => "equiv",
        "input_sha256" => PC.digest_json(input_ast),
        "output_sha256" => PC.digest_json(output_ast),
        "proof" => stage1_proof("equiv")
      }
    end

    def build_stage_convert(normalized_ast, entries, translation_certificate, direction:)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => STAGE_KIND,
        "stage_id" => "ruby_ast_convert",
        "input_ast" => normalized_ast,
        "output_ast" => translation_certificate.fetch("output_ast"),
        "type_env" => entries,
        "preconditions" => PRECONDITIONS.fetch("ruby_ast_convert"),
        "postconditions" => POSTCONDITIONS.fetch("ruby_ast_convert"),
        "semantics" => SEMANTICS.fetch("ruby_ast_convert"),
        "observation_map" => OBSERVATION_MAPS.fetch("ruby_ast_convert"),
        "relation_direction" => direction,
        "input_sha256" => PC.digest_json(normalized_ast),
        "output_sha256" => PC.digest_json(translation_certificate.fetch("output_ast")),
        "proof" => stage2_proof(direction),
        "translation_certificate" => translation_certificate
      }
    end

    def build_path(expression, types:, stage2_direction: "equiv")
      unless RELATION_DIRECTIONS.include?(stage2_direction)
        raise CheckError.new("invalid_relation_direction",
                             "stage2_direction must be one of #{RELATION_DIRECTIONS.join(', ')}")
      end

      node = expression.is_a?(String) ? PE.parse(expression) : expression
      entries = PC.normalize_types(types)
      input_ast = PC.input_ast_json(node)
      normalized_ast = normalize_ast(input_ast)
      normalized_node = expression_from_ast(normalized_ast)
      translation = PC.build(normalized_node, types: entries)
      stages = [
        build_stage_normalize(input_ast, normalized_ast, entries),
        build_stage_convert(normalized_ast, entries, translation, direction: stage2_direction)
      ]
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => PATH_KIND,
        "path_id" => "policy_ir_to_ruby_ast",
        "required_observations" => OBSERVATION_MAPS.fetch("policy_ir_normalize").fetch("source").dup,
        "stages" => stages
      }
    rescue PC::CheckError => error
      raise CheckError.new(error.reason, error.message)
    end

    # ---- Composition checker -------------------------------------------------------------

    def compose_observations!(required, stages)
      mapping = {}
      pairs = []
      required.each do |source|
        current = source
        stages.each_with_index do |stage, index|
          pair = stage.fetch("observation_map").fetch("pairs").find { |entry| entry.fetch("source") == current }
          unless pair
            raise CheckError.new("observation_dropped",
                                 "stage #{index} (#{stage['stage_id']}) dropped observation #{current.inspect}")
          end
          current = pair.fetch("target")
        end
        mappings = { source => current }
        mappings.each { |key, value| mapping[key] = value }
        pairs << { "source" => source, "target" => current }
      end
      {
        "source" => required.dup,
        "target" => pairs.map { |pair| pair.fetch("target") },
        "pairs" => pairs,
        "lookup" => mapping
      }
    end

    def compose_direction(directions)
      directions.all? { |direction| direction == "equiv" } ? "equiv" : "forward_refinement"
    end

    def union_transitive(stages, key)
      stages.flat_map { |stage| stage.fetch("proof").fetch(key) }.uniq.sort
    end

    def check_document(document)
      validate_object!(document,
                       allowed_keys: %w[schema_version kind path_id required_observations stages],
                       context: "composition")
      unless document["schema_version"] == SCHEMA_VERSION
        raise CheckError.new("unsupported_schema_version",
                             "composition.schema_version must be #{SCHEMA_VERSION}")
      end
      unless document["kind"] == PATH_KIND
        raise CheckError.new("invalid_schema", "composition.kind must be #{PATH_KIND.inspect}")
      end
      require_string!(document["path_id"], "composition.path_id")
      required = decode_string_list!(document["required_observations"],
                                     "composition.required_observations", allow_empty: false)
      if required.uniq.length != required.length
        raise CheckError.new("invalid_schema", "composition.required_observations has duplicates")
      end
      stages_doc = document["stages"]
      unless stages_doc.is_a?(Array) && stages_doc.length == 2
        raise CheckError.new("invalid_schema", "composition.stages must contain exactly two stages")
      end

      stages = stages_doc.each_with_index.map { |stage_doc, index| check_stage!(stage_doc, index) }
      stage_ids = stages.map { |stage| stage.fetch("stage_id") }
      unless stage_ids == STAGE_IDS
        raise CheckError.new("stage_sequence_mismatch",
                             "stages must be #{STAGE_IDS.inspect}, got #{stage_ids.inspect}")
      end

      type_envs = stages.map { |stage| PC.canonical_json(stage.fetch("type_env")) }
      unless type_envs.uniq.length == 1
        raise CheckError.new("type_env_chain_mismatch",
                             "stage type environments differ across the path")
      end

      first_stage, second_stage = stages
      unless first_stage.dig("semantics", "target_version") ==
             second_stage.dig("semantics", "source_version")
        raise CheckError.new("semantics_version_mismatch",
                             "stage 1 target semantics version does not equal stage 2 source version")
      end

      unless first_stage.fetch("output_sha256") == second_stage.fetch("input_sha256")
        raise CheckError.new("intermediate_digest_mismatch",
                             "stage 1 output digest does not equal stage 2 input digest")
      end
      unless PC.canonical_json(first_stage.fetch("output_ast")) ==
             PC.canonical_json(second_stage.fetch("input_ast"))
        raise CheckError.new("intermediate_ast_mismatch",
                             "stage 1 output AST does not equal stage 2 input AST")
      end

      observation_map = compose_observations!(required, stages)
      direction = compose_direction(stages.map { |stage| stage.fetch("relation_direction") })
      theorems = stages.map { |stage| stage.dig("proof", "theorem") }.uniq
      axioms = union_transitive(stages, "axioms")
      assumptions = union_transitive(stages, "assumptions")
      external_dependencies = union_transitive(stages, "external_dependencies")

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => CHECK_KIND,
        "status" => "accepted",
        "check" => true,
        "path_id" => document.fetch("path_id"),
        "relation_direction" => direction,
        "reverse_proved" => direction == "equiv",
        "stages" => stages.map do |stage|
          {
            "stage_id" => stage.fetch("stage_id"),
            "semantics" => stage.fetch("semantics"),
            "preconditions" => stage.fetch("preconditions"),
            "postconditions" => stage.fetch("postconditions"),
            "observation_map" => stage.fetch("observation_map"),
            "relation_direction" => stage.fetch("relation_direction"),
            "input_sha256" => stage.fetch("input_sha256"),
            "output_sha256" => stage.fetch("output_sha256"),
            "proof" => {
              "theorem" => stage.dig("proof", "theorem"),
              "theorem_type" => stage.dig("proof", "theorem_type"),
              "basis" => stage.dig("proof", "basis"),
              "axioms" => stage.dig("proof", "axioms"),
              "assumptions" => stage.dig("proof", "assumptions"),
              "external_dependencies" => stage.dig("proof", "external_dependencies")
            }
          }
        end,
        "intermediate_artifact" => {
          "sha256" => first_stage.fetch("output_sha256"),
          "ast" => first_stage.fetch("output_ast"),
          "matches_next_input" => true
        },
        "observation_map" => observation_map,
        "observations_preserved" => true,
        "transitive_proof" => {
          "theorems" => theorems,
          "axioms" => axioms,
          "assumptions" => assumptions,
          "external_dependencies" => external_dependencies
        },
        "guarantee" => "ast_evaluators_only",
        "machine_guarantee" => false,
        "lean_theorems" => [
          "Rails.PolicyComposition.normalize_evalBool",
          "Rails.PolicyComposition.composite_sound"
        ],
        "trust_boundary" => [
          "Every stage proof is a Lean kernel theorem whose checked scope is the Lean AST evaluators and predicate/observation composition laws.",
          "The Ruby printer (PolicyExpressionBackends.to_ruby), Ripper-based RubyReadback, Ruby parser, and MRI runtime are not proved by these Lean theorems.",
          "External proof checking delegated to issue #179 is not performed here.",
          "Finite observations and self-asserted status fields are never accepted as proof evidence."
        ],
        "path_document" => document
      }
    rescue CheckError => error
      rejected_document(error.reason, error.message)
    rescue PC::CheckError => error
      rejected_document(error.reason, error.message)
    rescue JSON::ParserError, TypeError, ArgumentError, KeyError, NoMethodError => error
      rejected_document("invalid_schema", "#{error.class}: #{error.message}")
    end

    def rejected_document(reason, detail, kind: CHECK_KIND)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => kind,
        "status" => "rejected",
        "check" => false,
        "reason" => reason,
        "detail" => detail
      }
    end

    # ---- Lean kernel execution for composition -------------------------------------------

    def lean_string(text)
      PC.lean_string(text)
    end

    def lean_input_ast(node)
      PC.lean_input_ast(node)
    end

    def lean_output_ast(node)
      PC.lean_output_ast(node)
    end

    def lean_type_env(entries)
      PC.lean_type_env(entries)
    end

    def lean_derivation(node)
      PC.lean_derivation(node)
    end

    def lean_check_source(document)
      check = check_document(document)
      unless check.fetch("status") == "accepted"
        raise CheckError.new(check.fetch("reason"), check.fetch("detail"))
      end

      path = check.fetch("path_document")
      first_stage = path.fetch("stages").fetch(0)
      second_stage = path.fetch("stages").fetch(1)
      input_ast = first_stage.fetch("input_ast")
      normalized_ast = first_stage.fetch("output_ast")
      output_ast = second_stage.fetch("output_ast")
      entries = first_stage.fetch("type_env")
      derivation = second_stage.dig("translation_certificate", "derivation")
      stage2_theorem = second_stage.dig("proof", "theorem")
      <<~LEAN
        import Rails.PolicyComposition
        open Rails.PolicyExpression Rails.PolicyCertificate Rails.PolicyComposition

        def axonCaseTypes : TypeEnv := #{lean_type_env(entries)}
        def axonCaseInput : Expr := #{lean_input_ast(input_ast)}
        def axonCaseNormalized : Expr := #{lean_input_ast(normalized_ast)}
        def axonCaseOutput : TargetExpr := #{lean_output_ast(output_ast)}
        def axonCaseCertificate : Certificate :=
          { types := axonCaseTypes, source := axonCaseNormalized,
            target := axonCaseOutput, derivation := #{lean_derivation(derivation)} }

        #eval decide (normalize axonCaseInput = axonCaseNormalized)
        #eval check axonCaseTypes axonCaseNormalized axonCaseOutput axonCaseCertificate
        #check Rails.PolicyComposition.normalize_evalBool
        #check Rails.PolicyCertificate.check_sound_eq
        #check Rails.PolicyComposition.check_sound_forward
        #check Rails.PolicyComposition.composite_sound
        #print axioms Rails.PolicyComposition.normalize_evalBool
        #print axioms #{stage2_theorem}
        #print axioms Rails.PolicyComposition.composite_sound
        #check (composite_sound axonCaseTypes axonCaseInput axonCaseNormalized axonCaseOutput
          (by decide) axonCaseCertificate)
      LEAN
    rescue KeyError, TypeError => error
      raise CheckError.new("invalid_schema", "#{error.class}: #{error.message}")
    end

    def check_with_lean(document)
      source = lean_check_source(document)
      output, status = PC.run_lean_source(source)
      if status.nil?
        return { "status" => "lean_unavailable", "reason" => output, "lean_source" => source }
      end
      unless status.success? && !output.match?(/error/i)
        return { "status" => "lean_error", "output" => output.lines.first(16).join,
                 "lean_source" => source }
      end

      lines = output.lines.map(&:strip)
      true_count = lines.count("true")
      if lines.include?("false") || true_count != 2
        return { "status" => "lean_error",
                 "reason" => "expected exactly two true #eval results and no false",
                 "true_count" => true_count,
                 "lean_output" => output.lines.first(16).join,
                 "lean_source" => source }
      end

      path = check_document(document).fetch("path_document")
      stage2_theorem = path.fetch("stages").fetch(1).dig("proof", "theorem")
      theorem_names = [
        "Rails.PolicyComposition.normalize_evalBool",
        stage2_theorem,
        "Rails.PolicyComposition.composite_sound"
      ].uniq
      axioms_by_theorem = theorem_names.to_h do |name|
        [name, PC.axiom_closure(output, name)]
      end
      if axioms_by_theorem.values.any?(&:nil?)
        return { "status" => "lean_error",
                 "reason" => "could not parse axiom closure for all composition theorems",
                 "lean_output" => output.lines.first(16).join,
                 "lean_source" => source }
      end
      all_axioms = axioms_by_theorem.values.flatten.uniq.sort
      disallowed = all_axioms - STANDARD_AXIOMS
      unless disallowed.empty?
        return { "status" => "unsafe_axioms",
                 "axioms" => all_axioms,
                 "axioms_by_theorem" => axioms_by_theorem,
                 "lean_output" => output.lines.first(16).join,
                 "lean_source" => source }
      end

      {
        "status" => "checked",
        "result" => true,
        "theorems" => theorem_names,
        "axioms" => all_axioms,
        "axioms_by_theorem" => axioms_by_theorem,
        "relation_direction" => check_document(document).fetch("relation_direction"),
        "stage2_theorem" => stage2_theorem,
        "lean_source" => source,
        "guarantee" => "ast_evaluators_only",
        "machine_guarantee" => false
      }
    rescue CheckError => error
      { "status" => "rejected", "result" => false, "reason" => error.reason,
        "detail" => error.message }
    rescue PC::CheckError => error
      { "status" => "rejected", "result" => false, "reason" => error.reason,
        "detail" => error.message }
    end

    # ---- Evidence bundle construction and invalidation -----------------------------------

    def artifact_sha(text)
      Digest::SHA256.hexdigest(text)
    end

    def decode_artifacts!(value, context)
      unless value.is_a?(Hash)
        raise CheckError.new("invalid_schema", "#{context} must be an object")
      end
      PC.check_fake_success_keys!(value, context)
      unless value.keys.all? { |key| key.is_a?(String) && !key.empty? }
        raise CheckError.new("invalid_schema", "#{context} keys must be non-empty strings")
      end

      value.each_with_object({}) do |(key, digest), output|
        output[key] = require_sha256!(digest, "#{context}.#{key}")
      end
    end

    def decode_evidence_record!(record, index)
      context = "evidence[#{index}]"
      validate_object!(record,
                       allowed_keys: %w[
                         id branch input_artifact input_sha256
                         output_artifact output_sha256 depends_on_evidence
                       ],
                       context: context)
      {
        "id" => require_string!(record["id"], "#{context}.id"),
        "branch" => require_string!(record["branch"], "#{context}.branch"),
        "input_artifact" => require_string!(record["input_artifact"], "#{context}.input_artifact"),
        "input_sha256" => require_sha256!(record["input_sha256"], "#{context}.input_sha256"),
        "output_artifact" => require_string!(record["output_artifact"], "#{context}.output_artifact"),
        "output_sha256" => require_sha256!(record["output_sha256"], "#{context}.output_sha256"),
        "depends_on_evidence" => decode_string_list!(record["depends_on_evidence"],
                                                    "#{context}.depends_on_evidence")
      }
    end

    def validate_bundle!(bundle)
      validate_object!(bundle, allowed_keys: %w[schema_version kind artifacts evidence],
                              context: "bundle")
      unless bundle["schema_version"] == SCHEMA_VERSION
        raise CheckError.new("unsupported_schema_version",
                             "bundle.schema_version must be #{SCHEMA_VERSION}")
      end
      unless bundle["kind"] == BUNDLE_KIND
        raise CheckError.new("invalid_schema", "bundle.kind must be #{BUNDLE_KIND.inspect}")
      end
      artifacts = decode_artifacts!(bundle["artifacts"], "bundle.artifacts")
      unless bundle["evidence"].is_a?(Array) && !bundle["evidence"].empty?
        raise CheckError.new("invalid_schema", "bundle.evidence must be a non-empty array")
      end
      evidence = bundle["evidence"].each_with_index.map { |record, index| decode_evidence_record!(record, index) }
      ids = evidence.map { |record| record.fetch("id") }
      if ids.uniq.length != ids.length
        raise CheckError.new("duplicate_evidence_id", "bundle.evidence contains duplicate ids")
      end
      id_set = ids.to_h { |id| [id, true] }
      evidence.each do |record|
        record.fetch("depends_on_evidence").each do |dependency|
          unless id_set[dependency]
            raise CheckError.new("unknown_dependency",
                                 "evidence #{record['id'].inspect} depends on unknown #{dependency.inspect}")
          end
        end
        %w[input_artifact output_artifact].each do |field|
          artifact = record.fetch(field)
          unless artifacts.key?(artifact)
            raise CheckError.new("unknown_artifact",
                                 "evidence #{record['id'].inspect} references unknown artifact #{artifact.inspect}")
          end
        end
      end
      { "artifacts" => artifacts, "evidence" => evidence }
    end

    def build_evidence_bundle(document, extra_artifacts: {}, extra_evidence: [])
      check = check_document(document)
      unless check.fetch("status") == "accepted"
        raise CheckError.new(check.fetch("reason"), check.fetch("detail"))
      end

      first_stage = check.fetch("stages").fetch(0)
      second_stage = check.fetch("stages").fetch(1)
      input_sha = first_stage.fetch("input_sha256")
      middle_sha = first_stage.fetch("output_sha256")
      output_sha = second_stage.fetch("output_sha256")

      artifacts = {
        "policy_ir_input" => input_sha,
        "policy_ir_normalized" => middle_sha,
        "ruby_ast_output" => output_sha
      }
      decode_artifacts!(extra_artifacts, "extra_artifacts").each do |key, value|
        if artifacts.key?(key)
          raise CheckError.new("duplicate_artifact", "extra_artifacts redefines #{key.inspect}")
        end
        artifacts[key] = value
      end

      evidence = [
        {
          "id" => "policy_ir_normalize_evidence",
          "branch" => "main_path",
          "input_artifact" => "policy_ir_input",
          "input_sha256" => input_sha,
          "output_artifact" => "policy_ir_normalized",
          "output_sha256" => middle_sha,
          "depends_on_evidence" => []
        },
        {
          "id" => "ruby_ast_convert_evidence",
          "branch" => "main_path",
          "input_artifact" => "policy_ir_normalized",
          "input_sha256" => middle_sha,
          "output_artifact" => "ruby_ast_output",
          "output_sha256" => output_sha,
          "depends_on_evidence" => []
        },
        {
          "id" => "policy_path_composition_evidence",
          "branch" => "main_path",
          "input_artifact" => "policy_ir_input",
          "input_sha256" => input_sha,
          "output_artifact" => "ruby_ast_output",
          "output_sha256" => output_sha,
          "depends_on_evidence" => %w[policy_ir_normalize_evidence ruby_ast_convert_evidence]
        }
      ] + extra_evidence.map { |record| JSON.parse(JSON.generate(record)) }

      bundle = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => BUNDLE_KIND,
        "artifacts" => artifacts,
        "evidence" => evidence
      }
      validate_bundle!(bundle)
      bundle
    rescue PC::CheckError => error
      raise CheckError.new(error.reason, error.message)
    end

    def invalidate_evidence(bundle, changed_artifacts: {})
      decoded = validate_bundle!(bundle)
      artifacts = decoded.fetch("artifacts").dup
      changes = decode_artifacts!(changed_artifacts, "changed_artifacts")
      changes.each do |artifact, digest|
        unless artifacts.key?(artifact)
          raise CheckError.new("unknown_artifact",
                               "changed_artifacts references unknown artifact #{artifact.inspect}")
        end
        artifacts[artifact] = digest
      end

      records = decoded.fetch("evidence").to_h { |record| [record.fetch("id"), record] }
      state = {}
      visiting = {}

      evaluate = lambda do |id|
        return state.fetch(id) if state.key?(id)

        if visiting[id]
          raise CheckError.new("dependency_cycle",
                               "evidence dependency cycle involving #{id.inspect}")
        end
        visiting[id] = true
        record = records.fetch(id)
        reasons = []
        if artifacts.fetch(record.fetch("input_artifact")) != record.fetch("input_sha256")
          reasons << {
            "reason" => "input_artifact_changed",
            "artifact" => record.fetch("input_artifact"),
            "recorded_sha256" => record.fetch("input_sha256"),
            "current_sha256" => artifacts.fetch(record.fetch("input_artifact"))
          }
        end
        if artifacts.fetch(record.fetch("output_artifact")) != record.fetch("output_sha256")
          reasons << {
            "reason" => "output_artifact_changed",
            "artifact" => record.fetch("output_artifact"),
            "recorded_sha256" => record.fetch("output_sha256"),
            "current_sha256" => artifacts.fetch(record.fetch("output_artifact"))
          }
        end
        record.fetch("depends_on_evidence").each do |dependency|
          dependency_state = evaluate.call(dependency)
          next if dependency_state.fetch("status") == "reusable"

          reasons << { "reason" => "dependency_invalidated", "dependency" => dependency }
        end
        result = if reasons.empty?
                   { "id" => id, "branch" => record.fetch("branch"), "status" => "reusable" }
                 else
                   { "id" => id, "branch" => record.fetch("branch"), "status" => "invalidated",
                     "reasons" => reasons }
                 end
        visiting.delete(id)
        state[id] = result
      end

      results = decoded.fetch("evidence").map { |record| evaluate.call(record.fetch("id")) }
      invalidated = results.select { |entry| entry.fetch("status") == "invalidated" }
      reusable = results.select { |entry| entry.fetch("status") == "reusable" }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => INVALIDATION_KIND,
        "status" => "evaluated",
        "changed_artifacts" => changes,
        "invalidated" => invalidated,
        "reusable" => reusable,
        "counts" => {
          "total" => results.length,
          "invalidated" => invalidated.length,
          "reusable" => reusable.length
        }
      }
    rescue CheckError => error
      rejected_document(error.reason, error.message, kind: INVALIDATION_KIND)
    rescue PC::CheckError => error
      rejected_document(error.reason, error.message, kind: INVALIDATION_KIND)
    rescue JSON::ParserError, TypeError, ArgumentError => error
      rejected_document("invalid_schema", "#{error.class}: #{error.message}", kind: INVALIDATION_KIND)
    end
  end
end
