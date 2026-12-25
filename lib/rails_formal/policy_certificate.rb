# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "policy_expression"
require_relative "policy_expression_backends"

module RailsFormal
  # AXON-01: independent certificate checking for Policy IR -> Ruby target AST.
  #
  # `check_document` validates the certificate document without calling the
  # AST-to-Ruby printer, `PolicyTranslation.translate`, or `build`.  It checks
  # the schema, rejects unknown AST nodes/rules and self-asserted success flags,
  # and checks every derivation rule against the exact bound input AST, output
  # AST, and finite Boolean type environment.
  #
  # `bind_artifact` additionally generates (or accepts) the actual Ruby artifact,
  # reloads it through the existing Ripper-based readback, and compares it with
  # the certificate's input AST.  This structural binding is not a proof of the
  # printer, parser, readback, or MRI.  The Lean theorem
  # `Rails.PolicyCertificate.check_sound` constrains only the two Lean AST
  # evaluators.
  module PolicyCertificate
    PE = PolicyExpression
    B = PolicyExpressionBackends
    REPOSITORY_ROOT = File.expand_path("../..", __dir__)
    SCHEMA_VERSION = 1
    CERTIFICATE_KIND = "policy_translation_certificate"
    CHECK_KIND = "axon_policy_translation_certificate_check"
    ARTIFACT_KIND = "axon_policy_ruby_artifact_binding"
    SUPPORTED_RULES = %w[var boolLit not and or].freeze
    SUPPORTED_TYPES = %w[bool].freeze
    SUCCESS_FLAG_KEYS = %w[status ok success verified proved valid result accepted].freeze
    INPUT_UNSUPPORTED_KINDS = %w[cmp set contains size].freeze
    OUTPUT_UNSUPPORTED_KINDS = %w[litInt litStr litSetInt litSetStr litSetBool cmp contains size].freeze
    STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    LEAN_TIMEOUT_SECONDS = Integer(ENV.fetch("LEAN_TIMEOUT_SECONDS", "180"))

    SEMANTICS_SCOPE = {
      "fragment" => {
        "input" => %w[bool_var bool_literal not short_circuit_and short_circuit_or],
        "output" => "Rails.PolicyExpression.TargetExpr var/litBool/not/and/or",
        "type_environment" => "finite unique name -> bool entries",
        "unsupported" => %w[cmp contains size set_literal non_bool_literal non_bool_variable unknown_rule unknown_node invalid_reference]
      },
      "eligible_environment" => "types.valid = true and EnvCompatible env types.toVarTypes",
      "observation_relation" => "exists b : Bool, evalBool env input = some b and targetEvalBool (targetEnvOf env) output = some b",
      "normal_value" => "some true or some false; both independent AST evaluators agree",
      "short_circuit" => "left operand is evaluated first; a false AND left or true OR left does not evaluate the right operand in either evaluator",
      "exception" => "Lean evaluators are total Option functions; the Ruby reference evaluator raises UnboundVariable or TypeMismatch for unbound/non-Bool values. No exception equivalence is claimed.",
      "undefined" => "represented by none in Lean and never accepted as a successful Boolean observation for an eligible environment",
      "nontermination" => "not modeled; the Bool-variable/negation/AND/OR evaluators are structurally total, and any language feature with nontermination is outside the fragment",
      "out_of_scope" => [
        "comparisons, membership, size, sets, and non-Boolean values",
        "Ruby printer correctness",
        "Ripper readback parser correctness",
        "Ruby source parser correctness",
        "MRI runtime semantics",
        "Quint, SMT, JSON, and other backends",
        "all canonical constructs handled by the wider #7 validation suite"
      ],
      "trust_boundary" => [
        "The Lean theorem constrains only the canonical and target AST evaluators.",
        "The Ruby artifact is bound by generation plus Ripper readback structure, not by a proof of the printer, parser, or MRI.",
        "Finite observations and self-asserted success flags are never proof evidence."
      ]
    }.freeze

    class CheckError < StandardError
      attr_reader :reason

      def initialize(reason, detail)
        @reason = reason
        super(detail)
      end
    end

    module_function

    def semantics_scope
      JSON.parse(JSON.generate(SEMANTICS_SCOPE))
    end

    # ---- Strict decoding (no generator calls) --------------------------------------------

    def check_fake_success_keys!(hash, context)
      return unless hash.is_a?(Hash)

      key = hash.keys.find { |candidate| SUCCESS_FLAG_KEYS.include?(candidate) }
      return unless key

      raise CheckError.new("fake_success_flag",
                           "#{context} contains self-asserted success field #{key.inspect}")
    end

    def validate_object!(value, allowed_keys:, context:, required_keys: allowed_keys)
      raise CheckError.new("invalid_schema", "#{context} must be an object") unless value.is_a?(Hash)

      check_fake_success_keys!(value, context)
      keys = value.keys
      unless keys.all? { |key| key.is_a?(String) }
        raise CheckError.new("invalid_schema", "#{context} field names must be strings")
      end
      extra = keys - allowed_keys
      raise CheckError.new("unexpected_field", "#{context} has unexpected field(s): #{extra.join(', ')}") unless extra.empty?

      missing = required_keys - keys
      raise CheckError.new("invalid_schema", "#{context} is missing field(s): #{missing.join(', ')}") unless missing.empty?
    end

    def require_name!(value, context)
      unless value.is_a?(String) && !value.empty?
        raise CheckError.new("invalid_schema", "#{context} name must be a non-empty string")
      end

      value
    end

    def decode_input_ast!(node)
      unless node.is_a?(Hash)
        raise CheckError.new("invalid_schema", "input_ast must be an object")
      end

      check_fake_success_keys!(node, "input_ast")
      kind = node["kind"]
      unless kind.is_a?(String)
        raise CheckError.new("invalid_schema", "input_ast.kind missing or not a string")
      end

      if INPUT_UNSUPPORTED_KINDS.include?(kind)
        raise CheckError.new("unsupported_syntax",
                             "input AST kind #{kind.inspect} is outside the Boolean var/not/and/or fragment")
      end

      case kind
      when "var"
        validate_object!(node, allowed_keys: %w[kind name], context: "input_ast var")
        { "kind" => "var", "name" => require_name!(node["name"], "input_ast var") }
      when "lit"
        validate_object!(node, allowed_keys: %w[kind value], context: "input_ast lit")
        value = node["value"]
        unless value == true || value == false
          raise CheckError.new("unsupported_syntax",
                               "input literal #{value.inspect} is outside the Boolean literal fragment")
        end

        { "kind" => "lit", "value" => value }
      when "not"
        validate_object!(node, allowed_keys: %w[kind operand], context: "input_ast not")
        { "kind" => "not", "operand" => decode_input_ast!(node["operand"]) }
      when "and", "or"
        validate_object!(node, allowed_keys: %w[kind left right], context: "input_ast #{kind}")
        { "kind" => kind, "left" => decode_input_ast!(node["left"]),
          "right" => decode_input_ast!(node["right"]) }
      else
        raise CheckError.new("unknown_node", "unknown input AST node kind #{kind.inspect}")
      end
    end

    def decode_output_ast!(node)
      unless node.is_a?(Hash)
        raise CheckError.new("invalid_schema", "output_ast must be an object")
      end

      check_fake_success_keys!(node, "output_ast")
      kind = node["kind"]
      unless kind.is_a?(String)
        raise CheckError.new("invalid_schema", "output_ast.kind missing or not a string")
      end

      if OUTPUT_UNSUPPORTED_KINDS.include?(kind)
        raise CheckError.new("unsupported_syntax",
                             "output AST kind #{kind.inspect} is outside the Boolean var/notBool/and/or fragment")
      end

      case kind
      when "var"
        validate_object!(node, allowed_keys: %w[kind name], context: "output_ast var")
        { "kind" => "var", "name" => require_name!(node["name"], "output_ast var") }
      when "litBool"
        validate_object!(node, allowed_keys: %w[kind value], context: "output_ast litBool")
        value = node["value"]
        unless value == true || value == false
          raise CheckError.new("invalid_schema", "output_ast litBool.value must be Boolean")
        end

        { "kind" => "litBool", "value" => value }
      when "not"
        validate_object!(node, allowed_keys: %w[kind operand], context: "output_ast not")
        { "kind" => "not", "operand" => decode_output_ast!(node["operand"]) }
      when "and", "or"
        validate_object!(node, allowed_keys: %w[kind left right], context: "output_ast #{kind}")
        { "kind" => kind, "left" => decode_output_ast!(node["left"]),
          "right" => decode_output_ast!(node["right"]) }
      else
        raise CheckError.new("unknown_node", "unknown output AST node kind #{kind.inspect}")
      end
    end

    def decode_type_env!(node)
      unless node.is_a?(Array)
        raise CheckError.new("invalid_schema", "type_env must be an array")
      end

      lookup = {}
      entries = node.each_with_index.map do |entry, index|
        validate_object!(entry, allowed_keys: %w[name type], context: "type_env[#{index}]")
        name = require_name!(entry["name"], "type_env[#{index}]")
        raise CheckError.new("duplicate_type_entry", "duplicate type entry for #{name.inspect}") if lookup.key?(name)

        type = entry["type"]
        unless type.is_a?(String)
          raise CheckError.new("invalid_schema", "type_env[#{index}].type must be a string")
        end
        unless SUPPORTED_TYPES.include?(type)
          raise CheckError.new("unsupported_type",
                               "type #{type.inspect} for #{name.inspect} is outside the Boolean fragment")
        end

        lookup[name] = type
        { "name" => name, "type" => type }
      end

      [entries, lookup]
    end

    def decode_derivation!(node)
      unless node.is_a?(Hash)
        raise CheckError.new("invalid_schema", "derivation must be an object")
      end

      check_fake_success_keys!(node, "derivation")
      rule = node["rule"]
      unless rule.is_a?(String)
        raise CheckError.new("invalid_schema", "derivation.rule missing or not a string")
      end
      unless SUPPORTED_RULES.include?(rule)
        raise CheckError.new("unknown_rule", "unknown certificate rule #{rule.inspect}")
      end

      case rule
      when "var"
        validate_object!(node, allowed_keys: %w[rule name], context: "derivation var")
        { "rule" => "var", "name" => require_name!(node["name"], "derivation var") }
      when "boolLit"
        validate_object!(node, allowed_keys: %w[rule value], context: "derivation boolLit")
        value = node["value"]
        unless value == true || value == false
          raise CheckError.new("invalid_schema", "derivation boolLit.value must be Boolean")
        end

        { "rule" => "boolLit", "value" => value }
      when "not"
        validate_object!(node, allowed_keys: %w[rule operand], context: "derivation not")
        { "rule" => "not", "operand" => decode_derivation!(node["operand"]) }
      when "and", "or"
        validate_object!(node, allowed_keys: %w[rule left right], context: "derivation #{rule}")
        { "rule" => rule, "left" => decode_derivation!(node["left"]),
          "right" => decode_derivation!(node["right"]) }
      end
    end

    def check_derivation!(input, output, derivation, types)
      rule = derivation.fetch("rule")
      case rule
      when "var"
        name = derivation.fetch("name")
        unless types.key?(name) && types[name] == "bool"
          raise CheckError.new("invalid_reference",
                               "variable #{name.inspect} is not a Boolean entry in type_env")
        end

        unless input["kind"] == "var" && output["kind"] == "var" &&
               input["name"] == name && output["name"] == name
          raise CheckError.new("rule_mismatch",
                               "var rule #{name.inspect} does not match bound input/output ASTs")
        end
      when "boolLit"
        value = derivation.fetch("value")
        unless input["kind"] == "lit" && input["value"] == value &&
               output["kind"] == "litBool" && output["value"] == value
          raise CheckError.new("rule_mismatch", "boolLit rule does not match bound input/output ASTs")
        end
      when "not"
        unless input["kind"] == "not" && output["kind"] == "not"
          raise CheckError.new("rule_mismatch", "not rule requires not input and not output")
        end

        check_derivation!(input.fetch("operand"), output.fetch("operand"), derivation.fetch("operand"), types)
      when "and", "or"
        unless input["kind"] == rule && output["kind"] == rule
          raise CheckError.new("rule_mismatch",
                               "#{rule} rule requires #{rule} input and #{rule} output (got " \
                               "#{input['kind']} -> #{output['kind']})")
        end

        check_derivation!(input.fetch("left"), output.fetch("left"), derivation.fetch("left"), types)
        check_derivation!(input.fetch("right"), output.fetch("right"), derivation.fetch("right"), types)
      else
        raise CheckError.new("unknown_rule", "unknown certificate rule #{rule.inspect}")
      end
      true
    end

    def canonical_value(value)
      case value
      when Hash then value.keys.sort_by(&:to_s).to_h { |key| [key.to_s, canonical_value(value[key])] }
      when Array then value.map { |item| canonical_value(item) }
      else value
      end
    end

    def canonical_json(value)
      JSON.generate(canonical_value(value))
    end

    def digest_json(value)
      Digest::SHA256.hexdigest(canonical_json(value))
    end

    def normalize_types(types)
      if types.is_a?(Hash)
        entries = types.map do |name, type|
          normalized = type.is_a?(Symbol) ? type.to_s : type
          { "name" => name.to_s, "type" => normalized }
        end
        decode_type_env!(entries).first.sort_by { |entry| entry.fetch("name") }
      elsif types.is_a?(Array)
        decode_type_env!(types).first.sort_by { |entry| entry.fetch("name") }
      else
        raise CheckError.new("invalid_schema", "types must be an object or array")
      end
    end

    # ---- Generator side (kept separate from `check_document`) ----------------------------

    def input_ast_json(node)
      case node
      in PE::Variable(name)
        { "kind" => "var", "name" => name }
      in PE::Literal(value) if value == true || value == false
        { "kind" => "lit", "value" => value }
      in PE::Not(operand)
        { "kind" => "not", "operand" => input_ast_json(operand) }
      in PE::And(left, right)
        { "kind" => "and", "left" => input_ast_json(left), "right" => input_ast_json(right) }
      in PE::Or(left, right)
        { "kind" => "or", "left" => input_ast_json(left), "right" => input_ast_json(right) }
      else
        raise CheckError.new("unsupported_syntax",
                             "source AST #{node.class} is outside the Boolean var/not/and/or fragment")
      end
    end

    def target_ast_json(input)
      case input.fetch("kind")
      when "var" then { "kind" => "var", "name" => input.fetch("name") }
      when "lit" then { "kind" => "litBool", "value" => input.fetch("value") }
      when "not" then { "kind" => "not", "operand" => target_ast_json(input.fetch("operand")) }
      when "and", "or"
        { "kind" => input.fetch("kind"), "left" => target_ast_json(input.fetch("left")),
          "right" => target_ast_json(input.fetch("right")) }
      else raise CheckError.new("unknown_node", "cannot translate input node #{input['kind'].inspect}")
      end
    end

    def derivation_json(input)
      case input.fetch("kind")
      when "var" then { "rule" => "var", "name" => input.fetch("name") }
      when "lit" then { "rule" => "boolLit", "value" => input.fetch("value") }
      when "not" then { "rule" => "not", "operand" => derivation_json(input.fetch("operand")) }
      when "and", "or"
        { "rule" => input.fetch("kind"), "left" => derivation_json(input.fetch("left")),
          "right" => derivation_json(input.fetch("right")) }
      else raise CheckError.new("unknown_node", "cannot derive certificate for #{input['kind'].inspect}")
      end
    end

    def build(expression, types:)
      node = expression.is_a?(String) ? PE.parse(expression) : expression
      entries = normalize_types(types)
      input = input_ast_json(node)
      lookup = entries.to_h { |entry| [entry.fetch("name"), entry.fetch("type")] }
      missing = PE.variables(node).reject { |name| lookup[name] == "bool" }
      unless missing.empty?
        raise CheckError.new("invalid_reference",
                             "expression variables missing Boolean type entries: #{missing.join(', ')}")
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => CERTIFICATE_KIND,
        "input_ast" => input,
        "output_ast" => target_ast_json(input),
        "type_env" => entries,
        "derivation" => derivation_json(input)
      }
    end

    # ---- Independent checker -------------------------------------------------------------

    def check_document(document, expected_input: nil, expected_output: nil, expected_types: nil)
      validate_object!(document,
                       allowed_keys: %w[schema_version kind input_ast output_ast type_env derivation],
                       context: "certificate")
      unless document["schema_version"] == SCHEMA_VERSION
        raise CheckError.new("unsupported_schema_version",
                             "schema_version must be #{SCHEMA_VERSION}")
      end
      unless document["kind"] == CERTIFICATE_KIND
        raise CheckError.new("invalid_schema", "kind must be #{CERTIFICATE_KIND.inspect}")
      end

      input = decode_input_ast!(document["input_ast"])
      output = decode_output_ast!(document["output_ast"])
      entries, lookup = decode_type_env!(document["type_env"])
      derivation = decode_derivation!(document["derivation"])

      if expected_input
        expected = decode_input_ast!(expected_input)
        unless canonical_json(input) == canonical_json(expected)
          raise CheckError.new("input_binding_mismatch",
                               "certificate input AST differs from the expected input AST")
        end
      end
      if expected_output
        expected = decode_output_ast!(expected_output)
        unless canonical_json(output) == canonical_json(expected)
          raise CheckError.new("output_binding_mismatch",
                               "certificate output AST differs from the expected output AST")
        end
      end
      if expected_types
        expected_entries = normalize_types(expected_types)
        unless entries.sort_by { |entry| entry.fetch("name") } == expected_entries
          raise CheckError.new("type_env_binding_mismatch",
                               "certificate type environment differs from the expected environment")
        end
      end

      check_derivation!(input, output, derivation, lookup)

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => CHECK_KIND,
        "status" => "accepted",
        "check" => true,
        "certificate_kind" => CERTIFICATE_KIND,
        "input_ast" => input,
        "output_ast" => output,
        "type_env" => entries,
        "derivation" => derivation,
        "digests" => {
          "input_ast_sha256" => digest_json(input),
          "output_ast_sha256" => digest_json(output),
          "type_env_sha256" => digest_json(entries),
          "derivation_sha256" => digest_json(derivation)
        },
        "variables" => lookup.keys.sort,
        "guarantee" => "ast_evaluators_only",
        "lean_theorem" => "Rails.PolicyCertificate.check_sound",
        "real_ruby_runtime" => "not_proved"
      }
    rescue CheckError => error
      rejected_document(error.reason, error.message)
    rescue JSON::ParserError, TypeError, ArgumentError => error
      rejected_document("invalid_schema", "#{error.class}: #{error.message}")
    end

    def rejected_document(reason, detail)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => CHECK_KIND,
        "status" => "rejected",
        "check" => false,
        "reason" => reason,
        "detail" => detail
      }
    end

    # ---- Generated Ruby artifact binding -------------------------------------------------

    def generated_ruby_source(node, variables)
      variables.each { |name| B.ruby_identifier!(name) }
      raise CheckError.new("invalid_schema", "duplicate Ruby parameter") unless variables.uniq == variables

      missing = PE.variables(node) - variables
      raise CheckError.new("invalid_reference", "unbound variable(s): #{missing.join(', ')}") unless missing.empty?

      "->(#{variables.join(', ')}) { #{B.to_ruby(node)} }"
    end

    def bind_artifact(expression, types:, artifact: nil, certificate: nil)
      node = expression.is_a?(String) ? PE.parse(expression) : expression
      entries = normalize_types(types)
      expected_input = input_ast_json(node)
      expected_output = target_ast_json(expected_input)
      document = certificate || build(node, types: entries)
      check = check_document(document,
                            expected_input: expected_input,
                            expected_output: expected_output,
                            expected_types: entries)
      unless check.fetch("status") == "accepted"
        return artifact_report("rejected", check: check, artifact: nil)
      end

      variables = PE.variables(node).sort
      source = artifact || generated_ruby_source(node, variables)
      readback = begin
        B::RubyReadback.read(source)
      rescue StandardError => error
        return artifact_report("readback_error", check: check, artifact: source,
                                                    detail: "#{error.class}: #{error.message}")
      end

      begin
        readback_json = input_ast_json(readback)
      rescue CheckError => error
        return artifact_report("readback_error", check: check, artifact: source,
                                                    detail: error.message)
      end

      original_key = canonical_json(expected_input)
      readback_key = canonical_json(readback_json)
      matched = original_key == readback_key
      report = artifact_report(matched ? "accepted" : "artifact_mismatch",
                               check: check, artifact: source)
      report["artifact"] = {
        "kind" => ARTIFACT_KIND,
        "backend" => "ruby",
        "language" => "ruby",
        "generated_source" => source,
        "artifact_sha256" => Digest::SHA256.hexdigest(source),
        "readback_status" => matched ? "structural_match" : "mismatch",
        "canonical_input_sha256" => Digest::SHA256.hexdigest(original_key),
        "readback_sha256" => Digest::SHA256.hexdigest(readback_key),
        "readback_ast" => readback_json
      }
      report
    rescue CheckError => error
      artifact_report("rejected", check: rejected_document(error.reason, error.message), artifact: nil)
    end

    def artifact_report(status, check:, artifact:, detail: nil)
      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => ARTIFACT_KIND,
        "status" => status,
        "check" => check.fetch("check", false),
        "certificate" => check,
        "guarantee" => "ast_evaluators_only",
        "machine_guarantee" => false,
        "trust_boundary" => [
          "Rails.PolicyCertificate.check_sound relates only the Lean canonical and target AST evaluators.",
          "The Ruby printer (PolicyExpressionBackends.to_ruby) and Ripper-based readback are bound structurally, not proved.",
          "The Ruby parser and MRI runtime semantics are not proved by the AST theorem."
        ]
      }
      report["detail"] = detail if detail
      report
    end

    # ---- Lean kernel execution -----------------------------------------------------------

    def lean_string(text)
      escaped = text.each_char.map do |character|
        case character
        when '"' then '\\"'
        when "\\" then "\\\\"
        when "\n" then "\\n"
        when "\t" then "\\t"
        when "\r" then "\\r"
        else character.ord < 0x20 ? format("\\x%02x", character.ord) : character
        end
      end
      "\"#{escaped.join}\""
    end

    def lean_input_ast(node)
      case node.fetch("kind")
      when "var" then "(.var #{lean_string(node.fetch('name'))})"
      when "lit" then "(.lit (.bool #{node.fetch('value')}))"
      when "not" then "(.not #{lean_input_ast(node.fetch('operand'))})"
      when "and", "or"
        "(.#{node.fetch('kind')} #{lean_input_ast(node.fetch('left'))} #{lean_input_ast(node.fetch('right'))})"
      else raise CheckError.new("unknown_node", "unknown input node #{node['kind'].inspect}")
      end
    end

    def lean_output_ast(node)
      case node.fetch("kind")
      when "var" then "(.var #{lean_string(node.fetch('name'))})"
      when "litBool" then "(.litBool #{node.fetch('value')})"
      when "not" then "(.not #{lean_output_ast(node.fetch('operand'))})"
      when "and", "or"
        "(.#{node.fetch('kind')} #{lean_output_ast(node.fetch('left'))} #{lean_output_ast(node.fetch('right'))})"
      else raise CheckError.new("unknown_node", "unknown output node #{node['kind'].inspect}")
      end
    end

    def lean_type_env(entries)
      pairs = entries.map do |entry|
        ty = entry.fetch("type")
        raise CheckError.new("unsupported_type", "Lean checker only supports bool") unless ty == "bool"

        "(#{lean_string(entry.fetch('name'))}, .bool)"
      end
      "⟨[#{pairs.join(', ')}]⟩"
    end

    def lean_derivation(node)
      case node.fetch("rule")
      when "var" then "(.var #{lean_string(node.fetch('name'))})"
      when "boolLit" then "(.boolLit #{node.fetch('value')})"
      when "not" then "(.not #{lean_derivation(node.fetch('operand'))})"
      when "and", "or"
        "(.#{node.fetch('rule')} #{lean_derivation(node.fetch('left'))} #{lean_derivation(node.fetch('right'))})"
      else raise CheckError.new("unknown_rule", "unknown rule #{node['rule'].inspect}")
      end
    end

    def lean_check_source(document)
      check = check_document(document)
      unless check.fetch("status") == "accepted"
        raise CheckError.new(check.fetch("reason"), check.fetch("detail"))
      end

      input = check.fetch("input_ast")
      output = check.fetch("output_ast")
      entries = check.fetch("type_env")
      derivation = check.fetch("derivation")
      input_term = lean_input_ast(input)
      output_term = lean_output_ast(output)
      types_term = lean_type_env(entries)
      derivation_term = lean_derivation(derivation)
      <<~LEAN
        import Rails.PolicyCertificate
        open Rails.PolicyExpression Rails.PolicyCertificate

        def axonCaseTypes : TypeEnv := #{types_term}
        def axonCaseInput : Expr := #{input_term}
        def axonCaseOutput : TargetExpr := #{output_term}
        def axonCaseCertificate : Certificate :=
          { types := axonCaseTypes, source := axonCaseInput,
            target := axonCaseOutput, derivation := #{derivation_term} }

        #eval check axonCaseTypes axonCaseInput axonCaseOutput axonCaseCertificate
        #print axioms Rails.PolicyCertificate.check_sound
      LEAN
    end

    def axiom_closure(output, theorem_name = "Rails.PolicyCertificate.check_sound")
      prefix = "'#{theorem_name}' "
      records = output.gsub(/,\r?\n[ \t]+/, ", ").lines.map(&:strip).select { |line| line.start_with?(prefix) }
      return nil unless records.one?

      record = records.first.delete_prefix(prefix)
      return [] if record == "does not depend on any axioms"

      match = record.match(/\Adepends on axioms: \[([^\[\]]+)\]\z/)
      return nil unless match

      names = match[1].split(",", -1).map(&:strip)
      names unless names.any?(&:empty?)
    end

    def standard_axioms?(axioms)
      axioms.is_a?(Array) && (axioms - STANDARD_AXIOMS).empty?
    end

    def run_lean_source(source)
      Dir.mktmpdir("axon-policy-certificate") do |directory|
        path = File.join(directory, "Check.lean")
        File.write(path, source, encoding: "utf-8")
        Open3.popen2e("lake", "env", "lean", path, chdir: REPOSITORY_ROOT) do |stdin, output_and_error, waiter|
          stdin.close
          reader = Thread.new { output_and_error.read }
          if waiter.join(LEAN_TIMEOUT_SECONDS)
            [reader.value, waiter.value]
          else
            Process.kill("KILL", waiter.pid)
            waiter.join
            ["error: timeout after #{LEAN_TIMEOUT_SECONDS}s\n#{reader.value}", waiter.value]
          end
        end
      end
    rescue SystemCallError => error
      ["#{error.class}: #{error.message}", nil]
    end

    def check_with_lean(document)
      source = lean_check_source(document)
      output, status = run_lean_source(source)
      if status.nil?
        return { "status" => "lean_unavailable", "reason" => output, "lean_source" => source }
      end
      unless status.success? && !output.match?(/error/i)
        return { "status" => "lean_error", "lean_output" => output.lines.first(12).join,
                 "lean_source" => source }
      end

      lines = output.lines.map(&:strip).reject(&:empty?)
      result_line = lines.find { |line| line == "true" || line == "false" }
      unless result_line
        return { "status" => "lean_error", "reason" => "Lean check did not print a Boolean result",
                 "lean_output" => output.lines.first(12).join, "lean_source" => source }
      end
      axioms = axiom_closure(output)
      unless standard_axioms?(axioms)
        return { "status" => "unsafe_axioms", "axioms" => axioms || [],
                 "lean_output" => output.lines.first(12).join, "lean_source" => source }
      end

      {
        "status" => result_line == "true" ? "checked" : "rejected",
        "result" => result_line == "true",
        "theorem" => "Rails.PolicyCertificate.check_sound",
        "axioms" => axioms,
        "lean_source" => source,
        "guarantee" => "ast_evaluators_only",
        "real_ruby_runtime" => "not_proved"
      }
    rescue CheckError => error
      { "status" => "rejected", "result" => false, "reason" => error.reason, "detail" => error.message }
    end
  end
end
