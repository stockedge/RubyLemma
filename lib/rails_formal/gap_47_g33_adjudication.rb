# frozen_string_literal: true

require "digest"
require "json"
require "time"

module RailsFormal
  # Issue #47 (G3.3): Strict evidence schema and offline validator for
  # independently supplied adjudications.
  #
  # Design invariants:
  # - No adjudication records are produced or invented here.
  # - A record is accepted only when all full G3.3 evidence fields are present:
  #   independent specification basis with an external (not self-declared)
  #   approval record, reachable initial state, minimal input, expected and
  #   observed results, real-environment reproduction, root cause, regression
  #   test, pre-fix failure / post-fix success evidence, adjudicator, rationale,
  #   target specification, version, and binding digests.
  # - Missing, incomplete, fabricated-marker, self-declared, or mismatched
  #   evidence is rejected (callers such as the leak-free evaluator fail closed
  #   to `unknown` instead of counting a true negative / TP / FP).
  module Gap47G33Adjudication
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gap_47_g33_adjudication"
    ISSUE_ID = 47
    WORK_ID = "G3.3"

    DEFECT_VERDICTS = %w[
      exact_root_cause_match
      partial_match
      unrelated_warning
    ].freeze

    CONTROL_VERDICTS = %w[
      true_negative
      false_positive
    ].freeze

    VERDICTS = (DEFECT_VERDICTS + CONTROL_VERDICTS).freeze

    INDEPENDENT_SPEC_BASIS_SOURCES = %w[
      explicit_business_spec
      existing_rspec_minitest
      existing_regression_test
      db_constraint
      activerecord_association_validation
      rbs_steep_type_spec
      api_contract
      upstream_fix_commit
      maintainer_spec
      independent_reviewer_spec
    ].freeze

    NON_INDEPENDENT_SPEC_BASIS_SOURCES = %w[
      ai_hypothesis
      ai_generated
      implementation_inferred
      execution_trace
      cross_code_inconsistency
      self_declared
      unknown
    ].freeze

    AUTO_APPROVER_TOKENS = %w[
      self
      auto
      automated
      author
      ai
      model
      generator
      same
    ].freeze

    REQUIRED_FIELDS = %w[
      target_id
      model
      run_id
      source_sha256
      ai_response_sha256
      verdict
      adjudicator
      adjudication_version
      target_specification
      rationale
      independent_spec_basis
      reachable_initial_state
      minimal_input
      expected_result
      observed_result
      real_environment_reproduction
      root_cause
      regression_test
      pre_fix_failure_observed
      post_fix_success_observed
    ].freeze

    INDEPENDENT_SPEC_BASIS_REQUIRED_FIELDS = %w[
      specification_id
      source
      source_revision
      specification_sha256
      independent_approval
    ].freeze

    APPROVAL_REQUIRED_FIELDS = %w[
      approval_id
      approver
      approver_role
      source
      approved_at
      approval_record_sha256
      independent_of_producer
    ].freeze

    FABRICATION_MARKER_KEYS = %w[
      self_declared
      fabricated
      invented
      fabricated_without_execution
    ].freeze

    SHA256_RE = /\A[0-9a-f]{64}\z/i

    class InvalidAdjudication < ArgumentError; end
    class BindingMismatch < InvalidAdjudication; end

    module_function

    def stringify(value)
      case value
      when Hash
        value.each_with_object({}) do |(key, item), out|
          out[key.to_s] = stringify(item)
        end
      when Array
        value.map { |item| stringify(item) }
      else
        value
      end
    end

    def deep_sort(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.each_with_object({}) do |key, out|
          out[key] = deep_sort(value[key])
        end
      when Array
        value.map { |item| deep_sort(item) }
      else
        value
      end
    end

    def canonical_digest(value)
      Digest::SHA256.hexdigest(JSON.generate(deep_sort(stringify(value))))
    end

    def record_sha256(record)
      canonical_digest(record)
    end

    def digest64?(value)
      value.is_a?(String) && value.match?(SHA256_RE)
    end

    def present_value?(value)
      return false if value.nil?
      return !value.strip.empty? if value.is_a?(String)
      return !value.empty? if value.is_a?(Hash) || value.is_a?(Array)

      true
    end

    def non_blank_string?(value)
      value.is_a?(String) && !value.strip.empty?
    end

    def iso8601?(value)
      return false unless non_blank_string?(value)

      Time.iso8601(value)
      true
    rescue ArgumentError
      false
    end

    def scan_fabrication_markers!(value, path, errors)
      case value
      when Hash
        value.each do |key, item|
          key_text = key.to_s
          if FABRICATION_MARKER_KEYS.include?(key_text) && item == true
            errors << "#{path}.#{key_text}:forbidden_fabrication_marker"
          end
          scan_fabrication_markers!(item, "#{path}.#{key_text}", errors)
        end
      when Array
        value.each_with_index do |item, index|
          scan_fabrication_markers!(item, "#{path}[#{index}]", errors)
        end
      end
    end

    def validate_approval_fields!(raw, label, errors, producer: nil, adjudicator: nil)
      unless raw.is_a?(Hash)
        errors << "#{label}:must_be_an_object"
        return
      end

      approval = stringify(raw)
      if approval["self_declared"] == true ||
         approval["approval_source"].to_s.strip.downcase == "self_declared" ||
         approval["basis"].to_s.strip.downcase == "self_declared"
        errors << "#{label}:self_declared_approval_not_independent"
      end

      APPROVAL_REQUIRED_FIELDS.each do |field|
        next if present_value?(approval[field])

        errors << "#{label}:missing_required_field:#{field}"
      end

      %w[approval_id approver approver_role source].each do |field|
        next if approval[field].nil? || non_blank_string?(approval[field])

        errors << "#{label}:#{field}_must_be_non_empty_string"
      end

      if !approval["approval_record_sha256"].nil? && !digest64?(approval["approval_record_sha256"])
        errors << "#{label}:approval_record_sha256_must_be_64_hex"
      end

      if !approval["approved_at"].nil? && !iso8601?(approval["approved_at"])
        errors << "#{label}:approved_at_must_be_iso8601"
      end

      unless approval["independent_of_producer"] == true
        errors << "#{label}:independent_of_producer_must_be_true"
      end

      approver = approval["approver"].to_s.strip
      if !approver.empty? && AUTO_APPROVER_TOKENS.include?(approver.downcase)
        errors << "#{label}:self_or_automated_approver_rejected"
      end
      if producer.is_a?(String) && !producer.strip.empty? &&
         !approver.empty? && approver.casecmp?(producer.strip)
        errors << "#{label}:approver_must_be_independent_of_producer"
      end
      if adjudicator.is_a?(String) && !adjudicator.strip.empty? &&
         !approver.empty? && approver.casecmp?(adjudicator.strip)
        errors << "#{label}:approver_must_be_independent_of_adjudicator"
      end
    end

    def validate_record!(raw, idx: nil)
      prefix = idx.nil? ? "adjudication" : "adjudications[#{idx}]"
      unless raw.is_a?(Hash)
        raise InvalidAdjudication, "#{prefix}: must be an object"
      end

      record = stringify(raw)
      errors = []

      REQUIRED_FIELDS.each do |field|
        next if record.key?(field) && present_value?(record[field])

        errors << "missing_or_empty_field:#{field}"
      end

      scan_fabrication_markers!(record, prefix, errors)

      %w[source_sha256 ai_response_sha256].each do |field|
        next if record[field].nil? || digest64?(record[field])

        errors << "#{field}_must_be_64_hex_sha256"
      end

      %w[target_id model run_id adjudicator adjudication_version target_specification rationale root_cause].each do |field|
        value = record[field]
        next if value.nil? || non_blank_string?(value)

        errors << "#{field}_must_be_non_empty_string"
      end

      unless record["verdict"].nil? || VERDICTS.include?(record["verdict"].to_s)
        errors << "invalid_verdict:#{record['verdict'].inspect}"
      end

      adjudicator = record["adjudicator"].to_s.strip.downcase
      if !adjudicator.empty? && AUTO_APPROVER_TOKENS.include?(adjudicator)
        errors << "adjudicator_must_be_independent_not_#{adjudicator}"
      end

      validate_independent_spec_basis!(record, errors)
      validate_reachable_initial_state!(record["reachable_initial_state"], errors)
      validate_minimal_input!(record["minimal_input"], errors)

      %w[expected_result observed_result].each do |field|
        value = record[field]
        next if value.nil? || present_value?(value)

        errors << "#{field}_must_be_non_empty"
      end

      validate_real_environment_reproduction!(record["real_environment_reproduction"], errors)
      validate_regression_test!(record["regression_test"], errors)

      %w[pre_fix_failure_observed post_fix_success_observed].each do |field|
        next if record[field] == true

        errors << "#{field}_must_be_true"
      end

      unless errors.empty?
        raise InvalidAdjudication, "#{prefix}: #{errors.uniq.join('; ')}"
      end

      record
    end

    def validate_independent_spec_basis!(record, errors)
      basis_raw = record["independent_spec_basis"]
      unless basis_raw.is_a?(Hash)
        errors << "independent_spec_basis_must_be_an_object"
        return
      end

      basis = stringify(basis_raw)
      INDEPENDENT_SPEC_BASIS_REQUIRED_FIELDS.each do |field|
        next if present_value?(basis[field])

        errors << "independent_spec_basis:missing_required_field:#{field}"
      end

      source = basis["source"].to_s.strip
      if NON_INDEPENDENT_SPEC_BASIS_SOURCES.include?(source.downcase)
        errors << "independent_spec_basis:non_independent_source:#{source}"
      elsif !source.empty? && !INDEPENDENT_SPEC_BASIS_SOURCES.include?(source)
        errors << "independent_spec_basis:unknown_source:#{source}"
      end

      %w[specification_id source_revision].each do |field|
        next if basis[field].nil? || non_blank_string?(basis[field])

        errors << "independent_spec_basis:#{field}_must_be_non_empty_string"
      end

      if !basis["specification_sha256"].nil? && !digest64?(basis["specification_sha256"])
        errors << "independent_spec_basis:specification_sha256_must_be_64_hex"
      end

      if basis.key?("independent_approval")
        producer = record["author"] || record["producer"] || record["generated_by"]
        validate_approval_fields!(
          basis["independent_approval"],
          "independent_spec_basis.independent_approval",
          errors,
          producer: producer,
          adjudicator: record["adjudicator"]
        )
      end
    end

    def validate_reachable_initial_state!(state, errors)
      unless state.is_a?(Hash)
        errors << "reachable_initial_state_must_be_an_object"
        return
      end

      s = stringify(state)
      %w[description reachability_basis].each do |field|
        errors << "reachable_initial_state:#{field}_must_be_non_empty_string" unless non_blank_string?(s[field])
      end
    end

    def validate_minimal_input!(input, errors)
      unless input.is_a?(Hash)
        errors << "minimal_input_must_be_an_object"
        return
      end

      m = stringify(input)
      unless m.key?("input") && present_value?(m["input"])
        errors << "minimal_input:input_must_be_present_and_non_empty"
      end
      errors << "minimal_input:minimality_basis_must_be_non_empty_string" unless non_blank_string?(m["minimality_basis"])
    end

    def validate_real_environment_reproduction!(repro, errors)
      unless repro.is_a?(Hash)
        errors << "real_environment_reproduction_must_be_an_object"
        return
      end

      r = stringify(repro)
      errors << "real_environment_reproduction:executed_must_be_true" unless r["executed"] == true
      if r["simulated"] == true || r["model_only"] == true
        errors << "real_environment_reproduction:simulated_or_model_only_not_accepted"
      end
      %w[environment command].each do |field|
        errors << "real_environment_reproduction:#{field}_must_be_non_empty_string" unless non_blank_string?(r[field])
      end
      unless iso8601?(r["reproduced_at"])
        errors << "real_environment_reproduction:reproduced_at_must_be_iso8601"
      end
      if !r["reproduction_sha256"].nil? && !digest64?(r["reproduction_sha256"])
        errors << "real_environment_reproduction:reproduction_sha256_must_be_64_hex"
      elsif r["reproduction_sha256"].nil?
        errors << "real_environment_reproduction:missing_required_field:reproduction_sha256"
      end
    end

    def validate_regression_test!(regression, errors)
      unless regression.is_a?(Hash)
        errors << "regression_test_must_be_an_object"
        return
      end

      t = stringify(regression)
      %w[test_id path].each do |field|
        errors << "regression_test:#{field}_must_be_non_empty_string" unless non_blank_string?(t[field])
      end
      if t["sha256"].nil?
        errors << "regression_test:missing_required_field:sha256"
      elsif !digest64?(t["sha256"])
        errors << "regression_test:sha256_must_be_64_hex"
      end
    end

    def valid_record?(raw)
      validate_record!(raw)
      true
    rescue InvalidAdjudication
      false
    end

    def validate_records!(records)
      unless records.is_a?(Array)
        raise InvalidAdjudication, "adjudications must be an array"
      end

      records.each_with_index.map { |raw, idx| validate_record!(raw, idx: idx) }
    end

    def validate_document!(doc)
      unless doc.is_a?(Hash)
        raise InvalidAdjudication, "adjudication document must be an object"
      end

      normalized = stringify(doc)
      unless normalized["entries"].is_a?(Array)
        raise InvalidAdjudication, "adjudication document entries must be an array"
      end

      entries = validate_records!(normalized["entries"])
      {
        "valid" => true,
        "schema_version" => SCHEMA_VERSION,
        "kind" => normalized["kind"] || KIND,
        "count" => entries.length,
        "entries" => entries
      }
    end

    def validate_binding!(record, expected:)
      rec = stringify(record)
      exp = stringify(expected).reject { |_key, value| value.nil? }
      mismatches = []
      exp.each do |key, value|
        next if key == "root_cause_id" && !rec.key?(key)

        mismatches << key if rec[key].to_s != value.to_s
      end
      unless mismatches.empty?
        raise BindingMismatch, "adjudication binding mismatch: #{mismatches.uniq.sort.join(', ')}"
      end

      true
    end

    def validate_independent_approval!(approval, context: "approval", producer: nil, adjudicator: nil)
      errors = []
      validate_approval_fields!(approval, context, errors, producer: producer, adjudicator: adjudicator)
      unless errors.uniq.empty?
        raise InvalidAdjudication, "#{context}: #{errors.uniq.join('; ')}"
      end

      true
    end

    # Hardens auto-discovery evidence (for example holdout_auto_discovery
    # specification approval) so a self-declared `approval_status` alone can
    # never count as independent approval.
    def validate_auto_discovery_independence!(evidence)
      unless evidence.is_a?(Hash)
        raise InvalidAdjudication, "auto_discovery_evidence_must_be_an_object"
      end

      ev = stringify(evidence)
      spec = ev["specification"].is_a?(Hash) ? ev["specification"] : ev
      producer = ev["producer"] || ev["generated_by"] || ev["author"] ||
                 spec["producer"] || spec["generated_by"] || spec["author"]

      if spec["self_declared"] == true
        raise InvalidAdjudication, "self_declared_approval_not_independent"
      end

      approval = spec["approval_record"] || spec["independent_approval"] || spec["approval"]
      if approval.nil?
        if spec["approval_status"].to_s == "independently_approved" || spec["approved"] == true
          raise InvalidAdjudication, "self_declared_approval_status_alone_is_not_independent"
        end
        raise InvalidAdjudication, "missing_independent_approval_record"
      end

      unless approval.is_a?(Hash)
        raise InvalidAdjudication, "self_declared_approval_not_independent"
      end

      if spec["approval_status"].to_s == "independently_approved" &&
         !approval.key?("approval_id") && !approval.key?("approval_record_sha256")
        raise InvalidAdjudication, "self_declared_approval_status_alone_is_not_independent"
      end

      validate_independent_approval!(
        approval,
        context: "auto_discovery.specification.approval",
        producer: producer,
        adjudicator: spec["adjudicator"]
      )
    end

    def auto_discovery_independent?(evidence)
      validate_auto_discovery_independence!(evidence)
      true
    rescue InvalidAdjudication
      false
    end
  end
end
