# frozen_string_literal: true

require "digest"
require "json"
require "time"

module RailsFormal
  # Issue #50 GAP.50.1-GAP.50.4: Rails initial-release criteria, 13-area
  # ownership, and reproducible KPI aggregation from raw data.
  #
  # The gate never accepts a precomputed self-declared pass. It binds a fixed
  # criteria version to raw data, computes each metric, and separates
  # measurement completion from target attainment:
  #   - status: "met" | "unmet" | "unmeasured"
  #   - measurement_status: "complete" | "incomplete" | "not_measured" | "invalid"
  #
  # Empty denominators, missing required fields/provenance, and stale evidence
  # are unmet. Artificial mutations are rejected when mixed with real defects
  # (or separated and excluded when explicitly requested), and never count as
  # real-defect or real-refactoring results. Old criteria versions are rejected
  # rather than reusing an old pass. The aggregate explicitly disclaims
  # language-wide equivalence and defect-free claims.
  module Gap50ReleaseGate
    SCHEMA_VERSION = 1
    ISSUE_ID = 50
    WORK_IDS = %w[GAP.50.1 GAP.50.2 GAP.50.3 GAP.50.4].freeze
    CRITERIA_KIND = "rails_formal_gap50_release_criteria"
    DATASET_KIND = "rails_formal_gap50_raw_data"
    REPORT_KIND = "rails_formal_gap50_release_gate_report"
    REGENERATION_KIND = "rails_formal_gap50_report_regeneration"
    DEFAULT_CRITERIA_PATH = "rails_formal/release_criteria_gap50.json"
    CRITERIA_VERSION = "gap50-release-criteria-v1"
    REQUIRED_AREA_COUNT = 13
    REPOSITORY_ROOT = File.expand_path("../..", __dir__)
    HASH_PATTERN = /\A[0-9a-f]{64}\z/i
    COMMIT_PATTERN = /\A[0-9a-f]{7,40}\z/i

    NON_CLAIM_FLAGS = %w[
      language_wide_equivalence
      defect_free
      all_languages_equivalent
      all_properties_proved
    ].freeze

    FORBIDDEN_OVERCLAIM_KEYS = (NON_CLAIM_FLAGS + %w[no_defects]).freeze
    REQUIRED_PUBLICATION_KINDS = %w[maintenance_cost negative_result].freeze
    REQUIRED_ADOPTION_KINDS = %w[external_adoption recovery].freeze
    REQUIRED_CONDITIONS = %w[baseline ai_assisted].freeze
    REAL_DEFECT_LABELS = %w[
      real_defect historical_real_defect oss_defect real real_oss_defect defect bug
    ].freeze
    ARTIFICIAL_LABELS = %w[
      artificial artificial_mutation mutation mutant synthetic synthetic_mutation
    ].freeze

    class CheckError < StandardError
      attr_reader :reason

      def initialize(reason, detail)
        @reason = reason
        super(detail)
      end
    end

    class MetricError < StandardError
      attr_reader :reason, :measurement_status

      def initialize(reason, measurement_status: "incomplete")
        @reason = reason
        @measurement_status = measurement_status
        super(reason)
      end
    end

    module_function

    # ---- JSON/digest/time helpers --------------------------------------------------------

    def canonical_value(value)
      case value
      when Hash
        value.keys.sort_by(&:to_s).to_h { |key| [key.to_s, canonical_value(value[key])] }
      when Array
        value.map { |item| canonical_value(item) }
      else
        value
      end
    end

    def canonical_json(value)
      JSON.generate(canonical_value(value))
    end

    def digest_json(value)
      Digest::SHA256.hexdigest(canonical_json(value))
    end

    def deep_copy(value)
      case value
      when Hash
        value.each_with_object({}) { |(key, item), copy| copy[key] = deep_copy(item) }
      when Array
        value.map { |item| deep_copy(item) }
      else
        value
      end
    end

    def load_json(path, label)
      raise CheckError.new("missing_file", "#{label} not found: #{path}") unless File.file?(path)

      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise CheckError.new("invalid_json", "#{label} is invalid JSON: #{error.message}")
    end

    def parse_time(value)
      return nil if value.nil? || value.to_s.strip.empty?

      Time.iso8601(value.to_s).utc
    rescue ArgumentError
      nil
    end

    def coerce_time(value)
      return value.utc if value.is_a?(Time)

      parsed = parse_time(value)
      raise CheckError.new("invalid_time", "now must be a Time or ISO8601 timestamp") if parsed.nil?

      parsed
    end

    def round_number(value)
      value.to_f.round(6)
    end

    def percent(numerator, denominator)
      round_number(numerator.to_f / denominator * 100.0)
    end

    def median(values)
      sorted = values.sort
      length = sorted.length
      middle = length / 2
      if length.odd?
        sorted[middle].to_f
      else
        (sorted[middle - 1] + sorted[middle]) / 2.0
      end
    end

    # ---- Criteria definition -------------------------------------------------------------

    def load_criteria(root: REPOSITORY_ROOT, criteria_path: nil)
      root = File.expand_path(root)
      absolute = File.expand_path(criteria_path || DEFAULT_CRITERIA_PATH, root)
      document = load_json(absolute, "GAP.50 release criteria")
      validate_criteria_shape!(document)
      document
    end

    def validate_criteria_shape!(document)
      raise CheckError.new("invalid_schema", "criteria must be an object") unless document.is_a?(Hash)

      unless document["schema_version"] == SCHEMA_VERSION &&
             document["kind"] == CRITERIA_KIND &&
             document["issue_id"] == ISSUE_ID
        raise CheckError.new("invalid_schema", "criteria schema_version/kind/issue_id is invalid")
      end

      unless Array(document["work_ids"]).sort == WORK_IDS.sort &&
             document["criteria_version"] == CRITERIA_VERSION
        raise CheckError.new("invalid_schema", "criteria work_ids or criteria_version is invalid")
      end

      unless document["pinning"].is_a?(Hash) &&
             document["freshness"].is_a?(Hash) &&
             document["freshness"]["max_age_hours"].is_a?(Numeric) &&
             document["freshness"]["max_age_hours"].positive?
        raise CheckError.new("invalid_schema", "criteria pinning/freshness metadata is invalid")
      end

      areas = document["areas"]
      unless areas.is_a?(Array) && areas.length == REQUIRED_AREA_COUNT
        raise CheckError.new("invalid_area_ownership",
                             "criteria.areas must contain exactly #{REQUIRED_AREA_COUNT} areas")
      end

      area_ids = []
      areas.each_with_index do |area, index|
        raise CheckError.new("invalid_area_ownership", "areas[#{index}] must be an object") unless area.is_a?(Hash)

        id = area["id"]
        unless id.is_a?(String) && !id.empty?
          raise CheckError.new("invalid_area_ownership", "areas[#{index}].id must be a non-empty string")
        end
        raise CheckError.new("duplicate_area_id", "duplicate area id #{id.inspect}") if area_ids.include?(id)

        area_ids << id
        owner = area["owner_issue"]
        unless owner.is_a?(Integer) && owner.positive?
          raise CheckError.new("invalid_area_owner", "areas[#{index}].owner_issue must be a positive integer")
        end
        owners = area["owner_issues"]
        unless owners.is_a?(Array) && !owners.empty? &&
               owners.all? { |entry| entry.is_a?(Integer) && entry.positive? }
          raise CheckError.new("invalid_area_owner", "areas[#{index}].owner_issues must be positive integers")
        end
        criterion_ids = area["criterion_ids"]
        unless criterion_ids.is_a?(Array) && !criterion_ids.empty? &&
               (criterion_ids - WORK_IDS).empty?
          raise CheckError.new("invalid_area_criteria",
                               "areas[#{index}].criterion_ids must be a subset of #{WORK_IDS.inspect}")
        end
      end

      covered = areas.flat_map { |area| area["criterion_ids"] }.uniq.sort
      unless covered == WORK_IDS.sort
        raise CheckError.new("missing_area_criteria", "13 areas must cover all four GAP.50 criteria")
      end

      criteria = document["criteria"]
      unless criteria.is_a?(Hash) && criteria.keys.sort == WORK_IDS.sort
        raise CheckError.new("invalid_schema", "criteria must define exactly #{WORK_IDS.inspect}")
      end

      metric_ids = []
      WORK_IDS.each do |criterion_id|
        criterion = criteria[criterion_id]
        unless criterion.is_a?(Hash)
          raise CheckError.new("invalid_schema", "criteria.#{criterion_id} must be an object")
        end
        owners = criterion["owner_issues"]
        unless criterion["work_id"] == criterion_id &&
               owners.is_a?(Array) && !owners.empty? &&
               owners.all? { |entry| entry.is_a?(Integer) && entry.positive? }
          raise CheckError.new("invalid_schema", "criteria.#{criterion_id} identity/owner_issues is invalid")
        end
        unless %w[unmet unmeasured].include?(criterion["missing_policy"])
          raise CheckError.new("invalid_schema",
                               "criteria.#{criterion_id}.missing_policy must be unmet or unmeasured")
        end

        metrics = criterion["metrics"]
        unless metrics.is_a?(Array) && !metrics.empty?
          raise CheckError.new("invalid_metric", "criteria.#{criterion_id}.metrics must be a non-empty array")
        end
        metrics.each_with_index do |metric, index|
          raise CheckError.new("invalid_metric", "criteria.#{criterion_id}.metrics[#{index}] must be an object") unless metric.is_a?(Hash)

          metric_id = metric["id"]
          unless metric_id.is_a?(String) && !metric_id.empty?
            raise CheckError.new("invalid_metric", "criteria.#{criterion_id}.metrics[#{index}].id is missing")
          end
          if metric_ids.include?(metric_id)
            raise CheckError.new("duplicate_metric_id", "duplicate metric id #{metric_id.inspect}")
          end

          metric_ids << metric_id
          %w[kind source_key unit aggregation operator].each do |key|
            value = metric[key]
            unless value.is_a?(String) && !value.empty?
              raise CheckError.new("invalid_metric", "metric #{metric_id} field #{key} must be a non-empty string")
            end
          end
          unless metric["threshold"].is_a?(Numeric)
            raise CheckError.new("invalid_metric", "metric #{metric_id} threshold must be numeric")
          end
          unless %w[>= <= > < ==].include?(metric["operator"])
            raise CheckError.new("invalid_metric", "metric #{metric_id} operator is unsupported")
          end
          metric_owners = metric["owner_issues"]
          unless metric_owners.is_a?(Array) && !metric_owners.empty? &&
                 metric_owners.all? { |entry| entry.is_a?(Integer) && entry.positive? }
            raise CheckError.new("invalid_metric", "metric #{metric_id} must declare positive integer owner_issues")
          end
        end
      end

      non_claims = document["non_claims"]
      unless non_claims.is_a?(Hash) &&
             NON_CLAIM_FLAGS.all? { |flag| non_claims[flag] == false }
        raise CheckError.new("invalid_non_claims",
                             "criteria.non_claims must explicitly set every overclaim flag to false")
      end
      true
    end

    def validate_dataset_shape!(dataset)
      raise CheckError.new("invalid_schema", "raw data dataset must be an object") unless dataset.is_a?(Hash)

      unless dataset["schema_version"] == SCHEMA_VERSION && dataset["kind"] == DATASET_KIND
        raise CheckError.new("invalid_schema", "raw data schema_version/kind is invalid")
      end
      if dataset.key?("issue_id") && dataset["issue_id"] != ISSUE_ID
        raise CheckError.new("invalid_schema", "raw data issue_id must be #{ISSUE_ID}")
      end
      unless dataset["criteria_version"].is_a?(String) && !dataset["criteria_version"].empty?
        raise CheckError.new("invalid_schema", "raw data criteria_version is required")
      end
      if dataset.key?("criteria_sha256") && !dataset["criteria_sha256"].nil? &&
         !(dataset["criteria_sha256"].is_a?(String) && dataset["criteria_sha256"].match?(HASH_PATTERN))
        raise CheckError.new("invalid_schema", "raw data criteria_sha256 must be a SHA-256 hex digest")
      end
      raw_data = dataset["raw_data"]
      unless raw_data.nil? || raw_data.is_a?(Hash)
        raise CheckError.new("invalid_schema", "raw data raw_data must be an object")
      end
      if dataset.key?("claims") && !dataset["claims"].nil? && !dataset["claims"].is_a?(Hash)
        raise CheckError.new("invalid_schema", "raw data claims must be an object")
      end
      true
    end

    # ---- Notes and report helpers --------------------------------------------------------

    def non_claim_flags
      {
        "language_wide_equivalence" => false,
        "defect_free" => false,
        "all_languages_equivalent" => false,
        "all_properties_proved" => false,
        "scope_note" => "Aggregation is limited to the pinned GAP.50 criteria and supplied raw data; " \
                        "it makes no claim of language-wide equivalence, absence of defects, or unmeasured guarantees."
      }
    end

    def overclaim_claims?(claims)
      return false unless claims.is_a?(Hash)

      FORBIDDEN_OVERCLAIM_KEYS.any? { |key| claims[key] == true }
    end

    def safe_digest(document)
      digest_json(document)
    rescue StandardError
      nil
    end

    def rejected_report(reason, detail, criteria: nil, extra: {})
      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "status" => "rejected",
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "release_status" => "not_evaluated",
        "reason" => reason,
        "detail" => detail,
        "non_claims" => non_claim_flags
      }
      if criteria.is_a?(Hash) && criteria["criteria_version"].is_a?(String)
        report["criteria_version"] = criteria["criteria_version"]
        report["criteria_sha256"] = safe_digest(criteria)
      end
      report.merge(extra)
    end

    def rejected_regeneration(reason, detail, extra: {})
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REGENERATION_KIND,
        "status" => "rejected",
        "issue_id" => ISSUE_ID,
        "reason" => reason,
        "detail" => detail
      }.merge(extra)
    end

    def base_row(criterion_id, metric)
      {
        "criterion_id" => criterion_id,
        "metric_id" => metric.fetch("id"),
        "owner_issues" => Array(metric["owner_issues"]).dup,
        "source_issues" => Array(metric["source_issues"] || metric["owner_issues"]).dup,
        "kind" => metric.fetch("kind"),
        "source_key" => metric.fetch("source_key"),
        "unit" => metric.fetch("unit"),
        "operator" => metric.fetch("operator"),
        "threshold" => metric.fetch("threshold"),
        "aggregation" => metric.fetch("aggregation"),
        "status" => "unmeasured",
        "attainment_status" => "unmeasured",
        "measurement_status" => "not_measured",
        "measurement_complete" => false,
        "value" => nil,
        "numerator" => nil,
        "denominator" => nil,
        "raw_data_ids" => [],
        "details" => {},
        "reason" => nil
      }
    end

    def compare_threshold(value, operator, threshold)
      return false unless value.is_a?(Numeric) && threshold.is_a?(Numeric)

      epsilon = 1e-9
      case operator
      when ">=" then value >= threshold - epsilon
      when "<=" then value <= threshold + epsilon
      when ">" then value > threshold + epsilon
      when "<" then value < threshold - epsilon
      when "==" then (value - threshold).abs <= epsilon
      else false
      end
    end

    # ---- Provenance/freshness and mutation separation ------------------------------------

    def provenance_issues_for(dataset, criteria_document, reference_time)
      issues = []
      commit = dataset["commit"]
      unless commit.is_a?(String) && commit.match?(COMMIT_PATTERN)
        issues << "missing_or_invalid_commit"
      end
      artifact_sha256 = dataset["artifact_sha256"]
      unless artifact_sha256.is_a?(String) && artifact_sha256.match?(HASH_PATTERN)
        issues << "missing_or_invalid_artifact_sha256"
      end
      observed_at = parse_time(dataset["observed_at"])
      if observed_at.nil?
        issues << "missing_or_invalid_observed_at"
      else
        max_age_hours = criteria_document.dig("freshness", "max_age_hours") || 168
        age_hours = (reference_time - observed_at) / 3600.0
        if age_hours < -0.1
          issues << "future_observed_at"
        elsif age_hours > max_age_hours
          issues << "stale_evidence"
        end
      end
      issues
    end

    def origin_labels(record)
      %w[origin kind source_type source classification type].filter_map do |key|
        value = record[key]
        value.is_a?(String) ? value.downcase : nil
      end
    end

    def artificial_record?(record)
      return false unless record.is_a?(Hash)
      return true if %w[artificial synthetic mutation mutated].any? { |key| record[key] == true }

      origin_labels(record).any? do |label|
        ARTIFICIAL_LABELS.include?(label) ||
          label.include?("mutation") || label.include?("mutant") ||
          label.include?("synthetic") || label.include?("artificial")
      end
    end

    def defect_origin_recognized?(record)
      return true if artificial_record?(record)

      origin_labels(record).any? { |label| REAL_DEFECT_LABELS.include?(label) }
    end

    def refactoring_origin_recognized?(record)
      return true if artificial_record?(record)

      origin_labels(record).any? do |label|
        %w[real_refactoring refactoring real semantic_refactoring].include?(label)
      end
    end

    def analyze_artificial_mutations(raw_data, separate:)
      removals = {}
      records_found = []
      sources = [
        ["GAP.50.2", "historical_real_defects", "real_defects"],
        ["GAP.50.3", "real_refactorings", "real_refactorings"]
      ]
      defect_mixed = false

      sources.each do |criterion_id, source_key, label|
        section = raw_data[criterion_id]
        next unless section.is_a?(Hash) && section[source_key].is_a?(Array)

        section[source_key].each_with_index do |record, index|
          next unless record.is_a?(Hash)
          next unless artificial_record?(record)

          defect_mixed = true if label == "real_defects"
          records_found << {
            "criterion_id" => criterion_id,
            "source_key" => source_key,
            "record_index" => index,
            "record_id" => record_id_at(record, index)
          }
          (removals[[criterion_id, source_key]] ||= []) << index
        end
      end

      if records_found.empty?
        return { "rejected" => false, "removals" => {}, "records" => [], "separated" => false }
      end

      unless separate
        reason = defect_mixed ? "artificial_mutation_mixed_with_real_defects" :
                                "artificial_mutation_mixed_with_real_refactorings"
        return {
          "rejected" => true,
          "reason" => reason,
          "detail" => "artificial mutations were mixed into real evidence; reject or explicitly separate them and never count them as real results",
          "removals" => {},
          "records" => records_found,
          "separated" => false
        }
      end

      {
        "rejected" => false,
        "removals" => removals,
        "records" => records_found,
        "separated" => true
      }
    end

    def apply_removals!(raw_data, removals)
      removals.each do |(criterion_id, source_key), indices|
        records = raw_data.dig(criterion_id, source_key)
        next unless records.is_a?(Array)

        indices.sort.reverse_each do |index|
          records.delete_at(index) if index >= 0 && index < records.length
        end
      end
    end

    # ---- Field and record helpers ---------------------------------------------------------

    def record_id_at(record, index)
      if record.is_a?(Hash) && record["id"].is_a?(String) && !record["id"].empty?
        record["id"]
      else
        "record[#{index}]"
      end
    end

    def record_ids(records, source_key)
      records.each_with_index.map { |record, index| record_id_at(record, index) }
    end

    def safe_raw_ids(raw_section, metric)
      key = metric["source_key"]
      return [] unless raw_section.is_a?(Hash) && raw_section[key].is_a?(Array)

      record_ids(raw_section[key], key)
    rescue StandardError
      []
    end

    def require_record!(record)
      raise MetricError.new("invalid_record", measurement_status: "invalid") unless record.is_a?(Hash)

      record
    end

    def required_string_field!(record, key)
      value = record[key]
      return value if value.is_a?(String) && !value.empty?

      raise MetricError.new("missing_or_invalid_field:#{key}")
    end

    def boolean_field!(record, key)
      value = record[key]
      return value if value == true || value == false

      raise MetricError.new("missing_or_invalid_field:#{key}")
    end

    def finite_number_field!(record, key, minimum: nil)
      value = record[key]
      unless value.is_a?(Numeric) && value.to_f.finite?
        raise MetricError.new("missing_or_invalid_field:#{key}")
      end
      unless minimum.nil? || value.to_f >= minimum
        raise MetricError.new("field_out_of_range:#{key}")
      end

      value.to_f
    end

    def source_records!(raw_section, metric)
      key = metric.fetch("source_key")
      unless raw_section.key?(key)
        raise MetricError.new("missing_raw_data_source:#{key}")
      end

      records = raw_section[key]
      unless records.is_a?(Array)
        raise MetricError.new("invalid_raw_data_source:#{key}", measurement_status: "invalid")
      end
      if records.empty?
        raise MetricError.new("empty_denominator")
      end

      records
    end

    # ---- Metric computation ---------------------------------------------------------------

    def compute_metric(metric, raw_section)
      kind = metric.fetch("kind")
      key = metric.fetch("source_key")
      records = source_records!(raw_section, metric)
      raw_ids = record_ids(records, key)

      case kind
      when "required_ci_rate"
        total = 0
        passed = 0
        status_counts = Hash.new(0)
        records.each do |raw_record|
          record = require_record!(raw_record)
          required = record.key?("required") ? boolean_field!(record, "required") : true
          next unless required

          status = record["status"]
          unless status.is_a?(String) && !status.empty?
            raise MetricError.new("missing_or_invalid_field:status")
          end

          total += 1
          status_counts[status] += 1
          passed += 1 if %w[success passed].include?(status)
        end
        raise MetricError.new("empty_denominator") if total.zero?

        {
          value: percent(passed, total),
          numerator: passed,
          denominator: total,
          raw_ids: raw_ids,
          details: { "required_status_counts" => status_counts }
        }

      when "counterexample_rejection_rate"
        rejected = 0
        not_rejected_ids = []
        records.each_with_index do |raw_record, index|
          record = require_record!(raw_record)
          is_rejected = boolean_field!(record, "rejected")
          if is_rejected
            rejected += 1
          else
            not_rejected_ids << record_id_at(record, index)
          end
        end
        {
          value: percent(rejected, records.length),
          numerator: rejected,
          denominator: records.length,
          raw_ids: raw_ids,
          details: { "not_rejected_ids" => not_rejected_ids }
        }

      when "acceptance_evidence_mapping_rate"
        mapped = 0
        unmapped_ids = []
        records.each_with_index do |raw_record, index|
          record = require_record!(raw_record)
          evidence_ids = record["evidence_ids"]
          valid = evidence_ids.is_a?(Array) && !evidence_ids.empty? &&
                  evidence_ids.all? { |entry| entry.is_a?(String) && !entry.empty? } &&
                  record["mapped"] != false
          if valid
            mapped += 1
          else
            unmapped_ids << record_id_at(record, index)
          end
        end
        {
          value: percent(mapped, records.length),
          numerator: mapped,
          denominator: records.length,
          raw_ids: raw_ids,
          details: { "unmapped_condition_ids" => unmapped_ids }
        }

      when "scope_disclosure_rate"
        disclosed = 0
        undisclosed_ids = []
        records.each_with_index do |raw_record, index|
          record = require_record!(raw_record)
          is_disclosed = record["disclosure_state"] == "disclosed" || record["disclosed"] == true
          if is_disclosed
            disclosed += 1
          else
            undisclosed_ids << record_id_at(record, index)
          end
        end
        {
          value: percent(disclosed, records.length),
          numerator: disclosed,
          denominator: records.length,
          raw_ids: raw_ids,
          details: { "undisclosed_scope_item_ids" => undisclosed_ids }
        }

      when "warm_pr_p95"
        durations = records.map do |raw_record|
          record = require_record!(raw_record)
          finite_number_field!(record, "duration_minutes", minimum: 0.0)
        end
        sorted = durations.sort
        rank = (0.95 * sorted.length).ceil
        rank = 1 if rank < 1
        p95 = sorted[rank - 1]
        {
          value: round_number(p95),
          numerator: sorted.length,
          denominator: sorted.length,
          raw_ids: raw_ids,
          details: {
            "percentile_method" => "nearest_rank",
            "sample_count" => sorted.length,
            "sample_rank" => rank,
            "min_minutes" => round_number(sorted.first),
            "max_minutes" => round_number(sorted.last)
          }
        }

      when "adoption_recovery_rate"
        parsed = records.map do |raw_record|
          record = require_record!(raw_record)
          record_kind = required_string_field!(record, "kind")
          passed = boolean_field!(record, "passed")
          [record_kind, passed]
        end
        covered = REQUIRED_ADOPTION_KINDS.count do |required_kind|
          entries = parsed.select { |entry_kind, _| entry_kind == required_kind }
          !entries.empty? && entries.all? { |_, passed| passed }
        end
        {
          value: percent(covered, REQUIRED_ADOPTION_KINDS.length),
          numerator: covered,
          denominator: REQUIRED_ADOPTION_KINDS.length,
          raw_ids: raw_ids,
          details: {
            "covered_kinds" => REQUIRED_ADOPTION_KINDS.select do |required_kind|
              entries = parsed.select { |entry_kind, _| entry_kind == required_kind }
              !entries.empty? && entries.all? { |_, passed| passed }
            end
          }
        }

      when "unique_application_count"
        parsed = records.map do |raw_record|
          record = require_record!(raw_record)
          id = required_string_field!(record, "id")
          [id, artificial_record?(record)]
        end
        real_ids = parsed.reject { |_, synthetic| synthetic }.map(&:first).uniq.sort
        excluded_ids = parsed.select { |_, synthetic| synthetic }.map(&:first).uniq.sort
        {
          value: real_ids.length,
          numerator: real_ids.length,
          denominator: records.length,
          raw_ids: raw_ids,
          details: {
            "unique_real_application_ids" => real_ids,
            "excluded_synthetic_application_ids" => excluded_ids
          }
        }

      when "real_defect_count"
        real_ids = []
        invalid_origin_ids = []
        records.each_with_index do |raw_record, index|
          record = require_record!(raw_record)
          unless defect_origin_recognized?(record)
            invalid_origin_ids << record_id_at(record, index)
            next
          end
          next if artificial_record?(record)

          real_ids << required_string_field!(record, "id")
        end
        unique_real_ids = real_ids.uniq
        {
          value: unique_real_ids.length,
          numerator: unique_real_ids.length,
          denominator: records.length,
          raw_ids: raw_ids,
          details: {
            "unique_real_defect_count" => unique_real_ids.length,
            "duplicate_real_defect_count" => real_ids.length - unique_real_ids.length,
            "invalid_origin_defect_ids" => invalid_origin_ids
          }
        }

      when "classification_precision", "classification_recall"
        true_positive = 0
        false_positive = 0
        false_negative = 0
        true_negative = 0
        records.each do |raw_record|
          record = require_record!(raw_record)
          expected = boolean_field!(record, "expected")
          detected = boolean_field!(record, "detected")
          if expected && detected
            true_positive += 1
          elsif !expected && detected
            false_positive += 1
          elsif expected && !detected
            false_negative += 1
          else
            true_negative += 1
          end
        end
        counts = {
          "true_positives" => true_positive,
          "false_positives" => false_positive,
          "false_negatives" => false_negative,
          "true_negatives" => true_negative
        }
        if kind == "classification_precision"
          denominator = true_positive + false_positive
          raise MetricError.new("empty_denominator:no_predicted_positives") if denominator.zero?

          {
            value: percent(true_positive, denominator),
            numerator: true_positive,
            denominator: denominator,
            raw_ids: raw_ids,
            details: counts
          }
        else
          denominator = true_positive + false_negative
          raise MetricError.new("empty_denominator:no_actual_positives") if denominator.zero?

          {
            value: percent(true_positive, denominator),
            numerator: true_positive,
            denominator: denominator,
            raw_ids: raw_ids,
            details: counts
          }
        end

      when "comparative_additional_count"
        additional = {}
        records.each do |raw_record|
          record = require_record!(raw_record)
          defect_id = if record["defect_id"].is_a?(String) && !record["defect_id"].empty?
                        record["defect_id"]
                      else
                        required_string_field!(record, "id")
                      end
          detected_by_method = boolean_field!(record, "detected_by_method")
          detected_by_baseline = boolean_field!(record, "detected_by_baseline")
          additional[defect_id] = true if detected_by_method && !detected_by_baseline
        end
        {
          value: additional.length,
          numerator: additional.length,
          denominator: records.length,
          raw_ids: raw_ids,
          details: { "unique_additional_defect_ids" => additional.keys.sort }
        }

      when "minimal_reproduction_rate"
        reproduced = 0
        non_minimal_ids = []
        not_reproduced_ids = []
        records.each_with_index do |raw_record, index|
          record = require_record!(raw_record)
          minimal = boolean_field!(record, "minimal")
          did_reproduce = boolean_field!(record, "reproduced")
          non_minimal_ids << record_id_at(record, index) unless minimal
          not_reproduced_ids << record_id_at(record, index) unless did_reproduce
          reproduced += 1 if minimal && did_reproduce
        end
        {
          value: percent(reproduced, records.length),
          numerator: reproduced,
          denominator: records.length,
          raw_ids: raw_ids,
          details: {
            "non_minimal_ids" => non_minimal_ids,
            "not_reproduced_ids" => not_reproduced_ids
          }
        }

      when "median_reduction"
        baseline = []
        ai_assisted = []
        records.each do |raw_record|
          record = require_record!(raw_record)
          condition = required_string_field!(record, "condition")
          unless REQUIRED_CONDITIONS.include?(condition)
            raise MetricError.new("unknown_condition:#{condition}")
          end

          duration = finite_number_field!(record, "duration_seconds", minimum: 0.0)
          if condition == "baseline"
            baseline << duration
          else
            ai_assisted << duration
          end
        end
        raise MetricError.new("missing_condition:baseline") if baseline.empty?
        raise MetricError.new("missing_condition:ai_assisted") if ai_assisted.empty?

        baseline_median = median(baseline)
        raise MetricError.new("invalid_baseline_median") if baseline_median <= 0

        ai_median = median(ai_assisted)
        reduction = (baseline_median - ai_median) / baseline_median * 100.0
        {
          value: round_number(reduction),
          numerator: round_number(baseline_median - ai_median),
          denominator: round_number(baseline_median),
          raw_ids: raw_ids,
          details: {
            "baseline_median_seconds" => round_number(baseline_median),
            "ai_assisted_median_seconds" => round_number(ai_median),
            "baseline_count" => baseline.length,
            "ai_assisted_count" => ai_assisted.length
          }
        }

      when "accuracy_gain_points"
        baseline_correct, baseline_total = accuracy_counts(records, "baseline")
        ai_correct, ai_total = accuracy_counts(records, "ai_assisted")
        baseline_accuracy = baseline_correct.to_f / baseline_total * 100.0
        ai_accuracy = ai_correct.to_f / ai_total * 100.0
        gain = ai_accuracy - baseline_accuracy
        {
          value: round_number(gain),
          numerator: ai_correct,
          denominator: ai_total,
          raw_ids: raw_ids,
          details: {
            "baseline_accuracy_percent" => round_number(baseline_accuracy),
            "ai_assisted_accuracy_percent" => round_number(ai_accuracy),
            "baseline_correct" => baseline_correct,
            "baseline_total" => baseline_total,
            "ai_assisted_correct" => ai_correct,
            "ai_assisted_total" => ai_total
          }
        }

      when "accuracy_disclosure"
        baseline_correct, baseline_total = accuracy_counts(records, "baseline")
        ai_correct, ai_total = accuracy_counts(records, "ai_assisted")
        baseline_accuracy = baseline_correct.to_f / baseline_total * 100.0
        ai_accuracy = ai_correct.to_f / ai_total * 100.0
        delta = ai_accuracy - baseline_accuracy
        {
          value: 100.0,
          numerator: 100,
          denominator: 100,
          raw_ids: raw_ids,
          details: {
            "baseline_accuracy_percent" => round_number(baseline_accuracy),
            "ai_assisted_accuracy_percent" => round_number(ai_accuracy),
            "accuracy_delta_points" => round_number(delta),
            "accuracy_declined" => delta.negative?,
            "accuracy_drop_disclosed" => true
          }
        }

      when "real_refactoring_count"
        verified_units = []
        unverified_ids = []
        invalid_origin_ids = []
        records.each_with_index do |raw_record, index|
          record = require_record!(raw_record)
          unless refactoring_origin_recognized?(record)
            invalid_origin_ids << record_id_at(record, index)
            next
          end
          next if artificial_record?(record)

          unit = required_string_field!(record, "change_unit")
          verified = boolean_field!(record, "semantic_preservation_verified")
          if verified
            verified_units << unit
          else
            unverified_ids << record_id_at(record, index)
          end
        end
        unique_units = verified_units.uniq
        {
          value: unique_units.length,
          numerator: unique_units.length,
          denominator: records.length,
          raw_ids: raw_ids,
          details: {
            "unique_verified_change_units" => unique_units.sort,
            "unverified_refactoring_ids" => unverified_ids,
            "invalid_origin_refactoring_ids" => invalid_origin_ids
          }
        }

      when "anonymous_publication_rate"
        parsed = records.map do |raw_record|
          record = require_record!(raw_record)
          record_kind = required_string_field!(record, "kind")
          anonymous = boolean_field!(record, "anonymous")
          public_record = boolean_field!(record, "public")
          contains_identifiers = record["contains_identifiers"]
          unless contains_identifiers.nil? || contains_identifiers == true || contains_identifiers == false
            raise MetricError.new("missing_or_invalid_field:contains_identifiers", measurement_status: "invalid")
          end

          [record_kind, anonymous, public_record, contains_identifiers == true]
        end
        unsafe = parsed.select { |_, anonymous, public_record, identifiers| !anonymous || !public_record || identifiers }
        unless unsafe.empty?
          raise MetricError.new("unsafe_publication_record", measurement_status: "invalid")
        end

        covered = REQUIRED_PUBLICATION_KINDS.select do |required_kind|
          parsed.any? { |entry_kind, *| entry_kind == required_kind }
        end
        {
          value: percent(covered.length, REQUIRED_PUBLICATION_KINDS.length),
          numerator: covered.length,
          denominator: REQUIRED_PUBLICATION_KINDS.length,
          raw_ids: raw_ids,
          details: { "covered_publication_kinds" => covered }
        }

      else
        raise MetricError.new("unknown_metric_kind:#{kind}")
      end
    end

    def accuracy_counts(records, condition)
      correct = 0
      total = 0
      records.each do |raw_record|
        record = require_record!(raw_record)
        record_condition = required_string_field!(record, "condition")
        unless REQUIRED_CONDITIONS.include?(record_condition)
          raise MetricError.new("unknown_condition:#{record_condition}")
        end

        is_correct = boolean_field!(record, "correct")
        next unless record_condition == condition

        total += 1
        correct += 1 if is_correct
      end
      raise MetricError.new("missing_condition:#{condition}") if total.zero?

      [correct, total]
    end

    # ---- Row evaluation -------------------------------------------------------------------

    def evaluate_data_metric(criterion_id, metric, raw_section, section_present,
                             criteria_document, provenance_issues)
      row = base_row(criterion_id, metric)
      unless section_present
        policy = criteria_document.dig("criteria", criterion_id, "missing_policy") || "unmet"
        if policy == "unmet"
          return row.merge(
            "status" => "unmet",
            "attainment_status" => "unmet",
            "measurement_status" => "not_measured",
            "measurement_complete" => false,
            "reason" => "missing_raw_data_section"
          )
        end

        return row.merge(
          "status" => "unmeasured",
          "attainment_status" => "unmeasured",
          "measurement_status" => "not_measured",
          "measurement_complete" => false,
          "reason" => "measurement_not_started"
        )
      end

      unless raw_section.is_a?(Hash)
        return row.merge(
          "status" => "unmet",
          "attainment_status" => "unmet",
          "measurement_status" => "invalid",
          "measurement_complete" => false,
          "reason" => "invalid_raw_data_section"
        )
      end

      begin
        computed = compute_metric(metric, raw_section)
      rescue MetricError => error
        return row.merge(
          "status" => "unmet",
          "attainment_status" => "unmet",
          "measurement_status" => error.measurement_status,
          "measurement_complete" => false,
          "raw_data_ids" => safe_raw_ids(raw_section, metric),
          "reason" => error.reason
        )
      end

      value = computed.fetch(:value)
      raw_ids = computed.fetch(:raw_ids)
      details = computed[:details] || {}

      unless provenance_issues.empty?
        return row.merge(
          "status" => "unmet",
          "attainment_status" => "unmet",
          "measurement_status" => "invalid",
          "measurement_complete" => false,
          "value" => value,
          "numerator" => computed[:numerator],
          "denominator" => computed[:denominator],
          "raw_data_ids" => raw_ids,
          "details" => details,
          "reason" => "provenance:#{provenance_issues.join(',')}"
        )
      end

      met = compare_threshold(value, metric.fetch("operator"), metric.fetch("threshold"))
      row.merge(
        "status" => met ? "met" : "unmet",
        "attainment_status" => met ? "met" : "unmet",
        "measurement_status" => "complete",
        "measurement_complete" => true,
        "value" => value,
        "numerator" => computed[:numerator],
        "denominator" => computed[:denominator],
        "raw_data_ids" => raw_ids,
        "details" => details,
        "reason" => met ? "threshold_met" : "threshold_not_met"
      )
    end

    def find_metric_definition(criteria_document, criterion_id, metric_id)
      criteria_document.dig("criteria", criterion_id, "metrics")&.find { |metric| metric["id"] == metric_id }
    end

    def evaluate_structural_metric(criterion_id, metric, data_rows, criteria_document,
                                   raw_data, dataset, criteria_sha256)
      row = base_row(criterion_id, metric)
      kind = metric.fetch("kind")
      raw_ids = data_rows.map { |entry| "#{entry['criterion_id']}:#{entry['metric_id']}" }

      value, numerator, denominator, details =
        case kind
        when "traceability_self_check"
          total = data_rows.length
          traced = data_rows.count do |data_row|
            row_criterion = data_row["criterion_id"]
            row_metric = find_metric_definition(criteria_document, row_criterion, data_row["metric_id"])
            source_key = row_metric && row_metric["source_key"]
            section = raw_data[row_criterion]
            section.is_a?(Hash) && source_key &&
              section.key?(source_key) && section[source_key].is_a?(Array) &&
              data_row["raw_data_ids"].is_a?(Array) &&
              !data_row["aggregation"].to_s.empty? &&
              %w[met unmet unmeasured].include?(data_row["status"]) &&
              !data_row["measurement_status"].to_s.empty?
          end
          [percent(traced, total), traced, total,
           { "traced_metric_count" => traced, "data_metric_count" => total }]

        when "version_reuse_rejection_self_check"
          version_ok = dataset["criteria_version"] == criteria_document["criteria_version"]
          digest_ok = !dataset.key?("criteria_sha256") ||
                      dataset["criteria_sha256"].nil? ||
                      dataset["criteria_sha256"] == criteria_sha256
          matched = version_ok && digest_ok ? 1 : 0
          [percent(matched, 1), matched, 1,
           {
             "criteria_version" => criteria_document["criteria_version"],
             "dataset_criteria_version" => dataset["criteria_version"],
             "criteria_sha256" => criteria_sha256,
             "old_version_reuse_rejected" => true
           }]

        when "unmet_owner_display_self_check"
          total = data_rows.length
          valid = data_rows.count do |data_row|
            owners = Array(data_row["owner_issues"])
            row_valid = !owners.empty? &&
                        owners.all? { |owner| owner.is_a?(Integer) && owner.positive? }
            if data_row["status"] == "met"
              row_valid
            else
              row_valid && data_row.key?("owner_issues")
            end
          end
          unmet_owner_rows = data_rows.reject { |entry| entry["status"] == "met" }.map do |entry|
            {
              "metric_id" => entry["metric_id"],
              "status" => entry["status"],
              "owner_issues" => entry["owner_issues"]
            }
          end
          [percent(valid, total), valid, total,
           { "unmet_items_with_owner" => unmet_owner_rows }]

        when "measurement_attainment_separation_self_check"
          total = data_rows.length
          valid = data_rows.count do |data_row|
            data_row.key?("measurement_status") &&
              %w[complete incomplete not_measured invalid].include?(data_row["measurement_status"]) &&
              data_row.key?("status") &&
              %w[met unmet unmeasured].include?(data_row["status"]) &&
              data_row.key?("measurement_complete")
          end
          [percent(valid, total), valid, total,
           {
             "measurement_statuses" => data_rows.map { |entry| entry["measurement_status"] }.uniq.sort,
             "attainment_statuses" => data_rows.map { |entry| entry["status"] }.uniq.sort
           }]

        when "non_overclaim_self_check"
          flags = non_claim_flags
          matched = NON_CLAIM_FLAGS.count { |flag| flags[flag] == false }
          [percent(matched, NON_CLAIM_FLAGS.length), matched, NON_CLAIM_FLAGS.length,
           { "non_claim_flags" => NON_CLAIM_FLAGS.to_h { |flag| [flag, flags[flag]] } }]

        else
          raise MetricError.new("unknown_metric_kind:#{kind}")
        end

      met = compare_threshold(value, metric.fetch("operator"), metric.fetch("threshold"))
      row.merge(
        "status" => met ? "met" : "unmet",
        "attainment_status" => met ? "met" : "unmet",
        "measurement_status" => "complete",
        "measurement_complete" => true,
        "value" => value,
        "numerator" => numerator,
        "denominator" => denominator,
        "raw_data_ids" => raw_ids,
        "details" => details,
        "reason" => met ? "threshold_met" : "threshold_not_met"
      )
    rescue MetricError => error
      row.merge(
        "status" => "unmet",
        "attainment_status" => "unmet",
        "measurement_status" => error.measurement_status,
        "measurement_complete" => false,
        "raw_data_ids" => raw_ids,
        "reason" => error.reason
      )
    end

    # ---- Evaluation entry points ----------------------------------------------------------

    def evaluate(dataset, criteria: nil, root: REPOSITORY_ROOT, criteria_path: nil,
                 now: Time.now.utc, separate_artificial_mutations: false)
      root = File.expand_path(root)
      criteria_document = criteria || load_criteria(root: root, criteria_path: criteria_path)
      validate_criteria_shape!(criteria_document)
      validate_dataset_shape!(dataset)

      expected_version = criteria_document.fetch("criteria_version")
      if dataset["criteria_version"] != expected_version
        return rejected_report(
          "stale_criteria_version",
          "raw data criteria_version #{dataset['criteria_version'].inspect} does not match current criteria version #{expected_version.inspect}; old-version passes cannot be reused",
          criteria: criteria_document
        )
      end

      criteria_sha256 = digest_json(criteria_document)
      if dataset.key?("criteria_sha256") && !dataset["criteria_sha256"].nil? &&
         dataset["criteria_sha256"] != criteria_sha256
        return rejected_report(
          "criteria_digest_mismatch",
          "raw data criteria_sha256 does not match the current criteria definition",
          criteria: criteria_document
        )
      end

      if overclaim_claims?(dataset["claims"])
        return rejected_report(
          "overclaim_not_allowed",
          "raw data requests language-wide equivalence or defect-free claims that this aggregation cannot support",
          criteria: criteria_document
        )
      end

      reference_time = coerce_time(now)
      provenance_issues = provenance_issues_for(dataset, criteria_document, reference_time)
      raw_data = dataset["raw_data"].is_a?(Hash) ? deep_copy(dataset["raw_data"]) : {}

      mutation_analysis = analyze_artificial_mutations(
        raw_data, separate: separate_artificial_mutations
      )
      if mutation_analysis["rejected"]
        return rejected_report(
          mutation_analysis.fetch("reason"),
          mutation_analysis.fetch("detail"),
          criteria: criteria_document,
          extra: {
            "artificial_mutations" => mutation_analysis.fetch("records"),
            "artificial_mutation_mode" => "reject"
          }
        )
      end
      apply_removals!(raw_data, mutation_analysis.fetch("removals"))

      data_rows = []
      %w[GAP.50.1 GAP.50.2 GAP.50.3].each do |criterion_id|
        criterion = criteria_document.dig("criteria", criterion_id)
        section_present = raw_data.key?(criterion_id)
        raw_section = raw_data[criterion_id]
        criterion.fetch("metrics").each do |metric|
          data_rows << evaluate_data_metric(
            criterion_id, metric, raw_section, section_present,
            criteria_document, provenance_issues
          )
        end
      end

      structural_rows = []
      criteria_document.dig("criteria", "GAP.50.4").fetch("metrics").each do |metric|
        structural_rows << evaluate_structural_metric(
          "GAP.50.4", metric, data_rows, criteria_document,
          raw_data, dataset, criteria_sha256
        )
      end

      all_rows = data_rows + structural_rows
      unmet_items = all_rows.select { |entry| entry["status"] == "unmet" }.map do |entry|
        {
          "criterion_id" => entry["criterion_id"],
          "metric_id" => entry["metric_id"],
          "owner_issues" => entry["owner_issues"],
          "reason" => entry["reason"],
          "measurement_status" => entry["measurement_status"]
        }
      end
      unmeasured_items = all_rows.select { |entry| entry["status"] == "unmeasured" }.map do |entry|
        {
          "criterion_id" => entry["criterion_id"],
          "metric_id" => entry["metric_id"],
          "owner_issues" => entry["owner_issues"],
          "reason" => entry["reason"],
          "measurement_status" => entry["measurement_status"]
        }
      end

      attainment_counts = { "met" => 0, "unmet" => 0, "unmeasured" => 0 }
      measurement_counts = { "complete" => 0, "incomplete" => 0, "not_measured" => 0, "invalid" => 0 }
      all_rows.each do |entry|
        attainment_counts[entry["status"]] = attainment_counts.fetch(entry["status"], 0) + 1
        measurement_counts[entry["measurement_status"]] =
          measurement_counts.fetch(entry["measurement_status"], 0) + 1
      end

      release_status = if attainment_counts["unmet"].positive?
                         "unmet"
                       elsif attainment_counts["unmeasured"].positive?
                         "unmeasured"
                       else
                         "met"
                       end

      criterion_summaries = WORK_IDS.map do |criterion_id|
        rows = all_rows.select { |entry| entry["criterion_id"] == criterion_id }
        criterion_status = if rows.any? { |entry| entry["status"] == "unmet" }
                             "unmet"
                           elsif rows.any? { |entry| entry["status"] == "unmeasured" }
                             "unmeasured"
                           else
                             "met"
                           end
        measurement_status = rows.all? { |entry| entry["measurement_status"] == "complete" } ? "complete" : "incomplete"
        {
          "criterion_id" => criterion_id,
          "work_id" => criterion_id,
          "title" => criteria_document.dig("criteria", criterion_id, "title"),
          "owner_issues" => Array(criteria_document.dig("criteria", criterion_id, "owner_issues")),
          "status" => criterion_status,
          "measurement_status" => measurement_status,
          "metric_ids" => rows.map { |entry| entry["metric_id"] },
          "met_count" => rows.count { |entry| entry["status"] == "met" },
          "unmet_count" => rows.count { |entry| entry["status"] == "unmet" },
          "unmeasured_count" => rows.count { |entry| entry["status"] == "unmeasured" }
        }
      end

      accuracy_row = data_rows.find { |entry| entry["metric_id"] == "comprehension_accuracy_drop_disclosed" }
      accuracy_disclosure = if accuracy_row && accuracy_row["details"].is_a?(Hash) &&
                               accuracy_row["details"].key?("accuracy_declined")
                              accuracy_row["details"]
                            else
                              { "status" => "unavailable" }
                            end

      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "status" => "evaluated",
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "criteria_version" => expected_version,
        "criteria_sha256" => criteria_sha256,
        "dataset_id" => dataset["dataset_id"],
        "dataset_commit" => dataset["commit"],
        "dataset_artifact_sha256" => dataset["artifact_sha256"],
        "observed_at" => dataset["observed_at"],
        "freshness_checked_at" => reference_time.utc.iso8601,
        "freshness" => {
          "max_age_hours" => criteria_document.dig("freshness", "max_age_hours"),
          "fresh" => provenance_issues.empty?,
          "provenance_issues" => provenance_issues
        },
        "artificial_mutation_mode" => separate_artificial_mutations ? "separate" : "reject",
        "separated_artificial_mutations" => mutation_analysis.fetch("records"),
        "criteria" => criterion_summaries,
        "metrics" => all_rows,
        "unmet_items" => unmet_items,
        "unmeasured_items" => unmeasured_items,
        "summary" => {
          "metric_count" => all_rows.length,
          "attainment" => attainment_counts,
          "measurement" => measurement_counts
        },
        "measurement_complete" => all_rows.all? { |entry| entry["measurement_status"] == "complete" },
        "all_targets_met" => all_rows.all? { |entry| entry["status"] == "met" },
        "release_status" => release_status,
        "disclosures" => {
          "comprehension_accuracy" => accuracy_disclosure
        },
        "non_claims" => non_claim_flags,
        "reason" => if release_status == "met"
                      "all pinned GAP.50 criteria met"
                    else
                      "one or more GAP.50 criteria are unmet or unmeasured"
                    end
      }

      digest_payload = report.reject do |key, _|
        %w[freshness_checked_at report_sha256].include?(key)
      end
      report["report_sha256"] = digest_json(digest_payload)
      report
    rescue CheckError => error
      rejected_report(error.reason, error.message, criteria: criteria)
    end

    def evaluate_file(path, root: REPOSITORY_ROOT, criteria: nil, criteria_path: nil,
                      now: Time.now.utc, separate_artificial_mutations: false)
      root = File.expand_path(root)
      absolute = File.expand_path(path, root)
      dataset = load_json(absolute, "GAP.50 raw data")
      criteria_document = criteria || load_criteria(root: root, criteria_path: criteria_path)
      evaluate(
        dataset,
        criteria: criteria_document,
        root: root,
        now: now,
        separate_artificial_mutations: separate_artificial_mutations
      )
    rescue CheckError => error
      rejected_report(error.reason, error.message, criteria: criteria)
    end

    # ---- Same-version report regeneration -------------------------------------------------

    def validate_report_version!(report, criteria:)
      raise CheckError.new("invalid_schema", "report must be an object") unless report.is_a?(Hash)

      expected_version = criteria.fetch("criteria_version")
      if report["criteria_version"] != expected_version
        raise CheckError.new(
          "stale_report_version",
          "report criteria_version #{report['criteria_version'].inspect} does not match current #{expected_version.inspect}"
        )
      end

      expected_sha256 = digest_json(criteria)
      if report["criteria_sha256"] != expected_sha256
        raise CheckError.new(
          "criteria_digest_mismatch",
          "report criteria_sha256 does not match the current criteria definition"
        )
      end
      true
    end

    def verify_regeneration(dataset, report:, criteria: nil, root: REPOSITORY_ROOT,
                            criteria_path: nil)
      root = File.expand_path(root)
      criteria_document = criteria || load_criteria(root: root, criteria_path: criteria_path)
      validate_criteria_shape!(criteria_document)
      validate_report_version!(report, criteria: criteria_document)

      unless report["kind"] == REPORT_KIND
        return rejected_regeneration("invalid_report_kind", "report kind is not #{REPORT_KIND}")
      end
      unless report["status"] == "evaluated"
        return rejected_regeneration("report_not_evaluated", "report status is not evaluated")
      end

      reference_time = parse_time(report["freshness_checked_at"]) || Time.now.utc
      separate = report["artificial_mutation_mode"] == "separate"
      regenerated = evaluate(
        dataset,
        criteria: criteria_document,
        root: root,
        now: reference_time,
        separate_artificial_mutations: separate
      )
      unless regenerated["status"] == "evaluated"
        return rejected_regeneration(
          "regeneration_rejected",
          "regenerated evaluation was rejected: #{regenerated['reason']}",
          extra: { "regenerated" => regenerated }
        )
      end

      if regenerated["report_sha256"] != report["report_sha256"]
        return rejected_regeneration(
          "report_digest_mismatch",
          "regenerated report digest does not match the supplied report digest",
          extra: {
            "expected_report_sha256" => report["report_sha256"],
            "actual_report_sha256" => regenerated["report_sha256"]
          }
        )
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REGENERATION_KIND,
        "status" => "verified",
        "issue_id" => ISSUE_ID,
        "criteria_version" => criteria_document.fetch("criteria_version"),
        "criteria_sha256" => digest_json(criteria_document),
        "report_sha256" => report["report_sha256"],
        "regenerated_report_sha256" => regenerated["report_sha256"],
        "release_status" => regenerated["release_status"],
        "measurement_complete" => regenerated["measurement_complete"],
        "all_targets_met" => regenerated["all_targets_met"],
        "reason" => "report regenerated identically from the same criteria version and raw data"
      }
    rescue CheckError => error
      rejected_regeneration(error.reason, error.message)
    end

    def verify_regeneration_files(dataset_path, report_path, root: REPOSITORY_ROOT,
                                  criteria: nil, criteria_path: nil)
      root = File.expand_path(root)
      dataset = load_json(File.expand_path(dataset_path, root), "GAP.50 raw data")
      report = load_json(File.expand_path(report_path, root), "GAP.50 report")
      criteria_document = criteria || load_criteria(root: root, criteria_path: criteria_path)
      verify_regeneration(dataset, report: report, criteria: criteria_document, root: root)
    rescue CheckError => error
      rejected_regeneration(error.reason, error.message)
    end
  end
end
