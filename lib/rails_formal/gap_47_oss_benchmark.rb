# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Issue #47 (GAP.47.1 / GAP.47.2 / GAP.47.3):
  # - Registry for independent evaluation on real public OSS Rails applications,
  #   with commit pins, historical real defect counts, evaluation periods and
  #   development/holdout separation. Artificial mutations and neutral fixtures
  #   are rejected when mixed into real OSS results.
  # - Same-target, same-budget side-by-side comparison of static analysis,
  #   RSpec, AI review, PBT, Quint, SMT, Lean and this method (rails_formal),
  #   reporting TP/FP/FN/unknown/not_run with explicit denominators, precision,
  #   recall, Wilson 95% intervals, and unique additional detections relative to
  #   the union of baseline methods.
  # - Honest target assessment: external OSS acquisition not executed remains
  #   unmeasured/not_run and neutral fixtures never count toward the 5 apps /
  #   100 historical items target.
  module Gap47OssBenchmark
    VERSION = "1.0.0"
    ISSUE_ID = 47
    WORK_IDS = %w[
      GAP.47.1 GAP.47.2 GAP.47.3
      RF47.W1 RF47.W2 RF47.W3 RF.47.C1
      USAP.47.U1 USAP.47.U2
    ].freeze
    SCHEMA_VERSION = 1
    REGISTRY_KIND = "rails_formal_gap_47_oss_registry"
    REPORT_KIND = "rails_formal_gap_47_oss_benchmark_report"
    EVIDENCE_KIND = "rails_formal_gap_47_evidence"

    OSS_TARGET_APP_COUNT = 5
    OSS_TARGET_ITEM_COUNT = 100

    METHOD_ORDER = %w[
      static_analysis rspec ai_review pbt quint smt lean rails_formal
    ].freeze
    METHODS = METHOD_ORDER
    BASELINE_METHODS = %w[static_analysis rspec ai_review].freeze
    FORMAL_ADDITION_METHODS = %w[pbt quint smt lean].freeze
    ADDITIONAL_METHODS = (FORMAL_ADDITION_METHODS + ["rails_formal"]).freeze

    METHOD_ALIASES = {
      "static" => "static_analysis",
      "static_analysis" => "static_analysis",
      "steep" => "static_analysis",
      "rbs" => "static_analysis",
      "rspec" => "rspec",
      "ai_review" => "ai_review",
      "ai" => "ai_review",
      "pbt" => "pbt",
      "property_based_testing" => "pbt",
      "quint" => "quint",
      "smt" => "smt",
      "lean" => "lean",
      "rails_formal" => "rails_formal",
      "this_method" => "rails_formal",
      "proposed" => "rails_formal"
    }.freeze

    SPLITS = %w[development holdout].freeze
    GROUND_TRUTHS = %w[defect normal out_of_scope unknown].freeze
    DISCOVERY_KINDS = %w[historical_defect_holdout new_finding control out_of_scope unknown].freeze
    SCOPES = %w[real_oss neutral_fixture].freeze
    MEASURED_STATUSES = %w[measured acquired completed evaluated executed].freeze
    SYNTHETIC_PROVENANCES = %w[
      synthetic_mutation artificial_mutation synthetic fixture neutral_fixture mutation
    ].freeze

    OUTCOME_ALIASES = {
      "detected" => "detected",
      "true_positive" => "detected",
      "tp" => "detected",
      "missed" => "missed",
      "false_negative" => "missed",
      "fn" => "missed",
      "false_positive" => "false_positive",
      "fp" => "false_positive",
      "flagged" => "false_positive",
      "true_negative" => "true_negative",
      "tn" => "true_negative",
      "not_flagged" => "true_negative",
      "unknown" => "unknown",
      "inconclusive" => "unknown",
      "undecidable" => "unknown",
      "not_run" => "not_run",
      "unmeasured" => "not_run",
      "not_executed" => "not_run",
      "skipped" => "not_run",
      "stopped" => "not_run",
      "checker_stopped" => "not_run",
      "error" => "not_run",
      "timeout" => "not_run",
      "out_of_scope" => "out_of_scope",
      "excluded" => "out_of_scope"
    }.freeze

    class InvalidInput < ArgumentError; end
    class ContaminationError < InvalidInput; end

    module_function

    def sha256_text(text)
      Digest::SHA256.hexdigest(text.to_s)
    end

    def deep_stringify_keys(value)
      case value
      when Hash
        value.each_with_object({}) do |(key, item), out|
          out[key.to_s] = deep_stringify_keys(item)
        end
      when Array
        value.map { |item| deep_stringify_keys(item) }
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
      sha256_text(JSON.generate(deep_sort(deep_stringify_keys(value))))
    end

    def normalize_method(value)
      text = value.to_s.strip.downcase
      normalized = METHOD_ALIASES.fetch(text) do
        raise InvalidInput, "unknown comparison method #{value.inspect}"
      end
      unless METHODS.include?(normalized)
        raise InvalidInput, "unknown comparison method #{value.inspect}"
      end

      normalized
    end

    def normalize_outcome(value)
      text = value.to_s.strip.downcase
      OUTCOME_ALIASES.fetch(text) do
        raise InvalidInput, "unknown outcome #{value.inspect}"
      end
    end

    def normalize_ground_truth(value)
      text = value.to_s.strip.downcase
      text = "defect" if %w[positive true positive].include?(text)
      text = "normal" if %w[negative false control normal_control].include?(text)
      unless GROUND_TRUTHS.include?(text)
        raise InvalidInput, "unknown ground_truth #{value.inspect}"
      end

      text
    end

    def normalize_scope(value)
      text = value.to_s.strip
      text = "real_oss" if text.empty?
      unless SCOPES.include?(text)
        raise InvalidInput, "unknown scope #{value.inspect}"
      end

      text
    end

    def sha40?(value)
      value.is_a?(String) && value.match?(/\A[0-9a-fA-F]{40}\z/)
    end

    def synthetic_marker?(node)
      return false unless node.is_a?(Hash)

      %w[provenance origin source_kind].each do |key|
        value = node[key]
        return true if value && SYNTHETIC_PROVENANCES.include?(value.to_s.strip.downcase)
      end
      %w[kind defect_kind item_kind source].each do |key|
        value = node[key].to_s.strip.downcase
        return true if value.include?("synthetic") || value.include?("artificial_mutation")
      end
      return true if node["synthetic"] == true || node["artificial"] == true
      return true if node["is_artificial_mutation"] == true

      %w[artificial_mutation_count synthetic_mutation_count mutation_count].any? do |key|
        node.key?(key) && node[key].to_i.positive?
      end
    end

    def ensure_no_synthetic_contamination!(node, path)
      case node
      when Hash
        if synthetic_marker?(node)
          raise ContaminationError,
                "#{path}: synthetic/artificial mutation or neutral fixture cannot be mixed into real OSS evidence"
        end
        %w[artificial_mutations synthetic_mutations mutations].each do |key|
          value = node[key]
          if (value.is_a?(Array) && !value.empty?) || (value.is_a?(Numeric) && value.positive?)
            raise ContaminationError,
                  "#{path}.#{key}: artificial mutations cannot be mixed into real OSS evidence"
          end
        end
        node.each do |key, value|
          ensure_no_synthetic_contamination!(value, "#{path}.#{key}")
        end
      when Array
        node.each_with_index do |value, index|
          ensure_no_synthetic_contamination!(value, "#{path}[#{index}]")
        end
      end

      true
    end

    # Default honest registry: external OSS acquisition has not been executed.
    def default_external_registry
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REGISTRY_KIND,
        "scope" => "real_oss",
        "status" => "not_run",
        "acquisition_performed" => false,
        "evaluation_period" => nil,
        "target_app_count" => OSS_TARGET_APP_COUNT,
        "target_item_count" => OSS_TARGET_ITEM_COUNT,
        "apps" => [],
        "reason" => "External public OSS Rails repositories were not acquired or executed; unmeasured/not_run."
      }
    end

    def validate_app!(raw_app, index, scope)
      unless raw_app.is_a?(Hash)
        raise InvalidInput, "registry.apps[#{index}] must be an object"
      end

      app = deep_stringify_keys(raw_app)
      app_id = (app["id"] || app["app_id"]).to_s.strip
      raise InvalidInput, "registry.apps[#{index}]: missing app id" if app_id.empty?

      commit = app["pinned_commit"] || app["commit"] || app["commit_sha"]
      unless sha40?(commit)
        raise InvalidInput, "registry app #{app_id}: commit pin must be a 40-hex SHA"
      end

      provenance = (app["provenance"] || app["origin"] || (scope == "real_oss" ? "real_oss" : "neutral_fixture")).to_s
      if scope == "real_oss" && provenance != "real_oss"
        raise ContaminationError, "registry app #{app_id}: provenance #{provenance.inspect} is not real_oss"
      end

      app_split = app["split"]
      if app_split && !SPLITS.include?(app_split.to_s)
        raise InvalidInput, "registry app #{app_id}: invalid split #{app_split.inspect}"
      end

      raw_defects = app["historical_defects"] || app["defects"] || []
      unless raw_defects.is_a?(Array)
        raise InvalidInput, "registry app #{app_id}: historical_defects must be an array"
      end

      defects = raw_defects.each_with_index.map do |raw_defect, defect_index|
        unless raw_defect.is_a?(Hash)
          raise InvalidInput, "registry app #{app_id}: defect #{defect_index} must be an object"
        end

        defect = deep_stringify_keys(raw_defect)
        defect_id = (defect["id"] || defect["defect_id"]).to_s.strip
        if defect_id.empty?
          raise InvalidInput, "registry app #{app_id}: defect #{defect_index} missing id"
        end

        defect_provenance = (defect["provenance"] || provenance).to_s
        if scope == "real_oss" && defect_provenance != "real_oss"
          raise ContaminationError,
                "registry defect #{app_id}/#{defect_id}: provenance #{defect_provenance.inspect} is not real_oss"
        end

        defect_split = (defect["split"] || app_split).to_s
        unless SPLITS.include?(defect_split)
          raise InvalidInput, "registry defect #{app_id}/#{defect_id}: split must be development or holdout"
        end
        if app_split && defect_split != app_split.to_s
          raise InvalidInput,
                "registry app #{app_id}: defect #{defect_id} split #{defect_split} conflicts with app split #{app_split}"
        end

        %w[before_commit after_commit fix_commit].each do |key|
          next unless defect.key?(key) && !defect[key].nil?
          unless sha40?(defect[key])
            raise InvalidInput, "registry defect #{app_id}/#{defect_id}: #{key} must be a 40-hex SHA"
          end
        end

        root_id = (defect["root_cause_id"] || defect["root_cause"] || defect_id).to_s
        {
          "id" => defect_id,
          "app_id" => app_id,
          "app_name" => app["name"] || app["repo"] || app["repository"],
          "pinned_commit" => commit.downcase,
          "provenance" => defect_provenance,
          "split" => defect_split,
          "root_cause_id" => root_id,
          "defect_class" => (defect["defect_class"] || defect["category"]).to_s,
          "discovery_kind" => (defect["discovery_kind"] || "historical_defect_holdout").to_s,
          "historical" => true
        }
      end

      splits = defects.map { |defect| defect["split"] }.uniq
      if splits.length > 1
        raise InvalidInput, "registry app #{app_id}: spans both development and holdout splits"
      end

      {
        "id" => app_id,
        "name" => app["name"] || app["repo"] || app["repository"],
        "pinned_commit" => commit.downcase,
        "provenance" => provenance,
        "split" => (app_split || splits.first),
        "evaluation_period" => app["evaluation_period"],
        "defects" => defects
      }
    end

    def normalize_registry(registry)
      unless registry.is_a?(Hash)
        raise InvalidInput, "registry must be a Hash/JSON object"
      end

      normalized = deep_stringify_keys(registry)
      scope = normalize_scope(normalized["scope"] || "real_oss")
      normalized["scope"] = scope
      ensure_no_synthetic_contamination!(normalized, "registry") if scope == "real_oss"
      normalized
    end

    def validate_registry!(registry)
      normalized = normalize_registry(registry)
      scope = normalized.fetch("scope")
      raw_apps = normalized["apps"]
      unless raw_apps.is_a?(Array)
        raise InvalidInput, "registry.apps must be an Array"
      end

      apps = raw_apps.each_with_index.map do |raw_app, index|
        validate_app!(raw_app, index, scope)
      end

      duplicate_apps = apps.group_by { |app| app["id"] }.select { |_id, rows| rows.length > 1 }.keys
      unless duplicate_apps.empty?
        raise InvalidInput, "duplicate app ids: #{duplicate_apps.join(', ')}"
      end

      defects = apps.flat_map { |app| app["defects"] }
      duplicate_defects = defects.group_by { |defect| defect["id"] }.select { |_id, rows| rows.length > 1 }.keys
      unless duplicate_defects.empty?
        raise InvalidInput, "duplicate defect ids: #{duplicate_defects.join(', ')}"
      end

      root_splits = {}
      defects.each do |defect|
        root_id = defect["root_cause_id"]
        root_splits[root_id] ||= defect["split"]
        if root_splits[root_id] != defect["split"]
          raise InvalidInput,
                "root cause #{root_id} spans development and holdout splits; similar fixes must stay in one group"
        end
      end

      status = normalized["status"].to_s
      acquisition_performed = normalized["acquisition_performed"] == true
      measured = acquisition_performed &&
                 MEASURED_STATUSES.include?(status) &&
                 !apps.empty?
      development_app_ids = apps.select { |app| app["split"] == "development" }.map { |app| app["id"] }.sort
      holdout_app_ids = apps.select { |app| app["split"] == "holdout" }.map { |app| app["id"] }.sort
      holdout_defects = defects.select { |defect| defect["split"] == "holdout" }
      development_defects = defects.select { |defect| defect["split"] == "development" }

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REGISTRY_KIND,
        "scope" => scope,
        "status" => status.empty? ? "not_run" : status,
        "acquisition_performed" => acquisition_performed,
        "measured" => measured,
        "evaluation_period" => normalized["evaluation_period"],
        "app_count" => apps.length,
        "real_defect_count" => defects.length,
        "historical_defect_count" => defects.length,
        "item_count" => defects.length,
        "app_count_by_split" => {
          "development" => development_app_ids.length,
          "holdout" => holdout_app_ids.length
        },
        "item_count_by_split" => {
          "development" => development_defects.length,
          "holdout" => holdout_defects.length
        },
        "target_app_count" => OSS_TARGET_APP_COUNT,
        "target_item_count" => OSS_TARGET_ITEM_COUNT,
        "holdout" => {
          "separated" => true,
          "evaluated" => measured && !holdout_defects.empty?,
          "development_app_ids" => development_app_ids,
          "app_ids" => holdout_app_ids,
          "item_ids" => holdout_defects.map { |defect| defect["id"] }.sort,
          "item_count" => holdout_defects.length,
          "disjoint_app_ids" => (development_app_ids & holdout_app_ids).empty?,
          "root_cause_disjoint" => true
        },
        "commit_pins" => apps.to_h { |app| [app["id"], app["pinned_commit"]] },
        "artificial_mutations_mixed" => false,
        "apps" => apps,
        "defects" => defects,
        "reason" => normalized["reason"]
      }
    end

    def registry_summary(registry)
      validation = validate_registry!(registry)
      validation.reject { |key, _value| %w[apps defects].include?(key) }
    end

    # Evaluates the #50 real OSS target honestly. Neutral fixtures never add to
    # measured app/item counts even when 5 apps / 100 items are supplied.
    def target_assessment(registry, neutral_fixture_summary: nil)
      summary = registry_summary(registry)
      measured = summary.fetch("measured") == true
      measured_apps = measured ? summary.fetch("app_count").to_i : 0
      measured_defects = measured ? summary.fetch("real_defect_count").to_i : 0
      holdout_items = measured ? summary.dig("holdout", "item_count").to_i : 0

      reasons = []
      unless summary.fetch("acquisition_performed")
        reasons << "external OSS acquisition/execution not performed (status=#{summary['status']})"
      end
      unless summary.fetch("evaluation_period")
        reasons << "evaluation period not fixed before analysis"
      end
      if measured_apps < OSS_TARGET_APP_COUNT
        reasons << "measured real OSS apps #{measured_apps} < #{OSS_TARGET_APP_COUNT}"
      end
      if measured_defects < OSS_TARGET_ITEM_COUNT
        reasons << "measured real OSS defects #{measured_defects} < #{OSS_TARGET_ITEM_COUNT}"
      end
      if holdout_items.zero?
        reasons << "no measured real OSS holdout defects"
      end

      claimed = reasons.empty? && measured
      neutral_normalized = neutral_fixture_summary ? deep_stringify_keys(neutral_fixture_summary) : nil
      {
        "status" => claimed ? "measured" : summary["status"],
        "claimed_real_oss_target" => claimed,
        "target_app_count" => OSS_TARGET_APP_COUNT,
        "target_item_count" => OSS_TARGET_ITEM_COUNT,
        "measured_app_count" => measured_apps,
        "measured_real_defect_count" => measured_defects,
        "measured_item_count" => measured_defects,
        "holdout_item_count" => holdout_items,
        "neutral_fixtures_counted_toward_oss_target" => false,
        "neutral_fixture_summary_ignored" => neutral_normalized.nil? ? nil : true,
        "neutral_fixture_supplied_counts" => neutral_normalized && {
          "app_count" => neutral_normalized["app_count"].to_i,
          "item_count" => neutral_normalized["item_count"].to_i,
          "status" => neutral_normalized["status"]
        },
        "reasons" => reasons
      }
    end

    def normalize_budget(budget)
      normalized = deep_stringify_keys(budget)
      if normalized.is_a?(Hash)
        raise InvalidInput, "budget must not be empty" if normalized.empty?
      elsif normalized.is_a?(String)
        raise InvalidInput, "budget string must not be empty" if normalized.strip.empty?
      else
        raise InvalidInput, "budget must be an object or non-empty string"
      end
      normalized
    end

    def normalize_targets!(targets, scope)
      unless targets.is_a?(Array) && !targets.empty?
        raise InvalidInput, "targets must be a non-empty Array"
      end

      normalized_targets = targets.each_with_index.map do |raw_target, index|
        unless raw_target.is_a?(Hash)
          raise InvalidInput, "targets[#{index}] must be an object"
        end

        target = deep_stringify_keys(raw_target)
        target_id = (target["id"] || target["target_id"]).to_s.strip
        raise InvalidInput, "targets[#{index}]: missing id" if target_id.empty?

        app_id = (target["app_id"] || target["app"]).to_s.strip
        raise InvalidInput, "target #{target_id}: missing app_id" if app_id.empty?

        commit = target["commit"] || target["pinned_commit"] || target["commit_sha"]
        if scope == "real_oss"
          unless sha40?(commit)
            raise InvalidInput, "target #{target_id}: real OSS commit pin must be a 40-hex SHA"
          end
          ensure_no_synthetic_contamination!(target, "targets[#{target_id}]")
          provenance = (target["provenance"] || target["origin"] || "real_oss").to_s
          if SYNTHETIC_PROVENANCES.include?(provenance.downcase) || provenance != "real_oss"
            raise ContaminationError,
                  "target #{target_id}: synthetic mutation or neutral fixture cannot enter real OSS comparison"
          end
        else
          unless commit.is_a?(String) && !commit.strip.empty?
            raise InvalidInput, "target #{target_id}: fixture commit pin must be non-empty"
          end
          provenance = (target["provenance"] || target["origin"] || "neutral_fixture").to_s
        end

        split = target["split"].to_s
        unless SPLITS.include?(split)
          raise InvalidInput, "target #{target_id}: split must be development or holdout"
        end

        ground_truth = normalize_ground_truth(target["ground_truth"] || target["truth"] || "defect")
        discovery_kind = target["discovery_kind"]
        if discovery_kind.nil?
          discovery_kind = if ground_truth == "normal"
            "control"
          elsif ground_truth == "out_of_scope"
            "out_of_scope"
          elsif ground_truth == "unknown"
            "unknown"
          elsif target["historical"] == false
            "new_finding"
          else
            "historical_defect_holdout"
          end
        end
        discovery_kind = discovery_kind.to_s
        unless DISCOVERY_KINDS.include?(discovery_kind)
          raise InvalidInput, "target #{target_id}: unknown discovery_kind #{discovery_kind.inspect}"
        end

        target.merge(
          "id" => target_id,
          "target_id" => target_id,
          "app_id" => app_id,
          "commit" => commit.to_s,
          "pinned_commit" => commit.to_s,
          "provenance" => provenance,
          "split" => split,
          "ground_truth" => ground_truth,
          "discovery_kind" => discovery_kind,
          "root_cause_id" => (target["root_cause_id"] || target["id"] || target_id).to_s
        )
      end

      duplicate_targets = normalized_targets
                         .group_by { |target| target["id"] }
                         .select { |_id, rows| rows.length > 1 }
                         .keys
      unless duplicate_targets.empty?
        raise InvalidInput, "duplicate target ids: #{duplicate_targets.join(', ')}"
      end

      app_splits = {}
      root_splits = {}
      normalized_targets.each do |target|
        app_id = target["app_id"]
        app_splits[app_id] ||= target["split"]
        if app_splits[app_id] != target["split"]
          raise InvalidInput, "app #{app_id} spans development and holdout splits"
        end

        root_id = target["root_cause_id"]
        root_splits[root_id] ||= target["split"]
        if root_splits[root_id] != target["split"]
          raise InvalidInput,
                "root cause #{root_id} spans development and holdout splits; similar fixes must stay in one group"
        end
      end

      normalized_targets
    end

    def normalize_rows!(rows, targets_by_id, scope, budget_digest)
      unless rows.is_a?(Array) && !rows.empty?
        raise InvalidInput, "rows must be a non-empty Array"
      end

      rows.each_with_index.map do |raw_row, index|
        unless raw_row.is_a?(Hash)
          raise InvalidInput, "rows[#{index}] must be an object"
        end

        row = deep_stringify_keys(raw_row)
        target_id = (row["target_id"] || row["target"]).to_s.strip
        target = targets_by_id[target_id]
        raise InvalidInput, "rows[#{index}]: unknown target_id #{target_id.inspect}" unless target

        if scope == "real_oss"
          ensure_no_synthetic_contamination!(row, "rows[#{index}]")
          row_provenance = (row["provenance"] || row["origin"])&.to_s
          if row_provenance && row_provenance != "real_oss"
            raise ContaminationError,
                  "rows[#{index}]: synthetic mutation or neutral fixture cannot enter real OSS comparison"
          end
        end

        if row["commit"] && row["commit"].to_s != target["commit"]
          raise InvalidInput, "rows[#{index}]: commit differs from target commit pin"
        end
        if row["app_id"] && row["app_id"].to_s != target["app_id"]
          raise InvalidInput, "rows[#{index}]: app_id differs from target app_id"
        end

        if row.key?("budget")
          row_budget_digest = canonical_digest(normalize_budget(row["budget"]))
          if row_budget_digest != budget_digest
            raise InvalidInput,
                  "rows[#{index}]: budget differs; all methods must use the same budget on the same targets"
          end
        end
        if row["budget_digest"] && row["budget_digest"].to_s != budget_digest
          raise InvalidInput, "rows[#{index}]: budget_digest differs from comparison budget"
        end

        method_name = normalize_method(row["method"])
        raw_outcome = row.key?("outcome") ? row["outcome"] : (row.key?("result") ? row["result"] : row["status"])
        outcome = normalize_outcome(raw_outcome)
        row.merge(
          "target_id" => target_id,
          "method" => method_name,
          "outcome" => outcome
        )
      end
    end

    def classify_outcome(target, outcome)
      ground_truth = target.fetch("ground_truth")
      return "out_of_scope" if ground_truth == "out_of_scope" || outcome == "out_of_scope"
      return "not_run" if outcome == "not_run"
      return "unknown" if ground_truth == "unknown" || outcome == "unknown"

      case ground_truth
      when "defect"
        case outcome
        when "detected" then "tp"
        when "missed" then "fn"
        else
          raise InvalidInput,
                "target #{target['id']}: outcome #{outcome.inspect} is incompatible with defect ground truth"
        end
      when "normal"
        case outcome
        when "detected", "false_positive" then "fp"
        when "missed", "true_negative" then "tn"
        else
          raise InvalidInput,
                "target #{target['id']}: outcome #{outcome.inspect} is incompatible with normal control"
        end
      else
        "unknown"
      end
    end

    def wilson_interval(successes, total, z = 1.96)
      return nil unless total.to_i.positive?

      n = total.to_f
      p = successes.to_f / n
      denom = 1.0 + ((z * z) / n)
      center = (p + ((z * z) / (2.0 * n))) / denom
      margin = z * Math.sqrt(((p * (1.0 - p)) + ((z * z) / (4.0 * n))) / n) / denom
      {
        "method" => "wilson_95",
        "lower" => [center - margin, 0.0].max.round(6),
        "upper" => [center + margin, 1.0].min.round(6)
      }
    end

    def metrics_for(target_ids, outcome_map, targets_by_id)
      counts = {
        "tp" => 0, "fp" => 0, "fn" => 0, "tn" => 0,
        "unknown" => 0, "not_run" => 0, "out_of_scope" => 0
      }
      bucket_ids = {
        "tp" => [], "fp" => [], "fn" => [], "tn" => [],
        "unknown" => [], "not_run" => [], "out_of_scope" => []
      }

      target_ids.each do |target_id|
        target = targets_by_id.fetch(target_id)
        outcome = outcome_map.fetch(target_id)
        bucket = classify_outcome(target, outcome)
        counts[bucket] += 1
        bucket_ids[bucket] << target_id
      end

      tp = counts.fetch("tp")
      fp = counts.fetch("fp")
      fn = counts.fetch("fn")
      tn = counts.fetch("tn")
      unknown = counts.fetch("unknown")
      not_run = counts.fetch("not_run")
      out_of_scope = counts.fetch("out_of_scope")
      total = target_ids.length
      precision_denominator = tp + fp
      recall_denominator = tp + fn

      {
        "target_count" => total,
        "true_positives" => tp,
        "false_positives" => fp,
        "false_negatives" => fn,
        "true_negatives" => tn,
        "unknown" => unknown,
        "not_run" => not_run,
        "out_of_scope" => out_of_scope,
        "denominators" => {
          "targets" => total,
          "defect_targets" => tp + fn,
          "normal_controls" => fp + tn,
          "precision" => precision_denominator,
          "recall" => recall_denominator,
          "unknown" => total,
          "not_run" => total,
          "assessed" => tp + fp + fn + tn
        },
        "precision" => precision_denominator.positive? ? (tp.to_f / precision_denominator).round(6) : nil,
        "precision_denominator" => precision_denominator,
        "recall" => recall_denominator.positive? ? (tp.to_f / recall_denominator).round(6) : nil,
        "recall_denominator" => recall_denominator,
        "unknown_rate" => total.positive? ? (unknown.to_f / total).round(6) : nil,
        "not_run_rate" => total.positive? ? (not_run.to_f / total).round(6) : nil,
        "precision_ci95" => wilson_interval(tp, precision_denominator),
        "recall_ci95" => wilson_interval(tp, recall_denominator),
        "false_positive_target_ids" => bucket_ids.fetch("fp").sort,
        "missed_target_ids" => bucket_ids.fetch("fn").sort,
        "unknown_target_ids" => bucket_ids.fetch("unknown").sort,
        "not_run_target_ids" => bucket_ids.fetch("not_run").sort
      }
    end

    def compute_additional(outcome_maps, targets_by_id, target_ids)
      baseline_present = BASELINE_METHODS.select { |method_name| outcome_maps.key?(method_name) }
      baseline_complete_by_target = {}

      target_ids.each do |target_id|
        baseline_complete_by_target[target_id] =
          baseline_present.length == BASELINE_METHODS.length &&
          BASELINE_METHODS.all? do |method_name|
            bucket = classify_outcome(
              targets_by_id.fetch(target_id),
              outcome_maps.fetch(method_name).fetch(target_id)
            )
            !%w[unknown not_run].include?(bucket)
          end
      end

      incomplete_ids = target_ids.reject { |target_id| baseline_complete_by_target.fetch(target_id) }.sort
      defect_ids = target_ids.select do |target_id|
        targets_by_id.fetch(target_id).fetch("ground_truth") == "defect"
      end
      baseline_missed_ids = defect_ids.select do |target_id|
        next false unless baseline_complete_by_target.fetch(target_id)

        BASELINE_METHODS.none? do |method_name|
          classify_outcome(
            targets_by_id.fetch(target_id),
            outcome_maps.fetch(method_name).fetch(target_id)
          ) == "tp"
        end
      end.sort

      detected_sets = {}
      ADDITIONAL_METHODS.each do |method_name|
        next unless outcome_maps.key?(method_name)

        detected_sets[method_name] = baseline_missed_ids.select do |target_id|
          classify_outcome(
            targets_by_id.fetch(target_id),
            outcome_maps.fetch(method_name).fetch(target_id)
          ) == "tp"
        end.sort
      end

      overlap_pairs = {}
      detected_sets.keys.combination(2).each do |first_method, second_method|
        shared = detected_sets.fetch(first_method) & detected_sets.fetch(second_method)
        next if shared.empty?

        overlap_pairs["#{first_method}+#{second_method}"] = shared.length
      end

      methods_block = {}
      ADDITIONAL_METHODS.each do |method_name|
        next unless detected_sets.key?(method_name)

        own_ids = detected_sets.fetch(method_name)
        other_ids = detected_sets.reject { |key, _value| key == method_name }.values.flatten
        sole_ids = (own_ids - other_ids).sort
        methods_block[method_name] = {
          "unique_additional_detections" => own_ids.length,
          "unique_additional_target_ids" => own_ids,
          "sole_additional_detections" => sole_ids.length,
          "sole_additional_target_ids" => sole_ids
        }
      end

      union_ids = detected_sets.values.flatten.uniq.sort
      {
        "baseline_methods" => BASELINE_METHODS.dup,
        "baseline_methods_present" => baseline_present,
        "baseline_methods_complete" => baseline_present.length == BASELINE_METHODS.length,
        "baseline_incomplete_count" => incomplete_ids.length,
        "baseline_incomplete_target_ids" => incomplete_ids,
        "baseline_excluded_from_additional" => true,
        "baseline_missed_target_ids" => baseline_missed_ids,
        "methods" => methods_block,
        "union" => {
          "unique_additional_detections" => union_ids.length,
          "target_ids" => union_ids
        },
        "overlap" => overlap_pairs.sort.to_h,
        "overlap_policy" => "Union counts each target once; PBT/Lean overlap is not double counted."
      }
    end

    def compare(rows:, targets:, budget:, scope: "real_oss")
      normalized_scope = normalize_scope(scope)
      normalized_budget = normalize_budget(budget)
      budget_digest = canonical_digest(normalized_budget)
      normalized_targets = normalize_targets!(targets, normalized_scope)
      targets_by_id = normalized_targets.to_h { |target| [target["id"], target] }
      target_ids = normalized_targets.map { |target| target["id"] }.sort

      normalized_rows = normalize_rows!(rows, targets_by_id, normalized_scope, budget_digest)
      rows_by_method = normalized_rows.group_by { |row| row["method"] }
      rows_by_method.each_value do |method_rows|
        grouped = method_rows.group_by { |row| row["target_id"] }
        duplicates = grouped.select { |_id, list| list.length > 1 }.keys
        unless duplicates.empty?
          raise InvalidInput, "duplicate rows for method/target: #{duplicates.join(', ')}"
        end
      end

      outcome_maps = {}
      rows_by_method.each do |method_name, method_rows|
        seen_ids = method_rows.map { |row| row["target_id"] }.sort
        if seen_ids != target_ids
          missing = target_ids - seen_ids
          extra = seen_ids - target_ids
          raise InvalidInput,
                "method #{method_name}: same-target coverage violated (missing=#{missing.join(',')}, extra=#{extra.join(',')})"
        end
        outcome_maps[method_name] = method_rows.to_h { |row| [row["target_id"], row["outcome"]] }
      end

      ordered_methods = METHOD_ORDER.select { |method_name| outcome_maps.key?(method_name) }
      methods_block = ordered_methods.to_h do |method_name|
        [method_name, metrics_for(target_ids, outcome_maps.fetch(method_name), targets_by_id)]
      end

      app_ids = normalized_targets.map { |target| target["app_id"] }.uniq.sort
      by_app = app_ids.to_h do |app_id|
        app_target_ids = target_ids.select do |target_id|
          targets_by_id.fetch(target_id).fetch("app_id") == app_id
        end
        first_target = targets_by_id.fetch(app_target_ids.first)
        [
          app_id,
          {
            "app_id" => app_id,
            "commit" => first_target["commit"],
            "split" => first_target["split"],
            "target_count" => app_target_ids.length,
            "defect_target_count" => app_target_ids.count do |target_id|
              targets_by_id.fetch(target_id).fetch("ground_truth") == "defect"
            end,
            "normal_control_count" => app_target_ids.count do |target_id|
              targets_by_id.fetch(target_id).fetch("ground_truth") == "normal"
            end,
            "methods" => ordered_methods.to_h do |method_name|
              [method_name, metrics_for(app_target_ids, outcome_maps.fetch(method_name), targets_by_id)]
            end
          }
        ]
      end

      discovery_kinds = normalized_targets.map { |target| target["discovery_kind"] }.uniq.sort
      by_discovery_kind = discovery_kinds.to_h do |kind|
        kind_ids = target_ids.select do |target_id|
          targets_by_id.fetch(target_id).fetch("discovery_kind") == kind
        end
        [
          kind,
          {
            "discovery_kind" => kind,
            "target_count" => kind_ids.length,
            "methods" => ordered_methods.to_h do |method_name|
              [method_name, metrics_for(kind_ids, outcome_maps.fetch(method_name), targets_by_id)]
            end
          }
        ]
      end

      development_app_ids = by_app.values.select { |row| row["split"] == "development" }.map { |row| row["app_id"] }.sort
      holdout_app_ids = by_app.values.select { |row| row["split"] == "holdout" }.map { |row| row["app_id"] }.sort

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "scope" => normalized_scope,
        "status" => normalized_scope == "real_oss" ? "measured" : "neutral_fixture_only",
        "counts_as_real_oss_evidence" => normalized_scope == "real_oss",
        "same_target_enforced" => true,
        "same_budget_enforced" => true,
        "budget" => normalized_budget,
        "budget_digest" => budget_digest,
        "target_count" => normalized_targets.length,
        "defect_target_count" => normalized_targets.count { |target| target["ground_truth"] == "defect" },
        "normal_control_count" => normalized_targets.count { |target| target["ground_truth"] == "normal" },
        "out_of_scope_count" => normalized_targets.count { |target| target["ground_truth"] == "out_of_scope" },
        "unknown_truth_count" => normalized_targets.count { |target| target["ground_truth"] == "unknown" },
        "holdout" => {
          "separated" => true,
          "development_app_ids" => development_app_ids,
          "holdout_app_ids" => holdout_app_ids,
          "holdout_target_count" => normalized_targets.count { |target| target["split"] == "holdout" },
          "root_cause_disjoint" => true
        },
        "methods" => methods_block,
        "additional_vs_baseline" => compute_additional(outcome_maps, targets_by_id, target_ids),
        "by_app" => by_app,
        "by_discovery_kind" => by_discovery_kind,
        "targets" => normalized_targets.sort_by { |target| target["id"] }.map do |target|
          {
            "id" => target["id"],
            "app_id" => target["app_id"],
            "commit" => target["commit"],
            "split" => target["split"],
            "provenance" => target["provenance"],
            "ground_truth" => target["ground_truth"],
            "discovery_kind" => target["discovery_kind"],
            "root_cause_id" => target["root_cause_id"],
            "defect_class" => target["defect_class"]
          }
        end
      }
    end

    # Deterministic neutral fixture used only for regression/CLI coverage. It is
    # explicitly labeled neutral_fixture and never counts as real OSS evidence.
    def neutral_fixture_payload
      targets = [
        { "id" => "neutral_dev_defect_1", "app_id" => "neutral_app_a", "commit" => "neutral-fixture-a-v1",
          "split" => "development", "ground_truth" => "defect", "discovery_kind" => "historical_defect_holdout",
          "root_cause_id" => "neutral_rc_1", "defect_class" => "authorization" },
        { "id" => "neutral_dev_defect_2", "app_id" => "neutral_app_a", "commit" => "neutral-fixture-a-v1",
          "split" => "development", "ground_truth" => "defect", "discovery_kind" => "new_finding",
          "root_cause_id" => "neutral_rc_2", "defect_class" => "calculation" },
        { "id" => "neutral_dev_normal_1", "app_id" => "neutral_app_a", "commit" => "neutral-fixture-a-v1",
          "split" => "development", "ground_truth" => "normal", "discovery_kind" => "control",
          "root_cause_id" => "neutral_rc_3", "defect_class" => "control" },
        { "id" => "neutral_hold_defect_3", "app_id" => "neutral_app_b", "commit" => "neutral-fixture-b-v1",
          "split" => "holdout", "ground_truth" => "defect", "discovery_kind" => "historical_defect_holdout",
          "root_cause_id" => "neutral_rc_4", "defect_class" => "sync" },
        { "id" => "neutral_hold_defect_4", "app_id" => "neutral_app_b", "commit" => "neutral-fixture-b-v1",
          "split" => "holdout", "ground_truth" => "defect", "discovery_kind" => "new_finding",
          "root_cause_id" => "neutral_rc_5", "defect_class" => "approval" },
        { "id" => "neutral_hold_normal_2", "app_id" => "neutral_app_b", "commit" => "neutral-fixture-b-v1",
          "split" => "holdout", "ground_truth" => "normal", "discovery_kind" => "control",
          "root_cause_id" => "neutral_rc_6", "defect_class" => "control" },
        { "id" => "neutral_hold_defect_5", "app_id" => "neutral_app_b", "commit" => "neutral-fixture-b-v1",
          "split" => "holdout", "ground_truth" => "defect", "discovery_kind" => "new_finding",
          "root_cause_id" => "neutral_rc_7", "defect_class" => "billing" },
        { "id" => "neutral_hold_defect_6", "app_id" => "neutral_app_b", "commit" => "neutral-fixture-b-v1",
          "split" => "holdout", "ground_truth" => "defect", "discovery_kind" => "historical_defect_holdout",
          "root_cause_id" => "neutral_rc_8", "defect_class" => "concurrency" }
      ].map { |target| target.merge("provenance" => "neutral_fixture") }

      outcome_matrix = {
        "neutral_dev_defect_1" => {
          "static_analysis" => "detected", "rspec" => "detected", "ai_review" => "detected",
          "pbt" => "detected", "quint" => "missed", "smt" => "missed", "lean" => "detected",
          "rails_formal" => "detected"
        },
        "neutral_dev_defect_2" => {
          "static_analysis" => "missed", "rspec" => "detected", "ai_review" => "missed",
          "pbt" => "missed", "quint" => "detected", "smt" => "missed", "lean" => "missed",
          "rails_formal" => "detected"
        },
        "neutral_dev_normal_1" => {
          "static_analysis" => "true_negative", "rspec" => "true_negative", "ai_review" => "false_positive",
          "pbt" => "true_negative", "quint" => "true_negative", "smt" => "true_negative",
          "lean" => "true_negative", "rails_formal" => "true_negative"
        },
        "neutral_hold_defect_3" => {
          "static_analysis" => "missed", "rspec" => "missed", "ai_review" => "missed",
          "pbt" => "detected", "quint" => "missed", "smt" => "missed", "lean" => "detected",
          "rails_formal" => "detected"
        },
        "neutral_hold_defect_4" => {
          "static_analysis" => "missed", "rspec" => "missed", "ai_review" => "missed",
          "pbt" => "missed", "quint" => "missed", "smt" => "detected", "lean" => "missed",
          "rails_formal" => "detected"
        },
        "neutral_hold_normal_2" => {
          "static_analysis" => "false_positive", "rspec" => "true_negative", "ai_review" => "true_negative",
          "pbt" => "false_positive", "quint" => "true_negative", "smt" => "true_negative",
          "lean" => "true_negative", "rails_formal" => "true_negative"
        },
        "neutral_hold_defect_5" => {
          "static_analysis" => "missed", "rspec" => "missed", "ai_review" => "missed",
          "pbt" => "unknown", "quint" => "missed", "smt" => "not_run", "lean" => "not_run",
          "rails_formal" => "missed"
        },
        "neutral_hold_defect_6" => {
          "static_analysis" => "missed", "rspec" => "missed", "ai_review" => "unknown",
          "pbt" => "detected", "quint" => "missed", "smt" => "missed", "lean" => "missed",
          "rails_formal" => "detected"
        }
      }

      rows = targets.flat_map do |target|
        outcome_matrix.fetch(target["id"]).map do |method_name, outcome|
          { "target_id" => target["id"], "method" => method_name, "outcome" => outcome }
        end
      end

      {
        "scope" => "neutral_fixture",
        "targets" => targets,
        "rows" => rows,
        "budget" => { "cost_units" => 100, "wall_seconds" => 300, "iterations" => 1 }
      }
    end

    def neutral_fixture_comparison
      payload = neutral_fixture_payload
      compare(
        rows: payload.fetch("rows"),
        targets: payload.fetch("targets"),
        budget: payload.fetch("budget"),
        scope: "neutral_fixture"
      )
    end

    def build_report(registry: nil, comparison: nil, neutral_fixture: nil)
      source_registry = registry || default_external_registry
      external_summary = registry_summary(source_registry)
      fixture_block = if neutral_fixture
        neutral_fixture
      elsif comparison && comparison["scope"] == "neutral_fixture"
        comparison
      end
      neutral_summary = if fixture_block
        {
          "app_count" => fixture_block.dig("by_app")&.length.to_i,
          "item_count" => fixture_block["target_count"].to_i,
          "status" => fixture_block["status"]
        }
      end
      assessment = target_assessment(source_registry, neutral_fixture_summary: neutral_summary)

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "status" => assessment["status"],
        "real_oss_target_claim" => assessment["claimed_real_oss_target"],
        "external_oss" => external_summary,
        "target_assessment" => assessment,
        "comparison" => comparison,
        "neutral_fixture" => fixture_block && {
          "scope" => "neutral_fixture",
          "counts_as_real_oss_evidence" => false,
          "counts_toward_oss_target" => false,
          "comparison" => fixture_block
        },
        "limitations" => [
          "External OSS acquisition/execution is not performed by this tool; unmeasured items remain not_run.",
          "Neutral fixtures are regression controls only and never count toward the 5 real OSS apps / 100 items target.",
          "Artificial mutations are rejected when mixed into real OSS evidence.",
          "Comparison rates are nil when their denominators are zero; unknown and not_run are reported separately with denominators."
        ]
      }
    end
  end
end
