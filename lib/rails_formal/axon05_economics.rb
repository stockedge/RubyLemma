# frozen_string_literal: true

require "json"

module RailsFormal
  # AXON-05 GAP.209.1 / GAP.209.2: cost attribution and benefit sensitivity.
  #
  # GAP.209.1 attributes the same-period, same-target costs of #43 and #47 to
  # initial formalization, AI, CI, specification review, false-positive
  # investigation, proof repair, and toolchain tracking, with explicit fixed
  # cost allocation, units, price date, and comparison-group deltas.
  #
  # GAP.209.2 keeps measured comprehension-time savings separate from
  # assumption-dependent incident-avoidance value, rejects double counting,
  # and recomputes net benefit, ROI=(benefit-cost)/cost, and break-even under
  # pessimistic, baseline, and optimistic scenarios. Negative benefit, zero
  # cost, and missing unit prices are explicit negative cases; unmeasured is
  # never silently converted to zero.
  module Axon05Economics
    class InvalidInput < ArgumentError; end

    SCHEMA_VERSION = 1
    RAW_KIND = "axon05_cost_benefit_raw"
    ATTRIBUTION_KIND = "axon05_cost_attribution_report"
    SENSITIVITY_KIND = "axon05_sensitivity_report"
    ISSUE_ID = 209
    TASK_ID = "AXON-05"
    FEATURE_ID = "AXON-05"
    CRITERIA = %w[AXON-05.C1 AXON-05.C2 AXON-05.C3 AXON-05.C4 AXON-05.G1 GAP.209.1 GAP.209.2].freeze

    REQUIRED_ISSUES = %w[43 47].freeze
    REQUIRED_COST_CATEGORIES = %w[
      initial_formalization ai ci spec_review false_positive_investigation
      proof_repair toolchain_tracking
    ].freeze
    SCENARIOS = %w[pessimistic baseline optimistic].freeze
    TOLERANCE = 1e-6

    module_function

    def unmeasured?(value)
      value.nil? || value == "unmeasured"
    end

    def load_json(path, label)
      raise InvalidInput, "#{label} file not found: #{path}" unless File.file?(path)

      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidInput, "invalid #{label} JSON: #{error.message}"
    end

    def require_string!(value, context)
      unless value.is_a?(String) && !value.strip.empty?
        raise InvalidInput, "#{context} must be a non-empty string"
      end

      value
    end

    def require_hash!(value, context)
      raise InvalidInput, "#{context} must be an object" unless value.is_a?(Hash)

      value
    end

    def finite_nonnegative!(value, context)
      unless value.is_a?(Numeric) && value.finite? && value >= 0
        raise InvalidInput, "#{context} must be a nonnegative finite number"
      end

      value
    end

    def read_measurement!(raw, context, allow_negative: false)
      return { "state" => "unmeasured", "value" => nil } if unmeasured?(raw)

      unless raw.is_a?(Numeric) && raw.finite? && (allow_negative || raw >= 0)
        qualifier = allow_negative ? "finite number" : "nonnegative finite number"
        raise InvalidInput, "#{context} must be a #{qualifier}, null, or \"unmeasured\""
      end

      { "state" => "measured", "value" => raw }
    end

    def normalize_number(value)
      value.is_a?(Float) ? value.round(9) : value
    end

    def canonical_value(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.to_h do |key|
          original = value.key?(key) ? value[key] : value[key.to_sym]
          [key, canonical_value(original)]
        end
      when Array
        value.map { |item| canonical_value(item) }
      else
        value
      end
    end

    def canonical_json(value)
      JSON.generate(canonical_value(value))
    end

    def validate_period!(period, context)
      require_hash!(period, context)
      require_string!(period["start"], "#{context}.start")
      require_string!(period["end"], "#{context}.end")
      period["label"] ? require_string!(period["label"], "#{context}.label") : nil
      period
    end

    def validate_target!(target)
      require_hash!(target, "target")
      require_string!(target["id"], "target.id")
      require_string!(target["path"], "target.path")
      sha = require_string!(target["sha256"], "target.sha256")
      unless sha.match?(/\A[0-9a-f]{64}\z/)
        raise InvalidInput, "target.sha256 must be a 64-character lowercase SHA-256 digest"
      end

      target
    end

    def same_json?(left, right)
      canonical_json(left) == canonical_json(right)
    end

    def validate_document!(raw, require_benefits: true)
      require_hash!(raw, "raw")
      unless raw["schema_version"] == SCHEMA_VERSION && raw["kind"] == RAW_KIND
        raise InvalidInput, "raw kind/schema_version must be #{RAW_KIND} v#{SCHEMA_VERSION}"
      end

      validate_period!(raw["period"], "period")
      validate_target!(raw["target"])
      issues = raw["issues"]
      unless issues.is_a?(Array) && issues.uniq == issues && (REQUIRED_ISSUES - issues).empty?
        raise InvalidInput, "issues must include #{REQUIRED_ISSUES.join(', ')} without duplicates"
      end
      require_string!(raw["currency"], "currency")
      require_string!(raw["price_date"], "price_date")
      require_string!(raw["price_source"], "price_source") if raw.key?("price_source")
      unit = raw["unit"] || raw["currency"]
      require_string!(unit, "unit")

      comparison_group = raw["comparison_group"] || "comparison"
      treatment_group = raw["treatment_group"] || "treatment"
      require_string!(comparison_group, "comparison_group")
      require_string!(treatment_group, "treatment_group")
      raise InvalidInput, "comparison_group and treatment_group must differ" if comparison_group == treatment_group

      groups = require_hash!(raw["groups"], "groups")
      [comparison_group, treatment_group].each do |group_name|
        group = require_hash!(groups[group_name], "groups.#{group_name}")
        costs = require_hash!(group["costs"], "groups.#{group_name}.costs")
        REQUIRED_ISSUES.each do |issue|
          issue_costs = require_hash!(costs[issue], "groups.#{group_name}.costs.#{issue}")
          REQUIRED_COST_CATEGORIES.each do |category|
            unless issue_costs.key?(category)
              raise InvalidInput, "groups.#{group_name}.costs.#{issue} is missing category #{category}"
            end
            read_measurement!(issue_costs[category], "groups.#{group_name}.costs.#{issue}.#{category}")
          end
          extra = issue_costs.keys - REQUIRED_COST_CATEGORIES
          unless extra.empty?
            raise InvalidInput, "groups.#{group_name}.costs.#{issue} has unknown category(s): #{extra.join(', ')}"
          end
        end
        extra_issues = costs.keys - REQUIRED_ISSUES
        unless extra_issues.empty?
          raise InvalidInput, "groups.#{group_name}.costs has unknown issue(s): #{extra_issues.join(', ')}"
        end
      end

      pools = Array(raw["fixed_cost_pools"])
      pool_ids = {}
      pools.each_with_index do |pool, index|
        context = "fixed_cost_pools[#{index}]"
        require_hash!(pool, context)
        id = require_string!(pool["id"], "#{context}.id")
        raise InvalidInput, "duplicate fixed_cost_pool id #{id.inspect}" if pool_ids.key?(id)

        pool_ids[id] = true
        issue = require_string!(pool["issue"], "#{context}.issue")
        unless REQUIRED_ISSUES.include?(issue)
          raise InvalidInput, "#{context}.issue must be one of #{REQUIRED_ISSUES.join(', ')}"
        end
        category = require_string!(pool["category"], "#{context}.category")
        unless REQUIRED_COST_CATEGORIES.include?(category)
          raise InvalidInput, "#{context}.category must be one of #{REQUIRED_COST_CATEGORIES.join(', ')}"
        end
        read_measurement!(pool["total"], "#{context}.total")
        if pool.key?("unit") && pool["unit"] != unit
          raise InvalidInput, "#{context}.unit must match document unit #{unit.inspect}"
        end
        if pool.key?("period") && !same_json?(pool["period"], raw["period"])
          raise InvalidInput, "#{context}.period must match the document period"
        end
        allocation = require_hash!(pool["allocation"], "#{context}.allocation")
        require_string!(allocation["method"], "#{context}.allocation.method")
        require_string!(allocation["driver"], "#{context}.allocation.driver")
        weights = require_hash!(allocation["weights"], "#{context}.allocation.weights")
        unless weights.keys.sort == [comparison_group, treatment_group].sort
          raise InvalidInput, "#{context}.allocation.weights must contain exactly comparison and treatment groups"
        end
        weights.each do |group_name, weight|
          finite_nonnegative!(weight, "#{context}.allocation.weights.#{group_name}")
        end
        if weights.values.sum <= 0
          raise InvalidInput, "#{context}.allocation.weights must have a positive sum"
        end
        if pool.key?("allocated")
          allocated = require_hash!(pool["allocated"], "#{context}.allocated")
          unless allocated.keys.sort == [comparison_group, treatment_group].sort
            raise InvalidInput, "#{context}.allocated must contain exactly comparison and treatment groups"
          end
          released = normalize_number(pool["total"]) if !unmeasured?(pool["total"])
          unless unmeasured?(pool["total"])
            allocated.each do |group_name, value|
              finite_nonnegative!(value, "#{context}.allocated.#{group_name}")
              expected = released * weights.fetch(group_name) / weights.values.sum.to_f
              if (value - expected).abs > TOLERANCE
                raise InvalidInput, "#{context}.allocated.#{group_name} does not match weighted allocation"
              end
            end
          end
        end
      end

      if require_benefits
        validate_benefits!(raw)
        validate_scenarios!(raw)
      end
      true
    end

    def validate_benefits!(raw)
      benefits = require_hash!(raw["benefits"], "benefits")
      measured = require_hash!(benefits["measured_comprehension"], "benefits.measured_comprehension")
      assumed = require_hash!(benefits["assumed_incident_avoidance"], "benefits.assumed_incident_avoidance")
      unless measured["basis"] == "measured"
        raise InvalidInput, "benefits.measured_comprehension.basis must be measured"
      end
      unless assumed["basis"] == "assumption"
        raise InvalidInput, "benefits.assumed_incident_avoidance.basis must be assumption"
      end
      if measured["includes_incident_avoidance"] == true || assumed["includes_comprehension_time_saving"] == true
        raise InvalidInput, "double_counting_detected: measured comprehension and assumed incident avoidance overlap"
      end
      unless measured["excludes_incident_avoidance"] == true
        raise InvalidInput, "measured comprehension saving must declare excludes_incident_avoidance=true"
      end
      unless assumed["excludes_comprehension_time_saving"] == true
        raise InvalidInput, "assumed incident avoidance must declare excludes_comprehension_time_saving=true"
      end
      if measured.key?("hours_saved")
        read_measurement!(measured["hours_saved"], "benefits.measured_comprehension.hours_saved", allow_negative: true)
      end
      read_measurement!(measured["seconds_saved"], "benefits.measured_comprehension.seconds_saved", allow_negative: true) if measured.key?("seconds_saved")
      labor = raw["labor_rate"]
      if labor.is_a?(Hash)
        read_measurement!(labor["amount"], "labor_rate.amount")
        if labor.key?("price_date") && labor["price_date"] != raw["price_date"]
          raise InvalidInput, "labor_rate.price_date must match document price_date"
        end
      elsif !labor.nil? && labor != "unmeasured"
        raise InvalidInput, "labor_rate must be an object, null, or \"unmeasured\""
      end
      true
    end

    def validate_scenarios!(raw)
      scenarios = require_hash!(raw["scenarios"], "scenarios")
      SCENARIOS.each do |name|
        scenario = require_hash!(scenarios[name], "scenarios.#{name}")
        %w[expected_incidents_avoided_per_period cost_per_incident].each do |key|
          next unless scenario.key?(key)

          read_measurement!(scenario[key], "scenarios.#{name}.#{key}")
        end
      end
      true
    end

    def group_costs_empty
      REQUIRED_ISSUES.to_h do |issue|
        [issue, REQUIRED_COST_CATEGORIES.to_h { |category| [category, { "state" => "measured", "value" => 0 }] }]
      end
    end

    def combine_states(states, _context)
      if states.any? { |entry| entry.fetch("state") != "measured" }
        return { "state" => "unmeasured", "value" => nil }
      end

      total = states.sum { |entry| entry.fetch("value") }
      { "state" => "measured", "value" => normalize_number(total) }
    end

    def allocate_pool(pool, comparison_group, treatment_group)
      weights = pool.dig("allocation", "weights")
      total = pool["total"]
      if unmeasured?(total)
        return {
          "state" => "unmeasured",
          "reason" => "unmeasured_fixed_cost_total",
          "allocated" => [comparison_group, treatment_group].to_h { |group_name| [group_name, nil] }
        }
      end

      sum = weights.values.sum.to_f
      allocated = [comparison_group, treatment_group].to_h do |group_name|
        [group_name, normalize_number(total * weights.fetch(group_name) / sum)]
      end
      if pool.key?("allocated")
        pool["allocated"].each do |group_name, declared|
          if (declared - allocated.fetch(group_name)).abs > TOLERANCE
            raise InvalidInput, "fixed pool #{pool['id']} allocated amount for #{group_name} is inconsistent"
          end
        end
      end
      {
        "state" => "measured",
        "allocated" => allocated,
        "weights" => weights,
        "method" => pool.dig("allocation", "method"),
        "driver" => pool.dig("allocation", "driver")
      }
    end

    def cost_attribution(raw)
      validate_document!(raw, require_benefits: false)
      comparison_group = raw["comparison_group"] || "comparison"
      treatment_group = raw["treatment_group"] || "treatment"
      groups = raw.fetch("groups")
      unit = raw["unit"] || raw["currency"]
      period = raw.fetch("period")
      pools = Array(raw["fixed_cost_pools"])

      effective_groups = [comparison_group, treatment_group]
      fixed_cells = effective_groups.to_h do |group_name|
        [group_name, group_costs_empty]
      end

      pool_reports = pools.map do |pool|
        allocation = allocate_pool(pool, comparison_group, treatment_group)
        effective_groups.each do |group_name|
          value = allocation.fetch("allocated").fetch(group_name)
          entry = value.nil? ? { "state" => "unmeasured", "value" => nil } : { "state" => "measured", "value" => value }
          cell = fixed_cells.fetch(group_name).fetch(pool.fetch("issue")).fetch(pool.fetch("category"))
          fixed_cells.fetch(group_name).fetch(pool.fetch("issue"))[pool.fetch("category")] =
            combine_states([cell, entry], "fixed allocation #{pool['id']}")
        end
        {
          "id" => pool.fetch("id"),
          "issue" => pool.fetch("issue"),
          "category" => pool.fetch("category"),
          "total" => normalize_number(pool["total"]),
          "total_state" => unmeasured?(pool["total"]) ? "unmeasured" : "measured",
          "unit" => unit,
          "period" => period,
          "allocation" => {
            "method" => pool.dig("allocation", "method"),
            "driver" => pool.dig("allocation", "driver"),
            "weights" => pool.dig("allocation", "weights"),
            "state" => allocation.fetch("state"),
            "allocated" => allocation.fetch("allocated")
          },
          "reason" => allocation["reason"]
        }.compact
      end

      group_reports = {}
      unmeasured_fields = []
      effective_groups.each do |group_name|
        costs = groups.fetch(group_name).fetch("costs")
        issue_reports = {}
        issue_totals = []
        REQUIRED_ISSUES.each do |issue|
          categories = {}
          category_totals = []
          REQUIRED_COST_CATEGORIES.each do |category|
            direct = read_measurement!(costs.fetch(issue).fetch(category),
                                       "groups.#{group_name}.costs.#{issue}.#{category}")
            fixed = fixed_cells.fetch(group_name).fetch(issue).fetch(category)
            total = combine_states([direct, fixed], "#{group_name}/#{issue}/#{category}")
            if total.fetch("state") != "measured"
              unmeasured_fields << "#{group_name}.#{issue}.#{category}"
            end
            categories[category] = {
              "direct" => direct.fetch("value"),
              "direct_state" => direct.fetch("state"),
              "fixed_allocated" => fixed.fetch("value"),
              "fixed_allocated_state" => fixed.fetch("state"),
              "total" => total.fetch("value"),
              "state" => total.fetch("state")
            }
            category_totals << total
          end
          issue_total = combine_states(category_totals, "#{group_name}/#{issue}")
          unmeasured_fields << "#{group_name}.#{issue}" if issue_total.fetch("state") != "measured"
          issue_totals << issue_total
          issue_reports[issue] = {
            "categories" => categories,
            "total" => issue_total.fetch("value"),
            "state" => issue_total.fetch("state")
          }
        end
        group_total = combine_states(issue_totals, "#{group_name}")
        unmeasured_fields << group_name if group_total.fetch("state") != "measured"
        group_reports[group_name] = {
          "label" => groups.dig(group_name, "label") || group_name,
          "issues" => issue_reports,
          "total" => group_total.fetch("value"),
          "state" => group_total.fetch("state")
        }
      end

      comparison_total = group_reports.dig(comparison_group, "total")
      treatment_total = group_reports.dig(treatment_group, "total")
      difference_total = if comparison_total.nil? || treatment_total.nil?
        nil
      else
        normalize_number(treatment_total - comparison_total)
      end
      differences_by_issue = {}
      differences_by_category = {}
      REQUIRED_ISSUES.each do |issue|
        comp_issue = group_reports.dig(comparison_group, "issues", issue, "total")
        treat_issue = group_reports.dig(treatment_group, "issues", issue, "total")
        differences_by_issue[issue] = {
          "delta" => comp_issue.nil? || treat_issue.nil? ? nil : normalize_number(treat_issue - comp_issue),
          "state" => comp_issue.nil? || treat_issue.nil? ? "unmeasured" : "measured"
        }
      end
      REQUIRED_COST_CATEGORIES.each do |category|
        comp_sum = REQUIRED_ISSUES.map { |issue| group_reports.dig(comparison_group, "issues", issue, "categories", category) }
        treat_sum = REQUIRED_ISSUES.map { |issue| group_reports.dig(treatment_group, "issues", issue, "categories", category) }
        if comp_sum.any? { |entry| entry["state"] != "measured" } ||
           treat_sum.any? { |entry| entry["state"] != "measured" }
          differences_by_category[category] = { "delta" => nil, "state" => "unmeasured" }
        else
          comp_value = comp_sum.sum { |entry| entry.fetch("total") }
          treat_value = treat_sum.sum { |entry| entry.fetch("total") }
          differences_by_category[category] = {
            "delta" => normalize_number(treat_value - comp_value),
            "state" => "measured"
          }
        end
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => ATTRIBUTION_KIND,
        "issue_id" => raw.fetch("issue_id", ISSUE_ID),
        "task_id" => raw.fetch("task_id", TASK_ID),
        "feature_id" => raw.fetch("feature_id", FEATURE_ID),
        "criteria" => raw.fetch("criteria", CRITERIA),
        "provenance" => raw["provenance"],
        "period" => period,
        "target" => raw.fetch("target"),
        "issues" => REQUIRED_ISSUES,
        "cost_categories" => REQUIRED_COST_CATEGORIES,
        "currency" => raw.fetch("currency"),
        "unit" => unit,
        "price_date" => raw.fetch("price_date"),
        "price_source" => raw["price_source"],
        "comparison_group" => comparison_group,
        "treatment_group" => treatment_group,
        "groups" => group_reports,
        "fixed_cost_allocation" => pool_reports,
        "differences" => {
          "treatment_minus_comparison" => {
            "total" => difference_total,
            "state" => difference_total.nil? ? "unmeasured" : "measured",
            "by_issue" => differences_by_issue,
            "by_category" => differences_by_category
          }
        },
        "unmeasured_fields" => unmeasured_fields,
        "status" => unmeasured_fields.empty? ? "measured" : "incomplete_unmeasured"
      }
    end

    def benefit_component_measured(measured, raw)
      base = {
        "basis" => "measured",
        "source" => measured["source"],
        "excludes_incident_avoidance" => true
      }
      hours_state = if measured.key?("hours_saved")
        read_measurement!(measured["hours_saved"], "benefits.measured_comprehension.hours_saved", allow_negative: true)
      elsif measured.key?("seconds_saved")
        seconds_state = read_measurement!(measured["seconds_saved"], "benefits.measured_comprehension.seconds_saved", allow_negative: true)
        if seconds_state["state"] == "measured"
          { "state" => "measured", "value" => seconds_state["value"] / 3600.0 }
        else
          { "state" => "unmeasured", "value" => nil }
        end
      else
        { "state" => "unmeasured", "value" => nil }
      end
      labor = raw["labor_rate"]
      rate_state = if labor.is_a?(Hash) && labor.key?("amount")
        read_measurement!(labor["amount"], "labor_rate.amount")
      else
        { "state" => "unmeasured", "value" => nil }
      end
      if hours_state["state"] != "measured" || rate_state["state"] != "measured"
        return base.merge(
          "hours_saved" => hours_state["value"],
          "hours_saved_state" => hours_state["state"],
          "unit_price" => rate_state["value"],
          "unit_price_state" => rate_state["state"],
          "value" => nil,
          "state" => "unmeasured",
          "reason" => rate_state["state"] == "unmeasured" ? "missing_unit_price" : "unmeasured_measured_comprehension"
        )
      end
      value = hours_state.fetch("value") * rate_state.fetch("value")
      base.merge(
        "hours_saved" => normalize_number(hours_state.fetch("value")),
        "hours_saved_state" => "measured",
        "unit_price" => normalize_number(rate_state.fetch("value")),
        "unit_price_state" => "measured",
        "unit" => labor && labor["unit"],
        "value" => normalize_number(value),
        "state" => "measured",
        "reason" => nil
      ).compact
    end

    def scenario_assumed_benefit(raw, scenario_name)
      assumed = raw.fetch("benefits").fetch("assumed_incident_avoidance")
      scenario = raw.fetch("scenarios").fetch(scenario_name)
      incidents_raw = if scenario.key?("expected_incidents_avoided_per_period")
        scenario["expected_incidents_avoided_per_period"]
      elsif scenario.key?("expected_incidents_avoided")
        scenario["expected_incidents_avoided"]
      else
        assumed["expected_incidents_avoided_per_period"]
      end
      cost_raw = scenario.key?("cost_per_incident") ? scenario["cost_per_incident"] : assumed["cost_per_incident"]
      incidents = read_measurement!(incidents_raw, "scenarios.#{scenario_name}.expected_incidents_avoided_per_period")
      cost = read_measurement!(cost_raw, "scenarios.#{scenario_name}.cost_per_incident")
      base = {
        "basis" => "assumption",
        "excludes_comprehension_time_saving" => true,
        "assumptions" => scenario["assumptions"] || assumed["assumptions"] || [],
        "expected_incidents_avoided_per_period" => incidents["value"],
        "cost_per_incident" => cost["value"],
        "incidents_state" => incidents["state"],
        "cost_per_incident_state" => cost["state"],
        "value_per_incident" => cost["value"]
      }
      reasons = []
      reasons << "unmeasured_incident_assumption" if incidents["state"] != "measured"
      reasons << "missing_unit_price" if cost["state"] != "measured"
      if reasons.any?
        return base.merge("value" => nil, "state" => "unmeasured", "reason" => reasons.join(","))
      end
      value = incidents.fetch("value") * cost.fetch("value")
      base.merge("value" => normalize_number(value), "state" => "measured", "reason" => nil).compact
    end

    def compute_scenario(raw, scenario_name, attribution)
      comparison_group = raw["comparison_group"] || "comparison"
      treatment_group = raw["treatment_group"] || "treatment"
      measured = benefit_component_measured(raw.fetch("benefits").fetch("measured_comprehension"), raw)
      assumed = scenario_assumed_benefit(raw, scenario_name)
      cost_total = attribution.dig("groups", treatment_group, "total")
      cost_state = attribution.dig("groups", treatment_group, "state") || "unmeasured"
      total_benefit = if measured["state"] == "measured" && assumed["state"] == "measured"
        normalize_number(measured.fetch("value") + assumed.fetch("value"))
      end
      unmeasured_reasons = []
      unmeasured_reasons << measured["reason"] if measured["state"] != "measured" && measured["reason"]
      unmeasured_reasons << assumed["reason"] if assumed["state"] != "measured" && assumed["reason"]
      unmeasured_reasons << "unmeasured_cost" if cost_total.nil?
      net_benefit = total_benefit.nil? || cost_total.nil? ? nil : normalize_number(total_benefit - cost_total)
      roi = nil
      roi_status = if total_benefit.nil? || cost_total.nil?
        "unmeasured"
      elsif cost_total.zero?
        "undefined_zero_cost"
      else
        "defined"
      end
      roi = normalize_number((total_benefit - cost_total) / cost_total.to_f) if roi_status == "defined"

      break_even = {
        "benefit_amount_required" => cost_total.nil? ? nil : normalize_number(cost_total),
        "incidents_required" => nil,
        "incidents_required_ceiling" => nil,
        "status" => "unmeasured",
        "reason" => nil
      }
      break_even_reason = nil
      if cost_total.nil?
        break_even_reason = "unmeasured_cost"
      elsif assumed["cost_per_incident_state"] != "measured"
        break_even_reason = "missing_unit_price"
      elsif assumed.fetch("value_per_incident").zero?
        break_even_reason = "zero_unit_value"
      elsif measured["state"] != "measured"
        break_even_reason = measured["reason"] || "unmeasured_measured_comprehension"
      else
        needed = (cost_total - measured.fetch("value")).to_f / assumed.fetch("value_per_incident")
        needed = 0.0 if needed.negative?
        break_even = {
          "benefit_amount_required" => normalize_number(cost_total),
          "incidents_required" => needed.round(9),
          "incidents_required_ceiling" => needed.ceil,
          "status" => "defined",
          "reason" => nil
        }
      end
      break_even["reason"] = break_even_reason if break_even_reason

      {
        "scenario" => scenario_name,
        "status" => unmeasured_reasons.empty? ? "complete" : "unmeasured",
        "unmeasured_reasons" => unmeasured_reasons,
        "measured_comprehension_benefit" => measured,
        "assumed_incident_avoidance_benefit" => assumed,
        "benefit_components_separated" => true,
        "total_benefit" => total_benefit,
        "total_cost" => cost_total.nil? ? nil : normalize_number(cost_total),
        "total_cost_state" => cost_state,
        "net_benefit" => net_benefit,
        "roi" => roi,
        "roi_status" => roi_status,
        "roi_formula" => "(benefit - cost) / cost",
        "break_even" => break_even,
        "comparison_group" => comparison_group,
        "treatment_group" => treatment_group
      }
    end

    def sensitivity(raw)
      validate_document!(raw)
      attribution = cost_attribution(raw)
      scenario_results = SCENARIOS.to_h do |scenario_name|
        [scenario_name, compute_scenario(raw, scenario_name, attribution)]
      end
      all_complete = scenario_results.values.all? { |entry| entry["status"] == "complete" }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => SENSITIVITY_KIND,
        "issue_id" => raw.fetch("issue_id", ISSUE_ID),
        "task_id" => raw.fetch("task_id", TASK_ID),
        "feature_id" => raw.fetch("feature_id", FEATURE_ID),
        "criteria" => raw.fetch("criteria", CRITERIA),
        "provenance" => raw["provenance"],
        "period" => raw.fetch("period"),
        "target" => raw.fetch("target"),
        "currency" => raw.fetch("currency"),
        "unit" => raw["unit"] || raw["currency"],
        "price_date" => raw.fetch("price_date"),
        "price_source" => raw["price_source"],
        "cost_attribution" => attribution,
        "benefit_inputs" => {
          "measured_comprehension" => raw.dig("benefits", "measured_comprehension"),
          "assumed_incident_avoidance" => raw.dig("benefits", "assumed_incident_avoidance"),
          "labor_rate" => raw["labor_rate"],
          "scenarios" => raw.fetch("scenarios")
        },
        "double_counting_guard" => {
          "approximation_flag" => false,
          "measured_comprehension_basis" => "measured",
          "assumed_incident_avoidance_basis" => "assumption",
          "excludes_incident_avoidance" => raw.dig("benefits", "measured_comprehension", "excludes_incident_avoidance") == true,
          "excludes_comprehension_time_saving" => raw.dig("benefits", "assumed_incident_avoidance", "excludes_comprehension_time_saving") == true,
          "overlap_detected" => false,
          "double_counted" => false,
          "note" => "Measured comprehension time savings and assumption-dependent incident avoidance are separate components and are summed only after both are independently evaluated."
        },
        "scenarios" => scenario_results,
        "claims" => {
          "general_defect_free_guarantee" => false,
          "measured_and_assumed_separated" => true,
          "double_counting_prevented" => true,
          "negative_benefit_preserved" => true,
          "zero_cost_not_divided_by_zero" => true,
          "missing_unit_price_not_zero" => true
        },
        "status" => all_complete ? "measured" : "incomplete_unmeasured",
        "limitations" => [
          "Assumed incident-avoidance values depend on declared assumptions and are not measurements.",
          "Measured comprehension time savings come only from the recorded neutral fixture provenance when supplied; no external human study is claimed here.",
          "Fixed costs are allocated by the declared weights and method; allocation choices remain assumptions.",
          "Missing unit prices and unmeasured costs or benefits are left unmeasured, never replaced by zero.",
          "ROI is undefined when total cost is zero; net benefit and break-even are still reported."
        ]
      }
    end

    def format_number(value)
      return "unmeasured" if value.nil?

      if value.is_a?(Float)
        value == value.to_i ? value.to_i.to_s : format("%.6f", value).sub(/0+\z/, "").sub(/\.\z/, "")
      else
        value.to_s
      end
    end

    def markdown_table(headers, rows)
      lines = []
      lines << "| #{headers.join(' | ')} |"
      lines << "| #{headers.map { '---' }.join(' | ')} |"
      rows.each { |row| lines << "| #{row.map { |cell| cell.to_s.gsub('|', '\\|') }.join(' | ')} |" }
      lines.join("\n")
    end

    def render_attribution_markdown(report)
      lines = []
      lines << "# AXON-05 GAP.209.1 cost attribution"
      lines << ""
      lines << "- status: `#{report.fetch('status')}`"
      lines << "- period: `#{report.dig('period', 'start')}` to `#{report.dig('period', 'end')}`"
      lines << "- target: `#{report.dig('target', 'id')}` (`#{report.dig('target', 'path')}`)"
      lines << "- issues: `#{report.fetch('issues').join(', ')}`"
      lines << "- unit/currency: `#{report.fetch('unit')}` / `#{report.fetch('currency')}`"
      lines << "- price date: `#{report.fetch('price_date')}`"
      lines << "- comparison group: `#{report.fetch('comparison_group')}`"
      lines << "- treatment group: `#{report.fetch('treatment_group')}`"
      lines << ""
      lines << "## Cost by category (comparison, treatment, delta)"
      rows = REQUIRED_COST_CATEGORIES.map do |category|
        comparison_entries = REQUIRED_ISSUES.map do |issue|
          report.dig("groups", report.fetch("comparison_group"), "issues", issue, "categories", category)
        end
        treatment_entries = REQUIRED_ISSUES.map do |issue|
          report.dig("groups", report.fetch("treatment_group"), "issues", issue, "categories", category)
        end
        delta = report.dig("differences", "treatment_minus_comparison", "by_category", category)
        all_measured = comparison_entries.all? { |entry| entry["state"] == "measured" } &&
                       treatment_entries.all? { |entry| entry["state"] == "measured" }
        comp = all_measured ? comparison_entries.sum { |entry| entry.fetch("total") } : nil
        treat = all_measured ? treatment_entries.sum { |entry| entry.fetch("total") } : nil
        [category, all_measured ? format_number(comp) : "unmeasured",
         all_measured ? format_number(treat) : "unmeasured",
         delta["state"] == "measured" ? format_number(delta["delta"]) : "unmeasured"]
      end
      lines << markdown_table(%w[category comparison treatment delta_treatment_minus_comparison], rows)
      lines << ""
      lines << "## Group totals"
      lines << ""
      total_rows = [report.fetch("comparison_group"), report.fetch("treatment_group")].map do |group_name|
        group = report.dig("groups", group_name)
        [group_name, group.fetch("label"), format_number(group.fetch("total")), group.fetch("state")]
      end
      lines << markdown_table(%w[group label total state], total_rows)
      lines << ""
      lines << "- total delta (treatment - comparison): `#{format_number(report.dig('differences', 'treatment_minus_comparison', 'total'))}` (#{report.dig('differences', 'treatment_minus_comparison', 'state')})"
      lines << ""
      lines << "## Fixed cost allocation"
      lines << ""
      pool_rows = report.fetch("fixed_cost_allocation").map do |pool|
        allocated = pool.dig("allocation", "allocated")
        [pool.fetch("id"), pool.fetch("issue"), pool.fetch("category"), format_number(pool["total"]),
         pool.dig("allocation", "method"), pool.dig("allocation", "driver"),
         format_number(allocated[report.fetch("comparison_group")]),
         format_number(allocated[report.fetch("treatment_group")]), pool.dig("allocation", "state")]
      end
      lines << markdown_table(
        %w[pool issue category total method driver comparison_allocated treatment_allocated state],
        pool_rows
      )
      lines << ""
      lines << "## Unmeasured fields"
      lines << ""
      if report.fetch("unmeasured_fields").empty?
        lines << "- none"
      else
        report.fetch("unmeasured_fields").each { |field| lines << "- `#{field}`" }
      end
      lines << ""
      lines.join("\n")
    end

    def render_sensitivity_markdown(report)
      lines = []
      lines << "# AXON-05 GAP.209.2 benefit and cost sensitivity"
      lines << ""
      lines << "- status: `#{report.fetch('status')}`"
      lines << "- target: `#{report.dig('target', 'id')}`; period: `#{report.dig('period', 'start')}` to `#{report.dig('period', 'end')}`"
      lines << "- unit/currency: `#{report.fetch('unit')}` / `#{report.fetch('currency')}`; price date: `#{report.fetch('price_date')}`"
      lines << "- double-counting guard: measured/comprehension and assumed/incident value are separated (overlap_detected=`#{report.dig('double_counting_guard', 'overlap_detected')}`)"
      lines << ""
      lines << "## Scenarios"
      lines << ""
      scenario_rows = SCENARIOS.map do |name|
        entry = report.dig("scenarios", name)
        [
          name,
          format_number(entry.dig("measured_comprehension_benefit", "value")),
          format_number(entry.dig("assumed_incident_avoidance_benefit", "value")),
          format_number(entry["total_benefit"]),
          format_number(entry["total_cost"]),
          format_number(entry["net_benefit"]),
          entry["roi"].nil? ? "nil (#{entry['roi_status']})" : format_number(entry["roi"]),
          format_number(entry.dig("break_even", "incidents_required")),
          entry.fetch("status")
        ]
      end
      lines << markdown_table(
        %w[scenario measured_comprehension_benefit assumed_incident_benefit total_benefit total_cost net_benefit roi break_even_incidents status],
        scenario_rows
      )
      lines << ""
      lines << "## Attribution summary"
      lines << ""
      cost = report.fetch("cost_attribution")
      lines << "- total cost status: `#{cost.fetch('status')}`; treatment total: `#{format_number(cost.dig('groups', cost.fetch('treatment_group'), 'total'))}`"
      lines << "- measured comprehension vs assumed incident avoidance are never merged into one unlabeled number."
      lines << "- negative benefit, zero cost, and missing unit prices are handled as explicit cases (see claims and limitations)."
      lines << ""
      lines << "## Claims and limitations"
      lines << ""
      report.fetch("claims").each { |key, value| lines << "- #{key}: `#{value}`" }
      report.fetch("limitations").each { |limitation| lines << "- #{limitation}" }
      lines << ""
      lines.join("\n")
    end

    def render_markdown(report)
      case report["kind"]
      when ATTRIBUTION_KIND then render_attribution_markdown(report)
      when SENSITIVITY_KIND then render_sensitivity_markdown(report)
      else raise InvalidInput, "unknown economics report kind #{report['kind'].inspect}"
      end
    end
  end
end
