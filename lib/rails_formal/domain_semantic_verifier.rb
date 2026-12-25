# frozen_string_literal: true

require "digest"
require "json"
require "set"

module RailsFormal
  # #22 (22.R1-R5) Verifiers for Domain Semantic Layer:
  # - Typed SQL -> relational predicate IR with SQL 3-valued NULL logic
  # - Differential validation against an independent DB/Lean oracle
  # - Training / holdout independence and leakage detection
  # - #25 intervention execution evidence binding
  module DomainSemanticVerifier
    ALLOWED_SQL_OPERATORS = %w[= != > >= < <= is_null is_not_null].freeze
    UNSAFE_SQL_FRAGMENT = /\b(?:select|union|insert|update|delete|drop|or|and|having|group\s+by|order\s+by|window|over)\b|;|--/i
    IDENTIFIER_RE = /\A[a-zA-Z_][a-zA-Z0-9_]*\z/
    SHA256_RE = /\A[0-9a-f]{64}\z/

    module_function

    def canonical_json(value)
      case value
      when Hash
        normalized = value.each_with_object({}) { |(k, v), acc| acc[k.to_s] = v }
        "{#{normalized.keys.sort.map { |k| "#{JSON.generate(k)}:#{canonical_json(normalized.fetch(k))}" }.join(',')}}"
      when Array
        "[#{value.map { |v| canonical_json(v) }.join(',')}]"
      else
        JSON.generate(value)
      end
    end

    def sha256_of(payload)
      Digest::SHA256.hexdigest(canonical_json(payload))
    end

    # 22.R1: Verify evaluation_point provenance on a SQL trace (never default to pre_state).
    def verify_trace_evaluation_point(trace)
      raw_point = trace.key?("evaluation_point") ? trace["evaluation_point"] : trace["observed_at"]
      if raw_point.nil? || raw_point.to_s.strip.empty?
        return { "valid" => false, "evaluation_point" => "unknown",
                 "reason" => "evaluation_point is missing; refusing to default to pre_state" }
      end

      point = raw_point.to_s
      if trace.key?("evaluation_point") && trace.key?("observed_at") &&
         trace["evaluation_point"].to_s != trace["observed_at"].to_s
        return { "valid" => false, "evaluation_point" => "contradictory",
                 "reason" => "evaluation_point (#{trace['evaluation_point']}) contradicts observed_at (#{trace['observed_at']})" }
      end

      if trace["provenance_verified"] == false || trace["post_outcome"] == true || trace["execution_trace"] == true
        return { "valid" => false, "evaluation_point" => point,
                 "reason" => "trace provenance is unverified or marked post-outcome/execution_trace" }
      end

      prov = trace["provenance"]
      if prov.is_a?(Hash)
        prov_point = prov["evaluation_point"] || prov["observed_at"] || prov["phase"]
        if prov_point && prov_point.to_s != point
          return { "valid" => false, "evaluation_point" => "contradictory",
                   "reason" => "trace provenance evaluation_point (#{prov_point}) contradicts trace evaluation_point (#{point})" }
        end
        if prov["verified"] == false
          return { "valid" => false, "evaluation_point" => point,
                   "reason" => "trace provenance is explicitly unverified" }
        end
      end

      unless point == "pre_state"
        return { "valid" => false, "evaluation_point" => point,
                 "reason" => "trace was observed at #{point.inspect}, not in the pre-state" }
      end

      { "valid" => true, "evaluation_point" => "pre_state" }
    end

    # 22.R2: Build a typed relational predicate IR from a restricted SELECT trace.
    def build_sql_predicate_ir(trace, pre_state_schema: nil)
      table = trace["table"].to_s
      unless table.match?(IDENTIFIER_RE)
        return { "status" => "diagnostic_only", "reason" => "invalid or missing SQL table identifier #{table.inspect}" }
      end

      %w[subquery having group_by distinct limit offset union window raw_sql].each do |unsupported_key|
        if trace[unsupported_key]
          return { "status" => "diagnostic_only",
                   "reason" => "#{unsupported_key} is outside the typed relational predicate fragment" }
        end
      end

      columns = Array(trace["columns"])
      if columns.any? { |c| !c.is_a?(String) || !c.match?(IDENTIFIER_RE) }
        return { "status" => "diagnostic_only",
                 "reason" => "columns must be plain identifiers (no aggregates, expressions, or wildcards)" }
      end

      joins = Array(trace["joins"])
      unless joins.all? { |j| j.is_a?(Hash) && (j["kind"].nil? || j["kind"] == "inner") }
        return { "status" => "diagnostic_only",
                 "reason" => "only INNER JOIN traces are mapped to a relational predicate" }
      end

      all_tables = [table]
      typed_joins = []
      joins.each do |join|
        jtable = join["table"].to_s
        unless jtable.match?(IDENTIFIER_RE)
          return { "status" => "diagnostic_only", "reason" => "invalid join table #{jtable.inspect}" }
        end
        if all_tables.include?(jtable) && join["alias"].to_s.strip.empty?
          return { "status" => "diagnostic_only", "reason" => "duplicate join table #{jtable.inspect} requires explicit alias" }
        end
        target_name = join["alias"].to_s.strip.empty? ? jtable : join["alias"].to_s
        all_tables << target_name

        on_pairs = Array(join["on"])
        if on_pairs.empty?
          return { "status" => "diagnostic_only", "reason" => "join on #{jtable} has no explicit ON keys" }
        end
        typed_on = on_pairs.map do |pair|
          unless pair.is_a?(Array) && pair.length == 2 && pair.all? { |c| c.is_a?(String) && c.match?(IDENTIFIER_RE) }
            return { "status" => "diagnostic_only", "reason" => "join ON condition must be [left_col, right_col] identifiers" }
          end
          { "left_table" => target_name, "left_column" => pair[0], "right_table" => table, "right_column" => pair[1] }
        end
        typed_joins << { "table" => jtable, "alias" => target_name, "kind" => "inner", "on" => typed_on }
      end

      if pre_state_schema.is_a?(Hash)
        ([table] + typed_joins.map { |j| j["table"] }).each do |t|
          unless pre_state_schema.key?(t)
            return { "status" => "diagnostic_only",
                     "reason" => "table #{t.inspect} does not exist in pre-state schema" }
          end
        end
        columns.each do |col|
          unless Array(pre_state_schema[table]).include?(col)
            return { "status" => "diagnostic_only",
                     "reason" => "column #{table}.#{col} does not exist in pre-state schema" }
          end
        end
      end

      typed_filters = []
      Array(trace["filters"]).each do |filter|
        unless filter.is_a?(Hash)
          return { "status" => "diagnostic_only", "reason" => "filter must be an object" }
        end
        return { "status" => "diagnostic_only", "reason" => "raw SQL filter expressions are not supported" } if filter["raw_sql"]

        op = filter["operator"].to_s.downcase
        unless ALLOWED_SQL_OPERATORS.include?(op)
          return { "status" => "diagnostic_only", "reason" => "unsupported SQL operator #{filter['operator'].inspect}" }
        end

        col = filter["column"].to_s
        unless col.match?(IDENTIFIER_RE)
          return { "status" => "diagnostic_only", "reason" => "invalid filter column #{col.inspect}" }
        end

        ftable = filter["table"]&.to_s
        if ftable.nil? || ftable.empty?
          # Reject ambiguous unqualified columns when multiple joined tables share the column name
          if pre_state_schema.is_a?(Hash) && typed_joins.any?
            matching_tables = all_tables.select { |t| Array(pre_state_schema[t]).include?(col) }
            if matching_tables.length > 1
              return { "status" => "diagnostic_only",
                       "reason" => "ambiguous unqualified column #{col.inspect} across joined tables #{matching_tables.join(', ')}" }
            end
          end
          ftable = table
        elsif !all_tables.include?(ftable)
          return { "status" => "diagnostic_only", "reason" => "filter references unknown table #{ftable.inspect}" }
        end

        if pre_state_schema.is_a?(Hash)
          real_table = typed_joins.find { |j| j["alias"] == ftable }&.fetch("table") || ftable
          unless Array(pre_state_schema[real_table]).include?(col)
            return { "status" => "diagnostic_only",
                     "reason" => "filter column #{ftable}.#{col} does not exist in pre-state schema" }
          end
        end

        if %w[is_null is_not_null].include?(op)
          typed_filters << { "table" => ftable, "column" => col, "operator" => op,
                             "operand_kind" => "null_check", "value" => nil, "value_type" => "null" }
          next
        end

        unless filter.key?("value")
          return { "status" => "diagnostic_only", "reason" => "filter on #{ftable}.#{col} is missing value" }
        end
        val = filter["value"]
        if val.nil?
          return { "status" => "diagnostic_only",
                   "reason" => "SQL comparison #{ftable}.#{col} #{op} NULL is UNKNOWN in 3-valued logic; use is_null/is_not_null" }
        end

        operand = classify_operand(val, filter["operand_kind"], filter["value_type"])
        return { "status" => "diagnostic_only", "reason" => operand.fetch("reason") } unless operand["valid"]

        typed_filters << {
          "table" => ftable,
          "column" => col,
          "operator" => op,
          "operand_kind" => operand.fetch("operand_kind"),
          "value" => operand.fetch("value"),
          "value_type" => operand.fetch("value_type")
        }
      end

      ir = {
        "kind" => "relational_exists_predicate",
        "schema_version" => 1,
        "semantics" => {
          "null_logic" => "sql_three_valued_false_for_unknown",
          "collection_semantics" => "set_exists",
          "join_binding" => "explicit_qualified_inner_join"
        },
        "base_table" => table,
        "projections" => columns.map { |c| { "table" => table, "column" => c } },
        "joins" => typed_joins,
        "filters" => typed_filters
      }

      { "status" => "mapped", "predicate_ir" => ir }
    end

    def classify_operand(val, explicit_kind, explicit_type)
      if val.is_a?(Integer)
        return { "valid" => true, "operand_kind" => explicit_kind || "literal", "value" => val, "value_type" => explicit_type || "int" }
      elsif val == true || val == false
        return { "valid" => true, "operand_kind" => explicit_kind || "literal", "value" => val, "value_type" => explicit_type || "bool" }
      elsif val.is_a?(String)
        if val.match?(/\A"(?:[^"\\]|\\.)*"\z/) || val.match?(/\A'(?:[^'\\]|\\.)*'\z/)
          return { "valid" => true, "operand_kind" => explicit_kind || "literal", "value" => val[1..-2], "value_type" => explicit_type || "str" }
        elsif val.match?(IDENTIFIER_RE)
          return { "valid" => true, "operand_kind" => explicit_kind || "bind_variable", "value" => val, "value_type" => explicit_type || "bind" }
        elsif val.match?(UNSAFE_SQL_FRAGMENT)
          return { "valid" => false, "reason" => "filter value #{val.inspect} contains unsupported SQL expression" }
        else
          return { "valid" => false, "reason" => "filter value #{val.inspect} is neither a typed literal nor a valid bind variable" }
        end
      end
      { "valid" => false, "reason" => "unsupported filter operand type #{val.class}" }
    end

    # 22.R2: Evaluate typed relational predicate IR with exact SQL 3-valued NULL logic.
    def evaluate_predicate_ir(predicate_ir, pre_state_db:, bindings: {})
      base_table = predicate_ir.fetch("base_table")
      base_rows = Array(pre_state_db[base_table])
      tuples = base_rows.map { |row| { base_table => row } }

      Array(predicate_ir["joins"]).each do |join|
        jtable = join.fetch("table")
        jalias = join.fetch("alias", jtable)
        jrows = Array(pre_state_db[jtable])
        next_tuples = []
        tuples.each do |tuple|
          jrows.each do |jrow|
            candidate = tuple.merge(jalias => jrow)
            matched = Array(join["on"]).all? do |on|
              lv = candidate.fetch(on.fetch("left_table"))[on.fetch("left_column")]
              rv = candidate.fetch(on.fetch("right_table"))[on.fetch("right_column")]
              # SQL INNER JOIN: NULL = NULL is UNKNOWN (false)
              !lv.nil? && !rv.nil? && lv == rv
            end
            next_tuples << candidate if matched
          end
        end
        tuples = next_tuples
      end

      tuples.any? do |tuple|
        three_valued_all?(Array(predicate_ir["filters"])) do |filter|
          eval_filter_3vl(tuple, filter, bindings)
        end == true
      end
    end

    def three_valued_all?(items)
      result = true
      items.each do |item|
        val = yield(item)
        return false if val == false

        result = :unknown if val == :unknown
      end
      result
    end

    def eval_filter_3vl(tuple, filter, bindings)
      row = tuple.fetch(filter.fetch("table"))
      col = filter.fetch("column")
      lv = row[col]
      op = filter.fetch("operator")
      return lv.nil? if op == "is_null"
      return !lv.nil? if op == "is_not_null"

      rv =
        if filter.fetch("operand_kind") == "bind_variable"
          var = filter.fetch("value")
          return :unknown unless bindings.key?(var)

          bindings[var]
        else
          filter.fetch("value")
        end

      # SQL 3-valued logic: any comparison with NULL evaluates to UNKNOWN
      return :unknown if lv.nil? || rv.nil?

      case op
      when "=" then lv == rv
      when "!=" then lv != rv
      when ">" then lv > rv
      when ">=" then lv >= rv
      when "<" then lv < rv
      when "<=" then lv <= rv
      else :unknown
      end
    rescue ArgumentError, NoMethodError
      :unknown
    end

    # 22.R2: Differential validation of typed predicate IR against an independent DB/Lean oracle.
    def validate_sql_predicate_equivalence(predicate_ir, pre_state_db:, bindings: {}, oracle:)
      ir_result = evaluate_predicate_ir(predicate_ir, pre_state_db: pre_state_db, bindings: bindings)
      oracle_result = oracle.call(predicate_ir, pre_state_db, bindings)
      if oracle_result.nil? || oracle_result == :unavailable
        return { "status" => "oracle_unavailable", "ir_result" => ir_result, "oracle_result" => oracle_result }
      end

      {
        "status" => ir_result == oracle_result ? "equivalent" : "mismatch",
        "ir_result" => ir_result,
        "oracle_result" => oracle_result,
        "predicate_ir" => predicate_ir
      }
    end

    # 22.R3: Verify training/holdout independence (revision, IDs, canonical row hashes, groups, split).
    def verify_holdout_independence(training, holdout)
      return { "status" => "not_observed", "independent" => false, "issues" => ["holdout not supplied"] } if holdout.nil?

      train_rows = Array(training["rows"])
      holdout_rows = Array(holdout["rows"])
      issues = []

      if holdout_rows.empty?
        return {
          "status" => "empty_holdout",
          "independent" => false,
          "issues" => ["holdout has 0 rows"],
          "denominators" => { "training_rows" => train_rows.length, "holdout_rows" => 0, "overlapping_rows" => 0, "overlapping_ids" => 0 }
        }
      end

      if training["split"] && holdout["split"] && training["split"].to_s == holdout["split"].to_s
        issues << "training and holdout declare the same split #{training['split'].inspect}"
      end

      train_hashes = train_rows.map { |r| sha256_of("values" => r["values"], "result" => r["result"]) }
      holdout_hashes = holdout_rows.map { |r| sha256_of("values" => r["values"], "result" => r["result"]) }
      overlapping_hashes = (train_hashes & holdout_hashes)
      if overlapping_hashes.any?
        issues << "holdout shares #{overlapping_hashes.length} identical canonical row(s) with training (data leakage)"
      end

      train_ids = train_rows.filter_map { |r| r["observation_id"] || r["id"] }
      holdout_ids = holdout_rows.filter_map { |r| r["observation_id"] || r["id"] }
      overlapping_ids = (train_ids & holdout_ids)
      if overlapping_ids.any?
        issues << "holdout shares #{overlapping_ids.length} observation ID(s) with training: #{overlapping_ids.join(', ')}"
      end

      train_groups = train_rows.filter_map { |r| r["group_id"] || r["session_id"] }
      holdout_groups = holdout_rows.filter_map { |r| r["group_id"] || r["session_id"] }
      overlapping_groups = (train_groups & holdout_groups)
      if overlapping_groups.any?
        issues << "holdout shares #{overlapping_groups.length} group/session ID(s) with training"
      end

      if training["source_revision"] && holdout["source_revision"] &&
         training["source_revision"] != holdout["source_revision"] &&
         holdout["allow_cross_revision"] != true
        issues << "holdout source_revision differs from training without explicit cross-revision declaration"
      end

      {
        "status" => issues.empty? ? "independent" : "leakage_detected",
        "independent" => issues.empty?,
        "issues" => issues,
        "denominators" => {
          "training_rows" => train_rows.length,
          "holdout_rows" => holdout_rows.length,
          "overlapping_rows" => overlapping_hashes.length,
          "overlapping_ids" => overlapping_ids.length,
          "overlapping_groups" => overlapping_groups.length
        }
      }
    end

    # 22.R4: Verify #25 intervention execution evidence binding.
    # Rejects bare self-declared {used_knobs:, causal_knobs:} without execution records.
    def verify_intervention_evidence(intervention)
      return { "status" => "not_observed", "verified" => false, "issues" => [] } if intervention.nil?
      return { "status" => "invalid", "verified" => false, "issues" => ["intervention record must be an object"] } unless intervention.is_a?(Hash)

      used = Array(intervention["used_knobs"]).map(&:to_s)
      causal = Array(intervention["causal_knobs"]).map(&:to_s)
      runs = Array(intervention["evidence"] || intervention["runs"] || intervention["executions"])

      if runs.empty?
        return {
          "status" => "unverified_self_declared",
          "verified" => false,
          "issues" => ["self-declared causal_knobs/used_knobs lack #25 intervention execution evidence"]
        }
      end

      issues = []
      verified_knobs = []
      runs.each_with_index do |run, idx|
        unless run.is_a?(Hash)
          issues << "intervention run #{idx} must be an object"
          next
        end
        knob = run["knob"].to_s
        issues << "intervention run #{idx} is missing knob" if knob.empty?
        issues << "intervention run #{idx} is missing fixed_conditions" unless run["fixed_conditions"].is_a?(Hash)
        issues << "intervention run #{idx} is not isolated/reset" unless run["isolated"] == true || run["reset"] == true
        issues << "intervention run #{idx} is missing before_state/after_state" unless run["before_state"].is_a?(Hash) && run["after_state"].is_a?(Hash)
        issues << "intervention run #{idx} is missing comparison_target" if run["comparison_target"].to_s.strip.empty?
        unless run.key?("baseline_outcome") && run.key?("intervened_outcome")
          issues << "intervention run #{idx} is missing baseline_outcome or intervened_outcome"
        end

        digest = run["evidence_sha256"].to_s
        if !digest.match?(SHA256_RE)
          issues << "intervention run #{idx} has missing or malformed evidence_sha256"
        else
          expected_digest = sha256_of(run.reject { |k, _| k == "evidence_sha256" })
          if digest != expected_digest
            issues << "intervention run #{idx} evidence_sha256 does not match run payload"
          end
        end

        if issues.empty? && run["baseline_outcome"] != run["intervened_outcome"]
          verified_knobs << knob
        end
      end

      return { "status" => "invalid_evidence", "verified" => false, "issues" => issues } unless issues.empty?

      if causal.empty? || verified_knobs.empty?
        return { "status" => "no_causal_knob", "verified" => true, "verified_knobs" => verified_knobs, "issues" => [] }
      end

      unverified_claimed = causal - verified_knobs
      unless unverified_claimed.empty?
        return {
          "status" => "unverified_causal_claim",
          "verified" => false,
          "verified_knobs" => verified_knobs,
          "issues" => ["claimed causal_knobs lack verified outcome-changing intervention runs: #{unverified_claimed.join(', ')}"]
        }
      end

      non_causal_used = used - verified_knobs
      if non_causal_used.empty?
        { "status" => "supported", "verified" => true, "verified_knobs" => verified_knobs, "issues" => [] }
      else
        { "status" => "uses_non_causal_conditions", "verified" => true, "verified_knobs" => verified_knobs,
          "non_causal_used" => non_causal_used, "issues" => [] }
      end
    end
  end
end
