# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require_relative "gen_audit"

module RailsFormal
  # W180: Capability 9 -- Fully Automated Business-Rule Recovery.
  #
  # Real CRuby 3.4.13 + Rails 8 ActiveRecord + SQLite schema pipeline that
  # extracts rule intervals from three independent artifact layers:
  #   (a) Ruby test observations
  #   (b) ActiveRecord model validations
  #   (c) SQLite PRAGMA table_info / CHECK / UNIQUE schema metadata
  #
  # Automated recovery can propose candidates and prove cross-layer
  # discrepancies, but it never grants normative status without an explicit
  # human sign-off token equal to the SHA-256 review bundle digest.
  module CapRuleRecovery
    SCENARIOS = %w[
      cross_layer_agreement
      test_vs_model_discrepancy
      schema_vs_model_drift
      code_edit_invalidates_prior_approval
    ].freeze

    SCENARIO_ALIASES = {
      "cross_layer_agreement" => "cross_layer_agreement",
      "agreement" => "cross_layer_agreement",
      "cross_layer_agreement_candidate" => "cross_layer_agreement",
      "test_vs_model_discrepancy" => "test_vs_model_discrepancy",
      "test_model_discrepancy" => "test_vs_model_discrepancy",
      "discrepancy" => "test_vs_model_discrepancy",
      "schema_vs_model_drift" => "schema_vs_model_drift",
      "schema_model_drift" => "schema_vs_model_drift",
      "not_null_drift" => "schema_vs_model_drift",
      "code_edit_invalidates_prior_approval" => "code_edit_invalidates_prior_approval",
      "stale_approval" => "code_edit_invalidates_prior_approval",
      "code_edit_stale_approval" => "code_edit_invalidates_prior_approval"
    }.freeze

    UNKNOWNS = {
      "fully_automated_normative_recovery" => "unknown",
      "unobserved_business_intent_oracle" => "unknown"
    }.freeze

    class Recovery
      def initialize(spec)
        raise ArgumentError, "scenario spec must be a JSON object" unless spec.is_a?(Hash)

        @spec = spec
        @scenario = normalize_scenario(spec)
        @field = parse_identifier(spec, "field", "amount")
        @unique_field = parse_identifier(spec, "unique_field", "code")
        @table = parse_identifier(spec, "table", "recovery_records")
        @observations_spec = parse_observations_spec(spec)
        if @scenario == "code_edit_invalidates_prior_approval"
          @initial_config = build_config(spec, stage: :initial)
          @final_config = build_config(spec, stage: :final)
          @config = @final_config
        else
          @config = build_config(spec, stage: :final)
          @initial_config = nil
          @final_config = nil
        end
      end

      def run(dir)
        FileUtils.mkdir_p(dir)
        if @scenario == "code_edit_invalidates_prior_approval"
          initial = recover_once(@initial_config, dir, "initial")
          final = recover_once(@final_config, dir, "final")
          prior_digest = initial["artifact_digest"]
          token = explicit_prior_token || prior_digest
          build_report(final, dir, token: token, prior_digest: prior_digest, initial: initial)
        else
          result = recover_once(@config, dir, "final")
          build_report(result, dir, token: extract_approval_token)
        end
      rescue LoadError => e
        base_error_report.merge("status" => "blocked", "reason" => e.message)
      rescue StandardError => e
        base_error_report.merge("status" => "unknown", "reason" => e.message)
      end

      private

      def normalize_scenario(spec)
        found, value = fetch_any(spec, %w[scenario protocol kind])
        raise ArgumentError, "scenario must be a string" unless found && value.is_a?(String)

        key = value.strip.downcase.tr("-", "_")
        SCENARIO_ALIASES[key] || raise(ArgumentError, "unsupported scenario: #{value}")
      end

      def fetch_any(hash, keys)
        keys.each do |key|
          return [true, hash[key]] if hash.key?(key)
          sym = key.to_sym
          return [true, hash[sym]] if hash.key?(sym)
        end
        [false, nil]
      end

      def fetch_hash(hash, *keys)
        found, value = fetch_any(hash, keys)
        found && value.is_a?(Hash) ? value : nil
      end

      def parse_identifier(spec, key, default)
        found, value = fetch_any(spec, [key])
        return default unless found && !value.nil?

        text = value.to_s
        raise ArgumentError, "#{key} must be a safe identifier" unless text.match?(/\A[a-z_][a-z0-9_]*\z/)

        text
      end

      def coerce_int(value, name)
        return value if value.is_a?(Integer)

        Integer(value.to_s, 10)
      rescue ArgumentError, TypeError
        raise ArgumentError, "#{name} must be an integer"
      end

      def coerce_bool(value, name)
        return value if value == true || value == false
        return true if %w[true 1 yes].include?(value.to_s.downcase)
        return false if %w[false 0 no].include?(value.to_s.downcase)

        raise ArgumentError, "#{name} must be a boolean"
      end

      def parse_observations_spec(spec)
        found, raw = fetch_any(spec, %w[test_observations observations])
        return nil unless found && !raw.nil?
        raise ArgumentError, "test_observations must be an array" unless raw.is_a?(Array)

        raw.map do |row|
          raise ArgumentError, "each observation must be an object" unless row.is_a?(Hash)

          value_found, value = fetch_any(row, %w[value input amount])
          raise ArgumentError, "observation value is required" unless value_found
          expected_found, expected = fetch_any(row, %w[expected_valid valid expected should_be_valid])
          raise ArgumentError, "observation expected validity is required" unless expected_found

          {
            "value" => coerce_int(value, "observation value"),
            "expected_valid" => coerce_bool(expected, "observation expected_valid")
          }
        end
      end

      def default_config(stage)
        base = {
          field: @field,
          unique_field: @unique_field,
          table: @table,
          test_lo: 0,
          test_hi: 100_000,
          test_lo_explicit: false,
          test_hi_explicit: false,
          model_lo: 0,
          model_hi: 100_000,
          model_allow_nil: false,
          schema_lo: 0,
          schema_hi: 100_000,
          schema_not_null: true,
          witness_candidate: nil,
          observations: (stage == :initial ? nil : @observations_spec)
        }
        case @scenario
        when "cross_layer_agreement"
          base
        when "test_vs_model_discrepancy"
          base.merge(model_hi: 50_000, schema_hi: 50_000, witness_candidate: 75_000)
        when "schema_vs_model_drift"
          base.merge(model_allow_nil: true, schema_not_null: true)
        when "code_edit_invalidates_prior_approval"
          hi = stage == :initial ? 100_000 : 50_000
          base.merge(test_hi: hi, model_hi: hi, schema_hi: hi)
        end
      end

      def build_config(spec, stage:)
        cfg = default_config(stage)
        sources = []
        if @scenario == "code_edit_invalidates_prior_approval"
          if stage == :initial
            sources << fetch_hash(spec, "initial", "before_edit", "prior")
          else
            sources << fetch_hash(spec, "edit", "code_edit", "after_edit")
            sources << spec
          end
        else
          sources << spec
        end
        sources.compact.each { |src| apply_config_overrides(cfg, src) }
        cfg
      end

      def apply_config_overrides(cfg, src)
        apply_rule_hash(cfg, src, "test")
        apply_rule_hash(cfg, src, "model")
        apply_rule_hash(cfg, src, "schema")

        found, value = fetch_any(src, %w[test_lo test_min])
        if found && !value.nil?
          cfg[:test_lo] = coerce_int(value, "test_lo")
          cfg[:test_lo_explicit] = true
        end
        found, value = fetch_any(src, %w[test_hi test_max expected_max])
        if found && !value.nil?
          cfg[:test_hi] = coerce_int(value, "test_hi")
          cfg[:test_hi_explicit] = true
        end
        set_int_override(cfg, src, :model_lo, %w[model_lo model_min], "model_lo")
        set_int_override(cfg, src, :model_hi, %w[model_hi model_max limit], "model_hi")
        set_int_override(cfg, src, :schema_lo, %w[schema_lo schema_min], "schema_lo")
        set_int_override(cfg, src, :schema_hi, %w[schema_hi schema_max db_max], "schema_hi")

        found, allow_nil = fetch_any(src, %w[model_allow_nil allow_nil model_allows_nil])
        cfg[:model_allow_nil] = coerce_bool(allow_nil, "model_allow_nil") if found && !allow_nil.nil?
        found, presence = fetch_any(src, %w[model_presence presence])
        cfg[:model_allow_nil] = !coerce_bool(presence, "model_presence") if found && !presence.nil?

        found, not_null = fetch_any(src, %w[schema_not_null not_null schema_requires_not_null])
        cfg[:schema_not_null] = coerce_bool(not_null, "schema_not_null") if found && !not_null.nil?

        found, witness = fetch_any(src, %w[witness witness_value])
        cfg[:witness_candidate] = coerce_int(witness, "witness") if found && !witness.nil?

        found, observations = fetch_any(src, %w[test_observations observations])
        cfg[:observations] = parse_observations_spec(src) if found && !observations.nil?
      end

      def apply_rule_hash(cfg, src, prefix)
        found, rule = fetch_any(src, ["#{prefix}_rule", "#{prefix}Rule", "#{prefix}RuleSpec"])
        return unless found && rule.is_a?(Hash)

        lo_found, lo = fetch_any(rule, %w[lo min lower])
        if lo_found && !lo.nil?
          cfg[:"#{prefix}_lo"] = coerce_int(lo, "#{prefix}_lo")
          mark_explicit(cfg, prefix, :lo)
        end
        hi_found, hi = fetch_any(rule, %w[hi max upper])
        if hi_found && !hi.nil?
          cfg[:"#{prefix}_hi"] = coerce_int(hi, "#{prefix}_hi")
          mark_explicit(cfg, prefix, :hi)
        end
        if prefix == "model"
          allow_found, allow = fetch_any(rule, %w[allowNil allow_nil allowsNil])
          cfg[:model_allow_nil] = coerce_bool(allow, "model_allow_nil") if allow_found && !allow.nil?
        elsif prefix == "schema"
          nn_found, not_null = fetch_any(rule, %w[notNull not_null requiresNotNull])
          cfg[:schema_not_null] = coerce_bool(not_null, "schema_not_null") if nn_found && !not_null.nil?
        end
      end

      def mark_explicit(cfg, prefix, bound)
        cfg[:"#{prefix}_#{bound}_explicit"] = true if prefix == "test"
      end

      def set_int_override(cfg, src, key, names, label)
        return if names.empty?

        found, value = fetch_any(src, names)
        return unless found && !value.nil?

        cfg[key] = coerce_int(value, label)
        yield if block_given?
      end

      def explicit_prior_token
        found, value = fetch_any(@spec, %w[
          prior_approval_digest priorApprovalDigest approved_digest approvedDigest
          prior_human_signoff_token priorHumanSignoffToken
        ])
        return value.to_s if found && !value.nil?

        extract_approval_token
      end

      def extract_approval_token
        found, value = fetch_any(@spec, %w[
          human_signoff_token humanSignoffToken human_approval_token humanApprovalToken
          approval_token approvalToken signoff_token signoffToken
        ])
        return value.to_s if found && !value.nil?

        nested = fetch_hash(@spec, "human_approval", "humanApproval", "approval")
        if nested
          found2, value2 = fetch_any(nested, %w[
            token approved_digest approvedDigest signoff_token signoffToken digest
          ])
          return value2.to_s if found2 && !value2.nil?
        end
        nil
      end

      def recover_once(cfg, dir, suffix)
        require "active_record"
        require "sqlite3"

        db_path = File.join(dir, "cap_rule_recovery_#{suffix}.sqlite3")
        cleanup_db_files(db_path)
        model_rule = nil
        observations = nil
        nil_probe = nil
        test_rule = nil
        begin
          ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: db_path)
          conn = ActiveRecord::Base.connection
          create_table!(conn, cfg)
          model_class = Class.new(ActiveRecord::Base) do
            self.table_name = cfg[:table]
          end
          add_validations(model_class, cfg)
          model_rule = extract_model_rule(model_class, cfg[:field])
          normalized_observations, test_rule = build_observations_and_test_rule(cfg, normalized_observations: cfg[:observations])
          observations = run_observations(model_class, cfg, normalized_observations, suffix)
          nil_probe = probe_nil(model_class, cfg, suffix)
        ensure
          disconnect_active_record
        end
        schema_rule = extract_schema_rule(db_path, cfg)
        mismatches = observations.select { |row| !row["match"] }
        payload = artifact_payload(test_rule, model_rule, schema_rule, cfg)
        digest = sha256_json(payload)
        {
          "config" => cfg,
          "testRule" => test_rule,
          "modelRule" => model_rule,
          "schemaRule" => schema_rule,
          "observations" => observations,
          "observation_mismatches" => mismatches,
          "nil_probe" => nil_probe,
          "artifact_payload" => payload,
          "artifact_digest" => digest
        }
      end

      def cleanup_db_files(path)
        [path, "#{path}-wal", "#{path}-shm", "#{path}-journal"].each do |file|
          File.delete(file) if File.file?(file)
        end
      end

      def disconnect_active_record
        ActiveRecord::Base.connection_pool.disconnect!
      rescue StandardError
        nil
      end

      def create_table!(conn, cfg)
        field = cfg[:field]
        unique_field = cfg[:unique_field]
        table = cfg[:table]
        not_null_sql = cfg[:schema_not_null] ? "NOT NULL" : ""
        conn.execute("DROP TABLE IF EXISTS #{table}")
        conn.execute(<<~SQL)
          CREATE TABLE #{table} (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            #{field} INTEGER #{not_null_sql} CHECK (#{field} >= #{cfg[:schema_lo]} AND #{field} <= #{cfg[:schema_hi]}),
            #{unique_field} TEXT NOT NULL UNIQUE
          )
        SQL
      end

      def add_validations(model_class, cfg)
        field = cfg[:field].to_sym
        model_class.validates(field, presence: true) unless cfg[:model_allow_nil]
        numericality = {
          only_integer: true,
          greater_than_or_equal_to: cfg[:model_lo],
          less_than_or_equal_to: cfg[:model_hi]
        }
        numericality[:allow_nil] = true if cfg[:model_allow_nil]
        model_class.validates(field, numericality: numericality)
      end

      def extract_model_rule(model_class, field)
        validators = model_class.validators_on(field.to_sym)
        presence = validators.any? { |validator| validator.kind == :presence }
        numericality = validators.find { |validator| validator.kind == :numericality }
        raise ArgumentError, "model numericality validator missing" unless numericality

        options = numericality.options
        lo = options[:greater_than_or_equal_to]
        hi = options[:less_than_or_equal_to]
        raise ArgumentError, "model numeric bounds missing" if lo.nil? || hi.nil?

        allow_nil = !presence && (numericality.nil? || options[:allow_nil] == true)
        {
          "lo" => lo,
          "hi" => hi,
          "allowNil" => allow_nil,
          "presenceValidator" => presence,
          "allowNilOption" => options[:allow_nil] == true,
          "validators" => validators.map { |validator| validator.kind.to_s }.sort,
          "source" => "active_record_validations",
          "field" => field.to_s
        }
      end

      def build_observations_and_test_rule(cfg, normalized_observations:)
        observations = normalized_observations || default_observations(cfg)
        if normalized_observations
          valid_values = observations.select { |row| row["expected_valid"] }.map { |row| row["value"] }
          if valid_values.empty? && (!cfg[:test_lo_explicit] || !cfg[:test_hi_explicit])
            raise ArgumentError, "test observations must include at least one valid value"
          end
          cfg[:test_lo] = valid_values.min unless cfg[:test_lo_explicit] || valid_values.empty?
          cfg[:test_hi] = valid_values.max unless cfg[:test_hi_explicit] || valid_values.empty?
        end
        test_rule = {
          "lo" => cfg[:test_lo],
          "hi" => cfg[:test_hi],
          "source" => "ruby_test_observations",
          "observationCount" => observations.size,
          "expectedValidValues" => observations.select { |row| row["expected_valid"] }.map { |row| row["value"] }.sort
        }
        [observations, test_rule]
      end

      def default_observations(cfg)
        lo = cfg[:test_lo]
        hi = cfg[:test_hi]
        values = [lo - 1, lo, hi, hi + 1]
        witness = cfg[:witness_candidate]
        values << witness if witness.is_a?(Integer) && witness >= lo && witness <= hi
        values.uniq.sort.map do |value|
          {
            "value" => value,
            "expected_valid" => value >= lo && value <= hi
          }
        end
      end

      def run_observations(model_class, cfg, observations, suffix)
        observations.each_with_index.map do |row, index|
          value = row["value"]
          record = model_class.new(
            cfg[:field].to_sym => value,
            cfg[:unique_field].to_sym => "obs-#{suffix}-#{index}-#{value}"
          )
          observed = record.valid?
          {
            "value" => value,
            "expected_valid" => row["expected_valid"],
            "observed_valid" => observed,
            "match" => observed == row["expected_valid"]
          }
        end
      end

      def probe_nil(model_class, cfg, suffix)
        field = cfg[:field]
        unique_field = cfg[:unique_field]
        table = cfg[:table]
        probe_value = "nil-probe-#{suffix}"
        record = model_class.new(field.to_sym => nil, unique_field.to_sym => probe_value)
        model_valid = record.valid?
        schema_rejected = false
        begin
          quoted = model_class.connection.quote(probe_value)
          model_class.connection.execute(
            "INSERT INTO #{table} (#{field}, #{unique_field}) VALUES (NULL, #{quoted})"
          )
        rescue ActiveRecord::StatementInvalid, SQLite3::ConstraintException
          schema_rejected = true
        end
        {
          "model_valid_with_nil" => model_valid,
          "schema_rejected_nil" => schema_rejected
        }
      end

      def extract_schema_rule(db_path, cfg)
        require "sqlite3"

        table = cfg[:table]
        field = cfg[:field]
        db = SQLite3::Database.new(db_path)
        db.results_as_hash = true
        begin
          info = db.execute("PRAGMA table_info(#{table})")
          row = info.find { |entry| entry["name"] == field }
          raise ArgumentError, "schema column #{field} missing" unless row

          not_null = row["notnull"].to_i == 1
          sql = db.get_first_value(
            "SELECT sql FROM sqlite_master WHERE type = 'table' AND name = ?", table
          ).to_s
          checks = sql.scan(/CHECK\s*\(([^)]*)\)/i).flatten.map(&:strip)
          lo = nil
          hi = nil
          checks.each do |expression|
            lo_match = expression.match(/#{Regexp.escape(field)}\s*>=\s*(-?\d+)/i)
            hi_match = expression.match(/#{Regexp.escape(field)}\s*<=\s*(-?\d+)/i)
            lo = lo_match[1].to_i if lo_match
            hi = hi_match[1].to_i if hi_match
          end
          raise ArgumentError, "schema CHECK interval missing for #{field}" if lo.nil? || hi.nil?

          unique_columns = []
          indexes = db.execute("PRAGMA index_list(#{table})")
          indexes.each do |index_row|
            next unless index_row["unique"].to_i == 1

            index_name = index_row["name"].to_s.gsub('"', '""')
            db.execute("PRAGMA index_info(\"#{index_name}\")").each do |column_row|
              unique_columns << column_row["name"] if column_row["name"]
            end
          end
          {
            "lo" => lo,
            "hi" => hi,
            "notNull" => not_null,
            "checks" => checks,
            "uniqueColumns" => unique_columns.uniq.sort,
            "table" => table,
            "field" => field,
            "source" => "sqlite_pragma_table_info_check_unique",
            "pragma" => {
              "cid" => row["cid"],
              "type" => row["type"],
              "notnull" => row["notnull"],
              "pk" => row["pk"]
            }
          }
        ensure
          db.close
        end
      end

      def artifact_payload(test_rule, model_rule, schema_rule, cfg)
        {
          "field" => cfg[:field],
          "testRule" => { "lo" => test_rule["lo"], "hi" => test_rule["hi"] },
          "modelRule" => {
            "lo" => model_rule["lo"],
            "hi" => model_rule["hi"],
            "allowNil" => model_rule["allowNil"]
          },
          "schemaRule" => {
            "lo" => schema_rule["lo"],
            "hi" => schema_rule["hi"],
            "notNull" => schema_rule["notNull"],
            "uniqueColumns" => schema_rule["uniqueColumns"]
          }
        }
      end

      def canonical(value)
        case value
        when Hash
          value.keys.map(&:to_s).sort.each_with_object({}) do |key, result|
            raw = value.key?(key) ? value[key] : value[key.to_sym]
            result[key] = canonical(raw)
          end
        when Array
          value.map { |item| canonical(item) }
        else
          value
        end
      end

      def sha256_json(value)
        Digest::SHA256.hexdigest(JSON.generate(canonical(value)))
      end

      def allows?(rule, value)
        rule["lo"] <= value && value <= rule["hi"]
      end

      def interval_witness(left, right)
        candidates = []
        if left["hi"] > right["hi"]
          candidates << ((right["hi"] + 1 + left["hi"]) / 2)
        elsif right["hi"] > left["hi"]
          candidates << ((left["hi"] + 1 + right["hi"]) / 2)
        end
        if left["lo"] < right["lo"]
          candidates << ((left["lo"] + right["lo"] - 1) / 2)
        elsif right["lo"] < left["lo"]
          candidates << ((right["lo"] + left["lo"] - 1) / 2)
        end
        candidates.concat([
          left["hi"], right["hi"], left["hi"] + 1, right["hi"] + 1,
          left["lo"], right["lo"], left["lo"] - 1, right["lo"] - 1, 75_000
        ])
        candidates.uniq.find { |value| allows?(left, value) != allows?(right, value) }
      end

      def detect_discrepancies(test_rule, model_rule, schema_rule)
        list = []
        if test_rule["lo"] != model_rule["lo"] || test_rule["hi"] != model_rule["hi"]
          list << {
            "kind" => "test_vs_model_discrepancy",
            "layerA" => "testRule",
            "layerB" => "modelRule",
            "testRule" => { "lo" => test_rule["lo"], "hi" => test_rule["hi"] },
            "modelRule" => { "lo" => model_rule["lo"], "hi" => model_rule["hi"] },
            "witness" => interval_witness(test_rule, model_rule)
          }
        end
        if model_rule["lo"] != schema_rule["lo"] || model_rule["hi"] != schema_rule["hi"]
          list << {
            "kind" => "schema_vs_model_interval_discrepancy",
            "layerA" => "modelRule",
            "layerB" => "schemaRule",
            "modelRule" => { "lo" => model_rule["lo"], "hi" => model_rule["hi"] },
            "schemaRule" => { "lo" => schema_rule["lo"], "hi" => schema_rule["hi"] },
            "witness" => interval_witness(model_rule, schema_rule)
          }
        end
        if model_rule["allowNil"] && schema_rule["notNull"]
          list << {
            "kind" => "schema_vs_model_not_null_drift",
            "layerA" => "modelRule",
            "layerB" => "schemaRule",
            "modelAllowsNil" => true,
            "schemaNotNull" => true,
            "witness" => "nil"
          }
        elsif !model_rule["allowNil"] && !schema_rule["notNull"]
          list << {
            "kind" => "schema_vs_model_nullable_drift",
            "layerA" => "modelRule",
            "layerB" => "schemaRule",
            "modelAllowsNil" => false,
            "schemaNotNull" => false,
            "witness" => "nil"
          }
        end
        list
      end

      def build_report(result, dir, token:, prior_digest: nil, initial: nil)
        test_rule = result.fetch("testRule")
        model_rule = result.fetch("modelRule")
        schema_rule = result.fetch("schemaRule")
        artifact_digest = result.fetch("artifact_digest")
        discrepancies = detect_discrepancies(test_rule, model_rule, schema_rule)
        cross_layer_agreement = discrepancies.empty?

        token_text = token.nil? ? nil : token.to_s
        approval_present = !token_text.nil? && !token_text.empty?
        approval_matches = approval_present &&
                           (token_text == artifact_digest || token_text.downcase == artifact_digest)
        approved_digest_hex =
          if approval_present
            if approval_matches
              artifact_digest
            elsif token_text.match?(/\A[0-9a-fA-F]{64}\z/)
              token_text.downcase
            else
              Digest::SHA256.hexdigest("rails-formal-cap-rule-recovery-approval:#{token_text}")
            end
          end

        normative_status =
          if approval_present && !approval_matches
            "staleApproval"
          elsif !cross_layer_agreement
            "discrepancyDetected"
          elsif approval_present && approval_matches
            "humanApproved"
          else
            "unapprovedHypothesis"
          end

        interval_witness = discrepancies.find { |item| item["witness"].is_a?(Integer) }
        witness = interval_witness && interval_witness["witness"]
        if witness.nil?
          mismatch = result["observation_mismatches"].first
          witness = mismatch["value"] if mismatch
        end

        certificate_text = lean_certificate(
          result, normative_status, discrepancies, approval_present, approved_digest_hex
        )
        certificate = GenAudit.verify(dir, "cap_rule_recovery.lean", certificate_text)
        verified = certificate["status"] == "proved"
        status = verified ? "verified_recovery_or_discrepancy_proved" :
          (certificate["status"] == "blocked" ? "blocked" : "unknown")
        normative_approved = normative_status == "humanApproved" && verified

        review_bundle = {
          "bundle_digest" => artifact_digest,
          "artifact_digest" => artifact_digest,
          "signature_sha256" => Digest::SHA256.hexdigest(
            "rails-formal-cap-rule-recovery-review-bundle:#{artifact_digest}"
          ),
          "signed" => true,
          "requires_human_signoff" => true,
          "normative_approved" => normative_approved,
          "normative_status" => normative_status,
          "layers" => result["artifact_payload"]
        }
        human_approval = {
          "present" => approval_present,
          "matches_digest" => approval_matches,
          "approved_digest" => approved_digest_hex,
          "token_sha256" => approval_present ? Digest::SHA256.hexdigest(token_text) : nil,
          "signoff_required" => true
        }
        outcome =
          case normative_status
          when "humanApproved" then "human_approved"
          when "staleApproval" then "stale_approval_detected"
          when "discrepancyDetected"
            if discrepancies.any? { |item| item["kind"] == "schema_vs_model_not_null_drift" }
              "schema_vs_model_drift_detected"
            else
              "discrepancy_detected"
            end
          else
            cross_layer_agreement ? "cross_layer_agreement_candidate" : "unapproved_discrepancy"
          end

        report = {
          "scenario" => @scenario,
          "status" => status,
          "outcome" => outcome,
          "verified" => verified,
          "runtime" => "activerecord_sqlite3",
          "ruby_version" => RUBY_VERSION,
          "active_record_version" => defined?(ActiveRecord) ? ActiveRecord::VERSION::STRING : nil,
          "sqlite3_version" => defined?(SQLite3) ? SQLite3::VERSION : nil,
          "field" => @field,
          "layers" => {
            "testRule" => test_rule,
            "modelRule" => model_rule,
            "schemaRule" => schema_rule
          },
          "testRule" => test_rule,
          "modelRule" => model_rule,
          "schemaRule" => schema_rule,
          "artifact_digest" => artifact_digest,
          "artifactDigest" => artifact_digest,
          "bundle_digest" => artifact_digest,
          "review_bundle" => review_bundle,
          "human_approval" => human_approval,
          "approval_present" => approval_present,
          "approval_matches_digest" => approval_matches,
          "normative_status" => normative_status,
          "normative_approved" => normative_approved,
          "cross_layer_agreement" => cross_layer_agreement,
          "discrepancy_detected" => !cross_layer_agreement,
          "discrepancies" => discrepancies,
          "witness" => witness,
          "observations" => result["observations"],
          "observation_mismatches" => result["observation_mismatches"],
          "nil_probe" => result["nil_probe"],
          "stale_approval" => normative_status == "staleApproval",
          "certificate" => certificate,
          "certificate_verified" => verified,
          "certificate_file" => certificate["file"],
          "fully_automated_normative_recovery" => "unknown",
          "unobserved_business_intent_oracle" => "unknown",
          "unknowns" => UNKNOWNS.dup
        }
        if prior_digest
          report["prior_artifact_digest"] = prior_digest
          report["initial_artifact_digest"] = prior_digest
          report["artifact_digest_changed"] = prior_digest != artifact_digest
          report["edited_after_approval"] = true
        end
        if initial
          report["prior_layers"] = {
            "testRule" => initial["testRule"],
            "modelRule" => initial["modelRule"],
            "schemaRule" => initial["schemaRule"]
          }
        end
        report
      end

      def lean_bool(value)
        value ? "true" : "false"
      end

      def lean_int(value)
        "(#{value} : Int)"
      end

      def lean_digest_nat(hex)
        hex.to_s[0, 16].to_i(16)
      end

      def base_lean
        @base_lean ||= File.read(
          File.expand_path("../../Rails/CapRuleRecovery.lean", __dir__), encoding: "UTF-8"
        )
      end

      def lean_certificate(result, normative_status, discrepancies, approval_present, approved_digest_hex)
        test_rule = result.fetch("testRule")
        model_rule = result.fetch("modelRule")
        schema_rule = result.fetch("schemaRule")
        current_nat = lean_digest_nat(result.fetch("artifact_digest"))
        approval =
          if approval_present
            "HumanApproval.approved (#{lean_digest_nat(approved_digest_hex)} : Nat)"
          else
            "HumanApproval.none"
          end

        lines = []
        lines << base_lean
        lines << ""
        lines << "open CapRuleRecovery"
        lines << ""
        lines << "def concreteArtifacts : ArtifactBundle :="
        lines << "  { testRule := { lo := #{lean_int(test_rule["lo"])}, hi := #{lean_int(test_rule["hi"])} },"
        lines << "    modelRule := { interval := { lo := #{lean_int(model_rule["lo"])}, hi := #{lean_int(model_rule["hi"])} }, allowNil := #{lean_bool(model_rule["allowNil"])} },"
        lines << "    schemaRule := { interval := { lo := #{lean_int(schema_rule["lo"])}, hi := #{lean_int(schema_rule["hi"])} }, notNull := #{lean_bool(schema_rule["notNull"])} } }"
        lines << ""
        lines << "def concreteState : RecoveryState :="
        lines << "  { artifacts := concreteArtifacts,"
        lines << "    currentDigest := (#{current_nat} : Nat),"
        lines << "    approval := #{approval} }"
        lines << ""
        lines << "theorem concrete_status :"
        lines << "    recoveryStatus concreteState = NormativeStatus.#{normative_status} := by decide"

        if normative_status == "discrepancyDetected"
          if (item = discrepancies.find { |d| d["kind"] == "test_vs_model_discrepancy" && d["witness"].is_a?(Integer) })
            w = item["witness"]
            lines << "theorem concrete_witness :"
            lines << "    RuleInterval.allows concreteArtifacts.testRule #{lean_int(w)} = true /\\"
            lines << "    RuleInterval.allows concreteArtifacts.modelRule.interval #{lean_int(w)} = false := by decide"
          end
          if (item = discrepancies.find { |d| d["kind"] == "schema_vs_model_interval_discrepancy" && d["witness"].is_a?(Integer) })
            w = item["witness"]
            lines << "theorem concrete_schema_witness :"
            lines << "    RuleInterval.allows concreteArtifacts.modelRule.interval #{lean_int(w)} = true /\\"
            lines << "    RuleInterval.allows concreteArtifacts.schemaRule.interval #{lean_int(w)} = false := by decide"
          end
          if discrepancies.any? { |d| d["kind"] == "schema_vs_model_not_null_drift" }
            lines << "theorem concrete_not_null_drift :"
            lines << "    concreteArtifacts.modelRule.allowNil = true /\\"
            lines << "    concreteArtifacts.schemaRule.notNull = true := by decide"
          end
          lines << "theorem concrete_agreement_false : concreteArtifacts.agree = false := by decide"
        elsif normative_status == "staleApproval"
          lines << "theorem concrete_stale :"
          lines << "    recoveryStatus concreteState = NormativeStatus.staleApproval /\\"
          lines << "    (recoveryStatus concreteState != NormativeStatus.humanApproved) := by decide"
        elsif %w[unapprovedHypothesis humanApproved].include?(normative_status)
          lines << "theorem concrete_candidate :"
          lines << "    recoveryCandidate concreteState = some concreteArtifacts.testRule := by decide"
        end
        lines.join("\n") + "\n"
      end

      def base_error_report
        {
          "scenario" => @scenario,
          "status" => "unknown",
          "normative_status" => "unknown",
          "normative_approved" => false,
          "certificate_verified" => false,
          "fully_automated_normative_recovery" => "unknown",
          "unobserved_business_intent_oracle" => "unknown",
          "unknowns" => UNKNOWNS.dup
        }
      end
    end

    class << self
      def run(spec, dir)
        Recovery.new(spec).run(dir)
      end

      def verify_certificate(dir, filename = "cap_rule_recovery.lean")
        path = File.join(dir, filename)
        unless File.file?(path)
          return { "file" => filename, "status" => "blocked", "reason" => "certificate_missing" }
        end

        text = File.binread(path)
        sha256 = Digest::SHA256.hexdigest(text)
        if text.force_encoding("UTF-8").match?(/\b(?:sorry|admit|axiom|native_decide)\b/)
          return {
            "file" => filename,
            "sha256" => sha256,
            "status" => "unknown",
            "diagnostic" => "forbidden proof token detected in certificate"
          }
        end
        GenAudit.verify(dir, filename, text)
      end

      def certificate_intact?(dir, report)
        certificate = report["certificate"]
        return false unless certificate.is_a?(Hash)

        filename = certificate["file"] || "cap_rule_recovery.lean"
        path = File.join(dir, filename)
        return false unless File.file?(path)
        return false unless Digest::SHA256.file(path).hexdigest == certificate["sha256"]

        verify_certificate(dir, filename)["status"] == "proved"
      end
    end
  end
end
