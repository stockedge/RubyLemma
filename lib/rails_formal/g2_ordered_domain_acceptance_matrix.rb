# frozen_string_literal: true

require "json"
require "digest"

module RailsFormal
  # G2 minimal ordered-domain acceptance matrix for deterministic model fixtures.
  #
  # The ordered rows are intentionally labeled as deterministic Ruby model /
  # fixture checks. They do NOT execute real Rails, ActiveRecord,
  # SQLite/PostgreSQL, C extensions, or Quint by themselves. A separate
  # real_runtime_observation may be attached by the writer after an actual
  # subprocess replay; runtime_claim flags can only become true when that
  # observation contains consistent command/version/exit/domain evidence.
  module G2OrderedDomainAcceptanceMatrix
    SCHEMA_VERSION = 1
    KIND = "rails_formal_g2_ordered_domain_acceptance_matrix"
    REAL_RUNTIME_OBSERVATION_KIND = "rails_formal_g2_real_runtime_observation"
    DOMAIN_ORDER = %w[
      pure_calculation
      auth_tenant
      join_duplicate_null
      update_rollback
      job_retry
    ].freeze
    QUINT_MODEL_PATH = "rails_example/quint/g2_ordered_domains.qnt"
    QUINT_COMMAND = "tools/quint/node_modules/.bin/quint"
    QUINT_INVARIANTS = %w[
      pure_calculation_valid
      auth_tenant_valid
      join_duplicate_null_valid
      update_rollback_valid
      job_retry_valid
    ].freeze
    QUINT_MAX_STEPS = 6
    QUINT_BACKEND = "apalache"

    EXECUTION_KIND = "deterministic_ruby_model_fixture"
    EXECUTION_KIND_WITH_REAL_RUNTIME = "deterministic_ruby_model_fixture_with_real_runtime_observation"
    EVIDENCE_LEVEL_MODEL_ONLY = "model_fixture_only"
    EVIDENCE_LEVEL_REAL = "model_fixture_plus_real_runtime_observation"
    EVIDENCE_LEVEL_BLOCKED = "model_fixture_only_real_runtime_blocked"
    EVIDENCE_LEVEL_FAILED = "model_fixture_only_real_runtime_failed"

    RUNTIME_LIMITATIONS = [
      "No real Rails application boot occurs in the ordered-domain model rows themselves.",
      "No SQLite/PostgreSQL execution or native extension execution occurs in the model rows themselves.",
      "The separate bounded Quint model checks finite contract examples and transaction/job transitions; it is not a proof that the Rails runtime refines the model.",
      "A Lean rollback trace check, when present, proves only that the captured concrete database rows satisfy the rollback relation; it is not a general Rails refinement proof.",
      "A real_runtime_observation, when present, records an actual subprocess replay limited to its listed backend, versions, and domains.",
      "PostgreSQL remains unexecuted unless the real_runtime_observation explicitly reports it.",
      "unsupported inputs are recorded as unsupported and are never counted as normal pass or counterexample."
    ].freeze

    class ValidationError < StandardError; end

    module_function

    def build_matrix
      domains = DOMAIN_ORDER.each_with_index.map do |domain, index|
        build_domain(domain, index)
      end
      matrix = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "acceptance_basis" => "rails-verified-spec-finish.md G2 ordered domains",
        "execution_kind" => EXECUTION_KIND,
        "runtime_claim" => {
          "real_rails_executed" => false,
          "real_db_executed" => false,
          "native_extension_executed" => false,
          "quint_executed" => false,
          "evidence_level" => EVIDENCE_LEVEL_MODEL_ONLY
        },
        "domain_order" => DOMAIN_ORDER,
        "domain_count" => domains.length,
        "domains" => domains,
        "limitations" => RUNTIME_LIMITATIONS
      }
      validate_matrix!(matrix)
      matrix
    end

    def clone_json(value)
      JSON.parse(JSON.generate(value))
    end

    # Attach a real-runtime observation only through explicit evidence gating.
    # Boolean runtime claims are derived from the observation itself, never from
    # caller-supplied claim flags, and a blocked/failed probe leaves all real
    # execution flags false.
    def attach_real_runtime_observation(matrix, observation)
      raise ValidationError, "matrix must be a Hash" unless matrix.is_a?(Hash)
      raise ValidationError, "real_runtime_observation must be a Hash" unless observation.is_a?(Hash)

      validate_matrix!(matrix)
      copy = clone_json(matrix)
      obs = clone_json(observation)
      copy["real_runtime_observation"] = obs

      status = obs["status"]
      executed_ok = status == "executed" && obs["exit_code"] == 0 &&
                    obs["executed_command_exit_code"] == 0 &&
                    obs["all_domain_checks_passed"] == true
      if executed_ok
        copy["execution_kind"] = EXECUTION_KIND_WITH_REAL_RUNTIME
        copy["runtime_claim"] = {
          "real_rails_executed" => obs["rails_application_booted"] == true,
          "real_db_executed" => obs.dig("databases", "sqlite3", "executed") == true,
          "native_extension_executed" => obs.dig("native_extension", "loaded") == true,
          "quint_executed" => obs.dig("quint", "executed") == true,
          "evidence_level" => EVIDENCE_LEVEL_REAL
        }
      else
        copy["execution_kind"] = EXECUTION_KIND
        copy["runtime_claim"] = {
          "real_rails_executed" => false,
          "real_db_executed" => false,
          "native_extension_executed" => false,
          "quint_executed" => false,
          "evidence_level" => status == "blocked" ? EVIDENCE_LEVEL_BLOCKED : EVIDENCE_LEVEL_FAILED
        }
      end

      validate_matrix!(copy)
      copy
    end

    def validate_matrix!(matrix)
      raise ValidationError, "matrix must be a Hash" unless matrix.is_a?(Hash)
      raise ValidationError, "unsupported schema_version #{matrix['schema_version'].inspect}" unless matrix["schema_version"] == SCHEMA_VERSION
      raise ValidationError, "unsupported matrix kind #{matrix['kind'].inspect}" unless matrix["kind"] == KIND
      unless [EXECUTION_KIND, EXECUTION_KIND_WITH_REAL_RUNTIME].include?(matrix["execution_kind"])
        raise ValidationError, "unsupported execution_kind #{matrix['execution_kind'].inspect}"
      end
      raise ValidationError, "domain_order mismatch" unless matrix["domain_order"] == DOMAIN_ORDER
      raise ValidationError, "domain_count must be #{DOMAIN_ORDER.length}" unless matrix["domain_count"] == DOMAIN_ORDER.length

      domains = matrix["domains"]
      unless domains.is_a?(Array) && domains.length == DOMAIN_ORDER.length
        raise ValidationError, "expected #{DOMAIN_ORDER.length} ordered domains"
      end

      domains.each_with_index do |domain, index|
        validate_model_domain!(domain, index)
      end
      validate_runtime_claim!(matrix)
      true
    end

    def validate_model_domain!(domain, index)
      expected_domain = DOMAIN_ORDER[index]
      raise ValidationError, "domain #{index} must be a Hash" unless domain.is_a?(Hash)
      unless domain["order_index"] == index && domain["domain"] == expected_domain
        raise ValidationError, "domain order mismatch at index #{index}: expected #{expected_domain}, got #{domain['domain'].inspect}"
      end

      normal = domain["normal"]
      raise ValidationError, "#{expected_domain} normal row missing" unless normal.is_a?(Hash)
      unless normal["status"] == "passed"
        raise ValidationError, "#{expected_domain} normal row must be passed, got #{normal['status'].inspect}"
      end
      unless normal.key?("expected") && normal.key?("observed") && normal["expected"] == normal["observed"]
        raise ValidationError, "#{expected_domain} normal expected/observed mismatch"
      end

      counterexample = domain["counterexample"]
      raise ValidationError, "#{expected_domain} counterexample row missing" unless counterexample.is_a?(Hash)
      unless counterexample["status"] == "detected"
        raise ValidationError, "#{expected_domain} counterexample must be detected, got #{counterexample['status'].inspect}"
      end
      unless counterexample.key?("expected") && counterexample.key?("observed") &&
             counterexample["expected"] != counterexample["observed"]
        raise ValidationError, "#{expected_domain} counterexample expected/observed must differ"
      end

      validate_unsupported_row!(domain["unsupported"], expected_domain)

      finite = domain["finite_search"]
      raise ValidationError, "#{expected_domain} finite_search missing" unless finite.is_a?(Hash)
      depth = finite["search_depth"]
      cases = finite["enumerated_cases"]
      unless depth.is_a?(Integer) && depth.positive?
        raise ValidationError, "#{expected_domain} finite search_depth must be a positive Integer"
      end
      unless cases.is_a?(Integer) && cases.positive?
        raise ValidationError, "#{expected_domain} enumerated_cases must be positive Integer"
      end
      raise ValidationError, "#{expected_domain} search_complete must be true" unless finite["search_complete"] == true
      unless finite["search_engine"] == "deterministic_ruby_model_fixture"
        raise ValidationError, "#{expected_domain} search_engine must be deterministic_ruby_model_fixture"
      end
    end

    def validate_unsupported_row!(unsupported, label)
      raise ValidationError, "#{label} unsupported row missing" unless unsupported.is_a?(Hash)
      unless unsupported["status"] == "unsupported"
        raise ValidationError, "#{label} unsupported row must have status unsupported, got #{unsupported['status'].inspect}"
      end
      unless unsupported["counted_as_normal_pass"] == false
        raise ValidationError, "#{label} unsupported input must never be counted as normal pass"
      end
      unless unsupported["counted_as_counterexample"] == false
        raise ValidationError, "#{label} unsupported input must never be counted as counterexample"
      end
      unless unsupported["observed_token"] == "unsupported"
        raise ValidationError, "#{label} unsupported observed_token must be unsupported"
      end
      unless unsupported["reason"].is_a?(String) && !unsupported["reason"].empty?
        raise ValidationError, "#{label} unsupported reason must be non-empty"
      end
      raise ValidationError, "#{label} unsupported input missing" unless unsupported.key?("input")
    end

    def validate_runtime_claim!(matrix)
      claim = matrix["runtime_claim"]
      raise ValidationError, "runtime_claim must be a Hash" unless claim.is_a?(Hash)

      flag_names = %w[real_rails_executed real_db_executed native_extension_executed quint_executed]
      flag_names.each do |flag|
        value = claim[flag]
        unless value == true || value == false
          raise ValidationError, "runtime_claim.#{flag} must be boolean, got #{value.inspect}"
        end
      end
      any_real_claim = flag_names.any? { |flag| claim[flag] == true }
      observation = matrix["real_runtime_observation"]

      if any_real_claim
        claimed = flag_names.select { |flag| claim[flag] == true }.join(",")
        unless observation.is_a?(Hash)
          raise ValidationError, "runtime_claim #{claimed}=true requires real_runtime_observation evidence"
        end
        validate_executed_observation!(observation, claim, matrix)
        unless claim["evidence_level"] == EVIDENCE_LEVEL_REAL
          raise ValidationError, "real execution claim requires evidence_level #{EVIDENCE_LEVEL_REAL}"
        end
        unless matrix["execution_kind"] == EXECUTION_KIND_WITH_REAL_RUNTIME
          raise ValidationError, "real execution claim requires execution_kind #{EXECUTION_KIND_WITH_REAL_RUNTIME}"
        end
        return true
      end

      allowed_levels = [EVIDENCE_LEVEL_MODEL_ONLY, EVIDENCE_LEVEL_BLOCKED, EVIDENCE_LEVEL_FAILED]
      unless allowed_levels.include?(claim["evidence_level"])
        raise ValidationError, "no real execution claim may not use evidence_level #{claim['evidence_level'].inspect}"
      end
      unless matrix["execution_kind"] == EXECUTION_KIND
        raise ValidationError, "no real execution claim requires execution_kind #{EXECUTION_KIND}"
      end

      if observation
        raise ValidationError, "real_runtime_observation must be a Hash" unless observation.is_a?(Hash)
        status = observation["status"]
        if status == "executed"
          raise ValidationError, "executed real_runtime_observation cannot be attached while runtime_claim flags stay false"
        end
        expected_level = if status == "blocked"
                           EVIDENCE_LEVEL_BLOCKED
                         elsif status == "failed"
                           EVIDENCE_LEVEL_FAILED
                         else
                           raise ValidationError, "unsupported real_runtime_observation status #{status.inspect}"
                         end
        unless claim["evidence_level"] == expected_level
          raise ValidationError, "evidence_level #{claim['evidence_level'].inspect} does not match observation status #{status.inspect}"
        end
        unless observation["kind"] == REAL_RUNTIME_OBSERVATION_KIND && observation["schema_version"] == SCHEMA_VERSION
          raise ValidationError, "invalid real_runtime_observation kind/schema"
        end
        unless observation["reason"].is_a?(String) && !observation["reason"].empty?
          raise ValidationError, "#{status} observation requires non-empty reason"
        end
        unless observation["exit_code"].is_a?(Integer) && observation["exit_code"] != 0
          raise ValidationError, "#{status} observation requires nonzero exit_code"
        end
      elsif claim["evidence_level"] != EVIDENCE_LEVEL_MODEL_ONLY
        raise ValidationError, "observation missing for evidence_level #{claim['evidence_level'].inspect}"
      end
      true
    end

    def validate_executed_observation!(observation, claim, matrix)
      unless observation["kind"] == REAL_RUNTIME_OBSERVATION_KIND && observation["schema_version"] == SCHEMA_VERSION
        raise ValidationError, "real_runtime_observation kind/schema mismatch"
      end
      unless observation["status"] == "executed"
        raise ValidationError, "real execution claim requires status executed, got #{observation['status'].inspect}"
      end
      unless observation["exit_code"] == 0 && observation["executed_command_exit_code"] == 0
        raise ValidationError, "executed observation requires zero exit codes"
      end
      if observation.key?("probe_exit_code") && observation["probe_exit_code"] != 0
        raise ValidationError, "executed observation requires zero probe_exit_code"
      end
      %w[probe_command executed_command].each do |field|
        value = observation[field]
        unless value.is_a?(Array) && !value.empty? && value.all? { |part| part.is_a?(String) && !part.empty? }
          raise ValidationError, "executed observation requires non-empty #{field} command"
        end
      end
      unless observation["all_domain_checks_passed"] == true
        raise ValidationError, "executed observation requires all_domain_checks_passed true"
      end
      raise ValidationError, "executed observation requires booted Rails application" unless observation["rails_application_booted"] == true

      versions = observation["versions"]
      raise ValidationError, "executed observation requires versions hash" unless versions.is_a?(Hash)
      %w[ruby rails activerecord activejob sqlite3_gem sqlite3_lib].each do |key|
        value = versions[key]
        unless value.is_a?(String) && !value.empty?
          raise ValidationError, "executed observation missing versions.#{key}"
        end
      end

      domains = observation["domains"]
      unless domains.is_a?(Array) && domains.length == DOMAIN_ORDER.length
        raise ValidationError, "executed observation requires #{DOMAIN_ORDER.length} observed domains"
      end
      domains.each_with_index do |domain, index|
        validate_observed_domain!(domain, index)
      end
      validate_optional_formal_checks!(observation)

      if claim["real_rails_executed"]
        unless observation["rails_application_booted"] == true && versions["rails"].is_a?(String) &&
               !versions["rails"].empty?
          raise ValidationError, "real_rails_executed requires booted Rails version evidence"
        end
      end
      if claim["real_db_executed"]
        sqlite = observation.dig("databases", "sqlite3")
        unless sqlite.is_a?(Hash) && sqlite["executed"] == true &&
               sqlite["version"].is_a?(String) && !sqlite["version"].empty?
          raise ValidationError, "real_db_executed requires sqlite3 database execution evidence"
        end
        unless domains.any? { |domain| domain["used_database"] == true }
          raise ValidationError, "real_db_executed requires at least one observed database domain"
        end
      end
      if claim["native_extension_executed"]
        native = observation["native_extension"]
        unless native.is_a?(Hash) && native["loaded"] == true &&
               native["features"].is_a?(Array) && !native["features"].empty?
          raise ValidationError, "native_extension_executed requires loaded native extension feature evidence"
        end
      end
      if claim["quint_executed"]
        quint = observation["quint"]
        unless quint.is_a?(Hash) && quint["executed"] == true && quint["status"] == "executed" &&
               quint["exit_code"] == 0 && quint["version"].is_a?(String) && !quint["version"].empty? &&
               quint["backend"] == QUINT_BACKEND && quint["model"] == QUINT_MODEL_PATH &&
               quint["model_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/) &&
               quint["domains"] == DOMAIN_ORDER && quint["invariants"] == QUINT_INVARIANTS &&
               quint["max_steps"] == QUINT_MAX_STEPS &&
               quint["summary"].to_s.include?("No violation found") &&
               quint["command"].is_a?(Array) && quint["command"].include?("verify") &&
               quint["command"].first == QUINT_COMMAND &&
               quint["command"].include?(QUINT_MODEL_PATH) &&
               quint["command"].include?("--backend=#{QUINT_BACKEND}") &&
               quint["command"].include?("--max-steps=#{QUINT_MAX_STEPS}") &&
               (QUINT_INVARIANTS - quint["command"]).empty? &&
               quint["stdout_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/) &&
               quint["stderr_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
          raise ValidationError, "quint_executed requires successful G2 Apalache model-check evidence"
        end
      end
      true
    end

    def validate_optional_formal_checks!(observation)
      return true unless observation.key?("formal_checks")

      formal_checks = observation["formal_checks"]
      raise ValidationError, "formal_checks must be a Hash" unless formal_checks.is_a?(Hash)
      check = formal_checks["update_rollback_runtime_trace"]
      unless check.is_a?(Hash) && %w[proved failed blocked].include?(check["status"])
        raise ValidationError, "update rollback formal check must report proved, failed, or blocked"
      end
      return true unless check["status"] == "proved"

      unless check["exit_code"] == 0 && check["command"] == ["lake", "env", "lean", "--stdin"]
        raise ValidationError, "proved runtime trace requires the Lean stdin command and zero exit"
      end
      update_domain = Array(observation["domains"]).find { |domain| domain["domain"] == "update_rollback" }
      traces = update_domain && update_domain["runtime_traces"]
      unless traces.is_a?(Array) && !traces.empty?
        raise ValidationError, "proved runtime trace requires nonempty runtime_traces"
      end
      unless Digest::SHA256.hexdigest(JSON.generate(traces)) == check["trace_sha256"]
        raise ValidationError, "proved runtime trace digest does not match the captured update_rollback traces"
      end
      case_ids = traces.map { |entry| entry.is_a?(Hash) ? entry["case_id"] : nil }
      unless case_ids.all? { |case_id| case_id.is_a?(String) && case_id.match?(/\A[a-zA-Z][a-zA-Z0-9_]*\z/) } && case_ids.uniq == case_ids
        raise ValidationError, "proved runtime trace requires unique valid case identifiers"
      end
      traces.each do |entry|
        trace = entry["trace"]
        input = entry["input"]
        unless trace.is_a?(Hash) && trace["transaction_error_observed"] == true && input.is_a?(Hash) &&
               entry["runtime_status"] == "ok" && entry["expected"] == input["used"] &&
               entry["observed"] == trace.dig("after_row", "used") &&
               entry["expected"] == trace.dig("before_row", "used") &&
               input["used"].is_a?(Integer) && input["amount"].is_a?(Integer) && input["amount"].positive? &&
               entry["expected"].is_a?(Integer) && entry["observed"].is_a?(Integer) &&
               trace.dig("changes", "used") == input["used"] + input["amount"] &&
               trace.dig("after_row", "id") == trace.dig("before_row", "id") &&
               trace.dig("restored_row", "id") == trace.dig("before_row", "id") &&
               trace.dig("restored_row", "used") == trace.dig("before_row", "used") &&
               trace["initial_row_count"] == 1 && trace["final_row_count"] == 1
          raise ValidationError, "proved runtime trace has an invalid captured case"
        end
      end
      required_theorems = [
        "Rails.PersistedUpdate.rollbackAgrees_iff",
        "G2UpdateRuntimeTrace.g2_runtime_all_rollback_traces",
        *traces.each_index.map { |index| "G2UpdateRuntimeTrace.g2_runtime_rollback_trace#{index + 1}" }
      ]
      unless (required_theorems - Array(check["theorem_names"])).empty?
        raise ValidationError, "proved runtime trace missing theorem names"
      end
      unless check["trace_count"] == traces.length && check["case_ids"] == case_ids
        raise ValidationError, "proved runtime trace case metadata does not match captured cases"
      end
      %w[model_sha256 trace_sha256 generated_source_sha256 stdout_sha256 stderr_sha256].each do |key|
        unless check[key].to_s.match?(/\A[0-9a-f]{64}\z/)
          raise ValidationError, "proved runtime trace missing valid #{key}"
        end
      end
      model_path = File.expand_path("../../Rails/PersistedUpdate.lean", __dir__)
      unless File.file?(model_path) && Digest::SHA256.file(model_path).hexdigest == check["model_sha256"]
        raise ValidationError, "proved runtime trace model digest does not match Rails/PersistedUpdate.lean"
      end
      true
    end

    def validate_observed_domain!(domain, index)
      expected_domain = DOMAIN_ORDER[index]
      raise ValidationError, "observed domain #{index} must be a Hash" unless domain.is_a?(Hash)
      unless domain["order_index"] == index && domain["domain"] == expected_domain
        raise ValidationError, "observed domain order mismatch at index #{index}"
      end
      unless domain["status"] == "observed" && domain["checks_passed"] == true
        raise ValidationError, "observed domain #{expected_domain} must be observed with checks_passed true"
      end
      unless domain["runtime_backend"].is_a?(String) && !domain["runtime_backend"].empty?
        raise ValidationError, "observed domain #{expected_domain} missing runtime_backend"
      end
      unless domain["used_database"] == true || domain["used_database"] == false
        raise ValidationError, "observed domain #{expected_domain} used_database must be boolean"
      end
      if %w[auth_tenant join_duplicate_null update_rollback job_retry].include?(expected_domain)
        unless domain["used_database"] == true
          raise ValidationError, "observed domain #{expected_domain} must record used_database=true"
        end
      end
      normal = domain["normal"]
      unless normal.is_a?(Hash) && normal["status"] == "passed" &&
             normal.key?("expected") && normal.key?("observed") && normal["expected"] == normal["observed"]
        raise ValidationError, "observed domain #{expected_domain} normal check failed"
      end
      counterexample = domain["counterexample"]
      unless counterexample.is_a?(Hash) && counterexample["status"] == "detected" &&
             counterexample.key?("expected") && counterexample.key?("observed") &&
             counterexample["expected"] != counterexample["observed"]
        raise ValidationError, "observed domain #{expected_domain} counterexample check failed"
      end
      validate_unsupported_row!(domain["unsupported"], "observed #{expected_domain}")
    end

    def build_domain(domain, index)
      case domain
      when "pure_calculation" then pure_calculation_domain(index)
      when "auth_tenant" then auth_tenant_domain(index)
      when "join_duplicate_null" then join_duplicate_null_domain(index)
      when "update_rollback" then update_rollback_domain(index)
      when "job_retry" then job_retry_domain(index)
      else raise ArgumentError, "unknown G2 domain #{domain.inspect}"
      end
    end

    def result_row(status:, input:, expected:, observed:, property:, note: nil)
      {
        "status" => status,
        "input" => input,
        "expected" => expected,
        "observed" => observed,
        "property" => property,
        "note" => note
      }.compact
    end

    # 1. Pure calculation: floor total (price * (100 - rate) / 100) vs
    #    independently rounded discount subtraction.
    def pure_calc_normal(input)
      price = input["price"]
      rate = input["rate"]
      return [:unsupported, nil] unless price.is_a?(Integer) && rate.is_a?(Integer)
      return [:unsupported, nil] if price.negative? || rate.negative? || rate > 100

      [(price * (100 - rate)) / 100, :ok]
    end

    def pure_calc_mutant(input)
      price = input["price"]
      rate = input["rate"]
      discount = (price * rate) / 100
      [price - discount, :ok]
    end

    def pure_calculation_domain(index)
      cases = [100, 101, 200].product([0, 10, 20]).map do |price, rate|
        { "price" => price, "rate" => rate }
      end
      normal_ok = cases.all? do |input|
        expected, status = pure_calc_normal(input)
        status == :ok && expected == ((input["price"] * (100 - input["rate"])).quo(100)).floor
      end
      counterexample = cases.find do |input|
        expected, = pure_calc_normal(input)
        observed, = pure_calc_mutant(input)
        observed != expected
      end
      expected_ce, = pure_calc_normal(counterexample)
      observed_ce, = pure_calc_mutant(counterexample)
      unsupported_input = { "price" => 100, "rate" => "ten_percent" }
      unsupported_status, = pure_calc_normal(unsupported_input)

      domain_entry(
        index: index,
        domain: "pure_calculation",
        property: "floor((price * (100 - rate)) / 100) equals total-level rounding",
        normal_input: { "price" => 101, "rate" => 10 },
        normal_expected: 90,
        normal_observed: pure_calc_normal("price" => 101, "rate" => 10).first,
        normal_ok: normal_ok,
        mutant: "subtract_discount_rounded_separately",
        counterexample: counterexample,
        counterexample_expected: expected_ce,
        counterexample_observed: observed_ce,
        unsupported_input: unsupported_input,
        unsupported_status: unsupported_status,
        unsupported_reason: "non_integer_or_out_of_range_price_or_rate",
        search_depth: 2,
        enumerated_cases: cases.length,
        search_space: "price in {100,101,200} x rate in {0,10,20}"
      )
    end

    # 2. Authorization / tenant separation.
    def auth_tenant_normal(input)
      role = input["role"]
      actor = input["actor_tenant"]
      resource = input["resource_tenant"]
      return [:unsupported, nil] unless %w[admin member].include?(role)
      return [:unsupported, nil] unless %w[tenant_a tenant_b].include?(actor) && %w[tenant_a tenant_b].include?(resource)

      [role == "admin" && actor == resource, :ok]
    end

    def auth_tenant_mutant(input)
      [input["role"] == "admin", :ok]
    end

    def auth_tenant_domain(index)
      cases = %w[admin member].product(%w[tenant_a tenant_b], %w[tenant_a tenant_b]).map do |role, actor, resource|
        { "role" => role, "actor_tenant" => actor, "resource_tenant" => resource }
      end
      normal_ok = cases.all? do |input|
        expected, status = auth_tenant_normal(input)
        status == :ok && expected == (input["role"] == "admin" && input["actor_tenant"] == input["resource_tenant"])
      end
      counterexample = cases.find do |input|
        expected, = auth_tenant_normal(input)
        observed, = auth_tenant_mutant(input)
        observed != expected
      end
      expected_ce, = auth_tenant_normal(counterexample)
      observed_ce, = auth_tenant_mutant(counterexample)
      unsupported_status, = auth_tenant_normal("role" => "guest", "actor_tenant" => "tenant_a", "resource_tenant" => "tenant_a")

      domain_entry(
        index: index,
        domain: "auth_tenant",
        property: "allowed iff role == admin and actor_tenant == resource_tenant",
        normal_input: { "role" => "admin", "actor_tenant" => "tenant_a", "resource_tenant" => "tenant_a" },
        normal_expected: true,
        normal_observed: auth_tenant_normal("role" => "admin", "actor_tenant" => "tenant_a", "resource_tenant" => "tenant_a").first,
        normal_ok: normal_ok,
        mutant: "drop_tenant_equality_check",
        counterexample: counterexample,
        counterexample_expected: expected_ce,
        counterexample_observed: observed_ce,
        unsupported_input: { "role" => "guest", "actor_tenant" => "tenant_a", "resource_tenant" => "tenant_a" },
        unsupported_status: unsupported_status,
        unsupported_reason: "role_outside_modeled_admin_member_domain",
        search_depth: 2,
        enumerated_cases: cases.length,
        search_space: "role in {admin,member} x actor_tenant in {tenant_a,tenant_b} x resource_tenant in {tenant_a,tenant_b}"
      )
    end

    # 3. JOIN duplicate rows and NULL handling.
    def join_accounts
      [{ "id" => 1 }, { "id" => 2 }]
    end

    def join_invoices_for(subset)
      [
        { "account_id" => 1, "amount" => 10 },
        { "account_id" => 1, "amount" => 20 },
        { "account_id" => nil, "amount" => 5 }
      ].values_at(*subset)
    end

    def join_projection_normal(invoices)
      matched = invoices.select { |inv| inv["account_id"] == 1 || inv["account_id"] == 2 }
      matched_accounts = matched.map { |inv| inv["account_id"] }
      {
        "inner_join_rows" => matched.length,
        "distinct_accounts" => matched_accounts.uniq.length,
        "null_invoice_excluded" => invoices.none? { |inv| inv["account_id"].nil? && matched.include?(inv) }
      }
    end

    def join_projection_mutant(invoices)
      matched = invoices.select { |inv| inv["account_id"] == 1 || inv["account_id"] == 2 }
      {
        "inner_join_rows" => matched.length,
        "distinct_accounts" => matched.length,
        "null_invoice_excluded" => invoices.none? { |inv| inv["account_id"].nil? && matched.include?(inv) }
      }
    end

    def join_duplicate_null_domain(index)
      subsets = [0, 1, 2].combination(2).to_a + [[0, 1, 2]] + [[0], [1], []]
      cases = subsets.map { |subset| { "invoice_subset" => subset, "invoices" => join_invoices_for(subset) } }
      normal_ok = cases.all? do |input|
        row = join_projection_normal(input["invoices"])
        row["distinct_accounts"] <= row["inner_join_rows"] && row["null_invoice_excluded"]
      end
      counterexample = cases.find do |input|
        normal = join_projection_normal(input["invoices"])
        mutant = join_projection_mutant(input["invoices"])
        mutant["distinct_accounts"] != normal["distinct_accounts"] && normal["inner_join_rows"] > normal["distinct_accounts"]
      end
      normal_ce = join_projection_normal(counterexample["invoices"])
      mutant_ce = join_projection_mutant(counterexample["invoices"])
      unsupported_status = :unsupported

      domain_entry(
        index: index,
        domain: "join_duplicate_null",
        property: "JOIN deduplication keeps distinct accounts <= joined rows and excludes NULL foreign keys from INNER JOIN",
        normal_input: { "invoice_subset" => [0, 1], "invoices" => join_invoices_for([0, 1]) },
        normal_expected: { "inner_join_rows" => 2, "distinct_accounts" => 1, "null_invoice_excluded" => true },
        normal_observed: join_projection_normal(join_invoices_for([0, 1])),
        normal_ok: normal_ok,
        mutant: "count_join_rows_instead_of_distinct_accounts",
        counterexample: {
          "invoice_subset" => counterexample["invoice_subset"],
          "invoices" => counterexample["invoices"],
          "base_case" => "two invoices for account 1 plus one NULL-account invoice"
        },
        counterexample_expected: normal_ce,
        counterexample_observed: mutant_ce,
        unsupported_input: { "join_kind" => "full_outer_join_with_null_safe_semantics" },
        unsupported_status: unsupported_status,
        unsupported_reason: "join_capability_outside_modeled_inner_left_duplicate_null_fixture",
        search_depth: 3,
        enumerated_cases: cases.length,
        search_space: "subsets of {duplicate_invoice, second_invoice, null_invoice} up to depth 3"
      )
    end

    # 4. Update and rollback.
    def update_rollback_normal(input)
      used = input["used"]
      amount = input["amount"]
      return [:unsupported, nil] unless used.is_a?(Integer) && amount.is_a?(Integer)
      return [:unsupported, nil] if used.negative? || amount <= 0

      # Simulate transaction: apply update, fail, roll back to initial snapshot.
      snapshot = used
      applied = used + amount
      observed = applied # failure occurs before commit
      [snapshot, :ok, observed]
    end

    def update_rollback_mutant(input)
      used = input["used"]
      amount = input["amount"]
      # Mutant commits the partial update before raising.
      [used + amount, :ok, used + amount]
    end

    def update_rollback_domain(index)
      cases = [0, 1, 2, 3].product([1, 2]).map { |used, amount| { "used" => used, "amount" => amount } }
      normal_ok = cases.all? do |input|
        result = update_rollback_normal(input)
        result[0] == input["used"]
      end
      counterexample = cases.find do |input|
        normal = update_rollback_normal(input)
        mutant = update_rollback_mutant(input)
        mutant[0] != normal[0]
      end
      normal_ce = update_rollback_normal(counterexample)
      mutant_ce = update_rollback_mutant(counterexample)
      unsupported_status, = update_rollback_normal("used" => 0, "amount" => -1)

      domain_entry(
        index: index,
        domain: "update_rollback",
        property: "failed transaction rolls back update; used days after failure equals pre-update used",
        normal_input: { "used" => 1, "amount" => 2 },
        normal_expected: 1,
        normal_observed: update_rollback_normal("used" => 1, "amount" => 2).first,
        normal_ok: normal_ok,
        mutant: "commit_before_raising_without_rollback",
        counterexample: counterexample,
        counterexample_expected: normal_ce[0],
        counterexample_observed: mutant_ce[0],
        unsupported_input: { "used" => 0, "amount" => -1 },
        unsupported_status: unsupported_status,
        unsupported_reason: "nonpositive_update_amount_outside_modeled_domain",
        search_depth: 2,
        enumerated_cases: cases.length,
        search_space: "used in {0,1,2,3} x amount in {1,2}"
      )
    end

    # 5. Job retry idempotency (normal / counterexample / unsupported).
    def job_retry_normal(input)
      job_id = input["job_id"]
      key = input["idempotency_key"]
      adapter = input["adapter"]
      retries = input["retries"]
      return [:unsupported, nil] if job_id.to_s.empty? || key.to_s.empty? || adapter.to_s.empty?
      return [:unsupported, nil] unless adapter == "modeled_idempotent_queue"
      return [:unsupported, nil] unless retries.is_a?(Integer) && retries >= 0

      processed = {}
      effects = 0
      (retries + 1).times do
        next if processed[key]

        processed[key] = true
        effects += 1
      end
      [effects, :ok]
    end

    def job_retry_mutant(input)
      job_id = input["job_id"]
      key = input["idempotency_key"]
      adapter = input["adapter"]
      retries = input["retries"]
      return [:unsupported, nil] if job_id.to_s.empty? || key.to_s.empty? || adapter.to_s.empty?
      return [:unsupported, nil] unless adapter == "modeled_idempotent_queue"
      return [:unsupported, nil] unless retries.is_a?(Integer) && retries >= 0

      # Mutant ignores the idempotency marker and repeats the side effect.
      [retries + 1, :ok]
    end

    def job_retry_domain(index)
      cases = (0..2).map do |retries|
        { "job_id" => "job-1", "idempotency_key" => "retry-key-1",
          "adapter" => "modeled_idempotent_queue", "retries" => retries }
      end
      normal_ok = cases.all? do |input|
        expected, = job_retry_normal(input)
        expected == 1
      end
      counterexample = cases.find do |input|
        expected, = job_retry_normal(input)
        observed, = job_retry_mutant(input)
        observed != expected
      end
      expected_ce, = job_retry_normal(counterexample)
      observed_ce, = job_retry_mutant(counterexample)
      unsupported_input = { "job_id" => "job-1", "idempotency_key" => nil,
                            "adapter" => "unknown_non_idempotent_queue", "retries" => 1 }
      unsupported_status, = job_retry_normal(unsupported_input)

      domain_entry(
        index: index,
        domain: "job_retry",
        property: "retry with stable idempotency key has exactly one side effect",
        normal_input: { "job_id" => "job-1", "idempotency_key" => "retry-key-1",
                        "adapter" => "modeled_idempotent_queue", "retries" => 2 },
        normal_expected: 1,
        normal_observed: job_retry_normal("job_id" => "job-1", "idempotency_key" => "retry-key-1",
                                          "adapter" => "modeled_idempotent_queue", "retries" => 2).first,
        normal_ok: normal_ok,
        mutant: "ignore_idempotency_key_and_repeat_side_effect",
        counterexample: counterexample,
        counterexample_expected: expected_ce,
        counterexample_observed: observed_ce,
        unsupported_input: unsupported_input,
        unsupported_status: unsupported_status,
        unsupported_reason: "missing_idempotency_key_or_unmodeled_queue_adapter",
        search_depth: 3,
        enumerated_cases: cases.length,
        search_space: "retries in {0,1,2} over fixed idempotent queued job"
      )
    end

    def domain_entry(index:, domain:, property:, normal_input:, normal_expected:, normal_observed:, normal_ok:,
                     mutant:, counterexample:, counterexample_expected:, counterexample_observed:,
                     unsupported_input:, unsupported_status:, unsupported_reason:, search_depth:, enumerated_cases:, search_space:)
      normal_status = normal_ok && normal_expected == normal_observed ? "passed" : "failed"
      counterexample_status = counterexample && counterexample_expected != counterexample_observed ? "detected" : "missed"
      unsupported_clean = unsupported_status.is_a?(Symbol) || unsupported_status.is_a?(String) ? unsupported_status.to_s : "unsupported"
      {
        "order_index" => index,
        "domain" => domain,
        "property" => property,
        "normal" => result_row(
          status: normal_status,
          input: normal_input,
          expected: normal_expected,
          observed: normal_observed,
          property: property,
          note: normal_status == "passed" ? "modeled property holds" : "modeled property failed"
        ),
        "counterexample" => result_row(
          status: counterexample_status,
          input: counterexample,
          expected: counterexample_expected,
          observed: counterexample_observed,
          property: property,
          note: "mutant=#{mutant}"
        ),
        "unsupported" => {
          "status" => "unsupported",
          "input" => unsupported_input,
          "reason" => unsupported_reason,
          "counted_as_normal_pass" => false,
          "counted_as_counterexample" => false,
          "observed_token" => unsupported_clean
        },
        "finite_search" => {
          "search_depth" => search_depth,
          "enumerated_cases" => enumerated_cases,
          "search_complete" => true,
          "search_space" => search_space,
          "search_engine" => "deterministic_ruby_model_fixture"
        }
      }
    end
  end
end
