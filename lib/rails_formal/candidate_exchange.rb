# frozen_string_literal: true

require "digest"
require "json"
require_relative "policy_certificate"
require_relative "policy_expression"

module RailsFormal
  # AXON-04: swappable candidate generation with a fixed AXON-01 checker.
  #
  # Lightweight LLM, high-end LLM, and deterministic transformer adapters all
  # communicate through the same request/response schema.  The retry runner
  # never trusts the generator: it validates the response binding, calls the
  # unchanged `PolicyCertificate.check_document` checker, records failure
  # reasons/counterexamples, enforces attempt/time/cost limits, and rejects any
  # retry during which the input, specification, assumptions, observations, or
  # checker changes.  Recorded responses reproduce offline CI and are explicitly
  # distinguished from real model execution.
  module CandidateExchange
    PC = PolicyCertificate
    PE = PolicyExpression
    REPOSITORY_ROOT = File.expand_path("../..", __dir__)

    SCHEMA_VERSION = 1
    PLAN_KIND = "axon04_candidate_exchange_plan"
    REQUEST_KIND = "axon04_candidate_generation_request"
    RESPONSE_KIND = "axon04_candidate_generation_response"
    SESSION_KIND = "axon04_candidate_retry_session"
    SUITE_KIND = "axon04_candidate_exchange_suite_report"
    RECORDED_KIND = "axon04_recorded_responses"

    ISSUE_ID = 205
    TASK_ID = "AXON-04"
    FEATURE_ID = "AXON-04"
    CRITERIA = %w[AXON-04.C1 AXON-04.C2 AXON-04.C3 AXON-04.C4 AXON-04.G1].freeze

    PROVIDER_KINDS = %w[lightweight_llm high_end_llm deterministic_transformer].freeze
    EXECUTION_MODES = %w[recorded_offline local_deterministic live_model].freeze
    CONTEXT_COMPONENTS = %w[input specification assumptions observations checker].freeze
    LIMIT_KEYS = %w[max_attempts max_elapsed_ms max_cost_units].freeze
    CHECKER_THEOREM = "Rails.PolicyCertificate.check_sound"
    CHECKER_FILES = %w[
      lib/rails_formal/policy_certificate.rb
      Rails/PolicyCertificate.lean
      Rails/PolicyExpression.lean
      Rails/PolicyExpressionTyping.lean
      Rails/PolicyTranslation.lean
    ].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/

    DEFAULT_SPECIFICATION = {
      "id" => "neutral_bool_translation_certificate_spec",
      "version" => 1,
      "requirement" => "The candidate certificate must be accepted by the fixed PolicyCertificate checker for the exact input AST and Boolean type environment."
    }.freeze
    DEFAULT_ASSUMPTIONS = [
      "Only the Boolean variable/literal/not/short-circuit-and/short-circuit-or fragment is in scope.",
      "The candidate generator may be swapped, but the checker and its soundness theorem are fixed.",
      "Finite observations and generator metadata are never proof evidence."
    ].freeze
    DEFAULT_OBSERVATIONS = [
      { "id" => "certificate_check", "description" => "Fixed PolicyCertificate.check_document verdict on the exact candidate ASTs and type environment." },
      { "id" => "ruby_artifact", "description" => "Artifact binding is outside AXON-04; the AST-level checker verdict is the only acceptance evidence." }
    ].freeze

    class Error < StandardError
      attr_reader :reason

      def initialize(reason, detail)
        @reason = reason
        super(detail)
      end
    end

    # Offline adapter that replays recorded provider responses.  It never calls
    # a live model and verifies that the recorded response binds to the current
    # request input digest and attempt.
    class RecordedProvider
      attr_reader :provider_id, :provider_kind

      def initialize(scenario_id:, route:, responses_document:)
        @scenario_id = scenario_id
        @provider_id = route.fetch("provider_id")
        @provider_kind = route.fetch("provider_kind")
        if @provider_kind == "deterministic_transformer"
          raise Error.new("invalid_provider_route",
                          "recorded responses cannot impersonate the deterministic transformer")
        end

        entry = responses_document.dig("scenarios", scenario_id, @provider_id)
        unless entry.is_a?(Hash)
          raise Error.new("missing_recorded_responses",
                          "no recorded responses for scenario #{scenario_id.inspect} provider #{@provider_id.inspect}")
        end
        unless entry["provider_kind"] == @provider_kind
          raise Error.new("invalid_recorded_responses",
                          "recorded provider_kind mismatch for #{@provider_id.inspect}")
        end

        @execution = CandidateExchange.validate_execution!(
          entry["execution"], provider_kind: @provider_kind, require_recorded_offline: true
        )
        templates = entry["responses"]
        unless templates.is_a?(Array) && !templates.empty?
          raise Error.new("invalid_recorded_responses", "recorded responses must be a nonempty array")
        end

        @by_attempt = {}
        templates.each do |template|
          CandidateExchange.validate_response_template!(template)
          attempt = template.fetch("attempt")
          raise Error.new("invalid_recorded_responses", "duplicate recorded attempt #{attempt}") if @by_attempt.key?(attempt)

          @by_attempt[attempt] = template
        end
      end

      def generate(request)
        attempt = request["attempt"]
        template = @by_attempt[attempt]
        if template.nil?
          return CandidateExchange.failure_response(
            provider_id: @provider_id, provider_kind: @provider_kind, request: request,
            execution: @execution, reason: "recorded_response_missing",
            detail: "no recorded response for attempt #{attempt.inspect}"
          )
        end
        if template["input_binding_sha256"] != request["input_binding_sha256"]
          return CandidateExchange.failure_response(
            provider_id: @provider_id, provider_kind: @provider_kind, request: request,
            execution: @execution, reason: "recorded_input_mismatch",
            detail: "recorded response input digest does not bind to the current request"
          )
        end

        response = {
          "schema_version" => SCHEMA_VERSION,
          "kind" => RESPONSE_KIND,
          "provider_id" => @provider_id,
          "provider_kind" => @provider_kind,
          "request_id" => request["request_id"],
          "attempt" => attempt,
          "execution" => CandidateExchange.deep_copy(@execution),
          "status" => template.fetch("status"),
          "cost_units" => template.fetch("cost_units"),
          "elapsed_ms" => template.fetch("elapsed_ms")
        }
        if template.fetch("status") == "candidate"
          response["candidate"] = CandidateExchange.deep_copy(template.fetch("candidate"))
        else
          response["failure"] = CandidateExchange.deep_copy(template.fetch("failure"))
        end
        response
      end
    end

    # Deterministic local transformer candidate generator.  It only builds a
    # candidate certificate; acceptance is still decided by the fixed checker.
    class DeterministicTransformerProvider
      attr_reader :provider_id, :provider_kind

      def initialize(provider_id: "deterministic-policy-transformer")
        @provider_id = provider_id
        @provider_kind = "deterministic_transformer"
      end

      def execution_for_response
        {
          "mode" => "local_deterministic",
          "real_model_execution" => false,
          "provider_version" => "axon04-deterministic-policy-transformer-v1"
        }
      end

      def generate(request)
        started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
        fields = {}
        status = "candidate"
        begin
          candidate = PC.build(request.fetch("expression"), types: request.fetch("types"))
          fields["candidate"] = candidate
        rescue PE::UnsupportedSyntax => error
          status = "failure"
          fields["failure"] = { "reason" => "unsupported_syntax", "detail" => error.message }
        rescue PC::CheckError => error
          status = "failure"
          fields["failure"] = { "reason" => error.reason.to_s, "detail" => error.message }
        rescue StandardError => error
          status = "failure"
          fields["failure"] = { "reason" => "generator_error", "detail" => "#{error.class}: #{error.message}" }
        end
        elapsed = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - started) * 1000).ceil
        elapsed = 0 if elapsed.negative?
        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => RESPONSE_KIND,
          "provider_id" => @provider_id,
          "provider_kind" => @provider_kind,
          "request_id" => request["request_id"],
          "attempt" => request["attempt"],
          "execution" => execution_for_response,
          "status" => status,
          "cost_units" => 0,
          "elapsed_ms" => elapsed
        }.merge(fields)
      end
    end

    module_function

    def deep_copy(value)
      JSON.parse(JSON.generate(value))
    end

    def safe_digest(value)
      PC.digest_json(value)
    rescue StandardError
      nil
    end

    def load_json(path, label)
      raise Error.new("file_not_found", "#{label} file not found: #{path}") unless File.file?(path)

      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise Error.new("invalid_json", "invalid #{label} JSON: #{error.message}")
    end

    def load_plan(path)
      document = load_json(path, "AXON-04 plan")
      validate_plan!(document)
      document
    end

    def validate_plan!(plan)
      raise Error.new("invalid_plan", "plan must be an object") unless plan.is_a?(Hash)
      raise Error.new("invalid_plan", "plan kind must be #{PLAN_KIND}") unless plan["kind"] == PLAN_KIND
      raise Error.new("invalid_plan", "plan schema_version must be #{SCHEMA_VERSION}") unless plan["schema_version"] == SCHEMA_VERSION
      raise Error.new("invalid_plan", "plan issue_id must be #{ISSUE_ID}") unless plan["issue_id"] == ISSUE_ID
      raise Error.new("invalid_plan", "plan task_id must be #{TASK_ID}") unless plan["task_id"] == TASK_ID
      raise Error.new("invalid_plan", "plan feature_id must be #{FEATURE_ID}") unless plan["feature_id"] == FEATURE_ID
      unless plan["criteria"] == CRITERIA
        raise Error.new("invalid_plan", "plan criteria must be #{CRITERIA.join(', ')}")
      end
      %w[checker specification assumptions observations scenarios].each do |key|
        raise Error.new("invalid_plan", "plan is missing #{key}") unless plan.key?(key)
      end
      scenarios = plan["scenarios"]
      raise Error.new("invalid_plan", "plan scenarios must be a nonempty array") unless scenarios.is_a?(Array) && !scenarios.empty?

      ids = scenarios.map { |scenario| scenario["id"] }
      unless ids.all? { |id| id.is_a?(String) && !id.empty? } && ids.uniq == ids
        raise Error.new("invalid_plan", "scenario ids must be unique nonempty strings")
      end
      scenarios.each do |scenario|
        raise Error.new("invalid_plan", "scenario #{scenario['id']} must have input") unless scenario["input"].is_a?(Hash)
        validate_limits!(scenario["limits"])
        routes = scenario["routes"]
        unless routes.is_a?(Array) && !routes.empty?
          raise Error.new("invalid_plan", "scenario #{scenario['id']} must have nonempty routes")
        end
        route_ids = routes.map { |route| route["provider_id"] }
        unless route_ids.all? { |id| id.is_a?(String) && !id.empty? } && route_ids.uniq == route_ids
          raise Error.new("invalid_plan", "scenario #{scenario['id']} provider ids must be unique")
        end
        routes.each do |route|
          unless %w[recorded deterministic].include?(route["source"])
            raise Error.new("invalid_plan", "route #{route['provider_id']} source must be recorded or deterministic")
          end
          unless PROVIDER_KINDS.include?(route["provider_kind"])
            raise Error.new("invalid_plan", "route #{route['provider_id']} has unknown provider_kind")
          end
        end
      end
      validate_context!(plan_context(plan, scenarios.first), root: REPOSITORY_ROOT)
      true
    rescue Error => error
      raise error if error.reason == "checker_changed"

      raise
    end

    def load_recorded_document(path)
      document = load_json(path, "AXON-04 recorded responses")
      validate_recorded_document!(document)
      document
    end

    def validate_recorded_document!(document)
      raise Error.new("invalid_recorded_responses", "recorded responses must be an object") unless document.is_a?(Hash)
      unless document["kind"] == RECORDED_KIND && document["schema_version"] == SCHEMA_VERSION
        raise Error.new("invalid_recorded_responses", "recorded responses kind/schema_version mismatch")
      end
      unless document["real_model_execution"] == false && document["execution_mode"] == "recorded_offline"
        raise Error.new("invalid_recorded_reproduction",
                        "recorded responses must declare real_model_execution=false and execution_mode=recorded_offline")
      end
      scenarios = document["scenarios"]
      unless scenarios.is_a?(Hash) && !scenarios.empty?
        raise Error.new("invalid_recorded_responses", "recorded responses scenarios must be a nonempty object")
      end
      true
    end

    def validate_limits!(limits)
      raise Error.new("invalid_limits", "limits must be an object") unless limits.is_a?(Hash)
      keys = limits.keys
      unless keys.all? { |key| key.is_a?(String) } && keys.sort == LIMIT_KEYS.sort
        raise Error.new("invalid_limits", "limits keys must be exactly #{LIMIT_KEYS.join(', ')}")
      end
      LIMIT_KEYS.each do |key|
        value = limits[key]
        unless value.is_a?(Integer) && value.positive?
          raise Error.new("invalid_limits", "limits.#{key} must be a positive integer")
        end
      end
      deep_copy(limits)
    end

    def validate_execution!(execution, provider_kind:, require_recorded_offline: false)
      raise Error.new("invalid_execution", "execution metadata must be an object") unless execution.is_a?(Hash)
      allowed = %w[mode real_model_execution recording_id provider_version]
      keys = execution.keys
      unless keys.all? { |key| key.is_a?(String) } && (keys - allowed).empty?
        raise Error.new("invalid_execution", "execution metadata has unexpected fields")
      end
      mode = execution["mode"]
      real = execution["real_model_execution"]
      unless EXECUTION_MODES.include?(mode)
        raise Error.new("invalid_execution", "unknown execution mode #{mode.inspect}")
      end
      unless real == true || real == false
        raise Error.new("invalid_execution", "execution.real_model_execution must be Boolean")
      end
      if require_recorded_offline && mode != "recorded_offline"
        raise Error.new("invalid_execution", "recorded provider requires execution mode recorded_offline")
      end
      case mode
      when "recorded_offline"
        raise Error.new("invalid_execution", "recorded offline execution cannot claim real_model_execution=true") if real
        unless execution["recording_id"].is_a?(String) && !execution["recording_id"].empty?
          raise Error.new("invalid_execution", "recorded offline execution requires recording_id")
        end
      when "local_deterministic"
        raise Error.new("invalid_execution", "local deterministic execution must declare real_model_execution=false") if real
        raise Error.new("invalid_execution", "local deterministic execution is only valid for deterministic_transformer") if provider_kind != "deterministic_transformer"
      when "live_model"
        raise Error.new("invalid_execution", "live model execution must declare real_model_execution=true") unless real
        raise Error.new("invalid_execution", "live model execution cannot use deterministic_transformer") if provider_kind == "deterministic_transformer"
      end
      if provider_kind == "deterministic_transformer" && mode != "local_deterministic"
        raise Error.new("invalid_execution", "deterministic_transformer requires local_deterministic execution mode")
      end
      if %w[lightweight_llm high_end_llm].include?(provider_kind) && mode == "local_deterministic"
        raise Error.new("invalid_execution", "LLM routes cannot use local_deterministic execution mode")
      end
      if execution.key?("provider_version") &&
         !(execution["provider_version"].is_a?(String) && !execution["provider_version"].empty?)
        raise Error.new("invalid_execution", "provider_version must be a nonempty string")
      end
      deep_copy(execution)
    end

    def validate_failure!(failure, context:)
      raise Error.new("invalid_response_schema", "#{context} failure must be an object") unless failure.is_a?(Hash)
      keys = failure.keys
      allowed = %w[reason detail counterexample]
      unless keys.all? { |key| key.is_a?(String) } && (keys - allowed).empty?
        raise Error.new("invalid_response_schema", "#{context} failure has unexpected fields")
      end
      unless failure["reason"].is_a?(String) && !failure["reason"].empty?
        raise Error.new("invalid_response_schema", "#{context} failure.reason must be a nonempty string")
      end
      if failure.key?("detail") && !failure["detail"].is_a?(String)
        raise Error.new("invalid_response_schema", "#{context} failure.detail must be a string")
      end
      if failure.key?("counterexample") && !(failure["counterexample"].is_a?(Hash) || failure["counterexample"].is_a?(Array))
        raise Error.new("invalid_response_schema", "#{context} failure.counterexample must be an object or array")
      end
      failure
    end

    def validate_response_template!(template)
      raise Error.new("invalid_recorded_responses", "recorded response must be an object") unless template.is_a?(Hash)
      allowed = %w[attempt input_binding_sha256 status candidate failure cost_units elapsed_ms]
      required = %w[attempt input_binding_sha256 status cost_units elapsed_ms]
      keys = template.keys
      unless keys.all? { |key| key.is_a?(String) } && (keys - allowed).empty?
        raise Error.new("invalid_recorded_responses", "recorded response has unexpected fields")
      end
      missing = required - keys
      raise Error.new("invalid_recorded_responses", "recorded response is missing #{missing.join(', ')}") unless missing.empty?
      unless template["attempt"].is_a?(Integer) && template["attempt"].positive?
        raise Error.new("invalid_recorded_responses", "recorded response attempt must be positive integer")
      end
      unless template["input_binding_sha256"].is_a?(String) && template["input_binding_sha256"].match?(HASH_PATTERN)
        raise Error.new("invalid_recorded_responses", "recorded response input_binding_sha256 must be SHA-256")
      end
      unless %w[candidate failure].include?(template["status"])
        raise Error.new("invalid_recorded_responses", "recorded response status must be candidate or failure")
      end
      unless template["cost_units"].is_a?(Integer) && template["cost_units"] >= 0
        raise Error.new("invalid_recorded_responses", "recorded response cost_units must be nonnegative integer")
      end
      unless template["elapsed_ms"].is_a?(Integer) && template["elapsed_ms"] >= 0
        raise Error.new("invalid_recorded_responses", "recorded response elapsed_ms must be nonnegative integer")
      end
      if template["status"] == "candidate"
        unless template["candidate"].is_a?(Hash) && !template.key?("failure")
          raise Error.new("invalid_recorded_responses", "candidate response requires candidate object and no failure")
        end
      else
        validate_failure!(template["failure"], context: "recorded response")
        raise Error.new("invalid_recorded_responses", "failure response cannot include candidate") if template.key?("candidate")
      end
      true
    end

    def default_checker_descriptor(root: REPOSITORY_ROOT)
      files = CHECKER_FILES.to_h { |relative| [relative, Digest::SHA256.file(File.join(root, relative)).hexdigest] }
      {
        "id" => "RailsFormal::PolicyCertificate.check_document",
        "schema_version" => SCHEMA_VERSION,
        "theorem" => CHECKER_THEOREM,
        "files" => files
      }
    end

    def default_context(expression:, types:, specification: DEFAULT_SPECIFICATION,
                        assumptions: DEFAULT_ASSUMPTIONS, observations: DEFAULT_OBSERVATIONS,
                        checker: nil, root: REPOSITORY_ROOT)
      {
        "input" => { "expression" => expression, "types" => deep_copy(types) },
        "specification" => deep_copy(specification),
        "assumptions" => deep_copy(assumptions),
        "observations" => deep_copy(observations),
        "checker" => checker ? deep_copy(checker) : default_checker_descriptor(root: root)
      }
    end

    def plan_context(plan, scenario)
      {
        "input" => deep_copy(scenario.fetch("input")),
        "specification" => deep_copy(plan.fetch("specification")),
        "assumptions" => deep_copy(plan.fetch("assumptions")),
        "observations" => deep_copy(plan.fetch("observations")),
        "checker" => deep_copy(plan.fetch("checker"))
      }
    end

    def validate_checker_descriptor!(checker, root:)
      raise Error.new("invalid_context", "checker must be an object") unless checker.is_a?(Hash)
      allowed = %w[id schema_version theorem files]
      keys = checker.keys
      unless keys.all? { |key| key.is_a?(String) } && keys.sort == allowed.sort
        raise Error.new("invalid_context", "checker keys must be exactly #{allowed.join(', ')}")
      end
      unless checker["id"].is_a?(String) && !checker["id"].empty?
        raise Error.new("invalid_context", "checker.id must be a nonempty string")
      end
      unless checker["schema_version"] == SCHEMA_VERSION
        raise Error.new("invalid_context", "checker.schema_version must be #{SCHEMA_VERSION}")
      end
      unless checker["theorem"] == CHECKER_THEOREM
        raise Error.new("invalid_context", "checker.theorem must remain #{CHECKER_THEOREM}")
      end
      files = checker["files"]
      raise Error.new("invalid_context", "checker.files must be an object") unless files.is_a?(Hash)
      unless files.keys.all? { |key| key.is_a?(String) } && (CHECKER_FILES - files.keys).empty?
        raise Error.new("checker_changed", "checker.files must pin #{CHECKER_FILES.join(', ')}")
      end
      files.each do |relative, expected|
        unless expected.is_a?(String) && expected.match?(HASH_PATTERN)
          raise Error.new("invalid_context", "checker hash for #{relative} must be SHA-256")
        end
        if relative.start_with?("/") || relative.match?(/\A[A-Za-z]:[\\\/]/) || relative.split(/[\\\/]/).include?("..")
          raise Error.new("invalid_context", "checker file path must be repository-relative: #{relative}")
        end
        absolute = File.expand_path(relative, root)
        unless absolute.start_with?("#{root}/") || absolute == root
          raise Error.new("invalid_context", "checker file escapes repository: #{relative}")
        end
        raise Error.new("checker_changed", "checker file missing: #{relative}") unless File.file?(absolute)

        actual = Digest::SHA256.file(absolute).hexdigest
        if actual != expected
          raise Error.new("checker_changed", "checker file digest mismatch for #{relative}: expected #{expected}, actual #{actual}")
        end
      end
      true
    end

    def validate_context!(context, root: REPOSITORY_ROOT)
      raise Error.new("invalid_context", "context must be an object") unless context.is_a?(Hash)
      keys = context.keys
      unless keys.all? { |key| key.is_a?(String) } && keys.sort == CONTEXT_COMPONENTS.sort
        raise Error.new("invalid_context", "context keys must be exactly #{CONTEXT_COMPONENTS.join(', ')}")
      end
      input_bindings(context)
      specification = context["specification"]
      unless specification.is_a?(Hash) && specification["id"].is_a?(String) && !specification["id"].empty? &&
             specification["version"].is_a?(Integer) && specification["version"].positive?
        raise Error.new("invalid_context", "specification requires nonempty id and positive integer version")
      end
      assumptions = context["assumptions"]
      unless assumptions.is_a?(Array) && !assumptions.empty? &&
             assumptions.all? { |item| item.is_a?(String) && !item.empty? } && assumptions.uniq == assumptions
        raise Error.new("invalid_context", "assumptions must be a nonempty unique string array")
      end
      observations = context["observations"]
      unless observations.is_a?(Array) && !observations.empty? &&
             observations.all? { |item| item.is_a?(Hash) && item["id"].is_a?(String) && !item["id"].empty? }
        raise Error.new("invalid_context", "observations must be a nonempty array of objects with nonempty ids")
      end
      observation_ids = observations.map { |item| item["id"] }
      raise Error.new("invalid_context", "observation ids must be unique") unless observation_ids.uniq == observation_ids

      validate_checker_descriptor!(context["checker"], root: root)
      true
    end

    def input_bindings(context)
      input = context.dig("input")
      raise Error.new("invalid_context", "context.input must be an object") unless input.is_a?(Hash)
      unless input.keys.sort == %w[expression types]
        raise Error.new("invalid_context", "context.input keys must be expression and types")
      end
      unless input["expression"].is_a?(String) && !input["expression"].empty?
        raise Error.new("invalid_context", "context.input.expression must be a nonempty string")
      end
      begin
        node = PE.parse(input["expression"])
        input_ast = PC.input_ast_json(node)
      rescue PE::UnsupportedSyntax, PC::CheckError => error
        raise Error.new("invalid_context", "input expression is outside the checked fragment: #{error.message}")
      end
      begin
        entries = PC.normalize_types(input["types"])
      rescue PC::CheckError => error
        raise Error.new("invalid_context", "types are invalid: #{error.message}")
      end
      lookup = entries.to_h { |entry| [entry.fetch("name"), entry.fetch("type")] }
      missing = PE.variables(node).reject { |name| lookup[name] == "bool" }
      unless missing.empty?
        raise Error.new("invalid_context", "input variables missing Boolean type entries: #{missing.join(', ')}")
      end
      {
        "input_ast" => input_ast,
        "output_ast" => PC.target_ast_json(input_ast),
        "types" => entries,
        "variables" => lookup.keys.sort
      }
    rescue PE::UnsupportedSyntax => error
      raise Error.new("invalid_context", "input expression parse error: #{error.message}")
    end

    def context_component_digests(context)
      CONTEXT_COMPONENTS.to_h do |component|
        value = context.is_a?(Hash) && context.key?(component) ? context[component] : nil
        [component, PC.digest_json(value)]
      end
    end

    def detect_context_change(current, snapshot, pinned_digests, root:)
      if current.is_a?(Hash)
        current_digests = context_component_digests(current)
        changed = CONTEXT_COMPONENTS.select { |component| current_digests[component] != pinned_digests[component] }
        unless changed.empty?
          return {
            "reason" => "context_changed",
            "changed_components" => changed,
            "detail" => "context component(s) changed during retry: #{changed.join(', ')}"
          }
        end
      else
        return {
          "reason" => "context_changed",
          "changed_components" => CONTEXT_COMPONENTS.dup,
          "detail" => "context object changed during retry"
        }
      end
      begin
        validate_checker_descriptor!(snapshot.fetch("checker"), root: root)
      rescue Error => error
        return {
          "reason" => error.reason == "checker_changed" ? "checker_changed" : "context_changed",
          "changed_components" => ["checker"],
          "detail" => error.message
        }
      end
      nil
    end

    def build_request(snapshot, attempt:, request_id:)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REQUEST_KIND,
        "request_id" => request_id,
        "attempt" => attempt,
        "context_digest" => PC.digest_json(snapshot),
        "input_binding_sha256" => PC.digest_json(snapshot.fetch("input")),
        "expression" => snapshot.dig("input", "expression"),
        "types" => deep_copy(snapshot.dig("input", "types")),
        "specification" => deep_copy(snapshot.fetch("specification")),
        "assumptions" => deep_copy(snapshot.fetch("assumptions")),
        "observations" => deep_copy(snapshot.fetch("observations")),
        "checker" => deep_copy(snapshot.fetch("checker"))
      }
    end

    def failure_response(provider_id:, provider_kind:, request:, execution:, reason:, detail:,
                         cost_units: 0, elapsed_ms: 0)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => RESPONSE_KIND,
        "provider_id" => provider_id,
        "provider_kind" => provider_kind,
        "request_id" => request["request_id"],
        "attempt" => request["attempt"],
        "execution" => deep_copy(execution),
        "status" => "failure",
        "cost_units" => cost_units,
        "elapsed_ms" => elapsed_ms,
        "failure" => { "reason" => reason, "detail" => detail }
      }
    end

    def validate_response(response, request:, provider: nil)
      unless response.is_a?(Hash)
        return { ok: false, reason: "invalid_response_schema", detail: "response must be an object" }
      end
      keys = response.keys
      allowed = %w[schema_version kind provider_id provider_kind request_id attempt execution status cost_units elapsed_ms candidate failure]
      unless keys.all? { |key| key.is_a?(String) } && (keys - allowed).empty?
        return { ok: false, reason: "invalid_response_schema", detail: "response has unexpected fields or non-string keys" }
      end
      required = %w[schema_version kind provider_id provider_kind request_id attempt execution status cost_units elapsed_ms]
      missing = required - keys
      unless missing.empty?
        return { ok: false, reason: "invalid_response_schema", detail: "response is missing #{missing.join(', ')}" }
      end
      unless response["schema_version"] == SCHEMA_VERSION && response["kind"] == RESPONSE_KIND
        return { ok: false, reason: "invalid_response_schema", detail: "response kind/schema_version mismatch" }
      end
      unless response["provider_id"].is_a?(String) && !response["provider_id"].empty?
        return { ok: false, reason: "invalid_response_schema", detail: "response.provider_id must be a nonempty string" }
      end
      unless PROVIDER_KINDS.include?(response["provider_kind"])
        return { ok: false, reason: "invalid_response_schema", detail: "response.provider_kind is unknown" }
      end
      if provider && provider.respond_to?(:provider_id) && response["provider_id"] != provider.provider_id
        return { ok: false, reason: "response_binding_mismatch", detail: "response provider_id does not match provider" }
      end
      if provider && provider.respond_to?(:provider_kind) && response["provider_kind"] != provider.provider_kind
        return { ok: false, reason: "response_binding_mismatch", detail: "response provider_kind does not match provider" }
      end
      unless response["request_id"] == request["request_id"]
        return { ok: false, reason: "response_binding_mismatch", detail: "response request_id does not match request" }
      end
      unless response["attempt"] == request["attempt"]
        return { ok: false, reason: "response_binding_mismatch", detail: "response attempt does not match request" }
      end
      begin
        validate_execution!(response["execution"], provider_kind: response["provider_kind"])
      rescue Error => error
        return { ok: false, reason: error.reason, detail: error.message }
      end
      unless %w[candidate failure].include?(response["status"])
        return { ok: false, reason: "invalid_response_schema", detail: "response.status must be candidate or failure" }
      end
      unless response["cost_units"].is_a?(Integer) && response["cost_units"] >= 0
        return { ok: false, reason: "invalid_response_schema", detail: "response.cost_units must be nonnegative integer" }
      end
      unless response["elapsed_ms"].is_a?(Integer) && response["elapsed_ms"] >= 0
        return { ok: false, reason: "invalid_response_schema", detail: "response.elapsed_ms must be nonnegative integer" }
      end
      if response["status"] == "candidate"
        unless response["candidate"].is_a?(Hash) && !response.key?("failure")
          return { ok: false, reason: "invalid_response_schema", detail: "candidate response requires candidate object and no failure" }
        end
      else
        begin
          validate_failure!(response["failure"], context: "response")
        rescue Error => error
          return { ok: false, reason: error.reason, detail: error.message }
        end
        if response.key?("candidate")
          return { ok: false, reason: "invalid_response_schema", detail: "failure response cannot include candidate" }
        end
      end
      { ok: true, document: deep_copy(response) }
    rescue StandardError => error
      { ok: false, reason: "invalid_response_schema", detail: "#{error.class}: #{error.message}" }
    end

    def check_candidate(context, candidate)
      bindings = input_bindings(context)
      PC.check_document(candidate,
                        expected_input: bindings["input_ast"],
                        expected_output: bindings["output_ast"],
                        expected_types: bindings["types"])
    end

    def eval_input_ast(node, environment)
      case node.fetch("kind")
      when "var" then environment.fetch(node.fetch("name"))
      when "lit" then node.fetch("value")
      when "not" then !eval_input_ast(node.fetch("operand"), environment)
      when "and"
        eval_input_ast(node.fetch("left"), environment) && eval_input_ast(node.fetch("right"), environment)
      when "or"
        eval_input_ast(node.fetch("left"), environment) || eval_input_ast(node.fetch("right"), environment)
      else
        raise Error.new("unsupported_syntax", "cannot evaluate input node #{node['kind'].inspect}")
      end
    end

    def eval_output_ast(node, environment)
      case node.fetch("kind")
      when "var" then environment.fetch(node.fetch("name"))
      when "litBool" then node.fetch("value")
      when "not" then !eval_output_ast(node.fetch("operand"), environment)
      when "and"
        eval_output_ast(node.fetch("left"), environment) && eval_output_ast(node.fetch("right"), environment)
      when "or"
        eval_output_ast(node.fetch("left"), environment) || eval_output_ast(node.fetch("right"), environment)
      else
        raise Error.new("unsupported_syntax", "cannot evaluate output node #{node['kind'].inspect}")
      end
    end

    def semantic_counterexample(context, candidate)
      return nil unless candidate.is_a?(Hash)

      bindings = input_bindings(context)
      output_ast = begin
        PC.decode_output_ast!(candidate["output_ast"])
      rescue StandardError
        return nil
      end
      variables = bindings.fetch("types").map { |entry| entry.fetch("name") }
      return nil if variables.length > 8

      assignments = [{}]
      variables.each do |name|
        assignments = assignments.flat_map do |partial|
          [partial.merge(name => false), partial.merge(name => true)]
        end
      end
      assignments.each do |environment|
        input_value = eval_input_ast(bindings.fetch("input_ast"), environment)
        output_value = begin
          eval_output_ast(output_ast, environment)
        rescue StandardError
          return nil
        end
        next if input_value == output_value

        return {
          "assignment" => environment,
          "input_value" => input_value,
          "output_value" => output_value
        }
      end
      nil
    rescue Error, KeyError
      nil
    end

    def limit_stop_reason(limits, attempts_count, elapsed_ms, cost_units)
      return "max_attempts_reached" if attempts_count >= limits.fetch("max_attempts")
      return "max_elapsed_ms_reached" if elapsed_ms >= limits.fetch("max_elapsed_ms")
      return "max_cost_units_reached" if cost_units >= limits.fetch("max_cost_units")

      nil
    end

    def provider_identity(provider, response = nil)
      id = provider.respond_to?(:provider_id) ? provider.provider_id : nil
      kind = provider.respond_to?(:provider_kind) ? provider.provider_kind : nil
      if response.is_a?(Hash)
        id = response["provider_id"] if (id.nil? || id.to_s.empty?) && response["provider_id"].is_a?(String)
        kind = response["provider_kind"] if (kind.nil? || kind.to_s.empty?) && response["provider_kind"].is_a?(String)
      end
      [id.is_a?(String) && !id.empty? ? id : "unknown_provider",
       kind.is_a?(String) && !kind.empty? ? kind : "unknown_provider_kind"]
    end

    def session_generator_metrics(attempts, status, cost_units, elapsed_ms)
      accepted = attempts.count { |attempt| attempt["outcome"] == "accepted" }
      rejected = attempts.count { |attempt| attempt["outcome"] == "candidate_rejected" }
      failures = attempts.count { |attempt| attempt["outcome"] == "generator_failure" }
      total = attempts.length
      {
        "attempts" => total,
        "accepted_candidates" => accepted,
        "rejected_candidates" => rejected,
        "generator_failures" => failures,
        "candidate_acceptance_rate" => total.zero? ? 0.0 : accepted.to_f / total,
        "session_accepted" => status == "accepted",
        "total_cost_units" => cost_units,
        "total_elapsed_ms" => elapsed_ms
      }
    end

    def rejected_report(reason, detail, limits: nil, provider: nil, request_id: nil)
      id, kind = provider ? provider_identity(provider) : ["unknown_provider", "unknown_provider_kind"]
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => SESSION_KIND,
        "status" => "rejected",
        "reason" => reason,
        "detail" => detail,
        "provider" => { "id" => id, "kind" => kind },
        "request_id" => request_id,
        "limits" => limits,
        "context_snapshot" => nil,
        "accepted_candidate" => nil,
        "accepted_candidate_sha256" => nil,
        "accepted_check" => nil,
        "attempts" => [],
        "failures" => [],
        "usage" => { "attempts" => 0, "cost_units" => 0, "elapsed_ms" => 0, "wall_elapsed_ms" => 0 },
        "generator_metrics" => session_generator_metrics([], "rejected", 0, 0),
        "real_model_execution" => false,
        "offline_reproduction" => false,
        "execution_modes" => [],
        "guarantees" => {
          "acceptance_basis" => "fixed_policy_certificate_checker_only",
          "generator_trusted_for_acceptance" => false,
          "lean_theorem" => CHECKER_THEOREM,
          "real_ruby_runtime" => "not_proved"
        }
      }
    end

    # Run one retry session with a fixed context snapshot and one provider.
    def run(context:, provider:, limits:, request_id: "axon04-request", on_attempt: nil,
            root: REPOSITORY_ROOT)
      validated_limits = begin
        validate_limits!(limits)
      rescue Error => error
        return rejected_report(error.reason, error.message, limits: limits, provider: provider, request_id: request_id)
      end

      snapshot = deep_copy(context)
      begin
        validate_context!(snapshot, root: root)
      rescue Error => error
        return rejected_report(error.reason, error.message, limits: validated_limits, provider: provider, request_id: request_id)
      end

      pinned_digests = context_component_digests(snapshot)
      context_digest = PC.digest_json(snapshot)
      provider_id, provider_kind = provider_identity(provider)
      clock_start = Process.clock_gettime(Process::CLOCK_MONOTONIC)

      attempts = []
      failures = []
      spent_cost = 0
      spent_elapsed = 0
      accepted_candidate = nil
      accepted_check = nil
      status = nil
      reason = nil
      detail = nil
      changed_components = nil

      loop do
        change = detect_context_change(context, snapshot, pinned_digests, root: root)
        if change
          status = "rejected"
          reason = change.fetch("reason")
          detail = change.fetch("detail")
          changed_components = change.fetch("changed_components")
          break
        end

        stop_reason = limit_stop_reason(validated_limits, attempts.length, spent_elapsed, spent_cost)
        if stop_reason
          status = "rejected"
          reason = stop_reason
          detail = "retry stopped at limit #{stop_reason} after #{attempts.length} attempt(s)"
          break
        end

        attempt_no = attempts.length + 1
        request = build_request(snapshot, attempt: attempt_no, request_id: request_id)
        request_digest = PC.digest_json(request)
        response = nil
        provider_exception = nil
        begin
          response = provider.generate(request)
        rescue StandardError => error
          provider_exception = "#{error.class}: #{error.message}"
        end
        if on_attempt
          on_attempt.call(
            "attempt" => attempt_no, "request" => request, "response" => response, "context" => context
          )
        end
        if PC.digest_json(request) != request_digest
          status = "rejected"
          reason = "request_mutated"
          detail = "provider or callback mutated the request during retry"
          changed_components = ["request"]
          attempts << {
            "attempt" => attempt_no,
            "provider_id" => provider_id,
            "provider_kind" => provider_kind,
            "request_sha256" => request_digest,
            "outcome" => "request_mutated",
            "reason" => reason,
            "detail" => detail,
            "cost_units" => 0,
            "elapsed_ms" => 0
          }
          failures << { "attempt" => attempt_no, "outcome" => "request_mutated", "reason" => reason, "detail" => detail }
          break
        end

        if provider_exception
          attempt = {
            "attempt" => attempt_no,
            "provider_id" => provider_id,
            "provider_kind" => provider_kind,
            "request_sha256" => request_digest,
            "outcome" => "generator_failure",
            "reason" => "provider_exception",
            "detail" => provider_exception,
            "cost_units" => 0,
            "elapsed_ms" => 0
          }
          attempts << attempt
          failures << { "attempt" => attempt_no, "outcome" => "generator_failure",
                        "reason" => "provider_exception", "detail" => provider_exception }
          next
        end

        validation = validate_response(response, request: request, provider: provider)
        unless validation[:ok]
          invalid_reason = validation.fetch(:reason)
          invalid_detail = validation.fetch(:detail)
          attempt = {
            "attempt" => attempt_no,
            "provider_id" => provider_id,
            "provider_kind" => provider_kind,
            "request_sha256" => request_digest,
            "response_sha256" => safe_digest(response),
            "outcome" => "generator_failure",
            "reason" => invalid_reason,
            "detail" => invalid_detail,
            "cost_units" => 0,
            "elapsed_ms" => 0
          }
          attempts << attempt
          failures << { "attempt" => attempt_no, "outcome" => "generator_failure",
                        "reason" => invalid_reason, "detail" => invalid_detail }
          next
        end

        document = validation.fetch(:document)
        cost = document.fetch("cost_units")
        elapsed = document.fetch("elapsed_ms")
        spent_cost += cost
        spent_elapsed += elapsed
        response_id, response_kind = provider_identity(provider, document)
        response_digest = PC.digest_json(document)
        base_attempt = {
          "attempt" => attempt_no,
          "provider_id" => response_id,
          "provider_kind" => response_kind,
          "execution" => deep_copy(document.fetch("execution")),
          "request_sha256" => request_digest,
          "response_sha256" => response_digest,
          "cost_units" => cost,
          "elapsed_ms" => elapsed
        }

        if document.fetch("status") == "candidate"
          candidate = document.fetch("candidate")
          candidate_sha = PC.digest_json(candidate)
          change = detect_context_change(context, snapshot, pinned_digests, root: root)
          if change
            attempts << base_attempt.merge(
              "candidate_sha256" => candidate_sha,
              "outcome" => "context_changed",
              "reason" => change.fetch("reason"),
              "detail" => change.fetch("detail")
            )
            failures << {
              "attempt" => attempt_no, "outcome" => "context_changed",
              "reason" => change.fetch("reason"), "detail" => change.fetch("detail"),
              "candidate_sha256" => candidate_sha
            }
            status = "rejected"
            reason = change.fetch("reason")
            detail = change.fetch("detail")
            changed_components = change.fetch("changed_components")
            break
          end

          check = check_candidate(snapshot, deep_copy(candidate))
          if check.fetch("status") == "accepted"
            accepted_candidate = deep_copy(candidate)
            accepted_check = check
            attempts << base_attempt.merge(
              "candidate_sha256" => candidate_sha,
              "outcome" => "accepted",
              "reason" => "checker_accepted",
              "check" => check
            )
            status = "accepted"
            reason = "checker_accepted"
            break
          end

          counterexample = semantic_counterexample(snapshot, candidate)
          failure = {
            "attempt" => attempt_no,
            "outcome" => "candidate_rejected",
            "reason" => check.fetch("reason"),
            "detail" => check.fetch("detail"),
            "candidate_sha256" => candidate_sha
          }
          failure["counterexample"] = counterexample if counterexample
          failures << failure
          attempt = base_attempt.merge(
            "candidate_sha256" => candidate_sha,
            "outcome" => "candidate_rejected",
            "reason" => check.fetch("reason"),
            "detail" => check.fetch("detail")
          )
          attempt["counterexample"] = counterexample if counterexample
          attempts << attempt
        else
          failure_payload = document.fetch("failure")
          failure = {
            "attempt" => attempt_no,
            "outcome" => "generator_failure",
            "reason" => failure_payload.fetch("reason"),
            "detail" => failure_payload.fetch("detail", "")
          }
          failure["counterexample"] = failure_payload["counterexample"] if failure_payload.key?("counterexample")
          failures << failure
          attempt = base_attempt.merge(
            "outcome" => "generator_failure",
            "reason" => failure_payload.fetch("reason"),
            "detail" => failure_payload.fetch("detail", "")
          )
          attempt["counterexample"] = failure_payload["counterexample"] if failure_payload.key?("counterexample")
          attempts << attempt
        end
      end

      wall_elapsed = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - clock_start) * 1000).ceil
      wall_elapsed = 0 if wall_elapsed.negative?
      execution_modes = attempts.map { |attempt| attempt.dig("execution", "mode") }.compact.uniq.sort
      real_model_execution = attempts.any? { |attempt| attempt.dig("execution", "real_model_execution") == true }
      offline = !real_model_execution && attempts.all? do |attempt|
        mode = attempt.dig("execution", "mode")
        mode.nil? || %w[recorded_offline local_deterministic].include?(mode)
      end

      result = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => SESSION_KIND,
        "status" => status,
        "reason" => reason,
        "provider" => { "id" => provider_id, "kind" => provider_kind },
        "request_id" => request_id,
        "limits" => validated_limits,
        "context_snapshot" => {
          "context_digest" => context_digest,
          "component_digests" => pinned_digests
        },
        "accepted_candidate" => status == "accepted" ? accepted_candidate : nil,
        "accepted_candidate_sha256" => status == "accepted" ? PC.digest_json(accepted_candidate) : nil,
        "accepted_check" => status == "accepted" ? accepted_check : nil,
        "attempts" => attempts,
        "failures" => failures,
        "usage" => {
          "attempts" => attempts.length,
          "cost_units" => spent_cost,
          "elapsed_ms" => spent_elapsed,
          "wall_elapsed_ms" => wall_elapsed
        },
        "generator_metrics" => session_generator_metrics(attempts, status, spent_cost, spent_elapsed),
        "real_model_execution" => real_model_execution,
        "offline_reproduction" => offline,
        "execution_modes" => execution_modes,
        "guarantees" => {
          "acceptance_basis" => "fixed_policy_certificate_checker_only",
          "generator_trusted_for_acceptance" => false,
          "lean_theorem" => CHECKER_THEOREM,
          "real_ruby_runtime" => "not_proved"
        }
      }
      result["detail"] = detail if detail
      result["changed_components"] = changed_components if changed_components
      result
    end

    def provider_for_route(scenario_id:, route:, recorded_document:)
      if route.fetch("source") == "deterministic"
        unless route.fetch("provider_kind") == "deterministic_transformer"
          raise Error.new("invalid_provider_route", "deterministic source requires deterministic_transformer kind")
        end

        DeterministicTransformerProvider.new(provider_id: route.fetch("provider_id"))
      else
        RecordedProvider.new(scenario_id: scenario_id, route: route, responses_document: recorded_document)
      end
    end

    def replay_plan(plan:, recorded_document:, scenario_id:, provider_id: nil, root: REPOSITORY_ROOT)
      scenario = plan.fetch("scenarios").find { |item| item["id"] == scenario_id }
      raise Error.new("unknown_scenario", "scenario #{scenario_id.inspect} was not found in plan") unless scenario
      routes = scenario.fetch("routes")
      if provider_id
        routes = routes.select { |route| route["provider_id"] == provider_id }
        raise Error.new("unknown_provider", "provider #{provider_id.inspect} was not found in scenario #{scenario_id}") if routes.empty?
      end
      context = plan_context(plan, scenario)
      sessions = routes.map do |route|
        provider = provider_for_route(scenario_id: scenario_id, route: route, recorded_document: recorded_document)
        run(
          context: deep_copy(context),
          provider: provider,
          limits: deep_copy(scenario.fetch("limits")),
          request_id: "axon04-#{scenario_id}-#{route.fetch('provider_id')}",
          root: root
        )
      end
      if provider_id
        sessions.first
      else
        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => SUITE_KIND,
          "scenario" => scenario_id,
          "status" => sessions.all? { |session| session["status"] == "accepted" } ? "accepted" : "rejected",
          "offline_reproduction" => sessions.all? { |session| session["offline_reproduction"] == true },
          "real_model_execution" => sessions.any? { |session| session["real_model_execution"] == true },
          "sessions" => sessions,
          "provider_metrics" => provider_metrics(sessions)
        }
      end
    end

    def provider_metrics(sessions)
      grouped = sessions.group_by { |session| session.dig("provider", "id") }
      grouped.keys.sort.to_h do |provider_id|
        rows = grouped.fetch(provider_id)
        attempts = rows.sum { |row| row.dig("usage", "attempts").to_i }
        accepted_candidates = rows.sum { |row| row.dig("generator_metrics", "accepted_candidates").to_i }
        rejected_candidates = rows.sum { |row| row.dig("generator_metrics", "rejected_candidates").to_i }
        generator_failures = rows.sum { |row| row.dig("generator_metrics", "generator_failures").to_i }
        cost = rows.sum { |row| row.dig("usage", "cost_units").to_i }
        elapsed = rows.sum { |row| row.dig("usage", "elapsed_ms").to_i }
        accepted_sessions = rows.count { |row| row["status"] == "accepted" }
        rejected_sessions = rows.length - accepted_sessions
        [
          provider_id,
          {
            "provider_id" => provider_id,
            "provider_kinds" => rows.map { |row| row.dig("provider", "kind") }.uniq.sort,
            "sessions" => rows.length,
            "accepted_sessions" => accepted_sessions,
            "rejected_sessions" => rejected_sessions,
            "attempts" => attempts,
            "accepted_candidates" => accepted_candidates,
            "rejected_candidates" => rejected_candidates,
            "generator_failures" => generator_failures,
            "candidate_acceptance_rate" => attempts.zero? ? 0.0 : accepted_candidates.to_f / attempts,
            "session_acceptance_rate" => rows.empty? ? 0.0 : accepted_sessions.to_f / rows.length,
            "total_cost_units" => cost,
            "total_elapsed_ms" => elapsed,
            "average_cost_units_per_session" => rows.empty? ? 0.0 : cost.to_f / rows.length,
            "average_elapsed_ms_per_session" => rows.empty? ? 0.0 : elapsed.to_f / rows.length,
            "execution_modes" => rows.flat_map { |row| row["execution_modes"] || [] }.uniq.sort,
            "real_model_execution" => rows.any? { |row| row["real_model_execution"] == true }
          }
        ]
      end
    end
  end
end
