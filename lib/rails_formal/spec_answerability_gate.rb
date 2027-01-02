# frozen_string_literal: true

require "digest"
require "json"
require "time"
require_relative "spec_candidate_generator"
require_relative "trusted_approval"
require_relative "approval_cli"

module RailsFormal
  # Work 6 (#198 W-RF01.4 / #200 W-RF03.3 / #208):
  # Mechanical Spec-Only Answerability Gate, Deterministic Decision Table & JSON
  # Renderer, Contract Composition, and Evidence Freshness Invalidation.
  #
  # Never stamps an entire file as "verified". Evaluates each typed query against:
  #   - Question kind: `business_norm`, `current_implementation`, `point_observation`, `pr_diff`
  #   - 8 answerability statuses:
  #       `answerable_from_spec`            ("仕様から回答可")
  #       `answerable_with_assumptions`     ("仮定付き")
  #       `observed_for_this_input_only`    ("この入力で観測")
  #       `underspecified`                  ("未規定")
  #       `contradictory`                   ("矛盾")
  #       `evidence_stale`                  ("証拠失効")
  #       `unsupported`                     ("未対応")
  #       `proof_search_unknown`            ("証明探索失敗(unknown)")
  #
  # Work 6 also provides:
  #   - A versioned unified specification schema carrying stable id, version,
  #     provenance, applicability, exceptions, typed inputs/outputs, DB changes,
  #     external side effects, underspecified regions, approval state, and proof
  #     and execution scope.
  #   - Deterministic rendering of human short text (ja/en), decision table,
  #     state transitions, and machine JSON from that same typed specification.
  #   - Parent/child contract graph verification (precondition implies child
  #     requirement, child guarantee implies parent conclusion, unlisted side
  #     effects rejected, unresolved dependencies preserved, child changes
  #     invalidate parents).
  module SpecAnswerabilityGate
    class InvalidSpec < ArgumentError; end

    SCHEMA_VERSION = 1
    KIND = "rails_formal_spec_answerability_decision"

    UNIFIED_SPEC_SCHEMA_VERSION = 1
    UNIFIED_SPEC_KIND = "rails_formal_unified_spec"
    UNIFIED_RENDER_SCHEMA_VERSION = 1
    UNIFIED_RENDER_KIND = "rails_formal_unified_spec_render"

    CONTRACT_GRAPH_SCHEMA_VERSION = 2
    CONTRACT_GRAPH_KIND = "rails_formal_contract_graph"
    CONTRACT_GRAPH_REPORT_KIND = "rails_formal_contract_graph_report"

    STATUS_LABELS_JA = {
      "answerable_from_spec" => "仕様から回答可",
      "answerable_with_assumptions" => "仮定付き",
      "observed_for_this_input_only" => "この入力で観測",
      "underspecified" => "未規定",
      "contradictory" => "矛盾",
      "evidence_stale" => "証拠失効",
      "evidence_freshness_unknown" => "証拠の現行性未確認",
      "unsupported" => "未対応",
      "proof_search_unknown" => "証明探索失敗(unknown)"
    }.freeze

    PROOF_SEARCH_UNKNOWN_LABEL = STATUS_LABELS_JA.fetch("proof_search_unknown")
    ANSWERABLE_STATUSES = %w[answerable_from_spec answerable_with_assumptions].freeze

    FRESHNESS_ARTIFACT_KEYS = %w[
      source_sha256
      gemfile_lock_sha256
      schema_sha256
      test_sha256
      spec_sha256
      translator_sha256
      renderer_sha256
    ].freeze

    APPROVAL_STATUSES = %w[unapproved pending approved rejected revoked invalidated].freeze
    PROOF_STATUSES = %w[
      proved partial unproved not_run unknown proof_search_unknown timeout unsupported error
    ].freeze
    EXECUTION_STATUSES = %w[executed observed passed failed not_run unknown unsupported].freeze
    UNACCEPTABLE_PROOF_STATUSES_FOR_APPROVAL = %w[
      unknown proof_search_unknown timeout unsupported error not_run
    ].freeze
    PROOF_SEARCH_NON_UNKNOWN_VALUES = %w[
      proved proved_in_kernel sat satisfied success decided ok
      refuted disproved unsat false true
    ].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/

    module_function

    # Stable semantic digest used to bind a human approval to the exact
    # candidate set. Runtime callables are deliberately excluded; all other
    # candidate data remains part of the signed subject.
    def candidate_set_digest(candidates)
      rows = Array(candidates).map do |candidate|
        raise InvalidSpec, "candidate must be an object" unless candidate.is_a?(Hash)

        candidate.each_with_object({}) do |(key, value), semantic|
          next if %w[eval evaluator].include?(key.to_s)
          raise InvalidSpec, "candidate has colliding normalized keys" if semantic.key?(key.to_s)

          semantic[key.to_s] = canonical_digest_value(value)
        end.sort.to_h
      end
      Digest::SHA256.hexdigest(JSON.generate(rows))
    end

    def canonical_digest_value(value)
      case value
      when Hash
        value.each_with_object({}) do |(key, child), result|
          raise InvalidSpec, "candidate has colliding normalized keys" if result.key?(key.to_s)

          result[key.to_s] = canonical_digest_value(child)
        end.sort.to_h
      when Array
        value.map { |child| canonical_digest_value(child) }
      when String, Integer, Float, TrueClass, FalseClass, NilClass
        value
      else
        raise InvalidSpec, "candidate contains non-serializable semantic data: #{value.class}"
      end
    end
    private_class_method :canonical_digest_value

    def verified_normative_approval(sb, candidates, target:, reviewer_keys:, trusted_reviewers:, revoked_approval_ids:, now:)
      entry = sb["normative_spec"]
      approval = sb["normative_approval"]
      return { "valid" => false, "reason" => "signed_normative_approval_missing" } unless entry.is_a?(Hash) && approval.is_a?(Hash)
      return { "valid" => false, "reason" => "normative_spec_identity_missing" } unless
        entry["id"].is_a?(String) && !entry["id"].strip.empty? &&
        entry["version"].is_a?(String) && !entry["version"].strip.empty?
      return { "valid" => false, "reason" => "normative_spec_target_mismatch" } unless entry["target"].to_s == target.to_s

      formal = entry["formal"]
      natural = entry["natural_language"]
      natural_text = natural.is_a?(Hash) ? natural["text"] : natural
      return { "valid" => false, "reason" => "normative_spec_content_missing" } unless formal.is_a?(Hash) && natural_text.is_a?(String) && !natural_text.strip.empty?

      expected = {
        "requirement_id" => entry["id"],
        "requirement_version" => entry["version"],
        "formal_sha256" => Digest::SHA256.hexdigest(JSON.generate(formal)),
        "natural_language_sha256" => Digest::SHA256.hexdigest(natural_text),
        "candidate_set_sha256" => candidate_set_digest(candidates)
      }
      verified = TrustedApproval.verify(
        approval, reviewer_keys: reviewer_keys, trusted_reviewers: trusted_reviewers, now: now,
        revoked_ids: revoked_approval_ids, expected: expected,
        required_authority: "normative_requirement_approval", subject_scope: entry["id"]
      )
      { "valid" => true, "approval_id" => verified["approval_id"], "reviewer" => verified["reviewer"],
        "candidate_set_sha256" => expected["candidate_set_sha256"] }
    rescue StandardError => error
      { "valid" => false, "reason" => "normative_approval_invalid", "error_class" => error.class.name }
    end
    private_class_method :verified_normative_approval

    def verified_cli_general_rule_approval(context, candidates, target:, now:)
      return unless context.is_a?(Hash)

      state = context["state"]
      domain = context["domain"]
      public_key = context["public_key"]
      invalid = ->(reason) { { "valid" => false, "reason" => reason } }
      return invalid.call("cli_approval_context_incomplete") unless state.is_a?(Hash) && domain.is_a?(String) && public_key
      return invalid.call("candidate_artifact_not_generated") unless state.dig("stages", "generalize", "status") == "candidates_generated"

      narrowing = state["narrowing"]
      return invalid.call("general_rule_approval_missing") unless narrowing.is_a?(Hash) && narrowing["approval_verified"] == true &&
                    narrowing.dig("approval_verification", "verified") == true && narrowing["general_rule_normatively_approved"] == true
      record = context["record"]
      stored_record = narrowing["signed_approval_record"] || narrowing["approval_record"]
      return invalid.call("signed_approval_record_mismatch") unless record.is_a?(Hash) && record == stored_record

      original_ids = Array(narrowing["prior_surviving_candidate_ids"]).map(&:to_s).sort
      active_ids = Array(state["active_candidate_ids"]).map(&:to_s).sort
      return invalid.call("approved_candidate_ids_mismatch") unless original_ids.any? && active_ids.length == 1 &&
                    active_ids == Array(narrowing["surviving_candidate_ids"]).map(&:to_s).sort

      artifact = state.dig("stages", "generalize", "artifact")
      stage = state.dig("stages", "generalize")
      return invalid.call("candidate_artifact_digest_stale") unless artifact.is_a?(Hash) &&
                    stage["artifact_sha256"] == Digest::SHA256.hexdigest(JSON.generate(artifact))

      artifact_rows = Array(artifact["candidates"]).select do |candidate|
        candidate.is_a?(Hash) && original_ids.include?((candidate["candidate_id"] || candidate["id"]).to_s)
      end.sort_by { |candidate| (candidate["candidate_id"] || candidate["id"]).to_s }
      return invalid.call("candidate_artifact_set_incomplete") unless artifact_rows.length == original_ids.length

      pre_narrowing_state = state.merge("active_candidate_ids" => original_ids)
      binding = ApprovalCli.approval_binding_for_record(
        domain: domain, state: pre_narrowing_state, record: record
      )
      return invalid.call("signed_candidate_set_digest_mismatch") unless binding["candidate_set_sha256"] == Digest::SHA256.hexdigest(JSON.generate(
        ApprovalCli.canonicalize(artifact_rows)
      ))

      verified = ApprovalCli.verify_record(
        record, public_key: public_key, expected_binding: binding,
        required_authority: ApprovalCli::REQUIRED_AUTHORITY, subject_scope: domain
      )
      return invalid.call("approval_is_not_general_rule_approval") unless verified["decision_kind"] == "general_rule_approval" &&
                    verified["approved_rule_id"].to_s == active_ids.first

      active_artifact_row = artifact_rows.find do |candidate|
        (candidate["candidate_id"] || candidate["id"]).to_s == active_ids.first
      end
      query_candidate = candidates.one? && candidates.first.is_a?(Hash) ? candidates.first : nil
      return invalid.call("approved_candidate_semantics_mismatch") unless active_artifact_row && query_candidate &&
                    %w[id candidate_id postcondition_expr formula rounding_stage].all? do |field|
                      artifact_value = field == "id" ? (active_artifact_row["id"] || active_artifact_row["candidate_id"]) : active_artifact_row[field]
                      query_value = field == "id" ? (query_candidate["id"] || query_candidate["candidate_id"]) : query_candidate[field]
                      artifact_value == query_value
                    end
      return invalid.call("approval_target_mismatch") unless target == "discounted_price" && domain == "discount"

      { "valid" => true, "approval_id" => verified["approval_id"], "reviewer" => verified["approver"],
        "candidate_set_sha256" => binding["candidate_set_sha256"], "approval_kind" => "ed25519_general_rule" }
    rescue StandardError => error
      { "valid" => false, "reason" => "cli_approval_verification_failed", "error_class" => error.class.name }
    end
    private_class_method :verified_cli_general_rule_approval

    # -------------------------------------------------------------------------
    # Freshness and proof-search status helpers
    # -------------------------------------------------------------------------

    def check_freshness(recorded_digests:, current_digests:)
      unless recorded_digests.is_a?(Hash) && current_digests.is_a?(Hash)
        invalid = []
        invalid << "recorded_digests" unless recorded_digests.is_a?(Hash)
        invalid << "current_digests" unless current_digests.is_a?(Hash)
        return { "fresh" => false, "stale_artifacts" => invalid, "invalid_artifacts" => invalid }
      end

      rec = recorded_digests.transform_keys(&:to_s)
      cur = current_digests.transform_keys(&:to_s)
      stale_keys = []
      invalid_keys = ((rec.keys + cur.keys).uniq - FRESHNESS_ARTIFACT_KEYS).map { |key| "unsupported_digest_key:#{key}" }
      [recorded_digests, current_digests].each_with_index do |digests, index|
        keys = digests.keys.map(&:to_s)
        if keys.uniq.length != keys.length
          invalid_keys << (index.zero? ? "duplicate_recorded_digest_key" : "duplicate_current_digest_key")
        end
      end

      FRESHNESS_ARTIFACT_KEYS.each do |k|
        next unless rec.key?(k) || cur.key?(k)
        unless [rec[k], cur[k]].compact.all? { |digest| digest.is_a?(String) && HASH_PATTERN.match?(digest) }
          invalid_keys << k
        end
        stale_keys << k if rec[k] != cur[k]
      end

      stale = (stale_keys + invalid_keys).uniq
      { "fresh" => stale.empty?, "stale_artifacts" => stale, "invalid_artifacts" => invalid_keys.uniq }
    end

    # True only for explicitly non-unknown proof-search outcomes. A nil value
    # means "not requested / no proof-search result supplied"; any unrecognized
    # or failure status fails closed as unknown.
    def unknown_proof_search_status?(value)
      case value
      when nil
        false
      when true, false
        false
      when Symbol
        unknown_proof_search_status?(value.to_s)
      when Hash
        status = value["status"] || value[:status]
        return false if status.nil?

        unknown_proof_search_status?(status)
      when String
        normalized = value.strip.downcase
        return false if normalized.empty?
        return false if PROOF_SEARCH_NON_UNKNOWN_VALUES.include?(normalized)

        true
      else
        true
      end
    end

    # `nil` means no proof-search state only when the field is absent. Once a
    # producer explicitly serializes a status field, null or an empty status is
    # malformed evidence and must fail closed.
    def declared_unknown_proof_search_status?(value)
      return true if value.nil?
      if value.is_a?(Hash)
        status = value.key?("status") ? value["status"] : value[:status]
        return declared_unknown_proof_search_status?(status)
      elsif value.is_a?(String) && value.strip.empty?
        return true
      end

      unknown_proof_search_status?(value)
    end

    def refuted_proof_search_status?(value)
      case value
      when false
        true
      when Symbol
        refuted_proof_search_status?(value.to_s)
      when Hash
        status = value.key?("status") ? value["status"] : value[:status]
        refuted_proof_search_status?(status)
      when String
        %w[false refuted disproved unsat].include?(value.strip.downcase)
      else
        false
      end
    end

    def proof_search_status_values(record, keys)
      keys.filter_map { |key| [key, record[key]] if record.key?(key) }.map(&:last)
    end

    def contradictory_proof_search_statuses?(values)
      words = values.map do |value|
        if value.is_a?(Hash)
          value = value.key?("status") ? value["status"] : value[:status]
        end
        value == true ? "true" : value == false ? "false" : value.to_s.strip.downcase
      end
      positive = %w[true proved proved_in_kernel sat satisfied success decided ok]
      negative = %w[false refuted disproved unsat]
      words.any? { |word| positive.include?(word) } && words.any? { |word| negative.include?(word) }
    end

    def answerable_response?(response)
      return false unless response.is_a?(Hash)

      ANSWERABLE_STATUSES.include?(response["status"].to_s) && response.key?("answer")
    end

    # Bind candidate witnesses and Lean equivalence evidence to the exact
    # candidate constraints and runtime evaluators before exposing a conclusion.
    def candidate_ambiguity_integrity(ambiguity, candidates, input: nil, observed_outputs: nil)
      return { "valid" => true } unless ambiguity.is_a?(Hash)

      case ambiguity["status"]
      when "ambiguous"
        witness = ambiguity["witness_input"]
        valid_scalar = ->(value) { value.is_a?(Integer) || value.is_a?(String) || value == true || value == false }
        valid_witness = valid_scalar.call(witness) ||
                        (witness.is_a?(Array) && witness.all?(&valid_scalar))
        return { "valid" => false, "reason" => "missing_typed_witness" } unless valid_witness

        actual = candidates.to_h do |candidate|
          id = (candidate["id"] || candidate["candidate_id"]).to_s
          [id, candidate.fetch("eval").call(witness)]
        end
        recorded = ambiguity["candidate_outputs"]
        valid = recorded.is_a?(Hash) && recorded.transform_keys(&:to_s) == actual && actual.values.uniq.length > 1
        { "valid" => valid, "reason" => (valid ? nil : "witness_does_not_match_candidates"), "actual_outputs" => actual }
      when "single_candidate"
        { "valid" => candidates.length == 1, "reason" => "candidate_count_mismatch" }
      when "no_critical_point_disagreement"
        proof = ambiguity["lean_verification"]
        if ambiguity["decision_method"] == "typed_tree_equivalence"
          ids = candidates.map { |candidate| (candidate["id"] || candidate["candidate_id"]).to_s }
          trees = ambiguity["candidate_trees"]
          recorded_ids = ambiguity["candidate_ids"]
          types = ambiguity["argument_types"]
          return { "valid" => false, "reason" => "typed_candidate_binding_missing" } unless
            trees.is_a?(Array) && trees.length == candidates.length && ids.uniq.length == ids.length &&
            recorded_ids == ids && trees.map { |row| row["candidate_id"] } == ids &&
            trees.all? { |row| row.is_a?(Hash) && row["tree"].is_a?(Hash) } &&
            types.is_a?(Array) && !types.empty? && types.all? { |type| %w[boolean integer string].include?(type) } &&
            proof.is_a?(Hash)

          begin
            source, theorem_names = RailsFormal::PredicateRules.equivalence_lean_source(trees, types)
            expected = RailsFormal::PredicateRules.ambiguity(trees, types)
          rescue KeyError, TypeError, NoMethodError, ArgumentError
            return { "valid" => false, "reason" => "typed_candidate_binding_malformed" }
          end
          valid = expected["status"] == "no_critical_point_disagreement" &&
                  ambiguity["global_equivalence_proved"] == true && ambiguity["decision_complete"] == true &&
                  proof["status"] == "lean_checked" && proof["exit_code"] == 0 &&
                  proof["source_sha256"] == Digest::SHA256.hexdigest(source) &&
                  proof["lean_source"] == source && proof["theorem_names"] == theorem_names &&
                  proof["axiom_dependencies"] == expected.dig("lean_verification", "axiom_dependencies") &&
                  proof["forbidden_axioms"] == []
          actual_outputs = candidates.to_h do |candidate|
            id = (candidate["id"] || candidate["candidate_id"]).to_s
            [id, candidate.fetch("eval").call(input)]
          end
          observed = Array(observed_outputs).to_h { |row| [row.fetch("candidate_id").to_s, row["output"]] }
          valid &&= observed == actual_outputs && actual_outputs.values.uniq.length == 1
          return { "valid" => valid,
                   "reason" => valid ? nil : "typed_tree_equivalence_proof_invalid",
                   "actual_outputs" => actual_outputs }
        end

        source = proof.is_a?(Hash) && proof["lean_source"]
        theorem_names = proof.is_a?(Hash) && proof["theorem_names"]
        dependencies = proof.is_a?(Hash) && proof["axiom_dependencies"]
        allowed_axioms = %w[propext Classical.choice Quot.sound]
        valid_proof = ambiguity["decision_method"] == "exact_integer_interval_congruence" &&
                      ambiguity["decision_scope"] == "all_integers" && ambiguity["decision_complete"] == true &&
                      ambiguity["global_equivalence_proved"] == true && proof.is_a?(Hash) &&
                      proof["status"] == "lean_checked" && proof["scope"] == "all_integer_candidate_equivalence" &&
                      proof["exit_code"] == 0 && proof["lean_version"].is_a?(String) && !proof["lean_version"].empty? &&
                      source.is_a?(String) && Digest::SHA256.hexdigest(source) == proof["source_sha256"] &&
                      theorem_names.is_a?(Array) && !theorem_names.empty? &&
                      theorem_names.all? { |name| name.is_a?(String) && source.include?("theorem #{name} ") } &&
                      dependencies.is_a?(Hash) && dependencies.keys.sort == theorem_names.sort &&
                      dependencies.values.all? { |axioms| axioms.is_a?(Array) && (axioms - allowed_axioms).empty? } &&
                      proof["forbidden_axioms"].is_a?(Array) && proof["forbidden_axioms"].empty?
        generated = RailsFormal::SpecCandidateGenerator.ambiguity_lean_source(candidates)
        generated_source, generated_theorems = generated if generated
        parsed = candidates.map { |candidate| RailsFormal::SpecCandidateGenerator.integer_candidate(candidate) }
        parsed_outputs = if parsed.all?
                           candidates.each_with_index.to_h do |candidate, index|
                             [(candidate["id"] || candidate["candidate_id"]).to_s, parsed[index].fetch("eval").call(input)]
                           end
                         end
        evaluator_outputs = Array(observed_outputs).to_h { |row| [row.fetch("candidate_id").to_s, row["output"]] }
        bound_to_candidates = generated && source == generated_source && theorem_names == generated_theorems &&
                              parsed_outputs.is_a?(Hash) && parsed_outputs.length == candidates.length &&
                              parsed_outputs == evaluator_outputs
        fresh_proof = if bound_to_candidates
                        RailsFormal::SpecCandidateGenerator.verify_candidate_ambiguity_lean(candidates)
                      end
        proof_reverified = fresh_proof && fresh_proof["status"] == "lean_checked" &&
                           fresh_proof["source_sha256"] == proof["source_sha256"] &&
                           fresh_proof["theorem_names"] == proof["theorem_names"] &&
                           fresh_proof["axiom_dependencies"] == proof["axiom_dependencies"]
        valid = candidates.length > 1 && valid_proof && bound_to_candidates && proof_reverified
        { "valid" => valid,
          "reason" => (valid ? nil : if !valid_proof
                                       "global_equivalence_proof_missing_or_invalid"
                                     elsif !bound_to_candidates
                                       "proof_does_not_match_candidate_semantics"
                                     else
                                       "lean_equivalence_proof_could_not_be_reverified"
                                     end),
          "actual_outputs" => parsed_outputs }
      when "unknown"
        { "valid" => candidates.length > 1, "reason" => "candidate_count_mismatch" }
      else
        { "valid" => false, "reason" => "unknown_ambiguity_status" }
      end
    rescue StandardError => error
      { "valid" => false, "reason" => error.class.name }
    end

    def boundary_key_error(value, seen = {})
      case value
      when Hash
        return nil if seen[value.object_id]

        seen[value.object_id] = true
        names = {}
        value.each do |key, child|
          return "invalid_key_type" unless key.is_a?(String) || key.is_a?(Symbol)

          name = key.to_s
          return "key_collision" if names.key?(name)

          names[name] = true
          error = boundary_key_error(child, seen)
          return error if error
        end
      when Array
        return nil if seen[value.object_id]

        seen[value.object_id] = true
        value.each do |child|
          error = boundary_key_error(child, seen)
          return error if error
        end
      end
      nil
    end
    private_class_method :boundary_key_error

    def normalize_boundary_hash(value)
      return [nil, "malformed_object"] unless value.is_a?(Hash)

      error = boundary_key_error(value)
      return [nil, error] if error

      [value.to_h { |key, child| [key.to_s, child] }, nil]
    end
    private_class_method :normalize_boundary_hash

    def answer_query(query:, spec_bundle:, current_digests: nil, reviewer_keys: {}, trusted_reviewers: [],
                     revoked_approval_ids: [], normative_approval_context: nil, now: Time.now.utc)
      q, query_error = normalize_boundary_hash(query)
      sb, spec_error = normalize_boundary_hash(spec_bundle)
      unless q && sb
        reason = if query_error == "key_collision"
                   "malformed_question_key_collision"
                 elsif spec_error == "key_collision"
                   "malformed_spec_bundle_key_collision"
                 else
                   "malformed_query_or_spec_bundle"
                 end
        return build_response(
          status: "unsupported", answer: nil, guarantee_scope: [], evidence: [], out_of_scope: [reason],
          minimal_check_needed: "Question and specification bundle must both be objects."
        )
      end

      q_kind = q["question_kind"]
      obs_target = q["observed_target"]
      unless q_kind.is_a?(String) && !q_kind.strip.empty? && obs_target.is_a?(String) && !obs_target.strip.empty?
        return build_response(
          status: "unsupported", answer: nil, guarantee_scope: [], evidence: [], out_of_scope: ["malformed_question"],
          minimal_check_needed: "Question must name a nonempty question_kind and observed_target."
        )
      end
      input = q["input"]

      # 1. Contradiction check
      if sb["contradictory"] == true
        return build_response(
          status: "contradictory",
          answer: nil,
          guarantee_scope: [],
          evidence: sb["evidence_ids"] || [],
          out_of_scope: sb["out_of_scope"] || [],
          minimal_check_needed: "Resolve contradictory expectations before answering."
        )
      end

      # 2. Evidence freshness / invalidation check
      if current_digests
        freshness = check_freshness(recorded_digests: sb["artifact_digests"], current_digests: current_digests)
        unless freshness["fresh"]
          return build_response(
            status: "evidence_stale",
            answer: nil,
            guarantee_scope: [],
            evidence: sb["evidence_ids"] || [],
            out_of_scope: sb["out_of_scope"] || [],
            minimal_check_needed: "Re-verify changed artifacts: #{freshness['stale_artifacts'].join(', ')}",
            extra: { "stale_artifacts" => freshness["stale_artifacts"] }
          )
        end
      end

      # 3. Observation-target coverage check (e.g., approval guaranteed != notification_count guaranteed)
      covered_targets = Array(sb["covered_observed_targets"]).map(&:to_s)
      unless covered_targets.include?(obs_target)
        return build_response(
          status: "unsupported",
          answer: nil,
          guarantee_scope: covered_targets,
          evidence: sb["evidence_ids"] || [],
          out_of_scope: (Array(sb["out_of_scope"]) + [obs_target]).uniq,
          minimal_check_needed: "Observed target `#{obs_target}` is outside guaranteed scope; inspect its dedicated implementation/spec."
        )
      end

      # 4. Precondition applicability check
      precond_fn = sb["precondition_fn"]
      if precond_fn
        unless precond_fn.respond_to?(:call)
          return build_response(
            status: "unsupported", answer: nil, guarantee_scope: covered_targets,
            evidence: sb["evidence_ids"] || [],
            out_of_scope: (Array(sb["out_of_scope"]) + ["malformed_precondition"]).uniq,
            minimal_check_needed: "Specification precondition is not executable."
          )
        end
        begin
          precondition_holds = precond_fn.call(input)
        rescue StandardError => error
          return build_response(
            status: "unsupported", answer: nil, guarantee_scope: covered_targets,
            evidence: sb["evidence_ids"] || [],
            out_of_scope: (Array(sb["out_of_scope"]) + ["precondition_evaluation_failed"]).uniq,
            minimal_check_needed: "Specification precondition evaluation failed.",
            extra: { "precondition_error_class" => error.class.name }
          )
        end
        unless precondition_holds == true || precondition_holds == false
          return build_response(
            status: "unsupported", answer: nil, guarantee_scope: covered_targets,
            evidence: sb["evidence_ids"] || [],
            out_of_scope: (Array(sb["out_of_scope"]) + ["malformed_precondition_result"]).uniq,
            minimal_check_needed: "Specification precondition must return a Boolean."
          )
        end
        unless precondition_holds
          return build_response(
            status: "unsupported",
            answer: nil,
            guarantee_scope: covered_targets,
            evidence: sb["evidence_ids"] || [],
            out_of_scope: Array(sb["out_of_scope"]),
            minimal_check_needed: "Input #{input.inspect} violates specification precondition."
          )
        end
      end

      # 5. Explicit unknown proof-search status is distinct from false/true and
      # can never be upgraded to an answerable/approved result.
      bundle_proof_statuses = proof_search_status_values(sb, %w[proof_search_status proof_search])
      bundle_proof_unknown = bundle_proof_statuses.any? { |value| declared_unknown_proof_search_status?(value) }
      bundle_proof_conflict = contradictory_proof_search_statuses?(bundle_proof_statuses)
      if bundle_proof_unknown || bundle_proof_conflict
        return build_response(
          status: "proof_search_unknown",
          answer: nil,
          guarantee_scope: [],
          evidence: sb["evidence_ids"] || [],
          out_of_scope: (Array(sb["out_of_scope"]) + ["proof_search_unknown"]).uniq,
          minimal_check_needed: "Proof search did not decide the query property (unknown); supply a terminating proof/refutation before answering or approving.",
          extra: {
            "proof_search_status" => "unknown",
            "distinct_from_boolean" => true,
            "conflicting_proof_search_statuses" => bundle_proof_conflict
          }
        )
      end
      if bundle_proof_statuses.any? { |value| refuted_proof_search_status?(value) }
        return build_response(
          status: "unsupported",
          answer: nil,
          guarantee_scope: [],
          evidence: sb["evidence_ids"] || [],
          out_of_scope: (Array(sb["out_of_scope"]) + ["query_proof_refuted"]).uniq,
          minimal_check_needed: "The supplied query proof status is refuted; a candidate-backed answer is unavailable.",
          extra: { "proof_search_status" => "refuted" }
        )
      end

      unknown_candidates = Array(sb["candidates"]).select do |candidate|
        next false unless candidate.is_a?(Hash)

        statuses = proof_search_status_values(candidate, %w[proof_status proof_search_status])
        statuses.any? { |value| declared_unknown_proof_search_status?(value) } ||
          contradictory_proof_search_statuses?(statuses)
      end
      unless unknown_candidates.empty?
        return build_response(
          status: "proof_search_unknown",
          answer: nil,
          guarantee_scope: [],
          evidence: sb["evidence_ids"] || [],
          out_of_scope: (Array(sb["out_of_scope"]) + ["proof_search_unknown"]).uniq,
          minimal_check_needed: "At least one surviving candidate has unknown proof-search status; unknown is not false and cannot be compared or approved as a value.",
          extra: {
            "proof_search_status" => "unknown",
            "unknown_candidate_ids" => unknown_candidates.map { |c| (c["id"] || c["candidate_id"]).to_s },
            "conflicting_candidate_ids" => unknown_candidates.filter_map do |candidate|
              statuses = proof_search_status_values(candidate, %w[proof_status proof_search_status])
              candidate["id"] || candidate["candidate_id"] if contradictory_proof_search_statuses?(statuses)
            end.map(&:to_s)
          }
        )
      end

      malformed_candidates = Array(sb["candidates"]).reject do |candidate|
        candidate.is_a?(Hash) &&
          (candidate["id"] || candidate["candidate_id"]).is_a?(String) &&
          !(candidate["id"] || candidate["candidate_id"]).empty? &&
          candidate["eval"].respond_to?(:call)
      end
      unless malformed_candidates.empty?
        return build_response(
          status: "unsupported",
          answer: nil,
          guarantee_scope: [],
          evidence: sb["evidence_ids"] || [],
          out_of_scope: (Array(sb["out_of_scope"]) + ["malformed_candidate_artifact"]).uniq,
          minimal_check_needed: "Candidate artifacts must have a nonempty ID and an executable evaluator.",
          extra: { "malformed_candidate_count" => malformed_candidates.length }
        )
      end

      # 6. Question-kind specific authority & evaluation
      case q_kind
      when "point_observation"
        observations = Array(sb["point_observations"])
        malformed_observations = observations.select do |observation|
          !observation.is_a?(Hash) || !observation.key?("input") || !observation.key?("output") ||
            !observation["observation_id"].is_a?(String) || observation["observation_id"].empty?
        end
        observation_ids = observations.filter_map do |observation|
          observation["observation_id"] if observation.is_a?(Hash)
        end
        if !malformed_observations.empty? || observation_ids.uniq.length != observation_ids.length
          return build_response(
            status: "unsupported", answer: nil, guarantee_scope: [],
            evidence: sb["evidence_ids"] || [],
            out_of_scope: (Array(sb["out_of_scope"]) + ["malformed_point_observation_evidence"]).uniq,
            minimal_check_needed: "Point observations require an input, a recorded output, and a unique nonempty observation ID."
          )
        end
        observation_matches_input = lambda do |observation|
          observation_input = observation["input"]
          if observation_input.is_a?(Array) && observation_input.length == 2 &&
             observation_input.all? { |part| part.is_a?(Integer) } && observation_input[1].positive? &&
             input.is_a?(Numeric) && (!input.is_a?(Float) || input.finite?)
            if defined?(RailsFormal::SpecCandidateGenerator)
              RailsFormal::SpecCandidateGenerator.rational_pair(input) == observation_input
            else
              Rational(*observation_input) == (input.is_a?(Integer) ? Rational(input, 1) : input.to_r)
            end
          elsif input.is_a?(Numeric) && observation_input.is_a?(Numeric)
            input == observation_input
          else
            observation_input == input
          end
        end
        matching_observations = observations.select(&observation_matches_input)
        observed_outputs = matching_observations.map { |observation| observation["output"] }.uniq
        if observed_outputs.length > 1
          return build_response(
            status: "contradictory", answer: nil, guarantee_scope: [],
            evidence: matching_observations.map { |observation| observation["observation_id"] },
            out_of_scope: ["conflicting_point_observations"],
            minimal_check_needed: "Resolve conflicting outputs recorded for this exact input.",
            extra: { "conflicting_observed_outputs" => observed_outputs }
          )
        end
        obs_rec = matching_observations.first
        if obs_rec
          return build_response(
            status: "observed_for_this_input_only",
            answer: obs_rec["output"],
            guarantee_scope: ["exact_input:#{JSON.generate(input)}"],
            evidence: matching_observations.map { |observation| observation["observation_id"] },
            out_of_scope: ["other_inputs_not_generalized"],
            minimal_check_needed: "Do not generalize beyond this exact recorded input/revision."
          )
        else
          return build_response(
            status: "unsupported",
            answer: nil,
            guarantee_scope: [],
            evidence: [],
            out_of_scope: ["unrecorded_input"],
            minimal_check_needed: "No replay observation recorded for input #{input.inspect}."
          )
        end

      when "pr_diff"
        base_fn = sb["base_eval_fn"]
        head_fn = sb["head_eval_fn"]
        unless base_fn.respond_to?(:call) && head_fn.respond_to?(:call) &&
               sb["base_correspondence_verified"] == true && sb["head_correspondence_verified"] == true
          return build_response(
            status: "unsupported",
            answer: nil,
            guarantee_scope: [],
            evidence: sb["evidence_ids"] || [],
            out_of_scope: ["missing_base_or_head_correspondence"],
            minimal_check_needed: "Establish correspondence evidence for both base and head revisions."
          )
        end
        begin
          b_val = base_fn.call(input)
          h_val = head_fn.call(input)
          raise TypeError, "base evaluator returned nil" if b_val.nil?
          raise TypeError, "head evaluator returned nil" if h_val.nil?
        rescue StandardError => error
          return build_response(
            status: "unsupported",
            answer: nil,
            guarantee_scope: [],
            evidence: sb["evidence_ids"] || [],
            out_of_scope: (Array(sb["out_of_scope"]) + ["pr_diff_evaluation_failed"]).uniq,
            minimal_check_needed: "Base or head specification evaluation failed.",
            extra: { "pr_diff_evaluation_error_class" => error.class.name }
          )
        end
        return build_response(
          status: "answerable_from_spec",
          answer: { "base" => b_val, "head" => h_val, "changed" => (b_val != h_val) },
          guarantee_scope: covered_targets,
          evidence: sb["evidence_ids"] || [],
          out_of_scope: Array(sb["out_of_scope"]),
          minimal_check_needed: "None within declared TCB."
        )

      when "business_norm", "current_implementation"
        holdout_evaluation = sb["holdout_evaluation"]
        holdout_inconclusive = sb["status"] == "holdout_inconclusive" ||
                               Array(sb["holdout_inconclusive_candidate_ids"]).any? ||
                               (holdout_evaluation.is_a?(Hash) &&
                                %w[unknown holdout_inconclusive].include?(holdout_evaluation["status"]))
        if holdout_inconclusive
          return build_response(
            status: "proof_search_unknown",
            answer: nil,
            guarantee_scope: [],
            evidence: sb["evidence_ids"] || [],
            out_of_scope: (Array(sb["out_of_scope"]) + ["candidate_holdout_inconclusive"]).uniq,
            minimal_check_needed: "Resolve inconclusive holdout evidence before using the candidate set for an answer.",
            extra: { "candidate_holdout_status" => sb["status"],
                     "holdout_evaluation_status" => holdout_evaluation.is_a?(Hash) ? holdout_evaluation["status"] : nil }
          )
        end

        all_candidates = Array(sb["candidates"])
        refuted_candidates = all_candidates.select do |candidate|
          next false unless candidate.is_a?(Hash)

          proof_search_status_values(candidate, %w[proof_status proof_search_status]).any? do |value|
            refuted_proof_search_status?(value)
          end
        end
        candidates = all_candidates - refuted_candidates
        if candidates.empty? && refuted_candidates.any?
          return build_response(
            status: "unsupported",
            answer: nil,
            guarantee_scope: [],
            evidence: sb["evidence_ids"] || [],
            out_of_scope: (Array(sb["out_of_scope"]) + ["refuted_candidates"]).uniq,
            minimal_check_needed: "All candidate specifications were refuted; regenerate or prove a surviving candidate.",
            extra: { "refuted_candidate_ids" => refuted_candidates.map { |c| (c["id"] || c["candidate_id"]).to_s } }
          )
        end
        return build_response(status: "unsupported", answer: nil, guarantee_scope: [], evidence: [], out_of_scope: [], minimal_check_needed: "No candidate specifications available.") if candidates.empty?

        begin
          outputs = candidates.map { |c| { "candidate_id" => c["id"] || c["candidate_id"], "output" => c.fetch("eval").call(input) } }
        rescue StandardError => error
          return build_response(
            status: "unsupported",
            answer: nil,
            guarantee_scope: [],
            evidence: sb["evidence_ids"] || [],
            out_of_scope: (Array(sb["out_of_scope"]) + ["candidate_evaluation_failed"]).uniq,
            minimal_check_needed: "A surviving candidate could not be evaluated for this query.",
            extra: { "candidate_evaluation_error_class" => error.class.name }
          )
        end
        ambiguity = sb["ambiguity"]
        if ambiguity.is_a?(Hash)
          integrity = candidate_ambiguity_integrity(
            ambiguity, candidates, input: input, observed_outputs: outputs
          )
          unless integrity["valid"]
            return build_response(
              status: "unsupported",
              answer: nil,
              guarantee_scope: [],
              evidence: sb["evidence_ids"] || [],
              out_of_scope: (Array(sb["out_of_scope"]) + ["invalid_candidate_ambiguity_evidence"]).uniq,
              minimal_check_needed: "Candidate ambiguity metadata does not match the surviving candidate evaluators.",
              extra: { "candidate_ambiguity_error" => integrity["reason"] }
            )
          end
          if ambiguity["status"] == "no_critical_point_disagreement"
            outputs = candidates.map do |candidate|
              id = candidate["id"] || candidate["candidate_id"]
              { "candidate_id" => id, "output" => integrity.fetch("actual_outputs").fetch(id.to_s) }
            end
          end
        end
        unique_outs = outputs.map { |o| o["output"] }.uniq

        if unique_outs.length > 1
          return build_response(
            status: "underspecified",
            answer: nil,
            guarantee_scope: covered_targets,
            evidence: sb["evidence_ids"] || [],
            out_of_scope: Array(sb["out_of_scope"]),
            minimal_check_needed: "Surviving candidates disagree on #{input.inspect}: #{outputs.map { |o| "#{o['candidate_id']}=#{o['output'].inspect}" }.join(' vs ')}.",
            extra: { "distinguishing_example" => { "input" => input, "candidate_outputs" => outputs },
                     "candidate_ambiguity" => ambiguity }.compact
          )
        end

        val = unique_outs.first
        assumptions = Array(sb["assumptions"])

        if q_kind == "business_norm"
          if candidates.length > 1 && !ambiguity.is_a?(Hash)
            return build_response(
              status: "underspecified",
              answer: nil,
              guarantee_scope: covered_targets,
              evidence: sb["evidence_ids"] || [],
              out_of_scope: (Array(sb["out_of_scope"]) + ["candidate_ambiguity_evidence_missing"]).uniq,
              minimal_check_needed: "Multiple candidates remain but no ambiguity evidence describes their global relationship."
            )
          end
          globally_equivalent = ambiguity.is_a?(Hash) &&
                                ambiguity["status"] == "no_critical_point_disagreement" &&
                                ambiguity["global_equivalence_proved"] == true
          if ambiguity.is_a?(Hash) && candidates.length > 1 && !globally_equivalent
            return build_response(
              status: "underspecified",
              answer: nil,
              guarantee_scope: covered_targets,
              evidence: sb["evidence_ids"] || [],
              out_of_scope: (Array(sb["out_of_scope"]) + ["candidate_set_not_globally_resolved"]).uniq,
              minimal_check_needed: "The candidate set has unresolved global ambiguity; a common result for this input does not establish the business rule.",
              extra: { "candidate_ambiguity" => ambiguity }
            )
          end
          approval = verified_normative_approval(
            sb, candidates, target: obs_target, reviewer_keys: reviewer_keys,
            trusted_reviewers: trusted_reviewers, revoked_approval_ids: revoked_approval_ids, now: now
          )
          if approval && !approval["valid"] && approval["reason"] == "signed_normative_approval_missing"
            approval = verified_cli_general_rule_approval(
              normative_approval_context, candidates, target: obs_target, now: now
            )
          end
          approval ||= { "valid" => false, "reason" => "signed_normative_approval_missing" }
          unless approval["valid"]
            return build_response(
              status: "underspecified",
              answer: val,
              guarantee_scope: ["common_conclusion_of_surviving_candidates_only"],
              evidence: sb["evidence_ids"] || [],
              out_of_scope: ["unapproved_business_norm", approval.fetch("reason")],
              minimal_check_needed: "A signed human approval bound to the normative text and exact candidate set is required.",
              extra: { "common_candidate_conclusion" => true, "normative_approval" => "invalid_or_missing" }
            )
          end
        else # current_implementation
          unless sb["impl_correspondence_verified"] == true && sb["output_unique_proved"] == true
            return build_response(
              status: "unsupported",
              answer: nil,
              guarantee_scope: [],
              evidence: sb["evidence_ids"] || [],
              out_of_scope: ["unverified_implementation_correspondence_or_non_unique_spec"],
              minimal_check_needed: "Verify impl-to-spec correspondence and output uniqueness."
            )
          end
          recorded_digests = sb["artifact_digests"]
          unless current_digests.is_a?(Hash) && recorded_digests.is_a?(Hash) && !recorded_digests.empty?
            return build_response(
              status: "evidence_freshness_unknown",
              answer: nil,
              guarantee_scope: [],
              evidence: sb["evidence_ids"] || [],
              out_of_scope: (Array(sb["out_of_scope"]) + ["current_artifact_freshness_unverified"]).uniq,
              minimal_check_needed: "Supply current artifact digests and a nonempty recorded digest set before answering about the current implementation."
            )
          end
          required_artifacts = %w[source_sha256 spec_sha256]
          recorded = recorded_digests.transform_keys(&:to_s)
          current = current_digests.transform_keys(&:to_s)
          missing_artifacts = required_artifacts.reject do |key|
            [recorded[key], current[key]].all? { |digest| digest.is_a?(String) && HASH_PATTERN.match?(digest) }
          end
          unless missing_artifacts.empty?
            return build_response(
              status: "evidence_freshness_unknown",
              answer: nil,
              guarantee_scope: [],
              evidence: sb["evidence_ids"] || [],
              out_of_scope: (Array(sb["out_of_scope"]) + ["current_artifact_freshness_unverified"]).uniq,
              minimal_check_needed: "Supply matching recorded and current source and specification digests before answering about the current implementation.",
              extra: { "missing_required_artifacts" => missing_artifacts }
            )
          end
        end

        final_status = assumptions.empty? ? "answerable_from_spec" : "answerable_with_assumptions"
        build_response(
          status: final_status,
          answer: val,
          guarantee_scope: covered_targets,
          evidence: sb["evidence_ids"] || [],
          out_of_scope: Array(sb["out_of_scope"]),
          minimal_check_needed: assumptions.empty? ? "None within declared scope." : "Verify assumptions: #{assumptions.join('; ')}",
          extra: { "assumptions" => assumptions, "tcb" => Array(sb["tcb"]) }
            .merge(ambiguity.is_a?(Hash) ? { "candidate_ambiguity" => ambiguity } : {})
            .merge(q_kind == "business_norm" ? { "normative_approval_status" => "verified" } : {})
        )
      else
        build_response(status: "unsupported", answer: nil, guarantee_scope: [], evidence: [], out_of_scope: [], minimal_check_needed: "Unknown question_kind: #{q_kind}")
      end
    end

    # -------------------------------------------------------------------------
    # Unified versioned specification schema
    # -------------------------------------------------------------------------

    def stringify_keys_deep(value)
      case value
      when Hash
        value.each_with_object({}) { |(key, val), memo| memo[key.to_s] = stringify_keys_deep(val) }
      when Array
        value.map { |item| stringify_keys_deep(item) }
      else
        value
      end
    end

    def deep_sort_keys(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.each_with_object({}) do |key, memo|
          source_key = value.key?(key) ? key : value.keys.find { |candidate| candidate.to_s == key }
          memo[key] = deep_sort_keys(value[source_key])
        end
      when Array
        value.map { |item| deep_sort_keys(item) }
      else
        value
      end
    end

    def flatten_strings(value, prefix = nil)
      case value
      when Hash
        value.keys.map(&:to_s).sort.flat_map do |key|
          child = value.key?(key) ? value[key] : value[value.keys.find { |candidate| candidate.to_s == key }]
          flatten_strings(child, prefix ? "#{prefix}.#{key}" : key)
        end
      when Array
        value.flat_map { |item| flatten_strings(item, prefix) }
      when nil
        []
      else
        [prefix ? "#{prefix}=#{value}" : value.to_s]
      end
    end

    def unified_spec_errors(raw)
      return ["unified spec must be an object"] unless raw.is_a?(Hash)

      spec = stringify_keys_deep(raw)
      errors = []
      errors << "unsupported unified spec schema_version" unless spec["schema_version"] == UNIFIED_SPEC_SCHEMA_VERSION
      errors << "unexpected unified spec kind #{spec['kind'].inspect}" unless spec["kind"] == UNIFIED_SPEC_KIND

      spec_id = spec["spec_id"].to_s.strip
      errors << "unified spec needs a stable spec_id" if spec_id.empty?
      version = spec["version"].to_s.strip
      errors << "unified spec needs a version" if version.empty?
      errors << "unified spec version must be stable token #{version.inspect}" if !version.empty? && !version.match?(/\A[0-9A-Za-z][0-9A-Za-z._+-]*\z/)

      provenance = spec["provenance"]
      if !provenance.is_a?(Hash) || provenance.empty?
        errors << "unified spec needs provenance"
      elsif provenance["kind"].to_s.strip.empty?
        errors << "unified spec provenance needs kind"
      end

      applicability = spec["applicability"]
      if applicability.nil? || (applicability.respond_to?(:empty?) && applicability.empty?)
        errors << "unified spec needs applicability conditions"
      elsif !applicability.is_a?(Hash) && !applicability.is_a?(Array) && !applicability.is_a?(String)
        errors << "unified spec applicability must be an object, array, or string"
      end

      exceptions = spec["exceptions"]
      if exceptions.nil?
        errors << "unified spec needs exceptions declaration"
      elsif !exceptions.is_a?(Array)
        errors << "unified spec exceptions must be an array"
      else
        exceptions.each_with_index do |entry, index|
          errors << "unified spec exception #{index} is empty" if entry.nil? || entry.to_s.strip.empty?
        end
      end

      %w[inputs outputs].each do |key|
        value = spec[key]
        if !value.is_a?(Hash) || value.empty?
          errors << "unified spec needs nonempty #{key}"
        else
          value.each_key do |field|
            errors << "unified spec #{key} field name is empty" if field.to_s.strip.empty?
          end
        end
      end

      %w[db_changes external_side_effects].each do |key|
        if !spec.key?(key)
          errors << "unified spec needs explicit #{key} declaration"
        elsif !spec[key].is_a?(Array)
          errors << "unified spec #{key} must be an array"
        else
          spec[key].each_with_index do |entry, index|
            errors << "unified spec #{key} entry #{index} is empty" if entry.nil? || entry.to_s.strip.empty?
          end
        end
      end

      underspecified = spec["underspecified_regions"]
      if underspecified.nil?
        errors << "unified spec needs underspecified_regions declaration"
      elsif !underspecified.is_a?(Array)
        errors << "unified spec underspecified_regions must be an array"
      end

      approval = spec["approval"]
      if !approval.is_a?(Hash)
        errors << "unified spec needs approval state"
      else
        status = approval["status"].to_s
        errors << "unified spec approval status #{status.inspect} is unsupported" unless APPROVAL_STATUSES.include?(status)
        if status == "approved" && approval["signature_verified"] == false
          errors << "unified spec cannot be approved when signature_verified is false"
        end
      end

      proof = spec["proof"]
      if !proof.is_a?(Hash)
        errors << "unified spec needs proof scope"
      else
        status = proof["status"].to_s
        errors << "unified spec proof status #{status.inspect} is unsupported" unless PROOF_STATUSES.include?(status)
        errors << "unified spec proof needs scope array" unless proof["scope"].is_a?(Array)
      end

      execution = spec["execution"]
      if !execution.is_a?(Hash)
        errors << "unified spec needs execution scope"
      else
        status = execution["status"].to_s
        errors << "unified spec execution status #{status.inspect} is unsupported" unless EXECUTION_STATUSES.include?(status)
        errors << "unified spec execution needs scope array" unless execution["scope"].is_a?(Array)
      end

      if approval.is_a?(Hash) && approval["status"].to_s == "approved"
        proof_status = proof.is_a?(Hash) ? proof["status"].to_s : ""
        if UNACCEPTABLE_PROOF_STATUSES_FOR_APPROVAL.include?(proof_status)
          errors << "approved_spec_with_unacceptable_proof_status:#{proof_status}"
        end
        if proof.is_a?(Hash) && proof.key?("proof_search_status") && declared_unknown_proof_search_status?(proof["proof_search_status"])
          errors << "approved_spec_with_unknown_proof_search"
        end
        if spec.key?("proof_search_status") && declared_unknown_proof_search_status?(spec["proof_search_status"])
          errors << "approved_spec_with_unknown_proof_search"
        end
      end

      rows = spec["decision_rows"]
      if !rows.nil?
        if !rows.is_a?(Array)
          errors << "unified spec decision_rows must be an array"
        else
          seen_row_ids = {}
          rows.each_with_index do |row, index|
            if !row.is_a?(Hash)
              errors << "decision row #{index} must be an object"
              next
            end
            row_id = row["row_id"].to_s.strip
            errors << "decision row #{index} needs row_id" if row_id.empty?
            errors << "duplicate decision row_id #{row_id}" if !row_id.empty? && seen_row_ids[row_id]
            seen_row_ids[row_id] = true unless row_id.empty?
            errors << "decision row #{row_id} needs condition" if row["condition"].to_s.strip.empty?
            errors << "decision row #{row_id} needs result" unless row.key?("result")
            errors << "decision row #{row_id} needs label" if row["label"].to_s.strip.empty?
          end
        end
      end

      transitions = spec["state_transitions"]
      if !transitions.nil?
        if !transitions.is_a?(Array)
          errors << "unified spec state_transitions must be an array"
        else
          transitions.each_with_index do |transition, index|
            if !transition.is_a?(Hash)
              errors << "state transition #{index} must be an object"
              next
            end
            %w[from event to].each do |key|
              errors << "state transition #{index} needs #{key}" if transition[key].to_s.strip.empty?
            end
            effects = transition["effects"]
            errors << "state transition #{index} effects must be an array" unless effects.nil? || effects.is_a?(Array)
          end
        end
      end

      if spec.key?("runtime_validation")
        errors.concat(runtime_validation_errors(spec["runtime_validation"]))
      end

      errors
    end

    def runtime_validation_errors(runtime)
      return ["runtime_validation must be an object"] unless runtime.is_a?(Hash)

      errors = []
      errors << "runtime_validation kind is unsupported" unless runtime["kind"] == "rails_formal_version_space_request"
      expressions = runtime["expressions"]
      errors << "runtime_validation expressions must be a nonempty array of strings" unless
        expressions.is_a?(Array) && !expressions.empty? && expressions.all? { |item| item.is_a?(String) && !item.strip.empty? }
      rows = runtime["rows"]
      errors << "runtime_validation rows must be a nonempty array" unless rows.is_a?(Array) && !rows.empty?
      if rows.is_a?(Array)
        rows.each_with_index do |row, index|
          unless row.is_a?(Hash) && row["values"].is_a?(Hash) && !row["values"].empty? && [true, false].include?(row["result"])
            errors << "runtime_validation row #{index} needs nonempty values and a Boolean result"
          end
        end
      end
      variable_names = rows.is_a?(Array) ? rows.select { |row| row.is_a?(Hash) && row["values"].is_a?(Hash) }.flat_map { |row| row["values"].keys.map(&:to_s) }.uniq : []
      if runtime.key?("runtime_arguments")
        arguments = runtime["runtime_arguments"]
        errors << "runtime_validation runtime_arguments must be unique known variable names" unless
          arguments.is_a?(Array) && arguments.uniq == arguments && arguments.all? { |name| variable_names.include?(name.to_s) }
      end
      %w[constraints assumptions].each do |key|
        errors << "runtime_validation #{key} must be an array" if runtime.key?(key) && !runtime[key].is_a?(Array)
      end
      if runtime.key?("allowed_domain") && !runtime["allowed_domain"].is_a?(Hash)
        errors << "runtime_validation allowed_domain must be an object"
      end
      if runtime.key?("witness_adapter")
        adapter = runtime["witness_adapter"]
        unless adapter.is_a?(Hash) && adapter["kind"] == "active_record_create" &&
            adapter["model"].is_a?(String) && adapter["model"].match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
          errors << "runtime_validation witness_adapter needs active_record_create and a model"
        else
          mapping = adapter.fetch("attribute_map", {})
          constants = adapter.fetch("attributes", {})
          errors << "runtime_validation attribute_map must map names to known variables" unless
            mapping.is_a?(Hash) && mapping.all? { |attribute, name| attribute.is_a?(String) && name.is_a?(String) && variable_names.include?(name) }
          errors << "runtime_validation attributes must be a concrete attribute object" unless
            constants.is_a?(Hash) && constants.keys.all? { |attribute| attribute.is_a?(String) }
          errors << "runtime_validation witness_adapter needs mapped or constant attributes" if
            mapping == {} && constants == {}
          seeds = adapter.fetch("seed_records", [])
          errors << "runtime_validation seed_records must be an array" unless seeds.is_a?(Array)
          if seeds.is_a?(Array)
            seeds.each_with_index do |seed, index|
              errors << "runtime_validation seed_record #{index} needs a model and attributes" unless
                seed.is_a?(Hash) && seed["model"].is_a?(String) && seed["model"].match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/) &&
                seed["attributes"].is_a?(Hash)
            end
          end
        end
      end
      errors
    end
    private_class_method :runtime_validation_errors

    def validate_unified_spec(spec)
      errors = unified_spec_errors(spec)
      {
        "schema_version" => UNIFIED_SPEC_SCHEMA_VERSION,
        "kind" => "rails_formal_unified_spec_validation",
        "valid" => errors.empty?,
        "errors" => errors
      }
    end

    def normalize_unified_spec(raw)
      errors = unified_spec_errors(raw)
      raise InvalidSpec, "invalid unified specification: #{errors.join('; ')}" unless errors.empty?

      spec = deep_sort_keys(stringify_keys_deep(raw))
      normalized = {}
      %w[
        schema_version kind spec_id version provenance applicability exceptions
        inputs outputs db_changes external_side_effects underspecified_regions
        approval proof execution
      ].each { |key| normalized[key] = spec[key] }
      %w[decision_rows state_transitions candidate_rules unit labels runtime_validation].each do |key|
        normalized[key] = spec[key] if spec.key?(key)
      end
      normalized
    end

    def unified_spec_digest(spec)
      normalized = normalize_unified_spec(spec)
      Digest::SHA256.hexdigest(JSON.generate(normalized))
    end

    def unified_spec_approval_status(spec)
      return "invalid" unless spec.is_a?(Hash)

      normalized = stringify_keys_deep(spec)
      raw_status = normalized.dig("approval", "status").to_s
      proof = normalized["proof"].is_a?(Hash) ? normalized["proof"] : {}
      unknown_proof =
        (proof.key?("proof_search_status") && declared_unknown_proof_search_status?(proof["proof_search_status"])) ||
        (raw_status == "approved" && UNACCEPTABLE_PROOF_STATUSES_FOR_APPROVAL.include?(proof["status"].to_s)) ||
        (normalized.key?("proof_search_status") && declared_unknown_proof_search_status?(normalized["proof_search_status"]))
      return "unknown_proof_search" if raw_status == "approved" && unknown_proof

      errors = unified_spec_errors(spec)
      return "invalid" unless errors.empty?

      raw_status
    end

    # -------------------------------------------------------------------------
    # Deterministic unified specification rendering
    # -------------------------------------------------------------------------

    def format_render_value(value)
      case value
      when true then "true"
      when false then "false"
      when nil then "nil"
      when String then value
      when Numeric then value.to_s
      else JSON.generate(deep_sort_keys(value))
      end
    end

    def render_decision_table_markdown(rows, unit)
      return "No decision rows declared.\n" if rows.empty?

      unit_suffix = unit ? " (#{unit})" : ""
      lines = ["| Row | Condition#{unit_suffix} | Result | Label |", "|---|---|---|---|"]
      rows.each do |row|
        lines << "| #{row['row_id']} | `#{row['condition']}` | `#{format_render_value(row['result'])}` | #{row['label']} |"
      end
      "#{lines.join("\n")}\n"
    end

    def render_state_transition_documents(transitions)
      if transitions.empty?
        return [
          "No state transitions declared (stateless rule).\n",
          "stateDiagram-v2\n  note right of stateless: no state transitions declared\n"
        ]
      end

      markdown = +"| ID | From | Event | Guard | To | Effects |\n"
      markdown << "|---|---|---|---|---|---|\n"
      mermaid = +"stateDiagram-v2\n"
      transitions.each do |transition|
        effects = Array(transition["effects"]).map(&:to_s).join(", ")
        guard = transition["guard"].to_s.empty? ? "true" : transition["guard"].to_s
        markdown << "| #{transition['id']} | #{transition['from']} | #{transition['event']} | `#{guard}` | #{transition['to']} | #{effects} |\n"
        mermaid << "  #{transition['from']} --> #{transition['to']}: #{transition['event']} [#{guard}]\n"
      end
      [markdown, mermaid]
    end

    def render_human_short_text(spec)
      app = spec["applicability"]
      condition = if app.is_a?(Hash)
        app["precondition"] || Array(app["conditions"]).map(&:to_s).join("; ")
      else
        app.to_s
      end
      output_fields = spec["outputs"].map do |name, meta|
        type = meta.is_a?(Hash) ? (meta["type"] || "value") : meta.to_s
        "#{name}:#{type}"
      end.join(", ")
      lines = ["#{spec['spec_id']} v#{spec['version']}: when #{condition} then #{output_fields}."]
      rows = Array(spec["decision_rows"])
      if rows.any?
        rendered_rows = rows.map do |row|
          "#{row['row_id']} [#{row['condition']}] -> #{format_render_value(row['result'])} (#{row['label']})"
        end
        lines << "Decision rows: #{rendered_rows.join('; ')}."
      end
      transitions = Array(spec["state_transitions"])
      if transitions.any?
        rendered_transitions = transitions.map do |transition|
          "#{transition['from']} --#{transition['event']}--> #{transition['to']}"
        end
        lines << "State transitions: #{rendered_transitions.join('; ')}."
      end
      db = Array(spec["db_changes"])
      external = Array(spec["external_side_effects"])
      lines << "DB changes: #{db.empty? ? 'none' : db.join(', ')}; external side effects: #{external.empty? ? 'none' : external.join(', ')}."
      exceptions = Array(spec["exceptions"])
      lines << "Exceptions: #{exceptions.empty? ? 'none' : exceptions.map(&:to_s).join('; ')}."
      underspecified = Array(spec["underspecified_regions"])
      lines << "Underspecified regions: #{underspecified.empty? ? 'none declared' : underspecified.map(&:to_s).join('; ')}."
      lines << "Approval: #{spec.dig('approval', 'status')}; proof: #{spec.dig('proof', 'status')}; execution: #{spec.dig('execution', 'status')}."
      lines.join(" ")
    end

    def render_human_short_text_ja(spec)
      rules = Array(spec["candidate_rules"])
      rows = Array(spec["decision_rows"])
      labels = rules.map { |rule| rule["label_ja"] || rule["candidate_id"] || rule["id"] }.compact.map(&:to_s)
      if labels.length > 1
        disagree = rows.count { |row| row["label"].to_s.include?("underspecified") }
        "#{spec['spec_id']} は#{labels.join('と')}の#{labels.length}候補があり、#{rows.length}件の確認入力のうち#{disagree}件で候補間の出力が異なる。未規定の入力では端数処理の確認が必要。承認状態は#{spec.dig('approval', 'status')}、証明は#{spec.dig('proof', 'status')}の範囲。"
      elsif labels.length == 1
        "#{spec['spec_id']} は#{labels.first}の候補に絞り込み済み。承認状態は#{spec.dig('approval', 'status')}、証明は#{spec.dig('proof', 'status')}の範囲。"
      else
        app = spec["applicability"].is_a?(Hash) ? (spec["applicability"]["precondition"] || spec["applicability"]["conditions"]) : spec["applicability"]
        "#{spec['spec_id']} v#{spec['version']} は #{app.inspect} のとき #{spec['outputs'].keys.join(', ')} を定める。承認状態は#{spec.dig('approval', 'status')}、証明は#{spec.dig('proof', 'status')}の範囲。"
      end
    end

    def render_unified_spec(spec)
      normalized = normalize_unified_spec(spec)
      decision_rows = Array(normalized["decision_rows"])
      transitions = Array(normalized["state_transitions"])
      table_markdown = render_decision_table_markdown(decision_rows, normalized["unit"])
      transition_markdown, transition_mermaid = render_state_transition_documents(transitions)
      result = {
        "schema_version" => UNIFIED_RENDER_SCHEMA_VERSION,
        "kind" => UNIFIED_RENDER_KIND,
        "spec_id" => normalized["spec_id"],
        "spec_version" => normalized["version"],
        "input_spec_sha256" => Digest::SHA256.hexdigest(JSON.generate(normalized)),
        "human_short_text" => render_human_short_text(normalized),
        "human_short_text_ja" => render_human_short_text_ja(normalized),
        "decision_table" => {
          "rows" => decision_rows,
          "row_count" => decision_rows.length,
          "markdown" => table_markdown
        },
        "state_transition" => {
          "transitions" => transitions,
          "transition_count" => transitions.length,
          "markdown" => transition_markdown,
          "mermaid" => transition_mermaid
        },
        "machine_json" => normalized
      }
      result.merge("render_sha256" => Digest::SHA256.hexdigest(JSON.generate(result)))
    end

    # Re-renders from the typed spec and rejects any divergence, including a
    # reversed human sentence whose wording no longer matches the typed fields.
    def verify_unified_render(spec:, rendered:)
      expected = render_unified_spec(spec)
      errors = []
      unless rendered.is_a?(Hash)
        return { "valid" => false, "errors" => ["rendered document must be an object"] }
      end

      %w[spec_id spec_version input_spec_sha256 human_short_text human_short_text_ja decision_table state_transition machine_json].each do |key|
        errors << "#{key}_mismatch" unless rendered[key] == expected[key]
      end
      unless rendered["render_sha256"] == expected["render_sha256"]
        errors << "render_sha256_mismatch"
        if rendered["render_sha256"].to_s == Digest::SHA256.hexdigest(JSON.generate(rendered.reject { |key, _value| key.to_s == "render_sha256" }))
          errors << "rendered_document_differs_from_typed_spec"
        end
      end
      if rendered.is_a?(Hash) && rendered["human_short_text_ja"].to_s != expected["human_short_text_ja"].to_s
        errors << "human_short_text_reversal_or_tamper_rejected"
      end

      { "valid" => errors.empty?, "errors" => errors.uniq }
    end

    # Deterministically generates both a human-facing decision table and AI-facing JSON
    # from the same typed unified specification (no free-form AI summary).
    def render_decision_table_and_json(spec_id:, min_inclusive:, max_inclusive:, unit: "JPY")
      formula = "#{min_inclusive} <= amount && amount <= #{max_inclusive}"
      rows = [
        {
          "row_id" => "R1",
          "condition" => "amount < #{min_inclusive}",
          "result" => false,
          "label" => "reject_below_min",
          "action" => "reject"
        },
        {
          "row_id" => "R2",
          "condition" => "#{min_inclusive} <= amount <= #{max_inclusive}",
          "result" => true,
          "label" => "approve_within_limit",
          "action" => "approve"
        },
        {
          "row_id" => "R3",
          "condition" => "amount > #{max_inclusive}",
          "result" => false,
          "label" => "reject_above_max",
          "action" => "reject"
        }
      ]
      spec = {
        "schema_version" => UNIFIED_SPEC_SCHEMA_VERSION,
        "kind" => UNIFIED_SPEC_KIND,
        "spec_id" => spec_id,
        "version" => "1.0.0",
        "provenance" => {
          "kind" => "declarative_interval_spec",
          "formula" => formula,
          "bounds" => {
            "min_inclusive" => min_inclusive,
            "max_inclusive" => max_inclusive
          }
        },
        "applicability" => {
          "precondition" => "amount is Integer #{unit}",
          "input_domain" => {
            "amount" => { "type" => "integer", "unit" => unit }
          }
        },
        "exceptions" => ["non_integer_amount_rejected_outside_typed_domain"],
        "inputs" => {
          "amount" => { "type" => "integer", "unit" => unit, "min_inclusive" => min_inclusive, "max_inclusive" => max_inclusive }
        },
        "outputs" => {
          "approved" => { "type" => "boolean", "meaning" => "true within inclusive approval interval" }
        },
        "db_changes" => [],
        "external_side_effects" => [],
        "underspecified_regions" => [],
        "approval" => {
          "status" => "approved",
          "kind" => "typed_interval_spec",
          "scope" => "declared_decimal_integer_interval"
        },
        "proof" => {
          "status" => "proved",
          "scope" => ["closed interval #{min_inclusive} <= amount <= #{max_inclusive}"],
          "theorems" => ["Rails.TestSubsumption.closedInterval_certificate"]
        },
        "execution" => {
          "status" => "observed",
          "scope" => ["finite boundary probes against CRuby interval rule"]
        },
        "unit" => unit,
        "decision_rows" => rows,
        "state_transitions" => [
          {
            "id" => "T1",
            "from" => "pending_review",
            "event" => "apply_interval_rule",
            "guard" => "approved == true",
            "to" => "approved",
            "effects" => ["none"]
          },
          {
            "id" => "T2",
            "from" => "pending_review",
            "event" => "apply_interval_rule",
            "guard" => "approved == false",
            "to" => "rejected",
            "effects" => ["none"]
          }
        ]
      }
      rendered = render_unified_spec(spec)
      doc = {
        "schema_version" => 1,
        "spec_id" => spec_id,
        "formula" => formula,
        "unit" => unit,
        "rows" => rendered.dig("decision_table", "rows"),
        "markdown_table" => rendered.dig("decision_table", "markdown"),
        "human_short_text" => rendered["human_short_text"],
        "human_short_text_ja" => rendered["human_short_text_ja"],
        "state_transition" => rendered["state_transition"],
        "machine_json" => rendered["machine_json"],
        "unified_spec" => rendered["machine_json"],
        "unified_render" => rendered,
        "unified_spec_schema_version" => UNIFIED_SPEC_SCHEMA_VERSION
      }
      doc.merge("render_sha256" => Digest::SHA256.hexdigest(JSON.generate(doc)))
    end

    # Audits a rendered decision table against the source specification formula
    # to reject missing cases, boundary inversions, or inverted wording/outcomes.
    def verify_table_correspondence(rendered_doc:, spec_fn:, min_inclusive:, max_inclusive:)
      rows = Array(rendered_doc["rows"])
      errors = []
      errors << "expected_3_partition_rows" unless rows.length == 3

      probes = [
        ["R1", min_inclusive - 1],
        ["R2", min_inclusive],
        ["R2", max_inclusive],
        ["R3", max_inclusive + 1]
      ]
      probes.each do |rid, x|
        row = rows.find { |r| r["row_id"] == rid }
        if row.nil?
          errors << "missing_row:#{rid}"
          next
        end
        expected = spec_fn.call(x)
        if row["result"] != expected
          errors << "row_result_mismatch:#{rid}@#{x}(table=#{row['result']},spec=#{expected})"
        end
        # Reject inverted label wording (e.g., "approve" paired with false or "reject" paired with true)
        lbl = row["label"].to_s.downcase
        if (lbl.include?("approve") && row["result"] == false) || (lbl.include?("reject") && row["result"] == true)
          errors << "inverted_wording:#{rid}"
        end
      end

      if rendered_doc["unified_spec"].is_a?(Hash)
        unified_check = verify_unified_render(spec: rendered_doc["unified_spec"], rendered: rendered_doc["unified_render"])
        errors.concat(unified_check["errors"].map { |error| "unified:#{error}" }) unless unified_check["valid"]
      end

      { "valid" => errors.empty?, "errors" => errors }
    end

    # -------------------------------------------------------------------------
    # Parent/child contract graph
    # -------------------------------------------------------------------------

    def escape_contract_string(value)
      return nil unless value.is_a?(String)

      escaped = +""
      value.each_char do |char|
        if char.match?(/\p{Cc}/)
          case char
          when "\n" then escaped << "\\n"
          when "\r" then escaped << "\\r"
          when "\t" then escaped << "\\t"
          else return nil
          end
        else
          case char
          when "\\" then escaped << "\\\\"
          when "\"" then escaped << "\\\""
          else escaped << char
          end
        end
      end
      escaped
    end

    def contract_string_literal(value)
      escaped = escape_contract_string(value)
      escaped && "\"#{escaped}\""
    end

    def compile_contract_formula(node, variables)
      return [nil, nil] unless node.is_a?(Hash)
      return [nil, nil] unless node.keys.all? { |key| key.is_a?(String) }

      if node.key?("op")
        operator = node["op"].to_s
        case operator
        when "not"
          return [nil, nil] unless node.keys.sort == %w[arg op]

          inner, type = compile_contract_formula(node["arg"], variables)
          return [nil, nil] unless inner && %i[bool prop].include?(type)

          proposition = type == :bool ? "(#{inner} = true)" : inner
          return ["¬ (#{proposition})", :prop]
        when "or"
          return [nil, nil] unless node.keys.sort == %w[left op right]

          left, left_type = compile_contract_formula(node["left"], variables)
          right, right_type = compile_contract_formula(node["right"], variables)
          return [nil, nil] unless left && right &&
                                    %i[bool prop].include?(left_type) && %i[bool prop].include?(right_type)

          left = "(#{left} = true)" if left_type == :bool
          right = "(#{right} = true)" if right_type == :bool
          return ["(#{left} ∨ #{right})", :prop]
        when "str_length"
          return [nil, nil] unless node.keys.sort == %w[arg op]

          arg, arg_type = compile_contract_formula(node["arg"], variables)
          return [nil, nil] unless arg && arg_type == :str

          return ["(#{arg}).length", :int]
        else
          return [nil, nil]
        end
      end

      return [nil, nil] unless node.keys.length == 1

      operator, operands = node.first
      case operator.to_s
      when "int"
        return [nil, nil] unless operands.is_a?(Integer)

        [operands.negative? ? "(-#{operands.abs} : Int)" : "(#{operands} : Int)", :int]
      when "str"
        literal = contract_string_literal(operands)
        return [nil, nil] unless literal

        [literal, :str]
      when "var"
        return [nil, nil] unless operands.is_a?(String) && operands.match?(/\A[a-z][A-Za-z0-9_]*\z/)

        return [operands, :int] if variables[operands] == "Int"
        return [operands, :prop] if variables[operands] == "Prop"
        return [operands, :bool] if variables[operands] == "Bool"
        return [operands, :str] if variables[operands] == "String"

        [nil, nil]
      when "bool"
        return [nil, nil] unless operands == true || operands == false

        [operands.to_s, :bool]
      when "bool_value"
        return [nil, nil] unless operands == true || operands == false

        [operands.to_s, :bool]
      when "not"
        inner, type = compile_contract_formula(operands, variables)
        return [nil, nil] unless inner && %i[bool prop].include?(type)

        proposition = type == :bool ? "(#{inner} = true)" : inner
        ["¬ (#{proposition})", :prop]
      when "add", "sub", "mul", "div"
        return [nil, nil] unless operands.is_a?(Array) && operands.length == 2

        # The admitted Ruby subset requires a statically positive divisor:
        # zero raises in Ruby, and negative divisors need a separate semantic proof.
        if operator.to_s == "div"
          divisor = operands[1]
          return [nil, nil] unless divisor.is_a?(Hash) && divisor.keys == ["int"] && divisor["int"].is_a?(Integer) && divisor["int"].positive?
        end

        left, left_type = compile_contract_formula(operands[0], variables)
        right, right_type = compile_contract_formula(operands[1], variables)
        return [nil, nil] unless left && right && left_type == :int && right_type == :int

        symbol = { "add" => "+", "sub" => "-", "mul" => "*", "div" => "/" }.fetch(operator.to_s)
        ["(#{left} #{symbol} #{right})", :int]
      when "starts_with", "ends_with", "contains"
        return [nil, nil] unless operands.is_a?(Array) && operands.length == 2

        left, left_type = compile_contract_formula(operands[0], variables)
        right, right_type = compile_contract_formula(operands[1], variables)
        return [nil, nil] unless left && right && left_type == :str && right_type == :str

        method_name = { "starts_with" => "startsWith", "ends_with" => "endsWith", "contains" => "contains" }.fetch(operator.to_s)
        ["(String.#{method_name} #{left} #{right} = true)", :prop]
      when "eq", "ne", "lt", "le", "gt", "ge", "and", "or", "implies"
        return [nil, nil] unless operands.is_a?(Array) && operands.length == 2

        left, left_type = compile_contract_formula(operands[0], variables)
        right, right_type = compile_contract_formula(operands[1], variables)
        return [nil, nil] unless left && right

        if %w[eq ne].include?(operator.to_s) && left_type == right_type && %i[int prop bool str].include?(left_type)
          symbol = operator.to_s == "eq" ? "=" : "≠"
        elsif %w[lt le gt ge].include?(operator.to_s) && left_type == :int && right_type == :int
          symbol = { "lt" => "<", "le" => "≤", "gt" => ">", "ge" => "≥" }.fetch(operator.to_s)
        elsif %w[and or implies].include?(operator.to_s) && %i[bool prop].include?(left_type) && %i[bool prop].include?(right_type)
          symbol = { "and" => "∧", "or" => "∨", "implies" => "→" }.fetch(operator.to_s)
          left = "(#{left} = true)" if left_type == :bool
          right = "(#{right} = true)" if right_type == :bool
        else
          return [nil, nil]
        end
        ["(#{left} #{symbol} #{right})", :prop]
      else
        [nil, nil]
      end
    end

    def render_contract_formula(node, nested: false)
      return nil unless node.is_a?(Hash)
      return nil unless node.keys.all? { |key| key.is_a?(String) }

      if node.key?("op")
        case node["op"].to_s
        when "not"
          return nil unless node.keys.sort == %w[arg op]

          inner = render_contract_formula(node["arg"], nested: true)
          return "not (#{inner})" if inner

          return nil
        when "or"
          return nil unless node.keys.sort == %w[left op right]

          left = render_contract_formula(node["left"], nested: true)
          right = render_contract_formula(node["right"], nested: true)
          return nil unless left && right

          rendered = "#{left} or #{right}"
          return nested ? "(#{rendered})" : rendered
        when "str_length"
          return nil unless node.keys.sort == %w[arg op]

          arg = render_contract_formula(node["arg"], nested: true)
          return arg ? "(#{arg}).length" : nil
        else
          return nil
        end
      end

      return nil unless node.keys.length == 1

      operator, operands = node.first
      case operator.to_s
      when "int"
        operands.to_s if operands.is_a?(Integer)
      when "str"
        contract_string_literal(operands)
      when "var"
        operands if operands.is_a?(String) && operands.match?(/\A[a-z][A-Za-z0-9_]*\z/)
      when "bool"
        operands.to_s if operands == true || operands == false
      when "bool_value"
        operands.to_s if operands == true || operands == false
      when "not"
        inner = render_contract_formula(operands, nested: true)
        "not (#{inner})" if inner
      when "add", "sub", "mul", "div", "eq", "ne", "lt", "le", "gt", "ge", "and", "or", "implies",
           "starts_with", "ends_with", "contains"
        return nil unless operands.is_a?(Array) && operands.length == 2

        left = render_contract_formula(operands[0], nested: true)
        right = render_contract_formula(operands[1], nested: true)
        return nil unless left && right

        symbol = {
          "add" => "+", "sub" => "-", "mul" => "*", "div" => "/", "eq" => "==", "ne" => "!=",
          "lt" => "<", "le" => "<=", "gt" => ">", "ge" => ">=", "and" => "and",
          "or" => "or", "implies" => "implies", "starts_with" => "starts_with",
          "ends_with" => "ends_with", "contains" => "contains"
        }.fetch(operator.to_s)
        rendered = "#{left} #{symbol} #{right}"
        nested ? "(#{rendered})" : rendered
      end
    end

    def strip_contract_formula_outer_parens(text)
      return text unless text.is_a?(String)

      result = text.strip
      loop do
        break unless result.start_with?("(") && result.end_with?(")")

        depth = 0
        in_string = false
        escaped = false
        enclosing = true
        result.each_char.with_index do |char, index|
          if in_string
            if escaped
              escaped = false
            elsif char == "\\"
              escaped = true
            elsif char == "\""
              in_string = false
            end
            next
          end
          case char
          when "\""
            in_string = true
          when "("
            depth += 1
          when ")"
            depth -= 1
            if depth.zero? && index < result.length - 1
              enclosing = false
              break
            end
          end
        end
        break unless enclosing && depth.zero? && !in_string

        result = result[1..-2].strip
      end
      result
    end

    def collect_contract_string_length_branches(node, branches = [])
      return branches unless node.is_a?(Hash)

      if node.key?("op")
        case node["op"].to_s
        when "not", "str_length"
          collect_contract_string_length_branches(node["arg"], branches)
        when "or"
          collect_contract_string_length_branches(node["left"], branches)
          collect_contract_string_length_branches(node["right"], branches)
        end
        return branches
      end
      return branches unless node.keys.length == 1

      operator, operands = node.first
      case operator.to_s
      when "starts_with", "ends_with", "contains"
        if operands.is_a?(Array) && operands.length == 2
          literal_operand = operands[1]
          if literal_operand.is_a?(Hash) && literal_operand.keys == ["str"] &&
             literal_operand["str"].is_a?(String)
            literal = contract_string_literal(literal_operand["str"])
            if literal
              theorem = {
                "starts_with" => "startsWith_implies_length_ge",
                "ends_with" => "endsWith_implies_length_ge",
                "contains" => "contains_implies_length_ge"
              }.fetch(operator.to_s)
              branches << " | exact_mod_cast Rails.CollectionAmbiguity.#{theorem} _ #{literal} h"
            end
          end
          operands.each { |operand| collect_contract_string_length_branches(operand, branches) }
        end
      when "not"
        collect_contract_string_length_branches(operands, branches)
      when "add", "sub", "mul", "div", "eq", "ne", "lt", "le", "gt", "ge", "and", "or", "implies"
        Array(operands).each { |operand| collect_contract_string_length_branches(operand, branches) } if operands.is_a?(Array)
      end
      branches
    end

    def contract_ne_symmetry_projection(left_ast, right_ast, path = "h")
      return nil unless left_ast.is_a?(Hash) && left_ast.keys.length == 1

      operator, operands = left_ast.first
      if operator.to_s == "and" && operands.is_a?(Array) && operands.length == 2
        contract_ne_symmetry_projection(operands[0], right_ast, "#{path}.1") ||
          contract_ne_symmetry_projection(operands[1], right_ast, "#{path}.2")
      elsif operator.to_s == "ne" && operands.is_a?(Array) && operands.length == 2 &&
            right_ast == { "ne" => operands.reverse }
        path
      end
    end

    def verify_contract_edge_implications(parent, child, graph_hash, repo_root: File.expand_path("../..", __dir__))
      context = graph_hash["formal_context"]
      variables = context.is_a?(Hash) ? context["variables"] : nil
      parent_formal = parent["formal"]
      child_formal = child["formal"]
      unless variables.is_a?(Hash) && variables.any? && variables.all? do |name, type|
        name.is_a?(String) && name.match?(/\A[a-z][A-Za-z0-9_]*\z/) && %w[Int Prop Bool String].include?(type)
      end && parent_formal.is_a?(Hash) && child_formal.is_a?(Hash)
        return { "status" => "unknown", "reason" => "formal_obligation_context_missing_or_unsupported" }
      end

      [[parent, "precondition"], [parent, "guarantee"], [parent, "conclusion"],
       [child, "precondition"], [child, "guarantee"], [child, "conclusion"]].each do |contract, field|
        rendered = render_contract_formula(contract.fetch("formal")[field])
        unless rendered &&
               strip_contract_formula_outer_parens(contract[field]) == strip_contract_formula_outer_parens(rendered)
          return { "status" => "unknown", "reason" => "formal_contract_text_binding_mismatch", "contract_id" => contract["id"],
                   "field" => field, "canonical_formal_text" => rendered }
        end
      end

      obligations = [
        ["parent_precondition_implies_child_requirement", parent_formal["precondition"], child_formal["precondition"]],
        ["child_guarantee_implies_parent_conclusion", child_formal["guarantee"], parent_formal["conclusion"]]
      ]
      needs_general_tactics = obligations.any? do |_name, left_ast, right_ast|
        left_ast != right_ast && !contract_ne_symmetry_projection(left_ast, right_ast)
      end
      has_operator = lambda do |ast, operators|
        case ast
        when Hash
          ast.any? do |operator, operands|
            operators.include?(operator.to_s) || has_operator.call(operands, operators)
          end
        when Array
          ast.any? { |operand| has_operator.call(operand, operators) }
        else
          false
        end
      end
      needs_string_ambiguity = obligations.any? do |_name, left_ast, right_ast|
        has_operator.call([left_ast, right_ast], %w[starts_with ends_with])
      end
      needs_collection_ambiguity = obligations.any? do |_name, left_ast, _right_ast|
        !collect_contract_string_length_branches(left_ast).empty?
      end
      lines = []
      if needs_general_tactics
        lines << "import Rails.StringAmbiguity" if needs_string_ambiguity
        lines << "import Rails.CollectionAmbiguity" if needs_collection_ambiguity
      end
      lines.concat(["", "set_option autoImplicit false", "#eval Lean.versionString", ""])
      quantified = variables.map { |name, type| "(#{name} : #{type})" }.join(" ")
      quantified_names = variables.keys.join(" ")
      obligations.each_with_index do |(name, left_ast, right_ast), index|
        left, left_type = compile_contract_formula(left_ast, variables)
        right, right_type = compile_contract_formula(right_ast, variables)
        unless left && right && left_type == :prop && right_type == :prop
          return { "status" => "unknown", "reason" => "formal_obligation_ast_unsupported", "obligation" => name }
        end
        length_branches = collect_contract_string_length_branches(left_ast)
        ne_symmetry_path = contract_ne_symmetry_projection(left_ast, right_ast)
        lines << "theorem #{name} : \u2200 #{quantified}, (#{left}) \u2192 (#{right}) := by"
        lines << "  intro #{quantified_names} h"
        if left_ast == right_ast
          lines << "  exact h"
        elsif ne_symmetry_path
          lines << "  exact Ne.symm #{ne_symmetry_path}"
        else
          search_branches = ["exact h", "omega"]
          if needs_string_ambiguity
            search_branches.concat([
              "exact Rails.StringAmbiguity.startsWith_implies_contains _ _ h",
              "exact Rails.StringAmbiguity.endsWith_implies_contains _ _ h",
              "refine Rails.StringAmbiguity.startsWith_subsumes_prefix _ _ ?_ _ h",
              "refine Rails.StringAmbiguity.endsWith_subsumes_suffix _ _ ?_ _ h"
            ])
          end
          search_branches.concat(length_branches.map { |branch| branch.delete_prefix(" | ") })
          search_branches << "simp_all"
          lines << "  first | #{search_branches.join(' | ')}"
          lines << "  all_goals decide +kernel"
        end
        lines << "#print axioms #{name}"
        lines << ""
      end
      source = lines.join("\n")
      stdout, stderr, process_status, timed_out = RSpecExpectationExtractor.capture_runtime(
        {}, "lake", "env", "lean", "--stdin", stdin_data: source, chdir: repo_root
      )
      return { "status" => "unknown", "reason" => "formal_obligation_check_timed_out", "timed_out" => true } if timed_out
      return { "status" => "unknown", "reason" => "formal_obligation_not_proved", "exit_code" => process_status.exitstatus,
               "source_sha256" => Digest::SHA256.hexdigest(source), "stdout" => stdout, "stderr" => stderr } unless process_status.success?

      lean_version = stdout.lines.find { |line| line.match?(/\A"[^"\r\n]+"\s*\z/) }
      return { "status" => "unknown", "reason" => "formal_obligation_lean_version_missing",
               "source_sha256" => Digest::SHA256.hexdigest(source), "stdout" => stdout } unless lean_version
      lean_version = JSON.parse(lean_version)

      dependencies = obligations.to_h do |name, _left, _right|
        line = stdout.lines.find { |entry| entry.include?("'#{name}'") }
        axioms = if line&.include?("does not depend on any axioms")
                   []
                 elsif line
                   match = line.match(/depends on axioms: \[([^\]]*)\]/)
                   match ? match[1].split(", ").reject(&:empty?) : nil
                 end
        [name, axioms]
      end
      forbidden_axioms = dependencies.values.compact.flatten.uniq - %w[propext Classical.choice Quot.sound]
      if dependencies.values.any?(&:nil?) || forbidden_axioms.any? || dependencies.values.flatten.include?("sorryAx")
        return { "status" => "unknown", "reason" => "formal_obligation_axiom_audit_failed",
                 "source_sha256" => Digest::SHA256.hexdigest(source), "axiom_dependencies" => dependencies,
                 "forbidden_axioms" => forbidden_axioms, "stdout" => stdout }
      end

      { "status" => "lean_checked", "command" => "lake env lean --stdin", "lean_version" => lean_version,
        "source_sha256" => Digest::SHA256.hexdigest(source), "theorem_names" => obligations.map(&:first),
        "axiom_dependencies" => dependencies, "lean_source" => source }
    rescue SystemCallError => error
      { "status" => "unknown", "reason" => "formal_obligation_runner_unavailable", "error_class" => error.class.name }
    end

    def validate_contract_formula_shape(node, path, errors)
      unless node.is_a?(Hash)
        errors << "#{path}: expected a typed AST object"
        return
      end
      if node.key?("op")
        unless node.keys.all? { |key| key.is_a?(String) }
          errors << "#{path}: expected string AST keys"
          return
        end
        operator = node["op"].to_s
        case operator
        when "not", "str_length"
          unless node.keys.sort == %w[arg op]
            errors << "#{path}.op.#{operator}: expected op and arg"
            return
          end
          validate_contract_formula_shape(node["arg"], "#{path}.arg", errors)
        when "or"
          unless node.keys.sort == %w[left op right]
            errors << "#{path}.op.or: expected op, left, and right"
            return
          end
          validate_contract_formula_shape(node["left"], "#{path}.left", errors)
          validate_contract_formula_shape(node["right"], "#{path}.right", errors)
        else
          errors << "#{path}: unsupported AST operator #{operator.inspect}"
        end
        return
      end
      unless node.keys.length == 1
        errors << "#{path}: expected a single-key typed AST object"
        return
      end
      operator, value = node.first
      case operator.to_s
      when "int"
        errors << "#{path}.int: expected integer" unless value.is_a?(Integer)
      when "var"
        errors << "#{path}.var: invalid identifier" unless value.is_a?(String) && value.match?(/\A[a-z][A-Za-z0-9_]*\z/)
      when "bool"
        errors << "#{path}.bool: expected boolean" unless value == true || value == false
      when "bool_value"
        errors << "#{path}.bool_value: expected boolean" unless value == true || value == false
      when "str"
        errors << "#{path}.str: expected string" unless value.is_a?(String)
      when "not"
        validate_contract_formula_shape(value, "#{path}.not", errors)
      when "add", "sub", "mul", "div", "eq", "ne", "lt", "le", "gt", "ge", "and", "or", "implies",
           "starts_with", "ends_with", "contains"
        unless value.is_a?(Array) && value.length == 2
          errors << "#{path}.#{operator}: expected a pair"
          return
        end
        value.each_with_index { |child, index| validate_contract_formula_shape(child, "#{path}.#{operator}[#{index}]", errors) }
      else
        errors << "#{path}: unsupported AST operator #{operator.inspect}"
      end
    end

    def validate_contract_graph_schema(graph)
      errors = []
      unless graph.is_a?(Hash)
        return ["contract graph must be an object"]
      end
      allowed_graph_fields = %w[schema_version kind root_id formal_context contracts edges]
      (graph.keys - allowed_graph_fields).each { |field| errors << "unexpected contract graph field #{field}" }
      errors << "schema_version must be #{CONTRACT_GRAPH_SCHEMA_VERSION}" unless graph["schema_version"] == CONTRACT_GRAPH_SCHEMA_VERSION
      errors << "kind must be #{CONTRACT_GRAPH_KIND}" unless graph["kind"] == CONTRACT_GRAPH_KIND
      errors << "root_id must be a nonempty string" unless graph["root_id"].is_a?(String) && !graph["root_id"].empty?

      context = graph["formal_context"]
      variables = context.is_a?(Hash) ? context["variables"] : nil
      unless variables.is_a?(Hash) && !variables.empty? && variables.all? do |name, type|
        name.is_a?(String) && name.match?(/\A[a-z][A-Za-z0-9_]*\z/) && %w[Int Prop Bool String].include?(type)
      end
        errors << "formal_context.variables must map valid identifiers to Int, Prop, Bool, or String"
      end

      contracts = graph["contracts"]
      unless contracts.is_a?(Array) && !contracts.empty?
        errors << "contracts must be a nonempty array"
      else
        contracts.each_with_index do |contract, index|
          path = "contracts[#{index}]"
          unless contract.is_a?(Hash)
            errors << "#{path} must be an object"
            next
          end
          %w[id version precondition guarantee conclusion].each do |field|
            errors << "#{path}.#{field} must be a nonempty string" unless contract[field].is_a?(String) && !contract[field].empty?
          end
          %w[db_changes external_side_effects].each do |field|
            entries = contract[field]
            errors << "#{path}.#{field} must be an array of nonempty strings" unless
              entries.is_a?(Array) && entries.all? { |entry| entry.is_a?(String) && !entry.empty? }
          end
          formal = contract["formal"]
          formal_fields = %w[precondition guarantee conclusion]
          if !formal.is_a?(Hash) || !formal_fields.all? { |field| formal.key?(field) } || !(formal.keys - formal_fields).empty?
            errors << "#{path}.formal must contain precondition, guarantee, and conclusion"
            next
          end
          %w[precondition guarantee conclusion].each do |field|
            validate_contract_formula_shape(formal[field], "#{path}.formal.#{field}", errors)
          end
          if contract.key?("evidence_binding")
            binding = contract["evidence_binding"]
            if !binding.is_a?(Hash)
              errors << "#{path}.evidence_binding must be an object"
            else
              allowed_binding_fields = %w[evidence_path evidence_sha256 framework source_sha256 source_root]
              unknown_binding_fields = binding.keys - allowed_binding_fields
              errors << "#{path}.evidence_binding has unexpected fields: #{unknown_binding_fields.join(', ')}" unless unknown_binding_fields.empty?
              unless binding["evidence_path"].is_a?(String) && !binding["evidence_path"].empty?
                errors << "#{path}.evidence_binding.evidence_path must be a nonempty string"
              end
              unless binding["evidence_sha256"].is_a?(String) && binding["evidence_sha256"].match?(HASH_PATTERN)
                errors << "#{path}.evidence_binding.evidence_sha256 must be a lowercase SHA-256"
              end
              unless %w[rspec minitest model_replay].include?(binding["framework"])
                errors << "#{path}.evidence_binding.framework must be rspec, minitest, or model_replay"
              end
              if binding.key?("source_sha256") &&
                 !(binding["source_sha256"].is_a?(String) && binding["source_sha256"].match?(HASH_PATTERN))
                errors << "#{path}.evidence_binding.source_sha256 must be a lowercase SHA-256"
              end
              if binding.key?("source_root") &&
                 !(binding["source_root"].is_a?(String) && !binding["source_root"].empty?)
                errors << "#{path}.evidence_binding.source_root must be a nonempty string"
              end
            end
          end
        end
      end

      edges = graph["edges"]
      unless edges.is_a?(Array)
        errors << "edges must be an array"
      else
        edges.each_with_index do |edge, index|
          path = "edges[#{index}]"
          unless edge.is_a?(Hash)
            errors << "#{path} must be an object"
            next
          end
          %w[parent child].each do |field|
            errors << "#{path}.#{field} must be a nonempty string" unless edge[field].is_a?(String) && !edge[field].empty?
          end
          digest = edge["child_contract_sha256"]
          errors << "#{path}.child_contract_sha256 must be a lowercase SHA-256" unless digest.is_a?(String) && digest.match?(HASH_PATTERN)
          dependencies = edge["unresolved_dependencies"]
          errors << "#{path}.unresolved_dependencies must be an array of nonempty strings" unless
            dependencies.is_a?(Array) && dependencies.all? { |dependency| dependency.is_a?(String) && !dependency.empty? }
        end
      end
      errors
    end

    def normalize_contract(raw, errors)
      unless raw.is_a?(Hash)
        errors << "contract must be an object"
        return nil
      end
      contract = stringify_keys_deep(raw)
      id = contract["id"].to_s.strip
      errors << "contract needs an id" if id.empty?
      %w[version precondition guarantee conclusion].each do |key|
        errors << "contract #{id} needs #{key}" if contract[key].to_s.strip.empty?
      end
      %w[db_changes external_side_effects].each do |key|
        if !contract.key?(key)
          errors << "contract #{id} needs explicit #{key} declaration"
        elsif !contract[key].is_a?(Array)
          errors << "contract #{id} #{key} must be an array"
        else
          contract[key].each_with_index do |entry, index|
            errors << "contract #{id} #{key} entry #{index} is empty" if entry.nil? || entry.to_s.strip.empty?
          end
        end
      end
      normalized = {
        "id" => id,
        "version" => contract["version"].to_s,
        "precondition" => contract["precondition"].to_s,
        "guarantee" => contract["guarantee"].to_s,
        "conclusion" => contract["conclusion"].to_s,
        "db_changes" => Array(contract["db_changes"]).map(&:to_s),
        "external_side_effects" => Array(contract["external_side_effects"]).map(&:to_s)
      }
      %w[approval proof execution formal evidence_binding].each do |key|
        normalized[key] = contract[key] if contract.key?(key)
      end
      normalized
    end

    def contract_sha256(contract)
      errors = []
      normalized = normalize_contract(contract, errors)
      Digest::SHA256.hexdigest(JSON.generate(deep_sort_keys(normalized)))
    end

    def contracts_under_root(graph, root_id: nil, max_depth: nil)
      source = stringify_keys_deep(graph)
      contracts = Array(source["contracts"])
      edges = Array(source["edges"])
      root = root_id || source["root_id"] || contracts.first&.dig("id")
      return { "root_id" => nil, "contracts" => [], "paths" => [], "truncated" => false, "cycle_detected" => false, "unknown_root" => true } if root.nil?

      by_id = contracts.each_with_object({}) do |contract, memo|
        next unless contract.is_a?(Hash)

        memo[contract["id"].to_s] = contract
      end
      children = Hash.new { |hash, key| hash[key] = [] }
      edges.each do |edge|
        next unless edge.is_a?(Hash)

        parent = edge["parent"].to_s
        child = edge["child"].to_s
        children[parent] << child unless child.empty?
      end
      children.each_value(&:uniq!)

      nodes = []
      paths = []
      truncated = false
      cycle_detected = false
      walk = lambda do |id, depth, path|
        if path.include?(id)
          cycle_detected = true
          return
        end
        nodes << id if by_id.key?(id)
        paths << (path + [id])
        if max_depth && depth >= max_depth && !children[id].empty?
          truncated = true
          return
        end
        children[id].each { |child| walk.call(child, depth + 1, path + [id]) }
      end
      walk.call(root.to_s, 0, [])
      {
        "root_id" => root.to_s,
        "contracts" => by_id.values_at(*nodes.uniq),
        "paths" => paths,
        "truncated" => truncated,
        "cycle_detected" => cycle_detected,
        "unknown_root" => !by_id.key?(root.to_s)
      }
    end

    def resolve_contract_evidence_path(evidence_path, repo_root)
      return nil unless evidence_path.is_a?(String) && !evidence_path.empty?
      return nil if evidence_path.include?("\u0000")

      if repo_root.nil?
        File.expand_path(evidence_path)
      else
        root = File.expand_path(repo_root.to_s)
        expanded = File.expand_path(evidence_path, root)
        prefix = root.end_with?(File::SEPARATOR) ? root : "#{root}#{File::SEPARATOR}"
        return nil unless expanded == root || expanded.start_with?(prefix)

        expanded
      end
    rescue ArgumentError
      nil
    end

    def verify_evidence_binding_integrity(binding, resolved_path, repo_root)
      framework = binding.is_a?(Hash) ? binding["framework"] : nil
      root = repo_root || File.expand_path("../..", __dir__)
      case framework
      when "rspec"
        require_relative "../../tools/verify_rspec_expectation_evidence"
        result = ::RSpecEvidenceVerifier.new(evidence_path: resolved_path, repo_root: root).verify
        { "valid" => result["valid"] == true, "errors" => Array(result["errors"]) }
      when "minitest"
        require_relative "../../tools/verify_rspec_expectation_evidence"
        result = ::MinitestEvidenceVerifier.new(evidence_path: resolved_path, repo_root: root).verify
        { "valid" => result["valid"] == true, "errors" => Array(result["errors"]) }
      when "model_replay"
        verify_model_replay_evidence_integrity(binding, resolved_path, repo_root)
      else
        { "valid" => false, "errors" => ["unsupported_framework:#{framework}"] }
      end
    rescue StandardError => error
      { "valid" => false, "errors" => ["evidence_verifier_error:#{error.class.name}"] }
    end

    def verify_model_replay_evidence_integrity(binding, resolved_path, repo_root)
      require_relative "runtime_source_manifest"
      has_source_root = binding.is_a?(Hash) && binding.key?("source_root")
      raw_source_root = has_source_root ? binding["source_root"] : repo_root
      unless raw_source_root.is_a?(String) && !raw_source_root.strip.empty?
        return { "valid" => false, "errors" => ["source_root_missing"] }
      end

      source_root = if has_source_root && repo_root
                      resolved = resolve_contract_evidence_path(raw_source_root, repo_root)
                      return { "valid" => false, "errors" => ["source_root_outside_repo_root"] } if resolved.nil?

                      resolved
                    else
                      File.expand_path(raw_source_root)
                    end
      return { "valid" => false, "errors" => ["source_root_missing"] } unless File.directory?(source_root)

      if repo_root
        root_expanded = File.expand_path(repo_root.to_s)
        if File.directory?(root_expanded)
          begin
            root_real = File.realpath(root_expanded)
            source_real = File.realpath(source_root)
          rescue SystemCallError, ArgumentError
            return { "valid" => false, "errors" => ["source_root_outside_repo_root"] }
          end
          prefix = root_real.end_with?(File::SEPARATOR) ? root_real : "#{root_real}#{File::SEPARATOR}"
          unless source_real == root_real || source_real.start_with?(prefix)
            return { "valid" => false, "errors" => ["source_root_outside_repo_root"] }
          end
        end
      end

      report = JSON.parse(File.read(resolved_path, encoding: "utf-8"))
      replay_tool = File.expand_path("../../tools/replay_model_rules.rb", __dir__)
      replay_library = File.expand_path("active_record_rule_replay.rb", __dir__)
      verification = RailsFormal::RuntimeSourceManifest.verify_report(
        report, root: File.realpath(source_root), replay_tool: replay_tool, replay_library: replay_library
      )
      errors = Array(verification["errors"]).dup
      if binding.is_a?(Hash) && binding.key?("source_sha256") && !binding["source_sha256"].nil?
        provenance = report.is_a?(Hash) ? report["runtime_evidence_provenance"] : nil
        actual_source_sha256 = provenance.is_a?(Hash) ? provenance["application_source_manifest_sha256"] : nil
        if actual_source_sha256.nil? || actual_source_sha256 != binding["source_sha256"]
          errors << "source_sha256_mismatch"
        end
      end
      valid = verification["status"] == "provenance_verified" && errors.empty?
      if !valid && errors.empty?
        errors = ["#{verification['status'] || 'invalid'}_model_replay_evidence"]
      end
      { "valid" => valid, "errors" => errors }
    rescue SystemCallError, JSON::ParserError, EncodingError, ArgumentError => error
      { "valid" => false, "errors" => [error.class.name] }
    end

    def verify_contract_graph(graph, current_digests: {}, evidence_digests: {}, repo_root: nil, verify_evidence_integrity: false)
      hard_errors = []
      unknown_errors = []
      stale_errors = []
      unlisted_effects = []
      unresolved_rows = []
      current_digest_map = {}
      if current_digests.is_a?(Hash)
        current_digests.each do |raw_id, digest|
          id = raw_id.to_s
          hard_errors << "current digest keys collide after string normalization: #{id}" if current_digest_map.key?(id)
          unless digest.is_a?(String) && digest.match?(HASH_PATTERN)
            hard_errors << "current digest for #{id.inspect} must be a lowercase SHA-256"
            next
          end
          current_digest_map[id] = digest
        end
      else
        hard_errors << "current_digests must be an object"
      end
      evidence_digest_map = {}
      if evidence_digests.is_a?(Hash)
        evidence_digests.each { |raw_id, digest| evidence_digest_map[raw_id.to_s] = digest }
      else
        hard_errors << "evidence_digests must be an object"
      end
      graph_hash = graph.is_a?(Hash) ? stringify_keys_deep(graph) : {}
      unless graph.is_a?(Hash)
        return {
          "schema_version" => CONTRACT_GRAPH_SCHEMA_VERSION,
          "kind" => CONTRACT_GRAPH_REPORT_KIND,
          "status" => "invalid",
          "valid" => false,
          "proof_scope" => "declared_contract_implications_only",
          "runtime_semantic_binding" => "unknown",
          "evidence_binding_status" => "unbound_declared_ast_only",
          "evidence_verifier_results" => {},
          "stale_evidence_nodes" => [],
          "schema_valid" => false,
          "schema_errors" => ["contract graph must be an object"],
          "errors" => ["contract graph must be an object"],
          "hard_errors" => ["contract graph must be an object"],
          "unknown_proof_search" => [],
          "unlisted_side_effects" => [],
          "stale_children" => [],
          "invalidated_parents" => [],
          "unresolved_dependencies" => []
        }
      end

      schema_errors = validate_contract_graph_schema(graph_hash)
      hard_errors.concat(schema_errors)
      hard_errors << "unsupported contract graph schema_version" unless graph_hash["schema_version"] == CONTRACT_GRAPH_SCHEMA_VERSION
      hard_errors << "unexpected contract graph kind #{graph_hash['kind'].inspect}" unless graph_hash["kind"] == CONTRACT_GRAPH_KIND

      contracts_raw = graph_hash["contracts"]
      contracts = []
      if !contracts_raw.is_a?(Array) || contracts_raw.empty?
        hard_errors << "contract graph needs a nonempty contracts array"
      else
        contracts_raw.each do |raw|
          normalized = normalize_contract(raw, hard_errors)
          contracts << normalized if normalized
        end
      end
      ids = contracts.map { |contract| contract["id"] }
      duplicates = ids.tally.select { |_id, count| count > 1 }.keys
      hard_errors << "duplicate contract ids: #{duplicates.join(', ')}" unless duplicates.empty?
      by_id = contracts.to_h { |contract| [contract["id"], contract] }
      unknown_current_ids = current_digest_map.keys - by_id.keys
      hard_errors << "current digests reference unknown contracts: #{unknown_current_ids.sort.join(', ')}" unless unknown_current_ids.empty?

      if by_id.size != contracts.size
        hard_errors << "contract ids must be unique"
      end

      digest_by_id = contracts.to_h { |contract| [contract["id"], contract_sha256(contract)] }
      edges_raw = graph_hash["edges"]
      edges = []
      if !edges_raw.is_a?(Array)
        hard_errors << "contract graph edges must be an array"
      else
        recorded_digests = {}
        edges_raw.each_with_index do |raw_edge, index|
          if !raw_edge.is_a?(Hash)
            hard_errors << "edge #{index} must be an object"
            next
          end
          edge = stringify_keys_deep(raw_edge)
          parent_id = edge["parent"].to_s
          child_id = edge["child"].to_s
          hard_errors << "edge #{index} needs parent" if parent_id.empty?
          hard_errors << "edge #{index} needs child" if child_id.empty?
          hard_errors << "edge #{index} self references contract #{parent_id}" if !parent_id.empty? && parent_id == child_id
          hard_errors << "edge #{index} references unknown parent #{parent_id.inspect}" unless by_id.key?(parent_id)
          hard_errors << "edge #{index} references unknown child #{child_id.inspect}" unless by_id.key?(child_id)
          next unless by_id.key?(parent_id) && by_id.key?(child_id)

          parent = by_id.fetch(parent_id)
          child = by_id.fetch(child_id)
          implication_verification = verify_contract_edge_implications(parent, child, graph_hash)
          precond_status = implication_verification["status"] == "lean_checked" ? true : :unknown
          conclusion_status = implication_verification["status"] == "lean_checked" ? true : :unknown
          precond_ok = precond_status == true
          conclusion_ok = conclusion_status == true
          if precond_status == false
            hard_errors << "parent_precondition_does_not_imply_child_requirement:#{parent_id}->#{child_id}"
          elsif precond_status == :unknown
            unknown_errors << "proof_search_unknown_parent_precondition_implies_child_requirement:#{parent_id}->#{child_id}"
          end
          if conclusion_status == false
            hard_errors << "child_guarantee_does_not_imply_parent_conclusion:#{parent_id}->#{child_id}"
          elsif conclusion_status == :unknown
            unknown_errors << "proof_search_unknown_child_guarantee_implies_parent_conclusion:#{parent_id}->#{child_id}"
          end

          parent_effects = (parent["db_changes"] + parent["external_side_effects"]).uniq
          child_effects = (child["db_changes"] + child["external_side_effects"]).uniq
          (child_effects - parent_effects).each do |effect|
            unlisted_effects << { "parent" => parent_id, "child" => child_id, "effect" => effect }
            hard_errors << "unlisted_side_effect:#{parent_id}->#{child_id}:#{effect}"
          end

          dependencies = Array(edge["unresolved_dependencies"]).map(&:to_s).reject(&:empty?)
          dependencies.each do |dependency|
            unresolved_rows << { "parent" => parent_id, "child" => child_id, "dependency" => dependency }
            hard_errors << "unresolved_dependency:#{parent_id}->#{child_id}:#{dependency}"
          end

          recorded = edge["child_contract_sha256"].to_s
          unless recorded.match?(HASH_PATTERN)
            hard_errors << "edge #{parent_id}->#{child_id} needs child_contract_sha256"
          end
          current = current_digest_map[child_id] || (recorded_digests[child_id] ||= digest_by_id.fetch(child_id))
          if recorded.match?(HASH_PATTERN) && recorded != current
            stale_errors << {
              "parent" => parent_id,
              "child" => child_id,
              "recorded_child_contract_sha256" => recorded,
              "current_child_contract_sha256" => current
            }
          end
          recorded_digests[child_id] = current unless current.nil?
          edges << {
            "id" => edge["id"] || "#{parent_id}->#{child_id}",
            "parent" => parent_id,
            "child" => child_id,
            "proof_scope" => "declared_contract_implications_only",
            "runtime_semantic_binding" => "unknown",
            "parent_precondition_implies_child_requirement" => precond_status == :unknown ? "unknown" : precond_status,
            "child_guarantee_implies_parent_conclusion" => conclusion_status == :unknown ? "unknown" : conclusion_status,
            "precondition_satisfied" => precond_ok,
            "postcondition_implies" => conclusion_ok,
            "implication_verification" => implication_verification,
            "child_contract_sha256" => recorded,
            "current_child_contract_sha256" => current,
            "unresolved_dependencies" => dependencies
          }
        end
      end

      cycle_adjacency = Hash.new { |hash, key| hash[key] = [] }
      Array(graph_hash["edges"]).each do |raw_edge|
        next unless raw_edge.is_a?(Hash)

        edge = stringify_keys_deep(raw_edge)
        parent_id = edge["parent"].to_s
        child_id = edge["child"].to_s
        next if parent_id.empty? || child_id.empty? || parent_id == child_id

        cycle_adjacency[parent_id] << child_id
      end
      stale_evidence_nodes = []
      evidence_verifier_results = {}
      contracts.each do |contract|
        next unless contract.key?("evidence_binding")

        node_id = contract["id"]
        binding = contract["evidence_binding"]
        binding_digest = binding.is_a?(Hash) ? binding["evidence_sha256"] : nil
        valid_binding_digest = binding_digest.is_a?(String) && binding_digest.match?(HASH_PATTERN)
        actual_digest = evidence_digest_map[node_id]
        resolved_path = nil
        if binding.is_a?(Hash)
          resolved = resolve_contract_evidence_path(binding["evidence_path"], repo_root)
          if resolved && File.file?(resolved)
            resolved_path = resolved
            if actual_digest.nil?
              begin
                actual_digest = Digest::SHA256.file(resolved).hexdigest
              rescue SystemCallError, IOError
                actual_digest = nil
              end
            end
          end
        end
        fresh = valid_binding_digest && actual_digest.is_a?(String) && actual_digest == binding_digest
        unless fresh
          stale_evidence_nodes << node_id
          hard_errors << "evidence_binding_stale:#{node_id}"
          next
        end
        next unless verify_evidence_integrity == true

        framework = binding.is_a?(Hash) ? binding["framework"] : nil
        unless resolved_path
          evidence_verifier_results[node_id] = {
            "framework" => framework,
            "valid" => false,
            "errors" => ["evidence_integrity_file_missing"]
          }
          stale_evidence_nodes << node_id
          hard_errors << "evidence_integrity_file_missing:#{node_id}"
          next
        end

        verification = verify_evidence_binding_integrity(binding, resolved_path, repo_root)
        evidence_verifier_results[node_id] = {
          "framework" => framework,
          "valid" => verification["valid"],
          "errors" => verification["errors"]
        }
        next if verification["valid"] == true

        stale_evidence_nodes << node_id
        hard_errors << "evidence_integrity_failed:#{node_id}"
      end
      stale_evidence_nodes.uniq!

      cycle_adjacency.each_value(&:uniq!)
      cycle_nodes = (cycle_adjacency.keys + cycle_adjacency.values.flatten).uniq
      cycle_state = {}
      cycle_stack = []
      edge_cycles = []
      detect_cycle = lambda do |node|
        cycle_state[node] = :visiting
        cycle_stack << node
        cycle_adjacency[node].each do |child|
          if cycle_state[child] == :visiting
            start = cycle_stack.index(child)
            cycle = cycle_stack[start..] + [child]
            edge_cycles << cycle if cycle.length >= 3
          elsif !cycle_state.key?(child)
            detect_cycle.call(child)
          end
        end
        cycle_stack.pop
        cycle_state[node] = :done
      end
      cycle_nodes.each { |node| detect_cycle.call(node) unless cycle_state.key?(node) }
      edge_cycles.uniq!
      edge_cycles.each { |cycle| hard_errors << "contract_graph_cycle_detected:#{cycle.join('->')}" }

      stale_children = stale_errors.map { |row| row["child"] }.uniq
      invalidated = []
      frontier = (stale_children + stale_evidence_nodes).uniq
      until frontier.empty?
        current = frontier.shift
        edges.each do |edge|
          next unless edge["child"] == current
          next if invalidated.include?(edge["parent"])

          invalidated << edge["parent"]
          frontier << edge["parent"] unless frontier.include?(edge["parent"])
        end
      end
      invalidated.sort!

      stale_errors.each { |row| hard_errors << "child_contract_changed:#{row['child']}" }

      traversal = contracts_under_root(graph_hash, root_id: graph_hash["root_id"])
      hard_errors << "contract graph root is unknown" if traversal["unknown_root"]
      hard_errors << "contract graph contains a cycle" if traversal["cycle_detected"]
      cycle_detected = traversal["cycle_detected"] || !edge_cycles.empty?
      reachable_ids = Array(traversal["contracts"]).filter_map { |contract| contract["id"] }.uniq
      unreachable_ids = contracts.map { |contract| contract["id"] } - reachable_ids
      unless unreachable_ids.empty?
        hard_errors << "contracts are unreachable from root: #{unreachable_ids.sort.join(', ')}"
      end
      non_staleness_hard_errors = hard_errors.reject do |error|
        error.start_with?("child_contract_changed:") ||
          error.start_with?("evidence_binding_stale:") ||
          error.start_with?("evidence_integrity_failed:") ||
          error.start_with?("evidence_integrity_file_missing:")
      end

      edge_lookup = Hash.new { |hash, key| hash[key] = [] }
      chain_children = Hash.new { |hash, key| hash[key] = [] }
      edges.each do |edge|
        edge_lookup[[edge["parent"], edge["child"]]] << edge
        chain_children[edge["parent"]] << edge["child"]
      end
      chain_children.each_value(&:uniq!)
      chain_paths = []
      verified_chain_edge_ids = []
      chain_root = traversal["root_id"] || graph_hash["root_id"].to_s
      walk_chain = lambda do |id, path|
        return if path.include?(id)

        next_path = path + [id]
        children = chain_children[id]
        if children.empty?
          next if next_path.length < 2

          pairs = next_path.each_cons(2).to_a
          pair_edges = pairs.map { |pair| edge_lookup[pair] }
          verified = pairs.length == pair_edges.length && pair_edges.all? do |candidates|
            candidates.any? && candidates.all? do |edge|
              edge.dig("implication_verification", "status") == "lean_checked" &&
                edge["child_contract_sha256"] == edge["current_child_contract_sha256"] &&
                Array(edge["unresolved_dependencies"]).empty? &&
                !stale_evidence_nodes.include?(edge["parent"]) &&
                !stale_evidence_nodes.include?(edge["child"])
            end
          end
          if verified
            chain_paths << next_path
            verified_chain_edge_ids.concat(pair_edges.flat_map { |candidates| candidates.map { |edge| edge["id"] } })
          end
        else
          children.each { |child| walk_chain.call(child, next_path) }
        end
      end
      walk_chain.call(chain_root, []) unless chain_root.empty?
      chain_paths.uniq!
      verified_chain_edge_ids.uniq!

      status =
        if !non_staleness_hard_errors.empty?
          "invalid"
        elsif !stale_errors.empty? || !stale_evidence_nodes.empty?
          "evidence_stale"
        elsif !unknown_errors.empty?
          "proof_search_unknown"
        else
          "verified"
        end
      declared_evidence_count = contracts.count { |contract| contract.key?("evidence_binding") }
      all_nodes_verifier_checked = verify_evidence_integrity == true &&
                                   !contracts.empty? &&
                                   declared_evidence_count == contracts.length &&
                                   stale_evidence_nodes.empty? &&
                                   evidence_verifier_results.length == contracts.length &&
                                   evidence_verifier_results.values.all? { |row| row["valid"] == true }
      evidence_binding_status =
        if !stale_evidence_nodes.empty?
          "stale"
        elsif declared_evidence_count.zero?
          "unbound_declared_ast_only"
        elsif all_nodes_verifier_checked
          "all_nodes_verifier_checked"
        elsif declared_evidence_count == contracts.length
          "all_nodes_digest_bound"
        else
          "partial_digest_bound"
        end
      runtime_semantic_binding =
        if evidence_binding_status == "all_nodes_verifier_checked"
          "verifier_checked_evidence_not_full_semantic_proof"
        elsif evidence_binding_status == "all_nodes_digest_bound"
          "digest_bound_evidence_checked_not_semantically_proved"
        else
          "unknown"
        end
      all_errors = hard_errors + unknown_errors
      execution_evidence = contracts.filter_map do |contract|
        next unless contract.key?("execution")

        execution = contract["execution"]
        {
          "contract_id" => contract["id"],
          "declared_status" => (execution["status"] if execution.is_a?(Hash)),
          "verification_status" => "not_revalidated",
          "formal_binding" => "unknown"
        }
      end
      {
        "schema_version" => CONTRACT_GRAPH_SCHEMA_VERSION,
        "kind" => CONTRACT_GRAPH_REPORT_KIND,
        "status" => status,
        "valid" => status == "verified",
        "proof_scope" => "declared_contract_implications_only",
        "runtime_semantic_binding" => runtime_semantic_binding,
        "evidence_binding_status" => evidence_binding_status,
        "evidence_verifier_results" => evidence_verifier_results,
        "stale_evidence_nodes" => stale_evidence_nodes,
        "execution_evidence" => execution_evidence,
        "schema_valid" => schema_errors.empty?,
        "schema_errors" => schema_errors,
        "errors" => all_errors,
        "hard_errors" => hard_errors,
        "unknown_proof_search" => unknown_errors,
        "unlisted_side_effects" => unlisted_effects,
        "stale_children" => stale_errors,
        "invalidated_parents" => invalidated,
        "unresolved_dependencies" => unresolved_rows,
        "root_id" => traversal["root_id"] || graph_hash["root_id"],
        "contracts" => contracts,
        "edges" => edges,
        "reachable_paths" => traversal["paths"],
        "chain_paths" => chain_paths,
        "verified_chain_edge_ids" => verified_chain_edge_ids,
        "cycle_detected" => cycle_detected,
        "unreachable_contract_ids" => unreachable_ids.sort,
        "side_effect_scope" => {
          "db_changes_by_contract" => contracts.to_h { |contract| [contract["id"], contract["db_changes"]] },
          "external_side_effects_by_contract" => contracts.to_h { |contract| [contract["id"], contract["external_side_effects"]] }
        }
      }
    end

    # Composes callee contract into caller contract without silently dropping unresolved dependencies.
    def compose_contracts(caller_precond_implies_callee:, callee_postcond_implies_caller_need:, unresolved_dependencies: [])
      deps = Array(unresolved_dependencies)
      composed_ok = !!(caller_precond_implies_callee && callee_postcond_implies_caller_need && deps.empty?)
      {
        "composed_verified" => composed_ok,
        "caller_precond_implies_callee" => !!caller_precond_implies_callee,
        "callee_postcond_implies_caller_need" => !!callee_postcond_implies_caller_need,
        "unresolved_dependencies" => deps
      }
    end

    def build_response(status:, answer:, guarantee_scope:, evidence:, out_of_scope:, minimal_check_needed:, extra: {})
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "status" => status,
        "status_label_ja" => STATUS_LABELS_JA.fetch(status),
        "answer" => answer,
        "guarantee_scope" => guarantee_scope,
        "evidence" => evidence,
        "out_of_scope" => out_of_scope,
        "minimal_check_needed" => minimal_check_needed
      }.merge(extra)
    end
  end
end
