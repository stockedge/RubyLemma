# frozen_string_literal: true

require "digest"
require "json"
require "pathname"
require_relative "policy_expression"
require_relative "policy_expression_backends"
require_relative "policy_certificate"
require_relative "policy_composition"
require_relative "external_verification"
require_relative "proof_carrying"
require_relative "shared_misconception"
require_relative "verification_portfolio"
require_relative "generated/gap_178_claim_checker"

module RailsFormal
  # Issue #178 (GAP.178.1 / GAP.178.2): soundness-gap rejection mapping,
  # pinned independent negative catalog replay, and non-vacuity/non-triviality
  # machine checks.
  #
  # The verifier reuses the existing AXON-01/AXON-02, USAP-18, ProofCarrying,
  # SharedMisconception, VerificationPortfolio, and PolicyExpressionBackends
  # implementations instead of reimplementing their checkers.  The pinned
  # negative catalog is managed separately from target PR expectation changes:
  # its expected verdicts live in the catalog and the catalog digest must match
  # an independently supplied SHA-256 anchor.  Target-PR expectation overrides
  # are explicitly ignored during old-negative replay.
  module Gap178Verifier
    PC = PolicyCertificate
    COMP = PolicyComposition
    EV = ExternalVerification
    PWC = ProofCarrying
    VP = VerificationPortfolio
    SM = SharedMisconception
    PE = PolicyExpression
    PEB = PolicyExpressionBackends

    REPOSITORY_ROOT = File.expand_path("../..", __dir__)
    SCHEMA_VERSION = 1
    ISSUE_ID = 178
    WORK_IDS = %w[GAP.178.1 GAP.178.2].freeze
    MAPPING_KIND = "rails_formal_gap_178_rejection_mapping"
    CATALOG_KIND = "rails_formal_gap_178_independent_negative_catalog"
    REPORT_KIND = "rails_formal_gap_178_verification_report"
    MAPPING_ID = "GAP.178.1"
    CATALOG_ID = "gap_178_pinned_independent_negative_catalog_v1"
    ISSUES = [52, 53, 64, 66, 67, 179, 206, 207].freeze
    DEFAULT_MAPPING_PATH = "rails_formal/gap_178/rejection_mapping.json"
    DEFAULT_CATALOG_PATH = "rails_formal/gap_178/independent_negative_catalog.json"
    LEAN_MODULE_PATH = "Rails/SoundnessGap178.lean"
    LEAN_SOUNDNESS_THEOREM = "Rails.SoundnessGap178.checkClaim_sound"
    LEAN_POSITIVE_THEOREM = "Rails.SoundnessGap178.positive_reference_accepted"
    LEAN_TRIVIAL_CHECKER_THEOREM = "Rails.SoundnessGap178.always_rejecting_checker_disqualified"
    STANDARD_AXIOMS = PC::STANDARD_AXIOMS
    HASH_PATTERN = /\A[0-9a-f]{64}\z/

    REQUIRED_NEGATIVE_CLASSES = %w[
      same_name_different_proposition
      unsatisfiable_premise
      both_sides_none
      unchecked_external_proof
      upstream_dependency_swap
      empty_domain_or_evidence
      unknown_timeout_unverified
    ].freeze
    CATALOG_CLASSES = (REQUIRED_NEGATIVE_CLASSES + %w[
      self_declared_guarantee
      rule_or_reference_mismatch
      finite_evidence_only
      intermediate_binding_mismatch
      observation_drop
      reverse_refinement
      unresolved_assumption
      nonzero_external_checker
    ]).uniq.freeze

    SOUNDNESS_PREMISES = %w[
      proposition_name_matches
      proposition_digest_matches
      premise_satisfiable
      normal_bool_observation_witness
      observation_map_complete
      external_certificate_present_and_checked
      assumptions_closed
      derivation_rule_binding_matches
      kernel_proof_basis
      dependency_digest_matches
      equivalence_claim_justified
      nonempty_domain_and_evidence
      verification_status_verified
    ].freeze

    TYPES = { "a" => "bool", "b" => "bool" }.freeze

    # Filled with the independently pinned digest of
    # rails_formal/gap_178/independent_negative_catalog.json.
    PINNED_CATALOG_SHA256 = "cd16cf33aff91f6f8681714e1c3f9554c09f9ce1af52c4557bb76bc36449f2e9"

    class CheckError < StandardError
      attr_reader :reason

      def initialize(reason, detail)
        @reason = reason
        super(detail)
      end
    end

    module_function

    # ---- Shared JSON/schema helpers -------------------------------------------------------

    def canonical_json(value)
      PC.canonical_json(value)
    end

    def digest_json(value)
      PC.digest_json(value)
    end

    def sha256_text(text)
      Digest::SHA256.hexdigest(text.to_s)
    end

    def validate_object!(value, allowed_keys:, required_keys:, context:)
      PC.validate_object!(value, allowed_keys: allowed_keys,
                                 required_keys: required_keys, context: context)
    rescue PC::CheckError => error
      raise CheckError.new(error.reason, error.message)
    end

    def require_string!(value, context)
      unless value.is_a?(String) && !value.strip.empty?
        raise CheckError.new("invalid_schema", "#{context} must be a non-empty string")
      end
      value
    end

    def require_sha256!(value, context)
      unless value.is_a?(String) && value.match?(HASH_PATTERN)
        raise CheckError.new("invalid_schema", "#{context} must be a SHA-256 hex digest")
      end
      value
    end

    def require_string_array!(value, context, allow_empty: false)
      unless value.is_a?(Array) && (allow_empty || !value.empty?) &&
             value.all? { |entry| entry.is_a?(String) && !entry.strip.empty? }
        raise CheckError.new("invalid_schema", "#{context} must be a non-empty string array")
      end
      value
    end

    def load_json(path, label)
      raise CheckError.new("missing_file", "#{label} not found: #{path}") unless File.file?(path)

      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise CheckError.new("invalid_json", "#{label} is invalid JSON: #{error.message}")
    end

    def rejected(reason, detail, extra: {})
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "status" => "rejected",
        "reason" => reason,
        "detail" => detail
      }.merge(extra)
    end

    def repository_file!(root, relative, label)
      raise CheckError.new("invalid_schema", "#{label} must be a non-empty relative path") unless
        relative.is_a?(String) && !relative.empty?
      normalized = relative.tr("\\", "/")
      if normalized.start_with?("/") || normalized.match?(/\A[A-Za-z]:\//) ||
         normalized.split("/").include?("..")
        raise CheckError.new("invalid_schema", "#{label} escapes the repository: #{relative.inspect}")
      end

      absolute = File.expand_path(normalized, root)
      unless absolute == File.expand_path(root) || absolute.start_with?("#{File.expand_path(root)}/")
        raise CheckError.new("invalid_schema", "#{label} escapes the repository: #{relative.inspect}")
      end
      raise CheckError.new("missing_file", "#{label} not found: #{relative}") unless File.file?(absolute)

      absolute
    end

    # ---- GAP.178.1 rejection mapping -----------------------------------------------------

    def validate_mapping_shape!(document, root:, catalog_document: nil)
      root = File.expand_path(root)
      validate_object!(
        document,
        allowed_keys: %w[schema_version kind issue_id mapping_id work_id issues soundness_theorem
                         soundness_premises entries],
        required_keys: %w[schema_version kind issue_id mapping_id work_id soundness_theorem
                          soundness_premises entries],
        context: "rejection_mapping"
      )
      unless document["schema_version"] == SCHEMA_VERSION
        raise CheckError.new("unsupported_schema_version", "mapping.schema_version must be 1")
      end
      unless document["kind"] == MAPPING_KIND
        raise CheckError.new("invalid_schema", "mapping.kind must be #{MAPPING_KIND.inspect}")
      end
      unless document["issue_id"] == ISSUE_ID && document["mapping_id"] == MAPPING_ID &&
             document["work_id"] == MAPPING_ID
        raise CheckError.new("invalid_schema", "mapping must bind issue 178 / work GAP.178.1")
      end
      issues = document["issues"]
      unless issues.is_a?(Array) && issues.sort == ISSUES.sort && issues.uniq == issues
        raise CheckError.new("missing_issue_coverage",
                             "mapping.issues must equal #{ISSUES.inspect}")
      end
      unless document["soundness_theorem"] == LEAN_SOUNDNESS_THEOREM
        raise CheckError.new("unknown_soundness_theorem",
                             "mapping.soundness_theorem must be #{LEAN_SOUNDNESS_THEOREM.inspect}")
      end
      premises = require_string_array!(document["soundness_premises"],
                                       "mapping.soundness_premises")
      unless premises.uniq.sort == SOUNDNESS_PREMISES.sort
        raise CheckError.new("soundness_premise_mismatch",
                             "mapping.soundness_premises must equal the Lean soundnessPremises list")
      end

      lean_absolute = repository_file!(root, LEAN_MODULE_PATH, "Lean soundness module")
      lean_source = File.read(lean_absolute, encoding: "utf-8")
      unless lean_source.match?(/\btheorem\s+checkClaim_sound\b/)
        raise CheckError.new("missing_soundness_theorem",
                             "Lean module does not declare theorem checkClaim_sound")
      end
      unless lean_source.match?(/\bdef\s+soundnessPremises\b/)
        raise CheckError.new("missing_soundness_premise_list",
                             "Lean module does not declare soundnessPremises")
      end
      SOUNDNESS_PREMISES.each do |premise|
        unless lean_source.include?("\"#{premise}\"")
          raise CheckError.new("unknown_soundness_premise",
                               "Lean module does not declare premise #{premise.inspect}")
        end
      end

      catalog_ids = nil
      catalog_by_id = {}
      if catalog_document
        catalog_ids = Array(catalog_document["cases"]).map { |entry| entry["id"] }
        catalog_by_id = Array(catalog_document["cases"]).to_h { |entry| [entry["id"], entry] }
      end

      entries = document["entries"]
      unless entries.is_a?(Array) && !entries.empty?
        raise CheckError.new("invalid_schema", "mapping.entries must be a non-empty array")
      end

      seen_ids = {}
      covered_issues = []
      referenced_catalog_ids = {}
      entries.each_with_index do |entry, index|
        context = "mapping.entries[#{index}]"
        validate_object!(
          entry,
          allowed_keys: %w[id issue_id rejection_condition soundness_theorem soundness_premise
                           implementation negative_example_ids],
          required_keys: %w[id issue_id rejection_condition soundness_theorem soundness_premise
                            implementation negative_example_ids],
          context: context
        )
        id = require_string!(entry["id"], "#{context}.id")
        raise CheckError.new("duplicate_mapping_id", "duplicate mapping id #{id.inspect}") if seen_ids[id]
        seen_ids[id] = true

        issue_id = entry["issue_id"]
        unless issue_id.is_a?(Integer) && ISSUES.include?(issue_id)
          raise CheckError.new("unknown_mapping_issue", "#{context}.issue_id is not a #178 dependency")
        end
        covered_issues << issue_id
        require_string!(entry["rejection_condition"], "#{context}.rejection_condition")
        unless entry["soundness_theorem"] == LEAN_SOUNDNESS_THEOREM
          raise CheckError.new("unknown_soundness_theorem",
                               "#{context}.soundness_theorem must be #{LEAN_SOUNDNESS_THEOREM.inspect}")
        end
        premise = require_string!(entry["soundness_premise"], "#{context}.soundness_premise")
        unless SOUNDNESS_PREMISES.include?(premise)
          raise CheckError.new("unknown_soundness_premise",
                               "#{context}.soundness_premise #{premise.inspect} is not declared in Lean")
        end

        implementation = entry["implementation"]
        validate_object!(
          implementation,
          allowed_keys: %w[path symbol branch],
          required_keys: %w[path symbol branch],
          context: "#{context}.implementation"
        )
        path = require_string!(implementation["path"], "#{context}.implementation.path")
        symbol = require_string!(implementation["symbol"], "#{context}.implementation.symbol")
        require_string!(implementation["branch"], "#{context}.implementation.branch")
        source_absolute = repository_file!(root, path, "#{context} implementation path")
        source_text = File.read(source_absolute, encoding: "utf-8")
        symbol_pattern = /(?:^|\n)\s*def\s+(?:self\.)?#{Regexp.escape(symbol)}(?![A-Za-z0-9_!?])/
        unless source_text.match?(symbol_pattern)
          raise CheckError.new("implementation_symbol_missing",
                               "#{path} does not define #{symbol.inspect}")
        end

        example_ids = require_string_array!(entry["negative_example_ids"],
                                            "#{context}.negative_example_ids")
        if example_ids.uniq.length != example_ids.length
          raise CheckError.new("duplicate_negative_example_id",
                               "#{context}.negative_example_ids contains duplicates")
        end
        unless catalog_document
          next
        end
        example_ids.each do |example_id|
          unless catalog_ids.include?(example_id)
            raise CheckError.new("unknown_negative_example_id",
                                 "#{context} references missing pinned negative #{example_id.inspect}")
          end
          pinned = catalog_by_id.fetch(example_id)
          unless pinned["expected_verdict"] == "rejected"
            raise CheckError.new("negative_example_not_rejecting",
                                 "pinned negative #{example_id.inspect} does not expect rejection")
          end
          referenced_catalog_ids[example_id] = true
        end
      end

      unless covered_issues.uniq.sort == ISSUES.sort
        missing = ISSUES - covered_issues.uniq
        raise CheckError.new("missing_issue_coverage",
                             "mapping does not cover issue(s): #{missing.join(', ')}")
      end
      if catalog_document
        all_catalog_ids = Array(catalog_document["cases"]).map { |entry| entry["id"] }
        orphaned = all_catalog_ids.reject { |id| referenced_catalog_ids[id] }
        unless orphaned.empty?
          raise CheckError.new("orphaned_pinned_negative",
                               "catalog cases not mapped to any rejection condition: #{orphaned.join(', ')}")
        end
      end
      true
    end

    def verify_rejection_mapping(root: REPOSITORY_ROOT, mapping_path: nil, catalog_path: nil,
                                 catalog_document: nil)
      root = File.expand_path(root)
      mapping_abs = File.expand_path(mapping_path || DEFAULT_MAPPING_PATH, root)
      document = load_json(mapping_abs, "GAP.178 rejection mapping")
      catalog = catalog_document ||
                load_json(File.expand_path(catalog_path || DEFAULT_CATALOG_PATH, root),
                          "pinned independent negative catalog")
      validate_catalog_shape!(catalog, root: root)
      validate_mapping_shape!(document, root: root, catalog_document: catalog)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_178_rejection_mapping_verification",
        "status" => "verified",
        "issue_id" => ISSUE_ID,
        "work_id" => MAPPING_ID,
        "issues" => ISSUES.dup,
        "mapping_sha256" => digest_json(document),
        "catalog_sha256" => digest_json(catalog),
        "entry_count" => document.fetch("entries").length,
        "covered_issues" => document.fetch("entries").map { |entry| entry.fetch("issue_id") }.uniq.sort,
        "soundness_theorem" => LEAN_SOUNDNESS_THEOREM,
        "entries" => document.fetch("entries").map do |entry|
          {
            "id" => entry.fetch("id"),
            "issue_id" => entry.fetch("issue_id"),
            "rejection_condition" => entry.fetch("rejection_condition"),
            "soundness_premise" => entry.fetch("soundness_premise"),
            "implementation" => entry.fetch("implementation"),
            "negative_example_ids" => entry.fetch("negative_example_ids")
          }
        end
      }
    rescue CheckError => error
      rejected(error.reason, error.message, extra: { "issue_id" => ISSUE_ID, "work_id" => MAPPING_ID })
    end

    # ---- Pinned independent negative catalog --------------------------------------------

    def validate_catalog_shape!(document, root:)
      root = File.expand_path(root)
      validate_object!(
        document,
        allowed_keys: %w[schema_version kind issue_id work_id catalog_id pinning
                         required_negative_classes cases],
        required_keys: %w[schema_version kind issue_id work_id catalog_id pinning
                          required_negative_classes cases],
        context: "negative_catalog"
      )
      unless document["schema_version"] == SCHEMA_VERSION &&
             document["kind"] == CATALOG_KIND &&
             document["issue_id"] == ISSUE_ID &&
             document["work_id"] == MAPPING_ID &&
             document["catalog_id"] == CATALOG_ID
        raise CheckError.new("invalid_schema", "pinned negative catalog identity is invalid")
      end
      validate_object!(
        document["pinning"],
        allowed_keys: %w[policy independent_of_target_pr_expectations digest_algorithm],
        required_keys: %w[policy independent_of_target_pr_expectations digest_algorithm],
        context: "negative_catalog.pinning"
      )
      require_string!(document["pinning"]["policy"], "negative_catalog.pinning.policy")
      unless document["pinning"]["independent_of_target_pr_expectations"] == true &&
             document["pinning"]["digest_algorithm"] == "SHA-256"
        raise CheckError.new("invalid_schema", "pinned negative catalog pinning metadata is invalid")
      end
      required = require_string_array!(document["required_negative_classes"],
                                       "negative_catalog.required_negative_classes")
      unless required.sort == REQUIRED_NEGATIVE_CLASSES.sort
        raise CheckError.new("negative_class_coverage_mismatch",
                             "required_negative_classes must equal the seven GAP.178.2 classes")
      end
      cases = document["cases"]
      unless cases.is_a?(Array) && !cases.empty?
        raise CheckError.new("invalid_schema", "negative_catalog.cases must be non-empty")
      end

      seen_ids = {}
      cases_by_class = Hash.new { |hash, key| hash[key] = [] }
      cases.each_with_index do |entry, index|
        context = "negative_catalog.cases[#{index}]"
        validate_object!(
          entry,
          allowed_keys: %w[id issue_id negative_class payload payload_sha256
                           expected_verdict expected_indicator],
          required_keys: %w[id issue_id negative_class payload payload_sha256
                            expected_verdict expected_indicator],
          context: context
        )
        id = require_string!(entry["id"], "#{context}.id")
        raise CheckError.new("duplicate_negative_id", "duplicate pinned negative id #{id.inspect}") if seen_ids[id]
        seen_ids[id] = true
        issue_id = entry["issue_id"]
        unless issue_id.is_a?(Integer) && (ISSUES + [ISSUE_ID]).include?(issue_id)
          raise CheckError.new("unknown_negative_issue", "#{context}.issue_id is not tracked")
        end
        negative_class = require_string!(entry["negative_class"], "#{context}.negative_class")
        unless CATALOG_CLASSES.include?(negative_class)
          raise CheckError.new("unknown_negative_class",
                               "#{context}.negative_class #{negative_class.inspect} is unknown")
        end
        payload = entry["payload"]
        unless payload.is_a?(Hash) && payload["operation"].is_a?(String) && !payload["operation"].empty?
          raise CheckError.new("invalid_schema", "#{context}.payload must contain an operation")
        end
        declared_payload_sha = require_sha256!(entry["payload_sha256"], "#{context}.payload_sha256")
        actual_payload_sha = digest_json(payload)
        unless declared_payload_sha == actual_payload_sha
          raise CheckError.new("payload_digest_mismatch",
                               "#{context}.payload_sha256 does not match the canonical payload")
        end
        unless %w[rejected accepted].include?(entry["expected_verdict"])
          raise CheckError.new("invalid_expected_verdict",
                               "#{context}.expected_verdict must be rejected or accepted")
        end
        require_string!(entry["expected_indicator"], "#{context}.expected_indicator")
        cases_by_class[negative_class] << entry
      end

      REQUIRED_NEGATIVE_CLASSES.each do |class_id|
        entries = cases_by_class[class_id]
        if entries.empty?
          raise CheckError.new("negative_class_missing",
                               "pinned catalog has no case for required class #{class_id.inspect}")
        end
        unless entries.any? { |entry| entry["expected_verdict"] == "rejected" }
          raise CheckError.new("negative_class_not_rejecting",
                               "pinned class #{class_id.inspect} has no expected-rejected case")
        end
      end
      true
    end

    def verify_pinned_catalog(catalog: nil, catalog_path: nil, root: REPOSITORY_ROOT,
                              expected_catalog_sha256: PINNED_CATALOG_SHA256,
                              current_expectation_overrides: {})
      root = File.expand_path(root)
      document = catalog ||
                 load_json(File.expand_path(catalog_path || DEFAULT_CATALOG_PATH, root),
                           "pinned independent negative catalog")
      expected_sha = require_sha256!(expected_catalog_sha256.to_s, "expected_catalog_sha256")
      actual_sha = digest_json(document)
      unless actual_sha == expected_sha
        return rejected(
          "catalog_digest_mismatch",
          "pinned negative catalog digest does not match the independently supplied anchor",
          extra: {
            "issue_id" => ISSUE_ID,
            "work_id" => MAPPING_ID,
            "catalog_sha256" => actual_sha,
            "expected_catalog_sha256" => expected_sha
          }
        )
      end

      validate_catalog_shape!(document, root: root)
      overrides = current_expectation_overrides.is_a?(Hash) ? current_expectation_overrides : {}
      observations = document.fetch("cases").map do |entry|
        id = entry.fetch("id")
        begin
          observed = evaluate_payload(entry.fetch("payload"), root: root)
        rescue StandardError => error
          observed = {
            "verdict" => "error",
            "reason" => "#{error.class}: #{error.message}"
          }
        end
        expected_verdict = entry.fetch("expected_verdict")
        expected_indicator = entry.fetch("expected_indicator").to_s
        observed_verdict = observed.fetch("verdict").to_s
        observed_reason = observed.fetch("reason", "").to_s
        matched = observed_verdict == expected_verdict &&
                  observed_reason.include?(expected_indicator)
        override = if overrides.key?(id)
                     overrides[id]
                   elsif overrides.key?(id.to_sym)
                     overrides[id.to_sym]
                   end
        {
          "id" => id,
          "issue_id" => entry.fetch("issue_id"),
          "negative_class" => entry.fetch("negative_class"),
          "expected_verdict" => expected_verdict,
          "expected_indicator" => expected_indicator,
          "observed_verdict" => observed_verdict,
          "observed_reason" => observed_reason,
          "status" => matched ? "matched" : "mismatched",
          "target_expectation_override_ignored" => !override.nil?,
          "ignored_target_override_value" => override
        }
      end

      mismatches = observations.reject { |row| row.fetch("status") == "matched" }
      status = mismatches.empty? ? "verified" : "rejected"
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_178_pinned_negative_replay",
        "status" => status,
        "issue_id" => ISSUE_ID,
        "work_id" => MAPPING_ID,
        "catalog_id" => document.fetch("catalog_id"),
        "catalog_sha256" => actual_sha,
        "expected_catalog_sha256" => expected_sha,
        "digest_match" => true,
        "payload_digests_verified" => true,
        "expected_verdict_source" => "pinned_catalog_only",
        "ignored_target_expectation_overrides" => overrides.keys.map(&:to_s),
        "counts" => {
          "cases" => observations.length,
          "matched" => observations.length - mismatches.length,
          "mismatched" => mismatches.length
        },
        "observations" => observations,
        "issues" => mismatches.map do |row|
          "pinned negative #{row['id']} expected #{row['expected_verdict']}/#{row['expected_indicator']} " \
            "but observed #{row['observed_verdict']} (#{row['observed_reason']})"
        end,
        "reason" => if mismatches.empty?
                      "all pinned old negatives rejected with expected indicators"
                    else
                      "pinned negative replay mismatch"
                    end
      }
    rescue CheckError => error
      rejected(error.reason, error.message,
               extra: { "issue_id" => ISSUE_ID, "work_id" => MAPPING_ID })
    end

    # ---- Payload evaluation against reused existing checkers -----------------------------

    def evaluate_payload(payload, root: REPOSITORY_ROOT)
      root = File.expand_path(root)
      operation = payload.fetch("operation")
      case operation
      when "proof_carrying_assumption_self_promotion"
        begin
          PWC.verify_assumptions(
            [{ "kind" => "observed", "unconditional" => true, "text" => "neutral self-promoted assumption" }],
            { "commit" => "deadbeef" }, root, nil
          )
          accepted("assumptions accepted")
        rescue PWC::InvalidSpec => error
          rejected_result(error.message)
        end
      when "proof_carrying_unqualified_theorem"
        begin
          PWC.verify_proof_binding(
            { "theorem" => "not_qualified", "strength" => "full_equivalence" },
            { "commit" => "deadbeef" }, root
          )
          accepted("unqualified theorem accepted")
        rescue PWC::InvalidSpec => error
          rejected_result(error.message)
        end
      when "policy_certificate_unknown_rule"
        document = PC.build("a and b", types: TYPES)
        document = document.merge("derivation" => { "rule" => "mystery_rule" })
        result = PC.check_document(document)
        verdict_from_check(result)
      when "policy_certificate_rule_mismatch"
        document = PC.build("a and b", types: TYPES)
        or_ast = PC.target_ast_json(PC.input_ast_json(PE.parse("a or b")))
        verdict_from_check(PC.check_document(document.merge("output_ast" => or_ast)))
      when "policy_certificate_missing_reference"
        document = PC.build("a and b", types: TYPES)
        forged = {
          "rule" => "and",
          "left" => { "rule" => "var", "name" => "a" },
          "right" => { "rule" => "var", "name" => "missing" }
        }
        verdict_from_check(PC.check_document(document.merge("derivation" => forged)))
      when "policy_composition_intermediate_digest_mismatch"
        first = COMP.build_path("not(not(a)) and b", types: TYPES)
        second = COMP.build_path("not(not(a)) or b", types: TYPES)
        combined = {
          "schema_version" => COMP::SCHEMA_VERSION,
          "kind" => COMP::PATH_KIND,
          "path_id" => "gap178_mismatched_middle",
          "required_observations" => first.fetch("required_observations"),
          "stages" => [first.fetch("stages").fetch(0), second.fetch("stages").fetch(1)]
        }
        verdict_from_check(COMP.check_document(combined))
      when "policy_composition_finite_evidence"
        document = COMP.build_path("not(not(a)) and b", types: TYPES)
        stage2 = document.fetch("stages").fetch(1)
        mutated = stage2.merge("proof" => stage2.fetch("proof").merge("basis" => "finite_tests"))
        verdict_from_check(COMP.check_document(
          document.merge("stages" => [document.fetch("stages").fetch(0), mutated])
        ))
      when "policy_composition_observation_drop"
        document = COMP.build_path("not(not(a)) and b", types: TYPES)
        stage2 = document.fetch("stages").fetch(1)
        dropped = {
          "source" => ["policy_ir_normalized.bool.value"],
          "target" => ["ruby_ast.bool.value"],
          "pairs" => [{ "source" => "policy_ir_normalized.bool.value", "target" => "ruby_ast.bool.value" }]
        }
        mutated = stage2.merge("observation_map" => dropped)
        verdict_from_check(COMP.check_document(
          document.merge("stages" => [document.fetch("stages").fetch(0), mutated])
        ))
      when "policy_composition_reverse_refinement"
        forward = COMP.build_path("a and b", types: TYPES, stage2_direction: "forward_refinement")
        stage2 = forward.fetch("stages").fetch(1)
        mislabeled = stage2.merge("relation_direction" => "equiv")
        verdict_from_check(COMP.check_document(
          forward.merge("stages" => [forward.fetch("stages").fetch(0), mislabeled])
        ))
      when "policy_composition_empty_bundle"
        begin
          COMP.validate_bundle!({
            "schema_version" => COMP::SCHEMA_VERSION,
            "kind" => COMP::BUNDLE_KIND,
            "artifacts" => {},
            "evidence" => []
          })
          accepted("empty bundle accepted")
        rescue COMP::CheckError => error
          rejected_result(error.reason)
        end
      when "policy_expression_empty_domain"
        report = PEB.validate("x > 0", variables: ["x"], domains: { "x" => [] })
        if report.fetch("status") == "incomplete" && report.fetch("complete") == false
          rejected_result("incomplete:#{report['failure_class']}")
        else
          accepted("empty domain produced #{report['status']}")
        end
      when "policy_expression_missing_variable_none"
        begin
          PE.evaluate(PE.parse("missing == missing"), {})
          accepted("missing variable comparison accepted")
        rescue PE::EvaluationError => error
          rejected_result("#{error.class}: #{error.message}")
        end
      when "external_missing_certificate"
        result = EV.verify_certificate(nil, expected_proposition: "neutral_gap178_proposition",
                                            required: true)
        verdict_from_status(result)
      when "external_proposition_mismatch"
        # Same theorem name, different expected proposition. Rejection happens
        # at proposition binding before any Lean toolchain call.
        certificate = EV.build_lean_theorem_certificate(
          proof_source: "theorem gap178_same_name : (1 + 1 : Nat) = 2 := rfl",
          theorem: "gap178_same_name",
          proposition: "(1 + 1 : Nat) = 2",
          axioms: []
        )
        result = EV.verify_certificate(
          certificate,
          expected_proposition: "(1 + 1 : Nat) = 3"
        )
        verdict_from_status(result)
      when "external_execution_skipped"
        certificate, proposition = build_execution_certificate(skipped: true, timed_out: false,
                                                                exit_code: 0)
        result = EV.verify_certificate(certificate, expected_proposition: proposition)
        verdict_from_status(result)
      when "external_execution_timeout"
        certificate, proposition = build_execution_certificate(skipped: false, timed_out: true,
                                                                exit_code: 0)
        result = EV.verify_certificate(certificate, expected_proposition: proposition)
        verdict_from_status(result)
      when "external_checker_failed"
        certificate = EV.build_external_checker_certificate(
          tool: "z3", version: "5.1.0", command: "z3 -smt2 neutral.smt2",
          output: "error\n", exit_code: 1, proposition: "neutral placeholder"
        )
        proposition = EV.external_checker_proposition_canonical(certificate.fetch("checker_report"))
        result = EV.verify_certificate(certificate, expected_proposition: proposition)
        verdict_from_status(result)
      when "unresolved_assumption_closure"
        node = tcb_node("neutral_gap178_node", assumptions: ["open assumption"],
                                                  unresolved_assumptions: ["open assumption"])
        tcb = EV.compute_tcb([node])
        begin
          EV.ensure_tcb_closed!(tcb)
          accepted("unresolved assumption closure accepted")
        rescue EV::CheckError => error
          rejected_result(error.reason)
        end
      when "upstream_dependency_swap"
        document = COMP.build_path("not(not(a)) and b", types: TYPES)
        model = EV.build_invalidation_model(document, toolchain: ["lean=4.36.0", "ruby=4.0.10"])
        changed_semantics = EV.canonical_json({
          "source_version" => "rails.policy_expression.boolean.v1",
          "target_version" => "rails.policy_expression.boolean.normalized.v2"
        })
        report = EV.apply_upstream_change(
          model, node_id: "policy_ir_normalize", field: "semantics_version",
          value: changed_semantics
        )
        reasons = Array(report.fetch("invalidated")).flat_map do |entry|
          Array(entry["reasons"]).map { |reason| reason.fetch("reason") }
        end
        invalidated = report.fetch("downstream_outputs_unchanged") == true &&
                      report.dig("counts", "invalidated").to_i.positive? &&
                      report.fetch("tcb_changed") == true &&
                      reasons.include?("upstream_semantics_version_changed")
        if invalidated
          rejected_result("upstream_semantics_version_changed invalidated dependent evidence")
        else
          accepted("upstream dependency swap was not rejected: #{report.inspect}")
        end
      when "shared_misconception_unsatisfiable_premise"
        precondition = payload.fetch("precondition", "a and not a")
        ast = SM.parse_predicate(precondition)
        analysis = SM.precondition_analysis(ast)
        if analysis.fetch("satisfiable") == true
          accepted("precondition satisfied by #{analysis['witness'].inspect}")
        else
          rejected_result("unsatisfiable_premise: #{precondition}")
        end
      when "verification_portfolio_self_declared_safe"
        report = VP.exploration_report(payload.fetch("document"), root: root, reexecute: false)
        status = report.fetch("status").to_s
        guaranteed = report.dig("claims", "proof_of_all_states") == true &&
                     %w[inductively_safe exhaustively_safe].include?(status)
        if guaranteed
          accepted("self-declared safe accepted")
        else
          rejected_result("#{status}: #{Array(report['problems']).join('; ')}")
        end
      when "verification_portfolio_unknown_result"
        report = VP.exploration_report(payload.fetch("document"), root: root, reexecute: false)
        status = report.fetch("status").to_s
        guaranteed = report.dig("claims", "proof_of_all_states") == true &&
                     %w[inductively_safe exhaustively_safe].include?(status)
        if guaranteed
          accepted("unknown result accepted")
        else
          rejected_result("#{status}: #{Array(report['problems']).join('; ')}")
        end
      else
        raise CheckError.new("unknown_operation", "unknown GAP.178 operation #{operation.inspect}")
      end
    end

    def accepted(reason)
      { "verdict" => "accepted", "reason" => reason }
    end

    def rejected_result(reason)
      { "verdict" => "rejected", "reason" => reason.to_s }
    end

    def verdict_from_check(result)
      if result.fetch("status") == "rejected"
        rejected_result(result.fetch("reason", "rejected"))
      else
        accepted("accepted: #{result['status']}")
      end
    end

    def verdict_from_status(result)
      if result.fetch("status") == "rejected"
        rejected_result(result.fetch("reason", "rejected"))
      else
        accepted("accepted: #{result['status']}")
      end
    end

    def build_execution_certificate(skipped:, timed_out:, exit_code:)
      execution = {
        "command" => "ruby -e 'exit 0'",
        "exit_code" => exit_code,
        "timed_out" => timed_out,
        "skipped" => skipped,
        "tool_versions" => { "ruby" => RUBY_VERSION },
        "commit" => "a" * 40,
        "seed" => ISSUE_ID,
        "input_artifact_sha256" => "b" * 64,
        "output_artifact_sha256" => "c" * 64,
        "log" => "neutral GAP.178 execution log\n"
      }
      proposition = EV.execution_proposition_canonical(execution)
      certificate = EV.build_execution_evidence_certificate(
        command: execution.fetch("command"),
        exit_code: execution.fetch("exit_code"),
        timed_out: execution.fetch("timed_out"),
        skipped: execution.fetch("skipped"),
        tool_versions: execution.fetch("tool_versions"),
        commit: execution.fetch("commit"),
        seed: execution.fetch("seed"),
        input_artifact_sha256: execution.fetch("input_artifact_sha256"),
        output_artifact_sha256: execution.fetch("output_artifact_sha256"),
        log: execution.fetch("log"),
        proposition: proposition
      )
      [certificate, proposition]
    end

    def tcb_node(id, **options)
      {
        "id" => id,
        "verification_type" => "lean_kernel",
        "axioms" => [],
        "assumptions" => [],
        "discharged_assumptions" => [],
        "contracts" => [],
        "unresolved_assumptions" => [],
        "unresolved_contracts" => [],
        "depends_on" => []
      }.merge(options.transform_keys(&:to_s))
    end

    # ---- GAP.178.2 reference model and non-vacuity checks --------------------------------

    def positive_guarantee_claim
      {
        "claim_id" => "POS178-REFERENCE",
        "proposition_name" => "gap178_neutral_proposition",
        "expected_proposition_name" => "gap178_neutral_proposition",
        "proposition_digest" => "gap178-prop-ok",
        "expected_proposition_digest" => "gap178-prop-ok",
        "premise_satisfiable" => true,
        "left_observation" => true,
        "right_observation" => true,
        "observation_map_complete" => true,
        "certificate_present" => true,
        "certificate_checked" => true,
        "certificate_proposition_digest" => "gap178-prop-ok",
        "certificate_expected_digest" => "gap178-prop-ok",
        "dependency_digest" => "gap178-dep-ok",
        "expected_dependency_digest" => "gap178-dep-ok",
        "assumptions_closed" => true,
        "derivation_rule_matches" => true,
        "kernel_proof_basis" => true,
        "equivalence_claim_justified" => true,
        "domain_size" => 1,
        "evidence_count" => 1,
        "status" => "verified"
      }
    end

    def negative_guarantee_claim(class_id)
      base = positive_guarantee_claim
      case class_id
      when "same_name_different_proposition"
        base.merge("claim_id" => "NEG178-SAME-NAME-DIFF-PROP",
                   "proposition_digest" => "gap178-prop-different")
      when "unsatisfiable_premise"
        base.merge("claim_id" => "NEG178-UNSATISFIABLE-PREMISE",
                   "premise_satisfiable" => false)
      when "both_sides_none"
        base.merge("claim_id" => "NEG178-BOTH-SIDES-NONE",
                   "left_observation" => nil, "right_observation" => nil)
      when "unchecked_external_proof"
        base.merge("claim_id" => "NEG178-UNCHECKED-EXTERNAL",
                   "certificate_present" => false, "certificate_checked" => false)
      when "upstream_dependency_swap"
        base.merge("claim_id" => "NEG178-DEPENDENCY-SWAP",
                   "dependency_digest" => "gap178-dep-swapped")
      when "empty_domain_or_evidence"
        base.merge("claim_id" => "NEG178-EMPTY-DOMAIN", "domain_size" => 0)
      when "unknown_timeout_unverified"
        base.merge("claim_id" => "NEG178-UNKNOWN-TIMEOUT", "status" => "unknown")
      else
        raise CheckError.new("unknown_negative_class", "unknown negative class #{class_id.inspect}")
      end
    end

    def check_guarantee_claim(claim)
      failures = []
      failures << "proposition_name_matches" unless
        claim["proposition_name"] == claim["expected_proposition_name"]
      failures << "proposition_digest_matches" unless
        claim["proposition_digest"] == claim["expected_proposition_digest"]
      failures << "premise_satisfiable" unless claim["premise_satisfiable"] == true
      left = claim["left_observation"]
      right = claim["right_observation"]
      normal_obs = [true, false].include?(left) && left == right
      failures << "normal_bool_observation_witness" unless normal_obs
      failures << "observation_map_complete" unless claim["observation_map_complete"] == true
      failures << "external_certificate_present_and_checked" unless
        claim["certificate_present"] == true && claim["certificate_checked"] == true
      failures << "external_certificate_present_and_checked" unless
        claim["certificate_proposition_digest"] == claim["certificate_expected_digest"]
      failures << "dependency_digest_matches" unless
        claim["dependency_digest"] == claim["expected_dependency_digest"]
      failures << "assumptions_closed" unless claim["assumptions_closed"] == true
      failures << "derivation_rule_binding_matches" unless claim["derivation_rule_matches"] == true
      failures << "kernel_proof_basis" unless claim["kernel_proof_basis"] == true
      failures << "equivalence_claim_justified" unless claim["equivalence_claim_justified"] == true
      unless claim["domain_size"].is_a?(Integer) && claim["domain_size"].positive? &&
             claim["evidence_count"].is_a?(Integer) && claim["evidence_count"].positive?
        failures << "nonempty_domain_and_evidence"
      end
      failures << "verification_status_verified" unless claim["status"] == "verified"
      failures.uniq!
      accepted = Gap178ClaimChecker.accepted?(claim)
      if accepted && failures.empty?
        {
          "schema_version" => SCHEMA_VERSION,
          "status" => "accepted",
          "guarantee" => true,
          "claim_id" => claim["claim_id"],
          "failures" => []
        }
      else
        reason = failures.first || "lean_emitted_claim_checker_rejected"
        {
          "schema_version" => SCHEMA_VERSION,
          "status" => "rejected",
          "guarantee" => false,
          "reason" => reason,
          "claim_id" => claim["claim_id"],
          "failures" => failures.empty? ? [reason] : failures
        }
      end
    end

    def always_rejecting_checker
      lambda do |_claim|
        { "schema_version" => SCHEMA_VERSION, "status" => "rejected", "guarantee" => false,
          "reason" => "trivial_always_reject" }
      end
    end

    def qualifying_checker?(checker)
      result = checker.call(positive_guarantee_claim)
      result.is_a?(Hash) && result["status"] == "accepted" && result["guarantee"] == true
    end

    def positive_control_for(class_id, root:)
      case class_id
      when "same_name_different_proposition"
        result = PC.check_document(PC.build("a and b", types: TYPES))
        [result["status"] == "accepted", "policy_certificate=#{result['status']}"]
      when "unsatisfiable_premise"
        analysis = SM.precondition_analysis(SM.parse_predicate("a or not a"))
        [analysis["satisfiable"] == true,
         "precondition_satisfiable=#{analysis['satisfiable']} assignments=#{analysis['assignments_checked']}"]
      when "both_sides_none"
        value = PE.evaluate(PE.parse("a == a"), { "a" => 1 })
        [value == true, "policy_expression_eval=#{value.inspect}"]
      when "unchecked_external_proof"
        tcb = EV.compute_tcb([tcb_node("closed_node", axioms: STANDARD_AXIOMS.dup)])
        EV.ensure_tcb_closed!(tcb)
        [tcb["status"] == "closed", "tcb_status=#{tcb['status']}"]
      when "upstream_dependency_swap"
        document = COMP.build_path("not(not(a)) and b", types: TYPES)
        model = EV.build_invalidation_model(document, toolchain: ["lean=4.36.0", "ruby=4.0.10"])
        tcb = EV.compute_tcb(model.fetch("nodes"), toolchain: model.fetch("toolchain"))
        EV.ensure_tcb_closed!(tcb)
        [tcb["status"] == "closed", "baseline_tcb=#{tcb['status']}"]
      when "empty_domain_or_evidence"
        document = COMP.build_path("not(not(a)) and b", types: TYPES)
        bundle = COMP.build_evidence_bundle(document)
        result = COMP.invalidate_evidence(bundle)
        [result["status"] == "evaluated" && result.dig("counts", "invalidated").zero?,
         "nonempty_bundle_evidence=#{bundle.dig('evidence').length} invalidated=#{result.dig('counts', 'invalidated')}"]
      when "unknown_timeout_unverified"
        result = PC.check_document(PC.build("a and b", types: TYPES))
        [result["status"] == "accepted", "verified_policy_certificate=#{result['status']}"]
      else
        raise CheckError.new("unknown_negative_class", "unknown negative class #{class_id.inspect}")
      end
    end

    def verify_non_vacuity(root: REPOSITORY_ROOT, catalog_path: nil, catalog: nil)
      root = File.expand_path(root)
      document = catalog ||
                 load_json(File.expand_path(catalog_path || DEFAULT_CATALOG_PATH, root),
                           "pinned independent negative catalog")
      validate_catalog_shape!(document, root: root)
      by_class = document.fetch("cases").group_by { |entry| entry.fetch("negative_class") }
      rows = REQUIRED_NEGATIVE_CLASSES.map do |class_id|
        pinned_entries = by_class.fetch(class_id, [])
        negative_results = pinned_entries.map do |entry|
          observed = evaluate_payload(entry.fetch("payload"), root: root)
          {
            "negative_example_id" => entry.fetch("id"),
            "expected_verdict" => entry.fetch("expected_verdict"),
            "observed_verdict" => observed.fetch("verdict"),
            "expected_indicator" => entry.fetch("expected_indicator"),
            "observed_reason" => observed.fetch("reason"),
            "negative_rejected" => observed.fetch("verdict") == "rejected" &&
                                   observed.fetch("reason").include?(entry.fetch("expected_indicator").to_s)
          }
        end
        positive_ok, positive_detail = positive_control_for(class_id, root: root)
        claim_negative = check_guarantee_claim(negative_guarantee_claim(class_id))
        claim_positive = check_guarantee_claim(positive_guarantee_claim)
        {
          "class_id" => class_id,
          "negative_examples" => negative_results,
          "negative_rejected" => !negative_results.empty? &&
                                 negative_results.all? { |row| row["negative_rejected"] },
          "positive_accepted" => positive_ok && claim_positive["status"] == "accepted",
          "positive_detail" => positive_detail,
          "claim_model_negative_rejected" => claim_negative["status"] == "rejected",
          "claim_model_positive_accepted" => claim_positive["status"] == "accepted",
          "claim_model_failure" => claim_negative["reason"]
        }
      end
      all_classes_ok = rows.all? do |row|
        row["negative_rejected"] && row["positive_accepted"] &&
          row["claim_model_negative_rejected"] && row["claim_model_positive_accepted"]
      end
      reference_ok = qualifying_checker?(method(:check_guarantee_claim))
      trivial_ok = qualifying_checker?(always_rejecting_checker)
      status = all_classes_ok && reference_ok && !trivial_ok ? "verified" : "rejected"
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_178_non_vacuity",
        "status" => status,
        "issue_id" => ISSUE_ID,
        "work_id" => "GAP.178.2",
        "classes" => rows,
        "required_class_count" => REQUIRED_NEGATIVE_CLASSES.length,
        "all_required_classes_rejected_and_positive_accepted" => all_classes_ok,
        "reference_checker_qualifies" => reference_ok,
        "always_rejecting_checker_disqualified" => !trivial_ok,
        "always_rejecting_checker_probe" => {
          "qualifies" => trivial_ok,
          "disqualified" => !trivial_ok,
          "reason" => "positive_control_was_rejected"
        },
        "lean_theorems" => [
          LEAN_SOUNDNESS_THEOREM,
          LEAN_POSITIVE_THEOREM,
          LEAN_TRIVIAL_CHECKER_THEOREM,
          "Rails.SoundnessGap178.all_negative_classes_rejected"
        ],
        "reason" => if status == "verified"
                      "seven negative classes rejected; positive accepted; trivial checker disqualified"
                    else
                      "non-vacuity or non-triviality check failed"
                    end
      }
    end

    # ---- Combined verification -----------------------------------------------------------

    def verify(root: REPOSITORY_ROOT, mapping_path: nil, catalog_path: nil,
               expected_catalog_sha256: PINNED_CATALOG_SHA256)
      root = File.expand_path(root)
      catalog_abs = File.expand_path(catalog_path || DEFAULT_CATALOG_PATH, root)
      catalog_document = load_json(catalog_abs, "pinned independent negative catalog")
      mapping = verify_rejection_mapping(root: root, mapping_path: mapping_path,
                                         catalog_document: catalog_document)
      replay = verify_pinned_catalog(catalog: catalog_document, root: root,
                                     expected_catalog_sha256: expected_catalog_sha256)
      non_vacuity = verify_non_vacuity(root: root, catalog: catalog_document)
      status = if [mapping["status"], replay["status"], non_vacuity["status"]].all? { |value| value == "verified" }
                 "verified"
               else
                 "rejected"
               end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "status" => status,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "mapping_verification" => mapping,
        "pinned_negative_replay" => replay,
        "non_vacuity" => non_vacuity,
        "lean_soundness" => {
          "module" => LEAN_MODULE_PATH,
          "theorem" => LEAN_SOUNDNESS_THEOREM,
          "positive_theorem" => LEAN_POSITIVE_THEOREM,
          "trivial_checker_theorem" => LEAN_TRIVIAL_CHECKER_THEOREM,
          "premises" => SOUNDNESS_PREMISES.dup
        },
        "reason" => if status == "verified"
                      "GAP.178.1 mapping/pinned replay and GAP.178.2 non-vacuity checks verified"
                    else
                      "one or more GAP.178 checks failed"
                    end
      }
    rescue CheckError => error
      rejected(error.reason, error.message,
               extra: { "issue_id" => ISSUE_ID, "work_ids" => WORK_IDS.dup })
    end
  end
end
