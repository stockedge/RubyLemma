# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "timeout"
require "tmpdir"
require_relative "policy_certificate"
require_relative "policy_composition"
require_relative "proof_carrying"

module RailsFormal
  # USAP-18 / AXON.179.A1: independent external verification inventory,
  # certificate binding checks, transitive TCB closure, and dependency
  # invalidation for upstream axiom/semantics/contract changes.
  #
  # This module reuses AXON-01 `PolicyCertificate` and AXON-02
  # `PolicyComposition` for the concrete policy pipeline instead of
  # reimplementing their checkers.  Lean certificate verification invokes the
  # real Lean kernel (`lake env lean`); SMT proof/countermodel verification
  # invokes the real Z3 executable.  An absent certificate or an SMT UNSAT
  # result is always reported as external trust, never promoted to a proved
  # kernel guarantee.
  module ExternalVerification
    PC = PolicyCertificate
    COMP = PolicyComposition
    PWC = ProofCarrying
    PE = PolicyExpression

    REPOSITORY_ROOT = File.expand_path("../..", __dir__)
    SCHEMA_VERSION = 1
    INVENTORY_KIND = "rails_formal_verification_inventory"
    CERTIFICATE_KIND = "rails_formal_external_verification_certificate"
    REPORT_KIND = "rails_formal_external_verification_report"
    TCB_KIND = "rails_formal_tcb_closure"
    MODEL_KIND = "rails_formal_dependency_model"
    INVALIDATION_KIND = "rails_formal_dependency_invalidation"

    STANDARD_AXIOMS = PC::STANDARD_AXIOMS
    VERIFICATION_TYPES = %w[
      lean_kernel smt_proof smt_countermodel external_checker execution_evidence
    ].freeze
    CERTIFICATE_TYPES = %w[
      policy_translation policy_composition lean_theorem
      smt_proof smt_countermodel external_checker execution_evidence
    ].freeze
    FINITE_EVIDENCE_BASIS = COMP::FINITE_EVIDENCE_BASIS
    LEAN_TIMEOUT_SECONDS = Integer(ENV.fetch("LEAN_TIMEOUT_SECONDS", "180"))
    SMT_TIMEOUT_SECONDS = Integer(ENV.fetch("SMT_TIMEOUT_SECONDS", "30"))

    BASE_CERT_KEYS = %w[
      schema_version kind certificate_id verification_type proposition artifact
      proof dependencies
    ].freeze
    EXTRA_CERT_KEYS = {
      "policy_translation" => %w[policy_certificate],
      "policy_composition" => %w[policy_path],
      "lean_theorem" => %w[proof_source],
      "smt_proof" => %w[smt_query smt_timeout_seconds],
      "smt_countermodel" => %w[smt_query smt_timeout_seconds],
      "external_checker" => %w[checker_report],
      "execution_evidence" => %w[execution]
    }.freeze
    REQUIRED_CERT_KEYS = {
      "policy_translation" => %w[policy_certificate],
      "policy_composition" => %w[policy_path],
      "lean_theorem" => %w[proof_source],
      "smt_proof" => %w[smt_query],
      "smt_countermodel" => %w[smt_query],
      "external_checker" => %w[checker_report],
      "execution_evidence" => %w[execution]
    }.freeze

    PROOF_REQUIRED_KEYS = %w[
      system theorem theorem_type basis axioms assumptions
      discharged_assumptions contracts unresolved_assumptions
      unresolved_contracts depends_on
    ].freeze
    PROOF_KEYS = (PROOF_REQUIRED_KEYS + %w[proof_source_sha256]).freeze

    NODE_REQUIRED_KEYS = %w[
      id verification_type axioms assumptions discharged_assumptions contracts
      unresolved_assumptions unresolved_contracts depends_on
    ].freeze
    NODE_KEYS = (NODE_REQUIRED_KEYS + %w[
      theorem theorem_type basis artifact_sha256 input_sha256 semantics_version
      external_contract toolchain
    ]).freeze

    CHANGE_REASONS = {
      "axioms" => "upstream_axioms_changed",
      "assumptions" => "upstream_assumptions_changed",
      "semantics_version" => "upstream_semantics_version_changed",
      "external_contract" => "upstream_external_contract_changed"
    }.freeze

    class CheckError < StandardError
      attr_reader :reason

      def initialize(reason, detail)
        @reason = reason
        super(detail)
      end
    end

    module_function

    # ---- Basic validation helpers --------------------------------------------------------

    def canonical_json(value)
      PC.canonical_json(value)
    end

    def digest_json(value)
      PC.digest_json(value)
    end

    def sha256_text(text)
      Digest::SHA256.hexdigest(text.to_s)
    end

    def proposition_text(value)
      value.is_a?(String) ? value : PC.canonical_json(value)
    end

    def lean_toolchain_text
      File.read(File.join(REPOSITORY_ROOT, "lean-toolchain"), encoding: "utf-8").strip
    rescue Errno::ENOENT
      "unknown"
    end

    def repository_commit
      sha = ENV["GITHUB_SHA"].to_s
      return sha unless sha.empty?

      head_path = File.join(REPOSITORY_ROOT, ".git", "HEAD")
      return "unknown" unless File.file?(head_path)

      head = File.read(head_path, encoding: "utf-8").strip
      return head unless head.start_with?("ref: ")

      ref = head.delete_prefix("ref: ").strip
      ref_path = File.join(REPOSITORY_ROOT, ".git", ref)
      if File.file?(ref_path)
        File.read(ref_path, encoding: "utf-8").strip
      else
        packed = File.join(REPOSITORY_ROOT, ".git", "packed-refs")
        if File.file?(packed)
          line = File.readlines(packed, encoding: "utf-8").find { |row| row.end_with?(" #{ref}\n") }
          line ? line.split(" ", 2).first : "unknown"
        else
          "unknown"
        end
      end
    rescue StandardError
      "unknown"
    end

    def validate_object!(value, allowed_keys:, required_keys: allowed_keys, context:, forbid_success: true)
      if forbid_success
        PC.validate_object!(value, allowed_keys: allowed_keys, required_keys: required_keys, context: context)
      else
        raise CheckError.new("invalid_schema", "#{context} must be an object") unless value.is_a?(Hash)
        keys = value.keys
        unless keys.all? { |key| key.is_a?(String) }
          raise CheckError.new("invalid_schema", "#{context} field names must be strings")
        end
        extra = keys - allowed_keys
        raise CheckError.new("unexpected_field", "#{context} has unexpected field(s): #{extra.join(', ')}") unless extra.empty?
        missing = required_keys - keys
        raise CheckError.new("invalid_schema", "#{context} is missing field(s): #{missing.join(', ')}") unless missing.empty?
      end
      value
    end

    def require_string!(value, context)
      unless value.is_a?(String) && !value.empty?
        raise CheckError.new("invalid_schema", "#{context} must be a non-empty string")
      end

      value
    end

    def require_sha256!(value, context)
      unless value.is_a?(String) && value.match?(/\A[0-9a-f]{64}\z/)
        raise CheckError.new("invalid_schema", "#{context} must be a 64-character lowercase SHA-256 digest")
      end

      value
    end

    def decode_string_list!(value, context, allow_empty: true)
      unless value.is_a?(Array)
        raise CheckError.new("invalid_schema", "#{context} must be an array")
      end
      if !allow_empty && value.empty?
        raise CheckError.new("invalid_schema", "#{context} must not be empty")
      end
      unless value.all? { |entry| entry.is_a?(String) && !entry.empty? }
        raise CheckError.new("invalid_schema", "#{context} entries must be non-empty strings")
      end

      value.dup
    end

    def decode_proposition!(value, context)
      validate_object!(value, allowed_keys: %w[id canonical sha256], context: context)
      id = require_string!(value["id"], "#{context}.id")
      canonical = require_string!(value["canonical"], "#{context}.canonical")
      sha = require_sha256!(value["sha256"], "#{context}.sha256")
      unless sha == sha256_text(canonical)
        raise CheckError.new("invalid_proposition_digest",
                             "#{context}.sha256 does not match the canonical proposition text")
      end

      { "id" => id, "canonical" => canonical, "sha256" => sha }
    end

    def decode_artifact!(value, context)
      validate_object!(value, allowed_keys: %w[id kind sha256], context: context)
      {
        "id" => require_string!(value["id"], "#{context}.id"),
        "kind" => require_string!(value["kind"], "#{context}.kind"),
        "sha256" => require_sha256!(value["sha256"], "#{context}.sha256")
      }
    end

    def decode_proof!(value, context)
      validate_object!(value, allowed_keys: PROOF_KEYS, required_keys: PROOF_REQUIRED_KEYS, context: context)
      basis = require_string!(value["basis"], "#{context}.basis")
      if FINITE_EVIDENCE_BASIS.include?(basis)
        raise CheckError.new("finite_evidence_only",
                             "#{context}.basis #{basis.inspect} is finite evidence, not a proof basis")
      end

      axioms = decode_string_list!(value["axioms"], "#{context}.axioms")
      assumptions = decode_string_list!(value["assumptions"], "#{context}.assumptions")
      discharged = decode_string_list!(value["discharged_assumptions"], "#{context}.discharged_assumptions")
      contracts = decode_string_list!(value["contracts"], "#{context}.contracts")
      unresolved_assumptions = decode_string_list!(value["unresolved_assumptions"],
                                                   "#{context}.unresolved_assumptions")
      unresolved_contracts = decode_string_list!(value["unresolved_contracts"],
                                                 "#{context}.unresolved_contracts")
      depends_on = decode_string_list!(value["depends_on"], "#{context}.depends_on")
      if depends_on.uniq.length != depends_on.length
        raise CheckError.new("invalid_schema", "#{context}.depends_on contains duplicates")
      end
      unless (discharged - assumptions).empty? && (unresolved_assumptions - assumptions).empty?
        raise CheckError.new("invalid_assumption_closure",
                             "#{context} declares discharged or unresolved assumptions outside assumptions")
      end
      unless (unresolved_contracts - contracts).empty?
        raise CheckError.new("invalid_contract_closure",
                             "#{context} declares unresolved contracts outside contracts")
      end

      decoded = {
        "system" => require_string!(value["system"], "#{context}.system"),
        "theorem" => require_string!(value["theorem"], "#{context}.theorem"),
        "theorem_type" => require_string!(value["theorem_type"], "#{context}.theorem_type"),
        "basis" => basis,
        "axioms" => axioms.uniq.sort,
        "assumptions" => assumptions.uniq.sort,
        "discharged_assumptions" => discharged.uniq.sort,
        "contracts" => contracts.uniq.sort,
        "unresolved_assumptions" => unresolved_assumptions.uniq.sort,
        "unresolved_contracts" => unresolved_contracts.uniq.sort,
        "depends_on" => depends_on.sort
      }
      if value.key?("proof_source_sha256")
        decoded["proof_source_sha256"] = require_sha256!(value["proof_source_sha256"],
                                                         "#{context}.proof_source_sha256")
      end
      decoded
    end

    def decode_node!(value, context)
      validate_object!(value, allowed_keys: NODE_KEYS, required_keys: NODE_REQUIRED_KEYS, context: context)
      verification_type = require_string!(value["verification_type"], "#{context}.verification_type")
      unless VERIFICATION_TYPES.include?(verification_type)
        raise CheckError.new("unknown_verification_type",
                             "#{context}.verification_type #{verification_type.inspect} is unknown")
      end

      decoded = {
        "id" => require_string!(value["id"], "#{context}.id"),
        "verification_type" => verification_type,
        "axioms" => decode_string_list!(value["axioms"], "#{context}.axioms").uniq.sort,
        "assumptions" => decode_string_list!(value["assumptions"], "#{context}.assumptions").uniq.sort,
        "discharged_assumptions" =>
          decode_string_list!(value["discharged_assumptions"], "#{context}.discharged_assumptions").uniq.sort,
        "contracts" => decode_string_list!(value["contracts"], "#{context}.contracts").uniq.sort,
        "unresolved_assumptions" =>
          decode_string_list!(value["unresolved_assumptions"], "#{context}.unresolved_assumptions").uniq.sort,
        "unresolved_contracts" =>
          decode_string_list!(value["unresolved_contracts"], "#{context}.unresolved_contracts").uniq.sort,
        "depends_on" => decode_string_list!(value["depends_on"], "#{context}.depends_on").sort
      }
      if decoded["depends_on"].uniq.length != decoded["depends_on"].length
        raise CheckError.new("invalid_schema", "#{context}.depends_on contains duplicates")
      end
      unless (decoded["discharged_assumptions"] - decoded["assumptions"]).empty? &&
             (decoded["unresolved_assumptions"] - decoded["assumptions"]).empty?
        raise CheckError.new("invalid_assumption_closure",
                             "#{context} declares discharged or unresolved assumptions outside assumptions")
      end
      unless (decoded["unresolved_contracts"] - decoded["contracts"]).empty?
        raise CheckError.new("invalid_contract_closure",
                             "#{context} declares unresolved contracts outside contracts")
      end

      %w[theorem theorem_type basis semantics_version].each do |field|
        next unless value.key?(field)

        decoded[field] = require_string!(value[field], "#{context}.#{field}")
      end
      %w[artifact_sha256 input_sha256].each do |field|
        next unless value.key?(field)

        decoded[field] = require_sha256!(value[field], "#{context}.#{field}")
      end
      if value.key?("external_contract")
        decoded["external_contract"] =
          decode_string_list!(value["external_contract"], "#{context}.external_contract").uniq.sort
      end
      if value.key?("toolchain")
        decoded["toolchain"] = decode_string_list!(value["toolchain"], "#{context}.toolchain").uniq.sort
      end
      decoded
    end

    def decode_dependencies!(value, context)
      unless value.is_a?(Array)
        raise CheckError.new("invalid_schema", "#{context} must be an array")
      end

      value.each_with_index.map { |node, index| decode_node!(node, "#{context}[#{index}]") }
    end

    # ---- USAP-18.C1 inventory ------------------------------------------------------------

    def probe_tool_version(executable)
      stdout, _stderr, status = Open3.capture3(executable.to_s, "--version")
      return "unknown" unless status.success?

      line = stdout.lines.map(&:strip).find { |entry| !entry.empty? }
      line || "unknown"
    rescue SystemCallError
      "unavailable"
    end

    def native_trust_inventory_entry
      path = File.join(REPOSITORY_ROOT, "rails_formal/native_evidence_trust.json")
      data = File.file?(path) ? JSON.parse(File.read(path, encoding: "utf-8")) : nil
      keys = Array(data && data["keys"]).map do |key|
        {
          "key_id" => key["key_id"],
          "principal" => key["principal"],
          "algorithm" => key["algorithm"],
          "allowed_tools" => Array(key["allowed_tools"]).sort,
          "allowed_languages" => Array(key["allowed_languages"]).sort,
          "scope" => Array(key["allowed_scopes"]).sort,
          "not_before" => key["not_before"],
          "not_after" => key["not_after"]
        }
      end
      {
        "id" => "external-checker-native-attestation",
        "verification_type" => "external_checker",
        "tool" => "cbmc_kani_attestation",
        "version" => keys.empty? ? "trust_store_absent" : keys.map { |key| key["key_id"] }.join(","),
        "container_type" => "signed_run_attestation",
        "version_source" => "rails_formal/native_evidence_trust.json",
        "artifact_format" => "cbmc_or_kani_attestation_plus_public_key",
        "proof_format" => "external_verifier_attestation",
        "inspection" => {
          "checker_entrypoint" => "rails_formal/native_evidence_trust.json",
          "inspectable_fields" => %w[key_id principal algorithm public_key_pem allowed_tools allowed_languages allowed_scopes not_before not_after],
          "independent_checker" => false,
          "requires_certificate" => true,
          "certificate_independently_checked" => false,
          "proof_externally_checked" => false,
          "externally_trusted" => true,
          "unknown_handling" => "rejected",
          "source_keys" => keys
        },
        "trust_boundary" =>
          "The Lean kernel does not verify these signatures; trust in the pinned key is a review decision."
      }
    end

    def inventory(tool_versions: {}, z3_bin: nil, extra_entries: [])
      versions = tool_versions.transform_keys(&:to_s)
      lean_version = versions.fetch("lean", lean_toolchain_text)
      ruby_version = versions.fetch("ruby", RUBY_VERSION)
      z3_executable = z3_bin || ENV["Z3_BIN"].to_s
      z3_version = versions.fetch("z3") do
        z3_executable.empty? ? "not_configured" : probe_tool_version(z3_executable)
      end

      entries = [
        {
          "id" => "lean-kernel-policy-translation",
          "verification_type" => "lean_kernel",
          "tool" => "lean",
          "version" => lean_version,
          "version_source" => "lean-toolchain",
          "container_type" => "lean_kernel_theorem",
          "certificate_kind" => PC::CERTIFICATE_KIND,
          "module" => "Rails/PolicyCertificate.lean",
          "theorem" => "Rails.PolicyCertificate.check_sound",
          "artifact_format" => "policy_translation_certificate",
          "proof_format" => "lean_kernel_axiom_closure",
          "inspection" => {
            "checker_entrypoint" => "RailsFormal::ExternalVerification.verify_certificate",
            "real_toolchain_commands" => ["lake build --wfail Rails.PolicyCertificate", "lake env lean <generated Check.lean>"],
            "inspectable_fields" => %w[proposition canonical_sha256 artifact_sha256 theorem theorem_type axioms assumptions contracts digests],
            "independent_checker" => true,
            "requires_certificate" => true,
            "certificate_independently_checked" => true,
            "proof_externally_checked" => true,
            "externally_trusted" => false,
            "unknown_handling" => "rejected"
          },
          "trust_boundary" =>
            "Only the Lean canonical and target AST evaluators are constrained; printer, readback, parser, and MRI are not proved."
        },
        {
          "id" => "lean-kernel-policy-composition",
          "verification_type" => "lean_kernel",
          "tool" => "lean",
          "version" => lean_version,
          "version_source" => "lean-toolchain",
          "container_type" => "lean_kernel_two_stage_composition",
          "certificate_kind" => COMP::PATH_KIND,
          "module" => "Rails/PolicyComposition.lean",
          "theorem" => "Rails.PolicyComposition.composite_sound",
          "artifact_format" => "axon_policy_composition_path",
          "proof_format" => "lean_kernel_axiom_closure",
          "inspection" => {
            "checker_entrypoint" => "RailsFormal::ExternalVerification.verify_certificate",
            "real_toolchain_commands" => ["lake build --wfail Rails.PolicyComposition", "lake env lean <generated Check.lean>"],
            "inspectable_fields" => %w[path_id intermediate_artifact stages semantics observation_map relation_direction axioms assumptions contracts],
            "independent_checker" => true,
            "requires_certificate" => true,
            "certificate_independently_checked" => true,
            "proof_externally_checked" => true,
            "externally_trusted" => false,
            "unknown_handling" => "rejected"
          },
          "trust_boundary" =>
            "Two-stage composition binds the exact intermediate AST digest; non-Boolean constructs and runtime semantics remain out of scope."
        },
        {
          "id" => "z3-smt-proof",
          "verification_type" => "smt_proof",
          "tool" => "z3",
          "version" => z3_version,
          "version_source" => z3_executable.empty? ? "unconfigured" : "Z3_BIN probe",
          "container_type" => "smt2_unsat_query",
          "artifact_format" => "smt2_script",
          "proof_format" => "z3_solver_result_optional_proof_term",
          "inspection" => {
            "checker_entrypoint" => "RailsFormal::ExternalVerification.verify_certificate",
            "real_toolchain_commands" => ["z3 -in -T:<timeout> <query"],
            "inspectable_fields" => %w[query_sha256 solver_version verdict stdout_sha256 proof_text_present],
            "independent_checker" => false,
            "requires_certificate" => true,
            "certificate_independently_checked" => false,
            "proof_externally_checked" => false,
            "externally_trusted" => true,
            "unknown_handling" => "rejected"
          },
          "trust_boundary" =>
            "Z3 produces and reports the UNSAT proof/result; no external proof checker verifies the proof object, so this is explicit external trust."
        },
        {
          "id" => "z3-smt-countermodel",
          "verification_type" => "smt_countermodel",
          "tool" => "z3",
          "version" => z3_version,
          "version_source" => z3_executable.empty? ? "unconfigured" : "Z3_BIN probe",
          "container_type" => "smt2_sat_model_query",
          "artifact_format" => "smt2_script_with_get_model",
          "proof_format" => "solver_model_output",
          "inspection" => {
            "checker_entrypoint" => "RailsFormal::ExternalVerification.verify_certificate",
            "real_toolchain_commands" => ["z3 -in -T:<timeout> <query with (get-model)>"],
            "inspectable_fields" => %w[query_sha256 solver_version verdict model model_sha256 stdout_sha256],
            "independent_checker" => true,
            "requires_certificate" => true,
            "certificate_independently_checked" => false,
            "proof_externally_checked" => false,
            "externally_trusted" => true,
            "witness_recheckable" => true,
            "unknown_handling" => "rejected"
          },
          "trust_boundary" =>
            "The model is recorded for inspection and supports counterexample replay; solver/model production remains external trust."
        },
        native_trust_inventory_entry,
        {
          "id" => "generic-external-checker-report",
          "verification_type" => "external_checker",
          "tool" => "declared_external_checker",
          "version" => "recorded_per_certificate",
          "version_source" => "certificate.checker_report.version",
          "container_type" => "external_checker_report",
          "artifact_format" => "checker_output",
          "proof_format" => "external_checker_result",
          "inspection" => {
            "checker_entrypoint" => "RailsFormal::ExternalVerification.verify_certificate",
            "inspectable_fields" => %w[tool version command exit_code output_sha256 proposition_sha256],
            "independent_checker" => false,
            "requires_certificate" => true,
            "certificate_independently_checked" => false,
            "proof_externally_checked" => false,
            "externally_trusted" => true,
            "unknown_handling" => "rejected"
          },
          "trust_boundary" =>
            "External checker reports are bound by declared tool/version/command/output digest but not re-executed or kernel-checked here."
        },
        {
          "id" => "execution-evidence-record",
          "verification_type" => "execution_evidence",
          "tool" => "repository_runtime",
          "version" => ruby_version,
          "version_source" => "RUBY_VERSION",
          "container_type" => "command_execution_record",
          "artifact_format" => "execution_log_and_digests",
          "proof_format" => "execution_observation",
          "inspection" => {
            "checker_entrypoint" => "RailsFormal::ExternalVerification.verify_certificate",
            "inspectable_fields" => %w[command exit_code timed_out skipped tool_versions commit seed input_sha256 output_sha256 log_sha256],
            "independent_checker" => false,
            "requires_certificate" => true,
            "certificate_independently_checked" => false,
            "proof_externally_checked" => false,
            "externally_trusted" => true,
            "unknown_handling" => "rejected"
          },
          "trust_boundary" =>
            "Execution evidence records a run; skipped, timed_out, unknown, or nonzero executions are rejected and never promoted to proof."
        }
      ]

      unless extra_entries.is_a?(Array)
        raise CheckError.new("invalid_schema", "extra_entries must be an array")
      end
      extra_entries.each_with_index do |entry, index|
        context = "extra_entries[#{index}]"
        validate_object!(entry,
                         allowed_keys: %w[
                           id verification_type tool version version_source container_type
                           certificate_kind module theorem artifact_format proof_format inspection trust_boundary
                         ],
                         required_keys: %w[id verification_type tool version inspection trust_boundary],
                         context: context)
        unless VERIFICATION_TYPES.include?(entry["verification_type"])
          raise CheckError.new("unknown_verification_type",
                               "#{context}.verification_type #{entry['verification_type'].inspect} is unknown")
        end
        entries << JSON.parse(JSON.generate(entry))
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => INVENTORY_KIND,
        "repository_commit" => repository_commit,
        "tool_versions" => { "ruby" => ruby_version, "lean" => lean_version, "z3" => z3_version },
        "verification_types" => VERIFICATION_TYPES,
        "entries" => entries,
        "counts_by_type" => entries.group_by { |entry| entry.fetch("verification_type") }
                                   .transform_values(&:length).sort.to_h,
        "inventory_sha256" => digest_json(entries)
      }
    end

    # ---- USAP-18.C2 transitive TCB closure ----------------------------------------------

    def decode_nodes_for_tcb(nodes, context)
      unless nodes.is_a?(Array)
        raise CheckError.new("invalid_schema", "#{context} must be an array")
      end

      nodes.each_with_index.map { |node, index| decode_node!(node, "#{context}[#{index}]") }
    end

    def compute_tcb(nodes, toolchain: [])
      decoded = decode_nodes_for_tcb(nodes, "nodes")
      normalized_toolchain = decode_string_list!(toolchain, "toolchain").uniq.sort

      by_id = {}
      decoded.each do |node|
        if by_id.key?(node.fetch("id"))
          raise CheckError.new("duplicate_node_id", "duplicate node id #{node['id'].inspect}")
        end
        by_id[node.fetch("id")] = node
      end
      decoded.each do |node|
        node.fetch("depends_on").each do |dependency|
          unless by_id.key?(dependency)
            raise CheckError.new("unknown_dependency",
                                 "node #{node['id'].inspect} depends on unknown node #{dependency.inspect}")
          end
        end
      end

      state = {}
      visiting = {}
      visit = lambda do |node_id|
        return if state.key?(node_id)
        if visiting[node_id]
          raise CheckError.new("dependency_cycle", "node dependency cycle involving #{node_id.inspect}")
        end
        visiting[node_id] = true
        by_id.fetch(node_id).fetch("depends_on").each { |dependency| visit.call(dependency) }
        visiting.delete(node_id)
        state[node_id] = true
      end
      decoded.each { |node| visit.call(node.fetch("id")) }

      axioms = decoded.flat_map { |node| node.fetch("axioms") }.uniq.sort
      assumptions = decoded.flat_map { |node| node.fetch("assumptions") }.uniq.sort
      discharged = decoded.flat_map { |node| node.fetch("discharged_assumptions") }.uniq.sort
      unresolved_assumptions = decoded.flat_map { |node| node.fetch("unresolved_assumptions") }.uniq.sort
      unresolved_contracts = decoded.flat_map { |node| node.fetch("unresolved_contracts") }.uniq.sort
      contracts = (decoded.flat_map { |node| node.fetch("contracts") } +
                   decoded.flat_map { |node| node.fetch("external_contract", []) }).uniq.sort
      semantics_versions = decoded.filter_map { |node| node["semantics_version"] }.uniq.sort
      external_contracts = decoded.flat_map { |node| node.fetch("external_contract", []) }.uniq.sort
      node_toolchain = decoded.flat_map { |node| node.fetch("toolchain", []) }.uniq.sort
      toolchain_closure = (normalized_toolchain + node_toolchain).uniq.sort
      disallowed_axioms = axioms - STANDARD_AXIOMS

      status = if disallowed_axioms.empty? && unresolved_assumptions.empty? && unresolved_contracts.empty?
                 "closed"
               else
                 "unsafe"
               end

      closure = {
        "axioms" => axioms,
        "assumptions" => assumptions,
        "discharged_assumptions" => discharged,
        "unresolved_assumptions" => unresolved_assumptions,
        "contracts" => contracts,
        "unresolved_contracts" => unresolved_contracts,
        "semantics_versions" => semantics_versions,
        "external_contracts" => external_contracts,
        "toolchain" => toolchain_closure,
        "disallowed_axioms" => disallowed_axioms
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => TCB_KIND,
        "status" => status,
        "nodes" => decoded.map do |node|
          { "id" => node.fetch("id"), "verification_type" => node.fetch("verification_type"),
            "depends_on" => node.fetch("depends_on") }
        end,
        "axioms" => closure.fetch("axioms"),
        "assumptions" => closure.fetch("assumptions"),
        "discharged_assumptions" => closure.fetch("discharged_assumptions"),
        "unresolved_assumptions" => closure.fetch("unresolved_assumptions"),
        "contracts" => closure.fetch("contracts"),
        "unresolved_contracts" => closure.fetch("unresolved_contracts"),
        "semantics_versions" => closure.fetch("semantics_versions"),
        "external_contracts" => closure.fetch("external_contracts"),
        "toolchain" => closure.fetch("toolchain"),
        "disallowed_axioms" => closure.fetch("disallowed_axioms"),
        "tcb_sha256" => digest_json(closure)
      }
    end

    def compute_tcb_report(nodes, toolchain: [])
      compute_tcb(nodes, toolchain: toolchain)
    rescue CheckError => error
      rejected_document(error.reason, error.message, extra: { "kind" => TCB_KIND })
    end

    def ensure_tcb_closed!(tcb)
      return tcb if tcb.fetch("status") == "closed"

      disallowed = Array(tcb["disallowed_axioms"])
      if disallowed.any? { |axiom| axiom == "sorryAx" || axiom.include?("sorry") }
        raise CheckError.new("sorry_or_unapproved_axiom",
                             "TCB closure contains sorry/disallowed axiom(s): #{disallowed.join(', ')}")
      elsif !disallowed.empty?
        raise CheckError.new("unsafe_axioms",
                             "TCB closure contains disallowed axiom(s): #{disallowed.join(', ')}")
      elsif !Array(tcb["unresolved_assumptions"]).empty?
        raise CheckError.new("unresolved_assumption",
                             "TCB closure has unresolved assumption(s): #{tcb['unresolved_assumptions'].join(', ')}")
      elsif !Array(tcb["unresolved_contracts"]).empty?
        raise CheckError.new("unresolved_contract",
                             "TCB closure has unresolved contract(s): #{tcb['unresolved_contracts'].join(', ')}")
      else
        raise CheckError.new("tcb_unsafe", "TCB closure is not closed")
      end
    end

    # ---- Proposition / artifact projections (binding, not proof generation) --------------

    def policy_translation_proposition_canonical(check)
      PC.canonical_json({
        "checker" => "Rails.PolicyCertificate.check",
        "theorem" => "Rails.PolicyCertificate.check_sound",
        "input_ast" => check.fetch("input_ast"),
        "output_ast" => check.fetch("output_ast"),
        "type_env" => check.fetch("type_env"),
        "derivation" => check.fetch("derivation")
      })
    end

    def proposition_for_policy_translation(document)
      check = PC.check_document(document)
      unless check.fetch("status") == "accepted"
        raise CheckError.new(check.fetch("reason"), check.fetch("detail"))
      end

      policy_translation_proposition_canonical(check)
    end

    def artifact_sha_for_policy_translation(document)
      check = PC.check_document(document)
      unless check.fetch("status") == "accepted"
        raise CheckError.new(check.fetch("reason"), check.fetch("detail"))
      end

      PC.digest_json(check.fetch("output_ast"))
    end

    def composition_proposition_canonical(comp)
      stages = comp.fetch("stages").map do |stage|
        {
          "stage_id" => stage.fetch("stage_id"),
          "semantics" => stage.fetch("semantics"),
          "preconditions" => stage.fetch("preconditions"),
          "postconditions" => stage.fetch("postconditions"),
          "observation_map" => stage.fetch("observation_map"),
          "relation_direction" => stage.fetch("relation_direction"),
          "input_sha256" => stage.fetch("input_sha256"),
          "output_sha256" => stage.fetch("output_sha256"),
          "proof" => stage.fetch("proof")
        }
      end
      PC.canonical_json({
        "checker" => "Rails.PolicyComposition.check_document",
        "theorem" => "Rails.PolicyComposition.composite_sound",
        "path_id" => comp.fetch("path_id"),
        "required_observations" => comp.fetch("path_document").fetch("required_observations"),
        "relation_direction" => comp.fetch("relation_direction"),
        "intermediate_artifact" => comp.fetch("intermediate_artifact"),
        "stages" => stages,
        "observation_map" => comp.fetch("observation_map"),
        "transitive_proof" => comp.fetch("transitive_proof")
      })
    end

    def proposition_for_policy_composition(document)
      comp = COMP.check_document(document)
      unless comp.fetch("status") == "accepted"
        raise CheckError.new(comp.fetch("reason"), comp.fetch("detail"))
      end

      composition_proposition_canonical(comp)
    end

    def artifact_sha_for_policy_composition(document)
      comp = COMP.check_document(document)
      unless comp.fetch("status") == "accepted"
        raise CheckError.new(comp.fetch("reason"), comp.fetch("detail"))
      end

      comp.fetch("stages").last.fetch("output_sha256")
    end

    def smt_proposition_canonical(query, mode)
      PC.canonical_json({
        "checker" => "z3",
        "mode" => mode,
        "query_sha256" => sha256_text(query)
      })
    end

    def smt_artifact_sha(query)
      sha256_text(query)
    end

    def external_checker_proposition_canonical(report)
      PC.canonical_json({
        "checker" => "external_checker",
        "tool" => report.fetch("tool"),
        "version" => report.fetch("version"),
        "command" => report.fetch("command"),
        "exit_code" => report.fetch("exit_code"),
        "output_sha256" => sha256_text(report.fetch("output"))
      })
    end

    def execution_proposition_canonical(execution)
      PC.canonical_json({
        "checker" => "execution_evidence",
        "command" => execution.fetch("command"),
        "exit_code" => execution.fetch("exit_code"),
        "timed_out" => execution.fetch("timed_out"),
        "skipped" => execution.fetch("skipped"),
        "tool_versions" => execution.fetch("tool_versions"),
        "commit" => execution.fetch("commit"),
        "seed" => execution.fetch("seed"),
        "input_artifact_sha256" => execution.fetch("input_artifact_sha256"),
        "output_artifact_sha256" => execution.fetch("output_artifact_sha256"),
        "log_sha256" => sha256_text(execution.fetch("log"))
      })
    end

    # ---- Builders (kept separate from verification) --------------------------------------

    def build_policy_translation_certificate(document,
                                             certificate_id: "policy_translation_certificate",
                                             proof_overrides: {})
      check = PC.check_document(document)
      unless check.fetch("status") == "accepted"
        raise CheckError.new(check.fetch("reason"), check.fetch("detail"))
      end

      canonical = policy_translation_proposition_canonical(check)
      default_proof = {
        "system" => "lean",
        "theorem" => "Rails.PolicyCertificate.check_sound",
        "theorem_type" => "policy_translation_check_sound",
        "basis" => "kernel_theorem",
        "axioms" => STANDARD_AXIOMS.sort,
        "assumptions" => [
          "Only the Boolean var/lit/not/short-circuit-and/or fragment is accepted.",
          "Eligible environments satisfy types.valid = true and EnvCompatible env types.toVarTypes."
        ],
        "discharged_assumptions" => [],
        "contracts" => [
          "The Ruby printer, Ripper readback, Ruby parser, and MRI runtime are outside the Lean AST theorem."
        ],
        "unresolved_assumptions" => [],
        "unresolved_contracts" => [],
        "depends_on" => []
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => CERTIFICATE_KIND,
        "certificate_id" => certificate_id,
        "verification_type" => "policy_translation",
        "proposition" => {
          "id" => "rails_policy_translation_check_sound",
          "canonical" => canonical,
          "sha256" => sha256_text(canonical)
        },
        "artifact" => {
          "id" => "policy_translation_output_ast",
          "kind" => "policy_translation_output_ast",
          "sha256" => PC.digest_json(check.fetch("output_ast"))
        },
        "proof" => default_proof.merge(proof_overrides),
        "dependencies" => [],
        "policy_certificate" => document
      }
    end

    def composition_stage_nodes(comp)
      previous = nil
      comp.fetch("stages").map do |stage|
        proof = stage.fetch("proof")
        node = {
          "id" => stage.fetch("stage_id"),
          "verification_type" => "lean_kernel",
          "theorem" => proof.fetch("theorem"),
          "theorem_type" => proof.fetch("theorem_type"),
          "basis" => proof.fetch("basis"),
          "axioms" => Array(proof.fetch("axioms")).uniq.sort,
          "assumptions" => Array(proof.fetch("assumptions")).uniq.sort,
          "discharged_assumptions" => [],
          "contracts" => Array(proof.fetch("external_dependencies")).uniq.sort,
          "unresolved_assumptions" => [],
          "unresolved_contracts" => [],
          "depends_on" => previous ? [previous] : [],
          "artifact_sha256" => stage.fetch("output_sha256"),
          "input_sha256" => stage.fetch("input_sha256"),
          "semantics_version" => PC.canonical_json(stage.fetch("semantics")),
          "external_contract" => Array(proof.fetch("external_dependencies")).uniq.sort
        }
        previous = stage.fetch("stage_id")
        node
      end
    end

    def build_policy_composition_certificate(document,
                                             certificate_id: "policy_composition_certificate",
                                             proof_overrides: {})
      comp = COMP.check_document(document)
      unless comp.fetch("status") == "accepted"
        raise CheckError.new(comp.fetch("reason"), comp.fetch("detail"))
      end

      canonical = composition_proposition_canonical(comp)
      stage_nodes = composition_stage_nodes(comp)
      assumptions = stage_nodes.flat_map { |node| node.fetch("assumptions") }.uniq.sort
      contracts = stage_nodes.flat_map { |node| node.fetch("contracts") }.uniq.sort
      axioms = stage_nodes.flat_map { |node| node.fetch("axioms") }.uniq.sort
      default_proof = {
        "system" => "lean",
        "theorem" => "Rails.PolicyComposition.composite_sound",
        "theorem_type" => "policy_composition_composite_sound",
        "basis" => "kernel_theorem",
        "axioms" => axioms,
        "assumptions" => assumptions,
        "discharged_assumptions" => [],
        "contracts" => contracts,
        "unresolved_assumptions" => [],
        "unresolved_contracts" => [],
        "depends_on" => stage_nodes.map { |node| node.fetch("id") }.sort
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => CERTIFICATE_KIND,
        "certificate_id" => certificate_id,
        "verification_type" => "policy_composition",
        "proposition" => {
          "id" => "rails_policy_composition_composite_sound",
          "canonical" => canonical,
          "sha256" => sha256_text(canonical)
        },
        "artifact" => {
          "id" => "policy_composition_output_ast",
          "kind" => "policy_composition_output_ast",
          "sha256" => comp.fetch("stages").last.fetch("output_sha256")
        },
        "proof" => default_proof.merge(proof_overrides),
        "dependencies" => stage_nodes,
        "policy_path" => document
      }
    end

    def build_lean_theorem_certificate(proof_source:, theorem:, proposition:,
                                       theorem_type: nil, axioms: [], assumptions: [],
                                       contracts: [], certificate_id: "lean_theorem_certificate")
      source = require_string!(proof_source, "proof_source")
      theorem_name = require_string!(theorem, "theorem")
      unless theorem_name.match?(/\A[A-Za-z_][A-Za-z0-9_'.]*\z/)
        raise CheckError.new("invalid_schema", "theorem must be a Lean identifier")
      end

      canonical = proposition_text(proposition)
      source_sha = sha256_text(source)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => CERTIFICATE_KIND,
        "certificate_id" => certificate_id,
        "verification_type" => "lean_theorem",
        "proposition" => {
          "id" => theorem_name,
          "canonical" => canonical,
          "sha256" => sha256_text(canonical)
        },
        "artifact" => {
          "id" => "lean_proof_source",
          "kind" => "lean_proof_source",
          "sha256" => source_sha
        },
        "proof" => {
          "system" => "lean",
          "theorem" => theorem_name,
          "theorem_type" => theorem_type || canonical,
          "basis" => "kernel_theorem",
          "axioms" => Array(axioms).uniq.sort,
          "assumptions" => Array(assumptions).uniq.sort,
          "discharged_assumptions" => [],
          "contracts" => Array(contracts).uniq.sort,
          "unresolved_assumptions" => [],
          "unresolved_contracts" => [],
          "depends_on" => [],
          "proof_source_sha256" => source_sha
        },
        "dependencies" => [],
        "proof_source" => source
      }
    end

    def build_smt_certificate(query:, mode:, certificate_id: "smt_certificate",
                              timeout_seconds: nil, proof_overrides: {})
      query_text = require_string!(query, "query")
      unless %w[unsat sat].include?(mode)
        raise CheckError.new("invalid_schema", "smt mode must be unsat or sat")
      end

      verification_type = mode == "unsat" ? "smt_proof" : "smt_countermodel"
      canonical = smt_proposition_canonical(query_text, mode)
      default_proof = {
        "system" => "z3",
        "theorem" => mode == "unsat" ? "smt_unsat_query" : "smt_sat_countermodel",
        "theorem_type" => "smt2_query",
        "basis" => "smt_solver_result",
        "axioms" => [],
        "assumptions" => ["SMT-LIB theory semantics and Z3 solver soundness"],
        "discharged_assumptions" => [],
        "contracts" => [
          "Z3 solver result is external trust; no independent proof checker verified the SMT proof object."
        ],
        "unresolved_assumptions" => [],
        "unresolved_contracts" => [],
        "depends_on" => []
      }
      certificate = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => CERTIFICATE_KIND,
        "certificate_id" => certificate_id,
        "verification_type" => verification_type,
        "proposition" => {
          "id" => "z3_#{mode}_query",
          "canonical" => canonical,
          "sha256" => sha256_text(canonical)
        },
        "artifact" => {
          "id" => "smt2_query",
          "kind" => "smt2_query",
          "sha256" => smt_artifact_sha(query_text)
        },
        "proof" => default_proof.merge(proof_overrides),
        "dependencies" => [],
        "smt_query" => query_text
      }
      certificate["smt_timeout_seconds"] = timeout_seconds if timeout_seconds
      certificate
    end

    def build_external_checker_certificate(tool:, version:, command:, output:, exit_code:,
                                           proposition:, certificate_id: "external_checker_certificate")
      report = {
        "tool" => require_string!(tool, "tool"),
        "version" => require_string!(version, "version"),
        "command" => require_string!(command, "command"),
        "exit_code" => exit_code,
        "output" => require_string!(output, "output")
      }
      canonical = external_checker_proposition_canonical(report)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => CERTIFICATE_KIND,
        "certificate_id" => certificate_id,
        "verification_type" => "external_checker",
        "proposition" => {
          "id" => "external_checker_proposition",
          "canonical" => canonical,
          "sha256" => sha256_text(canonical)
        },
        "artifact" => {
          "id" => "external_checker_output",
          "kind" => "external_checker_output",
          "sha256" => sha256_text(report.fetch("output"))
        },
        "proof" => {
          "system" => report.fetch("tool"),
          "theorem" => "external_checker_result",
          "theorem_type" => "external_checker_report",
          "basis" => "external_checker_report",
          "axioms" => [],
          "assumptions" => [],
          "discharged_assumptions" => [],
          "contracts" => ["External checker output is recorded but not independently verified."],
          "unresolved_assumptions" => [],
          "unresolved_contracts" => [],
          "depends_on" => []
        },
        "dependencies" => [],
        "checker_report" => report
      }
    end

    def build_execution_evidence_certificate(command:, exit_code:, timed_out:, skipped:,
                                             tool_versions:, commit:, seed:,
                                             input_artifact_sha256:, output_artifact_sha256:,
                                             log:, proposition:,
                                             certificate_id: "execution_evidence_certificate")
      execution = {
        "command" => require_string!(command, "command"),
        "exit_code" => exit_code,
        "timed_out" => timed_out,
        "skipped" => skipped,
        "tool_versions" => tool_versions,
        "commit" => require_string!(commit, "commit"),
        "seed" => seed,
        "input_artifact_sha256" => require_sha256!(input_artifact_sha256, "input_artifact_sha256"),
        "output_artifact_sha256" => require_sha256!(output_artifact_sha256, "output_artifact_sha256"),
        "log" => require_string!(log, "log")
      }
      canonical = proposition_text(proposition)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => CERTIFICATE_KIND,
        "certificate_id" => certificate_id,
        "verification_type" => "execution_evidence",
        "proposition" => {
          "id" => "execution_evidence_proposition",
          "canonical" => canonical,
          "sha256" => sha256_text(canonical)
        },
        "artifact" => {
          "id" => "execution_log",
          "kind" => "execution_log",
          "sha256" => sha256_text(execution.fetch("log"))
        },
        "proof" => {
          "system" => "execution",
          "theorem" => "execution_evidence",
          "theorem_type" => "execution_evidence",
          "basis" => "execution_record",
          "axioms" => [],
          "assumptions" => [],
          "discharged_assumptions" => [],
          "contracts" => ["Execution evidence is a recorded local run and is not a formal proof."],
          "unresolved_assumptions" => [],
          "unresolved_contracts" => [],
          "depends_on" => []
        },
        "dependencies" => [],
        "execution" => execution
      }
    end

    # ---- Certificate decode -----------------------------------------------------------------

    def decode_certificate!(certificate)
      unless certificate.is_a?(Hash)
        raise CheckError.new("invalid_schema", "certificate must be an object")
      end
      unless certificate["schema_version"] == SCHEMA_VERSION
        raise CheckError.new("unsupported_schema_version",
                             "certificate.schema_version must be #{SCHEMA_VERSION}")
      end
      unless certificate["kind"] == CERTIFICATE_KIND
        raise CheckError.new("invalid_schema", "certificate.kind must be #{CERTIFICATE_KIND.inspect}")
      end

      verification_type = certificate["verification_type"]
      unless verification_type.is_a?(String) && CERTIFICATE_TYPES.include?(verification_type)
        raise CheckError.new("unknown_verification_type",
                             "certificate.verification_type #{verification_type.inspect} is unknown")
      end
      allowed = BASE_CERT_KEYS + EXTRA_CERT_KEYS.fetch(verification_type)
      required = BASE_CERT_KEYS + REQUIRED_CERT_KEYS.fetch(verification_type)
      validate_object!(certificate, allowed_keys: allowed, required_keys: required, context: "certificate")
      certificate_id = require_string!(certificate["certificate_id"], "certificate.certificate_id")
      proposition = decode_proposition!(certificate["proposition"], "certificate.proposition")
      artifact = decode_artifact!(certificate["artifact"], "certificate.artifact")
      proof = decode_proof!(certificate["proof"], "certificate.proof")
      dependencies = decode_dependencies!(certificate["dependencies"], "certificate.dependencies")

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => CERTIFICATE_KIND,
        "certificate_id" => certificate_id,
        "verification_type" => verification_type,
        "proposition" => proposition,
        "artifact" => artifact,
        "proof" => proof,
        "dependencies" => dependencies,
        "raw" => certificate
      }
    end

    def node_verification_type(certificate_type)
      case certificate_type
      when "policy_translation", "policy_composition", "lean_theorem" then "lean_kernel"
      when "smt_proof" then "smt_proof"
      when "smt_countermodel" then "smt_countermodel"
      when "external_checker" then "external_checker"
      when "execution_evidence" then "execution_evidence"
      else raise CheckError.new("unknown_verification_type", "unknown type #{certificate_type.inspect}")
      end
    end

    def certificate_node(cert, proof, artifact, additional_contracts: [])
      contracts = (Array(proof["contracts"]) + Array(additional_contracts)).uniq.sort
      node = {
        "id" => cert.fetch("certificate_id"),
        "verification_type" => node_verification_type(cert.fetch("verification_type")),
        "theorem" => proof.fetch("theorem"),
        "theorem_type" => proof.fetch("theorem_type"),
        "basis" => proof.fetch("basis"),
        "axioms" => Array(proof["axioms"]).uniq.sort,
        "assumptions" => Array(proof["assumptions"]).uniq.sort,
        "discharged_assumptions" => Array(proof["discharged_assumptions"]).uniq.sort,
        "contracts" => contracts,
        "unresolved_assumptions" => Array(proof["unresolved_assumptions"]).uniq.sort,
        "unresolved_contracts" => Array(proof["unresolved_contracts"]).uniq.sort,
        "depends_on" => Array(proof["depends_on"]).uniq.sort,
        "artifact_sha256" => artifact.fetch("sha256")
      }
      node["external_contract"] = contracts.dup
      node
    end

    def check_proof_shape!(proof, system:, theorem:, basis:)
      unless proof.fetch("system") == system
        raise CheckError.new("unknown_proof_system",
                             "proof.system #{proof['system'].inspect} is not #{system.inspect}")
      end
      unless proof.fetch("theorem") == theorem
        raise CheckError.new("theorem_mismatch",
                             "proof.theorem #{proof['theorem'].inspect} is not #{theorem.inspect}")
      end
      unless proof.fetch("basis") == basis
        raise CheckError.new("unexpected_proof_basis",
                             "proof.basis #{proof['basis'].inspect} is not #{basis.inspect}")
      end
    end

    def compare_axiom_closure!(declared, actual)
      declared_sorted = Array(declared).map(&:to_s).uniq.sort
      actual_sorted = Array(actual).map(&:to_s).uniq.sort
      unless declared_sorted == actual_sorted
        raise CheckError.new("axiom_closure_mismatch",
                             "declared axioms #{declared_sorted.inspect} do not match actual #{actual_sorted.inspect}")
      end
      disallowed = actual_sorted - STANDARD_AXIOMS
      if disallowed.any? { |axiom| axiom == "sorryAx" || axiom.include?("sorry") }
        raise CheckError.new("sorry_or_unapproved_axiom",
                             "proof depends on sorry/disallowed axiom(s): #{disallowed.join(', ')}")
      elsif !disallowed.empty?
        raise CheckError.new("unsafe_axioms", "proof depends on disallowed axiom(s): #{disallowed.join(', ')}")
      end
      actual_sorted
    end

    # ---- C2/C3 certificate verification --------------------------------------------------

    def default_toolchain
      ["lean=#{lean_toolchain_text}", "ruby=#{RUBY_VERSION}"]
    end

    def verify_certificate(certificate, expected_proposition:, expected_artifact_sha256: nil,
                           required: true, toolchain: [], z3_bin: nil, external_trust: [])
      trust = Array(external_trust)
      if certificate.nil?
        trust = ["No independent certificate was supplied; the claim is not proved and rests on explicit external trust."] + trust
        if required
          return rejected_document(
            "missing_certificate",
            "an independent verification certificate is required; missing certificate is not a proof",
            extra: { "certificate_present" => false, "tcb" => nil, "external_trust" => trust }
          )
        end

        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => REPORT_KIND,
          "status" => "external_trust_unchecked",
          "check" => false,
          "proof_proved" => false,
          "certificate_present" => false,
          "external_trust" => trust,
          "guarantee" => "external_trust_only",
          "machine_guarantee" => false
        }
      end

      cert = decode_certificate!(certificate)
      expected_canonical = proposition_text(expected_proposition)
      expected_sha = sha256_text(expected_canonical)
      proposition = cert.fetch("proposition")
      unless proposition.fetch("canonical") == expected_canonical &&
             proposition.fetch("sha256") == expected_sha
        raise CheckError.new("proposition_mismatch",
                             "certificate proposition does not match the independently supplied expected proposition")
      end

      artifact = cert.fetch("artifact")
      if expected_artifact_sha256
        expected_artifact = require_sha256!(expected_artifact_sha256, "expected_artifact_sha256")
        unless artifact.fetch("sha256") == expected_artifact
          raise CheckError.new("artifact_mismatch",
                               "certificate artifact digest does not match the independently supplied expected artifact")
        end
      end

      proof = cert.fetch("proof")
      preliminary_node = certificate_node(cert, proof, artifact)
      nodes_before = cert.fetch("dependencies") + [preliminary_node]
      resolved_toolchain = toolchain.nil? || toolchain.empty? ? default_toolchain : toolchain
      preliminary_tcb = compute_tcb(nodes_before, toolchain: resolved_toolchain)
      ensure_tcb_closed!(preliminary_tcb)

      verified = case cert.fetch("verification_type")
                 when "policy_translation"
                   verify_policy_translation(cert, proposition, artifact)
                 when "policy_composition"
                   verify_policy_composition(cert, proposition, artifact)
                 when "lean_theorem"
                   verify_lean_theorem(cert, proposition, artifact)
                 when "smt_proof", "smt_countermodel"
                   verify_smt(cert, proposition, artifact, z3_bin: z3_bin)
                 when "external_checker"
                   verify_external_checker(cert, proposition, artifact)
                 when "execution_evidence"
                   verify_execution_evidence(cert, proposition, artifact)
                 else
                   raise CheckError.new("unknown_verification_type",
                                        "unsupported verification type #{cert['verification_type'].inspect}")
                 end

      actual_proof = verified.fetch("proof", proof)
      final_node = certificate_node(cert, actual_proof, artifact,
                                    additional_contracts: verified.fetch("additional_contracts", []))
      final_nodes = (cert.fetch("dependencies") + Array(verified.fetch("extra_nodes", [])) + [final_node])
      final_tcb = compute_tcb(final_nodes, toolchain: resolved_toolchain)
      ensure_tcb_closed!(final_tcb)

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "status" => verified.fetch("status"),
        "check" => verified.fetch("check"),
        "proof_proved" => verified.fetch("proof_proved"),
        "certificate_present" => true,
        "certificate_id" => cert.fetch("certificate_id"),
        "verification_type" => cert.fetch("verification_type"),
        "proposition" => proposition,
        "artifact" => artifact,
        "proof" => actual_proof,
        "tcb" => final_tcb,
        "external_trust" => (Array(verified.fetch("external_trust", [])) + trust).uniq,
        "real_toolchain" => verified.fetch("real_toolchain"),
        "guarantee" => verified.fetch("guarantee"),
        "machine_guarantee" => false,
        "details" => verified.fetch("details", {}),
        "trust_boundary" => verified.fetch("trust_boundary", [])
      }
    rescue CheckError => error
      rejected_document(error.reason, error.message,
                        extra: { "certificate_present" => !certificate.nil? })
    rescue PC::CheckError => error
      rejected_document(error.reason, error.message,
                        extra: { "certificate_present" => !certificate.nil? })
    rescue COMP::CheckError => error
      rejected_document(error.reason, error.message,
                        extra: { "certificate_present" => !certificate.nil? })
    rescue PWC::InvalidSpec => error
      rejected_document("lean_toolchain_rejected", error.message,
                        extra: { "certificate_present" => !certificate.nil? })
    rescue SystemCallError => error
      rejected_document("toolchain_unavailable", "#{error.class}: #{error.message}",
                        extra: { "certificate_present" => !certificate.nil? })
    rescue JSON::ParserError, TypeError, ArgumentError => error
      rejected_document("invalid_schema", "#{error.class}: #{error.message}",
                        extra: { "certificate_present" => !certificate.nil? })
    end

    def verify_policy_translation(cert, proposition, artifact)
      document = cert.fetch("raw").fetch("policy_certificate")
      check = PC.check_document(document)
      unless check.fetch("status") == "accepted"
        raise CheckError.new(check.fetch("reason"), check.fetch("detail") || "policy translation certificate rejected")
      end

      derived = policy_translation_proposition_canonical(check)
      unless proposition.fetch("canonical") == derived
        raise CheckError.new("proposition_artifact_mismatch",
                             "certificate proposition does not match the bound policy translation artifact")
      end
      derived_artifact = PC.digest_json(check.fetch("output_ast"))
      unless artifact.fetch("kind") == "policy_translation_output_ast" &&
             artifact.fetch("sha256") == derived_artifact
        raise CheckError.new("artifact_mismatch",
                             "certificate artifact does not match the policy translation output AST")
      end

      proof = cert.fetch("proof")
      check_proof_shape!(proof, system: "lean",
                                theorem: "Rails.PolicyCertificate.check_sound",
                                basis: "kernel_theorem")
      lean = PC.check_with_lean(document)
      unless lean.fetch("status") == "checked" && lean.fetch("result") == true
        reason = lean["reason"] || "lean_toolchain_rejected"
        raise CheckError.new(reason, lean.inspect)
      end
      actual_axioms = compare_axiom_closure!(proof.fetch("axioms"), lean.fetch("axioms"))

      {
        "status" => "verified",
        "check" => true,
        "proof_proved" => true,
        "guarantee" => "ast_evaluators_only",
        "real_toolchain" => {
          "lean" => {
            "status" => lean.fetch("status"),
            "theorem" => lean.fetch("theorem"),
            "axioms" => actual_axioms,
            "toolchain" => lean_toolchain_text
          }
        },
        "external_trust" => proof.fetch("contracts"),
        "details" => { "policy_check" => check, "lean" => lean },
        "trust_boundary" => [
          "Only the Lean canonical and target AST evaluators are constrained by check_sound.",
          "The Ruby printer, Ripper readback, parser, and MRI runtime are not proved."
        ]
      }
    end

    def stage_node_signature(node)
      {
        "verification_type" => node.fetch("verification_type"),
        "theorem" => node["theorem"],
        "theorem_type" => node["theorem_type"],
        "basis" => node["basis"],
        "axioms" => node.fetch("axioms").uniq.sort,
        "assumptions" => node.fetch("assumptions").uniq.sort,
        "discharged_assumptions" => node.fetch("discharged_assumptions").uniq.sort,
        "contracts" => node.fetch("contracts").uniq.sort,
        "unresolved_assumptions" => node.fetch("unresolved_assumptions").uniq.sort,
        "unresolved_contracts" => node.fetch("unresolved_contracts").uniq.sort,
        "depends_on" => node.fetch("depends_on").uniq.sort,
        "artifact_sha256" => node["artifact_sha256"],
        "input_sha256" => node["input_sha256"],
        "semantics_version" => node["semantics_version"],
        "external_contract" => Array(node["external_contract"]).uniq.sort
      }
    end

    def verify_policy_composition(cert, proposition, artifact)
      document = cert.fetch("raw").fetch("policy_path")
      comp = COMP.check_document(document)
      unless comp.fetch("status") == "accepted"
        raise CheckError.new(comp.fetch("reason"), comp.fetch("detail") || "policy composition rejected")
      end

      derived = composition_proposition_canonical(comp)
      unless proposition.fetch("canonical") == derived
        raise CheckError.new("proposition_artifact_mismatch",
                             "certificate proposition does not match the bound policy composition path")
      end
      final_sha = comp.fetch("stages").last.fetch("output_sha256")
      unless artifact.fetch("kind") == "policy_composition_output_ast" &&
             artifact.fetch("sha256") == final_sha
        raise CheckError.new("artifact_mismatch",
                             "certificate artifact does not match the policy composition output AST")
      end

      derived_nodes = composition_stage_nodes(comp)
      by_id = cert.fetch("dependencies").to_h { |node| [node.fetch("id"), node] }
      derived_nodes.each do |derived_node|
        provided = by_id[derived_node.fetch("id")]
        if provided.nil? ||
           canonical_json(stage_node_signature(provided)) != canonical_json(stage_node_signature(derived_node))
          raise CheckError.new("dependency_closure_mismatch",
                               "stage dependency #{derived_node['id'].inspect} does not match the checked composition stage")
        end
      end

      proof = cert.fetch("proof")
      expected_assumptions = derived_nodes.flat_map { |node| node.fetch("assumptions") }.uniq.sort
      expected_contracts = derived_nodes.flat_map { |node| node.fetch("contracts") }.uniq.sort
      expected_depends = derived_nodes.map { |node| node.fetch("id") }.uniq.sort
      unless proof.fetch("assumptions").uniq.sort == expected_assumptions
        raise CheckError.new("assumption_closure_mismatch",
                             "proof assumptions do not match the transitive stage assumptions")
      end
      unless proof.fetch("contracts").uniq.sort == expected_contracts
        raise CheckError.new("contract_closure_mismatch",
                             "proof contracts do not match the transitive stage external dependencies")
      end
      unless proof.fetch("depends_on").uniq.sort == expected_depends
        raise CheckError.new("dependency_closure_mismatch",
                             "proof depends_on does not name every composed stage")
      end

      check_proof_shape!(proof, system: "lean",
                                theorem: "Rails.PolicyComposition.composite_sound",
                                basis: "kernel_theorem")
      lean = COMP.check_with_lean(document)
      unless lean.fetch("status") == "checked" && lean.fetch("result") == true
        reason = lean["reason"] || "lean_toolchain_rejected"
        raise CheckError.new(reason, lean.inspect)
      end
      actual_axioms = compare_axiom_closure!(proof.fetch("axioms"), lean.fetch("axioms"))

      {
        "status" => "verified",
        "check" => true,
        "proof_proved" => true,
        "guarantee" => "ast_evaluators_only",
        "real_toolchain" => {
          "lean" => {
            "status" => lean.fetch("status"),
            "theorem" => "Rails.PolicyComposition.composite_sound",
            "theorems" => Array(lean["theorems"]).sort,
            "axioms" => actual_axioms,
            "toolchain" => lean_toolchain_text
          }
        },
        "external_trust" => proof.fetch("contracts"),
        "details" => { "composition_check" => comp, "lean" => lean },
        "extra_nodes" => [],
        "trust_boundary" => [
          "The composite theorem binds the exact intermediate AST and semantics versions through real Lean kernel execution.",
          "Ruby printer, Ripper readback, parser, and MRI runtime remain outside the Lean theorem."
        ]
      }
    end

    def verify_lean_theorem(cert, proposition, artifact)
      raw = cert.fetch("raw")
      source = require_string!(raw["proof_source"], "certificate.proof_source")
      source_sha = sha256_text(source)
      unless artifact.fetch("kind") == "lean_proof_source" && artifact.fetch("sha256") == source_sha
        raise CheckError.new("artifact_mismatch",
                             "certificate artifact digest does not match the supplied Lean proof source")
      end

      proof = cert.fetch("proof")
      check_proof_shape!(proof, system: "lean", theorem: proof.fetch("theorem"),
                                basis: "kernel_theorem")
      unless proof.key?("proof_source_sha256")
        raise CheckError.new("invalid_schema", "proof.proof_source_sha256 is required for lean_theorem")
      end
      unless proof.fetch("proof_source_sha256") == source_sha
        raise CheckError.new("proof_digest_mismatch",
                             "proof.proof_source_sha256 does not match the Lean proof source")
      end

      log = nil
      Dir.mktmpdir("axon-external-lean-") do |directory|
        proof_path = File.join(directory, "Proof.lean")
        File.write(proof_path, source, encoding: "utf-8")
        claim = {
          "kernel" => { "mode" => "embedded_source" },
          "spec" => { "source" => proof_path },
          "implementation" => {},
          "theorem" => {}
        }
        log = PWC.run_equivalence_kernel_check(
          claim: claim,
          claim_sha256: proposition.fetch("sha256"),
          expected: proposition.fetch("canonical"),
          theorem: proof.fetch("theorem"),
          root: REPOSITORY_ROOT,
          commit: repository_commit,
          toolchain_sha256: sha256_text(lean_toolchain_text),
          lean_root: REPOSITORY_ROOT
        )
      end
      unless log["definitional_equality"] == true
        raise CheckError.new("proposition_mismatch",
                             "Lean theorem type is not definitionally equal to the expected proposition")
      end
      unless log["theorem"] == proof.fetch("theorem")
        raise CheckError.new("theorem_mismatch", "Lean returned a different theorem name")
      end
      actual_axioms = compare_axiom_closure!(proof.fetch("axioms"), log.fetch("axioms"))

      actual_proof = proof.merge(
        "theorem_type" => log.fetch("theorem_type"),
        "axioms" => actual_axioms
      )
      {
        "status" => "verified",
        "check" => true,
        "proof_proved" => true,
        "guarantee" => "lean_kernel_theorem",
        "proof" => actual_proof,
        "real_toolchain" => {
          "lean" => {
            "status" => "checked",
            "theorem" => log.fetch("theorem"),
            "theorem_type" => log.fetch("theorem_type"),
            "axioms" => actual_axioms,
            "toolchain" => log.dig("toolchain", "lean") || lean_toolchain_text
          }
        },
        "external_trust" => proof.fetch("contracts"),
        "details" => { "kernel_log" => log },
        "trust_boundary" => ["This checks the inline Lean proof source with the real Lean kernel; external tools and Ruby remain outside the theorem."]
      }
    end

    def run_z3_query(query, timeout_seconds, z3_bin: nil)
      executable = z3_bin.to_s
      executable = ENV["Z3_BIN"].to_s if executable.empty?
      executable = "z3" if executable.empty?
      stdout = +""
      stderr = +""
      status = nil
      timed_out = false
      Open3.popen3(executable, "-in", "-T:#{timeout_seconds}") do |stdin, out, err, wait|
        stdin.binmode
        stdin.write(query)
        stdin.close
        out_thread = Thread.new { out.read }
        err_thread = Thread.new { err.read }
        joined = wait.join(timeout_seconds + 5)
        if joined.nil?
          timed_out = true
          begin
            Process.kill("KILL", wait.pid)
          rescue StandardError
            nil
          end
          wait.join
        end
        stdout << out_thread.value.to_s
        stderr << err_thread.value.to_s
        status = wait.value
      end
      {
        "executable" => File.basename(executable),
        "output" => stdout,
        "stderr" => stderr,
        "status" => status,
        "timed_out" => timed_out,
        "version" => probe_tool_version(executable)
      }
    rescue SystemCallError => error
      {
        "unavailable" => true,
        "error" => "#{error.class}: #{error.message}",
        "output" => "",
        "stderr" => "",
        "timed_out" => false,
        "version" => "unavailable"
      }
    end

    def parse_solver_verdict(output)
      output.to_s.lines.map(&:strip).find { |line| %w[sat unsat unknown].include?(line) }
    end

    def verify_smt(cert, proposition, artifact, z3_bin: nil)
      raw = cert.fetch("raw")
      query = require_string!(raw["smt_query"], "certificate.smt_query")
      mode = cert.fetch("verification_type") == "smt_proof" ? "unsat" : "sat"
      derived = smt_proposition_canonical(query, mode)
      unless proposition.fetch("canonical") == derived
        raise CheckError.new("proposition_artifact_mismatch",
                             "certificate proposition does not match the SMT query and mode")
      end
      query_sha = smt_artifact_sha(query)
      unless artifact.fetch("kind") == "smt2_query" && artifact.fetch("sha256") == query_sha
        raise CheckError.new("artifact_mismatch",
                             "certificate artifact digest does not match the SMT query")
      end

      timeout_seconds = raw.fetch("smt_timeout_seconds", SMT_TIMEOUT_SECONDS)
      unless timeout_seconds.is_a?(Integer) && timeout_seconds.positive? && timeout_seconds <= 300
        raise CheckError.new("invalid_schema", "smt_timeout_seconds must be a positive integer <= 300")
      end

      proof = cert.fetch("proof")
      expected_theorem = mode == "unsat" ? "smt_unsat_query" : "smt_sat_countermodel"
      check_proof_shape!(proof, system: "z3", theorem: expected_theorem, basis: "smt_solver_result")
      run = run_z3_query(query, timeout_seconds, z3_bin: z3_bin)
      if run["unavailable"]
        raise CheckError.new("solver_unavailable", run.fetch("error"))
      end
      if run["timed_out"]
        raise CheckError.new("solver_timeout", "Z3 timed out after #{timeout_seconds}s")
      end
      status = run["status"]
      output = run["output"].to_s
      stderr = run["stderr"].to_s
      unless status && status.success? && !output.match?(/^\(error/m)
        raise CheckError.new("solver_error",
                             "Z3 failed or reported an error: #{(output + stderr).lines.first(5).join.strip}")
      end

      verdict = parse_solver_verdict(output)
      if verdict == "unknown"
        raise CheckError.new("solver_unknown",
                             "Z3 returned unknown; unknown is never promoted to a proof result")
      end
      if verdict.nil?
        raise CheckError.new("solver_error",
                             "Z3 output contained no sat/unsat verdict: #{output.lines.first(5).join.strip}")
      end

      if mode == "unsat"
        unless verdict == "unsat"
          raise CheckError.new("proof_counterexample",
                               "expected unsat proof result but Z3 returned #{verdict}")
        end
        solver = {
          "tool" => "z3",
          "version" => run["version"],
          "verdict" => verdict,
          "output_sha256" => sha256_text(output),
          "proof_text_present" => output.include?("(proof"),
          "proof_independently_checked" => false
        }
        external_contract = "Z3 returned unsat; no independent proof checker verified the SMT proof object."
        additional_contracts = [external_contract]
        {
          "status" => "external_trust_only",
          "check" => true,
          "proof_proved" => false,
          "guarantee" => "smt_solver_external_trust",
          "real_toolchain" => { "z3" => solver },
          "external_trust" => (Array(proof.fetch("contracts")) + [external_contract]).uniq,
          "additional_contracts" => additional_contracts,
          "details" => { "solver" => solver, "stderr_sha256" => sha256_text(stderr) },
          "trust_boundary" => [
            "The UNSAT result is relative to the encoded SMT-LIB query and the external Z3 solver.",
            "No independent proof checker verified the solver proof object."
          ]
        }
      else
        unless verdict == "sat"
          raise CheckError.new("expected_countermodel_but_unsat",
                               "expected a sat countermodel but Z3 returned #{verdict}")
        end
        model_lines = output.lines.drop_while { |line| line.strip != "sat" }.drop(1)
        model_text = model_lines.join.strip
        if model_text.empty?
          raise CheckError.new("countermodel_not_inspectable",
                               "Z3 returned sat without an inspectable model; include (get-model)")
        end
        solver = {
          "tool" => "z3",
          "version" => run["version"],
          "verdict" => verdict,
          "output_sha256" => sha256_text(output),
          "model" => model_text,
          "model_sha256" => sha256_text(model_text)
        }
        external_contract = "Z3 SAT countermodel output is solver-produced and recorded for inspection."
        additional_contracts = [external_contract]
        {
          "status" => "countermodel_recorded",
          "check" => true,
          "proof_proved" => false,
          "guarantee" => "smt_countermodel_recorded",
          "real_toolchain" => { "z3" => solver },
          "external_trust" => (Array(proof.fetch("contracts")) + [external_contract]).uniq,
          "additional_contracts" => additional_contracts,
          "details" => { "solver" => solver, "stderr_sha256" => sha256_text(stderr) },
          "trust_boundary" => [
            "The countermodel is a concrete SAT witness recorded for inspection and replay.",
            "Solver and SMT theory soundness remain external trust."
          ]
        }
      end
    end

    def validate_external_checker_report!(value)
      validate_object!(value,
                       allowed_keys: %w[tool version command exit_code output],
                       context: "certificate.checker_report")
      report = {
        "tool" => require_string!(value["tool"], "checker_report.tool"),
        "version" => require_string!(value["version"], "checker_report.version"),
        "command" => require_string!(value["command"], "checker_report.command"),
        "exit_code" => value["exit_code"],
        "output" => require_string!(value["output"], "checker_report.output")
      }
      unless report["exit_code"].is_a?(Integer)
        raise CheckError.new("invalid_schema", "checker_report.exit_code must be an integer")
      end
      report
    end

    def verify_external_checker(cert, proposition, artifact)
      report = validate_external_checker_report!(cert.fetch("raw")["checker_report"])
      derived = external_checker_proposition_canonical(report)
      unless proposition.fetch("canonical") == derived
        raise CheckError.new("proposition_artifact_mismatch",
                             "certificate proposition does not match the external checker report")
      end
      output_sha = sha256_text(report.fetch("output"))
      unless artifact.fetch("kind") == "external_checker_output" &&
             artifact.fetch("sha256") == output_sha
        raise CheckError.new("artifact_mismatch",
                             "certificate artifact does not match the external checker output")
      end
      unless report.fetch("exit_code").zero?
        raise CheckError.new("external_checker_failed",
                             "external checker exited with #{report['exit_code']}")
      end

      proof = cert.fetch("proof")
      check_proof_shape!(proof, system: report.fetch("tool"),
                                theorem: "external_checker_result",
                                basis: "external_checker_report")
      external_contract = "External checker output is recorded but not independently verified by the Lean kernel."
      {
        "status" => "external_trust_only",
        "check" => true,
        "proof_proved" => false,
        "guarantee" => "external_checker_external_trust",
        "real_toolchain" => { report.fetch("tool") => report.fetch("version") },
        "external_trust" => (Array(proof.fetch("contracts")) + [external_contract]).uniq,
        "additional_contracts" => [external_contract],
        "details" => { "checker_report" => report, "output_sha256" => output_sha },
        "trust_boundary" => [
          "The checker output is bound by tool, version, command, and output digest.",
          "The checker was not re-executed or kernel-checked by this verifier."
        ]
      }
    end

    def validate_execution!(value)
      validate_object!(value,
                       allowed_keys: %w[
                         command exit_code timed_out skipped tool_versions commit seed
                         input_artifact_sha256 output_artifact_sha256 log
                       ],
                       context: "certificate.execution")
      unless value["exit_code"].is_a?(Integer)
        raise CheckError.new("invalid_schema", "execution.exit_code must be an integer")
      end
      unless value["timed_out"] == true || value["timed_out"] == false
        raise CheckError.new("invalid_schema", "execution.timed_out must be Boolean")
      end
      unless value["skipped"] == true || value["skipped"] == false
        raise CheckError.new("invalid_schema", "execution.skipped must be Boolean")
      end
      versions = value["tool_versions"]
      unless versions.is_a?(Hash) && !versions.empty? &&
             versions.all? { |key, entry| key.is_a?(String) && !key.empty? && entry.is_a?(String) && !entry.empty? }
        raise CheckError.new("invalid_schema", "execution.tool_versions must map non-empty names to versions")
      end
      seed = value["seed"]
      unless seed.is_a?(String) || seed.is_a?(Integer)
        raise CheckError.new("invalid_schema", "execution.seed must be a string or integer")
      end
      {
        "command" => require_string!(value["command"], "execution.command"),
        "exit_code" => value["exit_code"],
        "timed_out" => value["timed_out"],
        "skipped" => value["skipped"],
        "tool_versions" => versions.transform_keys(&:to_s).transform_values(&:to_s).sort.to_h,
        "commit" => require_string!(value["commit"], "execution.commit"),
        "seed" => seed,
        "input_artifact_sha256" =>
          require_sha256!(value["input_artifact_sha256"], "execution.input_artifact_sha256"),
        "output_artifact_sha256" =>
          require_sha256!(value["output_artifact_sha256"], "execution.output_artifact_sha256"),
        "log" => require_string!(value["log"], "execution.log")
      }
    end

    def verify_execution_evidence(cert, proposition, artifact)
      execution = validate_execution!(cert.fetch("raw")["execution"])
      derived = execution_proposition_canonical(execution)
      unless proposition.fetch("canonical") == derived
        raise CheckError.new("proposition_artifact_mismatch",
                             "certificate proposition does not match the execution evidence record")
      end
      log_sha = sha256_text(execution.fetch("log"))
      unless artifact.fetch("kind") == "execution_log" && artifact.fetch("sha256") == log_sha
        raise CheckError.new("artifact_mismatch",
                             "certificate artifact does not match the execution log digest")
      end
      if execution.fetch("skipped") == true
        raise CheckError.new("execution_skipped", "skipped execution is not accepted")
      end
      if execution.fetch("timed_out") == true
        raise CheckError.new("execution_timeout", "timed-out execution is not accepted")
      end
      unless execution.fetch("exit_code").zero?
        raise CheckError.new("execution_failed",
                             "execution exited with #{execution['exit_code']}")
      end

      proof = cert.fetch("proof")
      check_proof_shape!(proof, system: "execution",
                                theorem: "execution_evidence",
                                basis: "execution_record")
      external_contract = "Execution evidence is a recorded local run and is not a formal proof."
      {
        "status" => "execution_recorded",
        "check" => true,
        "proof_proved" => false,
        "guarantee" => "execution_observation",
        "real_toolchain" => execution.fetch("tool_versions"),
        "external_trust" => (Array(proof.fetch("contracts")) + [external_contract]).uniq,
        "additional_contracts" => [external_contract],
        "details" => {
          "execution" => execution,
          "log_sha256" => log_sha
        },
        "trust_boundary" => [
          "This validates a recorded execution artifact and its digests.",
          "It does not replay the command or turn execution evidence into a formal proof."
        ]
      }
    end

    def rejected_document(reason, detail, extra: {})
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "status" => "rejected",
        "check" => false,
        "proof_proved" => false,
        "reason" => reason,
        "detail" => detail
      }.merge(extra)
    end

    # ---- AXON.179.A1 dependency invalidation and TCB recomputation -----------------------

    def node_fingerprint(node)
      digest_json({
        "id" => node.fetch("id"),
        "verification_type" => node.fetch("verification_type"),
        "theorem" => node["theorem"],
        "theorem_type" => node["theorem_type"],
        "basis" => node["basis"],
        "axioms" => Array(node.fetch("axioms")).uniq.sort,
        "assumptions" => Array(node.fetch("assumptions")).uniq.sort,
        "discharged_assumptions" => Array(node.fetch("discharged_assumptions")).uniq.sort,
        "contracts" => Array(node.fetch("contracts")).uniq.sort,
        "unresolved_assumptions" => Array(node.fetch("unresolved_assumptions")).uniq.sort,
        "unresolved_contracts" => Array(node.fetch("unresolved_contracts")).uniq.sort,
        "depends_on" => Array(node.fetch("depends_on")).uniq.sort,
        "artifact_sha256" => node["artifact_sha256"],
        "input_sha256" => node["input_sha256"],
        "semantics_version" => node["semantics_version"],
        "external_contract" => Array(node["external_contract"]).uniq.sort
      })
    end

    def build_invalidation_model(document, toolchain: [])
      comp = COMP.check_document(document)
      unless comp.fetch("status") == "accepted"
        raise CheckError.new(comp.fetch("reason"), comp.fetch("detail") || "composition path rejected")
      end

      stage_nodes = composition_stage_nodes(comp)
      first_stage = comp.fetch("stages").first
      last_stage = comp.fetch("stages").last
      final_semantics = PC.canonical_json({
        "source_version" => first_stage.dig("semantics", "source_version"),
        "target_version" => last_stage.dig("semantics", "target_version")
      })
      transitive = comp.fetch("transitive_proof")
      composition_node = {
        "id" => "policy_path_composition",
        "verification_type" => "lean_kernel",
        "theorem" => "Rails.PolicyComposition.composite_sound",
        "theorem_type" => "policy_composition_composite_sound",
        "basis" => "kernel_theorem",
        "axioms" => Array(transitive.fetch("axioms")).uniq.sort,
        "assumptions" => Array(transitive.fetch("assumptions")).uniq.sort,
        "discharged_assumptions" => [],
        "contracts" => Array(transitive.fetch("external_dependencies")).uniq.sort,
        "unresolved_assumptions" => [],
        "unresolved_contracts" => [],
        "depends_on" => stage_nodes.map { |node| node.fetch("id") }.sort,
        "artifact_sha256" => last_stage.fetch("output_sha256"),
        "input_sha256" => first_stage.fetch("input_sha256"),
        "semantics_version" => final_semantics,
        "external_contract" => Array(transitive.fetch("external_dependencies")).uniq.sort
      }
      nodes = stage_nodes + [composition_node]

      stage_one = stage_nodes.fetch(0)
      stage_two = stage_nodes.fetch(1)
      evidence = [
        {
          "id" => "policy_ir_normalize_evidence",
          "node_id" => stage_one.fetch("id"),
          "depends_on_evidence" => [],
          "input_sha256" => stage_one.fetch("input_sha256"),
          "output_sha256" => stage_one.fetch("artifact_sha256"),
          "node_fingerprint" => node_fingerprint(stage_one)
        },
        {
          "id" => "ruby_ast_convert_evidence",
          "node_id" => stage_two.fetch("id"),
          "depends_on_evidence" => ["policy_ir_normalize_evidence"],
          "input_sha256" => stage_two.fetch("input_sha256"),
          "output_sha256" => stage_two.fetch("artifact_sha256"),
          "node_fingerprint" => node_fingerprint(stage_two)
        },
        {
          "id" => "policy_path_composition_evidence",
          "node_id" => composition_node.fetch("id"),
          "depends_on_evidence" => %w[
            policy_ir_normalize_evidence ruby_ast_convert_evidence
          ],
          "input_sha256" => composition_node.fetch("input_sha256"),
          "output_sha256" => composition_node.fetch("artifact_sha256"),
          "node_fingerprint" => node_fingerprint(composition_node)
        }
      ]
      resolved_toolchain = toolchain.nil? || toolchain.empty? ? default_toolchain : toolchain
      tcb = compute_tcb(nodes, toolchain: resolved_toolchain)
      ensure_tcb_closed!(tcb)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => MODEL_KIND,
        "nodes" => nodes,
        "evidence" => evidence,
        "toolchain" => resolved_toolchain,
        "tcb" => tcb
      }
    end

    def apply_upstream_change(model, node_id:, field:, value:)
      unless model.is_a?(Hash) && model["kind"] == MODEL_KIND &&
             model["nodes"].is_a?(Array) && model["evidence"].is_a?(Array)
        raise CheckError.new("invalid_schema", "model must be a dependency model document")
      end
      unless CHANGE_REASONS.key?(field)
        raise CheckError.new("unsupported_change_field",
                             "field must be one of #{CHANGE_REASONS.keys.join(', ')}")
      end

      updated = JSON.parse(JSON.generate(model))
      baseline_nodes = updated.fetch("nodes")
      baseline_tcb = updated["tcb"] ||
                     compute_tcb(baseline_nodes, toolchain: updated.fetch("toolchain", default_toolchain))
      baseline_outputs = baseline_nodes.to_h do |node|
        [node.fetch("id"), {
          "input_sha256" => node["input_sha256"],
          "output_sha256" => node["artifact_sha256"]
        }]
      end

      target = updated.fetch("nodes").find { |node| node.fetch("id") == node_id }
      raise CheckError.new("unknown_node_id", "node #{node_id.inspect} is not in the model") unless target

      old_value = target[field]
      new_value = case field
                  when "axioms", "assumptions", "external_contract"
                    decode_string_list!(value, "change value").uniq.sort
                  when "semantics_version"
                    require_string!(value, "change value")
                  else
                    raise CheckError.new("unsupported_change_field", "unsupported field #{field.inspect}")
                  end
      case field
      when "axioms"
        target["axioms"] = new_value
      when "assumptions"
        target["assumptions"] = new_value
      when "semantics_version"
        target["semantics_version"] = new_value
      when "external_contract"
        target["external_contract"] = new_value
        target["contracts"] = new_value.dup
      end

      changes = [{
        "node_id" => node_id,
        "field" => field,
        "old_value" => old_value,
        "new_value" => new_value
      }]
      changes_by_node = { node_id => field }

      after_outputs = updated.fetch("nodes").to_h do |node|
        [node.fetch("id"), {
          "input_sha256" => node["input_sha256"],
          "output_sha256" => node["artifact_sha256"]
        }]
      end
      downstream_unchanged = canonical_json(baseline_outputs) == canonical_json(after_outputs)

      node_by_id = updated.fetch("nodes").to_h { |node| [node.fetch("id"), node] }
      evidence_by_id = updated.fetch("evidence").to_h { |record| [record.fetch("id"), record] }
      state = {}
      visiting = {}

      evaluate = lambda do |evidence_id|
        return state.fetch(evidence_id) if state.key?(evidence_id)
        if visiting[evidence_id]
          raise CheckError.new("evidence_dependency_cycle",
                               "evidence dependency cycle involving #{evidence_id.inspect}")
        end
        visiting[evidence_id] = true
        record = evidence_by_id[evidence_id]
        unless record
          raise CheckError.new("unknown_dependency",
                               "evidence dependency #{evidence_id.inspect} is not defined")
        end
        node = node_by_id[record.fetch("node_id")]
        unless node
          raise CheckError.new("unknown_node_id",
                               "evidence #{evidence_id.inspect} references unknown node #{record['node_id'].inspect}")
        end
        reasons = []
        current_fingerprint = node_fingerprint(node)
        if record.fetch("node_fingerprint") != current_fingerprint
          changed_field = changes_by_node[node.fetch("id")]
          reason = CHANGE_REASONS.fetch(changed_field, "upstream_metadata_changed")
          reasons << {
            "reason" => reason,
            "node_id" => node.fetch("id"),
            "field" => changed_field,
            "recorded_fingerprint" => record.fetch("node_fingerprint"),
            "current_fingerprint" => current_fingerprint,
            "recorded_output_sha256" => record.fetch("output_sha256"),
            "current_output_sha256" => node["artifact_sha256"]
          }
        end
        if record["input_sha256"] && record["input_sha256"] != node["input_sha256"]
          reasons << {
            "reason" => "input_artifact_changed",
            "node_id" => node.fetch("id"),
            "recorded_sha256" => record["input_sha256"],
            "current_sha256" => node["input_sha256"]
          }
        end
        if record["output_sha256"] && record["output_sha256"] != node["artifact_sha256"]
          reasons << {
            "reason" => "output_artifact_changed",
            "node_id" => node.fetch("id"),
            "recorded_sha256" => record["output_sha256"],
            "current_sha256" => node["artifact_sha256"]
          }
        end
        Array(record["depends_on_evidence"]).each do |dependency|
          unless evidence_by_id.key?(dependency)
            raise CheckError.new("unknown_dependency",
                                 "evidence #{evidence_id.inspect} depends on unknown #{dependency.inspect}")
          end
          dependency_state = evaluate.call(dependency)
          next if dependency_state.fetch("status") == "reusable"

          reasons << { "reason" => "dependency_invalidated", "dependency" => dependency }
        end
        result = if reasons.empty?
                   { "id" => evidence_id, "node_id" => record.fetch("node_id"),
                     "status" => "reusable" }
                 else
                   { "id" => evidence_id, "node_id" => record.fetch("node_id"),
                     "status" => "invalidated", "reasons" => reasons }
                 end
        visiting.delete(evidence_id)
        state[evidence_id] = result
        result
      end

      results = updated.fetch("evidence").map { |record| evaluate.call(record.fetch("id")) }
      recomputed_tcb = compute_tcb(updated.fetch("nodes"),
                                   toolchain: updated.fetch("toolchain", default_toolchain))
      invalidated = results.select { |entry| entry.fetch("status") == "invalidated" }
      reusable = results.select { |entry| entry.fetch("status") == "reusable" }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => INVALIDATION_KIND,
        "status" => "evaluated",
        "changes" => changes,
        "downstream_outputs_unchanged" => downstream_unchanged,
        "downstream_outputs" => after_outputs,
        "evidence" => results,
        "invalidated" => invalidated,
        "reusable" => reusable,
        "counts" => {
          "total" => results.length,
          "invalidated" => invalidated.length,
          "reusable" => reusable.length
        },
        "baseline_tcb" => baseline_tcb,
        "tcb" => recomputed_tcb,
        "tcb_recomputed" => true,
        "tcb_changed" => baseline_tcb.fetch("tcb_sha256") != recomputed_tcb.fetch("tcb_sha256"),
        "tcb_axioms" => recomputed_tcb.fetch("axioms"),
        "tcb_contracts" => recomputed_tcb.fetch("contracts"),
        "tcb_semantics_versions" => recomputed_tcb.fetch("semantics_versions"),
        "tcb_status" => recomputed_tcb.fetch("status"),
        "disallowed_axioms" => recomputed_tcb.fetch("disallowed_axioms")
      }
    rescue CheckError => error
      rejected_document(error.reason, error.message, extra: { "kind" => INVALIDATION_KIND })
    rescue JSON::ParserError, TypeError, ArgumentError => error
      rejected_document("invalid_schema", "#{error.class}: #{error.message}",
                        extra: { "kind" => INVALIDATION_KIND })
    end
  end
end
