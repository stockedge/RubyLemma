# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "openssl"
require "shellwords"
require "time"

module RailsFormal
  # Shared evidence validator for #21 / #60.
  #
  # A native C/Rust verification is not proof merely because a certificate file
  # exists or because a record says `synthetic: false`. This module accepts an
  # executed run only when:
  #
  #   * a detached signature over a canonical `native_tool_run_attestation`
  #     verifies against a pinned trust-store key whose purpose, principal,
  #     tool/language/scope permissions, and validity window cover the run;
  #   * the attestation binds the reviewed contract digest, dependency id/gem/
  #     version/operation, source digest, FFI-boundary digest, harness digest,
  #     verifier tool/version/argv, run id, target commit, input and output
  #     digests, and certificate digest;
  #   * the target commit actually contains the attested source blobs (the
  #     harness is bound by its signed digest and may be added by the evidence
  #     commit);
  #   * a structured certificate enumerates the checked properties and maps
  #     every contract proof obligation to a successful property; unchecked
  #     FFI aspects are explicit and block a full `proved` claim;
  #   * the captured output contains success evidence and no failure evidence.
  #
  # The signature/attestation is an external trust record. The Lean kernel does
  # not replay CBMC, Kani, Verus, or Frama-C proofs.
  module NativeContract
    ATTESTATION_KIND = "native_tool_run_attestation"
    CERTIFICATE_KIND = "native_tool_run_certificate"
    TRUST_STORE_KIND = "rails_formal_native_evidence_trust_store"
    DEFAULT_TRUST_STORE = "rails_formal/native_evidence_trust.json"
    TRUST_KIND = "external_tool_not_kernel_checked"
    FFI_ASPECTS = %w[
      argument_types return_type error_channel memory_ownership
      side_effects callbacks symbols thread_safety
    ].freeze
    COVERAGE_CHECKED = "checked"
    COVERAGE_NOT_APPLICABLE = "not_applicable"
    COVERAGE_STATUSES = [COVERAGE_CHECKED, COVERAGE_NOT_APPLICABLE].freeze
    PROPERTY_SUCCESS = %w[success proved passed].freeze
    PROPERTY_FAILURE = %w[failed failure violation counterexample timeout unknown skipped not_run error].freeze
    SIGNATURE_ALGORITHMS = %w[RSA-SHA256].freeze
    ATTESTATION_FIELDS = %w[
      schema_version kind attestation_id run_id target_commit tool tool_version
      language runner dependency command build_flags exit_status started_at
      finished_at captured_at source harness ffi_boundary_sha256 certificate
      output properties boundary_coverage unchecked trust scope assumptions axioms
    ].freeze
    CERTIFICATE_FIELDS = %w[
      schema_version kind tool tool_version language run_id target_commit command
      build_flags exit_status verification_outcome source harness
      ffi_boundary_sha256 dependency output properties boundary_coverage unchecked
      trust scope assumptions axioms
    ].freeze

    module_function

    def canonicalize(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.to_h { |key| [key, canonicalize(value[key])] }
      when Array
        value.map { |item| canonicalize(item) }
      else
        value
      end
    end

    def canonical_json(value)
      JSON.generate(canonicalize(value))
    end

    def sha256_hex(value)
      Digest::SHA256.hexdigest(value)
    end

    def sha256_file(path)
      File.file?(path) ? Digest::SHA256.file(path).hexdigest : nil
    end

    def ffi_boundary_digest(boundary)
      sha256_hex(canonical_json(boundary))
    end

    def contract_digest(dependency)
      sha256_hex(canonical_json(dependency))
    end

    def load_trust_store(root:, path: nil)
      relative = path || DEFAULT_TRUST_STORE
      absolute = File.expand_path(relative, root)
      report = { "path" => relative, "sha256" => nil, "keys" => [], "issues" => [] }
      unless File.file?(absolute)
        report["issues"] << "native evidence trust store is missing: #{relative}"
        return report
      end
      report["sha256"] = sha256_file(absolute)
      document = JSON.parse(File.read(absolute, encoding: "utf-8"))
      unless document.is_a?(Hash) && document["kind"] == TRUST_STORE_KIND
        report["issues"] << "native evidence trust store kind must be #{TRUST_STORE_KIND}"
        return report
      end
      keys = document["keys"]
      unless keys.is_a?(Array) && !keys.empty?
        report["issues"] << "native evidence trust store needs a nonempty keys array"
        return report
      end
      seen = {}
      keys.each_with_index do |key, index|
        unless key.is_a?(Hash)
          report["issues"] << "native evidence trust key #{index} must be an object"
          next
        end
        key_id = key["key_id"].to_s
        if key_id.empty?
          report["issues"] << "native evidence trust key #{index} needs a key_id"
        elsif seen[key_id]
          report["issues"] << "native evidence trust key #{key_id} is duplicated"
        else
          seen[key_id] = true
        end
        %w[principal algorithm public_key_pem purpose].each do |field|
          report["issues"] << "native evidence trust key #{key_id.empty? ? index : key_id} needs #{field}" if key[field].to_s.strip.empty?
        end
        unless SIGNATURE_ALGORITHMS.include?(key["algorithm"])
          report["issues"] << "native evidence trust key #{key_id.empty? ? index : key_id} has unsupported algorithm #{key['algorithm'].inspect}"
        end
        %w[allowed_tools allowed_languages allowed_scopes].each do |field|
          next if key[field].is_a?(Array) && key[field].all? { |item| item.is_a?(String) && !item.strip.empty? }

          report["issues"] << "native evidence trust key #{key_id.empty? ? index : key_id} #{field} must be an array of nonempty strings"
        end
      end
      report["keys"] = keys
      report
    rescue JSON::ParserError => e
      report["issues"] << "native evidence trust store is not valid JSON: #{e.message}"
      report
    end

    def verify_target_commit(root:, commit:, paths:)
      issues = []
      details = { "target_commit" => commit, "files" => {}, "status" => "invalid", "issues" => issues }
      unless commit.to_s.match?(/\A[0-9a-f]{40}\z/)
        issues << "native evidence target_commit must be a full 40-hex commit"
        return details
      end
      unless git_worktree?(root)
        issues << "native evidence target commit cannot be verified without a git worktree"
        return details
      end
      _ancestor, _ancestor_error, ancestor_status = Open3.capture3("git", "-C", root, "merge-base", "--is-ancestor", commit, "HEAD")
      unless ancestor_status.success?
        issues << "native evidence target commit #{commit} is not an ancestor of HEAD"
      end
      paths.each do |path, expected_sha|
        normalized = path.to_s.tr("\\", "/")
        if normalized.empty? || normalized.start_with?("/") || normalized.split("/").include?("..")
          issues << "native evidence target path is not repository-relative: #{path.inspect}"
          next
        end
        content, error, status = Open3.capture3("git", "-C", root, "show", "#{commit}:#{normalized}")
        if !status.success?
          issues << "native evidence target commit #{commit} does not contain #{normalized}: #{error.strip}"
          next
        end
        actual = sha256_hex(content)
        details["files"][normalized] = { "expected_sha256" => expected_sha, "actual_sha256" => actual }
        if expected_sha.to_s != actual
          issues << "native evidence target commit #{commit} #{normalized} digest differs from the attested digest"
        end
      end
      details["status"] = issues.empty? ? "valid" : "invalid"
      details
    end

    def git_worktree?(root)
      output, _error, status = Open3.capture3("git", "-C", root, "rev-parse", "--is-inside-work-tree")
      status.success? && output.strip == "true"
    rescue Errno::ENOENT
      false
    end

    def parse_time(value)
      Time.iso8601(value.to_s)
    rescue ArgumentError
      nil
    end

    def signature_bytes(path)
      raw = File.binread(path)
      # Signatures are stored as base64. Accept a raw DER signature too.
      raw.unpack1("m0")
    rescue ArgumentError
      raw
    end

    def verify_signature(key, document, signature)
      payload = canonical_json(document)
      case key["algorithm"]
      when "RSA-SHA256"
        OpenSSL::PKey::RSA.new(key["public_key_pem"]).verify(OpenSSL::Digest::SHA256.new, signature, payload)
      else
        false
      end
    rescue OpenSSL::PKey::PKeyError, OpenSSL::OpenSSLError
      false
    end

    # Normalized output digest is used for trusted-runner re-execution. Volatile
    # timing lines are removed so a real re-run can be compared semantically.
    def normalized_output(text, tool: nil)
      stripped = text.each_line.reject do |line|
        tool == "kani" && line.strip.match?(/\AVerification Time: \d+(?:\.\d+)?s\z/)
      end.join
      if stripped.lstrip.start_with?("{")
        begin
          document = JSON.parse(stripped)
          if document.is_a?(Hash)
            document = deep_reject_key(document, "time")
            return canonical_json(document)
          end
        rescue JSON::ParserError
          nil
        end
      end
      stripped
    end

    def deep_reject_key(value, key)
      case value
      when Hash
        value.reject { |item_key, _| item_key == key }.transform_values { |item| deep_reject_key(item, key) }
      when Array
        value.map { |item| deep_reject_key(item, key) }
      else
        value
      end
    end

    def scan_output(text, tool: nil)
      issues = []
      text.to_s.each_line do |line|
        next unless failure_line?(line)

        issues << "native output contains failure evidence: #{line.strip}"
      end
      text.to_s.scan(/(\d+)\s+of\s+(\d+)\s+failed/i) do |count, _total|
        issues << "native output reports #{count} failed properties" if count.to_i.positive?
      end
      text.to_s.scan(/(\d+)\s+failures/i) do |count|
        issues << "native output reports #{count.first} failures" if count.first.to_i.positive?
      end
      text.to_s.scan(/"errors"\s*:\s*(\d+)/i) do |count|
        issues << "native output reports #{count.first} errors" if count.first.to_i.positive?
      end
      unless success_marker?(text.to_s, tool)
        issues << "native output does not contain a success marker"
      end
      issues.uniq!
      { "status" => issues.empty? ? "success" : "failure", "issues" => issues }
    end

    def failure_line?(line)
      return true if line.match?(/\bVERIFICATION\s+(?:FAILED|FAILURE)\b/i)
      return true if line.match?(/"encountered-error"\s*:\s*true\b/i)
      return true if line.match?(/\b(?:TIMEOUT|TIMED OUT|UNKNOWN|INCONCLUSIVE|UNCHECKED|UNVERIFIED|SKIPPED)\b/i)
      return true if line.match?(/^\s*(?:error|fatal error)\s*:/i)
      return true if line.match?(/^\s*VERIFICATION:-\s*FAILED\b/i)
      return true if line.match?(/^\s*Failed Checks:/i)
      return true if line.match?(/:\s*(?:FAILURE|FAILED|VIOLATION|COUNTEREXAMPLE|TIMEOUT|UNKNOWN)\s*$/i)
      return true if line.match?(/^\s*(?:FAILURE|FAILED|VIOLATION|COUNTEREXAMPLE|TIMEOUT|UNKNOWN)\s*$/i)

      false
    end

    def success_marker?(text, tool)
      case tool
      when "cbmc"
        text.match?(/^VERIFICATION SUCCESSFUL[ \t]*\r?$/) && !text.match?(/VERIFICATION FAILED/)
      when "kani"
        text.match?(/^VERIFICATION:-[ \t]*SUCCESSFUL[ \t]*\r?$/) &&
          !text.match?(/VERIFICATION:-\s*FAILED/)
      when "verus"
        (text.match?(/"success"\s*:\s*true/) || text.match?(/verified,\s*0\s+errors/)) &&
          !text.match?(/"success"\s*:\s*false/)
      else
        text.match?(/\bSUCCESS(?:FUL)?\b/i) && !text.match?(/\bFAILED\b/i)
      end
    end

    # Only structured successes count. A name in a warning, another identifier
    # or a summary cannot establish that the corresponding check ran.
    def output_binding(text, tool:, properties:)
      rows = properties.is_a?(Array) ? properties : []
      ids = rows.filter_map { |row| row["id"] if row.is_a?(Hash) }
      issues = []
      unless !ids.empty? && ids.size == rows.size && ids.uniq == ids &&
             ids.all? { |id| id.is_a?(String) && !id.strip.empty? } &&
             rows.all? { |row| row["status"] == "success" }
        return { "issues" => ["native output requires distinct successful attested properties"], "seen" => [] }
      end

      lines = text.lines.map(&:strip).reject(&:empty?)
      observed = case tool
                 when "cbmc" then cbmc_results(lines, issues)
                 when "kani" then kani_results(lines, issues)
                 else
                   issues << "native output property verification is unsupported for #{tool}"
                   []
                 end
      issues << "native output property set differs from attestation" unless observed.map(&:first).tally == ids.tally
      counts = observed.tally
      seen = rows.filter_map do |row|
        id = row.fetch("id")
        next id if counts[[id, row["detail"]]] == 1

        issues << "native output lacks a unique matching success for #{id}"
        nil
      end
      { "issues" => issues, "seen" => seen }
    end

    def cbmc_results(lines, issues)
      results = lines.filter_map do |line|
        next unless line.start_with?("[")

        match = line.match(/\A\[([^\]]+)\] line \d+ (.+): SUCCESS\z/)
        issues << "invalid CBMC property result" unless match
        match&.captures
      end
      totals = lines.grep(/\A\*\* /).reject { |line| line == "** Results:" }
      unless lines.count("** Results:") == 1 && lines.index("** Results:") < lines.index { |line| line.start_with?("[") }.to_i &&
             totals.size == 1 && totals.first == lines[-2] &&
             totals.first.match?(/\A\*\* 0 of #{results.size} failed(?: \(\d+ iterations?\))?\z/) &&
             lines.count("VERIFICATION SUCCESSFUL") == 1 &&
             lines.last == "VERIFICATION SUCCESSFUL"
        issues << "CBMC summary does not confirm all properties"
      end
      results
    end

    def kani_results(lines, issues)
      results = []
      lines.each_with_index do |line, index|
        next unless line.start_with?("Checking harness")

        name = line[/\AChecking harness (\S+)\.\.\.\z/, 1]
        count = lines[index + 2].to_s[/\A\*\* 0 of ([1-9]\d*) failed\z/, 1]
        if name && count && lines[index + 1] == "VERIFICATION RESULT:" && lines[index + 3] == "VERIFICATION:- SUCCESSFUL"
          results << [name, "0 of #{count} failed; VERIFICATION:- SUCCESSFUL"]
        else
          issues << "incomplete or failed Kani harness result"
        end
      end
      total = results.size
      summary = "Complete - #{total} successfully verified harnesses, 0 failures, #{total} total."
      unless lines.grep(/\AComplete -/) == [summary] && lines.count("VERIFICATION RESULT:") == total &&
             lines.count("VERIFICATION:- SUCCESSFUL") == total && lines.grep(/\A\*\* /).size == total &&
             lines.count("Manual Harness Summary:") == 1 && lines.index(summary) > lines.rindex("VERIFICATION:- SUCCESSFUL").to_i &&
             lines[lines.index(summary) - 1] == "Manual Harness Summary:"
        issues << "Kani summary does not confirm all harnesses"
      end
      results
    end

    # The trusted executor runs the attested argv in its recorded directory.
    # Require the signed transcript digest after removing timing data.
    def reexecute(attestation:, executor:, root:)
      tool = attestation.fetch("tool")
      version = nil
      if %w[cbmc kani].include?(tool)
        binary, pattern = {
          "cbmc" => ["cbmc", /\A(\d+\.\d+\.\d+)(?:\s|\z)/],
          "kani" => ["kani-driver", /\AKani Rust Verifier (\d+\.\d+\.\d+)(?:\s|\z)/]
        }.fetch(tool)
        unless attestation.fetch("command").first == binary
          return { "status" => "mismatched", "issues" => ["unexpected executable for #{tool}"] }
        end
        probe = executor.call(attestation.merge("command" => [binary, "--version"]), root)
        version = probe.fetch("stdout")[pattern, 1]
        unless probe["exit_status"].eql?(0) && version && version == attestation.fetch("tool_version")
          return { "status" => "mismatched", "observed_tool_version" => version,
                   "issues" => ["#{tool} version probe failed or differs from the attestation"] }
        end
      end
      result = executor.call(attestation, root)
      output = "#{result['stdout']}#{result['stderr']}"
      exit_status = result["exit_status"]
      issues = []
      unless exit_status.eql?(0) && attestation["exit_status"].eql?(0)
        issues << "expected successful execution, observed #{exit_status.inspect}, attested #{attestation['exit_status'].inspect}"
      end
      scan = scan_output([result["stdout"], result["stderr"]].join("\n"), tool: tool)
      issues.concat(scan.fetch("issues"))
      normalized = normalized_output(output, tool: attestation["tool"])
      observed_sha = sha256_hex(normalized)
      expected_sha = attestation.dig("output", "normalized_sha256")
      if observed_sha != expected_sha
        issues << "re-execution normalized output digest differs from the attestation"
      end
      binding = output_binding(result.fetch("stdout"), tool: tool, properties: attestation["properties"])
      issues.concat(binding.fetch("issues"))
      {
        "status" => issues.empty? ? "matched" : "mismatched",
        "exit_status" => exit_status,
        "expected_exit_status" => attestation["exit_status"],
        "observed_tool_version" => version,
        "observed_normalized_sha256" => observed_sha,
        "expected_normalized_sha256" => expected_sha,
        "properties_seen" => binding.fetch("seen"),
        "issues" => issues
      }
    rescue StandardError => e
      { "status" => "error", "issues" => ["re-execution failed: #{e.class}: #{e.message}"] }
    end

    def wsl_executor
      lambda do |attestation, root|
        runner = attestation["runner"].is_a?(Hash) ? attestation["runner"] : {}
        environment = runner["environment"].is_a?(Hash) ? runner["environment"] : {}
        exports = []
        path_prefix = Array(environment["PATH_prefix"]).reject(&:empty?)
        exports << "export PATH=#{Shellwords.escape(path_prefix.join(':'))}:$PATH" unless path_prefix.empty?
        %w[LD_LIBRARY_PATH RUSTUP_TOOLCHAIN].each do |name|
          value = environment[name].to_s
          exports << "export #{name}=#{Shellwords.escape(value)}" unless value.empty?
        end
        command = Array(attestation["command"]).map { |arg| Shellwords.escape(arg.to_s) }.join(" ")
        directory = File.join(to_wsl_path(root), runner["working_directory"].to_s)
        script = "cd #{Shellwords.escape(directory)}"
        script += " && #{exports.join('; ')}" unless exports.empty?
        script += " && #{command} 2>&1"
        stdout, stderr, status = Open3.capture3("wsl", "-e", "bash", "-lc", script)
        { "stdout" => stdout, "stderr" => stderr, "exit_status" => status.exitstatus }
      end
    end

    def to_wsl_path(path)
      normalized = File.expand_path(path).tr("\\", "/")
      match = normalized.match(/\A([A-Za-z]):\/(.*)\z/)
      match ? "/mnt/#{match[1].downcase}/#{match[2]}" : normalized
    end

    # Explicit assumption/axiom closure. External verifier soundness and the
    # harness scope are named assumptions; an unclosed axiom keeps the evidence
    # below S4. An empty assumptions list is not a closure.
    def assumption_closure(assumptions:, axioms:)
      issues = []
      ids = []
      unless assumptions.is_a?(Array) && !assumptions.empty?
        issues << "native attestation needs a nonempty assumptions list"
        assumptions = []
      end
      assumptions.each_with_index do |assumption, index|
        unless assumption.is_a?(Hash)
          issues << "native attestation assumptions[#{index}] must be an object"
          next
        end
        id = assumption["id"].to_s
        statement = assumption["statement"].to_s
        issues << "native attestation assumption #{index} needs an id" if id.empty?
        issues << "native attestation assumption #{id} needs a statement" if statement.empty?
        issues << "native attestation assumption #{id} is duplicated" if ids.include?(id)
        ids << id
      end
      unless axioms.is_a?(Array)
        issues << "native attestation axioms must be an array"
        axioms = []
      end
      unless axioms.empty?
        labels = axioms.map { |item| item.is_a?(Hash) ? item["id"] : item }
        issues << "native evidence leaves axioms unclosed: #{labels.join(', ')}"
      end
      { "status" => issues.empty? ? "closed" : "open", "assumption_ids" => ids, "issues" => issues }
    end

    # Semantic proof/contract correspondence. This is shared by #21 and #60 so
    # a signature over an unrelated property set cannot be promoted to S4.
    def proof_binding(properties:, coverage:, unchecked:, obligations:)
      proof_issues = []
      proof_issues << "native evidence has no contract proof_obligations" if obligations.empty?
      obligation_map = {}
      obligations.each_with_index do |obligation, index|
        unless obligation.is_a?(Hash)
          proof_issues << "contract proof_obligations[#{index}] must be an object"
          next
        end
        id = obligation["id"].to_s
        proposition = obligation["proposition"].to_s
        aspects = obligation["boundary_aspects"]
        proof_issues << "contract proof obligation #{index} needs an id" if id.empty?
        proof_issues << "contract proof obligation #{id} needs a proposition" if proposition.empty?
        unless aspects.is_a?(Array) && aspects.all? { |aspect| FFI_ASPECTS.include?(aspect) }
          proof_issues << "contract proof obligation #{id} boundary_aspects must name FFI aspects"
        end
        proof_issues << "contract proof obligation #{id} is duplicated" if obligation_map.key?(id)
        obligation_map[id] = obligation
      end
      unless properties.is_a?(Array) && !properties.empty?
        proof_issues << "native certificate does not enumerate checked properties"
        properties = []
      end
      successful = {}
      properties.each_with_index do |property, index|
        unless property.is_a?(Hash)
          proof_issues << "native certificate property #{index} must be an object"
          next
        end
        id = property["id"].to_s
        obligation_id = property["obligation_id"].to_s
        status = property["status"].to_s
        proof_issues << "native certificate property #{index} needs an id" if id.empty?
        proof_issues << "native certificate property #{id} needs an obligation_id" if obligation_id.empty?
        obligation = obligation_map[obligation_id]
        unless obligation
          proof_issues << "native certificate property #{id} does not map to a contract proof obligation"
          next
        end
        unless property["proposition"] == obligation["proposition"]
          proof_issues << "native certificate proposition for #{id} differs from contract obligation #{obligation_id}"
        end
        if PROPERTY_SUCCESS.include?(status)
          successful[obligation_id] = true
        elsif PROPERTY_FAILURE.include?(status)
          proof_issues << "native certificate property #{id} is not a successful proof (status #{status.inspect})"
        else
          proof_issues << "native certificate property #{id} has unknown status #{status.inspect}"
        end
      end
      obligation_map.each_key do |obligation_id|
        proof_issues << "native certificate has no successful property for contract obligation #{obligation_id}" unless successful[obligation_id]
      end
      if coverage.is_a?(Hash)
        FFI_ASPECTS.each do |aspect|
          entry = coverage[aspect]
          unless entry.is_a?(Hash)
            proof_issues << "native certificate boundary_coverage is missing #{aspect}"
            next
          end
          status = entry["status"].to_s
          unless COVERAGE_STATUSES.include?(status)
            proof_issues << "native certificate boundary aspect #{aspect} is #{status.empty? ? 'unchecked' : status.inspect}; the contract is not proved"
            next
          end
          if status == COVERAGE_CHECKED
            referenced = Array(entry["obligations"])
            proof_issues << "native certificate boundary aspect #{aspect} is checked without a proof obligation" if referenced.empty?
            referenced.each do |obligation_id|
              unless obligation_map.key?(obligation_id)
                proof_issues << "native certificate boundary aspect #{aspect} references unknown obligation #{obligation_id}"
              end
              unless successful[obligation_id]
                proof_issues << "native certificate boundary aspect #{aspect} is marked checked but #{obligation_id} has no successful property"
              end
            end
            covered = obligation_map.values.any? do |obligation|
              Array(obligation["boundary_aspects"]).include?(aspect) &&
                successful[obligation["id"]]
            end
            proof_issues << "native certificate boundary aspect #{aspect} is marked checked but no successful property covers it" unless covered
          elsif entry["reason"].to_s.strip.empty?
            proof_issues << "native certificate boundary aspect #{aspect} is not_applicable without a reason"
          end
        end
        expected_unchecked = FFI_ASPECTS.reject { |aspect| coverage.dig(aspect, "status") == COVERAGE_CHECKED }
        unless Array(unchecked).sort == expected_unchecked.sort
          proof_issues << "native certificate unchecked aspects do not match the boundary coverage"
        end
        extra = Array(unchecked) - FFI_ASPECTS
        proof_issues << "native certificate unchecked list names unknown aspects: #{extra.join(', ')}" unless extra.empty?
      else
        proof_issues << "native certificate boundary_coverage must be an object"
      end
      {
        "status" => proof_issues.empty? ? "valid" : "invalid",
        "obligations" => obligations.map { |item| item.is_a?(Hash) ? item["id"] : item },
        "properties" => properties.map { |item| item.is_a?(Hash) ? item["id"] : item },
        "boundary_coverage" => coverage,
        "unchecked" => unchecked,
        "issues" => proof_issues
      }
    end

    def validate(entry:, dependency:, root:, expected_target_commit:, trust_store:, ffi_boundary:,
                 source_sha256:, lockfile_version:, certificate_path:, certificate_sha:,
                 reused_attestation_ids: [])
      Validator.new(
        entry: entry, dependency: dependency, root: root,
        expected_target_commit: expected_target_commit, trust_store: trust_store,
        ffi_boundary: ffi_boundary, source_sha256: source_sha256,
        lockfile_version: lockfile_version, certificate_path: certificate_path,
        certificate_sha: certificate_sha, reused_attestation_ids: reused_attestation_ids
      ).run
    end

    class Validator
      def initialize(entry:, dependency:, root:, expected_target_commit:, trust_store:, ffi_boundary:,
                     source_sha256:, lockfile_version:, certificate_path:, certificate_sha:,
                     reused_attestation_ids:)
        @entry = entry
        @dependency = dependency
        @root = File.expand_path(root)
        @expected_target_commit = expected_target_commit.to_s
        @trust_store = trust_store
        @ffi_boundary = ffi_boundary
        @source_sha256 = source_sha256.to_s
        @lockfile_version = lockfile_version.to_s
        @certificate_path = certificate_path
        @certificate_sha = certificate_sha
        @reused_attestation_ids = Array(reused_attestation_ids)
        @verification = entry["verification"].is_a?(Hash) ? entry["verification"] : {}
        @issues = []
        @warnings = []
      end

      def run
        return result("not_required") unless relevant?
        if @verification["attestation"].nil?
          if executed_claim?
            @issues << "executed native evidence needs a signed native_tool_run_attestation"
            return result("missing")
          end
          return result("not_required")
        end
        return result("invalid") unless load_and_verify_attestation
        check_key_scope
        check_attestation_identity
        check_dependency_binding
        check_tool_run_binding
        check_target_binding
        certificate = inspect_certificate
        inspect_proof_binding(certificate)
        check_trust
        check_reuse
        result(@issues.empty? ? "valid" : "invalid")
      end

      private

      def relevant?
        executed_claim? || @verification["attestation"].is_a?(Hash)
      end

      def executed_claim?
        @verification["synthetic"] != true && @verification["execution_kind"] == "executed"
      end

      def result(status)
        {
          "status" => status,
          "attestation" => @attestation_summary,
          "certificate_binding" => @certificate_binding || { "status" => "missing", "issues" => [] },
          "proof_binding" => @proof_binding || { "status" => "missing", "issues" => [] },
          "target_binding" => @target_binding || { "status" => "missing", "issues" => [] },
          "trust_boundary" => @trust_boundary,
          "run_id" => @attestation&.fetch("run_id", nil),
          "issues" => @issues.uniq,
          "warnings" => @warnings
        }
      end

      def artifact_path(path, label)
        if path.to_s.strip.empty?
          @issues << "native attestation #{label} needs a path"
          return nil
        end
        absolute = File.expand_path(path, @root)
        unless absolute.start_with?("#{@root}/")
          @issues << "native attestation #{label} path escapes the repository root: #{path}"
          return nil
        end
        absolute
      end

      def load_and_verify_attestation
        reference = @verification["attestation"]
        unless reference.is_a?(Hash)
          @issues << "native attestation reference must be an object"
          return false
        end
        if reference["kind"] && reference["kind"] != ATTESTATION_KIND
          @issues << "native attestation kind #{reference['kind'].inspect} is not #{ATTESTATION_KIND}"
        end
        %w[sha256 signature_path signature_sha256 key_id].each do |field|
          @issues << "native attestation reference needs #{field}" if reference[field].to_s.strip.empty?
        end
        path = artifact_path(reference["path"], "path")
        signature_path = artifact_path(reference["signature_path"], "signature")
        return false unless path && signature_path
        unless File.file?(path)
          @issues << "native attestation file is missing: #{reference['path']}"
          return false
        end
        actual_sha = NativeContract.sha256_file(path)
        if reference["sha256"] && reference["sha256"] != actual_sha
          @issues << "native attestation digest is stale"
          return false
        end
        unless File.file?(signature_path)
          @issues << "native attestation signature file is missing: #{reference['signature_path']}"
          return false
        end
        actual_signature_sha = NativeContract.sha256_file(signature_path)
        if reference["signature_sha256"] && reference["signature_sha256"] != actual_signature_sha
          @issues << "native attestation signature digest is stale"
          return false
        end
        document = JSON.parse(File.read(path, encoding: "utf-8"))
        unless document.is_a?(Hash) && document["kind"] == ATTESTATION_KIND
          @issues << "native attestation kind must be #{ATTESTATION_KIND}"
          return false
        end
        if @trust_store["issues"].is_a?(Array) && !@trust_store["issues"].empty?
          @issues.concat(@trust_store["issues"])
        end
        @key = Array(@trust_store["keys"]).find { |item| item.is_a?(Hash) && item["key_id"] == reference["key_id"] }
        unless @key
          @issues << "native attestation key #{reference['key_id'].inspect} is not pinned in the trust store"
          return false
        end
        signature = NativeContract.signature_bytes(signature_path)
        unless NativeContract.verify_signature(@key, document, signature)
          @issues << "native attestation signature does not verify for key #{reference['key_id']}"
          return false
        end
        @attestation = document
        @attestation_summary = {
          "path" => reference["path"],
          "sha256" => actual_sha,
          "signature_path" => reference["signature_path"],
          "signature_sha256" => actual_signature_sha,
          "key_id" => reference["key_id"],
          "signature_status" => "verified",
          "attestation_id" => document["attestation_id"],
          "run_id" => document["run_id"],
          "target_commit" => document["target_commit"],
          "tool" => document["tool"],
          "tool_version" => document["tool_version"],
          "command" => document["command"],
          "trust" => document["trust"]
        }
        true
      rescue JSON::ParserError => e
        @issues << "native attestation is not valid JSON: #{e.message}"
        false
      end

      def check_key_scope
        key = @key
        document = @attestation
        @issues << "native attestation trust key purpose must be native_verifier_attestation" unless key["purpose"] == "native_verifier_attestation"
        runner = document["runner"].is_a?(Hash) ? document["runner"] : {}
        @issues << "native attestation runner principal differs from the pinned key principal" unless runner["principal"] == key["principal"]
        unless Array(key["allowed_tools"]).include?(document["tool"])
          @issues << "native attestation tool #{document['tool'].inspect} is not authorized by key #{key['key_id']}"
        end
        unless Array(key["allowed_languages"]).include?(document["language"])
          @issues << "native attestation language #{document['language'].inspect} is not authorized by key #{key['key_id']}"
        end
        unless Array(key["allowed_scopes"]).include?(document["scope"])
          @issues << "native attestation scope #{document['scope'].inspect} is not authorized by key #{key['key_id']}"
        end
        captured_at = NativeContract.parse_time(document["captured_at"])
        not_before = NativeContract.parse_time(key["not_before"])
        not_after = NativeContract.parse_time(key["not_after"])
        if captured_at.nil?
          @issues << "native attestation captured_at must be an ISO-8601 timestamp"
        else
          @issues << "native attestation was captured before the key validity window" if not_before && captured_at < not_before
          @issues << "native attestation was captured after the key validity window" if not_after && captured_at > not_after
        end
        now = Time.now.utc
        @issues << "native attestation key is expired" if not_after && now > not_after
        @issues << "native attestation key is not yet valid" if not_before && now < not_before
      end

      def check_attestation_identity
        document = @attestation
        missing = ATTESTATION_FIELDS.reject { |field| document.key?(field) }
        @issues << "native attestation is missing #{missing.join(', ')}" unless missing.empty?
        @issues << "native attestation schema_version must be 1" unless document["schema_version"] == 1
        %w[attestation_id run_id target_commit tool tool_version language scope].each do |field|
          @issues << "native attestation #{field} must be nonempty" if document[field].to_s.strip.empty?
        end
        @issues << "native attestation tool must match the native verification tool" unless document["tool"] == @verification["tool"]
        @issues << "native attestation language must match the dependency language" unless document["language"] == @dependency["language"]
        @issues << "native attestation tool_version must match the native verification version" unless document["tool_version"] == @verification["version"]
        @issues << "native attestation exit_status must be 0" unless document["exit_status"] == 0
        unless document["build_flags"].is_a?(Array) && document["build_flags"].all? { |item| item.is_a?(String) }
          @issues << "native attestation build_flags must be an array of strings"
        end
        command = document["command"]
        if command.is_a?(Array) && !command.empty? && command.all? { |item| item.is_a?(String) && !item.strip.empty? }
          executable = File.basename(command.first).sub(/\.exe\z/i, "")
          accepted = document["tool"] == "kani" ? %w[kani kani-driver] : [document["tool"]]
          @issues << "native attestation executable #{executable.inspect} does not match tool #{document['tool'].inspect}" unless accepted.include?(executable)
          missing_flags = Array(document["build_flags"]) - command
          @issues << "native attestation build_flags are not a subset of the argv: #{missing_flags.join(', ')}" unless missing_flags.empty?
        else
          @issues << "native attestation command must be a nonempty argv"
        end
        runner = document["runner"]
        unless runner.is_a?(Hash)
          @issues << "native attestation runner record is missing"
        else
          @issues << "native attestation runner kind must be trusted_runner" unless runner["kind"] == "trusted_runner"
          @issues << "native attestation runner id must be nonempty" if runner["id"].to_s.strip.empty?
          @issues << "native attestation runner working_directory must be nonempty" if runner["working_directory"].to_s.strip.empty?
          @issues << "native attestation runner principal must be nonempty" if runner["principal"].to_s.strip.empty?
        end
        started = NativeContract.parse_time(document["started_at"])
        finished = NativeContract.parse_time(document["finished_at"])
        captured = NativeContract.parse_time(document["captured_at"])
        if started.nil? || finished.nil? || captured.nil?
          @issues << "native attestation started_at/finished_at/captured_at must be ISO-8601 timestamps"
        elsif started > finished || finished > captured
          @issues << "native attestation timestamps are not ordered started_at <= finished_at <= captured_at"
        end
        if captured && captured > Time.now.utc + 300
          @issues << "native attestation captured_at is in the future"
        end
        check_assumption_closure
      end

      def check_assumption_closure
        report = NativeContract.assumption_closure(
          assumptions: @attestation["assumptions"], axioms: @attestation["axioms"]
        )
        @assumption_ids = report.fetch("assumption_ids")
        @issues.concat(report.fetch("issues"))
      end

      def check_dependency_binding
        document = @attestation
        dependency = document["dependency"]
        unless dependency.is_a?(Hash)
          @issues << "native attestation dependency binding is missing"
          return
        end
        expected_contract_sha = NativeContract.contract_digest(@dependency)
        expected_boundary_sha = @ffi_boundary ? NativeContract.ffi_boundary_digest(@ffi_boundary) : nil
        comparisons = {
          "id" => [dependency["id"], @dependency["id"]],
          "gem" => [dependency["gem"], @dependency["gem"]],
          "gem_version" => [dependency["gem_version"], @lockfile_version],
          "platform" => [dependency["platform"], @entry["platform"]],
          "operation" => [dependency["operation"], @dependency["operation"]],
          "contract_sha256" => [dependency["contract_sha256"], expected_contract_sha],
          "ffi_boundary_sha256" => [dependency["ffi_boundary_sha256"], expected_boundary_sha],
          "source_sha256" => [dependency["source_sha256"], @source_sha256]
        }
        comparisons.each do |field, (actual, expected)|
          next if !expected.to_s.empty? && actual == expected

          @issues << "native attestation dependency #{field} #{actual.inspect} does not match #{expected.inspect}"
        end
        source = document["source"]
        if source.is_a?(Hash)
          @issues << "native attestation source path must be nonempty" if source["path"].to_s.strip.empty?
          @issues << "native attestation source digest differs from the native source artifact" unless source["sha256"] == @source_sha256
        else
          @issues << "native attestation source binding is missing"
        end
        harness = document["harness"]
        if harness.is_a?(Hash)
          harness_path = artifact_path(harness["path"], "harness path")
          if harness_path
            unless File.file?(harness_path)
              @issues << "native attestation harness is missing: #{harness['path']}"
            else
              actual = NativeContract.sha256_file(harness_path)
              @issues << "native attestation harness digest differs from the harness artifact" unless harness["sha256"] == actual
            end
          end
        else
          @issues << "native attestation harness binding is missing"
        end
        @issues << "native attestation FFI boundary digest differs from the declared boundary" unless document["ffi_boundary_sha256"] == expected_boundary_sha
        certificate = document["certificate"]
        if certificate.is_a?(Hash)
          @issues << "native attestation certificate digest differs from the certificate artifact" unless certificate["sha256"] == @certificate_sha
          @issues << "native attestation certificate path differs from the native certificate path" unless certificate["path"] == @verification.dig("certificate", "path")
        else
          @issues << "native attestation certificate binding is missing"
        end
        output = document["output"]
        if output.is_a?(Hash)
          output_path = artifact_path(output["path"], "output path")
          if output_path
            unless File.file?(output_path)
              @issues << "native attestation output is missing: #{output['path']}"
            else
              actual = NativeContract.sha256_file(output_path)
              @issues << "native attestation output digest differs from the captured output" unless output["sha256"] == actual
              text = File.read(output_path, encoding: "utf-8", invalid: :replace, undef: :replace)
              normalized = NativeContract.normalized_output(text, tool: document["tool"])
              normalized_sha = NativeContract.sha256_hex(normalized)
              @issues << "native attestation normalized output digest is stale" unless output["normalized_sha256"] == normalized_sha
              scan = NativeContract.scan_output(text, tool: document["tool"])
              @issues.concat(scan.fetch("issues"))
              binding = NativeContract.output_binding(text, tool: document["tool"], properties: document["properties"])
              @issues.concat(binding.fetch("issues"))
            end
          end
        else
          @issues << "native attestation output binding is missing"
        end
      end

      def check_tool_run_binding
        tool_run = @verification["tool_run"]
        unless tool_run.is_a?(Hash)
          @issues << "native attestation needs the matching tool_run record"
          return
        end
        document = @attestation
        comparisons = {
          "command" => [tool_run["command"], document["command"]],
          "exit_status" => [tool_run["exit_status"], document["exit_status"]],
          "tool_version" => [tool_run["tool_version"], document["tool_version"]],
          "language" => [tool_run["language"], document["language"]],
          "output_sha256" => [tool_run["output_sha256"], document.dig("output", "sha256")],
          "certificate_sha256" => [tool_run["certificate_sha256"], document.dig("certificate", "sha256")],
          "source_sha256" => [tool_run["source_sha256"], document.dig("source", "sha256")],
          "ffi_boundary_sha256" => [tool_run["ffi_boundary_sha256"], document["ffi_boundary_sha256"]]
        }
        comparisons.each do |field, (actual, expected)|
          next if actual == expected

          @issues << "native attestation #{field} does not match the tool_run record"
        end
        tool_run_trust = tool_run["trust"].is_a?(Hash) ? tool_run["trust"]["kind"] : tool_run["trust"]
        attestation_trust = document.dig("trust", "kind")
        @issues << "native attestation trust does not match the tool_run trust record" unless tool_run_trust == attestation_trust
        @issues << "native attestation captured_at does not match the tool_run captured_at" if tool_run["captured_at"].to_s != document["captured_at"].to_s
      end

      def check_target_binding
        document = @attestation
        if @expected_target_commit.empty?
          @issues << "native evidence has no target commit binding"
          @target_binding = { "status" => "missing", "issues" => ["no expected target commit"] }
          return
        end
        unless document["target_commit"] == @expected_target_commit
          @issues << "native attestation target commit #{document['target_commit'].inspect} does not match expected #{@expected_target_commit.inspect}"
        end
        paths = {}
        source = document["source"]
        # The target commit binds the reviewed source snapshot. The harness is
        # bound by the signed attestation's current digest; a harness may be
        # added with the evidence commit, after the source snapshot.
        paths[source["path"]] = source["sha256"] if source.is_a?(Hash) && source["path"]
        Array(@dependency["source_paths"]).each do |path|
          absolute = File.expand_path(path, @root)
          paths[path] = NativeContract.sha256_file(absolute) if absolute.start_with?("#{@root}/") && File.file?(absolute)
        end
        @target_binding = NativeContract.verify_target_commit(
          root: @root, commit: @expected_target_commit, paths: paths
        )
        @issues.concat(@target_binding.fetch("issues"))
      end

      def inspect_certificate
        document = @attestation
        unless @certificate_path && File.file?(@certificate_path)
          @issues << "native executed evidence needs a structured #{CERTIFICATE_KIND} certificate"
          @certificate_binding = { "status" => "missing", "issues" => [] }
          return nil
        end
        certificate = JSON.parse(File.read(@certificate_path, encoding: "utf-8"))
        unless certificate.is_a?(Hash) && certificate["kind"] == CERTIFICATE_KIND
          @issues << "native executed evidence needs a structured #{CERTIFICATE_KIND} certificate"
          @certificate_binding = { "status" => "not_structured", "issues" => [] }
          return nil
        end
        missing = CERTIFICATE_FIELDS.reject { |field| certificate.key?(field) }
        @issues << "native certificate is missing #{missing.join(', ')}" unless missing.empty?
        comparisons = {
          "tool" => [certificate["tool"], document["tool"]],
          "tool_version" => [certificate["tool_version"], document["tool_version"]],
          "language" => [certificate["language"], document["language"]],
          "run_id" => [certificate["run_id"], document["run_id"]],
          "target_commit" => [certificate["target_commit"], document["target_commit"]],
          "command" => [certificate["command"], document["command"]],
          "build_flags" => [certificate["build_flags"], document["build_flags"]],
          "exit_status" => [certificate["exit_status"], document["exit_status"]],
          "source" => [certificate["source"], document["source"]],
          "harness" => [certificate["harness"], document["harness"]],
          "ffi_boundary_sha256" => [certificate["ffi_boundary_sha256"], document["ffi_boundary_sha256"]],
          "dependency" => [certificate["dependency"], document["dependency"]],
          "output" => [certificate["output"], document["output"]],
          "properties" => [certificate["properties"], document["properties"]],
          "boundary_coverage" => [certificate["boundary_coverage"], document["boundary_coverage"]],
          "unchecked" => [certificate["unchecked"], document["unchecked"]],
          "trust" => [certificate["trust"], document["trust"]],
          "scope" => [certificate["scope"], document["scope"]],
          "assumptions" => [certificate["assumptions"], document["assumptions"]],
          "axioms" => [certificate["axioms"], document["axioms"]]
        }
        comparisons.each do |field, (actual, expected)|
          next if NativeContract.canonical_json(actual) == NativeContract.canonical_json(expected)

          @issues << "native certificate #{field} differs from the signed attestation"
        end
        outcome = certificate["verification_outcome"].to_s
        unless outcome == "success"
          @issues << "native certificate verification_outcome #{outcome.inspect} does not support proved"
          @issues << "native certificate reports a failed verification" if outcome.match?(/fail|violation|counterexample|timeout|unknown/i)
        end
        @certificate_binding = {
          "status" => @issues.empty? ? "valid" : "invalid",
          "path" => @verification.dig("certificate", "path"),
          "sha256" => @certificate_sha,
          "kind" => certificate["kind"],
          "tool" => certificate["tool"],
          "tool_version" => certificate["tool_version"],
          "run_id" => certificate["run_id"],
          "verification_outcome" => certificate["verification_outcome"],
          "issues" => []
        }
        certificate
      rescue JSON::ParserError => e
        @issues << "native certificate is not valid JSON: #{e.message}"
        @certificate_binding = { "status" => "invalid", "issues" => [] }
        nil
      end

def inspect_proof_binding(certificate)
  document = @attestation
  properties = document["properties"]
  coverage = document["boundary_coverage"]
  unchecked = document["unchecked"]
  obligations = Array(@dependency["proof_obligations"])
  report = NativeContract.proof_binding(
    properties: properties, coverage: coverage, unchecked: unchecked, obligations: obligations
  )
  proof_issues = report.fetch("issues").dup
  if certificate
    proof_issues << "native certificate properties differ from the signed attestation" unless NativeContract.canonical_json(certificate["properties"]) == NativeContract.canonical_json(properties)
    proof_issues << "native certificate boundary_coverage differs from the signed attestation" unless NativeContract.canonical_json(certificate["boundary_coverage"]) == NativeContract.canonical_json(coverage)
    proof_issues << "native certificate unchecked list differs from the signed attestation" unless NativeContract.canonical_json(certificate["unchecked"]) == NativeContract.canonical_json(unchecked)
  end
  @issues.concat(proof_issues)
  @proof_binding = report.merge("status" => proof_issues.empty? ? "valid" : "invalid", "issues" => proof_issues)
end

      def check_trust
        document = @attestation
        trust = document["trust"]
        unless trust.is_a?(Hash)
          @issues << "native attestation needs an external trust record"
          @trust_boundary = "untrusted"
          return
        end
        kind = trust["kind"].to_s
        if kind != TRUST_KIND
          @issues << "native attestation trust must be #{TRUST_KIND}"
          @issues << "native attestation cannot claim kernel_checked; the Lean kernel does not replay #{document['tool']}" if kind == "kernel_checked"
          @trust_boundary = "untrusted"
        else
          @trust_boundary = TRUST_KIND
        end
        @issues << "native attestation trust must record not_kernel_checked: true" unless trust["not_kernel_checked"] == true
        assumption_id = trust["assumption_id"].to_s
        if assumption_id.empty?
          @issues << "native attestation trust needs an assumption_id"
        elsif @assumption_ids && !@assumption_ids.include?(assumption_id)
          @issues << "native attestation trust assumption_id #{assumption_id.inspect} is not in the assumptions list"
        end
        declared = @verification["trust"].is_a?(Hash) ? @verification["trust"]["kind"] : @verification["trust"]
        if declared && declared != kind
          @issues << "native attestation trust differs from the verification trust record"
        end
        declared_assumption = @verification["trust"].is_a?(Hash) ? @verification["trust"]["assumption_id"] : nil
        if declared_assumption && declared_assumption != assumption_id
          @issues << "native attestation trust assumption_id differs from the verification trust record"
        end
      end

      def check_reuse
        return unless @reused_attestation_ids.include?(@dependency["id"])

        @issues << "native attestation run_id #{@attestation['run_id'].inspect} is reused by another dependency"
      end
    end
  end
end
