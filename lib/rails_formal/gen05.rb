# frozen_string_literal: true

require "digest"
require "open3"
require "timeout"
require_relative "rspec_expectation_extractor"
require_relative "gen01"
require_relative "gen02"
require_relative "gen03"
require_relative "gen04"

module RailsFormal
  # GEN-05.W1: prove applicability and universal subsumption of a compiled
  # Gen04 candidate over the complete original Gen02 group, using the kernel
  # (lean --stdin), an independent type ascription, and an axiom audit.
  module Gen05
    LEAN_TIMEOUT_SECONDS = 300
    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze

    module_function

    def prove(group, candidate, evidence:)
      unless evidence.is_a?(Hash) &&
             evidence["expectations"].is_a?(Array) && evidence["exclusions"].is_a?(Array)
        return failure("refuted", "invalid_evidence")
      end
      unless group.is_a?(Hash) && candidate.is_a?(Hash)
        return failure("refuted", "invalid_input")
      end

      expected_group, reason = expected_group(group, evidence, candidate)
      return failure("refuted", reason) if reason

      rows = expected_group.fetch("expectations")
      return failure("refuted", "empty_original_conjunction") if rows.empty?

      begin
        compiled = Gen04.compile(expected_group, candidate)
        propositions = Gen01.propositions(rows)
      rescue ArgumentError => error
        reason = error.message.include?("payload_sha256") ? "candidate_id_proof_mismatch" : "invalid_candidate"
        return failure("refuted", reason)
      end

      source = lean_source(expected_group, candidate, compiled, propositions, rows)
      payload = compiled.fetch("payload_sha256")
      theorem = theorem_type(expected_group)

      concrete_reason = concrete_counterexample(candidate, rows)
      if concrete_reason
        return failure("refuted", concrete_reason).merge(
          "lean_source" => source, "payload_sha256" => payload, "theorem" => theorem, "axioms" => []
        )
      end

      stdout, stderr, status, timed_out = run_lean(source)
      if timed_out
        return failure("unknown", "lean_timeout").merge(
          "lean_source" => source, "payload_sha256" => payload, "theorem" => theorem, "axioms" => []
        )
      end
      if status.nil?
        return failure("unknown", "lean_unavailable").merge(
          "lean_source" => source, "payload_sha256" => payload, "theorem" => theorem, "axioms" => []
        )
      end

      theorem_names = ["applicable", "generalization_sound", "candidate_semantics"]
      reports = theorem_names.to_h { |name| [name, parse_axioms(stdout, name)] }
      axioms = reports.values.compact.flatten.uniq.sort
      missing = reports.select { |_name, value| value.nil? }.keys
      forbidden = axioms - ALLOWED_AXIOMS

      if !status.success?
        return failure("unknown", "lean_check_failed").merge(
          "lean_source" => source, "payload_sha256" => payload, "theorem" => theorem,
          "axioms" => axioms, "lean_stdout" => stdout, "lean_stderr" => stderr
        )
      end
      unless missing.empty?
        return failure("unknown", "axiom_audit_incomplete").merge(
          "lean_source" => source, "payload_sha256" => payload, "theorem" => theorem,
          "axioms" => axioms, "lean_stdout" => stdout, "lean_stderr" => stderr
        )
      end
      unless forbidden.empty?
        return failure("refuted", "unapproved_axiom").merge(
          "lean_source" => source, "payload_sha256" => payload, "theorem" => theorem,
          "axioms" => axioms, "lean_stdout" => stdout, "lean_stderr" => stderr
        )
      end
      unless ascription_present?(stdout, expected_group)
        return failure("unknown", "ascription_mismatch").merge(
          "lean_source" => source, "payload_sha256" => payload, "theorem" => theorem,
          "axioms" => axioms, "lean_stdout" => stdout, "lean_stderr" => stderr
        )
      end

      {
        "status" => "proved",
        "axioms_by_theorem" => reports,
        "source_ids" => rows.map { |row| row.fetch("id") },
        "lean_sha256" => Digest::SHA256.hexdigest(source),
        "lean_source" => source,
        "payload_sha256" => payload,
        "theorem" => theorem,
        "axioms" => axioms
      }
    rescue SystemCallError
      failure("unknown", "lean_unavailable")
    end

    def failure(status, reason)
      {
        "status" => status,
        "lean_source" => "",
        "payload_sha256" => "",
        "theorem" => "",
        "axioms" => [],
        "reason" => reason
      }
    end

    def expected_group(group, evidence, candidate)
      return [nil, "empty_original_conjunction"] if evidence["expectations"].empty?
      return [nil, "empty_original_conjunction"] unless group["expectations"].is_a?(Array) && !group["expectations"].empty?
      return [nil, "invalid_group"] unless group.keys.all? { |key| key.is_a?(String) }

      grouped = Gen02.group(evidence)
      expected = grouped["groups"].find { |entry| entry["id"] == group["id"] }
      expected ||= grouped["groups"].find do |entry|
        entry["target"] == group["target"] && entry["input_type"] == group["input_type"] &&
          entry["output_type"] == group["output_type"] && entry["context"] == group["context"]
      end
      return [nil, "missing_target_expectation"] if expected.nil?

      expected_ids = expected["expectations"].map { |row| row["id"] }
      supplied = group["expectations"]
      return [nil, "invalid_group"] unless supplied.all? { |row| row.is_a?(Hash) && row["id"].is_a?(String) }
      supplied_ids = supplied.map { |row| row["id"] }
      return [nil, "duplicate_target_expectation"] if supplied_ids.uniq.length != supplied_ids.length
      return [nil, "missing_target_expectation"] unless (expected_ids - supplied_ids).empty?
      return [nil, "unexpected_target_expectation"] unless (supplied_ids - expected_ids).empty?

      expected_by_id = expected["expectations"].to_h { |row| [row["id"], row] }
      supplied.each do |row|
        original = expected_by_id.fetch(row["id"])
        if row["expected"] != original["expected"]
          return [nil, "expectation_value_mismatch"]
        end
        if row["positive"] != original["positive"]
          return [nil, "expectation_polarity_mismatch"]
        end
        return [nil, "expectation_input_mismatch"] if row["input"] != original["input"]
        return [nil, "expectation_target_mismatch"] if row["target"] != original["target"]
      end
      return [nil, "group_mismatch"] unless group == expected
      return [nil, "missing_target_expectation"] if expected_ids.empty?

      evidence_ids = candidate["evidence_ids"]
      unless evidence_ids.is_a?(Array) && evidence_ids.all? { |id| id.is_a?(String) && !id.empty? }
        return [nil, "invalid_candidate"]
      end
      return [nil, "missing_target_expectation"] unless (expected_ids - evidence_ids).empty?
      return [nil, "unexpected_target_expectation"] unless (evidence_ids - expected_ids).empty?
      return [nil, "duplicate_target_expectation"] if evidence_ids.uniq.length != evidence_ids.length

      [expected, nil]
    rescue ArgumentError, TypeError
      [nil, "invalid_evidence"]
    end

    def concrete_counterexample(candidate, rows)
      rows.each do |row|
        input = row.fetch("input").first
        pre = Gen04.evaluate(candidate.fetch("pre"), input)
        return "target_input_outside_precondition" unless pre == true

        actual = Gen04.evaluate(candidate.fetch("body"), input)
        expected = row.fetch("expected")
        holds = row.fetch("positive") ? actual == expected : actual != expected
        return "expectation_value_mismatch" unless holds
      end
      nil
    rescue ArgumentError, KeyError, ZeroDivisionError
      "invalid_candidate"
    end

    def lean_source(group, _candidate, compiled, propositions, rows)
      input_type = group.fetch("input_type")
      output_type = group.fetch("output_type")
      variables = rows.map { |row| row.fetch("input").first }
      lines = []
      lines << propositions.chomp
      lines << compiled.fetch("lean_source").chomp
      lines << ""
      lines << "-- payload_sha256: #{compiled.fetch('payload_sha256')}"
      variables.each_with_index do |value, index|
        lines << "theorem applicable_#{index} : Pre (#{lean_literal(value)}) := by"
        lines << "  unfold Pre; decide"
      end
      pre_terms = variables.each_index.map { |index| "Pre (#{lean_literal(variables[index])})" }
      conjunction = pre_terms.join(" ∧ ")
      if variables.length == 1
        lines << "theorem applicable : #{conjunction} := applicable_0"
      else
        constructors = variables.each_index.map { |index| "applicable_#{index}" }.join(", ")
        lines << "theorem applicable : #{conjunction} := ⟨#{constructors}⟩"
      end
      lines << ""
      lines << "theorem generalization_sound : ∀ f : #{input_type} → #{output_type}, Candidate f → OriginalRSpec f := by"
      lines << "  intro f hf"
      lines << "  unfold OriginalRSpec"
      if rows.length == 1
        lines << "  unfold T_0"
        lines << "  have h : f (#{lean_literal(variables[0])}) = rule (#{lean_literal(variables[0])}) := hf (#{lean_literal(variables[0])}) applicable_0"
        lines << "  rw [h]"
        lines << "  unfold rule"
        lines << "  decide"
      else
        lines << "  refine ⟨#{rows.each_index.map { |i| '?_' }.join(', ')}⟩"
        rows.each_index do |index|
          lines << "  · unfold T_#{index}"
          lines << "    have h : f (#{lean_literal(variables[index])}) = rule (#{lean_literal(variables[index])}) := hf (#{lean_literal(variables[index])}) applicable_#{index}"
          lines << "    rw [h]"
          lines << "    unfold rule"
          lines << "    decide"
        end
      end
      lines << ""
      lines << "example : #{conjunction} := applicable"
      lines << "example : ∀ f : #{input_type} → #{output_type}, Candidate f → OriginalRSpec f := generalization_sound"
      # Reconstruct the type directly from the source rows, independently of T_i.
      original = rows.map do |row|
        "f (#{lean_literal(row.fetch('input').first)}) #{row.fetch('positive') ? '=' : '≠'} " \
          "(#{lean_literal(row.fetch('expected'))})"
      end.join(" ∧ ")
      lines << "example : ∀ f : #{input_type} → #{output_type}, Candidate f → #{original} := generalization_sound"
      lines << "#print axioms candidate_semantics"
      lines << "#check (applicable : #{conjunction})"
      lines << "#check (generalization_sound : ∀ f : #{input_type} → #{output_type}, Candidate f → OriginalRSpec f)"
      lines << "#print axioms applicable"
      lines << "#print axioms generalization_sound"
      lines << ""
      lines.join("\n")
    end

    def lean_literal(value)
      return "true" if value == true
      return "false" if value == false

      "(#{value})"
    end

    def theorem_type(group)
      "generalization_sound : ∀ f : #{group.fetch('input_type')} → #{group.fetch('output_type')}, Candidate f → OriginalRSpec f"
    end

    def run_lean(source, env: {}, chdir: nil)
      options = chdir ? { chdir: chdir } : {}
      stdin, stdout, stderr, wait = Open3.popen3(env, "lean", "--stdin", **options)
      begin
        stdin.write(source)
        stdin.close
        out_thread = Thread.new { stdout.read rescue "" }
        err_thread = Thread.new { stderr.read rescue "" }
        timed_out = false
        begin
          Timeout.timeout(LEAN_TIMEOUT_SECONDS) { wait.join }
        rescue Timeout::Error
          timed_out = true
          begin
            Process.kill("KILL", wait.pid)
          rescue Errno::ESRCH
            nil
          end
          [stdout, stderr].each { |stream| stream.close unless stream.closed? }
        end
        [out_thread.value, err_thread.value, wait.value, timed_out]
      ensure
        stdin.close unless stdin.closed?
      end
    rescue SystemCallError
      [nil, nil, nil, false]
    end

    def parse_axioms(stdout, name)
      escaped = Regexp.escape(name)
      if stdout.match?(/'#{escaped}' does not depend on any axioms/)
        []
      elsif (match = stdout.match(/'#{escaped}' depends on axioms: \[([^\]]*)\]/))
        match[1].split(",").map(&:strip).reject(&:empty?).sort
      end
    end

    def ascription_present?(stdout, group)
      input_type = group.fetch("input_type")
      output_type = group.fetch("output_type")
      stdout.include?("generalization_sound") &&
        stdout.match?(/Candidate f → OriginalRSpec f/) &&
        stdout.include?("applicable") &&
        stdout.include?(input_type) && stdout.include?(output_type)
    end
  end
end
