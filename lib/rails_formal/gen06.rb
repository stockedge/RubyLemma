# frozen_string_literal: true

require_relative "gen04"
require_relative "gen05"

module RailsFormal
  # GEN-06.W1: extend a proved Gen05 candidate with non-vacuity and a strict
  # unobserved witness, then check the complete Lean source and audit axioms.
  module Gen06
    LEAN_TIMEOUT_SECONDS = Gen05::LEAN_TIMEOUT_SECONDS
    ALLOWED_AXIOMS = Gen05::ALLOWED_AXIOMS
    THEOREMS = %w[
      applicable generalization_sound candidate_exists fresh_pre
      fresh_not_observed pre_satisfiable strict_witness_original
      strict_witness_not_candidate strict_separation
    ].freeze

    module_function

    def prove(group, candidate, evidence:)
      base = Gen05.prove(group, candidate, evidence: evidence)
      unless base.is_a?(Hash)
        return failure("unknown", "base_prove_invalid")
      end

      payload = base["payload_sha256"].to_s
      unless base["status"] == "proved"
        status = base["status"] == "unknown" ? "unknown" : "refuted"
        return failure(status, base["reason"] || "base_proof_failed").merge(
          "lean_source" => base["lean_source"].to_s,
          "payload_sha256" => payload,
          "witness" => nil,
          "axioms" => Array(base["axioms"]),
          "theorem" => base["theorem"].to_s
        )
      end

      rows = group.fetch("expectations")
      input_type = group.fetch("input_type")
      output_type = group.fetch("output_type")
      variable = input_variable(rows)
      observed = rows.map { |row| input_value(row.fetch("input")) }

      fresh = choose_unseen(candidate, input_type, observed, variable)
      if fresh.nil?
        # Finite search cannot establish absence over Int. Require a kernel proof.
        inputs = observed.uniq.map { |x| Gen04.lean_literal(x) }.join(", ")
        source = base.fetch("lean_source") + <<~LEAN
          theorem no_fresh_input : ∀ x : #{input_type}, Pre x → x ∈ [#{inputs}] := by
            intro x
            #{input_type == "Bool" ? "cases x <;> decide" : "simp [Pre] <;> omega"}
          #print axioms no_fresh_input
        LEAN
        out, _, process, timeout = Gen05.run_lean(source)
        deps = Gen05.parse_axioms(out.to_s, "no_fresh_input")
        absent = !timeout && process&.success? && deps && (deps - ALLOWED_AXIOMS).empty?
        return failure(absent ? "refuted" : "unknown",
                       absent ? "no_unseen_applicable_input" : "search_inconclusive").merge(
          "lean_source" => absent ? source : base["lean_source"],
          "payload_sha256" => payload,
          "witness" => nil,
          "axioms" => Array(base["axioms"]) | (absent ? deps : []),
          "theorem" => base["theorem"].to_s
        )
      end

      candidate_output = Gen04.evaluate(candidate.fetch("body"), fresh, variable: variable)
      altered = output_type == "Bool" ? !candidate_output : candidate_output + 1
      witness = {
        "input" => fresh,
        "fresh" => fresh,
        "candidate_output" => candidate_output,
        "alternative_output" => altered,
        "altered" => altered
      }

      source = extend_source(
        base.fetch("lean_source"), input_type, output_type, rows, fresh,
        candidate_output, altered
      )
      stdout, stderr, status, timed_out = Gen05.run_lean(source)
      if timed_out
        return failed("unknown", "lean_timeout", base, payload, witness, source, stdout, stderr)
      end
      if status.nil?
        return failed("unknown", "lean_unavailable", base, payload, witness, source, stdout, stderr)
      end

      reports = THEOREMS.to_h { |name| [name, Gen05.parse_axioms(stdout.to_s, name)] }
      axioms = reports.values.compact.flatten.uniq.sort
      missing = reports.select { |_name, value| value.nil? }.keys
      forbidden = axioms - ALLOWED_AXIOMS

      unless status.success?
        return failed("unknown", "lean_check_failed", base, payload, witness, source, stdout, stderr, axioms)
      end
      unless missing.empty?
        return failed("unknown", "axiom_audit_incomplete", base, payload, witness, source, stdout, stderr, axioms)
      end
      unless forbidden.empty?
        return failed("refuted", "unapproved_axiom", base, payload, witness, source, stdout, stderr, axioms)
      end
      unless stdout.to_s.include?("strict_separation") && stdout.to_s.include?("candidate_exists")
        return failed("unknown", "ascription_mismatch", base, payload, witness, source, stdout, stderr, axioms)
      end

      {
        "status" => "proved",
        "axioms_by_theorem" => base.fetch("axioms_by_theorem").merge(reports),
        "lean_sha256" => Digest::SHA256.hexdigest(source),
        "lean_source" => source,
        "payload_sha256" => payload,
        "witness" => witness,
        "axioms" => axioms,
        "theorem" => base["theorem"].to_s
      }
    rescue ArgumentError, KeyError, TypeError, ZeroDivisionError
      failure("refuted", "invalid_input")
    rescue SystemCallError
      failure("unknown", "lean_unavailable")
    end

    def failed(status, reason, base, payload, witness, source, stdout, stderr, axioms = [])
      failure(status, reason).merge(
        "lean_source" => source,
        "payload_sha256" => payload,
        "witness" => witness,
        "axioms" => axioms,
        "theorem" => base["theorem"].to_s,
        "lean_stdout" => stdout.to_s,
        "lean_stderr" => stderr.to_s
      )
    end

    def failure(status, reason)
      {
        "status" => status,
        "lean_source" => "",
        "payload_sha256" => "",
        "witness" => nil,
        "axioms" => [],
        "theorem" => "",
        "reason" => reason
      }
    end

    def input_value(input)
      case input
      when Array
        raise ArgumentError, "Gen06 requires unary input" unless input.length == 1

        input.first
      when Hash
        raise ArgumentError, "Gen06 requires unary input" unless input.length == 1

        input.values.first
      else
        raise ArgumentError, "invalid expectation input"
      end
    end

    def input_variable(rows)
      input = rows.first.fetch("input")
      return input.keys.first if input.is_a?(Hash) && input.length == 1

      "x"
    end

    def choose_unseen(candidate, input_type, observed, variable)
      seen = {}
      observed.each do |value|
        seen[value] = true
        raise ArgumentError, "observed input type mismatch" unless type_of(value) == input_type
      end

      candidates = unseen_candidates(candidate, input_type, observed)
      candidates.find do |value|
        next false if seen.key?(value)

        Gen04.evaluate(candidate.fetch("pre"), value, variable: variable) == true
      end
    end

    def unseen_candidates(candidate, input_type, observed)
      return [true, false] if input_type == "Bool"
      unless input_type == "Int"
        raise ArgumentError, "unsupported input type"
      end

      values = []
      add = ->(value) { values << value unless values.include?(value) }
      [0, 1, -1].each(&add)
      int_constants(candidate.fetch("pre")).each { |value| add.call(value) }
      int_constants(candidate.fetch("body")).each { |value| add.call(value) }
      sorted = observed.select { |value| value.is_a?(Integer) }.uniq.sort
      sorted.each do |value|
        add.call(value - 1)
        add.call(value + 1)
      end
      sorted.first(1).each { |value| add.call(value - 1) }
      sorted.last(1).each { |value| add.call(value + 1) }
      (int_constants(candidate.fetch("pre")) + int_constants(candidate.fetch("body"))).uniq.each do |value|
        add.call(value)
        add.call(value - 1)
        add.call(value + 1)
      end
      values
    end

    def int_constants(node)
      return [] unless node.is_a?(Hash)

      result = []
      result << node["value"] if node["op"] == "const" && node["value"].is_a?(Integer)
      Array(node["args"]).each { |child| result.concat(int_constants(child)) }
      result
    end

    def type_of(value)
      return "Int" if value.is_a?(Integer)
      return "Bool" if value == true || value == false

      nil
    end

    def extend_source(base_source, input_type, output_type, rows, fresh, candidate_output, altered)
      fresh_lit = Gen05.lean_literal(fresh)
      typed_fresh = Gen04.lean_literal(fresh)
      typed_altered = Gen04.lean_literal(altered)
      typed_candidate = Gen04.lean_literal(candidate_output)
      observed_lits = rows.map { |row| Gen04.lean_literal(input_value(row.fetch("input"))) }
      unfolded = (["strict_witness", "OriginalRSpec"] + rows.each_index.map { |i| "T_#{i}" }).join(", ")
      t_names = rows.each_index.map { |i| "T_#{i}" }

      lines = [base_source.chomp, ""]
      lines << "theorem fresh_pre : Pre (#{fresh_lit}) := by"
      lines << "  unfold Pre"
      lines << "  decide"
      lines << ""
      lines << "theorem fresh_not_observed : ((#{typed_fresh}) ∉ " \
               "([#{observed_lits.join(', ')}] : List #{input_type})) := by decide"
      lines << "theorem pre_satisfiable : ∃ x : #{input_type}, Pre x := ⟨#{fresh_lit}, fresh_pre⟩"
      lines << "theorem candidate_exists : ∃ f : #{input_type} → #{output_type}, Candidate f := " \
               "⟨rule, fun _ _ => rfl⟩"
      lines << ""
      lines << "def strict_witness : #{input_type} → #{output_type} :=" \
               " fun x => if x = #{fresh_lit} then #{typed_altered} else rule x"
      lines << ""
      lines << "theorem strict_witness_not_candidate : ¬ Candidate strict_witness := by"
      lines << "  intro h"
      lines << "  have hfresh : strict_witness (#{fresh_lit}) = rule (#{fresh_lit}) := " \
               "h (#{fresh_lit}) fresh_pre"
      lines << "  have hcalc : rule (#{fresh_lit}) = #{typed_candidate} := by"
      lines << "    unfold rule"
      lines << "    decide"
      lines << "  have hdiff : #{typed_altered} ≠ #{typed_candidate} := by decide"
      lines << "  have hleft : strict_witness (#{fresh_lit}) = #{typed_altered} := by"
      lines << "    unfold strict_witness"
      lines << "    simp"
      lines << "  rw [hleft, hcalc] at hfresh"
      lines << "  exact hdiff hfresh"
      lines << ""
      lines << "theorem strict_witness_original : OriginalRSpec strict_witness := by"
      lines << "  have hrule : OriginalRSpec rule := generalization_sound rule (fun _ _ => rfl)"
      lines << "  simpa [#{unfolded}] using hrule"
      lines << ""
      lines << "theorem strict_separation : ∃ g : #{input_type} → #{output_type}, " \
               "OriginalRSpec g ∧ ¬ Candidate g := " \
               "⟨strict_witness, strict_witness_original, strict_witness_not_candidate⟩"
      lines << ""
      lines << "example : ∃ f : #{input_type} → #{output_type}, Candidate f := candidate_exists"
      lines << "example : ∃ g : #{input_type} → #{output_type}, " \
               "OriginalRSpec g ∧ ¬ Candidate g := strict_separation"
      lines << "#check (candidate_exists : ∃ f : #{input_type} → #{output_type}, Candidate f)"
      lines << "#check (strict_separation : ∃ g : #{input_type} → #{output_type}, " \
               "OriginalRSpec g ∧ ¬ Candidate g)"
      lines << "#check (strict_witness : #{input_type} → #{output_type})"
      THEOREMS.each { |name| lines << "#print axioms #{name}" }
      lines << ""
      lines.join("\n")
    end
  end
end
