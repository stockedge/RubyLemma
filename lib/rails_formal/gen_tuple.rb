# frozen_string_literal: true

require_relative "gen_constraint"
require_relative "gen03"
require_relative "gen04"
require_relative "gen05"

module RailsFormal
  # GEN-05.W1: generalize RSpec rows over an n-ary Int/Bool product.
  module GenTuple
    MAX_FRESH_ATTEMPTS = 50_000
    CORE_THEOREMS = %w[
      applicable applicability generalization_sound candidate_exists existence
      pre_satisfiable fresh_pre fresh_not_observed strict_witness_not_candidate
      strict_witness_original strict_separation
    ].freeze

    module_function

    def prove(rows, candidate)
      info = validate_rows(rows)
      validated = validate_candidate(info, candidate)
      mismatch = concrete_mismatch(rows, info, validated)
      return failure("refuted", mismatch) if mismatch

      fresh = find_fresh(rows, info, validated)
      return failure("unknown", "no_fresh_witness") if fresh.nil?

      candidate_output = evaluate_ast(validated[:body], fresh, info)
      altered = info[:output_type] == "Bool" ? !candidate_output : candidate_output + 1
      witness = {
        "input" => fresh.dup,
        "fresh" => fresh.dup,
        "candidate_output" => candidate_output,
        "alternative_output" => altered,
        "altered" => altered
      }
      source = lean_source(rows, info, validated, fresh, candidate_output, altered)
      stdout, _stderr, status, timed_out = Gen05.run_lean(source)
      if timed_out
        return failure("unknown", "lean_timeout", source: source)
      end
      if status.nil?
        return failure("unknown", "lean_unavailable", source: source)
      end

      names = audit_theorems(rows)
      reports = names.to_h { |name| [name, Gen05.parse_axioms(stdout.to_s, name)] }
      axioms = reports.values.compact.flatten.uniq.sort
      missing = reports.select { |_name, value| value.nil? }.keys
      forbidden = axioms - Gen05::ALLOWED_AXIOMS
      unless status.success?
        return failure("unknown", "lean_check_failed", source: source, axioms: axioms)
      end
      unless missing.empty?
        return failure("unknown", "axiom_audit_incomplete", source: source, axioms: axioms)
      end
      unless forbidden.empty?
        return failure("refuted", "unapproved_axiom", source: source, axioms: axioms, witness: witness)
      end
      unless ascription_present?(stdout.to_s, info)
        return failure("unknown", "ascription_mismatch", source: source, axioms: axioms)
      end

      {
        "status" => "proved",
        "lean_source" => source,
        "axioms" => axioms,
        "witness" => witness,
        "reason" => nil
      }
    rescue ArgumentError, KeyError, TypeError, ZeroDivisionError => error
      failure("refuted", error_reason(error))
    rescue SystemCallError
      failure("unknown", "lean_unavailable")
    end

    def failure(status, reason, source: "", axioms: [], witness: nil)
      {
        "status" => status,
        "lean_source" => source.to_s,
        "axioms" => axioms,
        "witness" => witness,
        "reason" => reason
      }
    end

    def error_reason(error)
      reason = error.respond_to?(:reason) ? error.reason : nil
      text = reason.nil? ? error.message.to_s : reason.to_s
      text.empty? ? "invalid_input" : text
    end

    def literal_type(value)
      return "Int" if value.is_a?(Integer)
      return "Bool" if value == true || value == false

      nil
    end

    def validate_rows(rows)
      raise ArgumentError, "invalid_rows: expected nonempty array" unless rows.is_a?(Array) && !rows.empty?

      minimum_arity = rows.any? { |r| Hash === r && r.key?("relation") } ? 1 : 2
      ids = {}
      target = nil
      signature = nil
      output_type = nil
      rows.each do |row|
        unless row.is_a?(Hash) && row.keys.all? { |key| key.is_a?(String) }
          raise ArgumentError, "invalid_rows: row must be string-keyed object"
        end
        id = row["id"]
        unless id.is_a?(String) && !id.empty? && !ids.key?(id)
          raise ArgumentError, "invalid_rows: id must be unique nonempty string"
        end
        ids[id] = true
        target ||= row["target"]
        unless row["target"].is_a?(String) && !row["target"].empty? && row["target"] == target
          raise ArgumentError, "invalid_rows: mixed or missing target"
        end
        input = row["input"]
        unless input.is_a?(Array) && input.length >= minimum_arity
          raise ArgumentError, "invalid_rows: expected at least #{minimum_arity} argument(s)"
        end
        GenConstraint.validate!(row)
        types = input.map do |value|
          literal_type(value) || raise(ArgumentError, "invalid_rows: nonliteral input")
        end
        signature ||= types
        raise ArgumentError, "invalid_rows: mixed typed signature" unless types == signature

        expected_type = GenConstraint.output_type(row)
        output_type ||= expected_type
        raise ArgumentError, "invalid_rows: mixed output type" unless expected_type == output_type
        unless row["positive"] == true || row["positive"] == false
          raise ArgumentError, "invalid_rows: positive must be boolean"
        end
      end
      { target: target, signature: signature, output_type: output_type }
    end

    def variable_name(info, index)
      info[:signature].length == 1 ? "x" : "x#{index}"
    end

    def validate_candidate(info, candidate)
      unless candidate.is_a?(Hash) && candidate.keys.all? { |key| key.is_a?(String) } &&
             candidate.key?("pre") && candidate.key?("body")
        raise ArgumentError, "invalid_candidate: expected string-keyed pre/body object"
      end
      variables = info[:signature].each_with_index.to_h { |type, index| [variable_name(info, index), type] }
      pre, pre_type = Gen03.decode_ast!(candidate["pre"], variables, pre: true)
      raise ArgumentError, "invalid_candidate: pre must have type Bool" unless pre_type == "Bool"

      body, body_type = Gen03.decode_ast!(candidate["body"], variables, pre: false)
      unless body_type == info[:output_type]
        raise ArgumentError, "invalid_candidate: body output type mismatch"
      end
      { pre: pre, body: body }
    end

    def environment(info, values)
      info[:signature].each_with_index.to_h { |_type, index| [variable_name(info, index), values[index]] }
    end

    def evaluate_ast(node, values, info)
      Gen04.eval_node(node, environment(info, values))
    end

    def concrete_mismatch(rows, info, validated)
      rows.each do |row|
        env = environment(info, row.fetch("input"))
        return "target_input_outside_precondition" unless Gen04.eval_node(validated[:pre], env) == true

        actual = Gen04.eval_node(validated[:body], env)
        holds = GenConstraint.holds?(row, actual)
        return "expectation_mismatch" unless holds
      end
      nil
    end

    def find_fresh(rows, info, validated)
      observed = rows.to_h { |row| [row.fetch("input").dup, true] }
      dimensions = info[:signature].each_with_index.map do |type, index|
        dimension_values(type, rows.map { |row| row["input"][index] },
                         [validated[:pre], validated[:body]])
      end
      attempts = 0
      found = nil
      search = lambda do |prefix|
        return if found || attempts >= MAX_FRESH_ATTEMPTS

        if prefix.length == dimensions.length
          attempts += 1
          tuple = prefix.dup
          return if observed.key?(tuple)

          env = environment(info, tuple)
          found = tuple if Gen04.eval_node(validated[:pre], env) == true
          return
        end
        dimensions[prefix.length].each do |value|
          search.call(prefix + [value])
          break if found || attempts >= MAX_FRESH_ATTEMPTS
        end
      end
      search.call([])
      found
    end

    def dimension_values(type, observed, asts)
      return [true, false] if type == "Bool"

      values = []
      add = ->(value) { values << value unless values.include?(value) }
      [0, 1, -1].each(&add)
      asts.each do |ast|
        int_constants(ast).each { |value| [value, value - 1, value + 1].each(&add) }
      end
      observed.uniq.sort.each do |value|
        [value - 1, value + 1].each(&add)
      end
      values.first(24)
    end

    def int_constants(node)
      return [] unless node.is_a?(Hash)

      result = []
      result << node["value"] if node["op"] == "const" && node["value"].is_a?(Integer)
      Array(node["args"]).each { |child| result.concat(int_constants(child)) }
      result
    end

    def lean_literal(value)
      return "true" if value == true
      return "false" if value == false
      return "(#{value} : Int)" if value.is_a?(Integer)

      raise ArgumentError, "invalid_literal"
    end

    def tuple_literal(values)
      terms = values.map { |value| lean_literal(value) }
      term = terms.last
      (terms.length - 2).downto(0) { |index| term = "(#{terms[index]}, #{term})" }
      term
    end

    def product_type(types)
      return types.first if types.length == 1
      return "#{types[0]} × #{types[1]}" if types.length == 2

      "#{types[0]} × (#{product_type(types[1..])})"
    end

    def projections(count, parameter)
      return [parameter] if count == 1
      (0...count).map do |index|
        if index.zero?
          "#{parameter}.1"
        elsif index == count - 1
          parameter + (".2" * (count - 1))
        else
          parameter + (".2" * index) + ".1"
        end
      end
    end

    def lean_expression(node, env)
      op = node.fetch("op")
      args = Array(node.fetch("args", []))
      case op
      when "var" then env.fetch(node.fetch("name"))
      when "const" then lean_literal(node.fetch("value"))
      when "not" then "(!(#{lean_expression(args.fetch(0), env)}))"
      when "and", "or"
        symbol = op == "and" ? "&&" : "||"
        "(#{lean_expression(args.fetch(0), env)} #{symbol} #{lean_expression(args.fetch(1), env)})"
      when "add", "sub", "mul"
        symbol = { "add" => "+", "sub" => "-", "mul" => "*" }.fetch(op)
        "(#{lean_expression(args.fetch(0), env)} #{symbol} #{lean_expression(args.fetch(1), env)})"
      when "div"
        denominator = node.fetch("args").last
        unless denominator.is_a?(Hash) && denominator["op"] == "const" &&
               denominator["value"].is_a?(Integer) && !denominator["value"].zero?
          raise ArgumentError, "invalid_division_denominator"
        end
        "(Int.fdiv #{lean_expression(args.fetch(0), env)} #{lean_expression(args.fetch(1), env)})"
      when "eq" then "(decide (#{lean_expression(args.fetch(0), env)} = #{lean_expression(args.fetch(1), env)}))"
      when "lt" then "(decide (#{lean_expression(args.fetch(0), env)} < #{lean_expression(args.fetch(1), env)}))"
      when "le" then "(decide (#{lean_expression(args.fetch(0), env)} ≤ #{lean_expression(args.fetch(1), env)}))"
      else raise ArgumentError, "unsupported operation"
      end
    end

    def audit_theorems(rows)
      CORE_THEOREMS + rows.each_index.map { |index| "applicable_#{index}" }
    end

    def lean_source(rows, info, validated, fresh, candidate_output, altered)
      types = info[:signature]
      tuple_type = product_type(types)
      out_type = info[:output_type]
      fn_type = "#{tuple_type} → #{out_type}"
      env = projections(types.length, "p").each_with_index.to_h { |name, index| [variable_name(info, index), name] }
      pre_expr = lean_expression(validated.fetch(:pre), env)
      body_expr = lean_expression(validated.fetch(:body), env)
      tuple_lits = rows.map { |row| tuple_literal(row.fetch("input")) }

      lines = []
      lines << "-- GEN-05.W1 generic RSpec tuple generalization"
      lines << "def Pre (p : #{tuple_type}) : Prop := (#{pre_expr}) = true"
      lines << "def rule (p : #{tuple_type}) : #{out_type} := #{body_expr}"
      lines << "def Candidate (f : #{fn_type}) : Prop := ∀ p : #{tuple_type}, Pre p → f p = rule p"
      rows.each_with_index do |row, index|
        prop = GenConstraint.render(row, "f #{tuple_lits[index]}", lean: true) { |v| lean_literal(v) }
        lines << "def T_#{index} (f : #{fn_type}) : Prop := #{prop}"
      end
      conjunction = rows.each_index.map { |index| "T_#{index} f" }.join(" ∧ ")
      lines << "def OriginalRSpec (f : #{fn_type}) : Prop := #{conjunction}"
      rows.each_index do |index|
        lines << "theorem applicable_#{index} : Pre #{tuple_lits[index]} := by"
        lines << "  unfold Pre; decide"
      end
      pre_conjunction = rows.each_index.map { |index| "Pre #{tuple_lits[index]}" }.join(" ∧ ")
      if rows.length == 1
        lines << "theorem applicable : #{pre_conjunction} := applicable_0"
      else
        proofs = rows.each_index.map { |index| "applicable_#{index}" }.join(", ")
        lines << "theorem applicable : #{pre_conjunction} := ⟨#{proofs}⟩"
      end
      lines << "theorem applicability : #{pre_conjunction} := applicable"
      lines << "theorem generalization_sound : ∀ f : #{fn_type}, Candidate f → OriginalRSpec f := by"
      lines << "  intro f hf"
      lines << "  unfold OriginalRSpec"
      if rows.length == 1
        lines << "  unfold T_0"
        lines << "  have h : f #{tuple_lits[0]} = rule #{tuple_lits[0]} := hf #{tuple_lits[0]} applicable_0"
        lines << "  rw [h]"
        lines << "  unfold rule"
        lines << "  decide"
      else
        lines << "  refine ⟨#{rows.each_index.map { '?_' }.join(', ')}⟩"
        rows.each_index do |index|
          lines << "  · unfold T_#{index}"
          lines << "    have h : f #{tuple_lits[index]} = rule #{tuple_lits[index]} := " \
                   "hf #{tuple_lits[index]} applicable_#{index}"
          lines << "    rw [h]"
          lines << "    unfold rule"
          lines << "    decide"
        end
      end
      lines << "theorem candidate_exists : ∃ f : #{fn_type}, Candidate f := ⟨rule, fun _ _ => rfl⟩"
      lines << "theorem existence : ∃ f : #{fn_type}, Candidate f ∧ OriginalRSpec f := " \
               "⟨rule, fun _ _ => rfl, generalization_sound rule (fun _ _ => rfl)⟩"

      fresh_lit = tuple_literal(fresh)
      typed_candidate = lean_literal(candidate_output)
      typed_altered = lean_literal(altered)
      observed_lits = tuple_lits.join(", ")
      lines << "theorem fresh_pre : Pre #{fresh_lit} := by"
      lines << "  unfold Pre; decide"
      lines << "theorem fresh_not_observed : (#{fresh_lit}) ∉ " \
               "([#{observed_lits}] : List (#{tuple_type})) := by decide"
      lines << "theorem pre_satisfiable : ∃ p : #{tuple_type}, Pre p := ⟨#{fresh_lit}, fresh_pre⟩"
      lines << "def strict_witness : #{fn_type} := " \
               "fun p => if p = #{fresh_lit} then #{typed_altered} else rule p"
      lines << "theorem strict_witness_not_candidate : ¬ Candidate strict_witness := by"
      lines << "  intro h"
      lines << "  have hfresh : strict_witness #{fresh_lit} = rule #{fresh_lit} := " \
               "h #{fresh_lit} fresh_pre"
      lines << "  have hcalc : rule #{fresh_lit} = #{typed_candidate} := by unfold rule; decide"
      lines << "  have hdiff : #{typed_altered} ≠ #{typed_candidate} := by decide"
      lines << "  have hleft : strict_witness #{fresh_lit} = #{typed_altered} := by"
      lines << "    unfold strict_witness; simp"
      lines << "  rw [hleft, hcalc] at hfresh"
      lines << "  exact hdiff hfresh"
      lines << "theorem strict_witness_original : OriginalRSpec strict_witness := by"
      lines << "  unfold OriginalRSpec"
      if rows.length == 1
        lines << "  unfold T_0"
        lines.concat(strict_witness_row_proof(tuple_lits[0], fresh_lit, "  "))
        lines << "  rw [hsw]"
        lines << "  unfold rule; decide"
      else
        lines << "  refine ⟨#{rows.each_index.map { '?_' }.join(', ')}⟩"
        rows.each_index do |index|
          lines << "  · unfold T_#{index}"
          lines.concat(strict_witness_row_proof(tuple_lits[index], fresh_lit, "    "))
          lines << "    rw [hsw]"
          lines << "    unfold rule; decide"
        end
      end
      lines << "theorem strict_separation : ∃ g : #{fn_type}, OriginalRSpec g ∧ ¬ Candidate g := " \
               "⟨strict_witness, strict_witness_original, strict_witness_not_candidate⟩"
      lines << "example : ∃ f : #{fn_type}, Candidate f ∧ OriginalRSpec f := existence"
      lines << "example : ∃ g : #{fn_type}, OriginalRSpec g ∧ ¬ Candidate g := strict_separation"
      lines << "#check (applicable : #{pre_conjunction})"
      lines << "#check (applicability : #{pre_conjunction})"
      lines << "#check (generalization_sound : ∀ f : #{fn_type}, Candidate f → OriginalRSpec f)"
      lines << "#check (candidate_exists : ∃ f : #{fn_type}, Candidate f)"
      lines << "#check (existence : ∃ f : #{fn_type}, Candidate f ∧ OriginalRSpec f)"
      lines << "#check (strict_separation : ∃ g : #{fn_type}, OriginalRSpec g ∧ ¬ Candidate g)"
      audit_theorems(rows).each { |name| lines << "#print axioms #{name}" }
      "#{lines.join("\n")}\n"
    end

    def strict_witness_row_proof(tuple_lit, fresh_lit, indent)
      [
        "#{indent}have hsw : strict_witness #{tuple_lit} = rule #{tuple_lit} := by",
        "#{indent}  unfold strict_witness",
        "#{indent}  have hne : #{tuple_lit} ≠ #{fresh_lit} := by decide",
        "#{indent}  simp [hne]"
      ]
    end

    def ascription_present?(stdout, info)
      normalized = stdout.delete("()")
      tuple_type = product_type(info[:signature]).delete("()")
      normalized.include?("generalization_sound") && normalized.include?("OriginalRSpec") &&
        normalized.include?("existence") && normalized.include?("strict_separation") &&
        normalized.include?("Candidate") && normalized.include?(tuple_type) &&
        normalized.include?(info[:output_type])
    end
  end
end
