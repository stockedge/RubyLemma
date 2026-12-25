# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module IntegerPolynomial
    DOMAINS = %w[affine polynomial cubic].freeze
    module_function

    def terms(arity, domain)
      raise ArgumentError, "unsupported integer polynomial domain: #{domain.inspect}" unless DOMAINS.include?(domain)
      raise ArgumentError, "arity must be a positive Integer" unless arity.is_a?(Integer) && arity.positive?

      indices = (0...arity).to_a
      max_degree = { "affine" => 1, "polynomial" => 2, "cubic" => 3 }.fetch(domain)
      terms = [[]]
      (1..max_degree).each do |degree|
        terms.concat(indices.repeated_combination(degree).to_a)
      end
      terms
    end

    def features(terms, input)
      terms.map do |term|
        term.tally.reduce(1) do |value, (index, multiplicity)|
          x = input.fetch(index)
          numerator = (0...multiplicity).reduce(1) { |product, offset| product * (x - offset) }
          denominator = (1..multiplicity).reduce(1, :*)
          value * numerator.div(denominator)
        end
      end
    end

    def dot(a, b)
      a.each_index.sum { |i| a[i] * b.fetch(i) }
    end

    def add_multiple(a, b, factor)
      a.each_index.map { |i| a[i] + factor * b.fetch(i) }
    end

    # The current solutions are origin plus arbitrary integer multiples of the basis.
    # Euclidean column operations preserve that lattice and isolate one constraint.
    def solve(terms, rows)
      size = terms.size
      origin = Array.new(size, 0)
      basis = Array.new(size) { |i| Array.new(size, 0).tap { |v| v[i] = 1 } }
      rows.each do |row|
        values = features(terms, row.fetch("input"))
        residual = row.fetch("output") - dot(values, origin)
        projections = basis.map { |v| dot(values, v) }
        if projections.all?(&:zero?)
          return nil unless residual.zero?
          next
        end

        (1...basis.size).each do |i|
          until projections[i].zero?
            q, remainder = projections[0].divmod(projections[i])
            projections[0], projections[i] = projections[i], remainder
            basis[0], basis[i] = basis[i], add_multiple(basis[0], basis[i], -q)
          end
        end
        multiplier, remainder = residual.divmod(projections.first)
        return nil unless remainder.zero?

        origin = add_multiple(origin, basis.shift, multiplier)
      end
      [origin, basis]
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "target" => target, "domain" => domain, "candidates" => [],
                 "training_examples_checked" => [], "normative_approved" => false }
      return result.merge("status" => "unsupported_domain") unless DOMAINS.include?(domain)
      return result.merge("status" => "unsupported_input") unless rows.is_a?(Array)
      return result.merge("status" => "missing_example") if rows.empty?

      return result.merge("status" => "unsupported_input") unless rows.all? { |row| row.is_a?(Hash) }

      arity = Array(rows.first["input"]).size
      valid = rows.all? do |row|
        row["input"].is_a?(Array) && row["input"].size == arity && row["input"].all?(Integer) &&
          row["output"].is_a?(Integer) && row["polarity"] == "to"
      end
      return result.merge("status" => "unsupported_input") unless valid && arity.positive?

      evidence_valid = rows.all? do |row|
        row["evidence_id"].is_a?(String) && !row["evidence_id"].strip.empty?
      end
      return result.merge("status" => "unsupported_evidence") unless evidence_valid

      result["training_examples_checked"] = rows
      conflict = rows.group_by { |r| r["input"] }.values.find { |group| group.map { |r| r["output"] }.uniq.size > 1 }
      return result.merge("status" => "contradictory_expectations", "contradiction_subset" => conflict) if conflict

      columns = terms(arity, domain)
      solution = solve(columns, rows)
      return result.merge("status" => "no_candidates_found") unless solution

      origin, basis = solution
      evidence = rows.map { |row| row.fetch("evidence_id") }.uniq
      vectors = [origin] + basis.map { |direction| add_multiple(origin, direction, 1) }
      candidates = vectors.map do |vector|
        id = Digest::SHA256.hexdigest(JSON.generate([target, columns, vector]))
        { "candidate_id" => id, "coefficients" => vector, "normative_approved" => false,
          "postcondition_expr" => expression(columns, vector), "evidence_ids" => evidence }
      end
      result.merge("status" => "candidates_generated", "arity" => arity, "terms" => columns,
                   "free_parameters" => basis.size, "directions" => basis, "candidates" => candidates,
                   "surviving_candidate_ids" => candidates.map { |c| c["candidate_id"] },
                   "parameterization" => {
                     "kind" => "integer_affine_lattice",
                     "origin_coefficients" => origin,
                     "basis_directions" => basis,
                     "parameter_names" => basis.each_index.map { |index| "p#{index + 1}" },
                     "parameter_domain" => "all_integers",
                     "completeness_proof_status" => "not_proved"
                   },
                   "ambiguity" => ambiguity_summary(candidates, columns, rows))
    end

    def parameterized_coefficients(artifact, parameter_values)
      raise ArgumentError, "artifact must contain a generated polynomial family" unless artifact.is_a?(Hash) && artifact["status"] == "candidates_generated"

      validate_parameterization!(artifact)
      parameterization = artifact.fetch("parameterization")
      origin = parameterization.fetch("origin_coefficients")
      directions = parameterization.fetch("basis_directions")
      terms = artifact.fetch("terms")
      unless origin.is_a?(Array) && origin.all?(Integer) && directions.is_a?(Array) &&
             directions.all? { |direction| direction.is_a?(Array) && direction.length == origin.length && direction.all?(Integer) } &&
             terms.is_a?(Array) && terms.length == origin.length
        raise ArgumentError, "malformed integer affine-lattice parameterization"
      end
      unless parameter_values.is_a?(Array) && parameter_values.length == directions.length && parameter_values.all?(Integer)
        raise ArgumentError, "parameter_values must provide one Integer for every free parameter"
      end

      coefficients = directions.each_with_index.reduce(origin.dup) do |current, (direction, index)|
        add_multiple(current, direction, parameter_values.fetch(index))
      end
      rows = artifact.fetch("training_examples_checked")
      valid_rows = rows.is_a?(Array) && rows.all? do |row|
        row.is_a?(Hash) && applicable?(artifact, row["input"]) && row["output"].is_a?(Integer) &&
          dot(features(terms, row["input"]), coefficients) == row["output"]
      end
      raise ArgumentError, "parameterized coefficients violate recorded training examples" unless valid_rows

      coefficients
    end

    # Keep the runtime affine-lattice metadata, basis sample candidates, and
    # generated Lean family definition bound to the same coefficient vectors.
    def validate_parameterization!(artifact)
      parameterization = artifact.fetch("parameterization")
      origin = parameterization.fetch("origin_coefficients")
      directions = parameterization.fetch("basis_directions")
      terms = artifact.fetch("terms")
      unless origin.is_a?(Array) && origin.all?(Integer) && directions.is_a?(Array) &&
             directions.all? { |direction| direction.is_a?(Array) && direction.length == origin.length && direction.all?(Integer) } &&
             terms.is_a?(Array) && terms.length == origin.length
        raise ArgumentError, "malformed integer affine-lattice parameterization"
      end
      expected_names = directions.each_index.map { |index| "p#{index + 1}" }
      unless parameterization["kind"] == "integer_affine_lattice" &&
             parameterization["parameter_domain"] == "all_integers" &&
             parameterization["parameter_names"] == expected_names &&
             artifact["directions"] == directions && artifact["free_parameters"] == directions.length
        raise ArgumentError, "parameterization metadata disagrees with the declared family"
      end

      expected_candidates = [origin] + directions.map { |direction| add_multiple(origin, direction, 1) }
      actual_candidates = Array(artifact["candidates"]).map { |candidate| candidate["coefficients"] }
      unless actual_candidates == expected_candidates
        raise ArgumentError, "candidate vectors disagree with parameterized family metadata"
      end

      true
    rescue KeyError, NoMethodError, TypeError => error
      raise ArgumentError, "malformed integer affine-lattice parameterization: #{error.class}"
    end

    def evaluate_parameterized(artifact, input, parameter_values)
      raise ArgumentError, "input must be a typed integer vector" unless applicable?(artifact, input)

      coefficients = parameterized_coefficients(artifact, parameter_values)
      row_features = features(artifact.fetch("terms"), input)
      coefficient_value = dot(row_features, coefficients)
      parameterization = artifact.fetch("parameterization")
      origin_value = dot(row_features, parameterization.fetch("origin_coefficients"))
      direction_value = parameterization.fetch("basis_directions").each_with_index.sum do |direction, index|
        parameter_values.fetch(index) * dot(row_features, direction)
      end
      affine_value = origin_value + direction_value
      unless coefficient_value == affine_value
        raise ArgumentError, "coefficient evaluation disagrees with affine-family evaluation"
      end

      coefficient_value
    end

    # Finite neighborhood search supplies a concrete counterexample when one
    # is found. Failure to find one remains unknown; it never proves equality.
    def ambiguity_summary(candidates, columns, rows)
      candidates = Array(candidates)
      return { "status" => "no_candidates", "scope" => "integer_polynomial_neighborhood" } if candidates.empty?
      return { "status" => "single_candidate", "scope" => "integer_polynomial_neighborhood" } if candidates.length == 1

      arity = Array(rows.first && rows.first["input"]).length
      probes = Array(rows).filter_map { |row| row["input"] if row["input"].is_a?(Array) }.flat_map do |input|
        next [] unless input.length == arity && input.all?(Integer)

        points = [input, Array.new(arity, 0)]
        arity.times do |index|
          [-2, -1, 1, 2].each do |delta|
            point = input.dup
            point[index] += delta
            points << point
          end
        end
        points
      end.uniq
      witness = probes.find do |input|
        candidates.map { |candidate| dot(features(columns, input), candidate.fetch("coefficients")) }.uniq.length > 1
      end
      return { "status" => "unknown", "scope" => "integer_polynomial_neighborhood",
               "reason" => "no_disagreement_found_in_finite_neighborhood", "checked_inputs" => probes.length,
               "global_equivalence_proved" => false } unless witness

      { "status" => "ambiguous", "scope" => "integer_polynomial_neighborhood", "witness_input" => witness,
        "candidate_outputs" => candidates.to_h do |candidate|
          [candidate.fetch("candidate_id"), dot(features(columns, witness), candidate.fetch("coefficients"))]
        end }
    rescue StandardError => error
      { "status" => "unknown", "scope" => "integer_polynomial_neighborhood", "reason" => error.class.name,
        "global_equivalence_proved" => false }
    end

    def expression(columns, coefficients)
      parts = columns.zip(coefficients).filter_map do |term, coefficient|
        next if coefficient.zero?

        factors = term.tally.sort.map do |index, multiplicity|
          variable = "x#{index + 1}"
          if multiplicity == 1
            variable
          else
            numerator = (0...multiplicity).map do |offset|
              offset.zero? ? variable : "(#{variable} - #{offset})"
            end.join(" * ")
            "(#{numerator} / #{(1..multiplicity).reduce(1, :*)})"
          end
        end
        ([coefficient] + factors).join(" * ")
      end
      parts.empty? ? "0" : parts.join(" + ").gsub(" + -", " - ")
    end

    def lean_source(artifact)
      arity = artifact.fetch("arity")
      columns = terms(arity, artifact.fetch("domain"))
      validate_parameterization!(artifact) if artifact["status"] == "candidates_generated"
      variables = (1..arity).map { |i| "x#{i}" }.join(" ")
      source = []
      artifact.fetch("candidates").each_with_index do |candidate, i|
        vector = candidate.fetch("coefficients")
        raise ArgumentError, "invalid coefficients" unless vector.size == columns.size && vector.all?(Integer)

        body = expression(columns, vector)
        source << "def candidate_#{i} (#{variables} : Int) : Int := #{body}"
        artifact.fetch("training_examples_checked").each_with_index do |row, j|
          args = lean_args(row.fetch("input"), arity)
          value = row.fetch("output")
          raise ArgumentError, "invalid integer output" unless value.is_a?(Integer)

          name = "candidate_#{i}_row_#{j}"
          source << "theorem #{name} : candidate_#{i} #{args} = (#{value} : Int) := by decide"
          source << "#print axioms #{name}"
        end
      end
      if artifact["candidates"].size > 1
        pairwise = distinguish(artifact).fetch("pair_results")
        pairwise.each do |pair|
          left = artifact.fetch("candidates").index { |candidate| candidate.fetch("candidate_id") == pair.fetch("candidate_a_id") }
          right = artifact.fetch("candidates").index { |candidate| candidate.fetch("candidate_id") == pair.fetch("candidate_b_id") }
          args = lean_args(pair.fetch("distinguishing_input"), arity)
          theorem = "candidates_#{left}_#{right}_differ"
          source << "theorem #{theorem} : candidate_#{left} #{args} ≠ candidate_#{right} #{args} := by decide"
          source << "#print axioms #{theorem}"
        end
        first_pair = pairwise.first
        first_args = lean_args(first_pair.fetch("distinguishing_input"), arity)
        source << "theorem candidates_differ : candidate_0 #{first_args} ≠ candidate_1 #{first_args} := by decide"
        source << "#print axioms candidates_differ"
        parameterization = artifact.fetch("parameterization")
        origin = parameterization.fetch("origin_coefficients")
        directions = parameterization.fetch("basis_directions")
        parameter_names = parameterization.fetch("parameter_names")
        source << "def family_origin (#{variables} : Int) : Int := #{expression(columns, origin)}"
        directions.each_with_index do |direction, index|
          source << "def family_direction_#{index + 1} (#{variables} : Int) : Int := #{expression(columns, direction)}"
        end
        artifact["training_examples_checked"].each_with_index do |row, j|
          args = lean_args(row.fetch("input"), arity)
          source << "theorem family_origin_row_#{j} : family_origin #{args} = (#{row.fetch('output')} : Int) := by decide"
          source << "#print axioms family_origin_row_#{j}"
          directions.each_index do |index|
            theorem = "family_direction_#{index + 1}_row_#{j}"
            source << "theorem #{theorem} : family_direction_#{index + 1} #{args} = (0 : Int) := by decide"
            source << "#print axioms #{theorem}"
          end
        end
        family_terms = ["family_origin #{variables}"] + directions.each_index.map do |index|
          "#{parameter_names.fetch(index)} * family_direction_#{index + 1} #{variables}"
        end
        parameters = parameter_names.join(" ")
        source << "def family (#{variables} #{parameters} : Int) : Int := #{family_terms.join(' + ')}"
        artifact["training_examples_checked"].each_with_index do |row, j|
          args = lean_args(row.fetch("input"), arity)
          lemmas = ["family_origin_row_#{j}"] + directions.each_index.map { |index| "family_direction_#{index + 1}_row_#{j}" }
          source << "theorem family_row_#{j} (#{parameters} : Int) : family #{args} #{parameters} = (#{row.fetch('output')} : Int) := by"
          source << "  simp [family, #{lemmas.join(', ')}]"
          source << "#print axioms family_row_#{j}"
        end
      elsif artifact["candidates"].size == 1
        origin = artifact.dig("parameterization", "origin_coefficients")
        source << "def family_origin (#{variables} : Int) : Int := #{expression(columns, origin)}"
        source << "def family (#{variables} : Int) : Int := family_origin #{variables}"
        artifact["training_examples_checked"].each_with_index do |row, j|
          args = lean_args(row.fetch("input"), arity)
          source << "theorem family_origin_row_#{j} : family_origin #{args} = (#{row.fetch('output')} : Int) := by decide"
          source << "#print axioms family_origin_row_#{j}"
          source << "theorem family_row_#{j} : family #{args} = (#{row.fetch('output')} : Int) := by simpa [family] using family_origin_row_#{j}"
          source << "#print axioms family_row_#{j}"
        end
      end
      source.join("\n") + "\n"
    end

    def lean_args(input, arity)
      raise ArgumentError, "invalid integer input" unless input.size == arity && input.all?(Integer)

      input.map { |value| "(#{value})" }.join(" ")
    end

    def applicable?(artifact, value)
      value.is_a?(Array) && value.size == artifact["arity"] && value.all?(Integer)
    end

    def replay_inputs(artifact, random, trials)
      points = probes(artifact)
      generated = Array.new(trials) { Array.new(artifact["arity"]) { random.rand(-1000..1000) } }
      points + points.map { |point| point.map(&:-@) } + generated
    end

    def evaluators(artifact)
      return [] unless artifact && artifact["status"] == "candidates_generated"

      artifact.fetch("candidates").map do |candidate|
        vector = candidate.fetch("coefficients")
        { "id" => candidate.fetch("candidate_id"), "evidence_ids" => candidate.fetch("evidence_ids"),
          "eval" => ->(input) { dot(vector, features(artifact.fetch("terms"), input)) } }
      end
    end

    # The integer-valued Newton basis is triangular over these multiplicity
    # probes, so each coefficient has a unit diagonal witness.
    def probes(artifact)
      artifact.fetch("terms").map do |term|
        point = Array.new(artifact.fetch("arity"), 0)
        term.each { |i| point[i] += 1 }
        point
      end
    end

    def distinguish(artifact)
      candidates = evaluators(artifact)
      result = { "kind" => "rails_formal_distinguishing_input", "schema_version" => 1,
                 "surviving_candidate_ids" => candidates.map { |c| c["id"] } }
      return result.merge("status" => "no_candidates_to_distinguish") if candidates.size < 2

      probe_inputs = probes(artifact)
      pair_results = candidates.combination(2).map do |a, b|
        witness = probe_inputs.find { |input| a["eval"].call(input) != b["eval"].call(input) }
        raise ArgumentError, "candidate vectors are not distinct" unless witness

        { "status" => "distinguishing_input_found", "candidate_a_id" => a["id"],
          "candidate_b_id" => b["id"], "distinguishing_input" => witness,
          "output_a" => a["eval"].call(witness), "output_b" => b["eval"].call(witness) }
      end
      first = pair_results.first
      result.merge(first, "pair_results" => pair_results,
                   "pairwise_search" => { "status" => "all_candidate_pairs_distinguished_by_basis_probes",
                                           "candidate_count" => candidates.length,
                                           "candidate_pair_count" => pair_results.length,
                                           "probe_count" => probe_inputs.length,
                                           "basis_probe_set_complete_for_candidate_representation" => true })
    end
  end
end
