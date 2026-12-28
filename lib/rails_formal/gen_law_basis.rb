# frozen_string_literal: true

module RailsFormal
  module GenLawBasis
    module_function

    def check(dir, joint)
      return { "status" => "unknown" } unless joint["status"] == "proved"

      vectors = joint.fetch("candidates").map do |candidate|
        candidate.fetch("weights") + [candidate.fetch("change")]
      end
      d = decompose(vectors)
      source = certificate(vectors, d) + "\n" + independence(vectors, d.fetch("basis_indices"))
      result = GenAudit.verify(dir, "law_basis.lean", source)
      result["status"] == "proved" ? result.merge(d) : result
    end

    def decompose(vectors)
      basis_indices = []
      pivot_rows = []
      pivot_representations = []
      relations = []

      vectors.each_with_index do |vector, index|
        residual = vector.map { |value| Rational(value) }
        representation = Array.new(vectors.length, Rational(0))
        representation[index] = Rational(1)

        pivot_rows.each_with_index do |pivot_row, pivot_index|
          column = pivot_row.index(&:nonzero?)
          factor = residual[column]
          next if factor.zero?

          residual = residual.each_index.map do |position|
            residual[position] - factor * pivot_row[position]
          end
          representation = representation.each_index.map do |position|
            representation[position] - factor * pivot_representations[pivot_index][position]
          end
        end

        pivot_column = residual.index(&:nonzero?)

        if pivot_column
          pivot = residual[pivot_column]
          residual = residual.map { |value| value / pivot }
          representation = representation.map { |value| value / pivot }

          insert_at = pivot_rows.index do |row|
            row.index(&:nonzero?) > pivot_column
          end || pivot_rows.length

          pivot_rows.insert(insert_at, residual)
          pivot_representations.insert(insert_at, representation)
          basis_indices << index
        else
          denominators = representation.map(&:denominator)
          common_denominator = denominators.reduce(1, :lcm)
          coefficients = representation.map do |value|
            (value * common_denominator).to_i
          end

          divisor = coefficients.reduce(0) { |gcd, value| gcd.gcd(value) }
          coefficients.map! { |value| value / divisor }
          coefficients.map!(&:-@) if coefficients[index].negative?

          relations << { 'index' => index, 'coefficients' => coefficients }
        end
      end

      { 'basis_indices' => basis_indices, 'relations' => relations }
    end

    def certificate(vectors, decomposition)
      rows = decomposition.fetch("relations")
      theorem_lines = rows.map do |row|
        coefficients = row.fetch("coefficients")
        dependent_index = row.fetch("index")
        dependent_coefficient = coefficients.fetch(dependent_index)
        raise ArgumentError, "dependent coefficient must be positive" unless dependent_coefficient.positive?
        raise ArgumentError, "coefficient count must match vectors" unless coefficients.length == vectors.length
        coordinate_count = vectors.first&.length || 0
        raise ArgumentError, "vectors must have equal coordinate counts" unless vectors.all? { |vector| vector.length == coordinate_count }

        equations = coordinate_count.times.map do |coordinate_index|
          terms = coefficients.zip(vectors).map do |coefficient, vector|
            coefficient_literal = "(#{coefficient} : Int)"
            coordinate = vector.fetch(coordinate_index)
            coordinate_literal = "(#{coordinate} : Int)"
            "#{coefficient_literal} * #{coordinate_literal}"
          end
          "(#{terms.join(' + ')} = (0 : Int))"
        end
        propositions = ["(#{dependent_coefficient} > (0 : Int))"] + equations
        "theorem relation#{dependent_index} : #{propositions.join(' ∧ ')} := by decide"
      end

      "import Std\n\n#{theorem_lines.join("\n")}\n"
    end

    def independence(vectors, indices)
      raise ArgumentError, 'indices must be nonempty' if indices.empty?

      selected = indices.map { |index| vectors.fetch(index) }
      row_count = selected.first.length
      raise ArgumentError, 'selected vectors must have equal lengths' unless selected.all? { |vector| vector.length == row_count }

      coefficients = selected.each_index.map { |index| "c#{index}" }
      hypotheses = row_count.times.map do |row|
        terms = selected.each_with_index.map do |vector, index|
          "#{coefficients[index]} * (#{vector.fetch(row)})"
        end
        "h#{row} : #{terms.join(' + ')} = 0"
      end

      conclusion = coefficients.map { |coefficient| "#{coefficient} = 0" }.join(' ∧ ')
      theorem_args = coefficients.join(' ')
      hypothesis_args = hypotheses.map { |hypothesis| "(#{hypothesis})" }.join(' ')

      "theorem basisIndependent (#{theorem_args} : Int) #{hypothesis_args} : #{conclusion} := by grind\n"
    end
  end
end
