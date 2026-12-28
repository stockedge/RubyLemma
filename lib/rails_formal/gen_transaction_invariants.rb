module RailsFormal
  module GenTransactionInvariants
    module_function

    MAX_FIELDS = 12
    MAX_BIT_LENGTH = 8192
    MAX_OUTPUT_COEFFICIENT_BITS = 1024

    def basis(trees)
      unsupported = -> { throw :unsupported }

      unless trees.is_a?(Hash) && trees.length <= MAX_FIELDS &&
             trees.keys.all? { |name| name.is_a?(String) }
        unsupported.call
      end

      field_names = trees.keys
      active = []
      deltas = []

      field_names.each_with_index do |field_name, index|
        polynomial = GenTransactionPolynomial.normalize(trees.fetch(field_name))
        delta = polynomial.dup
        delta.default = nil

        input_monomial = [index].freeze
        coefficient = delta.fetch(input_monomial, 0) - 1
        if coefficient.zero?
          delta.delete(input_monomial)
        else
          delta[input_monomial] = coefficient
        end

        delta.delete_if { |_monomial, value| value.zero? }
        next if delta.empty?

        active << index
        deltas << delta
      end

      return [] if active.empty?

      monomials = deltas.flat_map(&:keys).uniq
      matrix = monomials.map do |monomial|
        deltas.map { |delta| delta.fetch(monomial, 0).to_r }
      end

      check = lambda do |value|
        unsupported.call if value.numerator.bit_length > MAX_BIT_LENGTH || value.denominator.bit_length > MAX_BIT_LENGTH
        value
      end
      matrix.each do |row|
        row.each do |value|
          unsupported.call if value.numerator.bit_length > MAX_BIT_LENGTH ||
                              value.denominator.bit_length > MAX_BIT_LENGTH
        end
      end

      row_count = matrix.length
      column_count = active.length
      pivot_columns = []
      pivot_row = 0

      column_count.times do |column|
        candidate = (pivot_row...row_count).find { |row| !matrix[row][column].zero? }
        next unless candidate

        matrix[pivot_row], matrix[candidate] = matrix[candidate], matrix[pivot_row]
        pivot = matrix[pivot_row][column]
        matrix[pivot_row].map! { |value| check.call(value / pivot) }

        row_count.times do |row|
          next if row == pivot_row

          factor = matrix[row][column]
          next if factor.zero?

          column_count.times do |entry|
            matrix[row][entry] = check.call(matrix[row][entry] - factor * matrix[pivot_row][entry])
          end
        end

        pivot_columns << column
        pivot_row += 1
        break if pivot_row == row_count
      end

      free_columns = (0...column_count).to_a - pivot_columns
      free_columns.map do |free_column|
        vector = Array.new(column_count, 0.to_r)
        vector[free_column] = 1.to_r

        pivot_columns.each_with_index do |pivot_column, row|
          vector[pivot_column] = -matrix[row][free_column]
        end

        denominator_lcm = vector.reduce(1) do |lcm, value|
          lcm.lcm(value.denominator)
        end
        integers = vector.map { |value| value.numerator * (denominator_lcm / value.denominator) }
        divisor = integers.reduce(0) { |gcd, value| gcd.gcd(value.abs) }
        integers.map! { |value| value / divisor } unless divisor.zero?

        first_nonzero = integers.find { |value| !value.zero? }
        integers.map!(&:-@) if first_nonzero && first_nonzero.negative?

        unsupported.call if integers.any? { |value| value.abs.bit_length > MAX_OUTPUT_COEFFICIENT_BITS }

        expanded = Array.new(field_names.length, 0)
        active.each_with_index do |field_index, active_index|
          expanded[field_index] = integers[active_index]
        end
        expanded
      end
    end
  end
end
