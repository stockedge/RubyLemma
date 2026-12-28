# frozen_string_literal: true

require_relative 'gen_affine_witness'

module RailsFormal
  module GenQuadraticWitness
    module_function

    def polynomial(node, base, axis)
      return nil unless base.is_a?(Array) && base.all? { |value| value.is_a?(Integer) }
      return nil unless axis.is_a?(Integer) && axis >= 0 && axis < base.length

      case node
      when Array
        return nil if node.empty?

        case node[0]
        when "lit"
          return nil unless node.length == 2 && node[1].is_a?(Integer) && node[1].bit_length <= 256
          [node[1], 0, 0]
        when "var"
          return nil unless node.length == 1
          axis.zero? ? [0, 1, 0] : [base[0], 0, 0]
        when "bound"
          return nil unless node.length == 2 && node[1].is_a?(Integer) &&
                            node[1] >= 1 && node[1] < base.length
          index = node[1]
          index == axis ? [0, 1, 0] : [base[index], 0, 0]
        when "neg"
          return nil unless node.length == 2
          value = polynomial(node[1], base, axis)
          value&.map { |coefficient| -coefficient }
        when "add", "sub", "mul"
          return nil unless node.length == 3
          left = polynomial(node[1], base, axis)
          right = polynomial(node[2], base, axis)
          return nil unless left && right

          if node[0] == "add"
            left.zip(right).map { |a, b| a + b }
          elsif node[0] == "sub"
            left.zip(right).map { |a, b| a - b }
          else
            return nil if left[2] != 0 && right[2] != 0
            coefficients = Array.new(3, 0)
            left.each_with_index do |a, i|
              right.each_with_index do |b, j|
                degree = i + j
                return nil if degree > 2 && a != 0 && b != 0
                coefficients[degree] += a * b if degree <= 2
              end
            end
            coefficients
          end
        else
          nil
        end
      else
        nil
      end
    end

    def near_roots(c, b, a)
      return [] if a.zero? && b.zero?
      centers = if a.zero?
                  [(-c).div(b)]
                else
                  d = b*b - 4*a*c
                  root = Integer.sqrt([d, 0].max)
                  [-root, root, 0].map { |r| (r-b).div(2*a) }
                end
      centers.flat_map { |q| [q, q+1, q-1, q+2] }.uniq
    end

    def candidates(arity, trees, seeds)
      expressions = GenAffineWitness.comparisons(*trees).reject { |expr| GenAffineWitness.affine(expr, arity) }
      return [] if expressions.empty?
      bases = ([Array.new(arity, 0), Array.new(arity, 1)] | seeds).first(12)
      rows = {}
      attempts = 0
      bases.each do |base|
        expressions.each do |expr|
          arity.times do |axis|
            attempts += 1
            return rows.keys if attempts > 512
            coefficients = polynomial(expr, base, axis)
            next unless coefficients && coefficients.all? { |n| n.bit_length <= 512 }
            near_roots(*coefficients).each do |value|
              next if value.bit_length > 256
              rows[base.dup.tap { |row| row[axis] = value }] = true
              return rows.keys if rows.size == 128
            end
          end
        end
      end
      rows.keys
    end
  end
end
