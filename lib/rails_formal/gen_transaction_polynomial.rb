module RailsFormal
  module GenTransactionPolynomial
    module_function

    MAX_DEGREE = 12
    MAX_TERMS = 128
    MAX_COEFFICIENT_BITS = 4096

    def normalize(tree)
      unsupported = -> { throw :unsupported }

      unless tree.is_a?(Array)
        unsupported.call
      end

      case tree[0]
      when "var"
        unless tree.length == 2 && tree[1].is_a?(Integer) && tree[1] >= 0
          unsupported.call
        end
        { [tree[1]].freeze => 1 }
      when "lit"
        unless tree.length == 2 && tree[1].is_a?(Integer)
          unsupported.call
        end
        tree[1].zero? ? {} : { [].freeze => tree[1] }
      when "+", "-", "*"
        unless tree.length == 3
          unsupported.call
        end

        left = normalize(tree[1])
        right = normalize(tree[2])

        case tree[0]
        when "+"
          combine(left, right, 1)
        when "-"
          combine(left, right, -1)
        when "*"
          multiply(left, right)
        end
      else
        unsupported.call
      end
    end

    def render(poly)
      unless poly.is_a?(Hash)
        throw :unsupported
      end

      terms = poly.keys.sort.map do |monomial|
        coefficient = poly[monomial]
        unless monomial.is_a?(Array) && coefficient.is_a?(Integer) &&
               monomial.all? { |index| index.is_a?(Integer) && index >= 0 } &&
               monomial == monomial.sort && !coefficient.zero?
          throw :unsupported
        end

        factors = ["(#{coefficient})"] + monomial.map { |index| "x#{index}" }
        "(#{factors.join(' * ')})"
      end

      terms.empty? ? "0" : terms.join(" + ")
    end

    def combine(left, right, sign)
      result = left.dup
      right.each do |monomial, coefficient|
        value = (result[monomial] || 0) + sign * coefficient
        check_coefficient!(value)
        if value.zero?
          result.delete(monomial)
        else
          result[monomial] = value
        end
      end
      check_terms!(result)
      result
    end
    private_class_method :combine

    def multiply(left, right)
      result = {}
      left.each do |left_monomial, left_coefficient|
        right.each do |right_monomial, right_coefficient|
          monomial = (left_monomial + right_monomial).sort.freeze
          throw :unsupported if monomial.length > MAX_DEGREE

          value = (result[monomial] || 0) + left_coefficient * right_coefficient
          check_coefficient!(value)
          if value.zero?
            result.delete(monomial)
          else
            result[monomial] = value
          end
          check_terms!(result)
        end
      end
      result
    end
    private_class_method :multiply

    def check_coefficient!(coefficient)
      throw :unsupported if coefficient.abs.bit_length > MAX_COEFFICIENT_BITS
    end
    private_class_method :check_coefficient!

    def check_terms!(poly)
      throw :unsupported if poly.length > MAX_TERMS
    end
    private_class_method :check_terms!
  end
end
