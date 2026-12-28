# frozen_string_literal: true

module RailsFormal
  module GenAffineWitness
    module_function

    def affine(node, arity)
      return nil unless arity.is_a?(Integer) && (1..33).cover?(arity)
      return nil unless node.is_a?(Array) && !node.empty?

      case node[0]
      when "var"
        return nil unless node.length == 1
        [1] + Array.new(arity - 1, 0) + [0]
      when "bound"
        return nil unless node.length == 2 && node[1].is_a?(Integer) &&
                          node[1] >= 1 && node[1] < arity
        Array.new(arity + 1, 0).tap { |result| result[node[1]] = 1 }
      when "lit"
        return nil unless node.length == 2 && node[1].is_a?(Integer)
        Array.new(arity, 0) + [node[1]]
      when "neg"
        return nil unless node.length == 2
        value = affine(node[1], arity)
        value&.map { |coefficient| -coefficient }
      when "add", "sub"
        return nil unless node.length == 3
        left = affine(node[1], arity)
        right = affine(node[2], arity)
        return nil unless left && right
        left.zip(right).map { |a, b| node[0] == "add" ? a + b : a - b }
      when "mul"
        return nil unless node.length == 3
        if node[1].is_a?(Array) && node[1][0] == "lit"
          scalar = node[1][1]
          value = affine(node[2], arity)
        elsif node[2].is_a?(Array) && node[2][0] == "lit"
          scalar = node[2][1]
          value = affine(node[1], arity)
        else
          return nil
        end
        return nil unless scalar.is_a?(Integer) && value
        value.map { |coefficient| coefficient * scalar }
      else
        nil
      end
    end

    # Maintain a linear combination for the gcd of every prefix.
    def solve(coefficients, target)
      return nil unless coefficients.is_a?(Array) && target.is_a?(Integer)
      return nil unless coefficients.all? { |c| c.is_a?(Integer) }

      gcd = 0
      weights = []

      coefficients.each do |coefficient|
        a = gcd
        b = coefficient.abs
        old_r, r = a, b
        old_s, s = 1, 0
        old_t, t = 0, 1

        while r != 0
          q = old_r / r
          old_r, r = r, old_r - q * r
          old_s, s = s, old_s - q * s
          old_t, t = t, old_t - q * t
        end

        weights.map! { |w| w * old_s }
        weights << (coefficient.negative? ? -old_t : old_t)
        gcd = old_r
      end

      return nil if gcd == 0 ? target != 0 : target % gcd != 0
      return Array.new(coefficients.length, 0) if gcd == 0

      scale = target / gcd
      weights.map { |w| w * scale }
    end

    def solve_system(arity, equations)
      return nil unless arity.is_a?(Integer) && (1..33).cover?(arity)
      return nil unless equations.is_a?(Array)

      checked = ->(n) { n.bit_length <= 512 ? n : nil }
      dot = ->(a, b) { a.zip(b).sum { |x,y| x*y } }
      combine = ->(a, x, b, y) {
        a.zip(b).map do |u, v|
          value = checked.call(u * x + v * y)
          return nil unless value
          value
        end
      }

      particular = Array.new(arity, 0)
      basis = Array.new(arity) { |i| Array.new(arity) { |j| i == j ? 1 : 0 } }

      equations.each do |equation|
        return nil unless equation.is_a?(Array) && equation.length == 2
        coefficients, target = equation
        return nil unless coefficients.is_a?(Array) && coefficients.length == arity &&
                          coefficients.all? { |c| c.is_a?(Integer) && c.bit_length <= 257 } &&
                          target.is_a?(Integer) && target.bit_length <= 257

        residual = checked.call(target - dot.call(coefficients, particular))
        return nil unless residual

        projected = basis.map { |column| dot.call(coefficients, column) }
        return nil if projected.any? { |n| n.bit_length > 512 }

        if projected.all?(&:zero?)
          return nil unless residual.zero?
          next
        end

        # Change the integer basis so only its first column affects this row.
        first = projected[0]
        (1...projected.length).each do |j|
          other = projected[j]
          next if other.zero?

          gcd = first.gcd(other)
          x, y = solve([first, other], gcd)
          new0 = combine.call(basis[0], x, basis[j], y)
          newj = combine.call(basis[0], -other / gcd, basis[j], first / gcd)
          return nil unless new0 && newj
          basis[0], basis[j] = new0, newj
          first = gcd
        end

        return nil unless residual % first == 0
        scale = residual / first
        update = basis[0].map { |v| checked.call(v * scale) }
        return nil if update.any?(&:nil?)
        particular = particular.each_index.map do |i|
          checked.call(particular[i] + update[i]) || (return nil)
        end
        basis.shift
      end

      particular
    end

    def comparisons(*trees)
      forms = []
      visit = lambda do |tree|
        return unless tree.is_a?(Array)
        pairs = case tree.first
                when "ite" then [[tree[2], tree[3]]]
                when "interval" then tree[1, 2].compact.map { |bound| [tree[4], bound] }
                else []
                end
        pairs.each { |left, right| forms << ["sub", left, right] }
        tree.each { |child| visit.call(child) if child.is_a?(Array) }
      end
      trees.each { |tree| visit.call(tree) }
      forms.uniq
    end

    def equations(arity, *trees)
      comparisons(*trees).filter_map do |expr|
        form = affine(expr, arity)
        next unless form && form.all? { |n| n.bit_length <= 256 }
        constant = form.pop
        [form, -constant] unless form.all?(&:zero?)
      end.uniq
    end

    def boundaries(arity, *trees)
      equations(arity, *trees).flat_map do |form, target|
        [0, -1, 1].filter_map do |offset|
          row = solve(form, target + offset)
          row if row && row.all? { |v| v.bit_length <= 256 }
        end
      end.uniq.first(256)
    end

    def intersections(arity, *trees)
      forms = equations(arity, *trees)
      return [] if forms.size < 2
      # Try exact intersections before adjacent integer points.
      groups = [forms.first(arity + 1)]
      2.upto([arity, 4].min) { |n| groups.concat(forms.combination(n).take(12)) }
      rows = []
      groups.uniq.each do |group|
        row = solve_system(arity, group)
        rows << row if row
      end
      groups.select { |g| g.size == 2 }.uniq.first(8).each do |pair|
        [-1, 0, 1].repeated_permutation(2) do |offsets|
          next if offsets.all?(&:zero?)
          row = solve_system(arity, pair.zip(offsets).map { |(c, t), d| [c, t + d] })
          rows << row if row
        end
      end
      rows.uniq.select { |row| row.all? { |v| v.bit_length <= 256 } }
    end
  end
end
