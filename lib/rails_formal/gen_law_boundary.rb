# frozen_string_literal: true
require_relative "gen_nested_law"

module RailsFormal
  # Optional second search for a candidate that fits the observations.
  module GenLawBoundary
    module_function

    def leaves(candidate)
      if Array === candidate
        return [candidate.each_with_index.map { |c,i| i.zero? ? [c] : [c,i-1] }]
      end
      op,parts = candidate.first
      %w[and or].include?(op) ? parts.flat_map { |child| leaves(child) } : [parts]
    end

    # Integer zeros and left endpoints of unit intervals with a sign change.
    # Derivative crossings isolate the monotone runs between critical points.
    def crossings(coefficients,partition: false)
      c = coefficients.dup
      c.pop while c.last == 0
      return [] if c.size < 2
      return [(-c[0]).div(c[1])] if c.size == 2
      bound = 2 + c[0...-1].map(&:abs).max.div(c.last.abs)
      # Two derivative roots can share a unit interval without changing
      # sign. Retain higher-order cuts around such intervals as well.
      critical = crossings(c.each_index.drop(1).map { |i| i*c[i] },partition: true)
      cuts = critical.flat_map { |x| [x,x+1] }.select { |x| x.abs < bound }
      cuts = (cuts + [-bound,bound]).uniq.sort
      eval_at = ->(x) { c.reverse_each.reduce(0) { |a,b| a*x+b } }
      roots = cuts.select { |x| eval_at.call(x).zero? }
      cuts.each_cons(2) do |lo,hi|
        sign = eval_at.call(lo) <=> 0
        next unless sign * eval_at.call(hi) < 0
        edge = (lo..hi).bsearch { |x| sign * eval_at.call(x) <= 0 }
        roots << (eval_at.call(edge).zero? ? edge : edge-1)
      end
      roots.concat(critical) if partition
      roots.uniq.sort
    end

    def vectors(samples,candidate,limit,degree: 1)
      return [] if samples.empty? || limit <= 0
      vars = samples.first.first.each_index.map { |i| "x#{i}" }
      return [] unless GenNestedLaw.predicate(candidate,vars)
      seen = samples.to_h { |v,_| [v,true] }
      result = []
      terms = leaves(candidate)
      samples.sort_by { |v,b| [b ? 0 : 1,v] }.first(GenTrimCounterexample::LIMIT).each do |seed,_|
        terms.each do |poly|
          poly.flat_map { |term| term.drop(1) }.uniq.each do |axis|
            coefficients = Array.new(5,0)
            poly.each do |c,*indices|
              value = (indices-[axis]).reduce(c) { |a,i| a*seed.fetch(i) }
              coefficients[indices.count(axis)] += value
            end
            next unless coefficients.drop(degree+1).all?(&:zero?)
            next if degree > 1 && coefficients.drop(2).all?(&:zero?)
            crossings(coefficients).flat_map { |x| [x,x-1,x+1] }.each do |value|
              v = seed.dup
              v[axis] = value
              next if seen[v]
              seen[v] = true
              result << v
              return result if result.size == limit
            end
          end
        end
      end
      result
    end

    # Substitute seed + t * step into each monomial using integer arithmetic.
    def along_line(poly,seed,step)
      coefficients = Array.new(5,0)
      poly.each do |c,*indices|
        product = [c]
        indices.each do |i|
          product << 0
          (product.size-1).downto(0) do |j|
            product[j] = product[j]*seed.fetch(i) + (j.zero? ? 0 : product[j-1]*step.fetch(i))
          end
        end
        product.each_with_index { |value,j| coefficients[j] += value }
      end
      coefficients
    end

    def observed_lines(samples)
      samples.group_by(&:last).values.sort_by(&:size).each do |group|
        group.map(&:first).uniq.sort.first(GenTrimCounterexample::LIMIT).combination(2) do |seed,other|
          delta = other.zip(seed).map { |a,b| a-b }
          next if delta.count(&:nonzero?) < 2
          divisor = delta.reduce(0,:gcd)
          yield seed,delta.map { |v| v.div(divisor) }
        end
      end
    end

    # A single point on an affine guard suffices. For each pair of nonzero
    # coefficients a,b the primitive direction (b,-a)/gcd(a,b) preserves it.
    def guard_lines(samples,terms)
      seeds = samples.map(&:first).uniq.sort.first(GenTrimCounterexample::LIMIT)
      terms.each do |poly|
        next unless poly.all? { |term| term.size <= 2 }
        coefficients = Hash.new(0)
        poly.each { |c,i| coefficients[i] += c }
        offset = coefficients.delete(nil) || 0
        coefficients.delete_if { |_,c| c.zero? }
        next if coefficients.size < 2
        seeds.each do |seed|
          next unless offset + coefficients.sum { |i,c| c*seed.fetch(i) } == 0
          coefficients.keys.combination(2) do |i,j|
            a,b = coefficients.values_at(i,j)
            divisor = a.gcd(b)
            step = Array.new(seed.size,0)
            step[i],step[j] = b.div(divisor),-a.div(divisor)
            yield seed,step
          end
        end
      end
    end

    # Intersect the current directions with each homogeneous constraint.
    # Eliminate a pivot without rounding, then remove common factors.
    def joint_steps(rows,width)
      basis = Array.new(width) { |i| Array.new(width) { |j| i == j ? 1 : 0 } }
      rows.each do |row|
        weights = basis.map { |v| row.sum { |i,c| c*v.fetch(i) } }
        pivot = weights.index(&:nonzero?)
        next unless pivot
        a = weights.delete_at(pivot)
        direction = basis.delete_at(pivot)
        basis.each_with_index do |v,i|
          b = weights[i]
          next if b.zero?
          step = v.each_index.map { |j| a*v[j]-b*direction[j] }
          divisor = step.reduce(0,:gcd)
          basis[i] = step.map { |x| x.div(divisor) }
        end
        break if basis.empty?
      end
      basis
    end

    def joint_lines(samples,terms)
      affine = terms.filter_map do |poly|
        next unless poly.all? { |term| term.size <= 2 }
        row = Hash.new(0)
        poly.each { |c,i| row[i] += c }
        offset = row.delete(nil) || 0
        row.delete_if { |_,c| c.zero? }
        [row,offset] unless row.empty?
      end
      return if affine.size < 2
      samples.map(&:first).uniq.sort.first(GenTrimCounterexample::LIMIT).each do |seed|
        rows = affine.filter_map do |row,offset|
          row if offset + row.sum { |i,c| c*seed.fetch(i) } == 0
        end
        next if rows.size < 2
        joint_steps(rows,seed.size).each do |step|
          yield seed,step if step.count(&:nonzero?) > 2
        end
      end
    end

    def coupled_vectors(samples,candidate,limit,guards: false,joint: false)
      seen = samples.to_h { |v,_| [v,true] }
      result = []
      terms = leaves(candidate)
      budget = GenTrimCounterexample::LIMIT * 8
      lines = if joint
        enum_for(:joint_lines,samples,terms)
      elsif guards
        enum_for(:guard_lines,samples,terms)
      else
        enum_for(:observed_lines,samples)
      end
      lines.each do |seed,step|
        terms.each do |poly|
          return result if (budget -= 1) < 0
          crossings(along_line(poly,seed,step)).each do |root|
            [root,root-1,root+1].each do |t|
              v = seed.each_index.map { |i| seed[i]+step[i]*t }
              next if seen[v]
              seen[v] = true
              result << v
              return result if result.size == limit
            end
          end
        end
      end
      result
    end

    # Move near a candidate boundary, then restore a nonlinear equality by
    # solving for one coordinate at a time. Only exact integer zeros survive.
    def curved_vectors(samples,candidate,limit)
      terms = leaves(candidate).select { |poly| poly.any? { |term| term.size > 2 } }
      return [] if terms.empty?
      seeds = [1,4].flat_map { |d| vectors(samples,candidate,limit,degree: d) }.uniq
      seen = samples.to_h { |v,_| [v,true] }
      result = []
      budget = GenTrimCounterexample::LIMIT * 16
      seeds.each do |seed|
        terms.each do |poly|
          axes = poly.flat_map { |term| term.drop(1) }.uniq
          axes.permutation(2) do |i,j|
            return result if (budget -= 1) < 0
            step = Array.new(seed.size,0)
            step[i] = 1
            crossings(along_line(poly,seed,step)).each do |root|
              [root,root+1,root-1].each do |delta|
                point = seed.dup
                point[i] += delta
                direction = Array.new(seed.size,0)
                direction[j] = 1
                coefficients = along_line(poly,point,direction)
                crossings(coefficients).each do |change|
                  next unless coefficients.reverse_each.reduce(0) { |a,b| a*change+b }.zero?
                  v = point.dup
                  v[j] += change
                  next if seen[v]
                  seen[v] = true
                  result << v
                  return result if result.size == limit
                end
              end
            end
          end
        end
      end
      result
    end

    def refine(text,samples,arity,dir,id,&propose)
      GenNestedLaw.refine(text,samples,arity,dir,id,&propose)
    end
  end
end
