# frozen_string_literal: true
require "strscan"

module RailsFormal
  # Read only the arithmetic fragment printed by the matcher translator.
  # These roots guide search and proposals. They never certify a label.
  module GenAffineGuards
    module_function

    def term(scan,depth = 0)
      return if depth > 24
      return [nil,0,scan[1].to_i] if scan.scan(/\((-?\d{1,128}) : Int\)/)
      return [scan[1].to_i,1,0] if scan.scan(/x(\d{0,4})\b/)
      return unless scan.scan(/\(/)
      left = term(scan,depth+1)
      return unless left && scan.scan(/ ([+*-]) /)
      op = scan[1]
      right = term(scan,depth+1)
      return unless right && scan.scan(/\)/)
      i,a,b = left
      j,c,d = right
      return if i && j && i != j
      case op
      when "+" then [i || j,a+c,b+d]
      when "-" then [i || j,a-c,b-d]
      when "*" then [i || j,a*d+b*c,b*d] if a.zero? || c.zero?
      end
    end

    def roots(statement)
      scan = StringScanner.new(statement)
      values = []
      256.times do
        break unless scan.skip_until(/decide \(/)
        left = term(scan)
        next unless left && scan.scan(/ = /)
        right = term(scan)
        next unless right && scan.scan(/\)/)
        i,a,b = left
        j,c,d = right
        next if (i && j && i != j) || a == c
        root,remainder = (d-b).divmod(a-c)
        values << [i || j,root] if remainder.zero? && root.abs <= 1_000_000
      end
      values.uniq
    end
  end
end
