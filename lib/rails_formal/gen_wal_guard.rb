# frozen_string_literal: true

module RailsFormal
  # One SELECT per decision. Only allowlisted operators enter the SQL;
  # both row indices and integer literals are bound parameters.
  class GenWalGuard
    OPS = %w[>= > <= < == !=].freeze
    READ = "(SELECT v FROM cells WHERE id=?)"
    attr_reader :lean, :lower, :upper

    def initialize(keys,tree)
      @keys = keys
      @binds = []
      @remaining = 31
      @sql,@lean,@predicate,@lower,@upper = compile(tree,0)
    end

    def enabled?(row)
      @predicate.call(row)
    end

    def select(db)
      result = db.get_first_value("SELECT #{@sql}",@binds)
      raise "non-Boolean guard" unless [0,1].include?(result)
      result == 1
    end

    private

    COMPLEMENT = {">="=>"<",">"=>"<=","<="=>">","<"=>">=","=="=>"!=","!="=>"=="}.freeze

    # Polarity affects only the interval hints. Keep the original Boolean
    # expression for the SQL query, runtime evaluation and Lean proof.
    def compile(node,depth,negated=false)
      raise ArgumentError unless Array === node && depth <= 8 && (@remaining -= 1) >= 0
      key,op,value = node
      if node.size == 3 && ["between","not between"].include?(op)
        raise ArgumentError unless Array === value && value.size == 2 &&
          value.all? { |n| Integer === n && n.between?(-2**63,2**63-1) }
        lo,hi = value
        raise ArgumentError if lo > hi
        k = @keys.index(key) || raise(ArgumentError)
        @binds.concat([k,lo,hi])
        outside = op == "not between"
        sql = outside ? "NOT BETWEEN" : "BETWEEN"
        term = "((decide (s #{k} >= (#{lo} : Int))) && (decide (s #{k} <= (#{hi} : Int))))"
        test = ->(row) { row.fetch(k).between?(lo,hi) != outside }
        # A disjoint exterior supplies no single safe interval.
        low,high = outside == negated ? [{k=>lo},{k=>hi}] : [{},{}]
        return ["(#{READ} #{sql} ? AND ?)",outside ? "(!#{term})" : term,test,low,high]
      end
      return comparison(key,op,value,negated) if node.size == 3 && OPS.include?(op)
      if key == "not" && node.size == 2
        sql,term,test,low,high = compile(op,depth+1,!negated)
        return ["(NOT #{sql})","(!#{term})",->(row) { !test.call(row) },low,high]
      end
      raise ArgumentError unless %w[and or].include?(key) && node.size == 3
      a,b,c,d,e = compile(op,depth+1,negated)
      x,y,z,w,u = compile(value,depth+1,negated)
      if (key == "and") != negated
        lows = d.merge(w) { |_,l,r| [l,r].max }
        highs = e.merge(u) { |_,l,r| [l,r].min }
      else
        lows = (d.keys & w.keys).to_h { |k| [k,[d[k],w[k]].min] }
        highs = (e.keys & u.keys).to_h { |k| [k,[e[k],u[k]].max] }
      end
      if key == "and"
        ["(#{a} AND #{x})","(#{b} && #{y})",->(row) { c.call(row) && z.call(row) },lows,highs]
      else
        ["(#{a} OR #{x})","(#{b} || #{y})",->(row) { c.call(row) || z.call(row) },lows,highs]
      end
    end

    def comparison(key,op,value,negated)
      k = @keys.index(key) || raise(ArgumentError)
      @binds << k
      lower,upper = {},{}
      if Array === value && value.size == 2 && value.first == "row"
        j = @keys.index(value.last) || raise(ArgumentError)
        @binds << j
        rhs,term = READ,"(s #{j})"
      else
        raise ArgumentError unless Integer === value && value.between?(-2**63,2**63-1)
        @binds << value
        rhs,term = "?","(#{value} : Int)"
        hint = negated ? COMPLEMENT.fetch(op) : op
        lower[k] = value if %w[>= ==].include?(hint)
        lower[k] = value+1 if hint == ">"
        upper[k] = value if %w[<= ==].include?(hint)
        upper[k] = value-1 if hint == "<"
      end
      test = ->(row) { row.fetch(k).public_send(op,j ? row.fetch(j) : value) }
      lean = %w[== !=].include?(op) ? "(s #{k} #{op} #{term})" : "(decide (s #{k} #{op} #{term}))"
      ["(#{READ} #{op} #{rhs})",lean,test,lower,upper]
    end
  end
end
