# frozen_string_literal: true

module RailsFormal
  # One SELECT per decision. Only allowlisted operators enter the SQL;
  # both row indices and integer literals are bound parameters.
  class GenWalGuard
    OPS = %w[>= > <= < == !=].freeze
    READ = "(SELECT v FROM cells WHERE id=?)"
    attr_reader :lean, :lower

    def initialize(keys,tree)
      @keys = keys
      @binds = []
      @remaining = 31
      @sql,@lean,@predicate,@lower = compile(tree,0)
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

    def compile(node,depth)
      raise ArgumentError unless Array === node && depth <= 8 && (@remaining -= 1) >= 0
      key,op,value = node
      return comparison(key,op,value) if node.size == 3 && OPS.include?(op)
      if key == "not" && node.size == 2
        sql,term,test, = compile(op,depth+1)
        return ["(NOT #{sql})","(!#{term})",->(row) { !test.call(row) },{}]
      end
      raise ArgumentError unless %w[and or].include?(key) && node.size == 3
      a,b,c,d = compile(op,depth+1)
      x,y,z,w = compile(value,depth+1)
      if key == "and"
        lows = d.merge(w) { |_,l,r| [l,r].max }
        ["(#{a} AND #{x})","(#{b} && #{y})",->(row) { c.call(row) && z.call(row) },lows]
      else
        lows = (d.keys & w.keys).to_h { |k| [k,[d[k],w[k]].min] }
        ["(#{a} OR #{x})","(#{b} || #{y})",->(row) { c.call(row) || z.call(row) },lows]
      end
    end

    def comparison(key,op,value)
      k = @keys.index(key) || raise(ArgumentError)
      @binds << k
      lower = {}
      if Array === value && value.size == 2 && value.first == "row"
        j = @keys.index(value.last) || raise(ArgumentError)
        @binds << j
        rhs,term = READ,"(s #{j})"
      else
        raise ArgumentError unless Integer === value && value.between?(-2**63,2**63-1)
        @binds << value
        rhs,term = "?","(#{value} : Int)"
        lower[k] = value if op == ">="
      end
      test = ->(row) { row.fetch(k).public_send(op,j ? row.fetch(j) : value) }
      lean = %w[== !=].include?(op) ? "(s #{k} #{op} #{term})" : "(decide (s #{k} #{op} #{term}))"
      ["(#{READ} #{op} #{rhs})",lean,test,lower]
    end
  end
end
