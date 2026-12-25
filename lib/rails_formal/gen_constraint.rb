# frozen_string_literal: true

module RailsFormal
  module GenConstraint
    module_function

    def output_type(row)
      return "Int" if row["relation"] == "predicate"
      case row.fetch("expected")
      when Integer then "Int"
      when true, false then "Bool"
      else raise ArgumentError, "unsupported expectation type"
      end
    end

    def validate!(row)
      rel = row.fetch("relation", "eq")
      if rel == "predicate"
        raise ArgumentError, "ambiguous predicate" if row.key?("expected") || row.key?("upper")
        _, type = Gen03.decode_ast!(row.fetch("predicate"), {"y"=>"Int"}, pre: true)
        raise ArgumentError, "expected Boolean predicate" unless type == "Bool"
        return rel
      end
      raise ArgumentError, "unknown relation" unless %w[eq gt ge lt le between_inclusive between_exclusive].include?(rel)
      raise ArgumentError, "integer bound required" unless rel == "eq" || Integer === row["expected"]
      if rel.start_with?("between")
        raise ArgumentError, "upper bound required" unless Integer === row["upper"]
      elsif row.key?("upper")
        raise ArgumentError, "unexpected upper bound"
      end
      rel
    end

    def holds?(row, value)
      if row["relation"] == "predicate"
        validate!(row)
        return Integer === value && Gen04.eval_node(row.fetch("predicate"), {"y"=>value}) == row.fetch("positive")
      end
      k = row.fetch("expected")
      result = case validate!(row)
               when "eq" then value == k
               when "gt" then value > k
               when "ge" then value >= k
               when "lt" then value < k
               when "le" then value <= k
               when "between_inclusive" then k <= value && value <= row.fetch("upper")
               when "between_exclusive" then k < value && value < row.fetch("upper")
               end
      result == row.fetch("positive")
    end

    def render(row, term, lean: false)
      rel = validate!(row)
      if rel == "predicate"
        predicate = row.fetch("predicate")
        return "predicate(y=#{term}) must be #{row.fetch('positive')}: #{JSON.generate(predicate)}" unless lean
        expression = GenTuple.lean_expression(predicate, {"y"=>"(#{term})"})
        return "(#{expression}) = #{row.fetch('positive')}"
      end
      k = yield row.fetch("expected")
      neg = !row.fetch("positive")
      if rel == "eq"
        return "#{term} #{neg ? (lean ? "\u2260" : "!=") : (lean ? "=" : "==")} #{k}"
      end
      op = {"gt"=>">","ge"=>">=","lt"=>"<","le"=>"<=","between_inclusive"=>"<=","between_exclusive"=>"<"}.fetch(rel)
      op = op.gsub("<=", "\u2264").gsub(">=", "\u2265") if lean
      formula = if rel.start_with?("between")
                  "#{k} #{op} #{term} #{lean ? "\u2227" : "and"} #{term} #{op} #{yield row.fetch('upper')}"
                else
                  "#{term} #{op} #{k}"
                end
      neg ? "#{lean ? "\u00ac" : "not"} (#{formula})" : formula
    end
  end
end
