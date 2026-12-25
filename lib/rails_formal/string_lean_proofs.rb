# frozen_string_literal: true

module RailsFormal
  module StringLeanProofs
    module_function

    def proof(predicate, needle, hay, result, negated: false)
      predicate_result = negated ? !result : result
      wrapper, lemma = case predicate
                       when "startsWith"
                         ["rubyStringStartsWith", predicate_result ? "String.startsWith_string_iff" : "String.startsWith_string_eq_false_iff"]
                       when "endsWith"
                         ["rubyStringEndsWith", predicate_result ? "String.Slice.endsWith_string_iff" : "String.Slice.endsWith_string_eq_false_iff"]
                       when "contains"
                         ["rubyStringContains", predicate_result ? "String.contains_string_iff" : "String.contains_string_eq_false_iff"]
                       else
                         raise ArgumentError, "unsupported string predicate: #{predicate}"
                       end
      rewrite = "#{predicate}, LeanRuby.CoreToRuby.#{wrapper}"
      rewrite = "#{rewrite}, String.endsWith_eq_endsWith_toSlice" if predicate == "endsWith"
      rewrite = "#{rewrite}, #{lemma}"
      if negated
        negator = { "startsWith" => "notStartsWith", "endsWith" => "notEndsWith", "contains" => "excludes" }.fetch(predicate)
        base_result = !result
        "by\n  have h : #{predicate} #{needle} #{hay} = #{base_result} := by rw [#{rewrite}]; decide\n  simpa [#{negator}] using h"
      else
        "by rw [#{rewrite}]; decide"
      end
    end
  end
end
