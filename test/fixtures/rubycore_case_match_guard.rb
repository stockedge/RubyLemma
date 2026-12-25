# Guard evaluation follows binding, and a rejected guard tries the next clause.
value = case 0
in bound if bound.positive?
  :first
in bound if bound.zero?
  [:second, bound]
in _
  :fallback
else
  :none
end
p value

value = case 2
in 2 if false
  :rejected
in 2 if true
  :accepted
else
  :none
end
p value
