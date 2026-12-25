value = case 2
in 2 unless false
  :accepted
in _
  :fallback
else
  :none
end
p value

value = case 2
in 2 unless true
  :rejected
in 2
  :next_clause
else
  :none
end
p value
