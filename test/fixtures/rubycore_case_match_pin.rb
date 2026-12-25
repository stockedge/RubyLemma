expected = 2
value = case 2
in ^expected
  :pinned_local
in ^(expected + 1)
  :pinned_expression
else
  :miss
end
p value

expected = 1
value = case 2
in ^expected
  :wrong
else
  :fallback
end
p value
