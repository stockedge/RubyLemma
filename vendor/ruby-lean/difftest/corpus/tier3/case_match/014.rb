# A local variable pattern succeeds after earlier literal patterns fail and
# binds the already-evaluated subject for the selected branch.
calls = 0
value = begin
  calls += 1
  2
end
result = case value
in 1
  :one
in captured
  [captured, captured + 1]
else
  :other
end
wildcard = case :anything
           in _
             :wildcard
           else
             :other
           end
p [calls, result, captured, wildcard]
