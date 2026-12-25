value = case 2
in 1 | 2
  :second
in 3 | 4
  :third
else
  :miss
end
puts(value.inspect)

value = case [:ready, 7]
in [:missing | :ready, 7]
  :nested
else
  :miss
end
puts(value.inspect)

value = case 5
in 1 | 2
  :wrong
in 3 | 4
  :wrong
else
  :fallback
end
puts(value.inspect)
