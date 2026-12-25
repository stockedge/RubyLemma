def area(width:, height: 2)
  width * height
end

def total(**values)
  values.values.sum
end

puts area(width: 3)
puts total(a: 1, b: 2, c: 3)
