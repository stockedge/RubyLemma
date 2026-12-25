double = ->(x) { x * 2 }
triple = proc { |x| x * 3 }

puts double.call(21)
puts triple.call(4)
puts [1, 2].map(&double).sum
