values = [1, 2, 3]
result = values.map { |x| x * 2 }.sum
words = values.map(&:to_s)
puts result
puts words.join(",")
