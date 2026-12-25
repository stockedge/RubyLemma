def twice
  yield 1
  yield 2
end

total = 0
twice { |x| total += x }
puts total

def maybe
  if block_given?
    yield 7
  else
    0
  end
end

puts maybe { |x| x * 2 }
puts maybe
