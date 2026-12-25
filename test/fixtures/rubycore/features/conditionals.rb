x = 5
result = x > 3 ? 10 : 20
result += 1 if x.odd?
unless x.negative?
  result += 1
end

enabled = true
if enabled && result > 0
  puts result
elsif enabled || x > 0
  puts -1
else
  puts 0
end
