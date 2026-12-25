attempts = 0
result = begin
  attempts += 1
  raise 'retry me' if attempts < 3
  'done'
rescue RuntimeError
  retry
ensure
  puts "ensure #{attempts}"
end

puts result
