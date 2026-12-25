begin
  raise ArgumentError, "bad"
rescue ArgumentError => error
  puts error.message
end
