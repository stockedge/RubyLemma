f = -> { return 7; 9 }
puts f.call
begin
  puts :before
  return 42
ensure
  puts :ensured
end
puts :after
