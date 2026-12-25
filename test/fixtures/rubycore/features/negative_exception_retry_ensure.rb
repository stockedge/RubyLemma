attempts = 0
begin
  attempts += 1
  raise "retry" if attempts == 1
rescue RuntimeError
  retry
ensure
  require "socket" if attempts == 2
end
