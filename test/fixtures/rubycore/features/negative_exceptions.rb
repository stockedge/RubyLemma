begin
  require "socket"
rescue LoadError => error
  puts error.message
end
