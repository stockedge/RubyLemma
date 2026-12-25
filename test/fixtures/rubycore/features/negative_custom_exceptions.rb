class MissingLibrary < StandardError; end

begin
  raise MissingLibrary, "socket"
rescue MissingLibrary => error
  require error.message
else
  raise "expected an exception"
ensure
  puts "cleanup"
end
