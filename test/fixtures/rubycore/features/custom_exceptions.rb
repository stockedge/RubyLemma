class MyError < StandardError; end

begin
  raise MyError, 'boom'
rescue MyError => error
  puts error.message
else
  puts 'no error'
ensure
  puts 'cleanup'
end
