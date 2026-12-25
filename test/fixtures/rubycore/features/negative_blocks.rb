[1].map(&:to_s).each do |value|
  require "socket"
  puts value
end
