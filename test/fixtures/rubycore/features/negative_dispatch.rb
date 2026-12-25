class Greeter
  def greet
    require "socket" if self
  end
end

puts Greeter.new.greet
