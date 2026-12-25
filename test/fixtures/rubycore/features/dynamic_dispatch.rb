class Greeter
  def greet(name)
    "Hello, #{name}"
  end
end

greeter = Greeter.new
puts greeter.send(:greet, 'Ada')
puts greeter.public_send(:greet, 'Bob')
