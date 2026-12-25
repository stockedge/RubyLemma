class Greeter
  def initialize(prefix)
    @prefix = prefix
  end

  def greet(name)
    "#{@prefix}, #{name}!"
  end

  def describe
    self.class.name
  end
end

greeter = Greeter.new("Hello")
puts greeter.greet("Ada")
puts greeter.describe
