class Base
  def value
    require "socket"
  end
end

class Child < Base
  def value
    super
  end
end

puts Child.new.value
