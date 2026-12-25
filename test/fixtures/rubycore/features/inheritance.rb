class Base
  def value
    10
  end
end

class Child < Base
  def value
    super + 5
  end
end

puts Child.new.value
