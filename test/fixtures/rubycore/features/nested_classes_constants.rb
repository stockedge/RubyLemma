class Outer
  LIMIT = 5

  class Inner
    def value
      LIMIT
    end
  end
end

puts Outer::Inner.new.value
puts Outer::LIMIT
