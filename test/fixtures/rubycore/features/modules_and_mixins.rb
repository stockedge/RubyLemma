module Doubler
  def double
    value * 2
  end
end

class Thing
  include Doubler

  def value
    21
  end
end

puts Thing.new.double
