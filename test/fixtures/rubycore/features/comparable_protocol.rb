class Money
  include Comparable

  attr_reader :cents

  def initialize(cents)
    @cents = cents
  end

  def <=>(other)
    cents <=> other.cents
  end
end

puts Money.new(1) < Money.new(2)
puts Money.new(3) > Money.new(2)
