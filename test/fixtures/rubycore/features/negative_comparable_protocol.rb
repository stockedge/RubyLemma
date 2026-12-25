class Money
  include Comparable
  attr_reader :cents

  def initialize(cents)
    @cents = cents
  end

  def <=>(other)
    require "socket" if cents < other.cents
    cents <=> other.cents
  end
end

puts Money.new(1) < Money.new(2)
