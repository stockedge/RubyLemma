class Counter
  attr_accessor :value

  def initialize(value)
    @value = value
  end

  def bump
    increment
  end

  private

  def increment
    @value += 1
  end
end

counter = Counter.new(3)
counter.bump
counter.value += 2
puts counter.value
