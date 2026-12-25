class Counter
  attr_accessor :value
  def initialize
    @value = 0
  end

  def load_library
    increment
  end

  private

  def increment
    @value += 1
    require "socket" if @value == 2
  end
end

counter = Counter.new
counter.value += 1
counter.load_library
