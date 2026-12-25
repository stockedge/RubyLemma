class Counter
  def initialize
    @count = 0
  end

  def bump
    @count += 1
  end

  def count
    @count
  end
end

counter = Counter.new
3.times { counter.bump }
puts counter.bump
puts counter.count
