class Counter
  def initialize
    @count = 0
  end

  def bump
    @count += 1
    require "socket"
    @count
  end
end

[Counter.new].each { |counter| puts counter.bump }
