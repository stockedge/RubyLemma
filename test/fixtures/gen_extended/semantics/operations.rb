class Operations
  [:double, :twice].each do |name|
    define_singleton_method(name) { |n| n * 2 }
  end

  def self.total(n)
    left = Thread.new { n + 1 }
    right = Thread.new { n - 1 }
    left.value + right.value
  end
end

RSpec::Matchers.define :inside_band do |lo, hi|
  match { |value| value >= lo && value <= hi }
end
