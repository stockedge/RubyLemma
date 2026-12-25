# frozen_string_literal: true

# Covers every construct the Ruby -> Lean importer accepts, so the differential test
# (test/import_ruby_test.rb) compares each of them against real Ruby.
module Arithmetic
  def self.sign(n)
    if n > 0
      1
    elsif n < 0
      -1
    else
      0
    end
  end

  def self.distance(a, b)
    (a - b).abs
  end

  def self.clamp_percent(value)
    [[value, 0].max, 100].min
  end

  # Ruby's `/` and `%` floor toward negative infinity; the importer only accepts the cases
  # where that equals Lean's Euclidean division (a positive literal divisor).
  def self.hours_part(total_minutes)
    total_minutes / 60
  end

  def self.minutes_part(total_minutes)
    total_minutes % 60
  end

  def self.parity_label(n)
    n % 2 == 0 ? "even" : "odd"
  end

  def self.prefix_for(n, unit)
    prefix = n.negative? ? "-" : ""
    prefix + unit
  end

  def self.in_range?(n, low, high)
    n >= low && n <= high
  end

  def self.differs?(a, b)
    !(a == b)
  end

  def self.exactly_one?(a, b)
    (a || b) && !(a && b)
  end

  def self.shadowed(n)
    n = n + 1
    n = n * 2
    n
  end

  def self.describe(n)
    return "zero" if n.zero?
    return "negative" if n.negative?

    "positive"
  end

  def self.text_size(text)
    text.size + text.bytesize
  end

  def self.greeting(name)
    "Hello, " + name + "!"
  end

  def self.same_text?(a, b)
    a == b
  end

  def self.same_flag?(a, b)
    a == b
  end

  def self.negated(n)
    -n
  end

  def self.cubic(n)
    n * n * n - 7
  end

  def self.unless_example(n)
    unless n > 10
      1
    else
      2
    end
  end

  def self.combined(n)
    spread = distance(n, 50)
    capped = Arithmetic.clamp_percent(spread)
    self.sign(capped - 20) + shadowed(capped)
  end
end
