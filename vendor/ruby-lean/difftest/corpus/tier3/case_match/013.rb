# Exclusive range patterns exclude the upper bound and reject incomparable
# built-in values without aborting the case expression.
values = [0, 1, 3, 4, "x"].map do |value|
  case value
  in 1...4
    :inside
  else
    :outside
  end
end
p values
