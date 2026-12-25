# A Range or Class pattern is evaluated as a pattern receiver for ===.
values = [2, 4, "x"].map do |value|
  case value
  in 1..3
    :small
  in Integer
    :integer
  else
    :other
  end
end
p values
