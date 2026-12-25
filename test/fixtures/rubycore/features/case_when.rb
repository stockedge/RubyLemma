def classify(value)
  case value
  when Integer then 'int'
  when String then 'str'
  else 'other'
  end
end

puts classify(1)
puts classify('a')
