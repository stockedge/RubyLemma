expected = 2
puts(case [2, 2, 3]; in [^expected, *middle, 3]; [middle, expected]; else; :miss; end.inspect)
puts(case { a: 2, b: 4 }; in { a: ^expected, b: value }; [expected, value]; else; :miss; end.inspect)
puts(case [1]; in [first, second]; :wrong; in [first]; first; else; :miss; end.inspect)
class PatternValue
  def deconstruct
    puts :deconstruct
    [7, 8]
  end
end
puts(case PatternValue.new; in [7, value]; value; else; :miss; end.inspect)
class WrongPatternValue
  def deconstruct = :not_an_array
end
begin
  case WrongPatternValue.new; in [value]; value; else; :miss; end
rescue TypeError => error
  puts error.message
end
