# Ruby 3.4's implicit `it` parameter must remain distinct from `|it|` when
# rendering, and both forms must keep their CRuby observations.
puts Proc.new { it }.parameters.inspect
puts Proc.new { |it| it }.parameters.inspect
puts [1, 2].map { it + 1 }.inspect
