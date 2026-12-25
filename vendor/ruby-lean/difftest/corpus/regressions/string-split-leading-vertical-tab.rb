# Ruby split ignores leading awk whitespace, including vertical tab and form feed.
puts "\vb".split.size
puts "\fb".split(" ").size
puts "\v\fb".split.size
