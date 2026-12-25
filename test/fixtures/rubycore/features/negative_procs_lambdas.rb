double = ->(x) { require 'socket'; x }
[1].each { |x| [x].map(&double) }
