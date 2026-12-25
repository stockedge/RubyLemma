values = [1]
values << 2
libraries = { 3 => 'socket' }
require libraries.fetch(values.sum)
puts values.sum
