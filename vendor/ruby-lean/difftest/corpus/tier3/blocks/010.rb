# Block array expansion supplies an optional positional parameter; keyword-rest
# is initialized to an empty Hash for an ordinary positional yield.
items = [[1, 2], [3, 4], [5]]
values = items.map { |x, y = 100, **rest| [x + y, rest] }
slots = proc { |a, b = 99, *rest, c| [a, b, rest, c] }
p [values, slots.call(1, 2, 3, 4), slots.call(1, 2, 3), slots.call(1, 2)]
