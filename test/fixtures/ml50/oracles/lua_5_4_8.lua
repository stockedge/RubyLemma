assert(_VERSION == "Lua 5.4" and math.maxinteger == 9223372036854775807)
local a, b, zero, maximum = -3, 2, 0, math.maxinteger
local neg_lhs = a // b
local neg_rhs = (-a) // (-b)
local ok, err = pcall(function() return 1 // zero end)
assert(not ok and tostring(err):find("divide by zero", 1, true))
local max_plus_one = maximum + 1
assert(math.type(neg_lhs) == "integer" and math.type(neg_rhs) == "integer" and math.type(max_plus_one) == "integer")
local missing = nil
assert(missing == nil)
local reads = 0
local function touch()
  reads = reads + 1
  return true
end
local short = false and touch()
local sc_val, sc_reads = short, reads
assert((true and touch()) == true and reads == 1)
local unicode = "猫🙂"
assert(unicode == utf8.char(0x732B, 0x1F642))
print(string.format(
  '{"neg_lhs":%d,"neg_rhs":%d,"zero":"div_by_zero","max_plus_one":%d,"null":null,"short_circuit":[%s,%d],"unicode":"%s"}',
  neg_lhs, neg_rhs, max_plus_one, sc_val and "true" or "false", sc_reads, unicode
))
