assert(_VERSION == "Lua 5.4")
assert(math.maxinteger == 9223372036854775807 and math.mininteger == -9223372036854775807 - 1)
assert(math.type(0.0) == "float")
local env = {type=type, getmetatable=getmetatable, rawget=rawget, math={type=math.type}}
local rule = assert(loadfile("rule.lua", "t", env))()
local flags = table.pack(nil, false, true, 0, 0.0, "")
local values = table.pack(nil, false, "0", 0.0, math.mininteger, -1, 0, 1, math.maxinteger)
local function observe(row)
  local result = table.pack(rule(row))
  local single = table.pack((rule(row)))
  assert(single.n == 1 and single[1] == result[1])
  print(table.concat({tostring(result.n), tostring(result[1]), tostring(result[2]),
                      tostring(result[3]), tostring(single[1])}, " "))
end
observe(false)
observe(setmetatable({true,1,1}, {__index=function() error("metamethod") end}))
for i=1,flags.n do
  for j=1,values.n do
    for k=1,values.n do
      observe({[1]=flags[i], [2]=values[j], [3]=values[k], [5]=17})
    end
  end
end
