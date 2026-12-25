return function(row)
  if type(row) ~= "table" or getmetatable(row) ~= nil then
    return false, "shape", nil
  end
  local enabled, amount, limit = rawget(row, 1), rawget(row, 2), rawget(row, 3)
  if amount == nil or limit == nil then return false, "hole", nil end
  if math.type(amount) ~= "integer" or math.type(limit) ~= "integer" then
    return false, "wrongType", nil
  end
  if not enabled then return false, "disabled", amount end
  if amount < limit then return false, "below", amount end
  return true, "allowed", amount
end
