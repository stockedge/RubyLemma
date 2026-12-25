# Hash `**` operands are evaluated left-to-right, `**nil` is ignored, and later
# duplicate keys replace values without changing their insertion position.
events = []
first = {"shared" => 1, "first" => 2}
second = {"shared" => 3, "second" => 4}
result = {
  "before" => 0,
  **(events << "first"; first),
  **nil,
  "middle" => 5,
  **(events << "second"; second),
  "after" => 6
}
puts events.join(",")
puts result.inspect
