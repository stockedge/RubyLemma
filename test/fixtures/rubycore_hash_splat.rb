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
