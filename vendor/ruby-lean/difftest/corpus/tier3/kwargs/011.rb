# Hash literal double-splat preserves order, calls to_hash, and checks its result.
h = {a: 1, c: 4}
p({a: 0, **h, b: 2})

class HashSource
  def to_hash
    {a: 3, d: 5}
  end
end
p({a: 0, **HashSource.new, a: 2})

class InvalidHashSource
  def to_hash
    []
  end
end
begin
  p({**InvalidHashSource.new})
rescue TypeError => e
  puts "#{e.class}: #{e.message}"
end

begin
  p({**nil})
rescue TypeError => e
  puts "#{e.class}: #{e.message}"
end
