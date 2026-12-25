class Ghost
  def method_missing(name, *args)
    "#{name}:#{args.length}"
  end
end

ghost = Ghost.new
puts ghost.boo
puts ghost.boo(1, 2)
