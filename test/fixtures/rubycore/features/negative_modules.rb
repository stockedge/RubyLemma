module M
  def value
    require 'socket'
  end
end

class C
  include M
end

puts C.new.value
