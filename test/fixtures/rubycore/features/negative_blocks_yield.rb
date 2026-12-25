def twice
  if block_given?
    yield
    require 'socket'
  else
    0
  end
end

twice { puts 1 }
