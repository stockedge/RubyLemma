def load_socket(socket:, enabled: true)
  require "socket" if socket
  socket
end

puts load_socket(socket: true)
