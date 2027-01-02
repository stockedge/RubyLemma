# frozen_string_literal: true

# Loaded in the trusted replay subprocess only. This guards normal Ruby
# networking APIs. Native extensions and external processes need OS isolation.
require "socket"

module RailsFormal
  module RailsProbeNetwork
    def self.block_calls(target, *names)
      guard = Module.new
      names.each do |name|
        guard.define_method(name) { |*| raise IOError, "network disabled during Rails replay" }
      end
      target.prepend(guard)
    end

    block_calls(TCPSocket.singleton_class, :new, :open)
    block_calls(UDPSocket.singleton_class, :new, :open)
    block_calls(Socket.singleton_class, :tcp, :udp, :tcp_server_sockets, :udp_server_sockets)
    block_calls(Socket, :connect, :connect_nonblock, :send, :sendmsg, :sendmsg_nonblock)
    block_calls(Addrinfo, :connect, :connect_from, :connect_to)
  end
end
