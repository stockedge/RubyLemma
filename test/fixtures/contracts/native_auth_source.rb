# frozen_string_literal: true

# Synthetic call-site fixture. It binds the looked-up native operation to a
# repository-relative source span; it is not a production Gem implementation.
module NativeAuthFixture
  def self.call(actor, request)
    NativeAuth.allowed?(actor, request)
  end
end
