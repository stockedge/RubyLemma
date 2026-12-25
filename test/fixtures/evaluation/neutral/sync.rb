# frozen_string_literal: true

# Neutral synchronization fixture: last-writer-wins with an explicit conflict
# outcome. The matrix uses it to compare synchronization verification methods;
# it does not model a particular database or transport.
module NeutralSync
  Resolution = Struct.new(:status, :value, :version, keyword_init: true)

  def self.resolve(local, remote, base_version)
    raise ArgumentError, "versions must be non-negative" if local.fetch(:version).negative? || remote.fetch(:version).negative?

    if local.fetch(:version) == remote.fetch(:version)
      Resolution.new(status: :in_sync, value: local.fetch(:value), version: local.fetch(:version))
    elsif local.fetch(:version) < remote.fetch(:version)
      Resolution.new(status: :remote_wins, value: remote.fetch(:value), version: remote.fetch(:version))
    elsif remote.fetch(:version) < base_version
      Resolution.new(status: :local_wins, value: local.fetch(:value), version: local.fetch(:version))
    else
      Resolution.new(status: :conflict, value: nil, version: local.fetch(:version))
    end
  end
end
