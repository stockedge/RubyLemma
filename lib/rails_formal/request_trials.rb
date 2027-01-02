# frozen_string_literal: true

require "json"

module RailsFormal
  # #33. Reconstruct inputs without consulting the Rails trace or loading the
  # generator. Keep the PRNG consumption order of the seed-33 contract explicit.
  module RequestTrials
    module_function

    class UniqueFields < Hash
      def []=(key, value)
        raise JSON::ParserError, "duplicate request observation field" if key?(key)

        super
      end
    end

    def parse(bytes)
      JSON.parse(bytes, object_class: UniqueFields, allow_duplicate_key: false)
    end

    def schedule
      random = Random.new(33)
      alphabet = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_-"
      Array.new(32) do |index|
        interior = random.rand(2..63)
        length = [1, 64, interior][index % 3]
        key = Array.new(length) { alphabet[random.rand(alphabet.size)] }.join
        first, conflict = [1, 2, 3, 4].sample(2, random: random)
        retries = [first, conflict, first, conflict].shuffle(random: random)
        [key, [first, *retries]]
      end
    end

    def verify!(traces)
      raise ArgumentError, "expected 32 request trials" unless traces.is_a?(Array) && traces.length == 32

      schedule.each_with_index do |(key, days), trial|
        trace = traces.fetch(trial)
        raise ArgumentError, "expected five steps in trial #{trial}" unless trace.is_a?(Array) && trace.size == 5

        days.each_with_index do |payload, step|
          row = trace.fetch(step)
          status = step.zero? ? 201 : (payload == days.first ? 200 : 409)
          expected = [key, payload, status, key, days.first, 1, 0]
          fields = %w[key days status stored_key stored_days audits used]
          next if row.is_a?(Hash) && row.values_at(*fields).eql?(expected)

          raise ArgumentError, "seed 33 request mismatch at trial #{trial}, step #{step}"
        end
      end
      true
    end
  end
end
