# frozen_string_literal: true

# External-tool test deadlines keep their historical defaults. CI hosts under
# load may opt into a bounded multiplier with RUBYLEMMA_TEST_DEADLINE_FACTOR=2.
module TestDeadline
  ENV_KEY = "RUBYLEMMA_TEST_DEADLINE_FACTOR"

  private def deadline_for_test(seconds)
    factor = Integer(ENV.fetch(ENV_KEY, "1"), 10)
    raise ArgumentError, "#{ENV_KEY} must be an integer from 1 through 10" unless (1..10).cover?(factor)

    seconds * factor
  rescue ArgumentError => error
    raise if error.message.start_with?(ENV_KEY)

    raise ArgumentError, "#{ENV_KEY} must be an integer from 1 through 10"
  end
end
