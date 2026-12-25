# frozen_string_literal: true

require "logger"
require "rails"

module Gen07NeutralRails
  class Application < Rails::Application
    config.root = File.expand_path("..", __dir__)
    config.load_defaults 8.0
    config.eager_load = false
    config.secret_key_base = "g" * 64
    config.logger = Logger.new(IO::NULL, level: Logger::ERROR)
    config.hosts.clear
    config.api_only = true
  end
end
