require_relative "boot"
require "rails"
require "action_controller/railtie"
require "active_record/railtie"

module NeutralConsumer
  class Application < Rails::Application
    config.load_defaults 8.0
    config.eager_load = false
    config.secret_key_base = "a" * 64
    config.logger = Logger.new($stdout, level: Logger::ERROR)
    config.active_record.verbose_query_logs = false
    config.api_only = true
    config.paths["config/database"] = [root.join("config/database.yml")]
    config.paths["config/database.yml"] = [root.join("config/database.yml")]
    config.active_record.schema_format = :ruby
  end
end
