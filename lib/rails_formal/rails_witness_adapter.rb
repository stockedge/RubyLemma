# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"

module RailsFormal
  # Checks whether a concrete CEGIS input can be represented by a disposable
  # ActiveRecord create using the application's real validations and schema.
  module RailsWitnessAdapter
    RUNNER = <<~'RUBY'.freeze
      require "json"
      root = File.realpath(ARGV.fetch(0))
      request = JSON.parse(STDIN.read)
      begin
        $stdout = STDERR
        require File.join(root, "config/environment")
        require "active_record"
        schema = File.join(root, "db/schema.rb")
        raise LoadError, "missing db/schema.rb" unless File.file?(schema)
        ActiveRecord::Schema.verbose = false if ActiveRecord::Schema.respond_to?(:verbose=)
        load schema
        request.fetch("model").split("::").reduce(Object) { |scope, part| scope.const_get(part, false) }.reset_column_information
        $stdout = STDOUT

        request.fetch("seed_records", []).each do |seed|
          klass = seed.fetch("model").split("::").reduce(Object) { |scope, part| scope.const_get(part, false) }
          klass.create!(seed.fetch("attributes"))
        end
        klass = request.fetch("model").split("::").reduce(Object) { |scope, part| scope.const_get(part, false) }
        attributes = request.fetch("attributes", {}).dup
        request.fetch("attribute_map").each do |attribute, variable|
          value = if request.fetch("witness").key?(variable)
            request.fetch("witness").fetch(variable)
          elsif request.fetch("baseline_values").key?(variable)
            request.fetch("baseline_values").fetch(variable)
          else
            raise KeyError, "missing mapped witness value: #{variable}"
          end
          attributes[attribute] = value
        end
        klass.create!(attributes)
        implementation = request["implementation"]
        unless implementation
          STDOUT.write("RAILS_FORMAL_RESULT:" + JSON.generate("status" => "realizable", "enforcement" => "ActiveRecord create") + "\n")
          exit 0
        end
        require implementation.fetch("file")
        target = implementation.fetch("class").split("::").reduce(Object) { |scope, part| scope.const_get(part, false) }
        begin
          result = target.public_send(implementation.fetch("method"), *request.fetch("runtime_args"))
        rescue StandardError => error
          STDOUT.write("RAILS_FORMAL_RESULT:" + JSON.generate("status" => "runtime_error", "class" => error.class.name,
            "enforcement" => "ActiveRecord create") + "\n")
          exit 4
        end
        unless result == true || result == false
          STDOUT.write("RAILS_FORMAL_RESULT:" + JSON.generate("status" => "unsupported_output", "class" => result.class.name,
            "enforcement" => "ActiveRecord create") + "\n")
          exit 3
        end
        STDOUT.write("RAILS_FORMAL_RESULT:" + JSON.generate("status" => "observed", "result" => result,
          "enforcement" => "ActiveRecord create") + "\n")
      rescue StandardError => error
        $stdout = STDOUT
        cause = error
        constraint = false
        while cause
          constraint ||= cause.class.name.match?(/Constraint|NotNullViolation|InvalidForeignKey|RecordNotUnique|RecordInvalid/)
          cause = cause.cause
        end
        if constraint
          STDOUT.write("RAILS_FORMAL_RESULT:" + JSON.generate("status" => "rejected", "cause" => error.class.name) + "\n")
        else
          STDERR.write("RAILS_FORMAL_RESULT:" + JSON.generate("status" => "unknown", "cause" => error.class.name,
            "message" => error.message) + "\n")
          exit 2
        end
      end
    RUBY

    module_function

    def check(root:, adapter:, witness:, baseline_values: {}, implementation: nil, runtime_args: nil)
      app = File.realpath(root)
      validate_adapter!(adapter, witness)
      manifest = source_manifest(app)
      return { "status" => "unknown", "reason" => "missing_rails_database_schema" } unless manifest

      Dir.mktmpdir("rails-witness-") do |dir|
        database = File.join(dir, "witness.sqlite3")
        env = {
          "BUNDLE_GEMFILE" => File.join(app, "Gemfile"),
          "DATABASE_URL" => "sqlite3:#{database}",
          "RAILS_ENV" => "test",
          "RACK_ENV" => "test"
        }
        request = adapter.merge("witness" => witness, "baseline_values" => baseline_values)
        if implementation
          validate_implementation!(implementation)
          request["implementation"] = implementation.merge("file" => File.realpath(implementation.fetch("file")))
          request["runtime_args"] = runtime_args
        end
        out, err, process = Open3.capture3(
          env, RbConfig.ruby, "-rbundler/setup", "-e", RUNNER, app,
          stdin_data: JSON.generate(request), chdir: app
        )
        parsed = JSON.parse(out.lines.reverse.find { |line| line.start_with?("RAILS_FORMAL_RESULT:") }.delete_prefix("RAILS_FORMAL_RESULT:")) if out.lines.any? { |line| line.start_with?("RAILS_FORMAL_RESULT:") }
        parsed ||= JSON.parse(err.lines.reverse.find { |line| line.start_with?("RAILS_FORMAL_RESULT:") }.delete_prefix("RAILS_FORMAL_RESULT:")) if err.lines.any? { |line| line.start_with?("RAILS_FORMAL_RESULT:") }
        parsed ||= { "status" => "unknown", "reason" => "rails_runner_failed", "diagnostic" => err.lines.last(8).join }
        parsed ||= { "status" => "unknown", "reason" => "missing_adapter_result" }
        parsed.merge(
          "exit_code" => process.exitstatus,
          "root" => File.basename(app),
          "manifest" => manifest,
          "adapter_sha256" => Digest::SHA256.hexdigest(RUNNER),
          "request_sha256" => Digest::SHA256.hexdigest(JSON.generate(request)),
          "stdout_sha256" => Digest::SHA256.hexdigest(out),
          "stderr_sha256" => Digest::SHA256.hexdigest(err),
          "runtime" => ruby_version
        )
      end
    rescue JSON::ParserError => error
      { "status" => "unknown", "reason" => "invalid_adapter_json", "exception" => error.class.name,
        "diagnostic" => error.message }
    rescue SystemCallError, ArgumentError => error
      { "status" => "unknown", "reason" => error.class.name, "message" => error.message }
    end

    def validate_adapter!(adapter, witness)
      raise ArgumentError, "witness_adapter must be an object" unless adapter.is_a?(Hash)
      raise ArgumentError, "witness_adapter.kind must be active_record_create" unless adapter["kind"] == "active_record_create"
      raise ArgumentError, "witness_adapter.model is invalid" unless adapter["model"].is_a?(String) &&
        adapter["model"].match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
      mapping = adapter.fetch("attribute_map", {})
      constants = adapter.fetch("attributes", {})
      raise ArgumentError, "witness_adapter.attribute_map must map attributes to variables" unless
        mapping.is_a?(Hash) && mapping.all? { |key, value| key.is_a?(String) && value.is_a?(String) }
      raise ArgumentError, "witness_adapter.attributes must map attributes to concrete values" unless
        constants.is_a?(Hash) && constants.all? { |key, _value| key.is_a?(String) }
      raise ArgumentError, "witness_adapter references an absent witness variable" unless
        (mapping.values - (witness.keys + Array(adapter["baseline_variables"]))).empty?
      raise ArgumentError, "witness_adapter must map at least one concrete attribute" if mapping.empty? && constants.empty?
      seeds = adapter.fetch("seed_records", [])
      raise ArgumentError, "witness_adapter.seed_records must be an array" unless seeds.is_a?(Array)
      seeds.each do |seed|
        raise ArgumentError, "seed record must specify a model and attributes" unless seed.is_a?(Hash) &&
          seed["model"].is_a?(String) && seed["model"].match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/) &&
          seed["attributes"].is_a?(Hash)
      end
    end
    private_class_method :validate_adapter!

    def validate_implementation!(implementation)
      raise ArgumentError, "implementation must be an object" unless implementation.is_a?(Hash)
      raise ArgumentError, "implementation file, class, and method are required" unless
        implementation["file"].is_a?(String) && File.file?(implementation["file"]) &&
        implementation["class"].is_a?(String) && implementation["class"].match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/) &&
        implementation["method"].is_a?(String) && implementation["method"].match?(/\A[a-z_]\w*[!?]?\z/) &&
        implementation["arguments"].is_a?(Array) && implementation["arguments"].all? { |name| name.is_a?(String) }
    end
    private_class_method :validate_implementation!

    def source_manifest(root)
      paths = ["Gemfile", "Gemfile.lock", "config/application.rb", "config/environment.rb", "db/schema.rb"]
      paths.concat(Dir.glob(File.join(root, "config/**/*.{rb,yml,yaml}")).map { |path| path.delete_prefix("#{root}/") })
      paths.concat(Dir.glob(File.join(root, "db/migrate/**/*.rb")).map { |path| path.delete_prefix("#{root}/") })
      %w[app lib].each do |directory|
        paths.concat(Dir.glob(File.join(root, directory, "**/*.rb")).map { |path| path.delete_prefix("#{root}/") })
      end
      return unless paths.all? { |path| File.file?(File.join(root, path)) }

      paths.uniq.sort.to_h { |path| [path, Digest::SHA256.file(File.join(root, path)).hexdigest] }
    end
    private_class_method :source_manifest

    def ruby_version
      output, status = Open3.capture2(RbConfig.ruby, "--version")
      status.success? ? output.strip : nil
    end
    private_class_method :ruby_version
  end
end
