# frozen_string_literal: true

require "json"
require "digest"
require "bigdecimal/util"
require "tmpdir"
require "fileutils"
require "open3"
require "rbconfig"
require "prism"
require_relative "validation_guard"
require_relative "before_validation_default"

module RailsFormal
  class ActiveRecordRuleReplay
    COMPARISONS = {
      greater_than: :>, greater_than_or_equal_to: :>=, less_than: :<,
      less_than_or_equal_to: :<=, equal_to: :==, other_than: :!=
    }.freeze

    REJECTION_OPERATORS = { greater_than: "<=", greater_than_or_equal_to: "<", less_than: ">=",
                            less_than_or_equal_to: ">", equal_to: "!=", other_than: "==" }.freeze
    LENGTH_COMPARISONS = { minimum: :>=, maximum: :<=, is: :== }.freeze
    ANCHORED_FORMAT_PREFIX_SOURCE = /\A\\A([A-Za-z0-9_-]+)\z/.freeze
    ANCHORED_FORMAT_SUFFIX_SOURCE = /\A([A-Za-z0-9_-]+)\\z\z/.freeze
    ANCHORED_FORMAT_EXACT_SOURCE = /\A\\A([A-Za-z0-9_-]+)\\z\z/.freeze
    MAX_PROBE_LENGTH = 4096
    MAX_CHOICES = 256
    NATIVE_EXTENSION_SUFFIXES = %w[.bundle .so .dylib].freeze
    BOOLEAN_FALSE_VALUES = [false, 0, "0", :"0", "f", :f, "F", :F, "false", :false,
                            "FALSE", :FALSE, "off", :off, "OFF", :OFF].freeze

    def initialize(model, attributes, database)
      @model = model
      @database = database
      @attributes = attributes
      self.class.check_database!(model, database)
      @rules = []
      @unsupported = []
      @guards = []
      @uniqueness = []
      @callback_transforms = []
    end

    def self.check_database!(model, database)
      config = model.connection_db_config
      unless config.adapter == "sqlite3" && File.expand_path(config.database) == File.expand_path(database)
        raise ArgumentError, "expected the disposable SQLite database"
      end
    end

    def self.loaded_native_extension_provenance(runtime)
      rows = $LOADED_FEATURES.filter_map do |feature|
        next unless NATIVE_EXTENSION_SUFFIXES.include?(File.extname(feature).downcase)

        resolved = if File.file?(feature)
                     feature
                   else
                     search_paths = $LOAD_PATH + RbConfig::CONFIG.values_at(
                       "archdir", "sitearchdir", "vendorarchdir", "rubylibdir", "sitelibdir", "vendorlibdir"
                     ).compact
                     search_paths.uniq.map { |directory| File.join(directory, feature) }
                                 .find { |path| File.file?(path) }
                   end
        unless resolved
          if runtime.dig("libruby", "status") == "bound"
            next({ "provider" => "ruby_runtime", "feature" => feature,
                   "runtime_executable_sha256" => runtime.fetch("sha256"),
                   "libruby_sha256" => runtime.dig("libruby", "sha256"), "status" => "embedded_in_runtime" })
          end

          next({ "provider" => "unresolved_runtime",
                 "feature" => (File.absolute_path(feature) == feature ? "absolute_native_extension" : feature),
                 "path_id_sha256" => Digest::SHA256.hexdigest(feature), "status" => "unresolved" })
        end

        absolute = File.realpath(resolved)
        File.open(absolute, "rb") do |file|
          before = file.stat
          bytes = file.read
          after = file.stat
          current_path = File.stat(absolute)
          stable = %i[dev ino size mtime ctime].all? do |field|
            before.public_send(field) == after.public_send(field)
          end
          same_path = current_path.ino == before.ino &&
                      (Gem.win_platform? ? before.ino != 0 : current_path.dev == before.dev)
          unless stable && same_path && bytes.bytesize == after.size
            raise ArgumentError, "loaded native extension changed while recording provenance"
          end

          gem = Gem.loaded_specs.values.find do |spec|
            absolute.start_with?(spec.full_gem_path + File::SEPARATOR)
          end
          if gem
            { "provider" => gem.full_name,
              "relative_path" => absolute.delete_prefix(gem.full_gem_path + File::SEPARATOR),
              "sha256" => Digest::SHA256.hexdigest(bytes), "bytes" => bytes.bytesize,
              "status" => "bound", "_absolute_path" => absolute }
          else
            { "provider" => "external_runtime",
              "path_id_sha256" => Digest::SHA256.hexdigest(absolute),
              "sha256" => Digest::SHA256.hexdigest(bytes), "bytes" => bytes.bytesize,
              "status" => "bound", "_absolute_path" => absolute }
          end
        end
      end
      rows.sort_by { |row| [row.fetch("provider"), row["relative_path"] || row["path_id_sha256"]] }
    end

    def self.runtime_executable_provenance
      absolute = File.realpath(RbConfig.ruby)
      executable = File.open(absolute, "rb") do |file|
        before = file.stat
        bytes = file.read
        after = file.stat
        current_path = File.stat(absolute)
        stable = %i[dev ino size mtime ctime].all? do |field|
          before.public_send(field) == after.public_send(field)
        end
        same_path = current_path.ino == before.ino &&
                    (Gem.win_platform? ? before.ino != 0 : current_path.dev == before.dev)
        raise ArgumentError, "Ruby runtime changed while recording provenance" unless stable && same_path && bytes.bytesize == after.size

        { "engine" => RUBY_ENGINE, "version" => RUBY_VERSION, "platform" => RUBY_PLATFORM,
          "sha256" => Digest::SHA256.hexdigest(bytes), "bytes" => bytes.bytesize }
      end
      library_name = RbConfig::CONFIG["LIBRUBY_SO"].to_s
      library_path = if !library_name.empty?
                       directories = [RbConfig::CONFIG.fetch("libdir")]
                       directories << RbConfig::CONFIG["bindir"] if Gem.win_platform? && RbConfig::CONFIG["bindir"]
                       directories.map { |dir| File.join(dir, library_name) }.find { |path| File.file?(path) }
                     end
      library = if library_path
                  path = File.realpath(library_path)
                  bytes = File.open(path, "rb") do |file|
                    before = file.stat
                    content = file.read
                    after = file.stat
                    current_path = File.stat(path)
                    stable = %i[dev ino size mtime ctime].all? do |field|
                      before.public_send(field) == after.public_send(field)
                    end
                    unless stable && current_path.ino == before.ino &&
                           (Gem.win_platform? ? before.ino != 0 : current_path.dev == before.dev) &&
                           content.bytesize == after.size
                      raise ArgumentError, "libruby changed while recording provenance"
                    end

                    content
                  end
                  { "status" => "bound", "sha256" => Digest::SHA256.hexdigest(bytes), "bytes" => bytes.bytesize }
                else
                  { "status" => "embedded_or_unknown" }
                end
      executable.merge("libruby" => library,
                       "_executable_path" => absolute,
                       "_libruby_path" => (File.realpath(library_path) if library_path))
    end

    def self.linked_native_dependency_provenance(consumers)
      return { "status" => "unsupported_platform", "dependencies" => [] } unless RUBY_PLATFORM.include?("darwin")

      dependencies = []
      paths = consumers.map(&:first).uniq
      consumer_digests = consumers.to_h
      output, _error, status = Open3.capture3("otool", "-L", *paths)
      return { "status" => "incomplete", "dependencies" => [] } unless status.success?

      current_consumer = nil
      output.each_line do |line|
        header = line.strip.delete_suffix(":")
        if consumer_digests.key?(header)
          current_consumer = header
          next
        end
        next unless current_consumer

        match = /\A\s+(.+?)(?: \(compatibility version ([^,]+), current version ([^)]+)\))?\s*\z/.match(line)
        next unless match

        install_name, compatibility, current = match.captures
        absolute = install_name.start_with?("/")
        system_path = absolute && (install_name.start_with?("/usr/lib/") || install_name.start_with?("/System/Library/"))
        consumer_path = current_consumer
        resolved_path = if absolute && !system_path && File.file?(install_name)
                          install_name
                        elsif install_name.start_with?("@loader_path/") &&
                              File.file?(File.expand_path(install_name.delete_prefix("@loader_path/"), File.dirname(consumer_path)))
                          File.expand_path(install_name.delete_prefix("@loader_path/"), File.dirname(consumer_path))
                        end
        content = if system_path
                    { "content_status" => "os_managed_not_content_bound" }
                  elsif resolved_path
                    real_path = File.realpath(resolved_path)
                    File.open(real_path, "rb") do |file|
                      before = file.stat
                      bytes = file.read
                      after = file.stat
                      current_path = File.stat(real_path)
                      stable = %i[dev ino size mtime ctime].all? do |field|
                        before.public_send(field) == after.public_send(field)
                      end
                      unless stable && current_path.ino == before.ino &&
                             (Gem.win_platform? ? before.ino != 0 : current_path.dev == before.dev) &&
                             bytes.bytesize == after.size
                        raise ArgumentError, "linked native dependency changed while recording provenance"
                      end

                      { "content_status" => "bound", "sha256" => Digest::SHA256.hexdigest(bytes),
                        "bytes" => bytes.bytesize }
                    end
                  else
                    { "content_status" => "unresolved_install_name" }
                  end
        row = {
          "consumer_sha256" => consumer_digests.fetch(current_consumer),
          "install_name" => if absolute && !system_path
                              File.basename(install_name)
                            else
                              install_name
                            end,
          "install_name_path_id_sha256" => (Digest::SHA256.hexdigest(install_name) if absolute && !system_path),
          "provider" => system_path ? "system" : (absolute ? "external" : "loader_relative"),
          "compatibility_version" => compatibility,
          "current_version" => current
        }.compact.merge(content)
        dependencies << row
      end
      dependencies = dependencies.uniq.sort_by do |row|
        [row.fetch("consumer_sha256"), row.fetch("install_name"), row.fetch("current_version", "")]
      end
      bound_count = dependencies.count { |row| row["content_status"] == "bound" }
      unbound_count = dependencies.length - bound_count
      status = if bound_count.positive? && unbound_count.positive?
                 "partial_content_bound"
               elsif bound_count.positive?
                 "content_bound"
               else
                 "identified_not_content_bound"
               end
      { "status" => status, "dependencies" => dependencies }
    rescue Errno::ENOENT
      { "status" => "inspection_tool_unavailable", "dependencies" => [] }
    end

    def self.boot!
      environment = File.expand_path("config/environment.rb")
      if File.file?(environment)
        require environment
        application = if defined?(Rails) && Rails.respond_to?(:application)
                        Rails.application
                      end
        return "rails_environment" if application && application.respond_to?(:initialized?) && application.initialized?

        return "active_record_environment"
      end

      require "active_record"
      ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
      model_dir = File.expand_path("app/models")
      raise ArgumentError, "missing config/environment.rb and app/models" unless File.directory?(model_dir)

      files = Dir.glob(File.join(model_dir, "**", "*.rb")).sort
      abstract, rest = files.partition { |path| File.basename(path) == "application_record.rb" }
      (abstract + rest).each { |path| require path }
      "active_record_models"
    end

    def self.run_app(database, name, result)
      boot_mode = boot!
      check_database!(ActiveRecord::Base, database)
      prepare_schema!
      if name.empty?
        report = discover(database)
      else
        model = name.split("::").reduce(Object) { |scope, part| scope.const_get(part, false) }
        raise ArgumentError, "expected an ActiveRecord model" unless model.is_a?(Class) && model < ActiveRecord::Base

        report = new(model, JSON.parse(STDIN.read), database).run
      end
      runtime = runtime_executable_provenance
      native_extensions = loaded_native_extension_provenance(runtime)
      consumers = native_extensions.filter_map do |extension|
        path = extension.delete("_absolute_path")
        [path, extension.fetch("sha256")] if path
      end
      consumers << [runtime.fetch("_executable_path"), runtime.fetch("sha256")]
      consumers << [runtime.fetch("_libruby_path"), runtime.dig("libruby", "sha256")] if runtime["_libruby_path"]
      linked_dependencies = linked_native_dependency_provenance(consumers)
      runtime.delete("_executable_path")
      runtime.delete("_libruby_path")
      report = report.merge(
        "boot_mode" => boot_mode,
        "runtime_executable" => runtime,
        "runtime_native_extensions" => native_extensions,
        "runtime_native_extension_status" => native_extensions.any? do |row|
          !%w[bound embedded_in_runtime].include?(row["status"])
        end ? "incomplete" : "bound",
        "native_linked_system_libraries_status" => linked_dependencies.fetch("status"),
        "native_linked_dependencies" => linked_dependencies.fetch("dependencies")
      )
      if Array(report["runtime_observed_callbacks"]).any?
        report["limitations"] = Array(report["limitations"]) + [
          "Callback source was not interpreted; synchronous database effects were compared only on the recorded update probes. External I/O and unobserved inputs remain unverified."
        ]
      end
      if boot_mode == "active_record_models"
        report["application_verification"] = "incomplete"
        report["status"] = "incomplete" if report["status"] == "matched_on_probes"
        report["limitations"] = Array(report["limitations"]) + [
          "ActiveRecord models were loaded without config/environment.rb.",
          "Controllers, jobs, initializers and non-model Rails callbacks were not verified."
        ]
      elsif boot_mode == "active_record_environment"
        report["application_verification"] = "incomplete"
        report["limitations"] = Array(report["limitations"]) + [
          "config/environment.rb did not initialize a Rails application; only ActiveRecord model probes were run.",
          "Controllers, routes, jobs, initializers and non-model Rails callbacks were not verified."
        ]
      else
        requests = replay_requests
        report["request_replay"] = requests if requests
        jobs = Dir.glob("app/jobs/**/*.rb")
        job_replay = replay_jobs
        report["job_replay"] = job_replay if job_replay
        callback_domains_verified = callback_probe_domains_exhaustive?(report)
        verified = report["status"] == "matched_on_probes" && callback_domains_verified &&
                   (requests.nil? || requests["status"] == "matched_on_probes") &&
                   (jobs.empty? || (job_replay && job_replay["status"] == "matched_on_probes"))
        report["application_verification"] = verified ? report["status"] : "incomplete"
        unless verified
          report["limitations"] = Array(report["limitations"]) + [
            "Unauthenticated route probes are observations. Application verification requires compared authenticated probes for every routed controller action.",
            ("Jobs were present without a compared job specification." unless jobs.empty? || (job_replay && job_replay["status"] == "matched_on_probes")),
            ("Controllers were present without a compared request specification." unless requests && requests["status"] == "matched_on_probes"),
            ("Callback input domains were not exhaustive." unless callback_domains_verified)
          ].compact
        end
      end
      File.write(result, JSON.generate(report))
    end

    # App-level verification must not promote bounded model callback probes to
    # an application verification claim. Models without callbacks need no such
    # coverage; every declared transform otherwise needs complete raw-input
    # coverage, not only a finite sample.
    def self.callback_probe_domains_exhaustive?(report)
      models = report["kind"] == "active_record_application_replay" ? Array(report["models"]) : [report]
      models.all? do |model|
        next false if Array(model["runtime_observed_callbacks"]).any?

        transforms = Array(model["callback_transforms"])
        next true if transforms.empty?

        coverage = Array(model["callback_probe_coverage"])
        transforms.all? do |transform|
          rows = coverage.select do |candidate|
            candidate.is_a?(Hash) && candidate["attribute"] == transform["attribute"]
          end
          row = rows.first
          next false unless rows.one? && row["kind"] == transform["kind"]

          # Raw Ruby inputs are open ended, so finite probes cannot prove that
          # domain. A boolean database column has two persisted states, while
          # the callback also handles nil before persistence. Require replay
          # evidence for all three Option Bool states and their exact outputs.
          transform["kind"] == "default_if_falsey" &&
            [true, false].include?(transform["value"]) &&
            row["typed_state_domain_exhaustive"] == true &&
            row["typed_state_domain"] == %w[false true] &&
            Array(row["typed_state_values_observed"]).sort == %w[false true] &&
            [nil, false, true].all? do |state|
              expected = state == true ? true : transform["value"]
              probe_source = transform["chain"] == "before_update" ? "callback_update_probes" : "callback_probes"
              probes = Array(model[probe_source]).select do |candidate|
                candidate.is_a?(Hash) && candidate["attribute"] == transform["attribute"] &&
                  candidate["input"] == state
              end
              probe = probes.first
              probes.one? && probe["saved"] == true && probe["rolled_back"] == true &&
                probe["callback_transforms_match"] == true &&
                probe["predicted_callback_value"] == expected &&
                probe.dig("callback_transforms", transform["attribute"]) == expected
            end
        end
      end
    rescue StandardError
      false
    end

    def self.replay_requests
      return unless defined?(Rails) && Rails.respond_to?(:application) && Rails.application

      begin
        require "rack/mock"
      rescue LoadError
        return { "status" => "incomplete", "reason" => "rack_unavailable", "probes" => [] }
      end

      Dir.glob("app/controllers/**/*.rb").sort.each { |path| require File.expand_path(path) }
      Dir.glob("app/jobs/**/*.rb").sort.each { |path| require File.expand_path(path) }
      request_database_frame
      if defined?(ApplicationController)
        ApplicationController.class_eval do
          alias_method :__ruby_lemma_host_current_user, :current_user unless method_defined?(:__ruby_lemma_host_current_user)
          def current_user
            __ruby_lemma_host_current_user
          rescue NotImplementedError
            request.env["example.current_user"]
          end
        end
      end
      routes = Rails.application.routes.routes.filter_map do |route|
        verb = route.verb.to_s.gsub(/[^A-Z|]/, "")
        next if verb.empty?

        path = route.path.spec.to_s.sub("(.:format)", "")
        { "verb" => verb.split("|").first, "path" => path, "name" => route.name }
      end
      return { "status" => "incomplete", "reason" => "no_routes", "probes" => [] } if routes.empty?

      probes = routes.map do |route|
        path = route["path"].gsub(/:([A-Za-z_]\w*)/, "1")
        env = Rack::MockRequest.env_for(path, method: route["verb"])
        env["example.current_user"] = nil
        status, _headers, body = Rails.application.call(env)
        body.close if body.respond_to?(:close)
        { "verb" => route["verb"], "path" => path, "status" => status.to_i, "authenticated" => false }
      rescue StandardError => e
        { "verb" => route["verb"], "path" => route["path"], "status" => "unknown", "exception" => e.class.name }
      end
      crashed = probes.any? { |probe| probe["status"] == "unknown" || probe["status"].to_i >= 500 }
      authenticated = replay_request_probes || replay_authenticated_leave || replay_authenticated_approval
      unrouted = unrouted_controller_actions
      action_coverage = request_action_coverage(
        authenticated ? authenticated["probes"] : [],
        requirements: authenticated && authenticated["coverage_requirements"],
        require_declaration: authenticated && authenticated["source"] == "rails_formal_request_probes.json"
      )
      compared = authenticated && authenticated["status"] == "matched_on_probes" &&
                 action_coverage["complete"] && unrouted.empty?
      authenticated_report = if authenticated
                               authenticated.reject { |key, _| key == "coverage_requirements" }.merge(
                                 "probes" => Array(authenticated["probes"]).map do |probe|
                                   probe.reject { |key, _| key == "_coverage_context" }
                                 end
                               )
                             end
      status = if crashed || (authenticated && authenticated["status"] == "counterexample")
                 "counterexample"
               elsif authenticated && authenticated["status"] == "unknown"
                 "unknown"
               elsif compared
                 "matched_on_probes"
               elsif authenticated && authenticated["status"] == "matched_on_probes"
                 "incomplete"
               else
                 "observed"
               end
      { "status" => status, "probes" => probes, "authenticated_replay" => authenticated_report,
        "unrouted_actions" => unrouted, "action_coverage" => action_coverage,
        "normative_approved" => false }
    rescue StandardError => e
      { "status" => "unknown", "exception" => e.class.name, "probes" => [],
        "authenticated_replay" => nil, "unrouted_actions" => [],
        "action_coverage" => { "complete" => false, "exception" => e.class.name },
        "normative_approved" => false }
    end

    # A passing sample cannot stand in for a routed controller action that the
    # spec never exercised, including actions supplied by engines or initializers.
    def self.request_action_coverage(probes, requirements: nil, require_declaration: false)
      routes = Rails.application.routes.routes.to_a
      required = routes.filter_map do |route|
        controller = route.defaults[:controller]
        action = route.defaults[:action]
        if controller && action
          "#{controller}##{action}"
        else
          route_coverage_key(route, routes.index(route))
        end
      end.uniq.sort
      required_route_methods = routes.flat_map do |route|
        controller = route.defaults[:controller]
        action = route.defaults[:action]
        route_key = controller && action ? "#{controller}##{action}" : route_coverage_key(route, routes.index(route))

        verbs = route_verbs(route)
        verbs = ["*"] if verbs.empty?
        verbs.map do |verb|
          { "action" => route_key, "verb" => verb, "path" => route.path.spec.to_s,
            "constraints" => route_constraint_signature(route) }
        end
      end.uniq.sort_by do |entry|
        [entry.fetch("action"), entry.fetch("verb"), entry.fetch("path"), JSON.generate(entry.fetch("constraints"))]
      end
      probe_actions = Array(probes).filter_map do |probe|
        next unless probe["verb"] && probe["path"]

        # Rails dispatches the first matching route. Count only that route so a
        # request cannot claim coverage for a later, shadowed constraint variant.
        route = selected_route_for_probe(routes, probe)
        next unless route

        context = probe["_coverage_context"] || {}
        controller = route.defaults[:controller]
        action_name = route.defaults[:action]
        action = if controller && action_name
                   "#{controller}##{action_name}"
                 else
                   route_coverage_key(route, routes.index(route))
                 end
        { "action" => action,
          "route_verb" => probe["verb"],
          "route_paths" => [{ "action" => action, "verb" => probe["verb"], "path" => route.path.spec.to_s,
                              "constraints" => route_constraint_signature(route) }],
          "scenario" => probe["scenario"] || "observed_probe", "verb" => probe["verb"],
          "path" => probe["path"], "context" => context, "matched" => probe["matched"] }
      rescue ActionController::RoutingError, ArgumentError
        nil
      end
      covered = probe_actions.map { |probe| probe["action"] }.uniq.sort
      missing = required - covered
      covered_route_methods = probe_actions.flat_map { |probe| probe.fetch("route_paths") }.uniq
      missing_route_methods = required_route_methods.reject do |required_method|
        covered_route_methods.any? do |covered_method|
          required_method.fetch("action") == covered_method.fetch("action") &&
            required_method.fetch("path") == covered_method.fetch("path") &&
            required_method.fetch("constraints") == covered_method.fetch("constraints") &&
            (required_method.fetch("verb") == "*" || required_method.fetch("verb") == covered_method.fetch("verb"))
        end
      end
      malformed_requirements = require_declaration && !requirements.is_a?(Hash)
      requirements = requirements.is_a?(Hash) ? requirements : {}
      invalid_actions = requirements.keys - required
      missing_declarations = require_declaration ? required - requirements.keys : []
      missing_scenarios = requirements.each_with_object({}) do |(action, scenarios), result|
        unless scenarios.is_a?(Array) && scenarios.any?
          result[action] = ["invalid_or_empty_scenario_requirements"]
          next
        end

        absent = []
        scenarios.each_with_index do |scenario, index|
          valid = scenario.is_a?(Hash) && scenario["scenario"].is_a?(String) && !scenario["scenario"].empty? &&
                  scenario["verb"].is_a?(String) && scenario["path"].is_a?(String) &&
                  scenario["expected_status"].is_a?(Integer) &&
                  (scenario["expected_body"].nil? || scenario["expected_body"].is_a?(Hash)) &&
                  (scenario["host"].nil? || scenario["host"].is_a?(String)) &&
                  [true, false].include?(scenario["authenticated"]) && scenario["params"].is_a?(Hash) &&
                  (scenario["authenticated"] ? scenario["principal"].is_a?(Hash) && scenario["principal"].any? : scenario["principal"].nil?) &&
                  valid_expected_request_state?(scenario["expected_state"]) &&
                  valid_expected_enqueued_jobs?(scenario.fetch("expected_enqueued_jobs", []))
          unless valid
            absent << { "scenario" => scenario.is_a?(Hash) ? scenario["scenario"] : nil,
                        "reason" => "invalid_scenario_requirement", "index" => index }
            next
          end

          matching_probe = probe_actions.find do |probe|
            next false unless probe["action"] == action

            context = probe["context"]
            principal_matches = scenario["principal"].nil? ||
                                scenario["principal"].all? { |key, value| context.dig("principal", key) == value }
            probe["scenario"] == scenario["scenario"] && probe["verb"] == scenario["verb"] &&
              probe["path"] == scenario["path"] && context["host"] == scenario["host"] &&
              context["authenticated"] == scenario["authenticated"] &&
              context["params"] == scenario["params"] && context["expected_state"] == scenario["expected_state"] &&
              context["expected_enqueued_jobs"] == scenario.fetch("expected_enqueued_jobs", []) &&
              principal_matches
          end
          unless matching_probe
            absent << { "scenario" => scenario["scenario"], "reason" => "not_exercised" }
            next
          end

          context = matching_probe.fetch("context")
          unless context["expected_status"] == scenario["expected_status"] &&
                 context["expected_body"] == scenario["expected_body"]
            absent << { "scenario" => scenario["scenario"], "reason" => "expected_outcome_mismatch" }
          end
        end
        result[action] = absent unless absent.empty?
      end
      { "required_actions" => required, "covered_actions" => covered,
        "missing_actions" => missing,
        "required_scenarios" => requirements.transform_values do |scenarios|
          Array(scenarios).filter_map { |scenario| scenario["scenario"] if scenario.is_a?(Hash) }
        end,
        "missing_scenarios" => missing_scenarios, "invalid_requirement_actions" => invalid_actions,
        "missing_requirement_actions" => missing_declarations,
        "coverage_declaration_required" => require_declaration,
        "coverage_declaration_missing" => malformed_requirements,
        "scenario_observations" => probe_actions.map do |probe|
          { "action" => probe["action"], "scenario" => probe["scenario"],
            "verb" => probe["verb"], "path" => probe["path"],
            "authenticated" => probe.dig("context", "authenticated"),
            "matched" => probe["matched"] }
        end,
        "required_route_methods" => required_route_methods,
        "covered_route_methods" => covered_route_methods.sort_by { |entry| [entry.fetch("action"), entry.fetch("verb"), entry.fetch("path")] },
        "missing_route_methods" => missing_route_methods,
        "complete" => required.any? && missing.empty? && missing_route_methods.empty? && missing_scenarios.empty? &&
                      invalid_actions.empty? && missing_declarations.empty? && !malformed_requirements }
    rescue StandardError => e
      { "required_actions" => [], "covered_actions" => [], "missing_actions" => [],
        "complete" => false, "exception" => e.class.name }
    end

    def self.route_verbs(route)
      verbs = route.verb.to_s.gsub(/[^A-Z|]/, "").split("|")
      verbs << "HEAD" if verbs.include?("GET") && !verbs.include?("HEAD")
      verbs
    end

    def self.route_coverage_key(route, index)
      "route[#{index}]:#{route.path.spec}"
    end

    def self.route_constraint_signature(route)
      route.constraints.sort_by { |key, _value| key.to_s }.to_h do |key, value|
        serialized = case value
                     when String, Integer, Float, TrueClass, FalseClass, NilClass
                       value
                     when Symbol
                       value.to_s
                     when Regexp
                       { "regexp" => value.source, "options" => value.options }
                     else
                       { "type" => value.class.name, "inspect" => value.inspect }
                     end
        [key.to_s, serialized]
      end
    end

    def self.selected_route_for_probe(routes, probe)
      routes.sort_by(&:precedence).find { |route| route_matches_probe?(route, probe) }
    rescue ActionController::RoutingError, ArgumentError
      nil
    end

    def self.route_matches_probe?(route, probe)
      verbs = route_verbs(route)
      return false unless verbs.empty? || verbs.include?(probe["verb"])

      method = if probe["verb"] == "HEAD" && route.verb.to_s == "GET"
                 "GET"
               else
                 probe["verb"]
               end
      path = probe.fetch("path").split("?", 2).first
      return false unless route.path.match(path)

      env = Rack::MockRequest.env_for(path, method: method)
      host = probe["host"] || probe.dig("_coverage_context", "host")
      env["HTTP_HOST"] = host if host
      request = ActionDispatch::Request.new(env)
      constraints = route.constraints
      return false unless constraints.keys.all? { |key| key.to_sym == :host } || route.matches?(request)

      constraints.all? do |key, expected|
        next true unless key.to_sym == :host

        actual = host || request.host
        case expected
        when Regexp then expected.match?(actual)
        else expected.to_s == actual
        end
      end
    end

    def self.unrouted_controller_actions
      routed = Rails.application.routes.routes.filter_map do |route|
        controller = route.defaults[:controller]
        action = route.defaults[:action]
        "#{controller}##{action}" if controller && action
      end
      Dir.glob("app/controllers/**/*_controller.rb").sort.flat_map do |path|
        require File.expand_path(path)
        controller_path = path.delete_prefix("app/controllers/").delete_suffix(".rb")
        next [] unless controller_path.end_with?("_controller")

        klass_name = ActiveSupport::Inflector.camelize(controller_path)
        next [] if klass_name == "ApplicationController"
        next [] unless Object.const_defined?(klass_name)

        klass = Object.const_get(klass_name)
        next [] unless klass.is_a?(Class) && klass < ActionController::Metal

        controller = controller_path.delete_suffix("_controller")
        klass.public_instance_methods(false).map { |action| "#{controller}##{action}" }
      end.reject { |name| routed.include?(name) }.uniq.sort
    rescue StandardError => e
      # A failed controller scan is not evidence that the application has no
      # unrouted actions. Keep a non-empty marker so callers cannot certify
      # route coverage after discovery itself failed.
      ["<scan_failed:#{e.class.name}>"]
    end

    def self.replay_request_probes
      path = File.expand_path("rails_formal_request_probes.json")
      return unless File.file?(path)

      spec = JSON.parse(File.read(path))
      Array(spec["seeds"]).each do |seed|
        Object.const_get(seed.fetch("model")).create!(seed.fetch("attributes"))
      end
      probes = Array(spec["probes"]).map do |probe|
        user = probe["user"]
        if user && spec["user_model"]
          klass = Object.const_get(spec["user_model"])
          user = klass.find_by(user)
        end
        params = probe["params"] || {}
        principal = if user.is_a?(Hash)
                      user.transform_keys(&:to_s)
                    elsif user.respond_to?(:attributes)
                      user.attributes.transform_keys(&:to_s)
                    end
        context = { "authenticated" => !user.nil?, "principal" => principal,
                    "params" => params, "expected_state" => probe["expected_state"],
                    "expected_status" => probe["expected_status"], "expected_body" => probe["expected_body"],
                    "expected_enqueued_jobs" => probe.fetch("expected_enqueued_jobs", []),
                    "host" => probe["host"] }
        authenticated_probe(probe.fetch("verb"), probe.fetch("path"), params, user,
                            expected_status: probe.fetch("expected_status"),
                            expected_body: probe["expected_body"],
                            expected_state: probe["expected_state"], label: probe.fetch("label"),
                            expected_enqueued_jobs: probe.fetch("expected_enqueued_jobs", []),
                            host: probe["host"]).merge(
                              "scenario" => probe["scenario"], "_coverage_context" => context
                            )
      end
      matched = probes.any? && probes.all? { |probe| probe["matched"] == true }
      unknown = probes.any? { |probe| probe["status"] == "unknown" }
      status = if unknown then "unknown" elsif matched then "matched_on_probes" else "counterexample" end
      { "status" => status,
        "probes" => probes, "coverage_requirements" => spec["coverage"],
        "normative_approved" => false, "source" => "rails_formal_request_probes.json" }
    rescue StandardError => e
      { "status" => "unknown", "exception" => e.class.name, "probes" => [], "normative_approved" => false }
    end

    def self.replay_authenticated_leave
      return unless defined?(EmployeeRecord) && defined?(LeaveRequestRecord)
      return unless defined?(Rails) && Rails.application

      paths = Rails.application.routes.routes.map { |route| route.path.spec.to_s }
      return unless paths.any? { |path| path.include?("/leave/requests") }

      member = EmployeeRecord.create!(name: "Member", role_kind: "member", department: "eng",
                                      tenure_months: 12, annual_leave_total: 4, leave_used: 0)
      manager = EmployeeRecord.create!(name: "Manager", role_kind: "manager", department: "eng",
                                       tenure_months: 60, annual_leave_total: 20, leave_used: 0)
      foreign = EmployeeRecord.create!(name: "Foreign manager", role_kind: "manager", department: "finance",
                                       tenure_months: 60, annual_leave_total: 20, leave_used: 0)
      probes = []
      seed_balance_employees(member, manager, foreign)
      if Rails.application.routes.routes.any? { |route| route.path.spec.to_s.include?("/leave/balance") }
        probes << authenticated_probe("GET", "/leave/balance", { employee_id: member.id }, nil,
                                      expected_status: 401, label: "unauthenticated_balance")
        probes << authenticated_probe("GET", "/leave/balance", { employee_id: member.id }, member,
                                      expected_status: 200,
                                      expected_body: { "remaining_days" => 3, "carryover_days" => 3 },
                                      label: "member_balance")
        probes << authenticated_probe("GET", "/leave/balance", { employee_id: member.id }, manager,
                                      expected_status: 200,
                                      expected_body: { "remaining_days" => 3, "carryover_days" => 3 },
                                      label: "manager_view_balance")
        probes << authenticated_probe("GET", "/leave/balance", { employee_id: member.id }, foreign,
                                      expected_status: 404, label: "foreign_view_balance")
        [
          ["unauthenticated_balance_head", nil, 401],
          ["member_balance_head", member, 200],
          ["manager_view_balance_head", manager, 200],
          ["foreign_view_balance_head", foreign, 404]
        ].each do |label, user, expected_status|
          probes << authenticated_probe("HEAD", "/leave/balance", { employee_id: member.id }, user,
                                        expected_status: expected_status, label: label)
        end
      end
      probes << authenticated_probe("POST", "/leave/requests",
                                    { employee_id: member.id, requested_days: 1 }, nil,
                                    expected_status: 401, label: "unauthenticated_create")
      created = authenticated_probe("POST", "/leave/requests",
                                    { employee_id: member.id, requested_days: 1 }, member,
                                    expected_status: 201, expected_body: { "status" => "pending" },
                                    label: "member_create")
      probes << created
      request_id = created.dig("body", "request_id")
      if request_id
        probes << authenticated_probe("POST", "/leave/requests/#{request_id}/approve", {}, member,
                                      expected_status: 403, label: "owner_self_approval")
        probes << authenticated_probe("POST", "/leave/requests/#{request_id}/approve", {}, foreign,
                                      expected_status: 403, label: "cross_department_approval")
        probes << authenticated_probe("POST", "/leave/requests/#{request_id}/approve", {}, manager,
                                      expected_status: 200, expected_body: { "leave_used" => 1 },
                                      label: "manager_approval")
        probes << authenticated_probe("POST", "/leave/requests/#{request_id}/approve", {}, manager,
                                      expected_status: 200, expected_body: { "leave_used" => 1, "replayed" => true },
                                      label: "manager_approval_retry")
        used = member.reload.leave_used
        probes << { "label" => "leave_used_after_retry", "expected" => 1, "observed" => used,
                    "matched" => used == 1 }
      end
      probes.concat(replay_authenticated_memory_leave(member, manager, foreign))
      probes.concat(replay_authenticated_payroll_and_documents(member, manager, foreign))
      matched = probes.any? && probes.all? { |probe| probe["matched"] == true }
      { "status" => matched ? "matched_on_probes" : "counterexample",
        "probes" => probes, "normative_approved" => false }
    rescue StandardError => e
      { "status" => "unknown", "exception" => e.class.name, "probes" => [], "normative_approved" => false }
    end

    def self.replay_authenticated_memory_leave(member, manager, foreign)
      paths = Rails.application.routes.routes.map { |route| route.path.spec.to_s }
      return [] unless paths.any? { |path| path.include?("/leave/pending") }
      return [] unless defined?(Employee) && defined?(LeaveRequest)

      Employee.reset_store! if Employee.respond_to?(:reset_store!)
      LeaveRequest.reset_store! if LeaveRequest.respond_to?(:reset_store!)
      [member, manager, foreign].each do |record|
        Employee.new(
          id: record.id, name: record.name, role_kind: record.role_kind.to_sym,
          department: record.department, tenure_months: record.tenure_months,
          annual_leave_total: 4, leave_used: 1
        )
      end
      owner = Employee.find(member.id)
      probes = []
      probes << authenticated_probe("POST", "/leave/pending",
                                    { employee_id: member.id, requested_days: 1 }, nil,
                                    expected_status: 401, label: "memory_unauthenticated_create")
      probes << authenticated_probe("POST", "/leave/pending",
                                    { employee_id: member.id, requested_days: 1 }, manager,
                                    expected_status: 403, label: "memory_manager_create")
      probes << authenticated_probe("POST", "/leave/pending",
                                    { employee_id: member.id, requested_days: 9 }, member,
                                    expected_status: 422, expected_body: { "status" => "rejected" },
                                    label: "memory_over_balance_create")
      created = authenticated_probe("POST", "/leave/pending",
                                    { employee_id: member.id, requested_days: 1 }, member,
                                    expected_status: 201, expected_body: { "status" => "pending" },
                                    label: "memory_member_create")
      probes << created
      request_id = created.dig("body", "request_id")
      if request_id
        probes << authenticated_probe("POST", "/leave/pending/#{request_id}/approve", {}, member,
                                      expected_status: 403, label: "memory_owner_self_approval")
        probes << authenticated_probe("POST", "/leave/pending/#{request_id}/approve", {}, foreign,
                                      expected_status: 404, label: "memory_cross_department_approval")
        probes << authenticated_probe("POST", "/leave/pending/#{request_id}/approve", {}, manager,
                                      expected_status: 200, expected_body: { "leave_used" => 2 },
                                      label: "memory_manager_approval")
        probes << authenticated_probe("POST", "/leave/pending/#{request_id}/approve", {}, manager,
                                      expected_status: 200, expected_body: { "leave_used" => 2 },
                                      label: "memory_manager_approval_retry")
        used = owner.leave_used
        probes << { "label" => "memory_leave_used_after_retry", "expected" => 2, "observed" => used,
                    "matched" => used == 2 }
      end
      probes
    end

    def self.replay_authenticated_payroll_and_documents(member, manager, foreign)
      paths = Rails.application.routes.routes.map { |route| route.path.spec.to_s }
      probes = []
      if paths.any? { |path| path.include?("/payroll/calculate") } && defined?(Employee)
        Employee.reset_store! if Employee.respond_to?(:reset_store!)
        Employee.new(
          id: 20, name: "Payroll target", role_kind: :member, department: "eng",
          tenure_months: 12, annual_leave_total: 4, leave_used: 0,
          employment_kind: :part_time, base_monthly: 120_000, hourly_rate: 2_500, overtime_rate: 3_000
        )
        probes << authenticated_probe("POST", "/payroll/calculate",
                                      { employee_id: 20, overtime_hours: 10, deduction: 15_000, tax_percent: 0 },
                                      nil, expected_status: 401, label: "unauthenticated_payroll")
        probes << authenticated_probe("POST", "/payroll/calculate",
                                      { employee_id: 20, overtime_hours: 10, deduction: 15_000, tax_percent: 0 },
                                      member, expected_status: 403, label: "member_payroll")
        probes << authenticated_probe("POST", "/payroll/calculate",
                                      { employee_id: 20, overtime_hours: 10, deduction: 15_000, tax_percent: 0 },
                                      manager, expected_status: 403, label: "eng_manager_payroll")
        probes << authenticated_probe("POST", "/payroll/calculate",
                                      { employee_id: 20, overtime_hours: 10, deduction: 15_000, tax_percent: 0 },
                                      foreign, expected_status: 200,
                                      expected_body: { "gross_pay" => 145_000, "tax_amount" => 29_000, "net_pay" => 101_000 },
                                      label: "finance_manager_payroll")
      end
      if paths.any? { |path| path.include?("/documents/perform") } && defined?(Document)
        Document.reset_store! if Document.respond_to?(:reset_store!)
        Document.new(id: 10, title: "Q4 Budget", department: "finance", archived: false,
                     approval_limit: 500_000, amount: 300_000)
        Document.new(id: 12, title: "Big Purchase", department: "finance", archived: false,
                     approval_limit: 500_000, amount: 600_000)
        finance_member = EmployeeRecord.create!(name: "Finance member", role_kind: "member", department: "finance",
                                                tenure_months: 12, annual_leave_total: 4, leave_used: 0)
        probes << authenticated_probe("POST", "/documents/perform",
                                      { document_id: 10, action_type: "read" }, nil,
                                      expected_status: 401, label: "unauthenticated_document")
        probes << authenticated_probe("POST", "/documents/perform",
                                      { document_id: 10, action_type: "read" }, finance_member,
                                      expected_status: 200, expected_body: { "allowed" => true },
                                      label: "finance_member_read_document")
        probes << authenticated_probe("POST", "/documents/perform",
                                      { document_id: 10, action_type: "read" }, member,
                                      expected_status: 404, label: "eng_member_read_document")
        probes << authenticated_probe("POST", "/documents/perform",
                                      { document_id: 10, action_type: "approve" }, foreign,
                                      expected_status: 200, expected_body: { "allowed" => true },
                                      label: "finance_manager_approve_document")
        probes << authenticated_probe("POST", "/documents/perform",
                                      { document_id: 12, action_type: "approve" }, foreign,
                                      expected_status: 403, expected_body: { "allowed" => false },
                                      label: "finance_manager_over_limit_document")
      end
      probes
    end

    def self.replay_authenticated_approval
      return unless defined?(ApprovalRequest) && defined?(User) && defined?(ApprovalPolicy)
      return unless defined?(Rails) && Rails.application

      paths = Rails.application.routes.routes.map { |route| route.path.spec.to_s }
      return unless paths.any? { |path| path.include?("/requests") } && paths.any? { |path| path.include?("/syncs") }

      member = User.create!(tenant_key: "tenant_a", role: "member", name: "Member A")
      manager = User.create!(tenant_key: "tenant_a", role: "manager", name: "Manager A")
      foreign_member = User.create!(tenant_key: "tenant_b", role: "member", name: "Member B")
      foreign_manager = User.create!(tenant_key: "tenant_b", role: "manager", name: "Manager B")
      probes = []
      probes << authenticated_probe("POST", "/requests", { tenant_key: "tenant_a", amount: 100 }, nil,
                                    expected_status: 401, label: "consumer_unauthenticated_create")
      created = authenticated_probe("POST", "/requests", { tenant_key: "tenant_a", amount: 100 }, member,
                                    expected_status: 201, expected_body: { "status" => "pending" },
                                    label: "consumer_member_create")
      probes << created
      probes << authenticated_probe("POST", "/requests", { tenant_key: "tenant_a", amount: 1001 }, member,
                                    expected_status: 422, label: "consumer_over_limit_create")
      probes << authenticated_probe("POST", "/requests", { tenant_key: "tenant_a", amount: 100 }, manager,
                                    expected_status: 403, label: "consumer_manager_create")
      probes << authenticated_probe("POST", "/requests", { tenant_key: "tenant_a", amount: 100 }, foreign_member,
                                    expected_status: 403, label: "consumer_cross_tenant_create")
      request_id = created.dig("body", "request_id")
      pending = ApprovalRequest.create!(tenant_key: "tenant_a", requester_id: member.id, amount: 50,
                                        status: "pending", approved_by_id: nil)
      self_request = ApprovalRequest.create!(tenant_key: "tenant_a", requester_id: manager.id, amount: 40,
                                             status: "pending", approved_by_id: nil)
      if request_id
        probes << authenticated_probe("POST", "/requests/#{request_id}/approve", {}, member,
                                      expected_status: 403, label: "consumer_member_approve")
        probes << authenticated_probe("POST", "/requests/#{request_id}/approve", {}, foreign_manager,
                                      expected_status: 403, label: "consumer_foreign_manager_approve")
        probes << authenticated_probe("POST", "/requests/#{self_request.id}/approve", {}, manager,
                                      expected_status: 403, label: "consumer_self_approve")
        probes << authenticated_probe("POST", "/syncs", { request_id: pending.id }, manager,
                                      expected_status: 409, label: "consumer_sync_pending")
        probes << authenticated_probe("POST", "/requests/#{request_id}/approve", {}, manager,
                                      expected_status: 200, expected_body: { "status" => "approved", "replayed" => false },
                                      label: "consumer_manager_approve")
        probes << authenticated_probe("POST", "/requests/#{request_id}/approve", {}, manager,
                                      expected_status: 200, expected_body: { "status" => "approved", "replayed" => true },
                                      label: "consumer_manager_approve_retry")
        probes << authenticated_probe("POST", "/syncs", { request_id: request_id }, manager,
                                      expected_status: 200, expected_body: { "status" => "synced", "replayed" => false },
                                      label: "consumer_sync_approved")
        probes << authenticated_probe("POST", "/syncs", { request_id: request_id }, manager,
                                      expected_status: 200, expected_body: { "status" => "synced", "replayed" => true },
                                      label: "consumer_sync_retry")
      end
      matched = probes.any? && probes.all? { |probe| probe["matched"] == true }
      { "status" => matched ? "matched_on_probes" : "counterexample",
        "probes" => probes, "normative_approved" => false }
    rescue StandardError => e
      { "status" => "unknown", "exception" => e.class.name, "probes" => [], "normative_approved" => false }
    end

    def self.replay_jobs
      files = Dir.glob("app/jobs/**/*.rb").sort
      return if files.empty?

      files.each { |path| require File.expand_path(path) }
      probed = replay_job_probes
      return probed if probed

      unless files.map { |path| File.basename(path) } == ["sync_job.rb"] && defined?(SyncJob) && defined?(ApprovalRequest) && defined?(User)
        return { "status" => "incomplete", "reason" => "jobs_without_compared_specification",
                 "probes" => [], "normative_approved" => false }
      end

      member = User.find_by(tenant_key: "tenant_a", role: "member") ||
               User.create!(tenant_key: "tenant_a", role: "member", name: "Job member")
      manager = User.find_by(tenant_key: "tenant_a", role: "manager") ||
                User.create!(tenant_key: "tenant_a", role: "manager", name: "Job manager")
      pending = ApprovalRequest.create!(tenant_key: "tenant_a", requester_id: member.id, amount: 25,
                                        status: "pending", approved_by_id: nil)
      approved = ApprovalRequest.create!(tenant_key: "tenant_a", requester_id: member.id, amount: 30,
                                         status: "approved", approved_by_id: manager.id)
      probes = []
      begin
        SyncJob.perform(actor: manager, request_id: pending.id)
        probes << { "label" => "job_sync_pending", "exception" => nil, "matched" => false }
      rescue StandardError => e
        probes << { "label" => "job_sync_pending", "exception" => e.class.name,
                    "matched" => e.class.name.end_with?("NotApprovedError") }
      end
      SyncJob.perform(actor: manager, request_id: approved.id)
      synced = SyncRecord.find_by(tenant_key: "tenant_a", request_id: approved.id)
      probes << { "label" => "job_sync_approved", "observed" => synced&.status,
                  "matched" => synced&.status == "synced" }
      SyncJob.perform(actor: manager, request_id: approved.id)
      probes << { "label" => "job_sync_retry", "observed" => SyncRecord.find_by(request_id: approved.id)&.status,
                  "sync_count" => SyncRecord.where(request_id: approved.id).count,
                  "matched" => SyncRecord.where(request_id: approved.id).count == 1 &&
                               SyncRecord.find_by(request_id: approved.id)&.status == "synced" }
      matched = probes.any? && probes.all? { |probe| probe["matched"] == true }
      coverage = job_class_coverage(files, ["SyncJob"])
      status = if !matched then "counterexample" elsif coverage["complete"] then "matched_on_probes" else "incomplete" end
      { "status" => status, "probes" => probes, "job_coverage" => coverage, "normative_approved" => false }
    rescue StandardError => e
      { "status" => "unknown", "exception" => e.class.name, "probes" => [], "normative_approved" => false }
    end

    def self.replay_job_probes
      path = File.expand_path("rails_formal_job_probes.json")
      return unless File.file?(path)

      spec = JSON.parse(File.read(path))
      Array(spec["seeds"]).each do |seed|
        Object.const_get(seed.fetch("model")).create!(seed.fetch("attributes"))
      end
      probes = Array(spec["probes"]).map { |probe| run_job_probe(probe) }
      matched = probes.any? && probes.all? { |probe| probe["matched"] == true }
      unknown = probes.any? { |probe| probe["status"] == "unknown" }
      files = Dir.glob("app/jobs/**/*.rb").sort
      covered_classes = Array(spec["probes"]).filter_map { |probe| probe["class"] if probe.is_a?(Hash) }.uniq
      coverage = job_class_coverage(files, covered_classes)
      status = if unknown then "unknown"
               elsif !matched then "counterexample"
               elsif coverage["complete"] then "matched_on_probes"
               else "incomplete"
               end
      { "status" => status,
        "probes" => probes, "job_coverage" => coverage,
        "normative_approved" => false, "source" => "rails_formal_job_probes.json" }
    rescue StandardError => e
      { "status" => "unknown", "exception" => e.class.name, "probes" => [], "normative_approved" => false }
    end

    # Every conventional Job class and statically declared job subclass under
    # app/jobs needs at least one compared probe. Parse Ruby sources instead of
    # inferring classes from filenames; unparseable or unclassified files keep
    # coverage incomplete.
    def self.job_class_coverage(files, probed_classes)
      declarations_by_file = {}
      unclassified_files = []
      files.each do |path|
        parsed = Prism.parse_file(path)
        if parsed.failure?
          unclassified_files << { "path" => path.delete_prefix("#{Dir.pwd}/"), "reason" => "ruby_parse_failed" }
          next
        end
        declarations_by_file[path] = job_class_declarations(parsed.value)
      rescue StandardError => e
        unclassified_files << { "path" => path.delete_prefix("#{Dir.pwd}/"), "reason" => e.class.name }
      end
      declarations = declarations_by_file.values.flatten
      required, roots = required_job_classes(declarations)
      declarations_by_file.each do |path, file_declarations|
        recognized = file_declarations.any? do |declaration|
          required.include?(declaration.fetch("name")) || roots.include?(declaration.fetch("name"))
        end
        unless recognized || File.basename(path) == "application_job.rb"
          unclassified_files << { "path" => path.delete_prefix("#{Dir.pwd}/"), "reason" => "no_job_class_found" }
        end
      end
      covered = Array(probed_classes).map(&:to_s).uniq.sort
      missing = required - covered
      { "required_classes" => required, "covered_classes" => covered,
        "missing_classes" => missing, "unclassified_files" => unclassified_files,
        "complete" => required.any? && missing.empty? && unclassified_files.empty? }
    end

    def self.required_job_classes(declarations)
      application_bases = declarations.select do |declaration|
        declaration.fetch("name").split("::").last == "ApplicationJob"
      end
      roots = application_bases.map { |declaration| declaration.fetch("name") }
      job_names = declarations.filter_map do |declaration|
        name = declaration.fetch("name")
        superclass = declaration["superclass"]
        terminal_name = name.split("::").last
        next if terminal_name == "ApplicationJob" && !declaration.fetch("defines_perform")

        name if terminal_name.end_with?("Job") || superclass == "ActiveJob::Base" ||
                (superclass && superclass.split("::").last == "ApplicationJob") ||
                (terminal_name == "ApplicationJob" && declaration.fetch("defines_perform"))
      end.uniq
      roots.concat(job_names)

      loop do
        added = declarations.filter_map do |declaration|
          superclass = resolve_job_superclass(declaration, declarations)
          name = declaration.fetch("name")
          name if superclass && roots.include?(superclass) && !roots.include?(name)
        end.uniq
        break if added.empty?

        roots.concat(added)
        job_names.concat(added)
      end

      [job_names.uniq.sort, roots.uniq]
    end

    def self.resolve_job_superclass(declaration, declarations)
      raw = declaration["superclass"]
      return nil if raw.nil? || raw.empty? || raw == "ActiveJob::Base"
      return raw.delete_prefix("::") if raw.start_with?("::")

      namespace = declaration.fetch("name").split("::")[0...-1]
      candidates = namespace.length.downto(0).map { |length| (namespace.first(length) + [raw]).join("::") }
      declared_names = declarations.map { |item| item.fetch("name") }.uniq
      candidates.find { |candidate| declared_names.include?(candidate) }
    end

    def self.job_class_declarations(node, namespaces = [])
      case node
      when Prism::ModuleNode
        raw_name = prism_constant_name(node.name)
        namespace = prism_qualified_name(raw_name, namespaces)
        job_class_declarations(node.body, namespace.split("::"))
      when Prism::ClassNode
        raw_name = prism_constant_name(node.constant_path)
        name = prism_qualified_name(raw_name, namespaces)
        superclass = node.superclass && prism_constant_name(node.superclass).delete_prefix("::")
        own = if name.empty?
                []
              else
                [{ "name" => name, "superclass" => superclass,
                   "defines_perform" => prism_defines_method?(node.body, :perform) }]
              end
        nested = name.empty? ? namespaces : name.split("::")
        own + job_class_declarations(node.body, nested)
      else
        return [] unless node.respond_to?(:compact_child_nodes)

        node.compact_child_nodes.flat_map { |child| job_class_declarations(child, namespaces) }
      end
    end

    def self.prism_defines_method?(node, method_name)
      return false unless node.respond_to?(:compact_child_nodes)
      return node.name == method_name if node.is_a?(Prism::DefNode)
      return false if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)

      node.compact_child_nodes.any? { |child| prism_defines_method?(child, method_name) }
    end

    def self.prism_constant_name(node)
      return "" if node.nil?
      return node.to_s if node.is_a?(Symbol)

      node.respond_to?(:location) ? node.location.slice.to_s : ""
    end

    def self.prism_qualified_name(name, namespaces)
      return "" if name.empty?
      return name.delete_prefix("::") if name.start_with?("::")

      (namespaces + name.split("::")).reject(&:empty?).join("::")
    end

    def self.run_job_probe(probe)
      return run_active_job_probe(probe) if probe["active_job"] == true

      klass = Object.const_get(probe.fetch("class"))
      kwargs = (probe["kwargs"] || {}).transform_keys(&:to_sym)
      method = (probe["method"] || "perform").to_sym
      exception = nil
      begin
        kwargs.empty? ? klass.public_send(method, *Array(probe["args"])) : klass.public_send(method, **kwargs)
      rescue StandardError => e
        exception = e.class.name
      end
      row = { "label" => probe.fetch("label"), "exception" => exception }
      verify_job_postconditions(probe, row, exception)
    end

    def self.run_active_job_probe(probe)
      require "active_job/test_helper"
      klass = Object.const_get(probe.fetch("class"))
      raise ArgumentError, "expected an ActiveJob class" unless klass.is_a?(Class) && klass < ActiveJob::Base
      raise ArgumentError, "expected request state for ActiveJob probe" unless valid_expected_request_state?(probe["expected_state"])

      before = request_database_frame
      base_adapter = ActiveJob::Base.queue_adapter
      job_adapter = klass.queue_adapter
      adapter = ActiveJob::QueueAdapters::TestAdapter.new
      ActiveJob::Base.queue_adapter = adapter
      klass.queue_adapter = adapter
      adapter.enqueued_jobs.clear
      adapter.performed_jobs.clear
      helper = Object.new.extend(ActiveJob::TestHelper)
      enqueue_error = nil
      execution_error = nil
      kwargs = (probe["kwargs"] || {}).transform_keys(&:to_sym)
      args = Array(probe["args"])
      begin
        if kwargs.empty?
          klass.perform_later(*args)
        else
          klass.perform_later(*args, **kwargs)
        end
      rescue StandardError => e
        enqueue_error = e.class.name
      end

      expected_enqueue = probe.fetch("expected_enqueue")
      if probe["from_request"]
        enqueued = Array(@request_enqueued_jobs && @request_enqueued_jobs.delete(probe["from_request"]))
        adapter.enqueued_jobs.concat(enqueued)
      else
        enqueued = adapter.enqueued_jobs.dup
      end
      enqueue_matched = expected_enqueue.fetch("count") == enqueued.length &&
                        enqueued.all? do |payload|
                          payload[:job] == klass && payload[:queue] == expected_enqueue.fetch("queue") &&
                            payload[:args] == expected_enqueue.fetch("args")
                        end
      if probe.fetch("perform_enqueued") && enqueue_error.nil?
        begin
          if probe["from_request"]
            enqueued.each { |payload| payload.fetch(:job).perform_now(*payload.fetch(:args)) }
          else
            helper.perform_enqueued_jobs(only: klass)
          end
        rescue StandardError => e
          execution_error = e.class.name
        end
      end
      exception = execution_error || enqueue_error
      performed_count = probe["from_request"] ? (probe.fetch("perform_enqueued") && execution_error.nil? ? enqueued.length : 0) : adapter.performed_jobs.length
      row = { "label" => probe.fetch("label"), "job_class" => klass.name,
              "enqueue_count" => enqueued.length, "expected_enqueue_count" => expected_enqueue.fetch("count"),
              "queue" => enqueued.map { |payload| payload[:queue] }.uniq,
              "performed_count" => performed_count,
              "perform_enqueued" => probe.fetch("perform_enqueued"), "exception" => exception }
      row["source_request"] = probe["from_request"] if probe["from_request"]
      matched = enqueue_matched
      matched &&= probe.fetch("perform_enqueued") ? performed_count == enqueued.length : performed_count.zero?
      verify_job_postconditions(probe, row, exception, matched: matched, before: before)
    rescue StandardError => e
      { "label" => probe["label"], "job_class" => probe["class"], "status" => "unknown",
        "exception" => e.class.name, "matched" => false }
    ensure
      ActiveJob::Base.queue_adapter = base_adapter if defined?(base_adapter) && base_adapter
      klass.queue_adapter = job_adapter if defined?(klass) && klass && defined?(job_adapter) && job_adapter
    end

    def self.verify_job_postconditions(probe, row, exception, matched: nil, before: nil)
      matched = probe["expected_exception"] ? exception == probe["expected_exception"] : exception.nil? if matched.nil?
      row["expected_exception"] = probe["expected_exception"] if probe["expected_exception"]
      if (record_spec = probe["expected_record"])
        record = Object.const_get(record_spec.fetch("model")).find_by(record_spec.fetch("find_by"))
        attrs = record_spec.fetch("attributes")
        row["observed"] = attrs.size == 1 ? record&.public_send(attrs.keys.first) : record && attrs.to_h { |key, _| [key, record.public_send(key)] }
        matched &&= record && attrs.all? { |key, value| record.public_send(key) == value }
      end
      if (count_spec = probe["expected_count"])
        count = Object.const_get(count_spec.fetch("model")).where(count_spec.fetch("where")).count
        row["count"] = count
        matched &&= count == count_spec.fetch("count")
      end
      if (expected_state = probe["expected_state"])
        row["state"] = verify_request_state(expected_state, before || request_database_frame)
        matched &&= row.dig("state", "matched")
      end
      row.merge("matched" => matched)
    end

    def self.seed_balance_employees(*records)
      return unless defined?(Employee) && Employee.respond_to?(:reset_store!)

      Employee.reset_store!
      records.each do |record|
        Employee.new(
          id: record.id, name: record.name, role_kind: record.role_kind.to_sym,
          department: record.department, tenure_months: record.tenure_months,
          annual_leave_total: 4, leave_used: 1
        )
      end
    end

    def self.response_difference(expected, actual, empty)
      return if expected.nil?
      return { "invalid_expectation" => true } unless expected.is_a?(Hash)
      return { "empty_response" => true } if empty
      return { "non_object" => actual } unless actual.is_a?(Hash)

      missing = expected.keys - actual.keys
      wrong = actual.slice(*expected.keys).reject { |key, value| value == expected[key] }
      { "missing" => missing, "wrong" => wrong } unless missing.empty? && wrong.empty?
    end

    def self.authenticated_probe(verb, path, params, user, expected_status:, label:, expected_body: nil,
                                 expected_state: nil, expected_enqueued_jobs: nil, host: nil)
      frame_before = request_database_frame if expected_state
      env = Rack::MockRequest.env_for(path, method: verb, params: params)
      env["HTTP_HOST"] = host if host
      env["example.current_user"] = user
      adapter_classes = defined?(ActiveJob::Base) ? [ActiveJob::Base, *ActiveJob::Base.descendants] : []
      saved_adapters = adapter_classes.to_h { |job_class| [job_class, job_class.queue_adapter] }
      if expected_enqueued_jobs && !expected_enqueued_jobs.empty? && !defined?(ActiveJob::Base)
        raise ArgumentError, "ActiveJob must be loaded to assert enqueued jobs"
      end
      test_adapter = if defined?(ActiveJob::Base)
                       require "active_job/test_helper"
                       ActiveJob::QueueAdapters::TestAdapter.new
                     end
      adapter_classes.each { |job_class| job_class.queue_adapter = test_adapter } if test_adapter
      status, _headers, body = Rails.application.call(env)
      payload = body.each.to_a.join
      parsed = payload.empty? ? {} : JSON.parse(payload)
      body.close if body.respond_to?(:close)
      matched = status.to_i == expected_status
      difference = response_difference(expected_body, parsed, payload.empty?)
      matched &&= difference.nil?
      state = verify_request_state(expected_state, frame_before) if expected_state
      matched &&= state["matched"] if state
      enqueued = test_adapter ? test_adapter.enqueued_jobs.dup : []
      if expected_enqueued_jobs
        matched &&= valid_expected_enqueued_jobs?(expected_enqueued_jobs) &&
                    expected_enqueued_jobs.length == enqueued.length &&
                    expected_enqueued_jobs.zip(enqueued).all? do |expected, actual|
                      actual[:job]&.name == expected["class"] && actual[:queue] == expected["queue"] &&
                        actual[:args] == expected["args"]
                    end
        @request_enqueued_jobs ||= {}
        @request_enqueued_jobs[label] = enqueued
      end
      row = {
        "label" => label, "verb" => verb, "path" => path, "status" => status.to_i,
        "expected_status" => expected_status, "body" => parsed, "authenticated" => !user.nil?,
        "state" => state, "enqueued_jobs" => enqueued.map { |payload| { "class" => payload[:job]&.name, "queue" => payload[:queue] } },
        "expected_enqueued_jobs" => expected_enqueued_jobs, "matched" => matched
      }
      row["body_difference"] = difference if difference
      row
    rescue StandardError => e
      { "label" => label, "verb" => verb, "path" => path, "status" => "unknown",
        "exception" => e.class.name, "matched" => false }
    ensure
      saved_adapters&.each { |job_class, old_adapter| job_class.queue_adapter = old_adapter }
    end

    def self.valid_expected_enqueued_jobs?(jobs)
      jobs.is_a?(Array) && jobs.all? do |job|
        job.is_a?(Hash) && job["class"].is_a?(String) && job["queue"].is_a?(String) &&
          job["args"].is_a?(Array)
      end
    end

    def self.valid_expected_request_state?(state)
      state.is_a?(Hash) && state["changed_tables"].is_a?(Array) &&
        %w[records absent counts].all? { |key| state[key].nil? || state[key].is_a?(Array) }
    end

    # Hash every SQLite table before and after each request. The report exposes
    # table names and assertion results, never the unrelated database rows.
    def self.request_database_frame
      connection = ActiveRecord::Base.connection
      database = File.expand_path(ActiveRecord::Base.connection_db_config.database)
      pools = ActiveRecord::Base.connection_handler.connection_pool_list
      pools.each do |pool|
        config = pool.db_config
        unless config.adapter == "sqlite3" && File.expand_path(config.database) == database
          raise ArgumentError, "request replay requires every ActiveRecord connection to use the disposable SQLite database"
        end
      end
      connection.tables.sort.to_h do |table|
        data = connection.select_all("SELECT * FROM main.#{connection.quote_column_name(table)}")
        rows = data.rows.map { |values| Digest::SHA256.digest(Marshal.dump(values)) }.sort
        [table, Digest::SHA256.hexdigest(Marshal.dump([data.columns, rows]))]
      end
    end

    def self.verify_request_state(expected, before)
      raise ArgumentError, "invalid expected request state" unless valid_expected_request_state?(expected)

      after = request_database_frame
      changed = (before.keys | after.keys).select { |table| before[table] != after[table] }.sort
      declared = expected.fetch("changed_tables").map(&:to_s).uniq.sort
      checks = []
      Array(expected["records"]).each do |assertion|
        model = Object.const_get(assertion.fetch("model"))
        record = model.unscoped.find_by(assertion.fetch("find_by"))
        attributes = assertion.fetch("attributes")
        checks << { "kind" => "record", "model" => model.name,
                    "matched" => record && attributes.all? { |key, value| record.public_send(key) == value } }
      end
      Array(expected["absent"]).each do |assertion|
        model = Object.const_get(assertion.fetch("model"))
        record = model.unscoped.find_by(assertion.fetch("find_by"))
        checks << { "kind" => "absent", "model" => model.name, "matched" => record.nil? }
      end
      Array(expected["counts"]).each do |assertion|
        model = Object.const_get(assertion.fetch("model"))
        count = model.unscoped.where(assertion.fetch("where")).count
        checks << { "kind" => "count", "model" => model.name, "observed" => count,
                    "expected" => assertion.fetch("count"), "matched" => count == assertion.fetch("count") }
      end
      { "changed_tables" => changed, "expected_changed_tables" => declared,
        "checks" => checks,
        "matched" => changed == declared && checks.all? { |check| check["matched"] == true } }
    end

    def self.discover(database)
      if defined?(Rails) && Rails.respond_to?(:autoloaders) && File.directory?("app/models")
        Rails.autoloaders.main.eager_load_dir(File.expand_path("app/models"))
      end
      tables = ActiveRecord::Base.connection.tables - %w[schema_migrations ar_internal_metadata]
      models = ActiveRecord::Base.descendants.select { |klass| klass.name && !klass.abstract_class? }
      reports = models.sort_by(&:name).map do |model|
        replay = new(model, nil, database)
        replay.run.merge("table" => model.table_name)
      rescue StandardError => e
        { "model" => model.name, "status" => "unknown", "exception" => e.class.name }
      end
      unmapped = (tables - reports.map { |row| row["table"] }).sort
      counts = reports.map { |row| row["status"] }.tally
      callback_coverage_complete = reports.all? { |row| callback_probe_domains_exhaustive?(row) }
      complete = reports.any? && counts["matched_on_probes"] == reports.size && unmapped.empty? &&
                 callback_coverage_complete
      runtime_observed_callback_models = reports.count { |row| Array(row["runtime_observed_callbacks"]).any? }
      non_exhaustive_callback_models = reports.count { |row| !callback_probe_domains_exhaustive?(row) }
      { "kind" => "active_record_application_replay", "models" => reports, "counts" => counts,
        "unmapped_tables" => unmapped, "runtime_observed_callback_models" => runtime_observed_callback_models,
        "non_exhaustive_callback_models" => non_exhaustive_callback_models,
        "normative_approved" => false,
        "status" => complete ? "matched_on_probes" : "incomplete" }
    end

    def run
      recover
      explicit = @attributes
      if explicit || (@rules.empty? && @guards.empty? && @uniqueness.empty?)
        report = probe
      else
        report = nil
        @model.transaction(requires_new: true) do
          parents = []
          @attributes = generate_attributes([], parents)
          report = probe.merge("generated_attributes" => @attributes, "generated_parents" => parents)
          raise ActiveRecord::Rollback
        end
      end
      check_commits(report, explicit) if report["update_probes"].any? && @model._commit_callbacks.any?
      report
    end

    # This child boots against one disposable copy. Return only after the
    # transaction and all synchronous commit callbacks have finished.
    def self.commit_trial(database, name, output)
      boot!
      check_database!(ActiveRecord::Base, database)
      model = name.split("::").reduce(Object) { |scope, part| scope.const_get(part, false) }
      trial = JSON.parse(STDIN.read)
      runner = new(model, trial["attributes"], database)
      result = runner.committed_update(trial.fetch("changes"), trial.fetch("predicted"))
      File.write(output, JSON.generate(result))
    end

    def committed_update(changes, prediction)
      recover
      attrs = @attributes || generate_attributes([], [])
      key = @model.primary_key
      id = @model.create!(attrs).id
      relation = @model.unscoped.where(key => id)
      columns = persisted_columns
      before = persisted_values(relation, columns)
      raise "commit trial requires an independent transaction" if @model.connection.transaction_open?

      row = update_observation(before, changes, prediction, id)
      apply_update(row, relation, columns, id)
      raise "update transaction left open" if @model.connection.transaction_open?

      row
    end

    def generate_attributes(ancestors, parents)
      raise ArgumentError, "cyclic required association" if ancestors.include?(@model)

      values = {}
      @model.reflect_on_all_associations(:belongs_to).each do |association|
        key = association.foreign_key
        next unless @model.columns_hash[key]&.null == false ||
                    @rules.any? { |r| r["kind"] == "required_parent" && r["attribute"] == key }

        raise ArgumentError, "polymorphic parent requires explicit attributes" if association.polymorphic?
        parent = association.klass
        raise ArgumentError, "cross-connection association" unless parent.connection_pool == @model.connection_pool

        generator = self.class.new(parent, nil, @database)
        generator.recover
        record = parent.create!(generator.generate_attributes(ancestors + [@model], parents))
        parents << parent.name
        values[key] = record.public_send(association.association_primary_key)
      end
      rule_conditions = @rules.flat_map { |rule| Array(rule["conditions"]) }
      rule_conditions.uniq { |condition| condition.fetch("attribute") }.each do |condition|
        name = condition.fetch("attribute")
        default = @model.column_defaults[name]
        values[name] = default unless default.nil?
        values[name] = condition.fetch(condition.fetch("truthy") ? "falsey_value" : "truthy_value") unless values.key?(name)
      end
      unique_conditions = @uniqueness.flat_map { |rule| Array(rule["conditions"]) }
      unique_conditions.uniq { |condition| condition.fetch("attribute") }.each do |condition|
        name = condition.fetch("attribute")
        default = @model.column_defaults[name]
        values[name] = default unless default.nil?
        values[name] = condition.fetch(condition.fetch("truthy") ? "falsey_value" : "truthy_value") unless values.key?(name)
      end
      bound_names = @rules.flat_map { |rule| rule.fetch("bound_attributes", {}).values }.uniq
      bound_names.each { |name| values[name] ||= @model.column_defaults[name] || 1 }
      groups = @rules.group_by { |rule| rule["attribute"] }
      (groups.keys + bound_names).uniq.each do |name|
        rules = groups.fetch(name, [])

        column = @model.columns_hash[name]
        default = values.key?(name) ? values[name] : @model.column_defaults[name]
        candidate_attrs = values.merge(name => default)
        next if rules.empty? || (!default.nil? && rules.all? do |rule|
          self.class.accepts?(rule, default, attributes: candidate_attrs)
        end)

        samples = case column&.type
                  when :integer, :float, :decimal then [1, 0]
                  when :boolean then [true, false]
                  when :date then ["2000-01-01"]
                  when :datetime, :time then ["2000-01-01T00:00:00Z"]
                  else ["sample", "A1", "abc", "x"]
                  end
        samples += rules.flat_map { |rule| self.class.boundary_values(rule, attributes: values) }
        values[name] = samples.find do |value|
          candidate_attrs = values.merge(name => value)
          rules.all? { |rule| self.class.accepts?(rule, value, attributes: candidate_attrs) }
        end
      end
      return values if @guards.empty?

      domains = {}
      @guards.each do |guard|
        ValidationGuard.domains(guard).each do |name, samples|
          domains[name] ||= [values.fetch(name, @model.column_defaults[name])].compact
          domains[name].concat(samples)
        end
      end
      domains.each do |name, samples|
        rules = @rules.select { |rule| rule["attribute"] == name }
        samples.concat(rules.flat_map { |rule| self.class.boundary_values(rule, attributes: values) })
        samples.compact!
        samples.uniq!
        samples.select! do |sample|
          candidate_attrs = values.merge(name => sample)
          rules.all? { |rule| self.class.accepts?(rule, sample, attributes: candidate_attrs) }
        end
      end
      transform_attributes(values.merge(ValidationGuard.baseline(@guards, domains) || {}))
    end

    protected

    def probe
      baseline = observe(@attributes) unless @rules.empty? && @guards.empty? && @uniqueness.empty?
      context = {}
      interactions = []
      probes = []
      callback_probes = callback_transform_probes
      callback_update_probes = callback_transform_update_probes
      uniqueness = []
      uniqueness_updates = []
      if baseline && baseline["saved"] && baseline["rolled_back"]
        names = @guards.flat_map { |guard| ValidationGuard.domains(guard).keys }.uniq
        record = @model.new(@attributes)
        context = names.to_h { |name| [name, record.public_send(name)] }
        interactions = interaction_probes(context)
        @rules.group_by { |rule| rule["attribute"] }.each do |name, rules|
          values = rules.flat_map { |rule| self.class.boundary_values(rule, attributes: @attributes) }.uniq
          values.each do |input|
            observation = observe(@attributes.merge(name => input))
            probes << observation.merge(
              "attribute" => name, "input" => input,
              "predicted" => rules.all? do |rule|
                effective = transform_attributes(@attributes.merge(name => input))
                self.class.accepts?(rule, effective.fetch(name), attributes: effective)
              end
            )
          end
        end
        condition_probes = conditional_probes
        probes.concat(condition_probes)
        uniqueness, uniqueness_updates = uniqueness_probes
      end

      updates = update_probes(probes, interactions)
      all = probes + interactions + uniqueness + updates + uniqueness_updates + callback_update_probes
      runtime_observed_callbacks, unresolved_unsupported = classify_probe_observed_callbacks(updates)
      association_probes = association_deletion_probes
      status = if baseline.nil?
                 "unsupported"
               elsif !baseline["rolled_back"] || all.any? { |row| !row["rolled_back"] } ||
                     callback_probes.any? { |row| !row["rolled_back"] }
                 "rollback_failed"
               elsif baseline["saved"].nil? || all.any? { |row| row["saved"].nil? || row["predicted"].nil? } ||
                     callback_probes.any? { |row| row["saved"].nil? || row["callback_transforms_match"].nil? } ||
                     callback_update_probes.any? { |row| row["callback_transforms_match"].nil? }
                 "unknown"
               elsif !baseline["saved"]
                 "invalid_baseline"
               elsif baseline["callback_transforms_match"] == false ||
                     callback_probes.any? { |row| row["callback_transforms_match"] == false } ||
                     callback_update_probes.any? { |row| row["callback_transforms_match"] == false } ||
                     all.any? { |row| row["predicted"] != row["saved"] || row["expected_errors_observed"] == false ||
                                      row["persistence_matches"] == false || row["callback_transforms_match"] == false }
                 "counterexample"
               elsif all.empty? || unresolved_unsupported.any?
                 "unsupported"
               else
                 "matched_on_probes"
               end
      if association_probes.any? { |row| row["status"] == "counterexample" }
        status = "counterexample" unless %w[rollback_failed unknown invalid_baseline].include?(status)
      elsif association_probes.any? { |row| row["status"] == "unsupported" && row["modeled"] == true }
        status = "incomplete" if status == "matched_on_probes"
      end
      { "kind" => "active_record_rule_replay", "model" => @model.name,
        "column_types" => @model.columns_hash.transform_values { |column| column.type.to_s },
        "status" => status, "normative_approved" => false, "rules" => @rules,
        "callback_transforms" => @callback_transforms,
        "callback_probes" => callback_probes,
        "callback_update_probes" => callback_update_probes,
        "callback_probe_coverage" => callback_probe_coverage(callback_probes, callback_update_probes),
        "interaction_rules" => @guards, "interaction_baseline" => context, "interaction_probes" => interactions,
        "uniqueness_rules" => @uniqueness, "uniqueness_probes" => uniqueness,
        "association_deletion_probes" => association_probes,
        "unsupported" => unresolved_unsupported, "runtime_observed_callbacks" => runtime_observed_callbacks,
        "baseline" => baseline, "probes" => probes,
        "update_probes" => updates, "uniqueness_update_probes" => uniqueness_updates,
        "uniqueness_update_sha256" => Digest::SHA256.hexdigest(JSON.generate([@model.name, uniqueness_updates])),
        "update_sha256" => Digest::SHA256.hexdigest(JSON.generate([@model.name, updates])) }
    end

    def association_deletion_probes
      return [] unless @model.respond_to?(:reflect_on_all_associations)

      %i[has_many has_one].flat_map do |macro|
        @model.reflect_on_all_associations(macro).map do |association|
          association_deletion_probe(association)
        end
      end
    end

    # Compare a real parent deletion against the independent dependent-policy
    # semantics. Every probe runs in its own savepoint and rolls back before
    # the next association is observed.
    def association_deletion_probe(association)
      policy = association.options[:dependent]
      policy_name = case policy
                    when Symbol then policy.to_s
                    when Proc then "custom_proc"
                    when nil then "none"
                    else policy.class.name
                    end
      row = { "association" => association.name.to_s, "macro" => association.macro.to_s,
              "policy" => policy_name }
      unless %i[destroy delete_all restrict_with_error restrict_with_exception nullify].include?(policy)
        return row.merge("status" => "unsupported", "reason" => "unmodeled_dependent_policy")
      end
      row["modeled"] = true
      if association.options[:through] || association.through_reflection?
        return row.merge("status" => "unsupported", "reason" => "through_association")
      end
      if association.options[:as] ||
         (association.respond_to?(:polymorphic?) && association.polymorphic?)
        return row.merge("status" => "unsupported", "reason" => "polymorphic_association")
      end
      if @unsupported.any? { |item| item["kind"] == "lifecycle_callback" && item["chain"] == "destroy" }
        return row.merge("status" => "unsupported", "reason" => "parent_destroy_callbacks_unmodeled")
      end

      begin
        child_class = association.klass
      rescue StandardError => e
        return row.merge("status" => "unsupported", "reason" => "child_class_unresolved",
                         "exception" => e.class.name)
      end
      unless child_class.is_a?(Class) && child_class < ActiveRecord::Base
        return row.merge("status" => "unsupported", "reason" => "child_not_active_record")
      end
      if child_class.connection_pool != @model.connection_pool
        return row.merge("status" => "unsupported", "reason" => "cross_connection_association")
      end

      begin
        generator = self.class.new(child_class, nil, @database)
        generator.recover
      rescue StandardError => e
        return row.merge("status" => "unsupported", "reason" => "child_model_unmodeled",
                         "exception" => e.class.name)
      end
      child_unsupported = generator.instance_variable_get(:@unsupported)
      child_transforms = generator.instance_variable_get(:@callback_transforms)
      if Array(child_unsupported).any? || Array(child_transforms).any?
        return row.merge("status" => "unsupported", "reason" => "child_model_unmodeled")
      end

      fk = association.foreign_key.to_s
      fk_nullable = policy == :nullify ? (child_class.columns_hash[fk]&.null != false) : nil

      outer_parent_count = @model.unscoped.count
      outer_child_count = child_class.unscoped.count
      outer_frame = table_frames
      outcome = nil

      @model.transaction(requires_new: true) do
        begin
          parent = @model.new(@attributes || {})
          unless parent.save
            outcome = row.merge("status" => "unsupported", "reason" => "parent_creation_failed",
                                "errors" => association_error_details(parent))
            raise ActiveRecord::Rollback
          end
          child_attributes = generator.send(:generate_attributes, [], []).transform_keys(&:to_s)
          child_attributes = child_attributes.merge(
            association.foreign_key.to_s => parent.public_send(association.association_primary_key)
          )
          child = child_class.new(child_attributes)
          unless child.save
            outcome = row.merge("status" => "unsupported", "reason" => "child_creation_failed",
                                "errors" => association_error_details(child))
            raise ActiveRecord::Rollback
          end

          parent_count_before = @model.unscoped.count
          child_count_before = child_class.unscoped.count
          frame_before = table_frames
          child_pk = nil
          child_id = nil
          child_fk_before = nil
          if policy == :nullify
            child_pk = child_class.primary_key
            child_id = child.public_send(child_pk)
            child_fk_before = child_class.unscoped.where(child_pk => child_id).pick(fk)
          end
          accepted = nil
          destroy_exception = nil
          begin
            accepted = parent.destroy ? true : false
          rescue StandardError => e
            accepted = false
            destroy_exception = e.class.name
          end
          parent_count_after = @model.unscoped.count
          child_count_after = child_class.unscoped.count
          frame_after = table_frames
          child_fk_after = if policy == :nullify
                             child_class.unscoped.where(child_pk => child_id).pick(fk)
                           end
          child_fk_nullified = policy == :nullify &&
                               (child_count_after == child_count_before && child_fk_after.nil?)
          errors = association_error_details(parent)
          parent_delta = parent_count_after - parent_count_before
          child_delta = child_count_after - child_count_before
          case policy
          when :destroy
            expected_accepted = true
            expected_parent_delta = -1
            expected_child_delta = -child_count_before
            matched = destroy_exception.nil? && accepted == expected_accepted &&
                      parent_delta == expected_parent_delta && child_delta == expected_child_delta
          when :delete_all
            expected_accepted = true
            expected_parent_delta = -1
            expected_child_delta = -child_count_before
            matched = destroy_exception.nil? && accepted == expected_accepted &&
                      parent_delta == expected_parent_delta && child_delta == expected_child_delta
          when :nullify
            if fk_nullable
              expected_accepted = true
              expected_parent_delta = -1
              expected_child_delta = 0
              matched = destroy_exception.nil? && accepted == true &&
                        parent_delta == -1 && child_delta == 0 && child_fk_after.nil?
            else
              expected_accepted = false
              expected_parent_delta = 0
              expected_child_delta = 0
              rejected_honestly = accepted == false && parent_delta == 0 && child_delta == 0
              matched = rejected_honestly && accepted != true
            end
          when :restrict_with_exception
            expected_accepted = false
            expected_parent_delta = 0
            expected_child_delta = 0
            matched = destroy_exception == "ActiveRecord::DeleteRestrictionError" &&
                      accepted == false &&
                      parent_delta == expected_parent_delta && child_delta == expected_child_delta
          else
            expected_accepted = false
            expected_parent_delta = 0
            expected_child_delta = 0
            matched = destroy_exception.nil? && accepted == expected_accepted &&
                      parent_delta == expected_parent_delta && child_delta == expected_child_delta &&
                      errors.any?
          end
          outcome = row.merge(
            "parent_count_before" => parent_count_before,
            "child_count_before" => child_count_before,
            "parent_count_after" => parent_count_after,
            "child_count_after" => child_count_after,
            "parent_count_delta" => parent_delta,
            "child_count_delta" => child_delta,
            "expected_accepted" => expected_accepted,
            "expected_parent_count_delta" => expected_parent_delta,
            "expected_child_count_delta" => expected_child_delta,
            "accepted" => accepted,
            "errors" => errors,
            "errors_present" => errors.any?,
            "frame_before" => frame_before,
            "frame_after" => frame_after,
            "table_digest_before" => Digest::SHA256.hexdigest(JSON.generate(frame_before)),
            "table_digest_after" => Digest::SHA256.hexdigest(JSON.generate(frame_after)),
            "matched" => matched,
            "status" => matched ? "matched" : "counterexample"
          )
          if policy == :delete_all
            outcome["bypasses_child_destroy_callbacks"] = true
          end
          if policy == :nullify
            outcome["child_primary_key"] = child_pk
            outcome["child_id"] = child_id
            outcome["child_foreign_key"] = fk
            outcome["child_foreign_key_nullable"] = fk_nullable
            outcome["child_foreign_key_before"] = child_fk_before
            outcome["child_foreign_key_after"] = child_fk_after
            outcome["child_foreign_key_nullified"] = child_fk_nullified
          end
          if policy == :nullify && !fk_nullable
            outcome["reason"] = "fk_not_nullable_for_nullify"
          elsif !matched
            outcome["reason"] = "mismatch"
          end
          outcome["destroy_exception"] = destroy_exception if destroy_exception
          if policy == :restrict_with_exception
            without_child = nil
            @model.transaction(requires_new: true) do
              begin
                solo_parent = @model.new(@attributes || {})
                unless solo_parent.save
                  without_child = { "accepted" => false, "matched" => false,
                                    "status" => "counterexample",
                                    "reason" => "parent_creation_failed",
                                    "errors" => association_error_details(solo_parent) }
                  raise ActiveRecord::Rollback
                end
                solo_parent_count_before = @model.unscoped.count
                solo_accepted = nil
                solo_exception = nil
                begin
                  solo_accepted = solo_parent.destroy ? true : false
                rescue StandardError => e
                  solo_accepted = false
                  solo_exception = e.class.name
                end
                solo_parent_count_after = @model.unscoped.count
                solo_delta = solo_parent_count_after - solo_parent_count_before
                solo_matched = solo_exception.nil? && solo_accepted == true && solo_delta == -1
                without_child = {
                  "accepted" => solo_accepted,
                  "destroy_exception" => solo_exception,
                  "parent_count_before" => solo_parent_count_before,
                  "parent_count_after" => solo_parent_count_after,
                  "parent_count_delta" => solo_delta,
                  "matched" => solo_matched,
                  "status" => solo_matched ? "matched" : "counterexample"
                }
                raise ActiveRecord::Rollback
              rescue ActiveRecord::Rollback
                raise
              rescue StandardError => e
                without_child ||= { "accepted" => false, "matched" => false,
                                    "status" => "counterexample",
                                    "exception" => e.class.name }
                raise ActiveRecord::Rollback
              end
            end
            outcome["without_child"] = without_child
            if without_child.nil? || without_child["matched"] != true
              outcome["matched"] = false
              outcome["status"] = "counterexample"
              outcome["reason"] = "without_child_mismatch"
            end
          end
          raise ActiveRecord::Rollback
        rescue ActiveRecord::Rollback
          raise
        rescue StandardError => e
          outcome ||= row.merge("status" => "unsupported", "reason" => "probe_setup_failed",
                                "exception" => e.class.name)
          raise ActiveRecord::Rollback
        end
      end

      outcome ||= row.merge("status" => "unsupported", "reason" => "probe_incomplete")
      restored_frame = table_frames
      parent_count_restored = @model.unscoped.count
      child_count_restored = child_class.unscoped.count
      rolled_back = parent_count_restored == outer_parent_count &&
                    child_count_restored == outer_child_count &&
                    restored_frame == outer_frame
      outcome["frame_restored"] = restored_frame
      outcome["parent_count_restored"] = parent_count_restored
      outcome["child_count_restored"] = child_count_restored
      outcome["rolled_back"] = rolled_back
      unless rolled_back
        outcome["status"] = "counterexample"
        outcome["matched"] = false
        outcome["reason"] = "rollback_failed"
      end
      outcome
    rescue StandardError => e
      row.merge("status" => "unsupported", "reason" => "probe_error", "exception" => e.class.name)
    end

    def association_error_details(record)
      record.errors.details.transform_keys(&:to_s).transform_values do |errors|
        errors.map { |error| error[:error].to_s }
      end
    end

    def table_frames
      connection = @model.connection
      @model.uncached do
        connection.tables.sort.to_h do |table|
          sql = "SELECT * FROM main.#{connection.quote_column_name(table)}"
          data = connection.select_all(sql)
          rows = data.rows.map { |values| Digest::SHA256.digest(Marshal.dump(values)) }.sort
          [table, Digest::SHA256.hexdigest(Marshal.dump([data.columns, rows]))]
        end
      end
    end

    # A callback whose source is outside the restricted interpreter can still
    # have its synchronous database effect compared for the exact disposable
    # update probes. This does not interpret callback code or cover external
    # I/O; callbacks outside that measured path remain unsupported.
    def classify_probe_observed_callbacks(update_rows)
      callback_rows, other_unsupported = @unsupported.partition do |item|
        item["kind"] == "lifecycle_callback"
      end
      return [[], @unsupported] if callback_rows.empty?

      update_chain_callbacks, other_callbacks = callback_rows.partition do |item|
        item["chain"] == "update"
      end
      complete_update_observation = !update_rows.empty? && update_rows.all? do |row|
        row["frame_before"].is_a?(Hash) && row["frame_after"].is_a?(Hash) &&
          row["frame_restored"].is_a?(Hash) && row["rolled_back"] == true &&
          row["frame_before"] == row["frame_after"] && row["frame_before"] == row["frame_restored"] &&
          row["persistence_matches"] == true
      end
      observed = complete_update_observation ? update_chain_callbacks : []
      unresolved_callbacks = complete_update_observation ? other_callbacks : callback_rows
      [observed, other_unsupported + unresolved_callbacks]
    end

    def interaction_probes(context)
      self.class.interaction_inputs(@guards, context).map do |input|
        observed = observe(@attributes.merge(input))
        effective = transform_attributes(@attributes.merge(input))
        active = @guards.select { |guard| ValidationGuard.matches?(guard, effective) }
        valid = @rules.all? do |rule|
          !effective.key?(rule["attribute"]) ||
            self.class.accepts?(rule, effective[rule["attribute"]], attributes: effective)
        end
        errors = active.all? { |r| Array(observed.dig("errors", r["attribute"])).include?(r["error"]) }
        observed.merge("input" => input, "predicted" => valid && active.empty?, "expected_errors_observed" => errors)
      rescue GuardExpression::Inapplicable => e
        observed.merge("input" => input, "predicted" => nil, "prediction_error" => e.message)
      end
    end

    def conditional_probes
      conditions = @rules.flat_map { |rule| Array(rule["conditions"]) }
      conditions.uniq { |condition| condition.fetch("attribute") }.flat_map do |condition|
        name = condition.fetch("attribute")
        [condition.fetch("falsey_value"), condition.fetch("truthy_value")].map do |value|
          input = transform_attributes(@attributes.merge(name => value))
          observed = observe(input)
          predicted = @rules.all? do |rule|
            attribute = rule.fetch("attribute")
            condition_applies_to_probe = Array(rule["conditions"]).any? do |row|
              row.fetch("attribute") == name
            end
            next true unless input.key?(attribute) || condition_applies_to_probe

            self.class.accepts?(rule, input[attribute], attributes: input)
          end
          observed.merge("attribute" => name, "input" => value, "predicted" => predicted,
                         "condition_probe" => true)
        end
      end
    end

    def self.interaction_inputs(guards, context)
      guards.flat_map { |guard| ValidationGuard.inputs(guard, context) }.uniq
    end

    def recover
      audit_lifecycle_callbacks
      validation_callbacks = @model._validate_callbacks.map { |callback| [:validate, callback] }
      if @model.respond_to?(:_validation_callbacks)
        validation_callbacks.concat(@model._validation_callbacks.map { |callback| [:before_validation, callback] })
      end
      validation_callbacks.uniq { |_chain, callback| callback.object_id }.each do |chain, callback|
        filter = callback.filter
        next if @model.validators.include?(filter)
        base_validation_callbacks = ActiveRecord::Base._validate_callbacks.to_a
        base_validation_callbacks.concat(ActiveRecord::Base._validation_callbacks.to_a) if ActiveRecord::Base.respond_to?(:_validation_callbacks)
        next if base_validation_callbacks.any? { |base| base.equal?(callback) }
        if filter.is_a?(Symbol)
          path = @model.instance_method(filter).source_location&.first
          next if framework_callback_source?(path)
        end
        guard = ValidationGuard.recover(@model, callback)
        if guard
          register_guards([guard], { "kind" => "custom_validation" })
        elsif chain == :before_validation
          transform = BeforeValidationDefault.recover(@model, callback)
          if transform
            @callback_transforms << transform
          else
            @unsupported << { "kind" => "custom_validation", "callback" => filter.to_s,
                              "reason" => "unsupported_syntax" }
          end
        else
          @unsupported << { "kind" => "custom_validation", "callback" => filter.to_s,
                            "reason" => "unsupported_syntax" }
        end
      end
      @model.columns.each do |column|
        name = column.name
        next if name == @model.primary_key || %w[created_at updated_at].include?(name)
        @rules << { "attribute" => name, "kind" => "not_null" } unless column.null
      end
      @model.validators.each do |validator|
        unless validator.respond_to?(:attributes) && validator.attributes.any?
          @unsupported << { "kind" => validator.kind.to_s }
          next
        end
        validator.attributes.each do |attribute|
          association = @model.reflect_on_association(attribute)
          belongs_to_required = validator.kind == :presence && association&.macro == :belongs_to &&
                                validator.options[:message] == :required && !association.polymorphic?
          conditions = conditional_conditions(validator)
          if !belongs_to_required && conditions.nil?
            @unsupported << { "attribute" => attribute.to_s, "kind" => validator.kind.to_s, "reason" => "conditional" }
            next
          end
          if validator.kind == :format
            rule = anchored_format_rule(validator, attribute)
            rule ? @rules << rule : @unsupported << { "attribute" => attribute.to_s, "kind" => "format" }
            next
          end
          if validator.kind == :comparison
            guards = comparison_guards(validator, attribute.to_s, conditions: conditions)
            descriptor = { "attribute" => attribute.to_s, "kind" => "comparison" }
            guards ? register_guards(guards, descriptor) : @unsupported << descriptor
            next
          end
          if validator.kind == :uniqueness
            rule = uniqueness_rule(validator, attribute, conditions: conditions)
            rule ? @uniqueness << rule : @unsupported << { "attribute" => attribute.to_s, "kind" => "uniqueness" }
            next
          end
          rule = validator_rule(validator, attribute, conditions: conditions)
          if rule
            @rules << rule
          else
            @unsupported << { "attribute" => attribute.to_s, "kind" => validator.kind.to_s }
          end
        end
      end
      recover_unique_indexes
    end

    def audit_lifecycle_callbacks
      %i[initialize find touch save create update destroy commit rollback].each do |chain_name|
        chain_method = "_#{chain_name}_callbacks"
        next unless @model.respond_to?(chain_method)

        @model.public_send(chain_method).each do |callback|
          filter = callback.filter
          callback_method = nil
          source = if filter.respond_to?(:source_location)
                     filter.source_location
                   elsif filter.respond_to?(:to_sym)
                     callback_method = @model.instance_method(filter.to_sym)
                     callback_method.source_location
                   end
          next if framework_callback_source?(source&.first)
          next if source.nil? && callback_method&.owner&.name&.start_with?("ActiveRecord::")

          if %i[save create update].include?(chain_name) && callback.kind == :before
            transform = BeforeValidationDefault.recover(@model, callback)
            if transform
              @callback_transforms << transform.merge("chain" => "before_#{chain_name}")
              next
            end
          end

          @unsupported << { "kind" => "lifecycle_callback", "chain" => chain_name.to_s,
                            "callback" => filter.to_s,
                            "source" => source && { "file" => File.basename(source.first), "line" => source.last } }
        end
      end
    rescue StandardError => e
      @unsupported << { "kind" => "lifecycle_callback_scan", "exception" => e.class.name }
    end

    def framework_callback_source?(path)
      return false unless path

      %w[activerecord activemodel activesupport].filter_map do |gem_name|
        Gem.loaded_specs[gem_name]&.full_gem_path
      end.any? do |root|
        File.expand_path(path).start_with?(File.expand_path(root) + File::SEPARATOR)
      end
    end

    def self.prepare_schema!
      connection = ActiveRecord::Base.connection
      user_tables = connection.tables - %w[schema_migrations ar_internal_metadata]
      return unless user_tables.empty?

      if File.file?("db/schema.rb")
        load File.expand_path("db/schema.rb")
      elsif File.directory?("db/migrate")
        ActiveRecord::MigrationContext.new("db/migrate").migrate
      end
    end

    private

    def register_guards(guards, descriptor)
      guards.each do |guard|
        if guard.key?("expression")
          points, coverage = GuardExpression.plan(guard.fetch("expression"))
          return @unsupported << descriptor.merge(coverage) if coverage.key?("reason")

          guard["coverage"] = coverage
          feasible = points.any? { |point| ValidationGuard.matches?(guard, point) }
        else
          feasible = ValidationGuard.satisfiable?(guard)
        end
        return @unsupported << descriptor.merge("reason" => "no_trigger") unless feasible
      end
      @guards.concat(guards)
    end

    def anchored_format_rule(validator, attribute)
      return unless validator.instance_of?(ActiveModel::Validations::FormatValidator)

      name = attribute.to_s
      type = @model.columns_hash[name]&.type
      return unless %i[string text].include?(type)

      options = validator.options
      return unless options.key?(:with)
      return unless (options.keys - %i[with allow_nil allow_blank message]).empty?
      return unless [nil, true, false].include?(options[:allow_nil])
      return unless [nil, true, false].include?(options[:allow_blank])

      regexp = options[:with]
      return unless regexp.is_a?(Regexp) && regexp.options == 0

      rule = {
        "attribute" => name,
        "kind" => "anchored_format",
        "allow_nil" => options[:allow_nil] == true,
        "allow_blank" => options[:allow_blank] == true
      }
      if (match = ANCHORED_FORMAT_PREFIX_SOURCE.match(regexp.source))
        rule["prefix"] = match[1]
      elsif (match = ANCHORED_FORMAT_SUFFIX_SOURCE.match(regexp.source))
        rule["suffix"] = match[1]
      elsif (match = ANCHORED_FORMAT_EXACT_SOURCE.match(regexp.source))
        rule["exact"] = match[1]
      else
        return
      end
      rule
    end

    def comparison_guards(validator, name, conditions: [])
      return unless validator.instance_of?(ActiveModel::Validations::ComparisonValidator)
      return unless @model.columns_hash[name]&.type == :integer

      comparisons = validator.options.except(:message, :if, :unless, :on, :conditions)
      return if comparisons.empty?

      comparisons.map do |kind, bound|
        op = REJECTION_OPERATORS[kind]
        return unless op

        rule = { "attribute" => name, "error" => kind.to_s, "source" => "comparison" }
        condition_rows = conditions
        if bound.is_a?(Symbol) && @model.columns_hash[bound.to_s]&.type == :integer
          rule.merge("expression" => { "columns" => [name, bound.to_s], "operator" => op },
                     "conditions" => condition_rows)
        elsif bound.is_a?(Integer)
          rule.merge("when" => { name => [{ "operator" => op, "bound" => bound }] },
                     "conditions" => condition_rows)
        else
          return
        end
      end
    end

    def validator_rule(validator, attribute, conditions: [])
      name = attribute.to_s
      type = @model.columns_hash[name]&.type
      options = validator.options.except(:message)
      options.delete(:if)
      options.delete(:unless)
      association = @model.reflect_on_association(attribute)
      if validator.kind == :presence && association&.macro == :belongs_to &&
         validator.options[:message] == :required && !association.polymorphic?
        return { "attribute" => association.foreign_key, "kind" => "required_parent" }
      end

      rule = { "attribute" => name, "kind" => validator.kind.to_s }
      rule["conditions"] = conditions unless conditions.empty?
      rule["allow_nil"] = true if options.delete(:allow_nil) == true
      rule["allow_blank"] = true if options.delete(:allow_blank) == true
      case validator.kind
      when :presence
        return unless (options.keys - [:allow_blank]).empty? && %i[string text integer boolean].include?(type)

        rule["column_type"] = type.to_s
      when :absence
        return unless options.empty? && %i[string text integer boolean].include?(type)

        rule["column_type"] = type.to_s
      when :numericality
        return unless type == :integer &&
                      (options.keys - COMPARISONS.keys - %i[only_integer only_numeric odd even in]).empty?
        return unless %i[only_integer only_numeric].all? do |key|
          !options.key?(key) || options[key] == true || options[key] == false
        end
        return if options[:odd] == true && options[:even] == true
        return unless %i[odd even].all? { |key| !options.key?(key) || options[key] == true }

        numeric_range = options[:in]
        return if options.key?(:in) &&
                  (!numeric_range.is_a?(Range) || !numeric_range.begin.is_a?(Integer) ||
                   !numeric_range.end.is_a?(Integer))

        raw_bounds = options.except(:only_integer, :only_numeric, :odd, :even, :in)
        return unless raw_bounds.values.all? do |bound|
          bound.is_a?(Integer) || (bound.is_a?(Symbol) && @model.columns_hash[bound.to_s]&.type == :integer) ||
            finite_real_numeric?(bound)
        end
        bounds = raw_bounds.select { |_operator, bound| bound.is_a?(Integer) }
        decimal_bounds = raw_bounds.filter_map do |operator, bound|
          rational = numericality_bound_rational(bound)
          [operator.to_s, [rational.numerator, rational.denominator]] if rational
        end.to_h
        bound_attributes = raw_bounds.filter_map do |operator, bound|
          [operator.to_s, bound.to_s] if bound.is_a?(Symbol)
        end.to_h

        rule["only_integer"] = options[:only_integer] == true
        rule["only_numeric"] = options[:only_numeric] == true
        rule["decimal_bounds"] = decimal_bounds unless decimal_bounds.empty?
        rule["bound_attributes"] = bound_attributes unless bound_attributes.empty?
        rule["parity"] = options[:odd] ? "odd" : "even" if options[:odd] || options[:even]
        if numeric_range
          rule["range"] = [numeric_range.begin, numeric_range.end]
          rule["exclude_end"] = numeric_range.exclude_end?
        end
        rule["bounds"] = bounds
      when :length
        return unless %i[string text].include?(type) && options.any? &&
                      (options.keys - LENGTH_COMPARISONS.keys).empty? &&
                      options.values.all? { |n| n.is_a?(Integer) && n.between?(0, MAX_PROBE_LENGTH) }

        rule["bounds"] = options
      when :acceptance
        return unless (options.keys - [:accept]).empty?

        choices = options.fetch(:accept, ["1", true])
        return unless choices.is_a?(Array) && choices.size.between?(1, MAX_CHOICES) &&
                      choices.all? { |value| value.is_a?(String) || value == true || value == false }

        rule["choices"] = choices.uniq
      when :inclusion, :exclusion
        return unless options.keys == [:in] || options.keys == [:within]
        choices = options.values.first
        return unless choices.is_a?(Array) && choices.size.between?(1, MAX_CHOICES)
        return unless (type == :integer && choices.all?(Integer)) ||
                      (%i[string text].include?(type) && choices.all?(String))

        rule["column_type"] = type.to_s
        rule["choices"] = choices.uniq
      else
        return
      end
      rule
    end

    def self.boundary_values(rule, attributes: {})
      case rule.fetch("kind")
      when "not_null", "required_parent" then [nil]
      when "presence"
        case rule["column_type"]
        when "integer" then [nil, "", " ", "0", "1", "12x", "x", false, true, 1.5, 0, 1]
        when "boolean" then [nil, "", " ", "0", "1", "false", "False", "off", false, true, 0, 1]
        else [nil, "", " ", "x"]
        end
      when "absence"
        case rule["column_type"]
        when "integer" then [nil, 0, 1]
        when "boolean" then [nil, true, false]
        else [nil, "", " ", "x"]
        end
      when "anchored_format"
        if rule["exact"]
          exact = rule.fetch("exact")
          [nil, "", exact, "#{exact}!", "x#{exact}"]
        else
          match = rule["prefix"] ? "#{rule.fetch('prefix')}sample" : "sample#{rule.fetch('suffix')}"
          mismatch = rule["prefix"] ? "!sample" : "sample!"
          [nil, "", match, mismatch]
        end
      when "format"
        ["", "!", "sample", "A1", "abc", "blocked", "BLOCKED", "first\nsecond"]
      when "inclusion", "exclusion"
        choices = rule.fetch("choices")
        outside = choices.first.is_a?(Integer) ? choices.max + 1 : ""
        outside += "x" while choices.include?(outside)
        [nil, outside] + choices
      when "acceptance"
        choices = rule.fetch("choices")
        outside = choices.all? { |value| value == true || value == false } ? !choices.include?(true) : "__not_accepted__"
        outside = "#{outside}_" while choices.include?(outside)
        [nil, "", false, outside] + choices
      when "length"
        sizes = rule.fetch("bounds").values.flat_map { |n| [n - 1, n, n + 1] }
        [nil, ""] + sizes.select { |n| n >= 0 }.map { |n| "x" * n }
      when "numericality"
        thresholds = rule.fetch("bounds").values + Array(rule["range"]) +
                     rule.fetch("bound_attributes", {}).values.filter_map { |name| attributes[name] if attributes[name].is_a?(Integer) }
        rational_thresholds = rule.fetch("decimal_bounds", {}).values.map { |numerator, denominator| Rational(numerator, denominator) }
        [nil, "", " ", "1", "1.5", "15", "15.0", "14.9", "15.1", 1.5, 15.0, 14.9, 15.1, 16.9,
         "12x", "15x", "x", false, true, 0] +
          thresholds.flat_map { |n| [n - 1, n, n + 1] } +
          rational_thresholds.flat_map { |n| [n - Rational(1, 10), n, n + Rational(1, 10)] }
      end
    end

    def self.accepts?(rule, input, attributes: {})
      active = Array(rule["conditions"]).all? do |condition|
        truth = ruby_truthy?(attributes[condition.fetch("attribute")])
        truth == condition.fetch("truthy")
      end
      return true unless active

      input = cast_column_input(rule["column_type"], input)
      return true if input.nil? && rule["allow_nil"]
      return true if rule["allow_blank"] && blank?(input)

      case rule.fetch("kind")
      when "not_null", "required_parent" then !input.nil?
      when "presence"
        case rule.fetch("column_type")
        when "integer" then !cast_integer(input).nil?
        when "boolean" then cast_boolean(input) == true
        else input.is_a?(String) && !blank?(input)
        end
      when "absence" then input.nil? || blank?(input)
      when "inclusion" then rule.fetch("choices").include?(input)
      when "exclusion" then !rule.fetch("choices").include?(input)
      when "acceptance" then rule.fetch("choices").include?(input)
      when "anchored_format"
        if rule["exact"]
          input.is_a?(String) && input == rule["exact"]
        else
          input.is_a?(String) &&
            (rule["prefix"].nil? || input.start_with?(rule["prefix"])) &&
            (rule["suffix"].nil? || input.end_with?(rule["suffix"]))
        end
      when "format"
        flags = rule.fetch("regexp_options", rule["ignore_case"] ? Regexp::IGNORECASE : 0)
        matches = input.is_a?(String) && Regexp.new(rule.fetch("pattern"), flags).match?(input)
        rule["format_mode"] == "without" ? !matches : matches
      when "length"
        rule.fetch("bounds").all? do |op, bound|
          input.to_s.length.public_send(LENGTH_COMPARISONS.fetch(op.to_sym), bound)
        end
      when "numericality"
        value = parse_numericality_value(input, only_integer: rule["only_integer"] == true,
                                         only_numeric: rule["only_numeric"] == true)
        return rule["allow_nil"] == true if value.nil?
        return false if value == :invalid

        comparisons = rule.fetch("bounds").all? do |op, bound|
          value.public_send(COMPARISONS.fetch(op.to_sym), bound)
        end && rule.fetch("bound_attributes", {}).all? do |op, name|
          bound = cast_integer(attributes[name])
          bound && value.public_send(COMPARISONS.fetch(op.to_sym), bound)
        end && rule.fetch("decimal_bounds", {}).all? do |op, pair|
          bound = Rational(pair.fetch(0), pair.fetch(1))
          value.public_send(COMPARISONS.fetch(op.to_sym), bound)
        end
        range = rule["range"]
        within_range = !range || (value >= range[0] && (rule["exclude_end"] ? value < range[1] : value <= range[1]))
        comparisons && within_range && case rule["parity"]
               when "odd" then value.to_i.odd?
               when "even" then value.to_i.even?
               else true
               end
      end
    end

    def self.parse_numericality_value(input, only_integer: false, only_numeric: false)
      return nil if input.nil? || (input.is_a?(String) && blank?(input))
      return :invalid if only_numeric && !input.is_a?(Numeric)
      return 0.to_r if input == false
      return :invalid if input == true

      if only_integer
        return input.to_r if input.is_a?(Integer)
        return input.to_i.to_r if input.is_a?(String) && input.match?(/\A[+-]?\d+\z/)

        return :invalid
      end

      return input.to_d(Float::DIG).to_r if input.is_a?(Float) && input.finite?
      return input.to_r if input.is_a?(Numeric) && !input.is_a?(Float)
      return input.to_i.to_r if input.is_a?(String) && input.match?(/\A[+-]?\d+\z/)
      return :invalid if input.is_a?(String) && input.match?(/\A[+-]?0[xX]/)

      if input.is_a?(String)
        number = Float(input)
        return :invalid unless number.finite?

        return number.to_d(Float::DIG).to_r
      end

      :invalid
    rescue ArgumentError, TypeError, FloatDomainError
      :invalid
    end

    def self.cast_integer(input)
      return nil if input.nil? || (input.is_a?(String) && blank?(input))
      return 0 if input == false
      return 1 if input == true
      return input.to_i if input.respond_to?(:to_i)

      nil
    end

    def self.cast_column_input(type, input)
      case type
      when "integer" then cast_integer(input)
      when "boolean" then cast_boolean(input)
      else input
      end
    end

    def self.cast_boolean(input)
      return nil if input.nil? || input == ""
      return false if BOOLEAN_FALSE_VALUES.include?(input)

      true
    end

    def persisted_columns
      columns = @model.columns.select { |col| %i[integer boolean string text].include?(col.type) }.map(&:name)
      columns - [@model.primary_key, "created_at", "updated_at", @model.locking_column]
    end

    def update_probes(probes, interactions)
      columns = persisted_columns
      changes = probes.filter_map do |row|
        attribute = row.fetch("attribute")
        next unless columns.include?(attribute)
        # Validation probes may intentionally use pre-cast request values. They
        # are compared on create, but an SQL update comparison must use values
        # that survive the ActiveRecord column caster unchanged.
        next unless @model.type_for_attribute(attribute).cast(row.fetch("input")).eql?(row.fetch("input"))

        [{ attribute => row.fetch("input") }, row["predicted"]]
      end
      changes.concat(interactions.map { |row| [row.fetch("input"), row["predicted"]] })
      return [] if changes.empty?

      key = @model.primary_key
      unless key.is_a?(String) && changes.all? { |attrs, _| (attrs.keys - columns).empty? }
        @unsupported << { "kind" => "update", "reason" => "unsupported_columns_or_primary_key" }
        return []
      end

      count = @model.unscoped.count
      results = []
      @model.transaction(requires_new: true) do
        id = @model.create!(@attributes).id
        relation = @model.unscoped.where(key => id)
        before = persisted_values(relation, columns)
        raise "missing baseline" unless before

        changes.each do |attrs, prediction|
          results << observe_update(relation, columns, before, attrs, prediction, id)
          break unless results.last["rolled_back"]
        end
        raise ActiveRecord::Rollback
      end
      results.each { |row| row["rolled_back"] = false } unless @model.unscoped.count == count
      results
    rescue StandardError => e
      [{ "exception" => e.class.name, "saved" => nil, "rolled_back" => @model.unscoped.count == count }]
    end

    def persisted_values(relation, columns)
      @model.uncached do
        values = relation.pluck(*columns)
        return unless values.length == 1

        columns.zip(columns.one? ? [values.first] : values.first).to_h
      end
    end

    # Compare multisets, preserving duplicate rows without relying on SQL result order.
    # Only aggregate digests leave the isolated app process.
    def database_frame(id)
      self.class.check_database!(@model, @database)
      connection = @model.connection
      @model.uncached do
        tables = connection.tables.sort
        raise "missing target table" unless tables.include?(@model.table_name)

        tables.to_h do |table|
          sql = "SELECT * FROM main.#{connection.quote_column_name(table)}"
          if table == @model.table_name
            key = connection.quote_column_name(@model.primary_key)
            sql += " WHERE #{key} IS NOT #{connection.quote(id)}"
          end
          data = connection.select_all(sql)
          rows = data.rows.map { |values| Digest::SHA256.digest(Marshal.dump(values)) }.sort
          [table, Digest::SHA256.hexdigest(Marshal.dump([data.columns, rows]))]
        end
      end
    end

    def check_commits(report, attributes)
      return if report["status"] == "rollback_failed"

      self.class.check_database!(@model, @database)
      connection = @model.connection
      raise "cannot copy an open transaction" if connection.transaction_open?

      results = Dir.mktmpdir("commit-replay", File.dirname(@database)) do |dir|
        snapshot = File.join(dir, "baseline.sqlite3")
        connection.execute("VACUUM main INTO #{connection.quote(snapshot)}")
        report.fetch("update_probes").map do |probe|
          Dir.mktmpdir("trial", dir) do |trial|
            db = File.join(trial, "probe.sqlite3")
            FileUtils.cp(snapshot, db)
            input = File.join(trial, "input.json")
            output = File.join(trial, "output.json")
            File.write(input, JSON.generate(probe.slice("changes", "predicted").merge("attributes" => attributes)))
            ok = system({ "DATABASE_URL" => "sqlite3:#{db}" }, RbConfig.ruby, "-rbundler/setup", "-r", __FILE__,
                        "-e", "RailsFormal::ActiveRecordRuleReplay.commit_trial(*ARGV)", db, @model.name, output,
                        in: input, out: File::NULL)
            next { "saved" => nil, "exception" => "commit_trial_failed" } unless ok && File.file?(output)

            result = JSON.parse(File.read(output))
            result["same_baseline"] = result["before"] == probe["before"]
            result
          end
        end
      end
      report["committed_updates"] = results
      report["committed_update_sha256"] = Digest::SHA256.hexdigest(JSON.generate([@model.name, results]))
      if results.any? { |row| row["saved"].nil? || !row["same_baseline"] || row["predicted"].nil? }
        report["status"] = "unknown"
      elsif results.any? { |row| row["saved"] != row["predicted"] || !row["persistence_matches"] }
        report["status"] = "counterexample" unless report["status"] == "unknown"
      end
    rescue StandardError => e
      report["status"] = "unknown"
      report["commit_error"] = e.class.name
    end

    def update_observation(before, changes, prediction, id)
      update_transforms = @callback_transforms.reject { |transform| transform["chain"] == "before_create" }
      expected = prediction.nil? ? nil : (prediction ? transform_attributes(before.merge(changes), update_transforms) : before)
      { "changes" => changes, "before" => before, "predicted" => prediction, "expected_after" => expected,
        "count_before" => @model.unscoped.count, "frame_before" => database_frame(id) }
    end

    def apply_update(row, relation, columns, id)
      begin
        record = relation.spawn.take!
        row["saved"] = record.update(row.fetch("changes"))
        row["errors"] = record.errors.details.transform_keys(&:to_s).transform_values do |errors|
          errors.map { |error| error[:error].to_s }
        end
      rescue ActiveRecord::NotNullViolation, ActiveRecord::RecordNotUnique => e
        row.merge!("saved" => false, "exception" => e.class.name)
      rescue StandardError => e
        row.merge!("saved" => nil, "exception" => e.class.name)
      end
      row["after"] = persisted_values(relation, columns)
      row["count_after"] = @model.unscoped.count
      row["frame_after"] = database_frame(id)
      row["changed_tables"] = (row["frame_before"].keys | row["frame_after"].keys).select do |table|
        row["frame_before"][table] != row["frame_after"][table]
      end
      row["persistence_matches"] = row["after"].eql?(row["expected_after"]) && row["count_after"] == row["count_before"] &&
                                   row["changed_tables"].empty?
    end

    def observe_update(relation, columns, before, changes, prediction, id)
      row = update_observation(before, changes, prediction, id)
      @model.transaction(requires_new: true) do
        apply_update(row, relation, columns, id)
        raise ActiveRecord::Rollback
      end
      row["restored"] = persisted_values(relation, columns)
      row["frame_restored"] = database_frame(id)
      row["rolled_back"] = row["restored"].eql?(before) && @model.unscoped.count == row["count_before"] &&
                           row["frame_restored"] == row["frame_before"]
      row
    end

    def observe(attributes)
      before = @model.unscoped.count
      result = {}
      begin
        @model.transaction(requires_new: true) do
          record = @model.new(attributes)
          result["saved"] = record.save
          if @callback_transforms.any?
            reached_transforms = @callback_transforms.reject do |transform|
              transform["chain"] == "before_update" ||
                (%w[before_save before_create].include?(transform["chain"]) && result["saved"] != true)
            end
            expected = transform_attributes(attributes, reached_transforms)
            actual = reached_transforms.to_h do |transform|
              name = transform.fetch("attribute")
              [name, record.public_send(name)]
            end
            unless reached_transforms.empty?
              result["callback_transforms"] = actual
              result["callback_transforms_match"] = actual.all? { |name, value| value == expected[name] }
            end
          end
          result["errors"] = record.errors.details.transform_keys(&:to_s).transform_values do |errors|
            errors.map { |error| error[:error].to_s }
          end
          record.reload if result["saved"]
          raise ActiveRecord::Rollback
        end
      rescue ActiveRecord::NotNullViolation, ActiveRecord::RecordNotUnique => e
        result.merge!("saved" => false, "exception" => e.class.name)
      rescue StandardError => e
        result.merge!("saved" => nil, "exception" => e.class.name)
      end
      result.merge("rolled_back" => @model.unscoped.count == before)
    end

    def transform_attributes(attributes, transforms = @callback_transforms)
      transformed = attributes.transform_keys(&:to_s)
      transforms.each do |rule|
        name = rule.fetch("attribute")
        raw_value = transformed[name]
        cast_value = @model.type_for_attribute(name).cast(raw_value)
        replace = case rule.fetch("kind")
                  when "default_if_nil" then cast_value.nil?
                  when "default_if_falsey" then cast_value.nil? || cast_value == false
                  else false
                  end
        transformed[name] = replace ? rule.fetch("value") : cast_value
      end
      transformed
    end

    def callback_transform_probes
      @callback_transforms.reject { |rule| rule["chain"] == "before_update" }.flat_map do |rule|
        name = rule.fetch("attribute")
        values = case rule.fetch("kind")
                 when "default_if_falsey" then [nil, false, true]
                 when "default_if_nil"
                   case @model.columns_hash.fetch(name).type
                   when :integer
                     [nil, rule.fetch("value"), -1, 0, 1, "", " ", "abc", "0", "1", "1.5", "1e2",
                      false, true, [], {}]
                   when :string, :text then [nil, rule.fetch("value"), "", "value", 0, "0", false, true, [], {}]
                   else [nil, rule.fetch("value")]
                   end
                 else []
                 end
        values.uniq.map do |value|
          observed = observe(@attributes.merge(name => value))
          observed.merge("attribute" => name, "input" => value,
                         "predicted_callback_value" => transform_attributes(@attributes.merge(name => value))[name])
        end
      end
    end

    def callback_transform_update_probes
      @callback_transforms.select { |rule| rule["chain"] == "before_update" }.flat_map do |rule|
        name = rule.fetch("attribute")
        [nil, false, true].map do |value|
          count_before = @model.unscoped.count
          row = nil
          begin
            @model.transaction(requires_new: true) do
              record = @model.new(@attributes)
              raise "callback update baseline did not save" unless record.save

              id = record.public_send(@model.primary_key)
              relation = @model.unscoped.where(@model.primary_key => id)
              before = persisted_values(relation, persisted_columns)
              changes = { name => value }
              predicted_value = transform_attributes(before.merge(changes)).fetch(name)
              row = observe_update(relation, persisted_columns, before, changes, true, id)
              row.merge!("attribute" => name, "input" => value,
                         "predicted_callback_value" => predicted_value,
                         "callback_transforms" => { name => row.dig("after", name) },
                         "callback_transforms_match" => row.dig("after", name) == predicted_value)
              raise ActiveRecord::Rollback
            end
            outer_rolled_back = @model.unscoped.count == count_before
            row["outer_rolled_back"] = outer_rolled_back
            row["rolled_back"] &&= outer_rolled_back
          rescue StandardError => error
            row = { "attribute" => name, "input" => value, "saved" => nil,
                    "rolled_back" => @model.unscoped.count == count_before,
                    "callback_transforms_match" => nil, "exception" => error.class.name }
          end
          row
        end
      end
    end

    def callback_probe_coverage(probes, update_probes = [])
      @callback_transforms.map do |rule|
        source_rows = rule["chain"] == "before_update" ? update_probes : probes
        rows = source_rows.select { |row| row["attribute"] == rule.fetch("attribute") }
        column_type = @model.columns_hash.fetch(rule.fetch("attribute")).type
        observed_states = rows.map do |row|
          value = row["input"]
          value == true ? true : value == false || value.nil? ? false : nil
        end.compact.uniq.sort_by(&:to_s)
        exhaustive_state_domain = rule.fetch("kind") == "default_if_falsey" && column_type == :boolean &&
                                  observed_states == [false, true]
        {
          "attribute" => rule.fetch("attribute"),
          "kind" => rule.fetch("kind"),
          "raw_input_classes_observed" => rows.map { |row| callback_probe_input_class(row["input"]) }.uniq,
          "raw_input_count" => rows.length,
          "raw_input_domain_exhaustive" => false,
          "typed_state_domain_exhaustive" => exhaustive_state_domain,
          "typed_state_domain" => exhaustive_state_domain ? %w[false true] : nil,
          "typed_state_values_observed" => observed_states.map(&:to_s),
          "formal_model" => rule.fetch("formal_model")
        }
      end
    end

    def callback_probe_input_class(value)
      case value
      when NilClass then "nil"
      when TrueClass, FalseClass then "boolean"
      when Integer then "integer"
      when String then "string"
      when Array then "array"
      when Hash then "object"
      else "unsupported_runtime_class"
      end
    end

    def self.blank?(input)
      input.nil? || input == false || (input.respond_to?(:empty?) && input.empty?) ||
        (input.is_a?(String) && input.match?(/\A[[:space:]]*\z/))
    end

    def self.ruby_truthy?(value)
      !value.nil? && value != false
    end

    def conditional_conditions(validator)
      options = validator.options
      return nil if options[:on] || options[:conditions]

      conditions = []
      { if: true, unless: false }.each do |option, required|
        next unless options[option]

        reference = options[option]
        references = reference.is_a?(Array) ? reference : [reference]
        return nil unless references.all? { |candidate| candidate.is_a?(Symbol) }

        references.each do |candidate|
          column = @model.columns_hash[candidate.to_s]
          return nil unless column

          falsey_value, truthy_value = case column.type
                                       when :boolean then [false, true]
                                       when :integer
                                         return nil unless column.null
                                         [nil, 0]
                                       when :string, :text
                                         return nil unless column.null
                                         [nil, ""]
                                       else return nil
                                       end
          conditions << { "attribute" => candidate.to_s, "truthy" => required,
                          "falsey_value" => falsey_value, "truthy_value" => truthy_value }
        end
      end
      conditions
    end

    def finite_real_numeric?(value)
      value.is_a?(Numeric) && value.real? && (!value.respond_to?(:finite?) || value.finite?)
    end

    def numericality_bound_rational(value)
      return unless finite_real_numeric?(value) && !value.is_a?(Integer)

      value.is_a?(Float) ? value.to_d(Float::DIG).to_r : value.to_r
    rescue ArgumentError, TypeError, FloatDomainError
      nil
    end

    def uniqueness_rule(validator, attribute, conditions: [])
      return unless validator.instance_of?(ActiveRecord::Validations::UniquenessValidator)

      name = attribute.to_s
      type = @model.columns_hash[name]&.type
      return unless %i[integer string text].include?(type)

      options = validator.options.except(:message)
      return if options[:conditions] || options[:on]
      options = options.except(:if, :unless)
      return unless (options.keys - %i[scope case_sensitive allow_nil allow_blank]).empty?

      scope = Array(options[:scope]).map(&:to_s)
      return unless scope.all? { |column| @model.columns_hash[column] }

      rule = { "kind" => "uniqueness", "source" => "validation", "columns" => [name], "scope" => scope,
        "case_sensitive" => options.fetch(:case_sensitive, true) != false,
        "allow_nil" => options[:allow_nil] == true, "allow_blank" => options[:allow_blank] == true }
      rule["conditions"] = conditions unless conditions.empty?
      rule
    end

    def recover_unique_indexes
      @model.connection.indexes(@model.table_name).each do |index|
        next unless index.unique
        next if index.columns.include?(@model.primary_key)
        next if @uniqueness.any? { |rule| (rule["columns"] + rule["scope"]).sort == index.columns.sort }

        where = index.where.to_s.strip
        not_null = where[/\A"?(\w+)"?\s+IS NOT NULL\z/i, 1]
        unless where.empty? || not_null
          @unsupported << { "kind" => "unique_index", "name" => index.name, "reason" => "unsupported_where" }
          next
        end
        unless index.columns.all? { |column| %i[integer string text].include?(@model.columns_hash[column]&.type) }
          @unsupported << { "kind" => "unique_index", "name" => index.name, "reason" => "unsupported_column_type" }
          next
        end

        @uniqueness << { "kind" => "uniqueness", "source" => "index", "columns" => index.columns,
                         "scope" => [], "case_sensitive" => true, "allow_nil" => true,
                         "where_not_null" => not_null, "name" => index.name }
      end
    end

    def uniqueness_probes
      return [[], []] if @uniqueness.empty?

      probes = []
      updates = []
      uniqueness_contexts = inactive_uniqueness_contexts
      @model.transaction(requires_new: true) do
        occupied_attrs = occupied_attributes
        occupied = @model.create!(occupied_attrs)
        @uniqueness.each do |rule|
          fresh = nil
          uniqueness_cases(rule, occupied_attrs, contexts: uniqueness_contexts).each do |attrs, predicted|
            observation = observe(attrs)
            unique_keys = rule.fetch("columns") + rule.fetch("scope")
            fresh ||= attrs if predicted && observation["saved"] &&
                               attrs.slice(*unique_keys) != occupied_attrs.slice(*unique_keys) &&
                               !skip_uniqueness?(rule, attrs)
            input_names = rule.fetch("columns") + rule.fetch("scope") +
                          Array(rule["conditions"]).map { |condition| condition.fetch("attribute") }
            probes << observation.merge("rule" => rule, "input" => attrs.slice(*input_names),
                                        "predicted" => predicted)
          end
          updates.concat(uniqueness_updates(rule, occupied, fresh))
        end
        occupied.destroy!
        raise ActiveRecord::Rollback
      end
      [probes, updates]
    rescue StandardError => e
      [[{ "saved" => nil, "predicted" => nil, "rolled_back" => false, "exception" => e.class.name }], updates]
    end

    def uniqueness_updates(rule, occupied, fresh)
      key = @model.primary_key
      columns = persisted_columns
      names = (rule["columns"] + rule["scope"] + [rule["where_not_null"]] +
        Array(rule["conditions"]).map { |condition| condition.fetch("attribute") }).compact.uniq
      unless key.is_a?(String) && (names - columns).empty?
        @unsupported << { "kind" => "uniqueness_update", "reason" => "unsupported_columns_or_primary_key" }
        return []
      end

      owner = @model.unscoped.where(key => occupied.id)
      initial = persisted_values(owner, columns)
      active_conditions = Array(rule["conditions"]).to_h do |condition|
        value = condition.fetch(condition.fetch("truthy") ? "truthy_value" : "falsey_value")
        [condition.fetch("attribute"), value]
      end
      changes = initial.slice(*names).merge(active_conditions)
      same = observe_update(owner, columns, initial, changes, true, occupied.id)
      context = { "rule" => rule, "occupied" => changes, "occupied_id" => occupied.id }
      results = [same.merge(context, "case" => "same_owner", "updating_id" => occupied.id)]
      return results unless fresh && same["rolled_back"] && !skip_uniqueness?(rule, changes)

      @model.transaction(requires_new: true) do
        other_id = @model.create!(fresh).id
        other = @model.unscoped.where(key => other_id)
        before = persisted_values(other, columns)
        conflict = observe_update(other, columns, before, changes, false, other_id)
        conflict["rolled_back"] &&= persisted_values(owner, columns).eql?(initial)
        results << conflict.merge(context, "case" => "other_owner", "updating_id" => other_id)
        raise ActiveRecord::Rollback
      end
      results
    end

    def occupied_attributes
      attrs = @attributes.dup
      @uniqueness.each do |rule|
        next unless rule["where_not_null"]

        name = rule["where_not_null"]
        attrs[name] = alternate_value(name, attrs[name]) if attrs[name].nil?
      end
      attrs
    end

    def uniqueness_cases(rule, occupied, contexts: [{}])
      keys = rule["columns"] + rule["scope"]
      other_unique_attributes = @uniqueness.reject { |candidate| candidate.equal?(rule) }
        .flat_map { |candidate| candidate.fetch("columns") }.uniq
      conditions = Array(rule["conditions"])
      variants = conditions.reduce([{}]) do |rows, condition|
        name = condition.fetch("attribute")
        rows.flat_map do |row|
          [condition.fetch("falsey_value"), condition.fetch("truthy_value")].map do |value|
            row.merge(name => value)
          end
        end
      end
      variants = [{}] if variants.empty?
      contexts.flat_map do |inactive_context|
        duplicate = @attributes.merge(inactive_context).merge(occupied.slice(*keys))
        other_unique_attributes.each do |name|
          duplicate[name] = alternate_value(name, duplicate[name]) unless keys.include?(name)
        end
        cases = [[duplicate, :duplicate]]
        varied = varied_unique_column(rule)
        fresh = duplicate.merge(varied => alternate_value(varied, duplicate[varied]))
        cases << [fresh, :valid] unless fresh[varied] == duplicate[varied]
        if rule["scope"].any?
          scoped = duplicate.merge(rule["scope"].first => alternate_value(rule["scope"].first, duplicate[rule["scope"].first]))
          cases << [scoped, :valid] unless scoped[rule["scope"].first] == duplicate[rule["scope"].first]
        end
        if rule["where_not_null"]
          nulled = duplicate.merge(rule["where_not_null"] => nil)
          cases << [nulled, :valid]
        elsif rule["allow_nil"]
          nulled = duplicate.merge(rule["columns"].first => nil)
          cases << [nulled, :valid]
        end
        variants.flat_map do |variant|
          cases.map do |attrs, kind|
            candidate = attrs.merge(variant)
            predicted = if kind == :duplicate
                          skip_uniqueness?(rule, candidate)
                        else
                          column_rules_accept?(candidate)
                        end
            [candidate, predicted]
          end
        end
      end.uniq { |attrs, _| attrs }
    end

    def inactive_uniqueness_contexts
      conditions = @uniqueness.flat_map do |rule|
        Array(rule["conditions"]).map do |condition|
          inactive = condition.fetch(condition.fetch("truthy") ? "falsey_value" : "truthy_value")
          active = condition.fetch(condition.fetch("truthy") ? "truthy_value" : "falsey_value")
          [condition.fetch("attribute"), inactive, active]
        end
      end
      conditions.reduce([{}]) do |contexts, (name, inactive_value, active_value)|
        contexts.flat_map do |context|
          if context.key?(name)
            [inactive_value, active_value].include?(context[name]) ? [context] : []
          else
            [context.merge(name => inactive_value), context.merge(name => active_value)]
          end
        end
      end.uniq
    end

    def varied_unique_column(rule)
      foreign_keys = @model.reflect_on_all_associations(:belongs_to).map(&:foreign_key)
      rule["columns"].find { |column| !foreign_keys.include?(column) } || rule["columns"].last
    end

    def skip_uniqueness?(rule, attrs)
      return true unless Array(rule["conditions"]).all? do |condition|
        truth = self.class.ruby_truthy?(attrs[condition.fetch("attribute")])
        truth == condition.fetch("truthy")
      end

      value = attrs[varied_unique_column(rule)]
      return true if rule["where_not_null"] && attrs[rule["where_not_null"]].nil?
      return true if rule["allow_nil"] && value.nil?
      return true if rule["allow_blank"] && self.class.blank?(value)

      false
    end

    def column_rules_accept?(attrs)
      @rules.all? do |rule|
        !attrs.key?(rule["attribute"]) || self.class.accepts?(rule, attrs[rule["attribute"]], attributes: attrs)
      end &&
        @guards.none? { |guard| ValidationGuard.matches?(guard, attrs) }
    end

    def alternate_value(name, current)
      column = @model.columns_hash.fetch(name)
      candidate = case column.type
                  when :integer then current.is_a?(Integer) ? current + 1 : 1
                  else
                    base = current.is_a?(String) && !current.empty? ? current : "sample"
                    "#{base}x"
                  end
      rules = @rules.select { |rule| rule["attribute"] == name }
      return candidate if rules.all? { |rule| self.class.accepts?(rule, candidate) }

      (rules.flat_map { |rule| self.class.boundary_values(rule, attributes: @attributes || {}) } + [candidate]).find do |value|
        value != current && rules.all? { |rule| self.class.accepts?(rule, value) }
      end || candidate
    end
  end
end
