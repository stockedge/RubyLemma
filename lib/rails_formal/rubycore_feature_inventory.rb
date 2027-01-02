# frozen_string_literal: true

require "json"
require "open3"
require "timeout"

module RailsFormal
  # Feature-level inventory and CRuby/RubyCore differential matrix for the
  # vendored RubyCore CESK engine. File-level decoder coverage is not used as
  # the denominator: each supported feature and each explicitly unsupported
  # boundary is counted once and every axis has an explicit status. A missing
  # Ruby 4 interpreter, a resource-limited run, an unexpected acceptance, or a
  # missing grammar/semantics link blocks the matrix instead of producing a
  # green result.
  module RubyCoreFeatureInventory
    ROOT = File.expand_path("../..", __dir__)
    INVENTORY = File.join(ROOT, "rails_formal", "assurance", "rubycore_feature_inventory.json")
    AXES = %w[grammar semantics proof measured].freeze
    PROOF_STATUSES = %w[proved_restricted_subset unproved_against_mri unsupported].freeze
    MEASURED_STATUSES = %w[fixture_present matched mismatched blocked unsupported].freeze
    NEGATIVE_ACCEPTED_STATUSES = %w[fail_closed].freeze
    BOUNDARY_ERRORS = {
      "eval_of_string" => "eval of string",
      "backtick_process" => "backtick x-string (spawns an external process",
      "threads" => "unmodeled constant Thread",
      "fibers" => "unmodeled constant Fiber",
      "clock_reads" => "unmodeled constant Time",
      "randomness" => "unmodeled method Object#srand",
      "filesystem_io" => "File.read: no such file (Errno::ENOENT gated",
      "process_control" => "unmodeled method Object#exit",
      "native_marshalling" => "unmodeled constant Marshal",
      "require_unmodeled_library" => "require of an unmodeled library: socket"
    }.freeze
    BOUNDARY_ACCEPTED_STATUSES = %w[fail_closed].freeze
    DEFAULT_TIMEOUT_SECONDS = Integer(ENV.fetch("RUBYCORE_FIXTURE_TIMEOUT_SECONDS", "20"))
    DEFAULT_FUEL = 1_000_000
    class InvalidInventory < StandardError; end

    module_function

    def load(root: ROOT)
      JSON.parse(File.read(File.join(root, "rails_formal", "assurance", "rubycore_feature_inventory.json"), encoding: "utf-8"))
    end

    def nonempty_strings?(value)
      value.is_a?(Array) && !value.empty? && value.all? { |item| item.is_a?(String) && !item.empty? }
    end

    # Maps a semantics entry such as `RubyCore.Interp.Kont` to the vendored
    # Lean module file that must exist for the claim to be linked.
    def semantics_relative_path(entry)
      parts = entry.split(".")
      return nil unless parts.first == "RubyCore" && parts.length >= 2
      return nil unless parts.all? { |part| part.match?(/\A[A-Z][A-Za-z0-9_']*\z/) }

      File.join("vendor", "ruby-lean", "ruby-lean", *parts) + ".lean"
    end

    def validate(document, root: ROOT)
      features = document.fetch("features")
      raise InvalidInventory, "features must be a nonempty array" unless features.is_a?(Array) && !features.empty?

      boundaries = document.fetch("unsupported_boundaries", [])
      raise InvalidInventory, "unsupported_boundaries must be an array" unless boundaries.is_a?(Array)

      errors = []
      ids = features.map { |feature| feature.fetch("id") }
      boundary_ids = boundaries.map { |boundary| boundary.fetch("id") }
      all_ids = ids + boundary_ids
      errors << "duplicate feature ids: #{all_ids.tally.select { |_id, count| count > 1 }.keys.join(', ')}" unless all_ids.uniq.length == all_ids.length
      features.each do |feature|
        missing = AXES.reject { |axis| feature.key?(axis) }
        errors << "#{feature['id']}: missing axes #{missing.join(', ')}" unless missing.empty?
        %w[grammar semantics].each do |axis|
          errors << "#{feature['id']}: #{axis} must list at least one nonempty node/module" unless nonempty_strings?(feature[axis])
        end
        unless PROOF_STATUSES.include?(feature["proof"])
          errors << "#{feature['id']}: invalid proof status #{feature['proof'].inspect}"
        end
        unless MEASURED_STATUSES.include?(feature["measured"])
          errors << "#{feature['id']}: invalid measured status #{feature['measured'].inspect}"
        end
        unless feature["proof"] == "proved_restricted_subset" || Array(feature["proof_evidence"]).empty? || nonempty_strings?(feature["proof_evidence"])
          errors << "#{feature['id']}: proof_evidence must list theorem declarations"
        end
        %w[fixtures negative_fixtures].each do |key|
          errors << "#{feature['id']}: empty #{key}" unless nonempty_strings?(feature[key])
        end
        Array(feature["fixtures"]).each do |path|
          errors << "#{feature['id']}: missing fixture #{path}" unless File.file?(File.join(root, path))
        end
        Array(feature["negative_fixtures"]).each do |path|
          errors << "#{feature['id']}: missing negative fixture #{path}" unless File.file?(File.join(root, path))
        end
      end
      boundaries.each do |boundary|
        errors << "#{boundary['id']}: boundary needs a reason" if boundary["reason"].to_s.strip.empty?
        path = boundary["fixture"].to_s
        errors << "#{boundary['id']}: boundary needs a fixture" if path.empty?
        errors << "#{boundary['id']}: missing boundary fixture #{path}" unless File.file?(File.join(root, path))
        unless boundary.fetch("expected_cruby", "accepted") == "accepted"
          errors << "#{boundary['id']}: only CRuby-accepted boundary fixtures are meaningful"
        end
      end
      denominator = document.fetch("denominator")
      errors << "denominator feature_count does not match the inventory" unless denominator.fetch("feature_count") == features.length
      errors << "denominator must count all four axes" unless denominator.fetch("axes_per_feature") == AXES.length
      expected_boundaries = denominator["unsupported_boundary_count"]
      errors << "denominator unsupported_boundary_count does not match" unless expected_boundaries.nil? || expected_boundaries == boundaries.length
      expected_candidates = denominator["candidate_feature_count"]
      if expected_candidates && expected_candidates != features.length + boundaries.length
        errors << "denominator candidate_feature_count does not match features + boundaries"
      end
      limits = document.fetch("resource_limits", {})
      errors << "resource_limits.timeout_seconds must be positive" unless limits.empty? || limits.fetch("timeout_seconds", 0).positive?
      errors << "resource_limits.fuel must be positive" unless limits.empty? || limits.fetch("fuel", 0).positive?

      semantics = semantics_links(features, root: root)
      errors.concat(semantics.fetch("missing").map { |entry| "semantics module is not vendored: #{entry}" })

      {
        "status" => errors.empty? ? "valid" : "invalid",
        "feature_count" => features.length,
        "axis_count" => features.length * AXES.length,
        "unsupported_boundary_count" => boundaries.length,
        "candidate_feature_count" => features.length + boundaries.length,
        "denominator" => denominator,
        "axis_counts" => AXES.to_h { |axis| [axis, features.count { |feature| feature.key?(axis) }] },
        "proof_counts" => features.map { |feature| feature["proof"] }.tally,
        "measured_counts" => features.map { |feature| feature["measured"] }.tally,
        "semantics" => semantics,
        "errors" => errors
      }
    end

    def semantics_links(features, root: ROOT)
      entries = features.flat_map { |feature| Array(feature["semantics"]) }.uniq
      missing = entries.reject do |entry|
        relative = semantics_relative_path(entry)
        relative && File.file?(File.join(root, relative))
      end
      { "checked" => entries.length, "missing" => missing, "status" => missing.empty? ? "linked" : "broken" }
    end

    def ruby4?(ruby_bin)
      output, _error, status = Open3.capture3(ruby_bin, "-e", "print RUBY_VERSION")
      status.success? && Gem::Version.new(output) >= Gem::Version.new("4.0")
    rescue ArgumentError
      false
    end

    def ruby_version(ruby_bin)
      output, _error, status = Open3.capture3(ruby_bin, "-e", "print RUBY_VERSION")
      status.success? ? output.strip : nil
    rescue StandardError
      nil
    end

    def rubycore_version(root)
      File.read(File.join(root, "vendor", "ruby-lean", "VERSION"), encoding: "utf-8").strip
    rescue StandardError
      nil
    end

    # `lake build` names the executable `rubycore.exe` on Windows. The Lean
    # importer accepts RUBYCORE_BIN, so the matrix resolves the suffix here
    # instead of changing the compiler's default path.
    def rubycore_executable(root)
      path = File.join(root, "vendor", "ruby-lean", "ruby-lean", ".lake", "build", "bin", "rubycore")
      File.file?("#{path}.exe") && !File.file?(path) ? "#{path}.exe" : path
    end

    def normalize_result(text)
      # stdout is observable. Parsing JSON would conflate 1 and 1.0, and
      # stripping whitespace would hide a missing newline.
      text.gsub("\r\n", "\n")
    end

    def timeout_seconds(document)
      document.fetch("resource_limits", {}).fetch("timeout_seconds", DEFAULT_TIMEOUT_SECONDS)
    end

    def fuel(document)
      document.fetch("resource_limits", {}).fetch("fuel", DEFAULT_FUEL)
    end

    class FailedStatus
      def success? = false
    end

    FAILED_STATUS = FailedStatus.new

    # Captures a child process with a hard timeout and kills it on expiry.
    # `Open3.capture3` has no timeout, so an infinite Ruby/RubyCore loop would
    # otherwise hang the whole matrix and be misreported as coverage.
    def capture_with_timeout(seconds, env, *command, chdir:)
      Open3.popen3(env, *command, chdir: chdir) do |stdin, stdout, stderr, waiter|
        stdin.close
        out_reader = Thread.new do
          stdout.read
        rescue IOError
          ""
        end
        err_reader = Thread.new do
          stderr.read
        rescue IOError
          ""
        end
        if waiter.join(seconds)
          [out_reader.value, err_reader.value, waiter.value]
        else
          begin
            Process.kill("KILL", waiter.pid)
          rescue StandardError
            # The child may already have exited between join and kill.
          end
          waiter.join
          begin
            stdout.close unless stdout.closed?
          rescue IOError
            nil
          end
          begin
            stderr.close unless stderr.closed?
          rescue IOError
            nil
          end
          [out_reader.value.to_s, "timeout after #{seconds}s", FAILED_STATUS]
        end
      end
    end

    # Injected runners are wrapped so a hung fake cannot hang the matrix.
    # This cannot kill the fake's work, but the report fails closed.
    def with_timeout(seconds)
      Timeout.timeout(seconds) { yield }
    rescue Timeout::Error
      ["", "timeout after #{seconds}s", FAILED_STATUS]
    end

    def default_cruby_runner(root, ruby_bin, seconds: DEFAULT_TIMEOUT_SECONDS)
      lambda do |path|
        capture_with_timeout(seconds, {}, ruby_bin, path, chdir: root)
      end
    end

    def default_rubycore_runner(root, seconds: DEFAULT_TIMEOUT_SECONDS, fuel: DEFAULT_FUEL)
      lambda do |path, ruby_bin|
        env = {
          "PATH" => [File.expand_path("~/.elan/bin"), ENV.fetch("PATH", "")].join(File::PATH_SEPARATOR),
          "RUBYCORE_BIN" => rubycore_executable(root)
        }
        capture_with_timeout(seconds, env, "lake", "-q", "exe", "lean_ruby", "import-ruby-dynamic",
                             "--source", path, "--ruby", ruby_bin, "--fuel", fuel.to_s, "--run", chdir: root)
      end
    end

    def rubycore_output(text)
      parsed = JSON.parse(text)
      unless parsed.is_a?(Hash) && parsed["stdout"].is_a?(String) &&
             [true, false].include?(parsed["timed_out"]) && parsed.key?("exception")
        return { "status" => "decoder_error", "reason" => "invalid RubyCore result envelope" }
      end
      return { "status" => "timed_out", "reason" => "RubyCore timed out" } if parsed["timed_out"]
      return { "status" => "exception", "reason" => parsed["exception"].to_s } if parsed["exception"]

      { "status" => "ok", "value" => normalize_result(parsed["stdout"].to_s) }
    rescue JSON::ParserError => error
      { "status" => "decoder_error", "reason" => error.message }
    end

    def resource_limit_reason(observed, stderr)
      return "RubyCore timed out" if observed["status"] == "timed_out" || stderr.to_s.match?(/timeout after|timed out/i)
      return "RubyCore ran out of fuel" if stderr.to_s.include?("out of fuel")

      nil
    end

    def rejection_status(cruby_status, status, stdout, stderr, observed, expected)
      return "invalid_fixture" unless cruby_status.success?
      return "blocked" if resource_limit_reason(observed, stderr)
      return "unexpected_accept" if status.success? && observed["status"] == "ok"
      # The bridge exits with 3 for import errors. A nonzero exit alone can
      # also mean a missing tool, an invalid command or an unrelated failure.
      return "blocked" unless expected && status.respond_to?(:exitstatus) && status.exitstatus == 3
      return "blocked" unless stdout.strip.empty? && stderr.strip.match?(/\AError: #{Regexp.escape(expected)}(?:\s|\z)/)

      "fail_closed"
    end

    # Best-effort grammar-axis check: every node named in the inventory must
    # actually occur in the fixture parsed by the running CRuby's Prism.
    def prism_nodes(path)
      require "prism"
      nodes = []
      walk = lambda do |node|
        nodes << node.class.name.split("::").last
        node.compact_child_nodes.each { |child| walk.call(child) }
      end
      parsed = Prism.parse_file(path)
      return nil unless parsed.success?

      walk.call(parsed.value)
      nodes.uniq
    rescue LoadError
      nil
    rescue StandardError
      nil
    end

    def grammar_check(feature, path)
      observed = prism_nodes(path)
      return { "status" => "unavailable", "required" => feature["grammar"], "observed" => [] } if observed.nil?

      missing = Array(feature["grammar"]).reject { |node| observed.include?(node) }
      {
        "status" => missing.empty? ? "matched" : "missing",
        "required" => feature["grammar"],
        "observed" => observed,
        "missing" => missing
      }
    end

    def run_matrix(document = load, ruby_bin: ENV.fetch("RUBY4_BIN", "ruby"), root: ROOT,
                   cruby_runner: nil, rubycore_runner: nil, ruby4_check: nil)
      validation = validate(document, root: root)
      return { "status" => "invalid", "validation" => validation } unless validation.fetch("status") == "valid"
      ruby4_check ||= -> { ruby4?(ruby_bin) }
      unless ruby4_check.call
        return { "status" => "blocked", "reason" => "Ruby >= 4.0 is required for the RubyCore decoder",
                 "validation" => validation, "features" => [] }
      end

      seconds = timeout_seconds(document)
      fuel_limit = fuel(document)
      cruby_runner ||= default_cruby_runner(root, ruby_bin, seconds: seconds)
      rubycore_runner ||= default_rubycore_runner(root, seconds: seconds, fuel: fuel_limit)
      features = document.fetch("features").map do |feature|
        positive = Array(feature["fixtures"]).map do |relative|
          path = File.join(root, relative)
          cruby_out, cruby_err, cruby_status = cruby_runner.call(path)
          rubycore_out, rubycore_err, rubycore_status = rubycore_runner.call(path, ruby_bin)
          expected = normalize_result(cruby_out)
          observed = rubycore_output(rubycore_out)
          actual = observed["value"]
          limit = resource_limit_reason(observed, rubycore_err)
          grammar = grammar_check(feature, path)
          status =
            if !cruby_status.success?
              "mismatched"
            elsif limit
              "blocked"
            elsif !rubycore_status.success? || observed["status"] != "ok"
              "mismatched"
            elsif grammar.fetch("status") != "matched"
              "mismatched"
            elsif actual == expected
              "matched"
            else
              "mismatched"
            end
          {
            "fixture" => relative,
            "status" => status,
            "expected" => expected,
            "actual" => actual,
            "rubycore_status" => observed["status"],
            "grammar" => grammar,
            "reason" => limit || observed["reason"] || (cruby_status.success? ? nil : cruby_err.lines.first(6).join.strip)
          }
        end
        negative = Array(feature["negative_fixtures"]).map do |relative|
          path = File.join(root, relative)
          _cruby_out, _cruby_err, cruby_status = cruby_runner.call(path)
          rubycore_out, rubycore_err, rubycore_status = rubycore_runner.call(path, ruby_bin)
          observed = rubycore_output(rubycore_out)
          limit = resource_limit_reason(observed, rubycore_err)
          status = rejection_status(cruby_status, rubycore_status, rubycore_out, rubycore_err, observed,
                                    BOUNDARY_ERRORS.fetch("require_unmodeled_library"))
          grammar = grammar_check(feature, path)
          status = "invalid_fixture" unless grammar.fetch("status") == "matched"
          {
            "fixture" => relative,
            "status" => status,
            "grammar" => grammar,
            "cruby_accepted" => cruby_status.success?,
            "rubycore_status" => status == "fail_closed" ? "rejected" : observed["status"],
            "resource_limited" => !limit.nil?,
            "reason" => limit || (rubycore_err.empty? ? observed["reason"] : rubycore_err.lines.first(6).join.strip)
          }
        end
        positive_ok = !positive.empty? && positive.all? { |item| item.fetch("status") == "matched" }
        negative_ok = negative.all? { |item| NEGATIVE_ACCEPTED_STATUSES.include?(item.fetch("status")) }
        measured =
          if feature["proof"] == "unsupported"
            "unsupported"
          elsif (positive + negative).any? { |item| item.fetch("status") == "blocked" }
            "blocked"
          elsif positive_ok && negative_ok
            "matched"
          else
            "mismatched"
          end
        feature.merge("measured" => measured, "positive" => positive, "negative" => negative)
      end

      boundaries = Array(document["unsupported_boundaries"]).map do |boundary|
        relative = boundary.fetch("fixture")
        path = File.join(root, relative)
        _cruby_out, _cruby_err, cruby_status = cruby_runner.call(path)
        rubycore_out, rubycore_err, rubycore_status = rubycore_runner.call(path, ruby_bin)
        observed = rubycore_output(rubycore_out)
        status = rejection_status(cruby_status, rubycore_status, rubycore_out, rubycore_err, observed,
                                  BOUNDARY_ERRORS[boundary.fetch("id")])
        boundary.merge(
          "status" => status,
          "cruby_accepted" => cruby_status.success?,
          "rubycore_status" => status == "fail_closed" ? "rejected" : observed["status"],
          "reason" => rubycore_err.empty? ? observed["reason"] : rubycore_err.lines.first(6).join.strip
        )
      end

      counts = {
        "features" => features.length,
        "matched" => features.count { |feature| feature.fetch("measured") == "matched" },
        "mismatched" => features.count { |feature| feature.fetch("measured") == "mismatched" },
        "blocked" => features.count { |feature| feature.fetch("measured") == "blocked" },
        "unsupported_features" => features.count { |feature| feature.fetch("measured") == "unsupported" },
        "supported_denominator" => features.length,
        "unsupported_boundaries" => boundaries.length,
        "fail_closed_boundaries" => boundaries.count { |boundary| boundary.fetch("status") == "fail_closed" },
        "unexpected_accepts" => boundaries.count { |boundary| boundary.fetch("status") == "unexpected_accept" },
        "invalid_boundary_fixtures" => boundaries.count { |boundary| boundary.fetch("status") == "invalid_fixture" },
        "candidate_denominator" => features.length + boundaries.length,
        "axes" => AXES.to_h { |axis| [axis, features.length] }
      }
      matched_status = features.all? { |feature| %w[matched unsupported].include?(feature.fetch("measured")) } &&
                       boundaries.all? { |boundary| boundary.fetch("status") == "fail_closed" }
      {
        "status" => matched_status ? "measured" : "incomplete",
        "validation" => validation,
        "environment" => {
          "ruby_version" => ruby_version(ruby_bin),
          "ruby_bin" => File.basename(ruby_bin),
          "rubycore_version" => rubycore_version(root),
          "rubycore_fuel" => fuel_limit,
          "fixture_timeout_seconds" => seconds,
          "prism_version" => defined?(Prism::VERSION) ? Prism::VERSION : nil
        },
        "denominator" => {
          "supported_features" => features.length,
          "unsupported_boundaries" => boundaries.length,
          "candidates" => features.length + boundaries.length,
          "axes_per_feature" => AXES.length
        },
        "features" => features,
        "unsupported_boundaries" => boundaries,
        "counts" => counts,
        "resource_limits" => { "timeout_seconds" => seconds, "fuel" => fuel_limit }
      }
    end
  end
end
