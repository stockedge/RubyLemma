# frozen_string_literal: true

# Client for the real Rails leave-policy probe. It deliberately spawns a fresh
# process: Rails boot, schema creation, and DB rollback stay independent from
# the Minitest process, so an execution cannot be confused with an in-process
# model evaluation.
require "json"
require "open3"
require "rbconfig"
require "tempfile"

module RailsLeavePolicyProbeClient
  ROOT = File.expand_path("../..", __dir__)
  RUNNER = File.join(ROOT, "test/support/rails_leave_policy_probe.rb")

  module_function

  # The platform sqlite3 gem on this Windows host links against a DLL that is
  # absent. The source build has a working native extension; prepend its lib
  # directory only when that build exists, otherwise let the installed gem win.
  def sqlite_source_lib
    candidates = Gem::Specification.find_all_by_name("sqlite3").map(&:full_gem_path)
    candidates.find do |path|
      File.file?(File.join(path, "lib", "sqlite3", "sqlite3_native.so")) && !path.include?("mingw")
    end&.then { |path| File.join(path, "lib") }
  rescue StandardError
    nil
  end

  def environment
    env = ENV.to_h
    %w[BUNDLE_GEMFILE BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each { |name| env.delete(name) }
    source = sqlite_source_lib
    env["RUBYLIB"] = [source, env["RUBYLIB"]].compact.reject(&:empty?).join(File::PATH_SEPARATOR) if source
    env
  end

  def available?
    return @available unless @available.nil?

    @available = File.file?(RUNNER) && File.file?(File.join(ROOT, "rails_example/config/environment.rb"))
  end

  def run(scenarios)
    raise "Rails probe is not available" unless available?

    Tempfile.create(["rails_leave_probe", ".json"]) do |file|
      file.write(JSON.generate("scenarios" => scenarios))
      file.flush
      stdout, stderr, status = Open3.capture3(environment, RbConfig.ruby, RUNNER, file.path, chdir: ROOT)
      unless status.success?
        raise "Rails probe failed (#{status.exitstatus}): #{stderr.lines.last(5).join}#{stdout.lines.last(5).join}"
      end

      line = stdout.lines.reverse.find { |candidate| candidate.lstrip.start_with?("{") }
      raise "Rails probe produced no JSON: #{stdout.lines.last(5).join}#{stderr.lines.last(5).join}" unless line

      JSON.parse(line)
    end
  end
end
