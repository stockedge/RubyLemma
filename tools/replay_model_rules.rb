# frozen_string_literal: true

require "json"
require "digest"
require "optparse"
require "tmpdir"
require "rbconfig"
require_relative "../lib/rails_formal/runtime_source_manifest"

Encoding.default_external = Encoding::UTF_8 if Encoding.default_external == Encoding::US_ASCII

options = {}
parser = OptionParser.new do |o|
  o.banner = "Usage: ruby tools/replay_model_rules.rb --allow-execution --root APP (--all-models | --model CLASS [--attributes JSON]) | --root APP --verify-report PATH"
  o.on("--allow-execution", "Run trusted application code and callbacks in test mode") { options[:allow] = true }
  o.on("--root PATH") { |v| options[:root] = File.realpath(v) }
  o.on("--all-models", "Discover models and generate initial records") { options[:all] = true }
  o.on("--model CLASS") { |v| options[:model] = v }
  o.on("--attributes JSON") { |v| options[:attributes] = JSON.parse(v) }
  o.on("--verify-report PATH", "Check a saved replay report's source/toolchain provenance without running app code") { |v| options[:verify_report] = v }
end

begin
  parser.parse!
  if options[:verify_report]
    raise ArgumentError, "--root required for report verification" unless options[:root]
    raise ArgumentError, "--allow-execution and replay selection are not used with --verify-report" if
      options[:allow] || options[:all] || options[:model] || options.key?(:attributes)
    raise ArgumentError, parser.banner unless ARGV.empty? && File.directory?(options[:root])
    report = JSON.parse(File.read(File.realpath(options[:verify_report]), encoding: "utf-8"))
    library = File.expand_path("../lib/rails_formal/active_record_rule_replay.rb", __dir__)
    result = RailsFormal::RuntimeSourceManifest.verify_report(
      report, root: options[:root], replay_tool: __FILE__, replay_library: library
    )
    puts JSON.pretty_generate(result)
    exit(result["status"] == "provenance_verified" ? 0 : 1)
  end
  raise ArgumentError, "--allow-execution required for trusted apps" unless options[:allow]
  if options[:all] && (options[:model] || options.key?(:attributes))
    raise ArgumentError, "choose --all-models or --model with optional --attributes"
  end
  raise ArgumentError, parser.banner unless ARGV.empty? && options[:root] &&
    (options[:all] || options[:model]&.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)) &&
    (!options.key?(:attributes) || options[:attributes].is_a?(Hash))
  root = options.fetch(:root)
  raise ArgumentError, "missing Gemfile" unless File.file?(File.join(root, "Gemfile"))
  bootable = File.file?(File.join(root, "config/environment.rb")) ||
             ((File.file?(File.join(root, "db/schema.rb")) || File.directory?(File.join(root, "db/migrate"))) &&
              File.directory?(File.join(root, "app/models")))
  raise ArgumentError, "missing config/environment.rb or ActiveRecord models and schema" unless bootable
  Dir.mktmpdir("model-replay") do |dir|
    database = File.join(dir, "probe.sqlite3")
    result = File.join(dir, "result.json")
    input = File.join(dir, "attributes.json")
    File.write(input, JSON.generate(options[:attributes]))
    env = { "RAILS_ENV" => "test", "RACK_ENV" => "test", "DATABASE_URL" => "sqlite3:#{database}",
            "BUNDLE_GEMFILE" => File.join(root, "Gemfile") }
    library = File.expand_path("../lib/rails_formal/active_record_rule_replay", __dir__)
    ok = system(env, RbConfig.ruby, "-rbundler/setup", "-r", library, "-e", "RailsFormal::ActiveRecordRuleReplay.run_app(*ARGV)",
                database, options[:model].to_s, result, chdir: root, in: input, out: File::NULL)
    raise ArgumentError, "model replay did not complete" unless ok && File.file?(result)

    report = JSON.parse(File.read(result))
    source_manifest = RailsFormal::RuntimeSourceManifest.build(root)
    dependency_manifest = RailsFormal::RuntimeSourceManifest.dependency_manifest(root)
    replay_library = File.expand_path("../lib/rails_formal/active_record_rule_replay.rb", __dir__)
    lockfile_path = File.join(root, "Gemfile.lock")
    lockfile_digest = Digest::SHA256.file(lockfile_path).hexdigest if File.file?(lockfile_path)
    report["runtime_evidence_provenance"] = {
      "tracked_source_scope" => ["Gemfile", "Gemfile.lock"] + RailsFormal::RuntimeSourceManifest::TRACKED_PATTERNS,
      "application_source_manifest" => source_manifest,
      "application_source_manifest_sha256" => Digest::SHA256.hexdigest(JSON.generate(source_manifest)),
      "runtime_dependency_manifest" => dependency_manifest,
      "replay_tool_sha256" => Digest::SHA256.file(__FILE__).hexdigest,
      "replay_library_sha256" => Digest::SHA256.file(replay_library).hexdigest,
      "ruby_version" => RUBY_VERSION,
      "gemfile_lock_present" => !lockfile_digest.nil?,
      "gemfile_lock_sha256" => lockfile_digest,
      "toolchain_reproducibility" => lockfile_digest ? "lockfile_bound" : "unknown_without_lockfile"
    }
    report.dig("runtime_evidence_provenance")["replay_report_payload_sha256"] =
      RailsFormal::RuntimeSourceManifest.report_payload_sha256(report)
    puts JSON.pretty_generate(report)
    exit(report["status"] == "matched_on_probes" ? 0 : 1)
  end
rescue OptionParser::ParseError, ArgumentError, JSON::ParserError, SystemCallError => e
  warn e.message
  exit 2
end
