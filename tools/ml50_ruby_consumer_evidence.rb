# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "securerandom"

# Local W125.5 supplement. Do not write to the #92 approval ledger.
module RubyConsumerEvidence
  ROOT = File.expand_path("..", __dir__)
  CONSUMER = "test/ml50_ruby_dogfood_consumer_test.rb"
  RAILS = "test/neutral_rails_real_integration_test.rb"
  REPORTS = {
    "ML50_REVERSE_REPORT" => "reverse.json", "ML50_CALENDAR_REPORT" => "calendar.json",
    "ML50_RUBY_MUTANT_REPORT" => "mutants.json", "ML50_LEAVE_REPORT" => "leave.json"
  }.freeze
  module_function

  def output(*argv)
    text, status = Open3.capture2e(*argv)
    raise "#{argv.inspect}: #{text}" unless status.success?
    text.strip
  end

  def revision
    raise "expected a clean checkout" unless output("git", "status", "--porcelain", "--untracked-files=all").empty?
    output("git", "rev-parse", "HEAD")
  end

  def digest(path)
    Digest::SHA256.file(path).hexdigest
  end

  def capture(dir, name, env, argv, count)
    stdout, stderr, status = Open3.capture3(env, *argv, binmode: true)
    { "stdout" => stdout, "stderr" => stderr }.each do |stream, bytes|
      File.binwrite(File.join(dir, "#{name}.#{stream}"), bytes)
    end
    raise "#{name} failed (#{status.inspect}), see #{dir}" unless status.success?
    summaries = stdout.lines.map(&:strip).grep(/\A\d+ runs?, [1-9]\d* assertions?, 0 failures?, 0 errors?, 0 skips?\z/)
    raise "missing or incomplete #{name} run" unless summaries.one? && summaries.first.to_i == count
    { argv: argv, exit: status.exitstatus, summary: summaries.first }
  end

  def run(destination)
    dir = File.join(File.realpath(File.dirname(destination)), File.basename(destination))
    Dir.chdir(ROOT) do
      root = File.realpath(ROOT)
      raise "use an output directory outside the checkout" if dir.downcase.start_with?(root.downcase + "/")
      head = revision
      rails = File.realpath(ENV.fetch("RAILS_RUBY_BIN"))
      python = File.realpath(ENV.fetch("ML50_DOGFOOD_PYTHON"))
      ext = Gem.win_platform? ? ".exe" : ""
      tools = [RbConfig.ruby, rails, python, ".lake/build/bin/lean_ruby#{ext}",
               ENV.fetch("RUBYCORE_BIN", "vendor/ruby-lean/ruby-lean/.lake/build/bin/rubycore#{ext}")]
      hashes = tools.to_h { |path| [File.realpath(path), digest(path)] }
      Dir.mkdir(dir, 0o700)
      runs = {}
      runs[:contract] = capture(dir, "contract", {}, [RbConfig.ruby, "tools/ml50_contract_execution.rb", "ruby"], 1)
      contract = JSON.parse(File.open(File.join(dir, "contract.stdout"), "rb", &:readline))
      raise "different contract revision" unless contract.fetch("commit") == head

      env = REPORTS.transform_values { |file| File.join(dir, file) }
      env.merge!("PYTHON_BIN" => python, "ML50_DOGFOOD_PYTHON" => python, "ML50_CRUBY" => RbConfig.ruby,
                 "ML50_LEAN_RUBY" => File.realpath(tools[3]), "RUBYCORE_BIN" => File.realpath(tools[4]))
      runs[:consumer] = capture(dir, "consumer", env, [RbConfig.ruby, CONSUMER, "--seed", "125"], 9)
      rails_env = { "ML50_RAILS_REPORT" => File.join(dir, "rails.json"), "GEM_HOME" => nil,
                    "GEM_PATH" => nil, "RUBYOPT" => nil, "RUBYLIB" => nil, "BUNDLE_GEMFILE" => nil }
      runs[:rails] = capture(dir, "rails", rails_env, [rails, RAILS, "--seed", "125"], 1)
      reports = (REPORTS.values + ["rails.json"]).to_h do |file|
        report = JSON.parse(File.binread(File.join(dir, file)))
        raise "empty #{file}" unless report.is_a?(Hash) && !report.empty?
        [file, report]
      end
      leave = reports.fetch("leave.json")
      raise "different leave revision" unless leave.fetch("commit") == head
      compiler = hashes.fetch(File.realpath(tools[3]))
      core = hashes.fetch(File.realpath(tools[4]))
      raise "different RubyCore tools" unless leave.fetch("rubycore").fetch_values("cli", "core") == [compiler, core]
      lock = digest("test/fixtures/ml50/dogfood/ruby/Gemfile.lock")
      %w[calendar.json reverse.json].each do |name|
        report = reports.fetch(name)
        raise "different compiler for #{name}" unless report.fetch("compiler_sha256") == compiler
        raise "different lock for #{name}" unless report.fetch("sha256").fetch("Gemfile.lock") == lock
      end
      mutants = reports.fetch("mutants.json")
      raise "different mutant lock" unless mutants.fetch("source_sha256").fetch("Gemfile.lock") == lock
      counts = { reverse: reports.fetch("reverse.json").fetch("rows").size,
                 calendar: reports.fetch("calendar.json").fetch("rows").size,
                 generated: mutants.fetch("generated").size, leave: leave.fetch("expected").size,
                 rails_events: reports.fetch("rails.json").fetch("events").size }
      raise "missing observations" unless counts.values.all?(&:positive?)
      raise "tool changed" unless hashes.all? { |path, sha| digest(path) == sha }
      raise "checkout changed" unless revision == head
      files = Dir.children(dir).sort.to_h { |file| [file, digest(File.join(dir, file))] }
      manifest = {
        schema_version: 1, task: "W125.5", run_id: SecureRandom.uuid, commit: head,
        signed: false, approval: "none", status: "partial", close_allowed: false,
        reference_contracts_only: contract.fetch("criteria"), runs: runs,
        versions: { ruby: RUBY_DESCRIPTION, rails_ruby: output(rails, "--version"),
                    python: output(python, "--version"), lean: output("lean", "--version") },
        tool_sha256: hashes, artifact_sha256: files, consumer_lock_sha256: lock, observations: counts,
        scope: "Separate #92 contract, Ruby policy, calendar, legacy leave and Rails observations. No cross-profile proof."
      }
      File.open(File.join(dir, "manifest.json"), "wbx") { |file| file.puts JSON.pretty_generate(manifest) }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort "usage: ruby tools/ml50_ruby_consumer_evidence.rb NEW_DIRECTORY" unless ARGV.one?
  RubyConsumerEvidence.run(File.expand_path(ARGV.first))
end
