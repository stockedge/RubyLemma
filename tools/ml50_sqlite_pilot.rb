# frozen_string_literal: true

require "digest"
require "json"
require "open3"

def observe_ruby(sql, inputs)
  require "sqlite3"
  db = SQLite3::Database.new(":memory:")
  extension = $LOADED_FEATURES.find { |path| path.match?(%r{/sqlite3_native\.(so|bundle|dll)\z}) }
  {
    "runtime" => RUBY_DESCRIPTION,
    "extension_sha256" => Digest::SHA256.file(extension).hexdigest,
    "source_id" => db.get_first_value("SELECT sqlite_source_id()"),
    "compile_options" => db.execute("PRAGMA compile_options").flatten.sort,
    "results" => inputs.map do |value|
      { "integer" => db.get_first_value(sql, [value]) }
    rescue SQLite3::SQLException => e
      { "error" => e.message, "code" => e.code }
    end
  }
ensure
  db&.close
end

def observe_python(sql, inputs)
  command = [ENV.fetch("PYTHON_BIN", "python3"), "-I", File.join(__dir__, "ml50_sqlite_observe.py")]
  out, err, status = Open3.capture3(*command, stdin_data: JSON.generate(sql: sql, inputs: inputs))
  raise "Python exit #{status.exitstatus}: #{err}" unless status.success?
  JSON.parse(out)
end

usage = "Usage: ruby tools/ml50_sqlite_pilot.rb  (set PYTHON_BIN to Python 3.11+)"
if ARGV == ["--help"]
  puts usage
  exit 0
end
abort usage unless ARGV.empty?
source = File.read(File.expand_path("../test/fixtures/ml50/benchmark/sqlite-plan.json", __dir__)).gsub("\r\n", "\n")
digest = Digest::SHA256.hexdigest(source)
abort "SQLite plan changed" unless digest == "67c90ab5f87970e354fd0da90836eb5903080eb4fe8d408443f86188b5781ecb"
plan = JSON.parse(source)
cases = plan.fetch("cases")
inputs = cases.map { |row| row.fetch("input") }
expected = cases.map { |row| row.fetch("expected") }
bindings = {}
unknown = mismatches = 0
{ "ruby" => method(:observe_ruby), "python" => method(:observe_python) }.each do |name, observe|
  start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  begin
    data = observe.call(plan.fetch("sql"), inputs)
    results = data.fetch("results")
    raise "missing observations" unless results.size == cases.size
    raise "missing build metadata" if data.fetch("source_id").empty? || data.fetch("compile_options").empty?
    mismatches += expected.zip(results).count { |a, b| !a.eql?(b) }
    bindings[name] = data
  rescue LoadError, StandardError => e
    bindings[name] = { "blocked" => e.message }
    unknown += cases.size
  ensure
    bindings[name]["elapsed_ms"] = (1000 * (Process.clock_gettime(Process::CLOCK_MONOTONIC) - start)).round(2)
  end
end
builds = bindings.values.map { |data| data.values_at("source_id", "compile_options") }
identity = unknown.zero? && builds.uniq.size > 1 ? "different" : "unknown"
puts JSON.pretty_generate(plan_sha256: digest, independent_holdout: false,
                          denominator: cases.size * bindings.size, bindings: bindings, engine_identity: identity,
                          unknown: unknown, mismatches: mismatches)
exit 1 unless unknown.zero? && mismatches.zero?
