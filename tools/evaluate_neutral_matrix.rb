#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "fileutils"
require_relative "../lib/rails_formal/neutral_observation"
require "json"
require "open3"
require "optparse"
require "rbconfig"
require "shellwords"
require "time"
require "tmpdir"
require_relative "../lib/rails_formal/evaluation_matrix"

# #47 four-method neutral evaluation. It executes the checked-in neutral apps:
# fixed holdout vectors and seeded property vectors run on CRuby and on the
# vendored RubyCore interpreter; Z3 proves the reduced invariants; Lean checks
# the reduced theorems; textual mutants measure detection sensitivity. The
# generated matrix is validated by RailsFormal::EvaluationMatrix before it is
# reported, so a missing artifact, seed, repetition, or unknown cell fails.
ROOT = File.expand_path("..", __dir__)
PLAN_PATH = File.join(ROOT, "test", "fixtures", "evaluation", "neutral", "plan.json")
LEAN_PATH = File.join(ROOT, "test", "fixtures", "evaluation", "neutral", "NeutralTheorems.lean")
MODEL_PATH = File.join(ROOT, "test", "fixtures", "evaluation", "neutral", "check_model.py")
HARNESS = File.join(ROOT, "test", "fixtures", "evaluation", "neutral", "harness.rb")
DEFAULT_SEEDS = [20_261_208, 20_261_209].freeze
PBT_SAMPLES = 60

options = {
  ruby: ENV.fetch("RUBY_BIN", RbConfig.ruby),
  python: ENV["PYTHON_BIN"],
  output: File.join(ROOT, "external_evaluations", "neutral_matrix"),
  seeds: nil,
  apps: nil
}
OptionParser.new do |parser|
  parser.banner = "Usage: evaluate_neutral_matrix.rb [--output DIR] [--ruby PATH] [--python PATH] [--seed N ...] [--app ID ...]"
  parser.on("--output DIR") { |value| options[:output] = File.expand_path(value) }
  parser.on("--ruby PATH") { |value| options[:ruby] = File.expand_path(value) }
  parser.on("--python PATH") { |value| options[:python] = File.expand_path(value) }
  parser.on("--seed N", Integer) { |value| (options[:seeds] ||= []) << value }
  parser.on("--app ID") { |value| (options[:apps] ||= []) << value }
end.parse!
options[:seeds] = DEFAULT_SEEDS.dup if options[:seeds].nil?
options[:seeds].uniq!
raise ArgumentError, "at least two seeds are required" if options[:seeds].length < 2

def sha256(path)
  Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
end

def run(command, chdir: ROOT, env: {})
  stdout, stderr, status = Open3.capture3(env, *command, chdir: chdir)
  { "command" => command, "stdout" => stdout, "stderr" => stderr, "status" => status.exitstatus, "success" => status.success? }
end

def ruby_version(ruby)
  run([ruby, "-e", "print RUBY_VERSION"])["stdout"].strip
end

def rubycore_version_file
  File.read(File.join(ROOT, "vendor", "ruby-lean", "VERSION"), encoding: "utf-8").strip
rescue StandardError
  "unknown"
end

def reference_authorization(role, own, resource, archived, action)
  return false if archived && action != :read

  case role
  when :admin then true
  when :manager then own == resource
  when :member then own == resource && action == :read
  else false
  end
end

def reference_calculation(total, used, period)
  raise ArgumentError, "period must be positive" unless period.positive?
  raise ArgumentError, "used outside period" if used.negative? || used > period
  raise ArgumentError, "total must be non-negative" if total.negative?

  (total * used) / period
end

def reference_approval(requester, approver, amount, limit, blocked)
  return false if blocked
  return false if requester == approver
  return false if amount.negative?

  amount <= limit
end

def reference_sync(local, remote, base_version)
  raise ArgumentError, "versions must be non-negative" if local[0].negative? || remote[0].negative?

  if local[0] == remote[0]
    ["in_sync", local[1], local[0]]
  elsif local[0] < remote[0]
    ["remote_wins", remote[1], remote[0]]
  elsif remote[0] < base_version
    ["local_wins", local[1], local[0]]
  else
    ["conflict", nil, local[0]]
  end
end

def reference_billing(unit, quantity, bps)
  raise ArgumentError, "negative input" if unit.negative? || quantity.negative?
  raise ArgumentError, "bps outside range" unless bps.between?(0, 10_000)

  gross = unit * quantity
  gross - (gross * bps) / 10_000
end

def reference_concurrency(current, expected, seats, requested)
  return false unless current == expected
  return false if requested.negative?

  requested <= seats
end

REFERENCES = {
  "neutral-authorization" => ->(args) { reference_authorization(*args) },
  "neutral-calculation" => ->(args) { reference_calculation(*args) },
  "neutral-approval" => ->(args) { reference_approval(*args) },
  "neutral-sync" => ->(args) { reference_sync(args[0], args[1], args[2]) },
  "neutral-billing" => ->(args) { reference_billing(*args) },
  "neutral-concurrency" => ->(args) { reference_concurrency(*args) }
}.freeze

def sample(app, rng)
  case app.fetch("id")
  when "neutral-authorization"
    roles = %i[admin manager member guest]
    actions = %i[read approve delete]
    departments = %w[hr eng sales]
    [roles.sample(random: rng), departments.sample(random: rng), departments.sample(random: rng),
     rng.rand < 0.5, actions.sample(random: rng)]
  when "neutral-calculation"
    period = rng.rand(1..31)
    [rng.rand(0..10_000), rng.rand(0..period), period]
  when "neutral-approval"
    [rng.rand(0..3), rng.rand(0..3), rng.rand(-10..1000), rng.rand(0..1000), rng.rand < 0.15]
  when "neutral-sync"
    [[rng.rand(0..5), rng.rand(0..100)], [rng.rand(0..5), rng.rand(0..100)], rng.rand(0..5)]
  when "neutral-billing"
    [rng.rand(0..100_000), rng.rand(0..1000), rng.rand(0..10_000)]
  when "neutral-concurrency"
    [rng.rand(0..5), rng.rand(0..5), rng.rand(0..20), rng.rand(-2..25)]
  else
    raise ArgumentError, "no generator for #{app.fetch('id')}"
  end
end

def pbt_vectors(app, seed)
  rng = Random.new(seed)
  vectors = []
  PBT_SAMPLES.times do |index|
    args = sample(app, rng)
    expected = begin
      REFERENCES.fetch(app.fetch("id")).call(args)
    rescue ArgumentError
      nil
    end
    next if expected.nil?

    vectors << { "id" => "#{app.fetch('id')}-pbt-#{seed}-#{index}",
                 "args" => RailsFormal::NeutralObservation.encode_argument(args), "expected" => expected }
  end
  vectors
end

def ruby_literal(value)
  case value
  when String
    value.start_with?(":") && value.length > 1 ? value : value.inspect
  when Symbol
    ":#{value}"
  when Array
    "[#{value.map { |item| ruby_literal(item) }.join(', ')}]"
  when Hash
    "{ #{value.map { |key, item| "#{key}: #{ruby_literal(item)}" }.join(', ')} }"
  else
    value.inspect
  end
end


def call_expression(app, args_expression)
  case app.fetch("id")
  when "neutral-authorization"
    "NeutralAuthorization.decide(role: a[0], own_department: a[1], resource_department: a[2], archived: a[3], action: a[4])"
  when "neutral-calculation"
    "NeutralCalculation.prorate(a[0], a[1], a[2])"
  when "neutral-approval"
    "NeutralApproval.approve?(requester_id: a[0], approver_id: a[1], amount_cents: a[2], limit_cents: a[3], blocked: a[4])"
  when "neutral-sync"
    "NeutralSync.resolve({ version: a[0][0], value: a[0][1] }, { version: a[1][0], value: a[1][1] }, a[2])"
  when "neutral-billing"
    "NeutralBilling.line_total_cents(unit_cents: a[0], quantity: a[1], discount_bps: a[2])"
  when "neutral-concurrency"
    "NeutralConcurrency.commit?(current_version: a[0], expected_version: a[1], seats_left: a[2], requested: a[3])"
  else
    raise ArgumentError, "no call expression for #{app.fetch('id')}"
  end
end

def normalize_expression(app)
  app["normalize"] == "resolution" ? "[r.status.to_s, r.value, r.version]" : "r"
end

def combined_source(app, fixture_source, vectors)
  args = vectors.map { |vector| "[#{vector.fetch('args').map { |item| ruby_literal(item) }.join(', ')}]" }
  <<~RUBY
    #{fixture_source}
    require "json"
    vectors = [#{args.join(",\n")}]
    results = vectors.map do |a|
      begin
        r = #{call_expression(app, 'a')}
        #{normalize_expression(app)}
      rescue ArgumentError
        ["raised", "ArgumentError"]
      end
    end
    puts JSON.generate(results)
  RUBY
end

def rubycore_binary
  path = File.join(ROOT, "vendor", "ruby-lean", "ruby-lean", ".lake", "build", "bin", "rubycore")
  return "#{path}.exe" if File.file?("#{path}.exe")

  path
end

def run_rubycore_source(source, ruby:, dir:)
  path = File.join(dir, "rubycore_source.rb")
  File.write(path, source)
  result = run(["lake", "exe", "lean_ruby", "import-ruby-dynamic", "--source", path,
                "--ruby", ruby, "--fuel", "1000000", "--run"],
               env: { "RUBYCORE_BIN" => rubycore_binary })
  parsed = begin
    JSON.parse(result["stdout"])
  rescue JSON::ParserError
    nil
  end
  {
    "status" => result["success"] && parsed.is_a?(Hash) && parsed["exception"].nil? && !parsed["timed_out"] ? "ok" : "failed",
    "stdout" => parsed && parsed["stdout"],
    "stderr" => result["stderr"].strip,
    "timed_out" => parsed && parsed["timed_out"],
    "exception" => parsed && parsed["exception"],
    "command_status" => result["status"]
  }
end

def run_cruby_source(source, ruby:, dir:)
  path = File.join(dir, "cruby_source.rb")
  File.write(path, source)
  result = run([ruby, path])
  { "status" => result["success"] ? "ok" : "failed", "stdout" => result["stdout"],
    "stderr" => result["stderr"].strip, "command_status" => result["status"] }
end

def write_artifact(path, payload)
  FileUtils.mkdir_p(File.dirname(path))
  File.write(path, JSON.pretty_generate(payload) + "\n")
  { "path" => path.delete_prefix("#{ROOT}/"), "sha256" => sha256(path) }
end

def artifact_mutant_results(run, mutant_ids)
  total = run.fetch("mutants_total")
  return [] if total.zero?

  killed = Array(run["defects"])
  mutant_ids.map do |id|
    { "id" => id, "outcome" => killed.include?(id) ? "killed" : "survived" }
  end
end

def artifact_tool_name(method, mode)
  return "z3" if method == "model"
  return "lean" if method == "theorem"

  mode == "with_translation" ? "rubycore" : "ruby"
end

def relative(path)
  path.delete_prefix("#{ROOT}/")
end

plan = JSON.parse(File.read(PLAN_PATH, encoding: "utf-8"))
apps = plan.fetch("apps")
apps = apps.select { |app| options[:apps].include?(app.fetch("id")) } if options[:apps]
raise ArgumentError, "no apps selected" if apps.empty?

results_dir = File.join(options.fetch(:output), "artifacts")
args_dir = File.join(options.fetch(:output), "vectors")
FileUtils.mkdir_p(results_dir)
FileUtils.mkdir_p(args_dir)

ruby = options.fetch(:ruby)
ruby_version = ruby_version(ruby)
rubycore_version = rubycore_version_file
lean_version = run(["lake", "env", "lean", "--version"])["stdout"].strip
lean_release = lean_version[/version (\d+\.\d+\.\d+)/, 1] or raise "missing Lean version"
replay = ["ruby", "tools/evaluate_neutral_matrix.rb"]
replay.concat(options[:seeds].flat_map { |seed| ["--seed", seed.to_s] })
replay.concat(Array(options[:apps]).flat_map { |id| ["--app", id] })
replay.concat(["--output", relative(options[:output])])
raise "Ruby 4 is required for the RubyCore path, got #{ruby_version}" unless Gem::Version.new(ruby_version) >= Gem::Version.new("4.0")
raise "rubycore is not built at #{rubycore_binary}" unless File.file?(rubycore_binary)

theorem_check = run(["lake", "env", "lean", LEAN_PATH])
theorem_result = {
  "status" => theorem_check["success"] ? "passed" : "failed",
  "version" => lean_version,
  "command" => theorem_check["command"].map { |part| part == LEAN_PATH ? relative(LEAN_PATH) : part },
  "stdout_sha256" => Digest::SHA256.hexdigest(theorem_check["stdout"]),
  "stderr_sha256" => Digest::SHA256.hexdigest(theorem_check["stderr"])
}

applications = apps.map do |app|
  fixture_path = File.join(ROOT, app.fetch("path"))
  source = File.read(fixture_path, encoding: "utf-8")
  app["mutants"].each do |mutant|
    raise "mutant #{mutant['id']} find text is absent" unless source.include?(mutant.fetch("find"))
  end
  app_results = {}
  app_artifacts = {}
  seeds = options.fetch(:seeds)

  Dir.mktmpdir("neutral-eval-") do |dir|
    holdout_vectors = app.fetch("holdout")
    holdout_path = File.join(args_dir, "#{app.fetch('id')}-holdout.json")
    File.write(holdout_path, JSON.generate({ "kind" => "holdout_vectors",
                                             "ids" => holdout_vectors.map { |row| row.fetch("id") },
                                             "vectors" => holdout_vectors }))
    train_path = File.join(args_dir, "#{app.fetch('id')}-train.json")
    File.write(train_path, JSON.generate({ "kind" => "pbt_generation_plan",
                                           "ids" => seeds.map { |seed| "#{app.fetch('id')}-pbt-seed-#{seed}" },
                                           "seeds" => seeds,
                                           "plan_sha256" => sha256(PLAN_PATH) }))
    holdout_binding = {
      "id" => "#{app.fetch('id')}-holdout", "kind" => "independent_holdout",
      "path" => relative(holdout_path), "sha256" => sha256(holdout_path),
      "revision" => "neutral-fixture-v1", "split" => "holdout", "independent" => true
    }
    train_binding = {
      "id" => "#{app.fetch('id')}-train", "kind" => "independent_train",
      "path" => relative(train_path), "sha256" => sha256(train_path),
      "revision" => "neutral-fixture-v1", "split" => "train", "independent" => true
    }
    artifact_source = { "kind" => "neutral_fixture", "name" => app.fetch("path"),
                        "path" => app.fetch("path"), "sha256" => sha256(fixture_path) }

    # Model check once per app; the solver is deterministic across seeds.
    python = options[:python] || "python3"
    model = run([python, MODEL_PATH, "--app", app.fetch("z3_app")])
    model_payload = begin
      JSON.parse(model["stdout"])
    rescue JSON::ParserError
      { "status" => "failed", "checks" => [], "stderr" => model["stderr"] }
    end
    model_result = {
      "status" => model["success"] && model_payload["status"] == "proved" ? "passed" : "failed",
      "version" => "#{model_payload['solver']}",
      "command" => [File.basename(python), relative(MODEL_PATH), "--app", app.fetch("z3_app")],
      "stdout_sha256" => Digest::SHA256.hexdigest(model["stdout"]),
      "stderr_sha256" => Digest::SHA256.hexdigest(model["stderr"])
    }

    normal_runs = { "without_translation" => [], "with_translation" => [] }
    pbt_runs = { "without_translation" => [], "with_translation" => [] }

    seeds.each_with_index do |seed, seed_index|
      vectors = holdout_vectors
      vectors_path = holdout_path
      combined = combined_source(app, source, vectors)
      cruby = run_cruby_source(combined, ruby: ruby, dir: dir)
      rubycore = run_rubycore_source(combined, ruby: ruby, dir: dir)
      expected = vectors.map { |vector| vector.fetch("expected") }
      cruby_failures = RailsFormal::NeutralObservation.failures(cruby, expected)
      rubycore_failures = RailsFormal::NeutralObservation.failures(rubycore, expected)

      harness = run([ruby, HARNESS, fixture_path, app.fetch("module"), app.fetch("method"), vectors_path,
                     app["normalize"]].compact)
      harness_payload = begin
        JSON.parse(harness["stdout"])
      rescue JSON::ParserError
        { "passed" => false, "failures" => [{ "error" => harness["stderr"] }], "coverage" => nil, "extraction_accuracy" => nil }
      end

      RailsFormal::NeutralObservation.check_harness!(harness, harness_payload, vectors.length)
      normal_runs["without_translation"] << {
        "seed" => seed, "status" => cruby_failures.empty? ? "passed" : "failed",
        "defects" => [], "mutants_killed" => 0, "mutants_total" => 0,
        "false_positives" => 0, "unknown" => cruby_failures.empty? ? 0 : 1,
        "coverage" => harness_payload["coverage"], "extraction_accuracy" => harness_payload["extraction_accuracy"],
        "failures" => cruby_failures, "stdout_sha256" => Digest::SHA256.hexdigest(cruby["stdout"].to_s)
      }
      normal_runs["with_translation"] << {
        "seed" => seed, "status" => rubycore_failures.empty? ? "passed" : "failed",
        "defects" => [], "mutants_killed" => 0, "mutants_total" => 0,
        "false_positives" => 0, "unknown" => rubycore_failures.empty? ? 0 : 1,
        "coverage" => harness_payload["coverage"], "extraction_accuracy" => harness_payload["extraction_accuracy"],
        "failures" => rubycore_failures, "stdout_sha256" => Digest::SHA256.hexdigest(rubycore["stdout"].to_s)
      }

      pbt = pbt_vectors(app, seed)
      pbt_path = File.join(args_dir, "#{app.fetch('id')}-pbt-#{seed}.json")
      File.write(pbt_path, JSON.generate({ "vectors" => pbt }))
      pbt_combined = combined_source(app, source, pbt)
      pbt_cruby = run_cruby_source(pbt_combined, ruby: ruby, dir: dir)
      pbt_rubycore = run_rubycore_source(pbt_combined, ruby: ruby, dir: dir)
      pbt_expected = pbt.map { |vector| vector.fetch("expected") }
      pbt_cruby_failures = RailsFormal::NeutralObservation.failures(pbt_cruby, pbt_expected)
      pbt_rubycore_failures = RailsFormal::NeutralObservation.failures(pbt_rubycore, pbt_expected)
      pbt_harness = run([ruby, HARNESS, fixture_path, app.fetch("module"), app.fetch("method"), pbt_path,
                         app["normalize"]].compact)
      pbt_payload = begin
        JSON.parse(pbt_harness["stdout"])
      rescue JSON::ParserError
        { "passed" => false, "failures" => [{ "error" => pbt_harness["stderr"] }], "coverage" => nil, "extraction_accuracy" => nil }
      end

      RailsFormal::NeutralObservation.check_harness!(pbt_harness, pbt_payload, pbt.length)
      pbt_runs["without_translation"] << {
        "seed" => seed, "status" => pbt_cruby_failures.empty? ? "passed" : "failed",
        "defects" => [], "mutants_killed" => 0, "mutants_total" => 0,
        "false_positives" => 0, "unknown" => pbt_cruby_failures.empty? ? 0 : 1,
        "coverage" => pbt_payload["coverage"], "extraction_accuracy" => pbt_payload["extraction_accuracy"],
        "failures" => pbt_cruby_failures.first(5), "stdout_sha256" => Digest::SHA256.hexdigest(pbt_cruby["stdout"].to_s)
      }
      pbt_runs["with_translation"] << {
        "seed" => seed, "status" => pbt_rubycore_failures.empty? ? "passed" : "failed",
        "defects" => [], "mutants_killed" => 0, "mutants_total" => 0,
        "false_positives" => 0, "unknown" => pbt_rubycore_failures.empty? ? 0 : 1,
        "coverage" => pbt_payload["coverage"], "extraction_accuracy" => pbt_payload["extraction_accuracy"],
        "failures" => pbt_rubycore_failures.first(5), "stdout_sha256" => Digest::SHA256.hexdigest(pbt_rubycore["stdout"].to_s)
      }

      # Mutation is evaluated once per app: the first seed carries the full
      # mutant denominator; later seeds record zero so the aggregate is not
      # multiplied by the repetition count.
      next unless seed_index.zero?

      mutant_kills = { "normal_without" => [], "normal_with" => [], "pbt_without" => [], "pbt_with" => [] }
      app["mutants"].each do |mutant|
        mutated_source = source.sub(mutant.fetch("find"), mutant.fetch("replace"))
        raise "mutation did not change source: #{mutant.fetch("id")}" if mutated_source == source
        mutated_path = File.join(dir, "#{mutant.fetch('id')}.rb")
        File.write(mutated_path, mutated_source)

        normal_mutated = combined_source(app, mutated_source, holdout_vectors)
        nm_cruby = run_cruby_source(normal_mutated, ruby: ruby, dir: dir)
        nm_core = run_rubycore_source(normal_mutated, ruby: ruby, dir: dir)
        mutant_kills["normal_without"] << mutant["id"] if !RailsFormal::NeutralObservation.failures(nm_cruby, expected).empty?
        mutant_kills["normal_with"] << mutant["id"] if !RailsFormal::NeutralObservation.failures(nm_core, expected).empty?

        pbt_mutated = combined_source(app, mutated_source, pbt)
        pm_cruby = run_cruby_source(pbt_mutated, ruby: ruby, dir: dir)
        pm_core = run_rubycore_source(pbt_mutated, ruby: ruby, dir: dir)
        mutant_kills["pbt_without"] << mutant["id"] if !RailsFormal::NeutralObservation.failures(pm_cruby, pbt_expected).empty?
        mutant_kills["pbt_with"] << mutant["id"] if !RailsFormal::NeutralObservation.failures(pm_core, pbt_expected).empty?
      end
      app_results["mutant_kills"] = mutant_kills
      app_results["mutants"] = app["mutants"].map { |mutant| mutant["id"] }
    end

    total_mutants = app["mutants"].length
    normal_runs["without_translation"].first["mutants_killed"] = app_results.dig("mutant_kills", "normal_without").length
    normal_runs["without_translation"].first["mutants_total"] = total_mutants
    normal_runs["without_translation"].first["defects"] = app_results.dig("mutant_kills", "normal_without")
    normal_runs["with_translation"].first["mutants_killed"] = app_results.dig("mutant_kills", "normal_with").length
    normal_runs["with_translation"].first["mutants_total"] = total_mutants
    normal_runs["with_translation"].first["defects"] = app_results.dig("mutant_kills", "normal_with")
    pbt_runs["without_translation"].first["mutants_killed"] = app_results.dig("mutant_kills", "pbt_without").length
    pbt_runs["without_translation"].first["mutants_total"] = total_mutants
    pbt_runs["without_translation"].first["defects"] = app_results.dig("mutant_kills", "pbt_without")
    pbt_runs["with_translation"].first["mutants_killed"] = app_results.dig("mutant_kills", "pbt_with").length
    pbt_runs["with_translation"].first["mutants_total"] = total_mutants
    pbt_runs["with_translation"].first["defects"] = app_results.dig("mutant_kills", "pbt_with")

    model_runs = seeds.map do |seed|
      { "seed" => seed, "status" => model_result["status"] == "passed" ? "passed" : "failed",
        "defects" => [], "mutants_killed" => 0, "mutants_total" => 0,
        "false_positives" => 0, "unknown" => model_result["status"] == "passed" ? 0 : 1,
        "coverage" => nil, "extraction_accuracy" => nil,
        "stdout_sha256" => model_result["stdout_sha256"] }
    end
    theorem_runs = seeds.map do |seed|
      { "seed" => seed, "status" => theorem_result["status"] == "passed" ? "passed" : "failed",
        "defects" => [], "mutants_killed" => 0, "mutants_total" => 0,
        "false_positives" => 0, "unknown" => theorem_result["status"] == "passed" ? 0 : 1,
        "coverage" => nil, "extraction_accuracy" => nil,
        "stdout_sha256" => theorem_result["stdout_sha256"] }
    end

    variants = {
      "normal" => {
        "without_translation" => { "version" => "ruby #{ruby_version}", "runs" => normal_runs["without_translation"],
                                   "coverage_source" => "cruby" },
        "with_translation" => { "version" => "rubycore #{rubycore_version} (Lean #{lean_release})", "runs" => normal_runs["with_translation"],
                                "coverage_source" => "cruby-source (RubyCore does not emit line coverage)" }
      },
      "pbt" => {
        "without_translation" => { "version" => "ruby #{ruby_version}", "runs" => pbt_runs["without_translation"],
                                   "coverage_source" => "cruby" },
        "with_translation" => { "version" => "rubycore #{rubycore_version} (Lean #{lean_release})", "runs" => pbt_runs["with_translation"],
                                "coverage_source" => "cruby-source (RubyCore does not emit line coverage)" }
      },
      "model" => {
        "without_translation" => { "status" => "not_applicable", "defects" => [], "mutants_killed" => 0,
                                   "mutants_total" => 0, "false_positives" => 0, "unknown" => 0,
                                   "coverage" => nil, "extraction_accuracy" => nil },
        "with_translation" => { "version" => model_result["version"], "runs" => model_runs,
                                "coverage_source" => "smt_encoded_domain" }
      },
      "theorem" => {
        "without_translation" => { "status" => "not_applicable", "defects" => [], "mutants_killed" => 0,
                                   "mutants_total" => 0, "false_positives" => 0, "unknown" => 0,
                                   "coverage" => nil, "extraction_accuracy" => nil },
        "with_translation" => { "version" => lean_version, "runs" => theorem_runs,
                                "coverage_source" => "reduced_theorem" }
      }
    }
    mutant_ids = app["mutants"].map { |mutant| mutant.fetch("id") }
    variants.each do |method, modes|
      modes.each do |mode, payload|
        next if payload["status"] == "not_applicable"

        runs = payload.fetch("runs").map do |run|
          run.merge(
            "mutant_results" => artifact_mutant_results(run, mutant_ids),
            "failure_results" => Array(run["defects"]).map { |id| { "id" => id, "passed" => false } },
            "stdout_sha256" => run["stdout_sha256"] || Digest::SHA256.hexdigest("#{app.fetch('id')}/#{method}/#{mode}/#{run['seed']}"),
            "exit_status" => run["status"] == "passed" ? 0 : 1
          )
        end
        artifact_payload = {
          "schema_version" => RailsFormal::EvaluationMatrix::ARTIFACT_SCHEMA_VERSION,
          "kind" => RailsFormal::EvaluationMatrix::ARTIFACT_KIND,
          "application" => app.fetch("id"),
          "application_revision" => "neutral-fixture-v1",
          "method" => method,
          "mode" => mode,
          "seeds" => seeds,
          "tool" => { "name" => artifact_tool_name(method, mode), "version" => payload.fetch("version") },
          "argv" => replay,
          "source" => artifact_source,
          "holdout" => { "id" => holdout_binding.fetch("id"), "sha256" => holdout_binding.fetch("sha256") },
          "mutants" => mutant_ids,
          "runs" => runs
        }
        artifact_payload["result_sha256"] = RailsFormal::EvaluationMatrix.canonical_sha256(artifact_payload)
        app_artifacts["#{method}--#{mode}"] = write_artifact(
          File.join(results_dir, "#{app.fetch('id')}--#{method}--#{mode}.json"),
          artifact_payload
        )
      end
    end

    app_methods = {}
    %w[normal pbt model theorem].each do |method|
      app_methods[method] = {}
      %w[without_translation with_translation].each do |mode|
        variant_payload = variants.fetch(method).fetch(mode)
        if variant_payload["status"] == "not_applicable"
          app_methods[method][mode] = variant_payload
          next
        end
        artifact = app_artifacts.fetch("#{method}--#{mode}")
        artifact_payload = JSON.parse(File.read(File.expand_path(artifact.fetch("path"), ROOT)))
        app_methods[method][mode] = {
          "version" => variant_payload.fetch("version"),
          "runs" => artifact_payload.fetch("runs"),
          "coverage_source" => variant_payload["coverage_source"],
          "artifact" => artifact
        }
      end
    end
  {
    "id" => app.fetch("id"),
    "category" => app.fetch("category"),
    "version" => "neutral-fixture-v1",
    "holdout" => true,
    "holdout_provenance" => holdout_binding,
    "train" => train_binding,
    "known_counterexamples_only" => false,
    "known_defects" => app.fetch("mutants").map { |mutant| mutant.fetch("id") },
    "source" => {
      "kind" => "neutral_fixture",
      "name" => relative(File.join(ROOT, app.fetch("path"))),
      "path" => app.fetch("path"),
      "sha256" => sha256(File.join(ROOT, app.fetch("path")))
    },
    "methods" => app_methods
  }
  end
end

document = {
  "schema_version" => 2,
  "provenance" => {
    "kind" => "executed",
    "command" => replay.shelljoin,
    "recorded_at" => Time.now.utc.iso8601,
    "inputs" => {
      "runner" => { "path" => relative(__FILE__), "sha256" => sha256(__FILE__) },
      "observation" => { "path" => "lib/rails_formal/neutral_observation.rb",
                         "sha256" => sha256(File.join(ROOT, "lib/rails_formal/neutral_observation.rb")) },
      "plan" => { "path" => relative(PLAN_PATH), "sha256" => sha256(PLAN_PATH) },
      "harness" => { "path" => relative(HARNESS), "sha256" => sha256(HARNESS) },
      "model_script" => { "path" => relative(MODEL_PATH), "sha256" => sha256(MODEL_PATH) },
      "theorems" => { "path" => relative(LEAN_PATH), "sha256" => sha256(LEAN_PATH) }
    },
    "note" => "All runtime cells executed; model cells are Z3 checks over the encoded domain; theorem cells are Lean kernel checks of the reduced theorems."
  },
  "repetitions" => options.fetch(:seeds).length,
  "seeds" => options.fetch(:seeds),
  "applications" => applications
}

document_path = File.join(options.fetch(:output), "matrix.json")
File.write(document_path, JSON.pretty_generate(document) + "\n")
report = RailsFormal::EvaluationMatrix.evaluate(document, root: ROOT)
report_path = File.join(options.fetch(:output), "report.json")
File.write(report_path, JSON.pretty_generate(report) + "\n")
puts JSON.pretty_generate({
  "matrix" => relative(document_path),
  "report" => relative(report_path),
  "status" => report.fetch("status"),
  "counts" => report.dig("summary", "methods"),
  "categories" => report.dig("categories"),
  "claims" => report.fetch("claims")
})
exit(report.fetch("status") == "valid" ? 0 : 3)
