#!/usr/bin/env ruby
# frozen_string_literal: true

# Deterministic full-vs-incremental measurement gate.
#
# The workload is synthetic and neutral, but the measurement is real: each mode
# runs in its own child process, executes (or reuses) the planned properties,
# and records wall-clock elapsed seconds plus the OS peak RSS of that process.
# The plan prediction is compared with the actual executed/reused counts so a
# cache hit cannot be claimed without evidence.
require "digest"
require "fileutils"
require "json"
require "open3"
require "optparse"
require "rbconfig"
require "time"
require "tmpdir"
require_relative "../lib/rails_formal/proof_carrying"

module MeasureIncremental
  P = RailsFormal::ProofCarrying
  SEMANTICS = "measure-v1"
  GENERATOR = "measure-v1"
  CHECKER = "measure-checker-v1"
  SCOPE = "measurement"
  COMMIT = "c" * 40

  module_function

  def work_digest(seed, work_kb)
    digest = Digest::SHA256.new
    remaining = work_kb
    index = 0
    while remaining.positive?
      take = [remaining, 4].min
      digest.update("#{seed}:#{index}:" + ("0123456789abcdef" * (take * 64)))
      remaining -= take
      index += 1
    end
    digest.hexdigest
  end

  def worker(mode, plan_path, result_path)
    plan = JSON.parse(File.read(plan_path, encoding: "utf-8"))
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    executed = []
    reused = []
    digests = {}

    Array(plan.fetch("required")).sort.each do |property|
      digest = work_digest(property, plan.fetch("work_kb"))
      File.write(File.join(plan.fetch("output_dir"), "#{property}.out"), digest)
      digests[property] = digest
      executed << property
    end
    Array(plan.fetch("reused")).sort.each do |property|
      path = plan.fetch("cache_outputs").fetch(property)
      expected = plan.fetch("cache_digests").fetch(property)
      actual = P.digest_file(path)
      raise "cache output digest changed for #{property}" unless actual == expected

      digests[property] = actual
      reused << property
    end

    elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
    peak_rss = P.peak_rss_kb
    raise "peak RSS is not measurable on this host" if peak_rss.nil?

    File.write(result_path, JSON.pretty_generate({
      "mode" => mode,
      "elapsed_seconds" => elapsed.round(6),
      "peak_rss_kb" => peak_rss,
      "executed_properties" => executed,
      "reused_properties" => reused,
      "output_digests" => digests
    }) + "\n")
    0
  end

  def run_worker(mode, plan_path, result_path)
    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, File.expand_path(__FILE__), "--worker", mode, plan_path, result_path
    )
    raise "measurement worker #{mode} failed:\n#{stdout}\n#{stderr}" unless status.success?

    JSON.parse(File.read(result_path, encoding: "utf-8"))
  end

  def build_worker_plan(properties:, changed:, work_kb:, cache_outputs:, cache_digests:)
    {
      "work_kb" => work_kb,
      "output_dir" => Dir.mktmpdir("measure-output"),
      "required" => properties,
      "reused" => [],
      "cache_outputs" => cache_outputs,
      "cache_digests" => cache_digests,
      "changed" => [changed]
    }
  end

  def measure(properties: 8, work_kb: 1024, output: nil, markdown: nil)
    raise ArgumentError, "--properties must be positive" unless properties.positive?
    raise ArgumentError, "--work-kb must be positive" unless work_kb.positive?

    names = (1..properties).map { |index| format("property-%02d", index) }
    changed = names.first
    toolchain = { "ruby" => RUBY_VERSION, "lean" => "4.36.0", "quint" => "0.35.0" }
    contracts = { "measurement_contract" => Digest::SHA256.hexdigest("measurement-contract-v1") }
    Dir.mktmpdir("measure-incremental") do |root|
      cache_dir = File.join(root, "cache")
      FileUtils.mkdir_p(cache_dir)
      old_inputs = names.to_h { |name| [name, { "input" => Digest::SHA256.hexdigest("input:#{name}") }] }
      cache = {}
      cache_outputs = {}
      cache_digests = {}
      names.each do |name|
        path = File.join(cache_dir, "#{name}.json")
        File.write(path, JSON.pretty_generate({
          "schema_version" => 1, "kind" => P::CACHE_OUTPUT_KIND, "status" => "passed",
          "target" => { "commit" => COMMIT, "property" => name, "scope" => SCOPE }
        }) + "\n")
        digest = P.digest_file(path)
        cache_outputs[name] = path
        cache_digests[name] = digest
        target = { "commit" => COMMIT, "property" => name, "scope" => SCOPE }
        key = P::Incremental.cache_key(
          semantic_version: SEMANTICS, toolchain: toolchain,
          inputs: old_inputs.fetch(name), contracts: contracts,
          generator_version: GENERATOR, checker_version: CHECKER, scope: SCOPE
        )
        cache[name] = P::Incremental.cache_manifest(
          key: key, inputs: old_inputs.fetch(name), contracts: contracts,
          outputs: { path => digest }, generator_version: GENERATOR,
          checker_version: CHECKER, target: target,
          runner: { "id" => "measure-runner", "provenance" => "trusted_runner" },
          checks: [{ "name" => "measurement", "status" => "passed", "exit_code" => 0, "skipped" => false }],
          toolchain: toolchain, semantic_version: SEMANTICS, scope: SCOPE
        )
      end

      # The changed property gets a new input digest, so its old cache key can
      # never be reused. Every unchanged property keeps the old digest and key.
      new_inputs = names.to_h do |name|
        digest = name == changed ? Digest::SHA256.hexdigest("input:#{name}:changed") : old_inputs.fetch(name).fetch("input")
        [name, { "input" => digest }]
      end
      plan_input = {
        "changed_paths" => ["app/controllers/requests.rb"],
        "mapping" => { "app/controllers/*.rb" => [changed] },
        "semantics" => SEMANTICS,
        "toolchain" => toolchain,
        "contracts" => contracts,
        "cache" => cache,
        "outputs" => new_inputs,
        "generator_version" => GENERATOR,
        "checker_version" => CHECKER,
        "scope" => SCOPE,
        "targets" => names.to_h { |name| [name, { "commit" => COMMIT, "property" => name, "scope" => SCOPE }] }
      }
      plan = P::Incremental.plan(
        changed_paths: plan_input.fetch("changed_paths"), mapping: plan_input.fetch("mapping"),
        semantics: plan_input.fetch("semantics"), toolchain: plan_input.fetch("toolchain"),
        contracts: plan_input.fetch("contracts"), cache: plan_input.fetch("cache"),
        outputs: plan_input.fetch("outputs"),
        generator_version: plan_input.fetch("generator_version"),
        checker_version: plan_input.fetch("checker_version"),
        scope: plan_input.fetch("scope"), targets: plan_input.fetch("targets"),
        trusted_runners: ["measure-runner"]
      )

      full_plan = build_worker_plan(
        properties: names, changed: changed, work_kb: work_kb,
        cache_outputs: cache_outputs, cache_digests: cache_digests
      )
      required = plan.fetch("decisions").select { |_name, decision| decision.fetch("required") }.keys.sort
      reused = plan.fetch("decisions").reject { |_name, decision| decision.fetch("required") }.keys.sort
      incremental_plan = build_worker_plan(
        properties: names, changed: changed, work_kb: work_kb,
        cache_outputs: cache_outputs, cache_digests: cache_digests
      ).merge("required" => required, "reused" => reused)

      full_plan_path = File.join(root, "full-plan.json")
      incremental_plan_path = File.join(root, "incremental-plan.json")
      File.write(full_plan_path, JSON.generate(full_plan))
      File.write(incremental_plan_path, JSON.generate(incremental_plan))

      full = run_worker("full", full_plan_path, File.join(root, "full-result.json")).merge(
        "changed_properties" => [changed]
      )
      incremental = run_worker("incremental", incremental_plan_path,
                               File.join(root, "incremental-result.json")).merge(
        "changed_properties" => [changed]
      )
      comparison = P::Incremental.compare_runs(full: full, incremental: incremental)
      predicted_required = plan.dig("metrics", "incremental_verification")
      predicted_skipped = plan.dig("metrics", "skipped")
      actual_required = incremental.fetch("executed_properties").length
      actual_reused = incremental.fetch("reused_properties").length
      plan_matches = plan.fetch("status") == "incremental" &&
                     predicted_required == actual_required &&
                     predicted_skipped == actual_reused
      status = if plan_matches && comparison.fetch("unnecessary_rerun_rate").zero? &&
                  comparison.fetch("full_elapsed_seconds").positive? &&
                  comparison.fetch("incremental_elapsed_seconds").positive?
        "passed"
      else
        "failed"
      end

      report = {
        "schema_version" => 1,
        "kind" => "rails_formal_incremental_measurement",
        "generated_at" => Time.now.utc.iso8601,
        "status" => status,
        "scenario" => {
          "properties" => properties, "work_kb" => work_kb,
          "changed_property" => changed, "semantics" => SEMANTICS
        },
        "plan" => {
          "status" => plan.fetch("status"),
          "metrics" => plan.fetch("metrics"),
          "decisions" => plan.fetch("decisions")
        },
        "full" => full,
        "incremental" => incremental,
        "comparison" => comparison,
        "plan_validation" => {
          "predicted_required" => predicted_required,
          "predicted_skipped" => predicted_skipped,
          "actual_required" => actual_required,
          "actual_reused" => actual_reused,
          "matches" => plan_matches
        },
        "limitations" => [
          "The workload is synthetic and neutral; elapsed/RSS values are measurements of this fixture, not of the full repository suite.",
          "The cache binds semantics, toolchain, inputs, contracts, generator/checker versions, scope, target, checks, and verified output contents; the unmapped-change fallback is covered by test/proof_carrying_test.rb and test/incremental_cache_test.rb.",
          "A green measurement does not upgrade a conditional proof or implementation-safety claim."
        ]
      }
      File.write(output, JSON.pretty_generate(report) + "\n") if output
      if markdown
        File.write(markdown, [
          "# Incremental measurement",
          "",
          "- **Status**: `#{status}`",
          "- **Full elapsed**: #{comparison.fetch('full_elapsed_seconds')} s",
          "- **Incremental elapsed**: #{comparison.fetch('incremental_elapsed_seconds')} s",
          "- **Speedup**: #{comparison.fetch('speedup')}x",
          "- **Unnecessary rerun rate**: #{comparison.fetch('unnecessary_rerun_rate')}",
          "- **Peak RSS (full/incremental)**: #{comparison.dig('peak_rss_kb', 'full')} / #{comparison.dig('peak_rss_kb', 'incremental')} KiB",
          "- **Plan prediction match**: #{plan_matches} (predicted #{predicted_required} required / #{predicted_skipped} skipped; actual #{actual_required} / #{actual_reused})",
          ""
        ].join("\n"))
      end
      puts JSON.pretty_generate(report) unless output
      status == "passed" ? 0 : 1
    end
  end

  def run(argv)
    return worker(ARGV[1], ARGV[2], ARGV[3]) || 0 if argv.first == "--worker"

    options = { properties: 8, work_kb: 1024 }
    OptionParser.new do |parser|
      parser.banner = "Usage: scripts/measure_incremental.rb [--properties N] [--work-kb N] [--output JSON] [--markdown MD]"
      parser.on("--properties N", Integer) { |value| options[:properties] = value }
      parser.on("--work-kb N", Integer) { |value| options[:work_kb] = value }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
      parser.on("--markdown PATH") { |value| options[:markdown] = File.expand_path(value) }
    end.parse!(argv)
    measure(**options)
  rescue OptionParser::ParseError, ArgumentError, KeyError, JSON::ParserError => error
    warn "measure_incremental: #{error.message}"
    2
  end
end

exit MeasureIncremental.run(ARGV) if $PROGRAM_NAME == __FILE__
