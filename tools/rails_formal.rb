#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "optparse"
require "rbconfig"
require "timeout"
require "tmpdir"
require_relative "../lib/rails_formal/evidence"
require_relative "../lib/rails_formal/governance"
require_relative "../lib/rails_formal/validation"
require_relative "../lib/rails_formal/openai_hypothesis_provider"
require_relative "../lib/rails_formal/gemini_hypothesis_provider"
require_relative "../lib/rails_formal/semantic_preservation"
require_relative "../lib/rails_formal/hypothesis_checker"
require_relative "rails_ruby_bin"

module RailsFormalCLI
  module_function

  def run(argv)
    command = argv.shift
    case command
    when "extract" then extract(argv)
    when "validate" then validate(argv)
    when "candidates" then candidates(argv)
    when "hypothesis" then hypothesis(argv)
    when "generate-hypothesis" then generate_hypothesis(argv)
    when "verify-candidate" then verify_candidate(argv)
    when "verify-hypothesis" then verify_hypothesis(argv)
    when "verify-scenarios" then verify_scenarios(argv)
    when "review" then review(argv)
    when "synthesize" then synthesize(argv)
    when "obligation" then obligation(argv)
    when "counterexample" then counterexample(argv)
    when "cegar" then cegar(argv)
    when "preservation-report" then preservation_report(argv)
    when "generalize-and-check" then generalize_and_check(argv)
    when "impact" then impact(argv)
    when "report" then report(argv)
    when "semantic-diff" then delegate_tool("semantic_diff.rb", argv)
    when "spec-views" then delegate_tool("spec_views.rb", argv)
    when "inventory", "read-only-inventory" then delegate_tool("rails_inventory.rb", argv)
    when "workflow" then delegate_tool("rails_workflow.rb", argv)
    when "demo", "neutral-demo", "rails-demo" then delegate_tool("rails_demo.rb", argv)
    when "pr-ci", "pr-verify", "pr-verification" then delegate_tool("rails_pr_ci.rb", argv)
    when "business-rules", "business-rule-inventory" then delegate_tool("business_rule_inventory.rb", argv)
    when "extraction-candidates", "extract-candidates" then delegate_tool("extraction_candidates.rb", argv)
    when "extraction-equivalence", "extraction-verify" then delegate_tool("extraction_equivalence.rb", argv)
    when "extraction-effectiveness", "refactoring-effectiveness" then delegate_tool("extraction_effectiveness.rb", argv)
    else
      warn "Usage: ruby tools/rails_formal.rb {extract|verify-scenarios|obligation|impact|candidates|review|synthesize|counterexample|cegar|preservation-report|report|semantic-diff|spec-views|inventory|workflow|demo|pr-ci|business-rules|extraction-candidates|extraction-equivalence|extraction-effectiveness} [options]"
      2
    end
  rescue OptionParser::ParseError, ArgumentError, KeyError, JSON::ParserError => error
    warn "rails_formal: #{error.message}"
    2
  end

  def options(argv, banner)
    values = { root: Dir.pwd }
    parser = OptionParser.new do |opts|
      opts.banner = banner
      opts.on("--root PATH") { |value| values[:root] = File.expand_path(value) }
      opts.on("--output PATH") { |value| values[:output] = value }
      opts.on("--input PATH") { |value| values[:input] = value }
      opts.on("--evidence PATH") { |value| values[:evidence] = value }
      opts.on("--id ID") { |value| values[:id] = value }
      opts.on("--model PATH") { |value| values[:model] = value }
      opts.on("--property NAME") { |value| values[:property] = value }
      opts.on("--main NAME") { |value| values[:main] = value }
      opts.on("--strategy NAME", "Counterexample minimization strategy") { |value| values[:strategy] = value }
      opts.on("--max-samples N", Integer, "Bounded Quint simulation samples") { |value| values[:max_samples] = value }
      opts.on("--max-attempts N", Integer, "Maximum action replay oracle attempts during minimization") { |value| values[:max_attempts] = value }
      opts.on("--quint-bin PATH", "Quint executable for model re-simulation") { |value| values[:quint_bin] = value }
      opts.on("--timeout SECONDS", Integer) { |value| values[:timeout] = value }
      opts.on("--reviewer NAME") { |value| values[:reviewer] = value }
      opts.on("--reason TEXT") { |value| values[:reason] = value }
      opts.on("--decision VALUE") { |value| values[:decision] = value }
      opts.on("--trace PATH") { |value| values[:trace] = value }
      opts.on("--actions PATH", "JSON action sequence for counterexample ingest") { |value| values[:actions] = value }
      opts.on("--oracle-command JSON", "JSON argv for action sequence replay oracle") { |value| values[:oracle_command] = value }
      opts.on("--fixed-oracle-command JSON", "JSON argv for differential fixed-version replay oracle") { |value| values[:fixed_oracle_command] = value }
      opts.on("--bug-reference JSON", "JSON metadata or path linking counterexample to real bug") { |value| values[:bug_reference] = value }
      opts.on("--seed VALUE") { |value| values[:seed] = value }
      opts.on("--total DAYS", Integer) { |value| values[:total] = value }
      opts.on("--classification VALUE") { |value| values[:classification] = value }
      opts.on("--evidence-ids IDS", "Comma-separated Evidence IDs") { |value| values[:evidence_ids] = value.split(",").map(&:strip) }
      opts.on("--provider NAME", "Hypothesis provider: openai or gemini") { |value| values[:provider] = value }
      opts.on("--provider-model NAME", "LLM model ID") { |value| values[:provider_model] = value }
      opts.on("--project ID", "Google Cloud project for Gemini") { |value| values[:project] = value }
      opts.on("--location NAME", "Vertex AI location for Gemini") { |value| values[:location] = value }
      opts.on("--scenario NAME") { |value| values[:scenario] = value }
      opts.on("--observation EXPR") { |value| values[:observation] = value }
      opts.on("--candidate EXPR") { |value| values[:candidate] = value }
      opts.on("--precondition EXPR", "Require the precondition to be reachable") { |value| values[:precondition] = value }
      opts.on("--enabled-action EXPR", "Require a state in which the target action is enabled") { |value| values[:enabled_action] = value }
      opts.on("--dependency-graph PATH", "Check and attach an acyclic proof dependency graph") { |value| values[:dependency_graph] = value }
      opts.on("--candidates PATH") { |value| values[:candidates] = value }
      opts.on("--updr PATH") { |value| values[:updr] = value }
      opts.on("--obligation PATH") { |value| values[:obligation] = value }
      opts.on("--refinement PATH") { |value| values[:refinement] = value }
      opts.on("--contract PATH", "Opaque dependency contract JSON") { |value| values[:contract] = value }
      opts.on("--semantic-preservation PATH", "Semantic preservation report JSON") { |value| values[:semantic_preservation] = value }
      opts.on("--format NAME", "Output format: json or markdown") { |value| values[:format] = value }
      opts.on("--spec PATH", "RSpec file for generalize-and-check") { |value| values[:spec] = value }
      opts.on("--quint-expression EXPR", "Manual Quint boolean expression for generalize-and-check") { |value| values[:quint_expression] = value }
      opts.on("--verify-veil", "Run Veil verification during CEGAR refinement") { values[:verify_veil] = true }
      opts.on("--require-strengthening") { values[:require_strengthening] = true }
    end
    parser.parse!(argv)
    values[:arguments] = argv
    values
  end

  def extract(argv)
    opts = options(argv, "Usage: rails_formal.rb extract [--root PATH] [--output PATH] SOURCES...")
    sources = opts.fetch(:arguments)
    if sources.empty?
      sources = Dir.chdir(opts.fetch(:root)) do
        %w[rails_example/spec/*_spec.rb rails_example/spec/*_helper.rb rails_example/spec/support/**/*.rb
           rails_example/config/application.rb rails_example/config/routes.rb
           rails_example/db/schema.rb rails_example/db/migrate/*.rb
           rails_example/app/models/*.rb rails_example/app/policies/*.rb
           rails_example/app/controllers/*.rb rails_example/app/services/*.rb rails_example/app/verified/*.rb
           rails_example/app/effects/*.rb rails_example/app/jobs/**/*.rb rails_example/app/helpers/**/*.rb
           rails_example/app/**/*.rbs rails_example/sig/**/*.rbs
           rails_example/Gemfile.lock
           rails_example/test/*_test.rb rails_example/test/*_helper.rb rails_example/test/support/**/*.rb
           rails_example/test/replay_rails_scenario.rb]
          .flat_map { |pattern| Dir.glob(pattern).select { |path| File.file?(path) } }
      end
    end
    result = RailsFormal::EvidenceExtractor.new(root: opts.fetch(:root)).extract(sources)
    output = opts[:output] ? File.expand_path(opts[:output], opts.fetch(:root)) : nil
    output ? RailsFormal::Governance.write_json(output, result) : puts(JSON.pretty_generate(result))
    result.fetch("coverage").any? { |entry| %w[failed_closed unsupported].include?(entry["status"]) } ? 1 : 0
  end

  def candidates(argv)
    opts = options(argv, "Usage: rails_formal.rb candidates --input EVIDENCE.json [--output CANDIDATES.json]")
    evidence = RailsFormal::Validation.evidence!(JSON.parse(File.read(required(opts, :input))))
    generated = RailsFormal::Governance.candidates(evidence)
    result = { "schema_version" => 1, "generated_from" => Digest::SHA256.file(opts.fetch(:input)).hexdigest,
               "candidates" => generated }
    if opts[:output]
      RailsFormal::Governance.write_json(File.expand_path(opts.fetch(:output), opts.fetch(:root)), result)
    else
      puts JSON.pretty_generate(result)
    end
    0
  end

  def hypothesis(argv)
    opts = options(argv, "Usage: rails_formal.rb hypothesis --input EVIDENCE.json --proposal PROPOSAL.json [--output CANDIDATES.json]")
    evidence = RailsFormal::Validation.evidence!(JSON.parse(File.read(required(opts, :input))))
    proposal = JSON.parse(File.read(required(opts, :proposal)))
    candidate = RailsFormal::Governance.hypothesis(proposal, evidence)
    document = { "schema_version" => 1, "generated_from" => Digest::SHA256.file(opts.fetch(:input)).hexdigest,
                 "candidates" => [candidate] }
    target = opts[:output] ? File.expand_path(opts.fetch(:output), opts.fetch(:root)) : nil
    target ? RailsFormal::Governance.write_json(target, document) : puts(JSON.pretty_generate(document))
    0
  end

  def generate_hypothesis(argv)
    opts = options(argv, "Usage: rails_formal.rb generate-hypothesis --input EVIDENCE.json --evidence-ids ID[,ID...] --output CANDIDATES.json [--provider openai|gemini]")
    evidence = RailsFormal::Validation.evidence!(JSON.parse(File.read(required(opts, :input))))
    provider_name = opts.fetch(:provider, ENV.fetch("RAILS_FORMAL_LLM_PROVIDER", "openai"))
    provider = case provider_name
    when "openai"
      RailsFormal::OpenAIHypothesisProvider.new(model: opts[:provider_model] || ENV["OPENAI_MODEL"])
    when "gemini"
      RailsFormal::GeminiHypothesisProvider.new(project: opts[:project] || ENV["GOOGLE_CLOUD_PROJECT"],
                                                model: opts[:provider_model] || ENV.fetch("GEMINI_MODEL", RailsFormal::GeminiHypothesisProvider::DEFAULT_MODEL),
                                                location: opts[:location] || ENV.fetch("GOOGLE_CLOUD_LOCATION", "global"))
    else
      raise ArgumentError, "unknown hypothesis provider #{provider_name.inspect}; expected openai or gemini"
    end
    proposal = provider.propose(evidence, evidence_ids: required(opts, :evidence_ids))
    candidate = RailsFormal::Governance.hypothesis(proposal, evidence)
    result = { "schema_version" => 1, "generated_from" => Digest::SHA256.file(opts.fetch(:input)).hexdigest,
               "candidates" => [candidate] }
    RailsFormal::Governance.write_json(File.expand_path(required(opts, :output), opts.fetch(:root)), result)
    puts JSON.pretty_generate("candidate_id" => candidate.fetch("id"),
                              "review_status" => candidate.dig("review", "status"),
                              "provider" => candidate.fetch("provider"), "model" => candidate.dig("scope", "model"))
    0
  rescue Timeout::Error
    warn "LLM hypothesis generation timed out; no candidate was accepted"
    124
  end

  def validate(argv)
    opts = options(argv, "Usage: rails_formal.rb validate --input ARTIFACT.json [--evidence EVIDENCE.json]")
    document = JSON.parse(File.read(required(opts, :input)))
    case document["schema_version"]
    when 1
      if document.key?("evidence")
        RailsFormal::Validation.artifact_schema!("evidence", document)
        RailsFormal::Validation.evidence!(document)
      elsif document.key?("candidates")
        RailsFormal::Validation.artifact_schema!("candidates", document)
        if opts[:evidence]
          evidence_path = File.expand_path(opts.fetch(:evidence), opts.fetch(:root))
          # Hash bytes, not a platform-dependent text decoding. File.write on
          # Windows may translate LF to CRLF, and Digest::SHA256.file hashes
          # the exact bytes written by the producer.
          evidence_raw = File.binread(evidence_path)
          evidence_doc = JSON.parse(evidence_raw)
          RailsFormal::Validation.artifact_schema!("evidence", evidence_doc)
          RailsFormal::Validation.candidates_provenance!(document, evidence_raw: evidence_raw,
                                                                   evidence_document: evidence_doc)
        else
          RailsFormal::Validation.candidates!(document)
        end
      elsif document.key?("resource_budget") && document.key?("candidate_results")
        RailsFormal::Validation.artifact_schema!("run-manifest", document)
        RailsFormal::Validation.run_manifest!(document)
      elsif document["kind"] == "quint_property_obligation"
        RailsFormal::Validation.artifact_schema!("obligation", document)
        RailsFormal::Validation.obligation!(document)
      elsif document["kind"] == "rails_formal_impact_analysis"
        RailsFormal::Validation.artifact_schema!("impact-analysis", document)
        RailsFormal::Validation.impact_analysis!(document)
      elsif document.key?("trace") && document.key?("id")
        RailsFormal::Validation.artifact_schema!("counterexample", document)
        RailsFormal::Validation.counterexample!(document)
      else
        raise ArgumentError, "unknown schema_version 1 document"
      end
    else
      raise ArgumentError, "unsupported schema version"
    end
    puts "valid schema_version=#{document.fetch('schema_version')}"
    0
  end

  def verify_candidate(argv)
    opts = options(argv, "Usage: rails_formal.rb verify-candidate --input CANDIDATES.json --id ID [--output PATH]")
    root = opts.fetch(:root)
    document = JSON.parse(File.read(required(opts, :input)))
    candidate = document.fetch("candidates").find { |item| item.fetch("id") == required(opts, :id) }
    raise ArgumentError, "unknown candidate #{opts.fetch(:id)}" unless candidate
    if candidate.fetch("class") == "hypothesis"
      raise ArgumentError, "source-scenario replay cannot verify a natural-language hypothesis; use verify-hypothesis with an explicit Quint formalization"
    end

    evidence = JSON.parse(File.read(File.join(root, ".rails-formal/evidence.json")))
    source_evidence = evidence.fetch("evidence").find { |item| candidate.fetch("evidence_ids").include?(item.fetch("id")) }
    raise ArgumentError, "candidate evidence is missing" unless source_evidence

    scenario = source_evidence.fetch("data").fetch("scenario")
    spec = source_evidence.fetch("source").fetch("path")
    result_dir = File.join(root, ".rails-formal/runs", candidate.fetch("id"))
    command = ["bash", "tools/verify_rspec_quint.sh", spec, scenario, result_dir]
    started = Time.now.utc
    stdout, stderr, exit_status = capture(command, chdir: root, timeout: opts.fetch(:timeout, 600))
    status = exit_status.zero? ? "passed" : "failed"
    candidate["verification"] = {
      "status" => status,
      "method" => "Lean scenario check + Quint parse/typecheck/test + Rails replay",
      "command" => command,
      "started_at" => started.iso8601,
      "finished_at" => Time.now.utc.iso8601,
      "exit_status" => exit_status,
      "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
      "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
      "artifact" => result_dir.delete_prefix("#{root}/")
    }
    FileUtils.mkdir_p(result_dir)
    File.write(File.join(result_dir, "verification.log"), "#{stdout}\n#{stderr}")
    target = opts[:output] ? File.expand_path(opts.fetch(:output), root) : File.expand_path(opts.fetch(:input))
    RailsFormal::Governance.write_json(target, document)
    puts JSON.pretty_generate(candidate["verification"])
    exit_status.zero? ? 0 : 1
  rescue Timeout::Error
    warn "verification timed out; candidate remains unverified"
    124
  end

  def verify_hypothesis(argv)
    opts = options(argv, "Usage: rails_formal.rb verify-hypothesis --input CANDIDATES.json --id ID --model MODEL.qnt --property EXPR --candidate EXPR --observation EXPR")
    root = opts.fetch(:root)
    document = RailsFormal::Validation.candidates!(JSON.parse(File.read(required(opts, :input))))
    candidate = document.fetch("candidates").find { |item| item.fetch("id") == required(opts, :id) }
    raise ArgumentError, "unknown hypothesis #{opts.fetch(:id)}" unless candidate
    raise ArgumentError, "candidate is not a hypothesis" unless candidate.fetch("class") == "hypothesis"

    artifact = File.join(root, ".rails-formal/obligations/#{candidate.fetch('id')}.json")
    command = [RbConfig.ruby, File.expand_path(__FILE__), "obligation", "--root", root,
               "--model", required(opts, :model), "--property", required(opts, :property),
               "--candidate", required(opts, :candidate), "--observation", required(opts, :observation),
               "--output", artifact, "--timeout", opts.fetch(:timeout, 900).to_s]
    stdout, stderr, status = capture(command, chdir: root, timeout: opts.fetch(:timeout, 900) * 4)
    unless File.file?(artifact)
      raise ArgumentError, "proof obligation did not produce an artifact (exit #{status}): #{stderr.lines.first(8).join}"
    end

    result = JSON.parse(File.read(artifact))
    model = File.expand_path(required(opts, :model), root)
    candidate["formalization"] = {
      "expression" => required(opts, :candidate),
      "model" => model.delete_prefix("#{root}/"),
      "source" => "explicit verify-hypothesis CLI argument",
      "natural_language_equivalence" => "not_checked"
    }
    candidate["verification"] = { "status" => status.zero? ? "passed" : "failed",
                                   "method" => "Quint/Veil safety, inductive closure, and non-vacuity for the supplied formal expression; natural-language equivalence is not checked",
                                   "command" => command, "artifact" => artifact.delete_prefix("#{root}/"),
                                   "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
                                   "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
                                   "result" => result.fetch("status"),
                                   "proves_natural_language_predicate" => false }
    RailsFormal::Governance.write_json(File.expand_path(opts.fetch(:input)), document)
    puts JSON.pretty_generate(candidate.fetch("verification"))
    status.zero? ? 0 : 1
  rescue Timeout::Error
    warn "hypothesis proof obligation timed out; candidate remains unverified"
    124
  end

  def verify_scenarios(argv)
    opts = options(argv, "Usage: rails_formal.rb verify-scenarios --input CANDIDATES.json [--output PATH]")
    root = opts.fetch(:root)
    document = JSON.parse(File.read(required(opts, :input)))
    pairs = document.fetch("candidates").select { |candidate| candidate.dig("verification", "status") == "not_run" }
    scenarios = pairs.map do |candidate|
      evidence_path = File.join(root, ".rails-formal/evidence.json")
      evidence_doc = JSON.parse(File.read(evidence_path))
      evidence = evidence_doc.fetch("evidence").find { |item| candidate.fetch("evidence_ids").include?(item.fetch("id")) }
      [evidence.fetch("source").fetch("path"), evidence.fetch("data").fetch("scenario")]
    end.uniq
    results = {}
    cache_counts = { "hit" => 0, "miss" => 0 }
    budget_seconds = Integer(ENV.fetch("RAILS_FORMAL_BUDGET_SECONDS", "2700"))
    run_started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    scenarios.each do |spec, scenario|
      cache_key = scenario_cache_key(root, spec, scenario)
      id = cache_key[0, 16]
      output_dir = File.join(root, ".rails-formal/runs", id)
      cache_file = File.join(output_dir, "verification.json")
      if ENV["RAILS_FORMAL_FORCE"] != "1" && File.file?(cache_file)
        cached = JSON.parse(File.read(cache_file))
        if cached["cache_key"] == cache_key && cached["status"] == "passed"
          results[[spec, scenario]] = cached.merge("cache" => "hit")
          cache_counts["hit"] += 1
          next
        end
      end
      cache_counts["miss"] += 1
      command = ["bash", "tools/verify_rspec_quint.sh", spec, scenario, output_dir]
      started = Time.now.utc
      monotonic_started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      remaining = budget_seconds - (monotonic_started - run_started).floor
      if remaining <= 0
        results[[spec, scenario]] = { "status" => "unknown", "reason" => "budget_exceeded",
                                      "duration_ms" => 0, "cache" => "miss", "cache_key" => cache_key,
                                      "exit_status" => 124, "artifact" => output_dir.delete_prefix("#{root}/") }
        next
      end
      begin
        stdout, stderr, exit_status = capture(command, chdir: root,
                                              timeout: [opts.fetch(:timeout, 600), remaining].min)
      rescue Timeout::Error
        stdout = stderr = ""
        exit_status = 124
      end
      verification_status = if exit_status.zero?
        "passed"
      elsif exit_status == 124
        "timeout"
      else
        "failed"
      end
      results[[spec, scenario]] = {
        "status" => verification_status, "method" => "Lean scenario check + Quint parser/typecheck/test + Rails replay",
        "command" => command, "started_at" => started.iso8601, "finished_at" => Time.now.utc.iso8601,
        "duration_ms" => ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - monotonic_started) * 1000).round,
        "exit_status" => exit_status, "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr), "artifact" => output_dir.delete_prefix("#{root}/"),
        "cache_key" => cache_key, "cache" => "miss"
      }
      FileUtils.mkdir_p(output_dir)
      File.write(File.join(output_dir, "verification.log"), "#{stdout}\n#{stderr}")
      RailsFormal::Governance.write_json(cache_file, results.fetch([spec, scenario]))
    end
    evidence = JSON.parse(File.read(File.join(root, ".rails-formal/evidence.json")))
    document.fetch("candidates").each do |candidate|
      next unless candidate.fetch("verification").fetch("status") == "not_run"

      item = evidence.fetch("evidence").find { |entry| candidate.fetch("evidence_ids").include?(entry.fetch("id")) }
      result = results.fetch([item.fetch("source").fetch("path"), item.fetch("data").fetch("scenario")])
      candidate["verification"] = result
    end
    target = opts[:output] ? File.expand_path(opts.fetch(:output), root) : File.expand_path(opts.fetch(:input))
    RailsFormal::Governance.write_json(target, document)
    puts JSON.pretty_generate("scenarios" => results.transform_keys { |key| key.join(" :: ") },
                              "cache" => cache_counts, "budget_seconds" => budget_seconds,
                              "elapsed_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - run_started).round(3),
                              "budget_exceeded" => results.values.any? { |item| item["reason"] == "budget_exceeded" })
    results.values.all? { |item| item.fetch("status") == "passed" } ? 0 : 1
  rescue Timeout::Error
    warn "scenario verification timed out; affected candidates remain unverified"
    124
  end

  def scenario_cache_key(root, spec, scenario)
    dependencies = [
      "tools/rails_formal.rb", "lib/rails_formal/evidence.rb", "lib/rails_formal/governance.rb",
      "lib/rails_formal/validation.rb", "lib/rails_formal/openai_hypothesis_provider.rb",
      "lib/rails_formal/gemini_hypothesis_provider.rb",
      spec, "tools/rspec_to_quint.rb", "tools/verify_rspec_quint.sh", "tools/replay_leave_trace.rb",
      "rails_example/test/replay_rails_scenario.rb", "rails_example/app/controllers/rails_leave_requests_controller.rb",
      "rails_example/app/effects/lean_contract.json", "rails_example/app/effects/leave_effects.rb",
      "Rails/ScenarioIR.lean", "Rails/QuintAst.lean", "test/scenario_ir_check.lean",
      "test/quint_ast_bridge_check.lean", "lake-manifest.json", "lakefile.toml", "lean-toolchain",
      "rails_example/Gemfile.lock", "tools/quint/package-lock.json"
    ]
    dependencies.concat(Dir.glob(File.join(root, "rails_example/app/**/*")).select { |path| File.file?(path) }
      .map { |path| path.delete_prefix("#{root}/") })
    dependencies.concat(Dir.glob(File.join(root, "rails_example/config/**/*")).select { |path| File.file?(path) }
      .map { |path| path.delete_prefix("#{root}/") })
    dependencies.concat(Dir.glob(File.join(root, "rails_example/quint/*.qnt")).map { |path| path.delete_prefix("#{root}/") })
    dependencies.concat(Dir.glob(File.join(root, "rails_example/formal/**/*")).select { |path| File.file?(path) }
      .map { |path| path.delete_prefix("#{root}/") })
    dependencies.concat(Dir.glob(File.join(root, "Rails/*.lean")).map { |path| path.delete_prefix("#{root}/") })
    dependencies.concat(Dir.glob(File.join(root, "LeanRuby/Effect/*.lean")).map { |path| path.delete_prefix("#{root}/") })
    dependencies.concat(Dir.glob(File.join(root, "lib/rails_formal/**/*.rb")).map { |path| path.delete_prefix("#{root}/") })
    dependencies.uniq!
    digests = dependencies.sort.map do |relative|
      path = File.join(root, relative)
      [relative, File.file?(path) ? Digest::SHA256.file(path).hexdigest : "missing"]
    end
    lean_version, = Open3.capture2("lake", "env", "lean", "--version", chdir: root)
    node_version, = Open3.capture2("node", "--version", chdir: root)
    tool_versions = [RUBY_VERSION,
                     quint_version(ENV.fetch("QUINT_BIN", File.join(root, "tools/quint/node_modules/.bin/quint"))),
                     lean_version.strip, node_version.strip]
    Digest::SHA256.hexdigest(JSON.generate("scenario" => [spec, scenario], "dependencies" => digests,
                                           "tools" => tool_versions))
  end

  def review(argv)
    opts = options(argv, "Usage: rails_formal.rb review --input CANDIDATES.json --id ID --decision accepted|rejected --reviewer NAME --reason TEXT")
    document = JSON.parse(File.read(required(opts, :input)))
    candidate = document.fetch("candidates").find { |item| item.fetch("id") == required(opts, :id) }
    raise ArgumentError, "unknown candidate #{opts.fetch(:id)}" unless candidate

    RailsFormal::Governance.review!(candidate, decision: required(opts, :decision),
                                    reviewer: required(opts, :reviewer), reason: required(opts, :reason))
    target = opts[:output] ? File.expand_path(opts.fetch(:output), opts.fetch(:root)) : File.expand_path(opts.fetch(:input))
    RailsFormal::Governance.write_json(target, document)
    puts JSON.pretty_generate(candidate["review"])
    0
  end

  def synthesize(argv)
    opts = options(argv, "Usage: rails_formal.rb synthesize --model MODEL.qnt --property PROPERTY [--output ARTIFACT.json]")
    root = opts.fetch(:root)
    model = File.expand_path(required(opts, :model), root)
    property = required(opts, :property)
    quint = ENV.fetch("QUINT_BIN", File.join(root, "tools/quint/node_modules/.bin/quint"))
    command = [quint, "verify", model, "--backend=veil", "--synthesize-invariant", property]
    command.concat(["--main", opts.fetch(:main)]) if opts[:main]
    started = Time.now.utc
    begin
      stdout, stderr, exit_status = capture(command, chdir: root, timeout: opts.fetch(:timeout, 900),
                                            env: { "QUINT_HOME" => ENV["QUINT_HOME"] })
      classification = classify_updr(exit_status, stdout + stderr)
      certified = (stdout + stderr).match?(/Certified: theorem .*kernel-checked, standard axioms only/i)
      combined = stdout + stderr
      result = {
        "schema_version" => 1,
        "tool" => { "quint" => quint_version(quint), "backend" => "Veil #updr" },
        "model" => { "path" => model.delete_prefix("#{root}/"), "sha256" => Digest::SHA256.file(model).hexdigest },
        "property" => property,
        "command" => command,
        "status" => classification,
        "certificate" => { "kernel_checked" => certified, "standard_axioms_only" => certified },
        "strengthening_clause_count" => (stdout + stderr)[/Veil found (\d+) strengthening clause/, 1]&.to_i || 0,
        "resource_usage" => {
          "veil_solver_calls" => combined[/Veil's solver calls:\s*(\d+)/, 1]&.to_i,
          "veil_solver_seconds" => combined[/Veil's solver calls:\s*\d+,\s*([0-9.]+) s/, 1]&.to_f,
          "states_explored" => combined[/Explored\s+(\d+) states/, 1]&.to_i
        },
        "exit_status" => exit_status,
        "started_at" => started.iso8601,
        "finished_at" => Time.now.utc.iso8601,
        "stdout" => stdout,
        "stderr" => stderr
      }
      output = opts[:output] ? File.expand_path(opts.fetch(:output), root) : nil
      output ? RailsFormal::Governance.write_json(output, result) : puts(JSON.pretty_generate(result))
      complete = classification == "invariant_found" && certified
      complete &&= result.fetch("strengthening_clause_count").positive? if opts[:require_strengthening]
      complete ? 0 : 1
    rescue Timeout::Error
      result = { "schema_version" => 1, "status" => "unknown", "reason" => "timeout",
                 "property" => property, "model_sha256" => Digest::SHA256.file(model).hexdigest }
      output = opts[:output] ? File.expand_path(opts.fetch(:output), root) : nil
      output ? RailsFormal::Governance.write_json(output, result) : puts(JSON.pretty_generate(result))
      124
    end
  end

  def obligation(argv)
    opts = options(argv, "Usage: rails_formal.rb obligation --model MODEL.qnt --property EXPR --candidate EXPR --observation EXPR")
    root = opts.fetch(:root)
    model = File.expand_path(required(opts, :model), root)
    property = required(opts, :property)
    candidate = required(opts, :candidate)
    observation = required(opts, :observation)
    dependency_graph = if opts[:dependency_graph]
      RailsFormal::Validation.dependency_graph!(JSON.parse(File.read(File.expand_path(opts.fetch(:dependency_graph), root))))
    else
      []
    end
    quint = ENV.fetch("QUINT_BIN", File.join(root, "tools/quint/node_modules/.bin/quint"))
    common = ["--backend=veil"]
    started = Time.now.utc
    steps = {
      "reachable_safety" => [quint, "verify", model, *common, "--invariant", property],
      "inductive_closure_and_entailment" => [quint, "verify", model, *common, "--invariant", property,
                                             "--inductive-invariant", candidate],
      "non_vacuity" => [quint, "verify", model, *common, "--observation", observation]
    }
    steps["precondition_reachability"] = [quint, "verify", model, *common, "--observation", opts[:precondition]] if opts[:precondition]
    steps["target_action_enabledness"] = [quint, "verify", model, *common, "--observation", opts[:enabled_action]] if opts[:enabled_action]
    results = steps.map do |name, command|
      stdout, stderr, status = capture(command, chdir: root, timeout: opts.fetch(:timeout, 900),
                                       env: { "QUINT_HOME" => ENV["QUINT_HOME"] })
      outcome = if status.zero?
        "passed"
      elsif (stdout + stderr).match?(/no trace|not reached|no state.*reached|unable to reach/i)
        "vacuous"
      elsif (stdout + stderr).match?(/unsupported|not supported/i)
        "unsupported"
      else
        "failed"
      end
      { "name" => name, "status" => outcome, "exit_status" => status,
        "command" => command, "stdout" => stdout, "stderr" => stderr,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr) }
    end
    result = {
      "schema_version" => 1,
      "kind" => "quint_property_obligation",
      "model" => { "path" => model.delete_prefix("#{root}/"), "sha256" => Digest::SHA256.file(model).hexdigest },
      "property" => property,
      "inductive_candidate" => candidate,
      "observation" => observation,
      "precondition" => opts[:precondition],
      "enabled_action" => opts[:enabled_action],
      "assumptions" => ["Quint model initial states, step relation, and declared assumptions are the modeled semantics."],
      "dependency_graph" => dependency_graph,
      "results" => results,
      "status" => results.all? { |step| step.fetch("status") == "passed" } ? "passed" : "failed",
      "started_at" => started.iso8601,
      "finished_at" => Time.now.utc.iso8601,
      "interpretation" => "Quint/Veil safety reachability, inductive closure plus implication, and observation reachability; not a generic Rails implementation refinement proof."
    }
    output = opts[:output] ? File.expand_path(opts.fetch(:output), root) : nil
    output ? RailsFormal::Governance.write_json(output, result) : puts(JSON.pretty_generate(result))
    result.fetch("status") == "passed" ? 0 : 1
  rescue Timeout::Error
    warn "obligation check timed out; result is unknown"
    124
  end

  def counterexample(argv)
    action = argv.shift
    case action
    when "ingest" then ingest_counterexample(argv)
    when "replay" then replay_counterexample(argv)
    when "minimize" then minimize_counterexample(argv)
    when "promote" then promote_counterexample(argv)
    else
      warn "Usage: rails_formal.rb counterexample {ingest|promote} [options]"
      2
    end
  end

  def impact(argv)
    opts = { root: Dir.pwd, base: "HEAD", graph: "rails_example/formal/impact_graph.json", changed_files: [], explicit_only: false }
    parser = OptionParser.new do |options|
      options.banner = "Usage: ruby tools/rails_formal.rb impact [--base REF] [--changed-file PATH] [--graph PATH] [--output PATH]"
      options.on("--root PATH") { |value| opts[:root] = File.expand_path(value) }
      options.on("--base REF", "Compare the working tree with REF; defaults to HEAD") { |value| opts[:base] = value }
      options.on("--changed-file PATH", "Add a repository-relative changed path (repeatable)") { |value| opts[:changed_files] << value }
      options.on("--explicit-only", "Analyze only --changed-file inputs; skip git diff discovery") { opts[:explicit_only] = true }
      options.on("--graph PATH", "Impact graph JSON; defaults to rails_example/formal/impact_graph.json") { |value| opts[:graph] = value }
      options.on("--output PATH") { |value| opts[:output] = value }
    end
    parser.parse!(argv)
    raise ArgumentError, "unexpected impact arguments: #{argv.join(' ')}" unless argv.empty?

    root = opts.fetch(:root)
    graph_path = File.expand_path(opts.fetch(:graph), root)
    graph_config = JSON.parse(File.read(graph_path))
    raise ArgumentError, "impact graph must be an object" unless graph_config.is_a?(Hash)
    ignored_patterns = Array(graph_config["ignored_paths"]).map { |path| normalize_repo_path(path) }
    graph = RailsFormal::Validation.dependency_graph!(graph_config.fetch("nodes"))
    changes, source = if opts.fetch(:explicit_only)
      [[], "explicit changed-file inputs"]
    else
      changed_paths(root, opts.fetch(:base))
    end
    changes |= opts.fetch(:changed_files).map { |path| normalize_repo_path(path) }
    ignored = changes.select { |path| ignored_patterns.any? { |pattern| impact_path_match?(path, pattern) } }
    analyzed_changes = changes - ignored
    directly_affected = graph.select do |node|
      references = (Array(node["references"]) + Array(node["reference"])).map { |path| normalize_repo_path(path) }
      analyzed_changes.any? { |path| references.any? { |reference| impact_path_match?(path, reference) } }
    end.map { |node| node.fetch("id") }
    affected = downstream_nodes(graph, directly_affected)
    mapped_changes = analyzed_changes.select do |path|
      graph.any? do |node|
        references = (Array(node["references"]) + Array(node["reference"])).map { |reference| normalize_repo_path(reference) }
        references.any? { |reference| impact_path_match?(path, reference) }
      end
    end
    unmapped = analyzed_changes - mapped_changes
    selected_nodes = graph.select { |node| affected.include?(node.fetch("id")) }
    checks = selected_nodes.select { |node| node["check"].is_a?(String) }
                           .map { |node| { "id" => node.fetch("id"), "check" => node.fetch("check"), "reason" => "dependency_reachable_from_changed_input" } }
    result = {
      "schema_version" => 1, "kind" => "rails_formal_impact_analysis",
      "base" => opts.fetch(:base), "changed_paths_source" => source,
      "changed_files" => changes.sort, "mapped_files" => mapped_changes.sort,
      "ignored_files" => ignored.sort,
      "unmapped_files" => unmapped.sort, "directly_affected_nodes" => directly_affected.sort,
      "affected_nodes" => affected.sort, "checks_to_run" => checks.sort_by { |check| check.fetch("id") },
      "status" => unmapped.empty? ? "complete_for_declared_graph" : "partial_unmapped_changes",
      "graph" => graph_path.delete_prefix("#{root}/"),
      "graph_sha256" => Digest::SHA256.file(graph_path).hexdigest,
      "limitations" => ["Only paths declared in the dependency graph can select targeted checks.",
                        "Paths matching graph ignored_paths are explicitly excluded and reported in ignored_files.",
                        "Unmapped paths require the full verification suite or an explicit graph update.",
                        "This is check selection, not proof that omitted checks are irrelevant."]
    }
    if opts[:output]
      RailsFormal::Governance.write_json(File.expand_path(opts.fetch(:output), root), result)
    else
      puts JSON.pretty_generate(result)
    end
    result.fetch("status") == "complete_for_declared_graph" ? 0 : 3
  end

  def normalize_repo_path(path)
    value = path.to_s.tr("\\", "/")
    value = value.sub(%r{\A\./}, "")
    raise ArgumentError, "changed path must be repository-relative: #{path}" if value.start_with?("/") || value.split("/").include?("..")
    value
  end

  def impact_path_match?(path, reference)
    if reference.match?(/[?*\[]/)
      File.fnmatch?(reference, path, File::FNM_PATHNAME | File::FNM_EXTGLOB)
    else
      path == reference
    end
  end

  def changed_paths(root, base)
    diff_out, diff_err, diff_status = Open3.capture3("git", "diff", "--name-only", "--diff-filter=ACDMRT", base, "--", chdir: root)
    raise ArgumentError, "git diff failed for base #{base}: #{diff_err.strip}" unless diff_status.success?
    untracked_out, untracked_err, untracked_status = Open3.capture3("git", "ls-files", "--others", "--exclude-standard", chdir: root)
    raise ArgumentError, "git ls-files failed: #{untracked_err.strip}" unless untracked_status.success?
    paths = (diff_out.lines + untracked_out.lines).map(&:strip).reject(&:empty?).map { |path| normalize_repo_path(path) }.uniq
    [paths, "git diff #{base} plus untracked files"]
  end

  def downstream_nodes(nodes, seeds)
    affected = seeds.to_h { |id| [id, true] }
    loop do
      additions = nodes.select { |node| (node.fetch("depends_on", []) & affected.keys).any? }
                       .map { |node| node.fetch("id") } - affected.keys
      break if additions.empty?
      additions.each { |id| affected[id] = true }
    end
    affected.keys
  end

  def ingest_counterexample(argv)
    opts = options(argv, "Usage: rails_formal.rb counterexample ingest --trace FILE --model MODEL.qnt --property NAME")
    root = opts.fetch(:root)
    trace_path = File.expand_path(required(opts, :trace), root)
    model_path = File.expand_path(required(opts, :model), root)
    trace = JSON.parse(File.read(trace_path))
    states = trace.fetch("states")
    raise ArgumentError, "counterexample has no states" unless states.is_a?(Array) && !states.empty?
    if opts[:actions]
      actions = JSON.parse(File.read(File.expand_path(opts.fetch(:actions), root)))
      raise ArgumentError, "counterexample actions must be a nonempty JSON array" unless actions.is_a?(Array) && !actions.empty?
      trace["actions"] = actions
    end

    classification = opts.fetch(:classification, "unclassified")
    allowed = %w[unclassified TEST_CONFLICT INSUFFICIENT_SPEC REACHABLE_VIOLATION CTI IMPLEMENTATION_MISMATCH PROOF_UNKNOWN REQUIREMENT_CONFLICT]
    raise ArgumentError, "unknown counterexample classification #{classification}" unless allowed.include?(classification)
    artifact = {
      "schema_version" => 1,
      "classification" => opts.fetch(:classification, "unclassified"),
      "property" => required(opts, :property),
      "total_days" => required(opts, :total),
      "seed" => opts[:seed],
      "model" => { "path" => model_path.delete_prefix("#{root}/"), "sha256" => Digest::SHA256.file(model_path).hexdigest },
      "trace" => trace,
      "trace_sha256" => counterexample_trace_digest(trace),
      "minimization" => { "status" => "not_attempted", "reason" => "use counterexample minimize; reduced traces must be replayed again" },
      "replay" => { "status" => "not_run" },
      "regression" => { "status" => "not_promoted" }
    }
    artifact["id"] = Digest::SHA256.hexdigest(JSON.generate(artifact))[0, 24]
    output = opts[:output] ? File.expand_path(opts.fetch(:output), root) : File.join(root, ".rails-formal/counterexamples/#{artifact.fetch('id')}.json")
    RailsFormal::Governance.write_json(output, artifact)
    puts output
    0
  end

  def minimize_counterexample(argv)
    opts = options(argv, "Usage: rails_formal.rb counterexample minimize --input ARTIFACT.json [--strategy prefix|quint-bounded|action-ddmin] [--max-attempts N]")
    artifact = JSON.parse(File.read(required(opts, :input)))
    strategy = opts.fetch(:strategy, "prefix")
    return minimize_counterexample_bounded(artifact, opts) if strategy == "quint-bounded"
    return minimize_counterexample_actions(artifact, opts) if strategy == "action-ddmin"
    raise ArgumentError, "unknown counterexample minimization strategy #{strategy}" unless strategy == "prefix"

    states = artifact.fetch("trace").fetch("states")
    property = artifact.fetch("property")
    violation_index = states.index { |state| !evaluate_property(property, state) }
    unless violation_index
      artifact["minimization"] = { "status" => "failed", "reason" => "property expression is unsupported or no violating state is in the trace" }
      target = opts[:output] ? File.expand_path(opts.fetch(:output), opts.fetch(:root)) : File.expand_path(opts.fetch(:input))
      RailsFormal::Governance.write_json(target, artifact)
      warn artifact.fetch("minimization").fetch("reason")
      return 1
    end
    original_count = states.length
    artifact["trace"]["states"] = states.take(violation_index + 1)
    artifact["trace_sha256"] = counterexample_trace_digest(artifact.fetch("trace"))
    artifact["minimization"] = { "status" => "prefix_minimized", "method" => "first violating state",
                                 "original_state_count" => original_count,
                                 "retained_state_count" => violation_index + 1,
                                 "replay_required" => true }
    artifact["replay"] = { "status" => "not_run", "reason" => "trace changed during minimization; replay again" }
    artifact["regression"] = { "status" => "not_promoted" }
    target = opts[:output] ? File.expand_path(opts.fetch(:output), opts.fetch(:root)) : File.expand_path(opts.fetch(:input))
    RailsFormal::Governance.write_json(target, artifact)
    puts JSON.pretty_generate(artifact.fetch("minimization"))
    0
  end

  def minimize_counterexample_actions(artifact, opts)
    root = opts.fetch(:root)
    opts[:max_attempts] ||= 500
    raise ArgumentError, "--max-attempts must be positive" unless opts.fetch(:max_attempts).positive?
    opts[:oracle_attempt_count] = 0
    original_actions = artifact.dig("trace", "actions")
    raise ArgumentError, "action-ddmin requires trace.actions as an array" unless original_actions.is_a?(Array)
    oracle_command = JSON.parse(required(opts, :oracle_command))
    unless oracle_command.is_a?(Array) && !oracle_command.empty? && oracle_command.all? { |item| item.is_a?(String) && !item.empty? }
      raise ArgumentError, "--oracle-command must be a JSON array of nonempty argv strings"
    end

    attempts = []
    current_actions = original_actions
    current_trace = artifact.fetch("trace")
    first_result = run_action_replay_oracle(root, artifact, current_actions, oracle_command, opts)
    unless first_result.fetch("status") == "violation" && first_result.dig("replay", "status") == "reproduced"
      raise ArgumentError, "action replay oracle must reproduce the original violation before minimizing"
    end
    signature = first_result.fetch("failure_signature")
    current_trace = first_result.fetch("trace")
    attempts << first_result.fetch("attempt")
    granularity = 2

    while current_actions.length >= 2
      chunk_size = (current_actions.length.to_f / granularity).ceil
      reduced = false
      (0...current_actions.length).step(chunk_size) do |start|
        removed = (start...[start + chunk_size, current_actions.length].min).to_a
        candidate_actions = current_actions.each_with_index.filter_map { |action, index| action unless removed.include?(index) }

        result = run_action_replay_oracle(root, artifact, candidate_actions, oracle_command, opts)
        attempts << result.fetch("attempt")
        if result.fetch("status") == "unknown"
          return write_action_minimization_unknown(artifact, opts, current_trace, current_actions,
            original_actions.length, signature, oracle_command, attempts)
        end
        next unless result.fetch("status") == "violation" &&
          result.dig("replay", "status") == "reproduced" && result.fetch("failure_signature") == signature

        current_actions = candidate_actions
        current_trace = result.fetch("trace")
        granularity = [granularity - 1, 2].max
        reduced = true
        break
      end
      next if reduced
      break if granularity >= current_actions.length

      granularity = [granularity * 2, current_actions.length].min
    end

    # Alternate action deletion and value shrinking to a fixed point: changing
    # one side can make a candidate on the other side newly removable.
    loop do
      action_reduced = false
      index = 0
      while index < current_actions.length
        candidate_actions = current_actions.each_with_index.filter_map do |action, item_index|
          action unless item_index == index
        end

        result = run_action_replay_oracle(root, artifact, candidate_actions, oracle_command, opts)
        result.fetch("attempt")["check"] = "single_action_deletion"
        attempts << result.fetch("attempt")
        if result.fetch("status") == "unknown"
          return write_action_minimization_unknown(artifact, opts, current_trace, current_actions,
            original_actions.length, signature, oracle_command, attempts)
        end
        if result.fetch("status") == "violation" && result.dig("replay", "status") == "reproduced" &&
            result.fetch("failure_signature") == signature
          current_actions = result.fetch("trace").fetch("actions")
          current_trace = result.fetch("trace")
          action_reduced = true
          index = 0
        else
          index += 1
        end
      end

      scalar_reduced = false
      current_actions.each_with_index do |action, action_index|
        scalar_shrink_candidates(action).each do |smaller_action|
          candidate_actions = Marshal.load(Marshal.dump(current_actions))
          candidate_actions[action_index] = smaller_action
          result = run_action_replay_oracle(root, artifact, candidate_actions, oracle_command, opts)
          result.fetch("attempt")["check"] = "single_scalar_shrink"
          attempts << result.fetch("attempt")
          if result.fetch("status") == "unknown"
            return write_action_minimization_unknown(artifact, opts, current_trace, current_actions,
              original_actions.length, signature, oracle_command, attempts)
          end
          next unless result.fetch("status") == "violation" &&
            result.dig("replay", "status") == "reproduced" && result.fetch("failure_signature") == signature

          current_actions = result.fetch("trace").fetch("actions")
          current_trace = result.fetch("trace")
          scalar_reduced = true
          break
        end
        break if scalar_reduced
      end
      break unless action_reduced || scalar_reduced
    end

    original_count = original_actions.length
    new_trace_digest = counterexample_trace_digest(current_trace)
    artifact["trace"] = current_trace
    artifact["trace_sha256"] = new_trace_digest
    artifact["minimization"] = {
      "status" => current_actions != original_actions ? "action_minimized" : "not_reduced",
      "method" => "delta debugging with model/Rails replay oracle",
      "original_action_count" => original_count, "retained_action_count" => current_actions.length,
      "failure_signature" => signature, "oracle_command" => oracle_command,
      "minimality" => "1-minimal under single-action deletion, single JSON array-item/object-field deletion, and single scalar shrinking (numbers toward zero, booleans to false, strings to prefixes/empty) with the configured replay oracle",
      "single_action_deletion_checks" => attempts.count { |attempt| attempt["check"] == "single_action_deletion" },
      "single_scalar_shrink_checks" => attempts.count { |attempt| attempt["check"] == "single_scalar_shrink" },
      "oracle_attempt_budget" => opts.fetch(:max_attempts),
      "oracle_attempts_used" => opts.fetch(:oracle_attempt_count),
      "attempts" => attempts, "replay_required" => false
    }
    artifact["replay"] = { "status" => "reproduced", "method" => "action sequence replay oracle",
                           "trace_sha256" => new_trace_digest,
                           "failure_signature" => signature,
                           "oracle_command" => oracle_command }
    artifact["regression"] = { "status" => "not_promoted" }
    target = opts[:output] ? File.expand_path(opts.fetch(:output), root) : File.expand_path(opts.fetch(:input))
    RailsFormal::Governance.write_json(target, artifact)
    puts JSON.pretty_generate(artifact.fetch("minimization"))
    0
  rescue Timeout::Error
    write_minimization_result(artifact, opts, "unknown", "Action replay oracle timed out.", attempts || [])
  end

  def scalar_shrink_candidates(value)
    case value
    when Hash
      value.keys.sort.flat_map do |key|
        nested = scalar_shrink_candidates(value.fetch(key)).map do |smaller|
          candidate = Marshal.load(Marshal.dump(value))
          candidate[key] = smaller
          candidate
        end
        nested + [value.reject { |candidate_key, _| candidate_key == key }]
      end
    when Array
      nested = value.each_index.flat_map do |index|
        scalar_shrink_candidates(value.fetch(index)).map do |smaller|
          candidate = Marshal.load(Marshal.dump(value))
          candidate[index] = smaller
          candidate
        end
      end
      removals = value.each_index.map do |index|
        value.each_with_index.filter_map { |item, item_index| item unless item_index == index }
      end
      nested + removals
    when Integer
      return [] if value.zero?

      candidates = [0, value / 2]
      candidates << (value - 1) if value > 1
      candidates.uniq.reject { |candidate| candidate == value }
    when Float
      return [] if value.zero?

      [0.0, value / 2.0].uniq.reject { |candidate| candidate == value }
    when String
      ["", value[0, value.length / 2]].uniq.reject { |candidate| candidate == value }
    when TrueClass
      [false]
    else
      []
    end
  end

  def write_action_minimization_unknown(artifact, opts, trace, actions, original_count, signature, oracle_command, attempts)
    root = opts.fetch(:root)
    artifact["trace"] = trace
    artifact["trace_sha256"] = counterexample_trace_digest(trace)
    artifact["minimization"] = {
      "status" => "unknown", "method" => "delta debugging with model/Rails replay oracle",
      "reason" => "The replay oracle could not decide whether a candidate preserves the violation.",
      "original_action_count" => original_count, "retained_action_count" => actions.length,
      "failure_signature" => signature, "oracle_command" => oracle_command,
      "oracle_attempt_budget" => opts.fetch(:max_attempts),
      "oracle_attempts_used" => opts.fetch(:oracle_attempt_count),
      "attempts" => attempts, "replay_required" => false
    }
    artifact["replay"] = { "status" => "reproduced", "method" => "action sequence replay oracle",
                           "trace_sha256" => artifact.fetch("trace_sha256"),
                           "failure_signature" => signature, "oracle_command" => oracle_command }
    artifact["regression"] = { "status" => "not_promoted" }
    target = opts[:output] ? File.expand_path(opts.fetch(:output), root) : File.expand_path(opts.fetch(:input))
    RailsFormal::Governance.write_json(target, artifact)
    puts JSON.pretty_generate(artifact.fetch("minimization"))
    1
  end

  def run_action_replay_oracle(root, artifact, actions, oracle_command, opts)
    max_attempts = opts.fetch(:max_attempts, 500)
    used_attempts = opts.fetch(:oracle_attempt_count, 0)
    if used_attempts >= max_attempts
      return {
        "status" => "unknown",
        "attempt" => { "action_count" => actions.length, "check" => "oracle_attempt_budget_exhausted",
                       "exit_status" => nil }
      }
    end
    opts[:oracle_attempt_count] = used_attempts + 1
    result = nil
    attempt = nil
    Dir.mktmpdir("rails-formal-action-ddmin-") do |directory|
      candidate = Marshal.load(Marshal.dump(artifact))
      candidate["trace"]["actions"] = actions
      candidate_path = File.join(directory, "candidate.json")
      File.write(candidate_path, JSON.generate(candidate))
      exec_cmd = oracle_command.dup
      if exec_cmd[0] == "ruby"
        rel = File.expand_path(exec_cmd[1], root).delete_prefix("#{File.expand_path(root)}/")
        exec_cmd[0] = ALLOWED_ACTION_ORACLE_SCRIPTS.include?(rel) ? RailsRubyBin.resolve(root) : RbConfig.ruby
      end
      command = exec_cmd + [candidate_path]
      stdout, stderr, status = capture(command, chdir: root, timeout: opts.fetch(:timeout, 300))
      attempt = { "action_count" => actions.length, "command" => command,
                  "attempt_number" => opts.fetch(:oracle_attempt_count),
                  "exit_status" => status, "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
                  "stderr_sha256" => Digest::SHA256.hexdigest(stderr) }
      unless status.zero?
        detail = [stderr, stdout].reject(&:empty?).join("\n").lines.first(8).join.strip
        raise ArgumentError, "action replay oracle command failed (#{status})#{": #{detail}" unless detail.empty?}"
      end
      result = JSON.parse(stdout)
    end
    unless result.is_a?(Hash) && %w[violation not_reproduced unknown].include?(result["status"])
      raise ArgumentError, "action replay oracle returned an invalid status"
    end
    if result["status"] == "violation"
      trace = result["trace"]
      unless trace.is_a?(Hash) && trace["actions"] == actions && trace["states"].is_a?(Array) && !trace["states"].empty? &&
          result["failure_signature"].is_a?(String) && !result["failure_signature"].empty? &&
          result.dig("replay", "status") == "reproduced"
        raise ArgumentError, "action replay oracle must return a rebuilt trace, failure signature, and reproduced replay"
      end
    end
    result["attempt"] = attempt
    result
  rescue JSON::ParserError
    raise ArgumentError, "action replay oracle returned invalid JSON"
  end

  def minimize_counterexample_bounded(artifact, opts)
    root = opts.fetch(:root)
    model_relative = artifact.fetch("model").fetch("path")
    model_path = File.expand_path(model_relative, root)
    raise ArgumentError, "counterexample model source is missing" unless File.file?(model_path)
    raise ArgumentError, "counterexample model digest is stale" unless Digest::SHA256.file(model_path).hexdigest == artifact.dig("model", "sha256")
    original_states = artifact.fetch("trace").fetch("states")
    raise ArgumentError, "counterexample trace must contain at least two states" unless original_states.length > 1

    original_transitions = original_states.length - 1
    quint = opts.fetch(:quint_bin, ENV.fetch("QUINT_BIN", "quint"))
    samples = opts.fetch(:max_samples, 100)
    raise ArgumentError, "--max-samples must be positive" unless samples.positive?
    seed = opts.fetch(:seed, artifact.fetch("seed", "1")).to_s
    commands = []
    reduced_trace = nil
    reduced_depth = nil

    Dir.mktmpdir("rails-formal-quint-reduce-") do |directory|
      (1...original_transitions).each do |depth|
        itf_pattern = File.join(directory, "candidate-#{depth}-{seq}.itf.json")
        command = [quint, "run", model_relative, "--backend=typescript", "--invariant", artifact.fetch("property"),
                   "--max-steps", depth.to_s, "--max-samples", samples.to_s, "--seed", seed,
                   "--out-itf", itf_pattern]
        command.concat(["--main", opts.fetch(:main)]) if opts[:main]
        stdout, stderr, status = capture(command, chdir: root, timeout: opts.fetch(:timeout, 60))
        commands << { "max_steps" => depth, "command" => command, "exit_status" => status,
                      "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
                      "stderr_sha256" => Digest::SHA256.hexdigest(stderr) }
        if status.zero?
          next
        end
        unless status == 1 && (stdout + stderr).match?(/invariant violated/i)
          return write_minimization_result(artifact, opts, "unknown",
            "Quint bounded simulation did not return a conclusive invariant result.", commands)
        end

        candidates = Dir.glob("candidate-#{depth}-*.itf.json", base: directory).filter_map do |name|
          path = File.join(directory, name)
          trace = JSON.parse(File.read(path))
          next unless trace.dig("#meta", "status") == "violation"
          next unless trace.dig("#meta", "source") == model_relative
          next unless trace.fetch("states").length - 1 <= depth

          trace
        rescue JSON::ParserError, KeyError
          nil
        end
        if candidates.empty?
          return write_minimization_result(artifact, opts, "unknown",
            "Quint reported a violation but produced no matching ITF trace.", commands)
        end
        reduced_trace = candidates.min_by { |trace| trace.fetch("states").length }
        reduced_depth = reduced_trace.fetch("states").length - 1
        break
      end
    end

    unless reduced_trace && reduced_depth < original_transitions
      return write_minimization_result(artifact, opts, "not_reduced",
        "No shorter violating trace was found in the sampled bounded searches; minimality is not established.", commands)
    end

    artifact["trace"] = reduced_trace
    artifact["trace_sha256"] = counterexample_trace_digest(reduced_trace)
    artifact["minimization"] = {
      "status" => "bounded_reduced", "method" => "Quint TypeScript bounded re-simulation",
      "original_state_count" => original_states.length,
      "retained_state_count" => reduced_trace.fetch("states").length,
      "original_transition_count" => original_transitions,
      "retained_transition_count" => reduced_depth,
      "replay_required" => true,
      "search" => { "engine" => "quint run --backend=typescript", "seed" => seed,
                    "max_samples" => samples, "attempts" => commands }
    }
    artifact["replay"] = { "status" => "not_run", "reason" => "a different model-generated trace must be replayed again" }
    artifact["regression"] = { "status" => "not_promoted" }
    target = opts[:output] ? File.expand_path(opts.fetch(:output), root) : File.expand_path(opts.fetch(:input))
    RailsFormal::Governance.write_json(target, artifact)
    puts JSON.pretty_generate(artifact.fetch("minimization"))
    0
  rescue Timeout::Error
    write_minimization_result(artifact, opts, "unknown", "Quint bounded simulation timed out.", commands || [])
  end

  def write_minimization_result(artifact, opts, status, reason, commands)
    artifact["minimization"] = { "status" => status, "method" => "Quint TypeScript bounded re-simulation",
                                 "reason" => reason, "replay_required" => true,
                                 "search" => { "attempts" => commands } }
    artifact["replay"] = { "status" => "not_run", "reason" => "the current trace was not replaced" }
    artifact["regression"] = { "status" => "not_promoted" }
    target = opts[:output] ? File.expand_path(opts.fetch(:output), opts.fetch(:root)) : File.expand_path(opts.fetch(:input))
    RailsFormal::Governance.write_json(target, artifact)
    puts JSON.pretty_generate(artifact.fetch("minimization"))
    status == "not_reduced" ? 0 : 1
  end

  def evaluate_property(expression, state)
    text = expression.strip
    negated = text.match?(/\Anot\s*\(/)
    text = text.sub(/\Anot\s*\(/, "").sub(/\)\z/, "") if negated
    match = text.match(/\A([A-Za-z_][A-Za-z0-9_]*)\s*(<=|>=|==|!=|<|>)\s*([A-Za-z_][A-Za-z0-9_]*|-?\d+)\z/)
    raise ArgumentError, "unsupported minimizer predicate" unless match
    left = itf_scalar(state.fetch(match[1]))
    right = match[3].match?(/\A-?\d+\z/) ? Integer(match[3]) : itf_scalar(state.fetch(match[3]))
    value = case match[2]
            when "<=" then left <= right
            when ">=" then left >= right
            when "==" then left == right
            when "!=" then left != right
            when "<" then left < right
            when ">" then left > right
            end
    negated ? !value : value
  rescue KeyError, TypeError
    raise ArgumentError, "state does not contain fields needed by predicate #{expression.inspect}"
  end

  def itf_scalar(value)
    return Integer(value.fetch("#bigint")) if value.is_a?(Hash) && value.key?("#bigint")
    return value.fetch("#boolean") if value.is_a?(Hash) && value.key?("#boolean")
    return value.fetch("tag") if value.is_a?(Hash) && value.key?("tag")

    value
  end

  def counterexample_trace_digest(trace)
    Digest::SHA256.hexdigest(JSON.generate(trace))
  end

  def replay_counterexample(argv)
    opts = options(argv, "Usage: rails_formal.rb counterexample replay --input ARTIFACT.json [--output PATH]")
    root = opts.fetch(:root)
    artifact = JSON.parse(File.read(required(opts, :input)))
    trace_file = File.join(root, ".rails-formal/replay/#{artifact.fetch('id')}.itf.json")
    RailsFormal::Governance.write_json(trace_file, artifact.fetch("trace"))
    replay_tool = File.expand_path("tools/replay_quint_trace.rb", root)
    rails_ruby = RailsRubyBin.resolve(root)
    command = [rails_ruby, replay_tool, "--trace", trace_file,
               "--total", artifact.fetch("total_days").to_s]
    started = Time.now.utc
    stdout, stderr, status = capture(command, chdir: root, timeout: opts.fetch(:timeout, 300),
                                     env: { "RAILS_REPLAY_RUBY_BIN" => rails_ruby })
    artifact["replay"] = { "status" => status.zero? ? "reproduced" : "not_reproduced", "command" => command,
                           "exit_status" => status, "started_at" => started.iso8601,
                           "trace_sha256" => artifact.fetch("trace_sha256"),
                           "finished_at" => Time.now.utc.iso8601, "stdout" => stdout, "stderr" => stderr }
    target = opts[:output] ? File.expand_path(opts.fetch(:output), root) : File.expand_path(opts.fetch(:input))
    RailsFormal::Governance.write_json(target, artifact)
    puts JSON.pretty_generate(artifact.fetch("replay"))
    status.zero? ? 0 : 1
  rescue Timeout::Error
    if defined?(artifact) && artifact && defined?(opts) && opts
      artifact["replay"] = { "status" => "unknown", "reason" => "Rails replay timed out" }
      target = opts[:output] ? File.expand_path(opts.fetch(:output), opts.fetch(:root)) : File.expand_path(opts.fetch(:input))
      RailsFormal::Governance.write_json(target, artifact)
    end
    warn "Rails replay timed out; counterexample remains unreproduced"
    124
  end

  ALLOWED_ACTION_ORACLE_SCRIPTS = %w[
    test/rails_formal_rails_replay_oracle.rb
    tools/rails_bug_replay_oracle.rb
  ].freeze

  def validate_allowlisted_action_oracle!(root, oracle_command)
    unless oracle_command.is_a?(Array) && oracle_command.length >= 2 &&
        oracle_command.all? { |item| item.is_a?(String) && !item.empty? }
      raise ArgumentError, "action replay oracle command must be an argv array of nonempty strings"
    end

    interpreter = oracle_command[0]
    interpreter_name = File.basename(interpreter).sub(/\.exe\z/i, "")
    unless interpreter == "ruby" || interpreter_name == "ruby"
      raise ArgumentError, "action replay oracle interpreter must be ruby (got #{interpreter.inspect})"
    end

    script_abs = File.expand_path(oracle_command[1], root)
    root_path = File.expand_path(root).tr("\\", "/")
    script_path = script_abs.tr("\\", "/")
    root_prefix = "#{root_path}/"
    raise ArgumentError, "action replay oracle script must live inside repository root" unless script_path.start_with?(root_prefix)
    relative_script = script_path.delete_prefix(root_prefix)
    unless ALLOWED_ACTION_ORACLE_SCRIPTS.include?(relative_script) && File.file?(script_abs)
      raise ArgumentError, "action replay oracle script #{relative_script.inspect} is not allowlisted"
    end

    extra_args = oracle_command.drop(2)
    index = 0
    while index < extra_args.length
      flag = extra_args[index]
      value = extra_args[index + 1]
      case flag
      when "--mode"
        raise ArgumentError, "invalid oracle --mode #{value.inspect}" unless %w[buggy fixed].include?(value)
      when "--bug"
        raise ArgumentError, "invalid oracle --bug #{value.inspect}" unless value.is_a?(String) && value.match?(/\Abug:[a-z0-9_]+\z/)
      else
        raise ArgumentError, "unrecognized allowlisted oracle flag #{flag.inspect}"
      end
      index += 2
    end

    normalized = ["ruby", relative_script, *extra_args]
    [normalized, script_abs, Digest::SHA256.file(script_abs).hexdigest]
  end

  # 昇格済み fixture はコミットされるため、実行環境のホームやチェックアウト先の絶対パスを残さない。
  # 実行ファイルは basename (ruby)、リポジトリ内パスは相対パスに揃える (validate_allowlisted_action_oracle! と同じ規約)。
  # Quint reduce は --out-itf に実行ごとにランダムな一時ディレクトリを渡すため、ホスト固有の
  # 一時パス (macOS の /var/folders/<ユーザー別ハッシュ>/T など) が fixture に混入する。固定の placeholder へ置換する。
  # それ以外の root 外の絶対パスは意味を保って相対化できないため、黙って残さず昇格を止める。
  TEMPORARY_DIRECTORY_PLACEHOLDER = "<tmpdir>"

  def absolute_path_argument?(argument)
    return false unless argument.is_a?(String)

    File.absolute_path?(argument) || argument.start_with?("/") || argument.match?(/\A[A-Za-z]:[\\\/]/)
  end

  def portable_command(root, command)
    root_prefix = "#{File.expand_path(root).tr('\\', '/')}/"
    temporary_prefixes = [Dir.tmpdir, File.realpath(Dir.tmpdir)].uniq.map { |directory| "#{directory.tr('\\', '/')}/" }
    command.each_with_index.map do |argument, index|
      next argument unless absolute_path_argument?(argument)

      normalized = argument.tr("\\", "/")
      next normalized.delete_prefix(root_prefix) if normalized.start_with?(root_prefix)
      next File.basename(argument) if index.zero?
      next "#{TEMPORARY_DIRECTORY_PLACEHOLDER}/#{File.basename(argument)}" if temporary_prefixes.any? { |prefix| normalized.start_with?(prefix) }

      raise ArgumentError, "promoted counterexample command must not contain an absolute path outside the repository or temporary directory (#{argument})"
    end
  end

  def make_artifact_commands_repository_relative!(root, artifact)
    Array(artifact.dig("search", "attempts")).each do |attempt|
      attempt["command"] = portable_command(root, attempt["command"]) if attempt.is_a?(Hash) && attempt["command"].is_a?(Array)
    end
    replay = artifact["replay"]
    replay["command"] = portable_command(root, replay["command"]) if replay.is_a?(Hash) && replay["command"].is_a?(Array)

    root_prefix = "#{File.expand_path(root).tr('\\', '/')}/"
    return unless JSON.generate(artifact).tr("\\", "/").include?(root_prefix)

    # command 以外 (stdout など) に残った絶対パスは機械的に直せないため、黙って書き出さず昇格を止める。
    raise ArgumentError, "promoted counterexample must not contain an absolute repository path (#{root_prefix})"
  end

  def promote_counterexample(argv)
    opts = options(argv, "Usage: rails_formal.rb counterexample promote --input ARTIFACT.json --reviewer NAME --reason TEXT")
    artifact = JSON.parse(File.read(required(opts, :input)))
    root = opts.fetch(:root)
    reviewer = required(opts, :reviewer).strip
    reason = required(opts, :reason).strip
    raise ArgumentError, "reviewer and reason must be nonempty" if reviewer.empty? || reason.empty?
    min_status = artifact.dig("minimization", "status")
    raise ArgumentError, "only a model-replayable minimized counterexample can be promoted" unless %w[prefix_minimized bounded_reduced action_minimized].include?(min_status)
    raise ArgumentError, "only a replayed counterexample can be promoted" unless artifact.dig("replay", "status") == "reproduced"
    trace_digest = counterexample_trace_digest(artifact.fetch("trace"))
    raise ArgumentError, "counterexample trace digest is stale" unless artifact.fetch("trace_sha256") == trace_digest
    raise ArgumentError, "Rails replay did not use the current minimized trace" unless artifact.dig("replay", "trace_sha256") == trace_digest
    model_path = File.join(root, artifact.dig("model", "path"))
    raise ArgumentError, "counterexample model source is missing" unless File.file?(model_path)
    raise ArgumentError, "counterexample model digest is stale" unless Digest::SHA256.file(model_path).hexdigest == artifact.dig("model", "sha256")

    if min_status == "action_minimized"
      oracle_cmd = artifact.dig("replay", "oracle_command") || artifact.dig("minimization", "oracle_command")
      normalized_cmd, script_abs, oracle_sha = validate_allowlisted_action_oracle!(root, oracle_cmd)
      artifact["minimization"]["oracle_command"] = normalized_cmd
      artifact["minimization"]["oracle_sha256"] = oracle_sha
      artifact["minimization"]["attempts"] = Array(artifact.dig("minimization", "attempts")).map do |attempt|
        next attempt unless attempt.is_a?(Hash) && attempt["command"].is_a?(Array)

        sanitized = attempt.dup
        sanitized["command"] = normalized_cmd + ["<candidate.json>"]
        sanitized
      end
      artifact["replay"]["oracle_command"] = normalized_cmd
      artifact["replay"]["oracle_sha256"] = oracle_sha

      rails_ruby = RailsRubyBin.resolve(root)
      recheck = run_action_replay_oracle(root, artifact, artifact.dig("trace", "actions"),
                                         [rails_ruby, script_abs, *normalized_cmd.drop(2)],
                                         timeout: opts.fetch(:timeout, 300), max_attempts: 1)
      unless recheck.fetch("status") == "violation" && recheck.dig("replay", "status") == "reproduced"
        raise ArgumentError, "allowlisted action replay oracle did not reproduce minimized violation on promote"
      end

      if opts[:fixed_oracle_command]
        fixed_raw = JSON.parse(opts.fetch(:fixed_oracle_command))
        fixed_norm, fixed_abs, fixed_sha = validate_allowlisted_action_oracle!(root, fixed_raw)
        fixed_result = run_action_replay_oracle(root, artifact, artifact.dig("trace", "actions"),
                                                [rails_ruby, fixed_abs, *fixed_norm.drop(2)],
                                                timeout: opts.fetch(:timeout, 300), max_attempts: 1)
        unless fixed_result.fetch("status") == "not_reproduced"
          raise ArgumentError, "fixed oracle unexpectedly returned #{fixed_result.fetch('status').inspect} (expected not_reproduced)"
        end
        artifact["differential_oracle"] = {
          "fixed_oracle_command" => fixed_norm,
          "oracle_sha256" => fixed_sha,
          "fixed_status" => "not_reproduced",
          "checked_at" => Time.now.utc.iso8601
        }
      end
    end

    if opts[:bug_reference]
      raw_ref = opts.fetch(:bug_reference)
      parsed_ref = raw_ref.strip.start_with?("{") ? JSON.parse(raw_ref) : JSON.parse(File.read(File.expand_path(raw_ref, root)))
      raise ArgumentError, "--bug-reference must be a JSON object" unless parsed_ref.is_a?(Hash) && !parsed_ref.empty?
      artifact["bug_reference"] = parsed_ref
    end

    make_artifact_commands_repository_relative!(root, artifact)
    artifact["regression"] = { "status" => "promoted", "reviewer" => reviewer,
                              "reason" => reason, "trace_sha256" => trace_digest, "at" => Time.now.utc.iso8601 }
    output = File.join(root, "test/fixtures/counterexamples/#{artifact.fetch('id')}.json")
    RailsFormal::Governance.write_json(output, artifact)
    puts output
    0
  end

  def cegar(argv)
    opts = options(argv, "Usage: rails_formal.rb cegar --contract CONTRACT.json [--quint-bin PATH] [--verify-veil] [--output PATH]")
    contract_path = File.expand_path(required(opts, :contract), opts.fetch(:root))
    contract_doc = JSON.parse(File.read(contract_path))
    refiner = RailsFormal::SemanticPreservation::CegarRefiner.new(
      quint_bin: opts[:quint_bin] || ENV.fetch("QUINT_BIN", "quint"),
      verify_veil: !!opts[:verify_veil]
    )
    result = refiner.run(contract_document: contract_doc)
    if opts[:output]
      RailsFormal::Governance.write_json(File.expand_path(opts.fetch(:output), opts.fetch(:root)), result)
    else
      puts JSON.pretty_generate(result)
    end
    %w[safe_under_coarse_abstraction safe_under_contract].include?(result.fetch("status")) ? 0 : 1
  end

  def preservation_report(argv)
    opts = options(argv, "Usage: rails_formal.rb preservation-report --contract CONTRACT.json [--format json|markdown] [--output PATH]")
    contract_path = File.expand_path(required(opts, :contract), opts.fetch(:root))
    doc = RailsFormal::Validation.artifact_schema!("dependency-contract", JSON.parse(File.read(contract_path)))
    builder = RailsFormal::SemanticPreservation::ReportBuilder.new

    components = [
      {
        "name" => "RSpec assertion translation",
        "category" => "rspec_translation",
        "status" => "proved",
        "level" => "S5",
        "basis" => "Rails.ScenarioIR.lowerScenarioState_checks_match_expectations"
      },
      {
        "name" => "Rails state transition abstraction",
        "category" => "state_abstraction",
        "status" => "contract_dependent",
        "level" => "S3",
        "basis" => "Rails.AbstractionContract.refined_overapproximates_concrete_of_contract"
      }
    ]
    doc.fetch("dependencies").each do |dep|
      contract = dep.fetch("contract")
      cap = RailsFormal::SemanticPreservation.dependency_assurance_cap(
        effect_frame: dep.fetch("effect_frame"),
        contract_status: contract.fetch("status"),
        proof_ref: contract["proof_ref"]
      )
      status = case contract.fetch("status")
               when "proved" then "proved"
               when "tested" then "tested_unproved"
               when "assumed" then "assumed_unproved"
               else "observed_only"
               end
      components << {
        "name" => "#{dep.fetch('gem')} (#{dep.fetch('operation')}) contract",
        "category" => "dependency_contract",
        "status" => status,
        "level" => cap,
        "basis" => contract["predicate_description"] || contract["predicate_quint"] || "Conservative nondet (no contract)"
      }
    end
    doc.dig("observation_scope", "out_of_scope").each do |item|
      components << {
        "name" => item,
        "category" => "out_of_scope",
        "status" => "out_of_scope",
        "level" => "OUT_OF_SCOPE",
        "basis" => "Explicitly declared out of observation/verification scope"
      }
    end

    report = builder.build(
      workflow: doc.fetch("workflow"),
      translation_scope: doc.fetch("translation_scope"),
      observation_scope: doc.fetch("observation_scope"),
      components: components,
      dependencies: doc.fetch("dependencies")
    )

    fmt = opts[:format] || "json"
    rendered = case fmt
               when "json" then JSON.pretty_generate(report)
               when "markdown" then builder.render_markdown(report)
               else raise ArgumentError, "unsupported format #{fmt.inspect} (expected json or markdown)"
               end
    if opts[:output]
      File.write(File.expand_path(opts.fetch(:output), opts.fetch(:root)), rendered)
    else
      puts rendered
    end
    0
  end

  def generalize_and_check(argv)
    opts = options(argv, "Usage: rails_formal.rb generalize-and-check --spec SPEC.rb [--provider gemini|openai|manual] [--quint-expression EXPR] [--project ID] [--output RESULT.json]")
    root = opts.fetch(:root)
    spec_rel = required(opts, :spec)
    spec_path = File.expand_path(spec_rel, root)
    evidence_doc = RailsFormal::EvidenceExtractor.new(root: root).extract([spec_path])
    evidence_ids = evidence_doc.fetch("evidence")
                               .select { |item| item.fetch("class") == "test_expectation" }
                               .first(RailsFormal::GeminiHypothesisProvider::MAX_EVIDENCE_ITEMS)
                               .map { |item| item.fetch("id") }
    raise ArgumentError, "no RSpec test_expectation evidence extracted from #{spec_rel}" if evidence_ids.empty?

    provider_name = opts.fetch(:provider, "gemini")
    proposal = case provider_name
               when "gemini"
                 provider = RailsFormal::GeminiHypothesisProvider.new(
                   project: opts[:project] || ENV["GOOGLE_CLOUD_PROJECT"],
                   model: opts[:provider_model] || ENV.fetch("GEMINI_MODEL", RailsFormal::GeminiHypothesisProvider::DEFAULT_MODEL),
                   location: opts[:location] || ENV.fetch("GOOGLE_CLOUD_LOCATION", "global")
                 )
                 provider.propose(
                   evidence_doc,
                   evidence_ids: evidence_ids,
                   include_quint: true,
                   allowed_quint_vars: RailsFormal::HypothesisChecker::ALLOWED_QUINT_VARS
                 )
               when "openai"
                 provider = RailsFormal::OpenAIHypothesisProvider.new(
                   model: opts[:provider_model] || ENV["OPENAI_MODEL"]
                 )
                 provider.propose(
                   evidence_doc,
                   evidence_ids: evidence_ids,
                   include_quint: true,
                   allowed_quint_vars: RailsFormal::HypothesisChecker::ALLOWED_QUINT_VARS
                 )
               when "manual"
                 expr = required(opts, :quint_expression)
                 {
                   "predicate" => "Manual Quint hypothesis: #{expr}",
                   "quint_expression" => expr,
                   "evidence_ids" => evidence_ids,
                   "assumptions" => ["Evaluated only against the extracted RSpec scenarios and bounded model check"],
                   "expected_counterexamples" => ["Any state violating (#{expr})"],
                   "generator" => "manual"
                 }
               else
                 raise ArgumentError, "unknown provider #{provider_name.inspect}; expected gemini, openai, or manual"
               end

    candidate = RailsFormal::Governance.hypothesis(proposal, evidence_doc)
    checker = RailsFormal::HypothesisChecker.new(quint_bin: opts[:quint_bin] || ENV.fetch("QUINT_BIN", "quint"))
    check = checker.check_against_rspec_spec(
      spec_path: spec_path,
      quint_expression: candidate.fetch("proposed_quint_expression")
    )

    candidate["formalization"] = {
      "expression" => candidate.fetch("proposed_quint_expression"),
      "model" => spec_rel,
      "source" => "llm_proposed_quint_expression",
      "natural_language_equivalence" => "not_checked"
    }
    candidate["verification"] = {
      "status" => check.fetch("status") == "consistent_with_rspec_examples" ? "passed" : "failed",
      "method" => "Deterministic Quint typecheck/test of proposed Quint expression against extracted RSpec scenarios + bounded model check; natural-language equivalence is not checked",
      "proves_natural_language_predicate" => false,
      "artifact" => nil
    }

    result = {
      "schema_version" => 1,
      "spec" => spec_rel,
      "evidence_count" => evidence_ids.length,
      "candidate" => candidate,
      "consistency_check" => check
    }
    if opts[:output]
      RailsFormal::Governance.write_json(File.expand_path(opts.fetch(:output), root), result)
    else
      puts JSON.pretty_generate(result)
    end
    check.fetch("status") == "consistent_with_rspec_examples" ? 0 : 1
  end

  def report(argv)
    opts = options(argv, "Usage: rails_formal.rb report --input EVIDENCE.json [--output REPORT.md]")
    evidence = JSON.parse(File.read(required(opts, :input)))
    counts = evidence.fetch("evidence").group_by { |item| item.fetch("class") }.transform_values(&:length)
    coverage = evidence.fetch("coverage")
    lines = ["# Rails Formal verification report", "", "- Commit: `#{evidence.dig('repository', 'commit')}`",
             "- Extractor: `#{evidence.fetch('extractor_version')}`", "", "## Evidence counts", ""]
    counts.sort.each { |klass, count| lines << "- #{klass}: #{count}" }
    lines.concat(["", "## Source coverage", "", "| Source | Status | Evidence | Uninterpreted | Inventory | Reason |",
                  "|---|---|---:|---:|---|---|"])
    coverage.each do |item|
      notes = item["reason"]
      if item.fetch("status") == "partial"
        notes = "details retained in Evidence JSON"
      end
      inventory = item.fetch("construct_inventory", {}).sort.map { |name, count| "`#{name}` ×#{count}" }.join(", ")
      lines << "| `#{item.fetch('source')}` | #{item.fetch('status')} | #{item.fetch('evidence_count', 0)} | " \
               "#{item.fetch('uninterpreted_construct_count', 0)} | #{inventory} | #{notes} |"
    end
    if opts[:candidates]
      candidate_doc = RailsFormal::Validation.candidates!(JSON.parse(File.read(File.expand_path(opts.fetch(:candidates), opts.fetch(:root)))))
      states = candidate_doc.fetch("candidates").group_by { |candidate| candidate.dig("review", "status") }.transform_values(&:length)
      verified = candidate_doc.fetch("candidates").count { |candidate| candidate.dig("verification", "status") == "passed" }
      verification_states = candidate_doc.fetch("candidates").group_by { |candidate| candidate.dig("verification", "status") }
        .transform_values(&:length)
      lines.concat(["", "## Candidate status", "", "- Total: #{candidate_doc.fetch('candidates').length}",
                    "- Runtime/Lean/Quint verified: #{verified}"])
      states.sort.each { |state, count| lines << "- Review #{state}: #{count}" }
      verification_states.sort.each { |state, count| lines << "- Verification #{state}: #{count}" }
    end
    if opts[:updr]
      synthesis = JSON.parse(File.read(File.expand_path(opts.fetch(:updr), opts.fetch(:root))))
      lines.concat(["", "## Veil UPDR", "", "- Status: #{synthesis.fetch('status')}",
                    "- Strengthening clauses: #{synthesis.fetch('strengthening_clause_count', 0)}",
                    "- Kernel certificate: #{synthesis.dig('certificate', 'kernel_checked')}"])
      usage = synthesis.fetch("resource_usage", {})
      lines << "- Veil solver calls: #{usage['veil_solver_calls'] || 'unavailable'}"
      lines << "- Veil solver time (s): #{usage['veil_solver_seconds'] || 'unavailable'}"
    end
    if opts[:obligation]
      obligation = JSON.parse(File.read(File.expand_path(opts.fetch(:obligation), opts.fetch(:root))))
      lines.concat(["", "## Property obligations", "", "- Overall: #{obligation.fetch('status')}"])
      obligation.fetch("results").each { |step| lines << "- #{step.fetch('name')}: #{step.fetch('status')}" }
    end
    if opts[:refinement]
      refinement = JSON.parse(File.read(File.expand_path(opts.fetch(:refinement), opts.fetch(:root))))
      lines.concat(["", "## Rails adapter boundary", "", "- Lean scenario correspondence: #{refinement.dig('claims', 'lean_scenario_model_correspondence')}",
                    "- Selected Quint/Rails traces: #{refinement.dig('claims', 'quint_to_rails_selected_trace')}",
                    "- Universal Rails/SQL refinement: #{refinement.dig('claims', 'rails_database_semantics')}",
                    "- Concurrent refinement: #{refinement.dig('claims', 'concurrent_refinement')}"])
    end
    if opts[:semantic_preservation]
      sp = RailsFormal::Validation.artifact_schema!(
        "semantic-preservation",
        JSON.parse(File.read(File.expand_path(opts.fetch(:semantic_preservation), opts.fetch(:root))))
      )
      lines.concat(["", "## Semantic Preservation Level", "",
                    "- Overall level: `#{sp.fetch('overall_level')}`#{sp.fetch('conditional') ? ' (conditional)' : ''}",
                    "- Summary: #{sp.fetch('summary')}"])
      sp.fetch("dependency_contracts").each do |dep|
        lines << "- Dependency `#{dep.fetch('operation')}` (#{dep.fetch('gem')}): frame=`#{dep.fetch('effect_frame')}`, contract=`#{dep.fetch('contract_status')}`, max=`#{dep.fetch('max_allowed_level')}`"
      end
    end
    lines.concat(["", "## Assurance boundaries", "",
                  "- L1 evidence extraction means syntax was accepted by a named extractor; it is not requirement approval.",
                  "- `partial` coverage preserves source evidence but leaves some constructs uninterpreted and is not counted as verified.",
                  "- Quint/Veil checks cover only the named model, constants, and tool semantics in the stored run artifact.",
                  "- Lean results cover the explicit theorem and assumptions recorded by the proof audit.",
                  "- Rails replay is runtime evidence for the replayed inputs, database, and adapter; it is not a universal refinement theorem.",
                  "- Unsupported, failed-closed, unknown, and timed-out sources are not counted as verified.", ""])
    output = opts[:output] ? File.expand_path(opts.fetch(:output), opts.fetch(:root)) : nil
    output ? File.write(output, lines.join("\n")) : puts(lines.join("\n"))
    coverage.any? { |entry| %w[failed_closed unsupported].include?(entry["status"]) } ? 1 : 0
  end

  def classify_updr(exit_status, text)
    return "unsafe" if text.match?(/counterexample|reachable violation|Invariant violated/i)
    return "invariant_found" if exit_status.zero? && text.match?(/Found an inductive invariant|strengthening clause/i)
    return "no_universal_invariant" if text.match?(/no universal inductive invariant/i)
    return "unknown" if text.match?(/unknown|timeout|timed out/i)
    return "unsupported" if text.match?(/unsupported|not supported|cannot synthesize/i)

    "error"
  end

  def quint_version(binary)
    stdout, = Open3.capture2(binary, "--version")
    stdout.strip
  rescue StandardError
    "unknown"
  end

  # Use the same unique Minitest summary for the report and the decision.
  def minitest_counts(output)
    lines = output.lines.map(&:strip).grep(/\A\d+ runs?,/)
    return unless lines.one?

    match = /\A(\d+) runs?, (\d+) assertions?, (\d+) failures?, (\d+) errors?, (\d+) skips?\z/.match(lines.first)
    %w[runs assertions failures errors skips].zip(match.captures.map(&:to_i)).to_h if match
  end

  def minitest_complete?(counts, expected)
    !counts.nil? && counts.fetch("runs") == expected && counts.fetch("assertions").positive? &&
      counts.values_at("failures", "errors", "skips") == [0, 0, 0]
  end

  def capture(command, chdir:, timeout:, env: {})
    stdout = (+"").force_encoding(Encoding::UTF_8)
    stderr = (+"").force_encoding(Encoding::UTF_8)
    status = nil
    open_options = { chdir: chdir }
    # POSIX process groups let a timeout kill grandchildren (Lake, Quint,
    # Bundler). Windows has no pgroup spawn option; terminate the child tree
    # with taskkill in terminate_process_group instead.
    open_options[:pgroup] = true unless Gem.win_platform?
    Open3.popen3(env, *command, **open_options) do |stdin, out, err, wait|
      stdin.close
      out.set_encoding(Encoding::UTF_8, Encoding::UTF_8, invalid: :replace, undef: :replace)
      err.set_encoding(Encoding::UTF_8, Encoding::UTF_8, invalid: :replace, undef: :replace)
      readers = [Thread.new { stdout << out.read }, Thread.new { stderr << err.read }]
      readers.each { |reader| reader.report_on_exception = false }
      begin
        Timeout.timeout(timeout) do
          status = wait.value.exitstatus || 1
          readers.each(&:join)
        end
      rescue Timeout::Error
        terminate_process_group(wait.pid, wait)
        readers.each do |reader|
          reader.join(1)
          reader.kill if reader.alive?
          reader.join
        end
        raise
      ensure
        [out, err].each { |stream| stream.close unless stream.closed? }
      end
    end
    [stdout, stderr, status]
  end

  def terminate_process_group(pid, wait_thread)
    if Gem.win_platform?
      system("taskkill", "/PID", pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
      wait_thread.join
      return
    end

    begin
      Process.kill("TERM", -pid)
    rescue Errno::ESRCH
      nil
    ensure
      wait_thread.join(0.25)
      begin
        Process.kill("KILL", -pid)
      rescue Errno::ESRCH
        nil
      end
      wait_thread.join
    end
  end

  def required(opts, key)
    opts[key] || raise(ArgumentError, "--#{key.to_s.tr('_', '-')} is required")
  end

  # Spec/diff views live in their own executables so they remain usable from a
  # checkout without booting the Rails replay stack. This wrapper keeps a single
  # documented entry point and propagates the child's fail-closed exit code.
  def delegate_tool(name, argv)
    path = File.expand_path(name, __dir__)
    system(RbConfig.ruby, path, *argv)
    status = $?
    status&.exitstatus || 2
  end
end

exit RailsFormalCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
