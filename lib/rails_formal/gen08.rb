# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "optparse"
require_relative "gen01"
require_relative "gen02"
require_relative "gen03"
require_relative "gen04"
require_relative "gen05"
require_relative "gen06"
require_relative "gen07"

module RailsFormal
  # GEN-08.W1: connect GEN-01..GEN-07 into a single prove-rspec workflow.
  # Formal proof results are kept separate from Rails observation,
  # implementation equivalence, and business validity.
  module Gen08
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gen08_prove_rspec"
    REPROPOSAL_LIMIT = 3
    OPTIONAL_FIELDS = %w[target input_type output_type evidence_ids payload_sha256].freeze
    ALLOWED_CANDIDATE_KEYS = (%w[id pre body] + OPTIONAL_FIELDS).freeze

    class InputError < StandardError
      attr_reader :status, :reason, :exit_code

      def initialize(status, reason, exit_code, detail = nil)
        @status = status
        @reason = reason
        @exit_code = exit_code
        super(detail ? "#{reason}: #{detail}" : reason)
      end
    end

    module_function

    def run(argv, replay: nil, domain: nil, out: $stdout, err: $stderr, provider: nil)
      opts, help = parse_args(argv.dup)
      if help
        out.puts help_text
        return 0
      end

      result, code = execute(opts, replay: replay, domain: domain, provider: provider)
      out.puts(opts[:json] ? JSON.pretty_generate(result) : human_report(result))
      code
    rescue InputError => error
      result = error_result(error)
      if Array(argv).include?("--json")
        out.puts JSON.pretty_generate(result)
      else
        err.puts "prove-rspec: #{error.message}"
        out.puts human_report(result)
      end
      error.exit_code
    rescue JSON::ParserError => error
      wrapped = InputError.new("invalid_input", "invalid_json", 2, error.message)
      return report_error(wrapped, argv, out, err)
    end

    def report_error(error, argv, out, err)
      result = error_result(error)
      if Array(argv).include?("--json")
        out.puts JSON.pretty_generate(result)
      else
        err.puts "prove-rspec: #{error.message}"
      end
      error.exit_code
    end

    def parse_args(argv)
      opts = { json: false, max_trials: 100 }
      help = false
      parser = OptionParser.new do |o|
        o.banner = "Usage: ruby tools/spec_workflow.rb prove-rspec --spec FILE --candidates JSONFILE [--json] [--out DIR]"
        o.on("--spec FILE", "RSpec source file (read as full bytes)") { |v| opts[:spec] = v }
        o.on("--candidates JSONFILE", "Neutral recorded candidate JSON array or single object") { |v| opts[:candidates] = v }
        o.on("--provider NAME", %w[openai gemini opencode], "Request a candidate for public examples") { |v| opts[:provider] = v }
        o.on("--json", "Emit machine-readable JSON") { opts[:json] = true }
        o.on("--out DIR", "Write per-candidate Lean/proof files and report.json") { |v| opts[:out] = v }
        o.on("--reproposal FILE", "Bounded replacement candidate JSON (max #{REPROPOSAL_LIMIT})") { |v| opts[:reproposal] = v }
        o.on("--observations JSONFILE", "Offline source-bound replay observations JSON") { |v| opts[:observations] = v }
        o.on("--domain JSON", "Bounded distinguishing domain (e.g. {\"min\":-10,\"max\":10})") { |v| opts[:domain_json] = v }
        o.on("--max-trials N", Integer, "Distinguishing search bound") { |v| opts[:max_trials] = v }
        o.on("-h", "--help", "Show prove-rspec help") { help = true }
      end
      parser.parse!(argv)
      raise InputError.new("invalid_input", "unexpected_arguments", 2, argv.join(" ")) unless argv.empty?
      return [opts, true] if help

      raise InputError.new("invalid_input", "missing_spec", 2) unless opts[:spec].is_a?(String) && !opts[:spec].empty?
      if opts[:provider] && opts[:candidates]
        raise InputError.new("invalid_input", "multiple_candidate_sources", 2)
      end
      unless opts[:provider] || (opts[:candidates].is_a?(String) && !opts[:candidates].empty?)
        raise InputError.new("invalid_input", "missing_candidates", 2)
      end
      if opts.key?(:domain_json)
        opts[:domain] = parse_domain(opts[:domain_json])
      end
      unless opts[:max_trials].is_a?(Integer) && opts[:max_trials] >= 0
        raise InputError.new("invalid_input", "invalid_max_trials", 2)
      end
      [opts, false]
    rescue OptionParser::ParseError => error
      raise InputError.new("invalid_input", "invalid_options", 2, error.message)
    end

    def help_text
      <<~HELP
        Usage: ruby tools/spec_workflow.rb prove-rspec --spec FILE --candidates JSONFILE [--json] [--out DIR]

        Prove recorded RSpec generalization candidates through GEN-03 -> GEN-04 -> GEN-05 -> GEN-06.
          --spec FILE           RSpec source file (read as full bytes)
          --candidates FILE     JSON array of {id,pre,body}, or single {pre,body} with auto-id
          --json                Emit machine-readable JSON instead of concise text
          --out DIR             Write per-candidate .lean/.proof.json files and report.json
          --reproposal FILE     Bounded replacement candidate(s), max #{REPROPOSAL_LIMIT}; old proofs are invalidated
          --observations FILE   Offline replay JSON bound to --spec source_sha256
          --domain JSON         Bounded distinguishing domain (default: Int -10..10 or Bool true/false)
          --max-trials N        Bounded distinguishing trial limit (default 100)
        For multiple files use prove-rspec --app DIRECTORY --help.
        --provider openai|gemini|opencode instead of --candidates sends numeric/boolean examples with
        anonymized identifiers to that provider. Use only public examples.
        Exit: 0 fully proved formal claims; 1 partial/blocked/stale failure; 2 invalid input.
        Business validity and implementation equivalence are reported separately as unproved.
      HELP
    end

    def live_candidate(group, name, provider)
      if name == "opencode" && !provider
        require_relative "gen_opencode"
        provider = GenOpencode.new
      end
      provider ||= name == "openai" ? OpenAIHypothesisProvider.new : GeminiHypothesisProvider.new
      Gen03.propose(group, provider).slice(*Gen03::CANDIDATE_KEYS)
    rescue Gen03::InvalidCandidate
      raise InputError.new("invalid_input", "invalid_provider_candidate", 2)
    rescue StandardError => error
      # Network exceptions may contain credentials or request bodies.
      raise InputError.new("blocked", "provider_unavailable", 1, error.class.name)
    end

    def execute(opts, replay: nil, domain: nil, provider: nil)
      source_path = opts.fetch(:spec)
      candidates_path = opts[:candidates]
      source_bytes = read_binary(source_path, "missing_spec")
      source_sha = Digest::SHA256.hexdigest(source_bytes)
      evidence = Gen01.extract(source: source_bytes, path: source_path)
      if !evidence["expectations"].is_a?(Array) || evidence["expectations"].empty?
        raise InputError.new("invalid_input", "empty_input", 2, "no extracted expectations")
      end
      if Array(evidence["exclusions"]).any?
        raise InputError.new("invalid_input", "exclusions_present", 2, "#{evidence['exclusions'].length} exclusion(s)")
      end

      grouped = Gen02.group(evidence)
      if Array(grouped["conflicts"]).any?
        raise InputError.new("invalid_input", "conflicts_present", 2, "#{grouped['conflicts'].length} conflict(s)")
      end
      if Array(grouped["exclusions"]).any?
        raise InputError.new("invalid_input", "exclusions_present", 2, "#{grouped['exclusions'].length} exclusion(s)")
      end
      groups = grouped.fetch("groups")
      raise InputError.new("invalid_input", "empty_input", 2, "no Gen02 groups") if groups.empty?
      if groups.length != 1
        raise InputError.new("invalid_input", "mixed_targets", 2, "#{groups.length} Gen02 groups")
      end
      group = groups.first

      raw_candidates = if opts[:provider]
                         live_candidate(group, opts[:provider], provider)
                       else
                         parse_json_file(candidates_path, "invalid_candidates")
                       end
      single = !raw_candidates.is_a?(Array)
      raw_items = single ? [raw_candidates] : raw_candidates
      raise InputError.new("invalid_input", "empty_input", 2, "candidates array is empty") if raw_items.empty?

      seen_ids = {}
      completed = raw_items.each_with_index.map do |item, index|
        entry = complete_candidate(
          item, group, source_sha: source_sha, path: candidates_path,
          index: index, single: single, require_id: !single
        )
        if seen_ids.key?(entry[:candidate]["id"])
          raise InputError.new("invalid_input", "duplicate_candidate_id", 2, entry[:candidate]["id"])
        end
        seen_ids[entry[:candidate]["id"]] = true
        entry
      end

      initial_entries = completed.map { |entry| prove_candidate(entry, group, evidence, source_sha) }
      active = initial_entries
      reproposal_report = nil
      invalidated_history = []

      if opts[:reproposal]
        if initial_entries.length != 1
          raise InputError.new("invalid_input", "reproposal_requires_single_candidate", 2)
        end
        reproposal_report, active_entries = run_reproposals(
          opts[:reproposal], initial_entries.first, group, evidence, source_sha
        )
        # All entries except the final active candidate are invalidated history.
        active = [active_entries.last]
        invalidated_history.concat(active_entries[0...-1])
      end

      observations_replay = nil
      if opts[:observations]
        observations_replay = load_observations(opts[:observations], source_sha: source_sha)
      end

      distinguish_result = nil
      if active.length == 2
        distinguish_result = run_distinguish(
          group, active[0][:candidate], active[1][:candidate],
          domain: domain || opts[:domain] || default_domain(group["input_type"]),
          max_trials: opts.fetch(:max_trials, 100),
          replay: replay || observations_replay
        )
      end

      active_records = active.map do |entry|
        record = candidate_record(entry, group, source_sha)
        record["formal"]["distinguish_status"] = distinguish_result["status"] if distinguish_result && active.length == 2
        record
      end

      history_records = []
      if opts[:reproposal]
        invalidated_history.each_with_index do |entry, index|
          record = candidate_record(entry, group, source_sha)
          record["status"] = "invalidated"
          record["invalidated_by"] = active_records.first["id"]
          record["old_proof_status"] = "invalidated"
          record["reproposal_index"] = index + 1
          record["proof"] = record["proof"].merge(
            "status" => "invalidated",
            "old_proof_status" => "invalidated",
            "invalidated_by" => active_records.first["id"]
          )
          history_records << record
        end
      end

      all_records = history_records + active_records
      counts = {
        "total_targets" => 1,
        "total_expectations" => group.fetch("expectations").length,
        "excluded" => 0,
        "total" => active_records.length,
        "passed" => active_records.count { |row| row["status"] == "proved" },
        "failed" => active_records.count { |row| row["status"] != "proved" }
      }

      status, formal_status, reason, exit_code = overall_status(active_records, !reproposal_report.nil?)

      result = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "status" => status,
        "formal_status" => formal_status,
        "reason" => reason,
        "source" => {
          "path" => source_path,
          "sha256" => source_sha,
          "bytes" => source_bytes.bytesize
        },
        "input_version" => 1,
        "provenance" => {
          "source_path" => source_path,
          "source_sha256" => source_sha,
          "group_id" => group["id"],
          "target" => group["target"],
          "evidence_ids" => group.fetch("expectations").map { |row| row["id"] }
        },
        "group" => {
          "id" => group["id"],
          "target" => group["target"],
          "input_type" => group["input_type"],
          "output_type" => group["output_type"],
          "expectation_ids" => group.fetch("expectations").map { |row| row["id"] },
          "expectations" => group.fetch("expectations").length
        },
        "counts" => counts,
        "exclusions" => [],
        "conflicts" => [],
        "candidates" => all_records,
        "active_candidate_ids" => active_records.map { |row| row["id"] },
        "dimensions" => dimensions(group, active_records, source_sha, source_path),
        "unproved" => [
          {
            "dimension" => "rails_observation",
            "status" => "unknown",
            "reason" => "not_observed"
          },
          {
            "dimension" => "implementation_equivalence",
            "status" => "unknown",
            "reason" => "implementation_not_compared"
          },
          {
            "dimension" => "business_validity",
            "status" => "underspecified",
            "reason" => "business_norm_without_independent_approval"
          }
        ],
        "distinguish" => distinguish_result,
        "reproposal" => reproposal_report
      }

      if opts[:out]
        write_proof_files(opts[:out], result)
      end
      [result, exit_code]
    end

    def parse_json_file(path, reason)
      text = File.read(path, encoding: "utf-8")
      JSON.parse(text)
    rescue Errno::ENOENT, Errno::EACCES, SystemCallError => error
      raise InputError.new("invalid_input", reason, 2, error.message)
    rescue JSON::ParserError => error
      raise InputError.new("invalid_input", "invalid_json", 2, error.message)
    end

    def read_binary(path, reason)
      File.binread(path)
    rescue Errno::ENOENT, Errno::EACCES, SystemCallError => error
      raise InputError.new("invalid_input", reason, 2, error.message)
    end

    def complete_candidate(item, group, source_sha:, path:, index:, single:, require_id:)
      unless item.is_a?(Hash) && item.keys.all? { |key| key.is_a?(String) }
        raise InputError.new("invalid_input", "invalid_candidate", 2, "candidate must be a string-keyed object")
      end
      unknown = item.keys - ALLOWED_CANDIDATE_KEYS
      unless unknown.empty?
        raise InputError.new("invalid_input", "invalid_candidate", 2, "unexpected fields: #{unknown.join(', ')}")
      end
      unless item.key?("pre") && item.key?("body")
        raise InputError.new("invalid_input", "invalid_candidate", 2, "pre and body are required")
      end

      id = item["id"]
      if id.nil?
        if require_id
          raise InputError.new("invalid_input", "invalid_candidate", 2, "id is required for candidate arrays")
        end
        base = File.basename(path.to_s, File.extname(path.to_s)).tr("_", "-")
        id = base.empty? ? "candidate-#{index + 1}" : base
      end
      unless id.is_a?(String) && !id.empty?
        raise InputError.new("invalid_input", "invalid_candidate", 2, "id must be a nonempty string")
      end

      derived = {
        "target" => group.fetch("target"),
        "input_type" => group.fetch("input_type"),
        "output_type" => group.fetch("output_type"),
        "evidence_ids" => group.fetch("expectations").map { |row| row.fetch("id") }
      }

      %w[target input_type output_type].each do |field|
        next unless item.key?(field)
        unless item[field].is_a?(String) && item[field] == derived[field]
          raise InputError.new("evidence_stale", "digest_mismatch", 1, "#{field} does not match bound Gen02 group")
        end
      end
      if item.key?("evidence_ids")
        ids = item["evidence_ids"]
        valid = ids.is_a?(Array) && ids.all? { |v| v.is_a?(String) && !v.empty? }
        if !valid || ids.sort != derived["evidence_ids"].sort || ids.uniq.length != ids.length
          raise InputError.new("evidence_stale", "digest_mismatch", 1, "evidence_ids do not match bound Gen02 group")
        end
      end

      provided_payload = item["payload_sha256"]
      if item.key?("payload_sha256") && !(provided_payload.is_a?(String) && !provided_payload.empty?)
        raise InputError.new("evidence_stale", "digest_mismatch", 1, "payload_sha256 must be a nonempty string")
      end

      response = {
        "id" => id,
        "target" => item.key?("target") ? item["target"] : derived["target"],
        "input_type" => item.key?("input_type") ? item["input_type"] : derived["input_type"],
        "output_type" => item.key?("output_type") ? item["output_type"] : derived["output_type"],
        "pre" => item["pre"],
        "body" => item["body"],
        "evidence_ids" => item.key?("evidence_ids") ? item["evidence_ids"] : derived["evidence_ids"]
      }

      begin
        proposed = Gen03.propose(group, recorded_json: JSON.generate(response))
      rescue Gen03::InvalidCandidate => error
        raise InputError.new("invalid_input", error.reason, 2, error.message)
      end

      if provided_payload && provided_payload != proposed["payload_sha256"]
        raise InputError.new("evidence_stale", "digest_mismatch", 1, "payload_sha256 does not match validated candidate")
      end

      begin
        compiled = Gen04.compile(group, proposed)
      rescue ArgumentError => error
        raise InputError.new("invalid_input", "compile_failed", 2, error.message)
      end
      unless compiled["payload_sha256"] == proposed["payload_sha256"]
        raise InputError.new("evidence_stale", "digest_mismatch", 1, "compiled payload digest mismatch")
      end

      {
        candidate: proposed,
        compiled: compiled,
        source_sha: source_sha
      }
    end

    def prove_candidate(entry, group, evidence, source_sha)
      candidate = entry[:candidate]
      compiled = entry[:compiled]
      gen05 = safe_prove { Gen05.prove(group, candidate, evidence: evidence) }
      gen06 = safe_prove { Gen06.prove(group, candidate, evidence: evidence) }
      gen05 = verify_proof_binding(gen05, candidate, compiled, "entailment")
      gen06 = verify_proof_binding(gen06, candidate, compiled, "strictness")

      status = if gen05["status"] == "proved" && gen06["status"] == "proved"
                 "proved"
               elsif gen05["status"] == "evidence_stale" || gen06["status"] == "evidence_stale"
                 "evidence_stale"
               elsif gen06["status"] == "unknown" || gen05["status"] == "unknown"
                 "unknown"
               else
                 "refuted"
               end
      reason = if status == "proved"
                 nil
               elsif status == "evidence_stale"
                 "digest_mismatch"
               else
                 gen06["reason"] || gen05["reason"]
               end

      {
        candidate: candidate,
        compiled: compiled,
        source_sha: source_sha,
        status: status,
        reason: reason,
        gen05: gen05,
        gen06: gen06
      }
    end

    def safe_prove
      yield
    rescue ArgumentError, KeyError, TypeError, ZeroDivisionError => error
      failure_proof("refuted", "invalid_input", error.message)
    rescue SystemCallError
      failure_proof("unknown", "lean_unavailable")
    end

    def failure_proof(status, reason, detail = nil)
      {
        "status" => status,
        "lean_source" => "",
        "payload_sha256" => "",
        "theorem" => "",
        "axioms" => [],
        "reason" => reason
      }.tap { |result| result["detail"] = detail if detail }
    end

    def verify_proof_binding(proof, candidate, compiled, kind)
      unless proof.is_a?(Hash)
        return failure_proof("unknown", "invalid_proof_result")
      end
      if proof["status"] == "proved"
        payload = candidate["payload_sha256"]
        forbidden = Array(proof["axioms"]) - Gen06::ALLOWED_AXIOMS
        source = proof["lean_source"].to_s
        stale = if proof["payload_sha256"] != payload
                  "payload_digest_mismatch"
                elsif compiled["payload_sha256"] != payload
                  "compiled_digest_mismatch"
                elsif !source.include?("-- payload_sha256: #{payload}")
                  "proof_source_binding_missing"
                elsif proof["theorem"].to_s.empty?
                  "theorem_type_missing"
                elsif !forbidden.empty?
                  "unapproved_axiom"
                end
        if stale
          status = stale == "unapproved_axiom" ? "refuted" : "evidence_stale"
          return proof.merge(
            "status" => status,
            "reason" => stale == "unapproved_axiom" ? stale : "digest_mismatch",
            "binding_error" => stale,
            "proof_kind" => kind
          )
        end
      end
      proof.merge("proof_kind" => kind)
    end

    def verify_reproposal_proof_binding(proof, candidate, compiled, kind)
      verify_proof_binding(proof, candidate, compiled, kind)
    end

    def run_reproposals(path, initial_entry, group, evidence, source_sha)
      raw = parse_json_file(path, "invalid_reproposal")
      raw_items = if raw.is_a?(Hash) && raw["candidates"].is_a?(Array)
                    raw["candidates"]
                  elsif raw.is_a?(Array)
                    raw
                  else
                    [raw]
                  end
      raise InputError.new("invalid_input", "empty_input", 2, "reproposal is empty") if raw_items.empty?
      if raw_items.length > REPROPOSAL_LIMIT
        raise InputError.new("invalid_input", "reproposal_limit_exceeded", 2,
                             "max #{REPROPOSAL_LIMIT} reproposals")
      end

      old_entry = initial_entry
      entries = [initial_entry]
      reports = []
      raw_items.each_with_index do |item, index|
        single = !raw.is_a?(Array) && !(raw.is_a?(Hash) && raw["candidates"].is_a?(Array))
        new_entry = complete_candidate(
          item, group, source_sha: source_sha, path: path,
          index: index, single: single, require_id: false
        )
        new_id = new_entry[:candidate].fetch("id")
        if entries.any? { |e| e[:candidate]["id"] == new_id }
          new_id = "#{new_id}-reproposed#{index + 1}"
          raise InputError.new("invalid_input", "duplicate_candidate_id", 2) if entries.any? { |e| e[:candidate]["id"] == new_id }
          response = new_entry[:candidate].slice(*Gen03::CANDIDATE_KEYS).merge("id" => new_id)
          new_entry[:candidate] = Gen03.validate(group, response)
          new_entry[:compiled] = Gen04.compile(group, new_entry[:candidate])
        end
        old_proof = old_entry.fetch(:gen06).slice("status", "payload_sha256", "theorem", "axioms")
        begin
          report = Gen07.repropose(
            group, old_entry[:candidate], new_entry[:candidate],
            old_proofs: [old_proof].compact
          )
        rescue ArgumentError => error
          raise InputError.new("invalid_input", "invalid_reproposal", 2, error.message)
        end

        new_entry = prove_candidate(new_entry, group, evidence, source_sha)
        new_entry[:reproposal] = report
        entries << new_entry
        reports << report
        old_entry = new_entry
      end

      final_report = reports.last.merge(
        "reproposal_count" => reports.length,
        "reproposal_limit" => REPROPOSAL_LIMIT,
        "rerun_order" => %w[GEN-03 GEN-04 GEN-05 GEN-06],
        "proof_reused" => false
      )
      [final_report, entries]
    end

    def candidate_record(entry, group, source_sha)
      candidate = entry[:candidate]
      gen05 = entry[:gen05] || {}
      gen06 = entry[:gen06] || {}
      status = entry.fetch(:status)
      reason = entry[:reason]
      lean_source = gen06["lean_source"].to_s
      lean_source = gen05["lean_source"].to_s if lean_source.empty?
      proof = {
        "status" => status,
        "reason" => reason,
        "theorem" => gen06["theorem"] || gen05["theorem"].to_s,
        "axioms_by_theorem" => gen06["axioms_by_theorem"] || gen05["axioms_by_theorem"],
        "axioms" => (Array(gen06["axioms"]) | Array(gen05["axioms"])).sort,
        "payload_sha256" => candidate["payload_sha256"],
        "source_sha256" => source_sha,
        "lean_sha256" => lean_source.empty? ? nil : Digest::SHA256.hexdigest(lean_source),
        "lean_source" => lean_source,
        "witness" => gen06["witness"],
        "entailment" => {
          "status" => gen05["status"] || "unknown",
          "reason" => gen05["reason"],
          "theorem" => gen05["theorem"],
          "theorem_type" => Gen05.theorem_type(group),
          "axioms" => Array(gen05["axioms"]),
          "axioms_by_theorem" => gen05["axioms_by_theorem"],
          "lean_sha256" => gen05["lean_sha256"],
          "source_ids" => Array(gen05["source_ids"])
        },
        "strictness" => {
          "status" => gen06["status"] || "unknown",
          "reason" => gen06["reason"],
          "witness" => gen06["witness"]
        },
        "satisfiability" => {
          "status" => gen06["status"] == "proved" ? "proved" : "unknown",
          "reason" => gen06["reason"],
          "witness" => gen06["witness"]
        }
      }

      {
        "id" => candidate["id"],
        "target" => candidate["target"],
        "input_type" => candidate["input_type"],
        "output_type" => candidate["output_type"],
        "evidence_ids" => candidate["evidence_ids"],
        "payload_sha256" => candidate["payload_sha256"],
        "source_sha256" => source_sha,
        "status" => status,
        "reason" => reason,
        "formal" => {
          "entailment" => proof["entailment"],
          "strictness" => proof["strictness"],
          "satisfiability" => proof["satisfiability"],
          "coverage" => {
            "status" => gen05["status"] == "proved" ? "all_original_expectations" : "not_covered",
            "expectation_ids" => Array(gen05["source_ids"]).empty? ? group.fetch("expectations").map { |r| r["id"] } : gen05["source_ids"]
          }
        },
        "rails_observation" => {
          "status" => "unknown",
          "reason" => "not_observed"
        },
        "implementation_equivalence" => {
          "status" => "unknown",
          "reason" => "implementation_not_compared"
        },
        "business_validity" => {
          "status" => "underspecified",
          "reason" => "business_norm_without_independent_approval"
        },
        "proof" => proof,
        "candidate" => candidate.slice("id", "target", "input_type", "output_type", "pre", "body", "evidence_ids")
      }.merge(entry[:reproposal] ? { "reproposal" => entry[:reproposal] } : {})
    end

    def dimensions(group, active_records, source_sha, source_path)
      {
        "total_targets" => 1,
        "targets" => [{
          "target" => group["target"],
          "source_path" => source_path,
          "source_sha256" => source_sha,
          "expectation_ids" => group.fetch("expectations").map { |row| row["id"] },
          "total_expectations" => group.fetch("expectations").length
        }],
        "exclusions" => { "count" => 0, "items" => [] },
        "entailment" => {
          "status" => active_records.all? { |r| r.dig("formal", "entailment", "status") == "proved" } ? "proved" : "unproved",
          "candidates" => active_records.to_h { |r| [r["id"], r.dig("formal", "entailment", "status")] }
        },
        "strictness" => {
          "status" => active_records.all? { |r| r.dig("formal", "strictness", "status") == "proved" } ? "proved" : "unproved",
          "candidates" => active_records.to_h { |r| [r["id"], r.dig("formal", "strictness", "status")] }
        },
        "satisfiability" => {
          "status" => active_records.all? { |r| r.dig("formal", "satisfiability", "status") == "proved" } ? "proved" : "unproved",
          "candidates" => active_records.to_h { |r| [r["id"], r.dig("formal", "satisfiability", "status")] }
        },
        "rails_observation" => { "status" => "unknown", "reason" => "not_observed" },
        "implementation_equivalence" => { "status" => "unknown", "reason" => "implementation_not_compared" },
        "business_validity" => {
          "status" => "underspecified",
          "reason" => "business_norm_without_independent_approval"
        }
      }
    end

    def overall_status(active_records, reproposed)
      if active_records.any? { |row| row["status"] == "evidence_stale" }
        return ["evidence_stale", "unverified", "digest_mismatch", 1]
      end
      if active_records.all? { |row| row["status"] == "proved" }
        status = reproposed ? "invalidated" : "underspecified"
        return [status, "verified", nil, 0]
      end
      failed = active_records.reject { |row| row["status"] == "proved" }
      lean_missing = failed.all? do |row|
        row["status"] == "unknown" && row.dig("proof", "reason") == "lean_unavailable"
      end
      if lean_missing && active_records.none? { |row| row["status"] == "proved" }
        return ["blocked", "unverified", "lean_unavailable", 1]
      end
      ["partial_failure", "unverified", "candidate_proof_not_all_proved", 1]
    end

    def default_domain(input_type)
      if input_type == "Bool"
        { "values" => [true, false] }
      else
        { "min" => -10, "max" => 10, "step" => 1 }
      end
    end

    def parse_domain(value)
      text = value.to_s
      if (match = text.match(/\A\s*(-?\d+)\s*\.\.\s*(-?\d+)\s*\z/))
        return { "min" => match[1].to_i, "max" => match[2].to_i, "step" => 1 }
      end
      parsed = JSON.parse(text)
      unless parsed.is_a?(Hash) || parsed.is_a?(Array)
        raise InputError.new("invalid_input", "invalid_domain", 2, "--domain must be a JSON object or array")
      end
      parsed
    rescue JSON::ParserError => error
      raise InputError.new("invalid_input", "invalid_domain", 2, error.message)
    end

    def run_distinguish(group, left, right, domain:, max_trials:, replay:)
      Gen07.distinguish(
        group, left, right,
        domain: bounded_domain(domain, group["input_type"]),
        replay: replay,
        max_trials: max_trials
      )
    rescue ArgumentError, TypeError => error
      Gen07.unknown(reason: "invalid_domain", detail: error.message,
                    left_id: left["id"], right_id: right["id"])
    end

    def bounded_domain(domain, input_type)
      return default_domain(input_type) if domain.nil?
      domain
    end

    def load_observations(path, source_sha:)
      data = parse_json_file(path, "invalid_observations")
      top = data.is_a?(Hash) ? data : {}
      rows = if data.is_a?(Hash)
               if data.key?("observations")
                 data["observations"]
               elsif data.key?("rows")
                 data["rows"]
               elsif data.key?("results")
                 data["results"]
               else
                 raise InputError.new("invalid_input", "invalid_observations", 2, "observations list missing")
               end
             elsif data.is_a?(Array)
               data
             else
               raise InputError.new("invalid_input", "invalid_observations", 2, "observations must be an object or array")
             end

      source_bindings = []
      top_source = top["source_sha256"] || top["spec_sha256"] || top["source_sha"] ||
                   (top["source"].is_a?(Hash) ? (top["source"]["sha256"] || top["source"]["source_sha256"]) : nil)
      source_bindings << top_source if top_source

      normalized = []
      if rows.is_a?(Hash)
        rows.each do |key, value|
          input = begin
            JSON.parse(key.to_s)
          rescue JSON::ParserError
            key.to_s
          end
          normalized << { input: input, observed: value }
        end
      elsif rows.is_a?(Array)
        raise InputError.new("invalid_input", "empty_input", 2, "observations are empty") if rows.empty?
        rows.each do |row|
          unless row.is_a?(Hash)
            raise InputError.new("invalid_input", "invalid_observations", 2, "observation row must be an object")
          end
          bind = row["source_sha256"] || row["spec_sha256"] || row["source_sha"]
          source_bindings << bind if bind
          input = if row.key?("input")
                    row["input"]
                  elsif row.key?("input_json")
                    JSON.parse(row["input_json"].to_s)
                  elsif row.key?("x")
                    row["x"]
                  else
                    raise InputError.new("invalid_input", "invalid_observations", 2, "observation input missing")
                  end
          observed = if row.key?("observed")
                       row["observed"]
                     elsif row.key?("output")
                       row["output"]
                     elsif row.key?("result")
                       row["result"]
                     elsif row.key?("value")
                       row["value"]
                     else
                       raise InputError.new("invalid_input", "invalid_observations", 2, "observation value missing")
                     end
          normalized << { input: input, observed: observed }
        end
      else
        raise InputError.new("invalid_input", "invalid_observations", 2, "observations must be an array or object")
      end

      if source_bindings.empty?
        raise InputError.new("invalid_input", "observations_source_binding_required", 2)
      end
      if source_bindings.any? { |binding| binding != source_sha }
        raise InputError.new("evidence_stale", "digest_mismatch", 1, "observations source binding mismatch")
      end
      if normalized.empty?
        raise InputError.new("invalid_input", "empty_input", 2, "observations are empty")
      end

      lambda do |raw_input|
        wanted = scalarize_input(raw_input)
        matches = normalized.select { |row| scalarize_input(row[:input]) == wanted }
        raise KeyError, "no recorded observation for #{raw_input.inspect}" if matches.empty?
        values = matches.map { |row| row[:observed] }.uniq
        raise KeyError, "conflicting recorded observations for #{raw_input.inspect}" if values.length > 1
        values.first
      end
    end

    def scalarize_input(input)
      case input
      when Array
        input.length == 1 ? input.first : input
      when Hash
        input.length == 1 ? input.values.first : input
      else
        input
      end
    end

    def write_proof_files(dir, result)
      names = result.fetch("candidates").map { |r| safe_name(r.fetch("id")).downcase }
      raise InputError.new("invalid_input", "colliding_filenames", 2) if names.uniq.size != names.size
      FileUtils.mkdir_p(dir)

      result["candidates"].each do |record|
        id = safe_name(record["id"])
        proof = record["proof"] || {}
        lean_path = File.expand_path(File.join(dir, "#{id}.lean"))
        File.binwrite(lean_path, proof.fetch("lean_source"))
        meta_path = File.expand_path(File.join(dir, "#{id}.proof.json"))
        metadata = {
          "schema_version" => SCHEMA_VERSION,
          "candidate_id" => record["id"],
          "status" => proof["status"],
          "reason" => proof["reason"],
          "source_path" => result.dig("source", "path"),
          "source_sha256" => result.dig("source", "sha256"),
          "payload_sha256" => record["payload_sha256"],
          "theorem" => proof["theorem"].to_s,
          "axioms" => proof["axioms"],
          "lean_sha256" => proof["lean_sha256"],
          "witness" => proof["witness"],
          "proof_reused" => record["proof"].to_s.include?("old_proof_status")
        }
        File.write(meta_path, JSON.pretty_generate(metadata) + "\n", encoding: "utf-8")
        record["proof_files"] = { "lean" => lean_path, "metadata" => meta_path }
      end
      report_path = File.expand_path(File.join(dir, "report.json"))
      File.write(report_path, JSON.pretty_generate(result) + "\n", encoding: "utf-8")
      result["report_file"] = report_path
    rescue SystemCallError => error
      raise InputError.new("invalid_input", "out_write_failed", 2, error.message)
    end

    def safe_name(id)
      name = id.to_s.gsub(/[^A-Za-z0-9_.-]/, "_")
      name.empty? ? "candidate" : name
    end

    def human_report(result)
      lines = []
      lines << "status: #{result['status']} (formal: #{result['formal_status']})"
      lines << "reason: #{result['reason']}" if result["reason"]
      if result["source"]
        lines << "source: #{result.dig('source', 'path')} sha256=#{result.dig('source', 'sha256')}"
      end
      if result["group"]
        lines << "group: #{result.dig('group', 'target')} #{result.dig('group', 'input_type')} -> " \
                 "#{result.dig('group', 'output_type')} expectations=#{result.dig('group', 'expectations')}"
      end
      if result["counts"]
        lines << "counts: total=#{result.dig('counts', 'total')} passed=#{result.dig('counts', 'passed')} " \
                 "failed=#{result.dig('counts', 'failed')} targets=#{result.dig('counts', 'total_targets')} " \
                 "excluded=#{result.dig('counts', 'excluded')}"
      end
      Array(result["candidates"]).each do |record|
        text = "candidate #{record['id']}: #{record['status']}"
        text += " reason=#{record['reason']}" if record["reason"]
        lines << text
        proof = record["proof"] || {}
        lines << "  theorem: #{proof['theorem']}" unless proof["theorem"].to_s.empty?
        lines << "  axioms: #{Array(proof['axioms']).join(', ')}" unless proof["axioms"].nil?
        lines << "  entailment=#{record.dig('formal', 'entailment', 'status')} " \
                 "strictness=#{record.dig('formal', 'strictness', 'status')} " \
                 "satisfiability=#{record.dig('formal', 'satisfiability', 'status')}"
        lines << "  rails_observed=#{record.dig('rails_observation', 'status')} " \
                 "implementation_equivalence=#{record.dig('implementation_equivalence', 'status')} " \
                 "business_validity=#{record.dig('business_validity', 'status')}"
      end
      if result["distinguish"]
        lines << "distinguish: #{result.dig('distinguish', 'status')} reason=#{result.dig('distinguish', 'reason')}"
      end
      if result["reproposal"]
        lines << "reproposal: old=#{result.dig('reproposal', 'old_candidate_id')} " \
                 "new=#{result.dig('reproposal', 'new_candidate_id')} " \
                 "old_proof_status=#{result.dig('reproposal', 'old_proof_status')} " \
                 "count=#{result.dig('reproposal', 'reproposal_count')}/#{result.dig('reproposal', 'reproposal_limit')}"
      end
      if result["unproved"]
        lines << "unproved: " + result["unproved"].map { |row| "#{row['dimension']}=#{row['status']}" }.join(", ")
      end
      lines.join("\n")
    end

    def error_result(error)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "status" => error.status,
        "formal_status" => "unverified",
        "reason" => error.reason,
        "detail" => error.message,
        "counts" => { "total" => 0, "passed" => 0, "failed" => 0, "total_targets" => 0, "excluded" => 0 },
        "candidates" => [],
        "exclusions" => [],
        "conflicts" => [],
        "unproved" => [
          {
            "dimension" => "business_validity",
            "status" => "underspecified",
            "reason" => "business_norm_without_independent_approval"
          }
        ]
      }
    end

    # Convenience Ruby API for callers that want to supply a replay callable.
    def prove_rspec(spec:, candidates:, replay: nil, domain: nil, json: false,
                    out_dir: nil, reproposal: nil, observations: nil, max_trials: 100)
      opts = {
        spec: spec, candidates: candidates, json: json, out: out_dir,
        reproposal: reproposal, observations: observations,
        max_trials: max_trials
      }
      result, code = execute(opts, replay: replay, domain: domain)
      result.merge("exit_code" => code)
    end
  end
end
