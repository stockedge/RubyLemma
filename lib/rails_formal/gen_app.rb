# frozen_string_literal: true

require_relative "gen08"
require_relative "gen01_inventory"
require_relative "gen01_syntax"
require_relative "gen01_matchers"
require_relative "gen_tuple"
require_relative "gen_runtime"
require_relative "gen_extended"

module RailsFormal
  # Inventory is independent of extraction. Every file and every rejected site
  # stays visible even when another group in the same file has a valid proof.
  module GenApp
    module_function

    def run(argv, out: $stdout)
      options = {}
      parser = OptionParser.new do |p|
        p.banner = "prove-rspec --app DIRECTORY [--runtime [--semantics [--also FILE]]] [--candidates MAP.json | --provider NAME] [--out DIR] [--json]"
        p.on("--semantics", "With --runtime, prove the normalized integer implementation and joint contract") { options[:semantics] = true }
        p.on("--runtime", "Execute trusted RSpec in the test environment") { options[:runtime] = true }
        p.on("--app PATH", "Rails root, spec directory or a single spec") { |v| options[:root] = v }
        p.on("--candidates FILE", "Object mapping class.method or group digest to a typed proposal") { |v| options[:file] = v }
        p.on("--provider NAME", %w[openai gemini opencode], "Public primitive examples only (external inference)") { |v| options[:provider] = v }
        p.on("--also FILE", "Additional candidate map sharing the same implementations") { |v| (options[:also] ||= []) << v }
        p.on("--out DIR") { |v| options[:dir] = v }
        p.on("--json") { options[:json] = true }
        p.on("-h", "--help") { out.puts p; return 0 }
      end
      rest = parser.parse(argv.dup)
      raise ArgumentError, "unexpected options" unless rest.empty? && !(options[:file] && options[:provider])
      root = File.expand_path(options.fetch(:root))
      raise ArgumentError, "missing app" unless File.exist?(root)
      proposals = options[:file] ? JSON.parse(File.binread(options[:file])) : {}
      raise ArgumentError, "expected candidate map" unless proposals.is_a?(Hash)
      raise ArgumentError, "--semantics requires --runtime" if options[:semantics] && !options[:runtime]
      raise ArgumentError, "--also requires --semantics" if options[:also] && !options[:semantics]
      extra = Array(options[:also]).map { |path| JSON.parse(File.binread(path)) }
      report = analyze(root, proposals, options[:provider], runtime: options[:runtime], semantics: options[:semantics], additional: extra)
      save(report, options[:dir]) if options[:dir]
      out.puts(options[:json] ? JSON.pretty_generate(report) : summary(report))
      report["status"] == "proved" ? 0 : 1
    rescue OptionParser::ParseError, JSON::ParserError, ArgumentError, KeyError, SystemCallError => e
      out.puts JSON.generate("status" => "invalid_input", "reason" => e.message)
      2
    end

    def analyze(root, proposals, provider, runtime: false, semantics: false, additional: [])
      raise ArgumentError, "additional candidates require semantics" if additional.any? && !semantics
      raise ArgumentError, "semantics requires runtime" if semantics && !runtime
      inventory = Gen01Inventory.scan(root)
      issues = Array(inventory["diagnostics"]).dup
      rows = []
      files = inventory.fetch("files")
      if runtime
        rows, problems, counts = GenRuntime.collect(root, inventory, semantics: semantics)
        report = summarize_groups(files, rows, problems, inventory, proposals, provider)
        if semantics
          require_relative "gen_joint"
          GenJoint.check(report, additional)
        end
        return report.merge("scope" => "runtime_observations_only", "source_coverage" => "observed_only",
                            "runtime" => counts, "runtime_binding_proof" => "unknown")
      end
      files.each do |file|
        path = file.fetch("path")
        Array(file["diagnostics"]).each { |d| issues << d.merge("path" => path) }
        Array(file["dynamic_generation"]).each do |d|
          issues << { "path" => path, "line" => d["line"], "reason" => "dynamic example generation" }
        end
        Array(file["hooks"]).each do |hook|
          issues << { "path" => path, "line" => hook["line"], "reason" => "hook effects not modeled" }
        end
        next unless file["source_sha256"]
        absolute = File.file?(root) ? root : File.expand_path(path, root)
        source = File.binread(absolute).force_encoding("UTF-8")
        sha = Digest::SHA256.hexdigest(source)
        raise ArgumentError, "source changed after scan" unless sha == file.fetch("source_sha256")
        raise ArgumentError, "unsupported encoding" unless source.valid_encoding?
        syntax = Gen01Syntax.normalize(source)
        matchers = Gen01Matchers.normalize(syntax.fetch("source"))
        e = Gen01.extract(source: matchers.fetch("source"), path: path, &GenExtended.method(:decode))
        changes = syntax.fetch("changes") + matchers.fetch("changes")
        file["rewrites"] = changes
        file["unhandled_matchers"] = Gen01Matchers.classify(matchers.fetch("source"))
        exclusions = syntax.fetch("exclusions") + matchers.fetch("exclusions") + e.fetch("exclusions")
        extended = e["expectations"].select { |r| r["extended"] }
        extended.each do |row|
          line = row["line"]
          next unless file["expectations"].count { |a| a["line"] == line } == 1
          lines = row.fetch("message_lines", [line])
          exclusions.reject! do |x|
            lines.include?(x["line"]) && !x["id"] &&
              (x["reason"].to_s.include?("unsupported matcher") || x["reason"].to_s.start_with?("unsupported expect shape", "mocks:"))
          end
          next unless row["message_lines"] && changes.empty?
          issues.reject! { |x| x["path"] == path && x["kind"] == "mock_or_stub" && lines.include?(x["line"]) }
        end
        if file.fetch("expectations").any? { |a| %w[be be_between be_positive be_negative be_zero].include?(a["matcher"]) }
          require_relative "gen_relations"
          constraints = GenRelations.extract(source: matchers.fetch("source"), path: path)
          sites = file.fetch("expectations").group_by { |a| a["line"] }
          constraints.fetch("expectations").each do |row|
            line = row.fetch("line")
            original = syntax.fetch("line_map").fetch(line - 1)
            next unless sites.fetch(original, []).one?
            rejected = e["exclusions"].select { |x| x["line"] == line && x["reason"].start_with?("unsupported matcher") }
            next unless rejected.one?
            e["expectations"] << row.compact.merge("id" => rejected.first.fetch("id"), "interpretation" => "integer_constraint")
            exclusions.reject! { |x| x["line"] == line && x["reason"].start_with?("unsupported matcher") }
          end
        end
        if file.fetch("expectations").any? { |a| %w[change raise_error raise_exception].include?(a["matcher"]) }
          require_relative "gen_transition"
          extra = GenTransition.extract(source: source, path: path).fetch("expectations")
          # Only reconcile independently identified sites. Ambiguity stays visible.
          by_line = file.fetch("expectations").group_by { |a| a["line"] }
          extra.each do |row|
            line = row.fetch("line")
            sites = by_line.fetch(line, [])
            next unless sites.one? && %w[change raise_error raise_exception].include?(sites.first["matcher"])
            next unless syntax.fetch("line_map")[line - 1] == line
            site = sites.first
            e["expectations"].reject! { |a| a["extended"] && a["line"] == line }
            e.fetch("expectations") << row.merge("id" => site.fetch("id"), "example_id" => site.fetch("example_id"),
              "interpretation" => "observable_projection")
            exclusions.reject! do |x|
              x["line"] == line && (x["reason"] == "unsupported expect shape; not normalized" ||
                x["reason"] == "expect shape or target block is outside the W1 function-call domain" ||
                x["reason"].to_s.include?("unsupported matcher `#{site['matcher']}`"))
            end
          end
        end
        exclusions.each { |x| issues << x.merge("path" => path) }
        line_map = syntax.fetch("line_map")
        seen = e["expectations"].filter_map { |r| r["example_id"] }.uniq
        covered = seen.map { |id| line_map[id[/:L(\d+):ex/, 1].to_i - 1] }.tally
        file["examples"].each do |example|
          line = example.fetch("line")
          if covered.fetch(line, 0).positive?
            covered[line] -= 1
            next
          end
          issues << { "path" => path, "line" => line, "reason" => "uncovered example",
                      "example_id" => example["id"] }
        end
        if e["expectations"].empty? && exclusions.empty?
          issues << { "path" => path, "reason" => "no_supported_assertions" }
        end
        e.fetch("expectations").each do |row|
          rows << row.merge("original_line" => line_map.fetch(row.fetch("line") - 1),
                            "source_sha256" => sha, "normalized_sha256" => e.fetch("source_sha256"),
                            "normalized" => !changes.empty?)
        end
      rescue ArgumentError, KeyError, SystemCallError, EncodingError => error
        issues << { "path" => path, "reason" => error.message }
      end
      summarize_groups(files, rows, issues.uniq, inventory, proposals, provider)
    end

    def summarize_groups(files, rows, issues, inventory, proposals, provider)
      groups = rows.group_by do |r|
        [r["target"], r["input"].map { |x| Gen02.type_name(x) }, GenConstraint.output_type(r),
         r.slice("precondition", "pre_state", "evaluation_time")]
      end
      reports = groups.map do |key, members|
        target, inputs, output = key
        ids = members.map { |r| r.fetch("id") }.sort
        id = Digest::SHA256.hexdigest(JSON.generate([key, ids]))
        # Legacy artifacts are usable only when they name the same evidence.
        legacy = proposals[Digest::SHA256.hexdigest(JSON.generate(key))]
        legacy = nil unless legacy.is_a?(Hash) && legacy["evidence_ids"].is_a?(Array) &&
                            legacy["evidence_ids"].all?(String) && legacy["evidence_ids"].sort == ids
        meta = { "id" => id, "target" => target, "inputs" => inputs, "output" => output,
                 "source_ids" => members.map { |r| r["id"] }, "expectations" => members }
        rule = proposals[id] || proposals[target] || legacy
        meta["candidate_origin"] = provider || (rule ? "recorded" : "none")
        evidence = members.map { |row| row.except("implementation") }
        proof = infer_with_checks(provider) { prove(evidence, rule, provider) }
        meta.merge(proof)
      rescue Gen08::InputError => error
        meta.merge("status" => error.status, "reason" => error.reason)
      rescue ArgumentError, KeyError, TypeError => error
        meta.merge("status" => "unsupported", "reason" => error.message)
      end
      reports.each do |g|
        next if g["status"] == "proved"
        issues << {"target"=>g["target"], "reason"=>g["reason"] || g["status"], "group"=>g["id"]}
      end
      issues << { "reason" => "no_spec_files" } if files.empty?
      verified = reports.select { |r| r["status"] == "proved" }
      status = if verified.empty?
                 "unverified"
               elsif verified.size == reports.size && issues.empty?
                 "proved"
               else
                 "partial"
               end
      { "status" => status, "scope" => "formalized_expectations_only",
        "source_coverage" => files.any? { |f| Array(f["rewrites"]).any? } ? "conditional_on_rewrites" : "static",
        "normalization_proof" => "unknown", "implementation_equivalence" => "unknown",
        "business_validity" => "unknown", "inventory" => inventory, "groups" => reports,
        "issues" => issues, "counts" => { "files" => files.length, "assertions" => rows.length,
        "proved_assertions" => verified.sum { |g| g["source_ids"].length }, "issues" => issues.size } }
    end

    def infer_with_checks(provider)
      return yield unless provider == "opencode"

      attempts = []
      result = nil
      3.times do
        result = begin
          yield
        rescue Gen08::InputError => error
          raise unless error.reason == "invalid_provider_candidate"
          {"status" => error.status, "reason" => error.reason}
        end
        attempts << result.slice("status", "reason", "candidate")
        break unless %w[invalid_provider_candidate invalid_ast type_mismatch expectation_value_mismatch expectation_mismatch].include?(result["reason"])
      end
      result.merge("attempts" => attempts)
    end

    def prove(rows, proposal, provider)
      arity = rows.first["input"].length
      return { "status" => "unsupported", "reason" => "zero_arity" } if arity.zero?
      if arity > 1 || rows.any? { |row| row.key?("relation") }
        proposal ||= tuple_candidate(rows, provider) if provider
        return { "status" => "unknown", "reason" => arity == 1 ? "candidate_required" : "tuple_candidate_required" } unless proposal
        raise ArgumentError, "unexpected candidate fields" unless proposal.is_a?(Hash) &&
          (proposal.keys - Gen03::CANDIDATE_KEYS).empty?
        expected = { "target" => rows.first["target"], "input_type" => (rows.first["input"].length == 1 ? Gen02.type_name(rows.first["input"].first) : "Tuple"),
                     "output_type" => GenConstraint.output_type(rows.first) }
        expected.each do |key, value|
          raise ArgumentError, "tuple #{key} mismatch" unless proposal.fetch(key, value) == value
        end
        ids = rows.map { |r| r["id"] }
        raise ArgumentError, "tuple evidence mismatch" unless Array(proposal.fetch("evidence_ids", ids)).sort == ids.sort
        result = GenTuple.prove(rows, proposal)
        return result.merge("candidate" => proposal, "lean_sha256" => Digest::SHA256.hexdigest(result["lean_source"].to_s))
      end
      evidence = { "expectations" => rows, "exclusions" => [] }
      grouped = Gen02.group(evidence)
      unless grouped["conflicts"].empty?
        return { "status" => "refuted", "reason" => "contradiction", "conflicts" => grouped["conflicts"] }
      end
      group = grouped.fetch("groups").fetch(0)
      proposal ||= Gen08.live_candidate(group, provider, nil) if provider
      return { "status" => "unknown", "reason" => "candidate_required" } unless proposal
      entry = Gen08.complete_candidate(proposal, group, source_sha: nil, path: "candidate.json",
                                      index: 0, single: true, require_id: false)
      Gen06.prove(group, entry[:candidate], evidence: evidence).merge("candidate" => entry[:candidate])
    end

    def tuple_candidate(rows, provider)
      first = rows.first
      request = {
        "kind" => Gen03::REQUEST_KIND, "target" => first.fetch("target"),
        "input_type" => (rows.first["input"].length == 1 ? Gen02.type_name(rows.first["input"].first) : "Tuple"), "output_type" => GenConstraint.output_type(first),
        "variables" => first.fetch("input").each_with_index.to_h { |v, i| [first["input"].length == 1 ? "x" : "x#{i}", Gen02.type_name(v)] },
        "expectations" => rows, "allowed_evidence_ids" => rows.map { |r| r.fetch("id") }
      }
      if provider == "opencode"
        require_relative "gen_opencode"
        return GenOpencode.new.propose(request)
      end
      adapter = provider == "openai" ? Gen03::OpenAIAdapter : Gen03::GeminiAdapter
      adapter.new.propose(request)
    rescue StandardError => error
      raise Gen08::InputError.new("blocked", "provider_unavailable", 1, error.class.name)
    end

    def save(report, dir)
      FileUtils.mkdir_p(dir)
      report["groups"].each do |g|
        next unless g["status"] == "proved"
        File.binwrite(File.join(dir, "#{g.fetch('id')}.lean"), g.fetch("lean_source"))
      end
      if report.dig("joint", "status") == "proved"
        File.binwrite(File.join(dir, "joint.lean"), report.fetch("joint").fetch("lean_source"))
      end
      candidates = report.fetch("groups").filter_map do |g|
        next unless g["candidate"]
        [g.fetch("id"), g.fetch("candidate").slice(*Gen03::CANDIDATE_KEYS)]
      end.to_h
      File.binwrite(File.join(dir, "candidates.json"), JSON.pretty_generate(candidates))
      File.binwrite(File.join(dir, "report.json"), JSON.pretty_generate(report))
    end

    def summary(report)
      lines = ["#{report['status']} (#{report.fetch("scope")}) #{report['counts']}"]
      report["groups"].each { |g| lines << "#{g['target']} #{g['status']} #{g['reason']}" }
      report["issues"].each { |i| lines << "#{i['path']}:#{i['line']} #{i['reason']}" }
      lines << "joint #{report.dig('joint','status')} #{report.dig('joint','reason')}" if report["joint"]
      lines.join("\n")
    end
  end
end
