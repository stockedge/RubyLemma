# frozen_string_literal: true

require_relative "ml50_profile_replay"
require_relative "../lib/ml50/assurance"

module ML50
  module FeeProof
    module_function

    def term(node)
      kind = node.fetch("kind")
      keys = { "var" => %w[name], "lit" => %w[value], "bin" => %w[lhs op rhs],
               "ite" => %w[cond else then] }.fetch(kind)
      raise "unexpected fields in #{kind}" unless node.keys.sort == (keys + ["kind"]).sort

      case kind
      when "var"
        raise "unexpected variable" unless %w[unit qty].include?(node["name"])
        "(.var #{node['name'].dump})"
      when "lit"
        n = node.fetch("value")
        raise "expected nonnegative integer" unless n.is_a?(Integer) && n >= 0
        "(.lit (.int #{n}))"
      when "bin"
        op = node.fetch("op")
        raise "unknown fee operator" unless %w[and le lt mul add].include?(op)
        "(.bin .#{op} #{term(node['lhs'])} #{term(node['rhs'])})"
      when "ite"
        "(.ite #{term(node['cond'])} #{term(node['then'])} #{term(node['else'])})"
      end
    end

    SOURCES = %w[tools/ml50_conformance.rb lib/ml50/conformance.rb lib/ml50/native_batch.rb
                 lib/ml50/assurance.rb lib/ml50/guarded_roundtrip.rb lib/ml50/kotlin_runtime.rb adapters/ml50/kotlin/packages.sha256
                 lib/ml50/jvm_runtime.rb adapters/ml50/scala/packages.sha256 lib/ml50/adapters.rb
                 lib/ml50/adapter_sdk.rb lib/ml50/sdk/process_runner.rb lib/ml50/profile_probe.rb].freeze

    def validate_run!(run, inputs, lang)
      digest = Digest::SHA256.hexdigest(JSON.generate(inputs))
      unless run["status"] == "ok" && run["count"].eql?(inputs.length) && run["inputs_sha256"] == digest &&
             run["program_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
        raise "invalid #{lang} input or program evidence"
      end
      commands = run.fetch("commands")
      unless commands.is_a?(Array) && !commands.empty? && commands.all? do |cmd|
        cmd.fetch("exit_code").eql?(0) && cmd.fetch("timeout") == false && cmd.fetch("signal").nil? &&
          cmd.fetch("argv").is_a?(Array) && !cmd["argv"].empty? &&
          %w[stdout_sha256 stderr_sha256].all? { |key| cmd[key].to_s.match?(/\A[0-9a-f]{64}\z/) }
      end
        raise "unsuccessful #{lang} command"
      end
      raise "empty #{lang} output" if commands.last["stdout_sha256"] == Digest::SHA256.hexdigest("")
    end

    def validate_row!(row, lang, fixture, spec)
      boundary, trials = Conformance.corpus(fixture.fetch(:domains), 20261213, 100)
      unless row["status"] == "passed" && row["probe_status"] == "matched" &&
             row["versions"].is_a?(Array) && !row["versions"].empty? &&
             row["versions"].all? { |v| v.is_a?(String) && !v.strip.empty? } &&
             row["differential"].eql?({ "status" => "passed", "domain_rows" => boundary.size,
                                       "checked_rows" => boundary.size, "mismatches" => [], "reason" => nil }) &&
             row["pbt"].eql?({ "status" => "passed", "seed" => 20261213, "trials" => 100, "valid_passed" => 100 }) &&
             row["mutation"] == { "status" => "killed", "killed" => true } &&
             row["round_trip"] == { "status" => "passed", "supported" => true, "emitted" => spec[:expressions][1] }
        raise "incomplete #{lang} conformance"
      end
      runs = row.fetch("runs")
      witnesses = row.fetch("counterexamples")
      raise "incomplete #{lang} runs" unless runs.size == 5 && witnesses.keys.sort == %w[branch operator]
      corpus = boundary + trials
      validate_run!(runs.first, corpus, lang)
      %w[operator branch].each_with_index do |kind, i|
        witness = witnesses.fetch(kind)
        original = witness.fetch("original_input")
        input = witness.fetch("input")
        raise "invalid original input" unless corpus.any? { |env| env.eql?(original) }
        candidates = Conformance.smaller_inputs(original)
        raise "invalid reduced input" unless candidates.any? { |env| env.eql?(input) }
        validate_run!(runs[1 + 2*i], candidates, lang)
        validate_run!(runs[2 + 2*i], [input], lang)
        obs = witness.fetch("observation")
        digest = Conformance.witness_digest(lang, spec, kind, obs)
        unless witness["reproduced"] == true && obs.eql?(witness["shrunk_observation"]) &&
               obs["env"].eql?(input) && Conformance.witnessed?(obs, kind) &&
               witness["expected_sha256"] == digest && witness["witness_sha256"] == digest
          raise "invalid #{lang} #{kind} witness"
        end
      end
    end

    def contracts(report)
      unless report["issue"] == 91 && report["criteria"] == %w[#91.C1 #91.C2 #91.C3 #91.C4] &&
             report["registered_suite_passed"] == true && report["revision"].to_s.match?(/\A[0-9a-f]{40}\z/)
        raise "invalid conformance report"
      end
      SOURCES.each { |file| ProfileReplay.check_digest(file, report.fetch("sha256").fetch(file)) }
      rows = report.fetch("reports")
      profiles = Adapters::LANGUAGE_PROFILES
      raise "incomplete language set" unless rows.map { |r| r.fetch("language") }.sort == profiles.keys.sort
      rows.flat_map do |row|
        lang = row.fetch("language")
        id = profiles.fetch(lang)
        profile = ProfileReplay::NAMES.fetch(id)
        raise "profile mismatch" unless row["profile_id"] == id
        fixture = Assurance.default_fixture_for(lang)
        spec = Conformance.prepare(lang, fixture[:expr], fixture[:types], fixture[:mutant_expr])
        unless row["ir_sha256"] == spec[:packet].fetch("sha256") &&
               row["expressions"] == %w[original emitted operator branch].zip(spec[:expressions]).to_h
          raise "stale fee fixture for #{lang}"
        end
        validate_row!(row, lang, fixture, spec)
        %i[ir round_trip].flat_map do |key|
          expr = term(spec.fetch(key))
          prefix = "∀ (u q : Int), u.natAbs ≤ 32767 → q.natAbs ≤ 32767 → ∀ fuel : Nat, "
          args = "#{profile} (fuel + 4) (ConformanceFee.inputs u q) #{expr}"
          base = { "language" => lang, "profile" => id, "theorem" => "fee_#{id}_#{key}",
                   "ir_sha256" => Canonical.sha256(spec.fetch(key)),
                   "type" => "#{prefix}eval #{args} = .ok (.int (ConformanceFee.charge u q))" }
          next [base] unless %w[javascript typescript].include?(lang)

          [base, base.merge("theorem" => "signed_#{base.fetch('theorem')}", "signed_zero" => true,
                            "type" => "#{prefix}ConformanceFee.observe #{args} = ConformanceFee.signedCharge u q")]
        end
      end
    end

    def check_revision!(report)
      revision = report.fetch("revision")
      raise "invalid revision" unless /\A[0-9a-f]{40}\z/.match?(revision)
      SOURCES.each do |file|
        data, status = Open3.capture2("git", "show", "#{revision}:#{file}", chdir: ProfileReplay::ROOT, binmode: true)
        expected = File.binread(File.join(ProfileReplay::ROOT, file))
        unless status.success? && data.gsub("\r\n", "\n") == expected.gsub("\r\n", "\n")
          raise "source mismatch at recorded revision for #{file}"
        end
      end
    end

    # Build logs may contain temporary paths and timings. Compare every runtime
    # stream, the compiler arguments and exit status, and the actual program.
    COMMAND_FIELDS = %w[argv exit_code signal timeout stdout_sha256 stderr_sha256 timeout_ms timeout_factor].freeze

    def comparable_commands(commands)
      raise "empty native command log" unless commands.is_a?(Array) && !commands.empty?

      commands.each do |command|
        unless command.is_a?(Hash) && (command.keys - COMMAND_FIELDS).empty?
          raise "invalid native command fields"
        end
      end

      timeout_fields = commands.map { |command| command.key?("timeout_ms") || command.key?("timeout_factor") }
      unless timeout_fields.none? || timeout_fields.all?
        raise "inconsistent timeout metadata presence"
      end
      return commands unless timeout_fields.all?

      factor = commands.first["timeout_factor"]
      unless factor.is_a?(Integer) && factor.between?(2, 10) &&
             commands.all? { |command| command["timeout_factor"].eql?(factor) } &&
             commands.first["timeout_ms"].eql?(60_000 * factor)
        raise "invalid initial timeout policy"
      end
      previous = commands.first.fetch("timeout_ms")
      commands.drop(1).each do |command|
        remaining = command["timeout_ms"]
        unless remaining.is_a?(Integer) && remaining.positive? && remaining <= previous
          raise "invalid remaining timeout budget"
        end
        previous = remaining
      end
      commands.map { |command| command.except("timeout_ms") }
    end

    def comparable(row)
      row.merge("runs" => row.fetch("runs").map do |run|
        commands = comparable_commands(run.fetch("commands"))
        build = commands[0...-1].map { |cmd| cmd.except("stdout_sha256", "stderr_sha256") }
        run.merge("commands" => build + [commands.last])
      end)
    end

    def replay!(report)
      report.fetch("reports").map do |recorded|
        lang = recorded.fetch("language")
        probe = ProfileProbe.compare(Adapters.profile_for(lang))
        raise "profile replay failed for #{lang}" unless probe["status"] == "matched"
        actual = Conformance.verify_language(lang, **Assurance.default_fixture_for(lang))
        actual["probe_status"] = probe["status"]
        actual["versions"] = probe.fetch("commands").filter_map { |cmd| cmd["version"] }
        unless actual["status"] == "passed" && Canonical.json(comparable(actual)) == Canonical.json(comparable(recorded))
          raise "native replay differs for #{lang}"
        end
        [lang, Canonical.sha256(comparable(actual))]
      end.to_h
    end

    def verify(rows)
      ProfileReplay.verify(rows) do |row|
        lemma = row["signed_zero"] ? "signed_preserves" : "preserves"
        "ConformanceFee.#{lemma} #{ProfileReplay::NAMES.fetch(row.fetch('profile'))}"
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  input = File.binread(ARGV.fetch(0))
  report = JSON.parse(input)
  rows = ML50::FeeProof.contracts(report)
  ML50::FeeProof.check_revision!(report)
  replay = ML50::FeeProof.replay!(report)
  system("lake", "build", "ML50", out: $stderr, exception: true)
  digest = ML50::FeeProof.verify(rows)
  puts JSON.pretty_generate(
    "revision" => IO.popen(%w[git rev-parse HEAD], &:read).strip,
    "command" => "ruby tools/ml50_fee_proof.rb #{File.expand_path(ARGV.first).delete_prefix(Dir.pwd + '/')}",
    "inputs_sha256" => %w[formal/ML50/ConformanceFee.lean formal/ML50/Semantics.lean formal/ML50/Profiles.lean
                          formal/ML50/Syntax.lean tools/ml50_fee_proof.rb tools/ml50_profile_replay.rb
                          lib/ml50/assurance.rb lib/ml50/adapters.rb lib/ml50/conformance.rb lean-toolchain]
                       .to_h { |path| [path, Digest::SHA256.file(path).hexdigest] },
    "conformance_sha256" => Digest::SHA256.hexdigest(input), "lean_source_sha256" => digest,
    "native_replay_sha256" => replay, "conformance_revision" => report.fetch("revision"),
    "scope" => "Integer IR before and after emission, absolute inputs <= 32767, fuel >= 4.",
    "signed_zero" => "ECMAScript fee result for integer inputs, excluding negative-zero inputs.",
    "outside_proof" => ["Parser and emitter implementations", "Native execution", "General IEEE 754 arithmetic"],
    "contracts" => rows
  )
end
