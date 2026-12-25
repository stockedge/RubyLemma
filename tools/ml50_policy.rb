# frozen_string_literal: true

require_relative "../lib/ml50/adapters"
require_relative "../lib/ml50/sdk/process_runner"
require_relative "../lib/ml50/fee_roundtrip"
require_relative "../lib/ml50/decision_roundtrip"
require_relative "../lib/ml50/profile_probe"
require "digest"

module ML50
  class PolicyCheck
    ROOT = File.expand_path("..", __dir__)
    FIXTURES = "test/fixtures/ml50/policy"
    INPUTS = (-1..3).to_a.product((-1..1001).to_a).freeze
    BOUNDARIES = [
      [0,100,0,0,0,0], [1,0,0,0,0,0], [2,1001,0,0,0,0], [1,1,1,5,1,6],
      [1,499,1,54,1,553], [1,500,1,53,1,553], [1,501,1,53,0,0], [2,1000,1,103,1,1103]
    ].freeze
    EXT = { "ruby" => "rb", "python" => "py", "go" => "go", "typescript" => "ts" }.freeze
    AXIOMS = %w[propext Classical.choice Quot.sound].freeze

    def decode(lines)
      raise "wrong row count" unless lines.size == INPUTS.size
      lines.each_with_index.map do |line, i|
        row = JSON.parse(line)
        unless row.is_a?(Array) && row.size == 6 && row.all?(Integer) && row.first(2) == INPUTS[i]
          raise "invalid or reordered output at #{i}"
        end
        row
      end
    end

    def compare(expected, actual, mutant:)
      differences = expected.zip(actual).reject { |a,b| a == b }
      required = mutant ? [[[1,500,1,53,1,553], [1,500,1,53,0,0]]] : []
      raise "unexpected differences: #{differences.first.inspect}" unless differences == required
      differences
    end

    def command(*argv, cwd: ROOT, version: nil, rejection: nil)
      result = @runner.run(argv, timeout_ms: 120_000, cwd: cwd,
        extra_env: { "GOTOOLCHAIN" => "local", "GOPROXY" => "off", "GOENV" => "off" })
      unless result.spawned? && result.exit_code == (rejection ? rejection.first : 0) && !result.timed_out? &&
             !result.stdout_truncated && !result.stderr_truncated
        raise "#{argv.first}: #{result.spawn_error} #{result.stderr[0,300]} #{result.stdout[0,300]}"
      end
      display = argv.map { |s| s.match?(%r{\A(?:[A-Za-z]:)?[/\\]}) ? File.basename(s) : s }
      log = { command: display, exit: result.exit_code, stdout_sha256: Digest::SHA256.hexdigest(result.stdout),
              stderr_sha256: Digest::SHA256.hexdigest(result.stderr) }
      if rejection
        diagnostic = (result.stdout + result.stderr).lines.grep(rejection.last)
        raise "wrong rejection for #{argv.first}" unless diagnostic.size == 1
        log[:diagnostic] = diagnostic.first.strip
      end
      if version
        log[:version] = result.stdout.lines.first.to_s.strip
        raise "wrong toolchain #{log[:version]}" unless version.match?(log[:version])
      end
      @commands << log
      result.stdout
    end

    def language_differences(tmp)
      probes = {
        "ruby_4" => ["bool.rb", "puts(true + 1)", [Adapters::RUBY_BIN], [1, /NoMethodError.*|undefined method .* for true/]],
        "python_3_12" => ["bool.py", "print(True + 1)", [Adapters::PYTHON_BIN, "-I"], nil],
        "go_1_22" => ["bool.go", "package main\nfunc main(){ _ = true + 1 }",
                      [Adapters::GO_BIN, "run"], [1, /invalid operation: true \+ 1 .*mismatched types/]],
        "typescript_5" => ["bool.ts", "const result = true + 1;",
          [*typescript_compiler, "--strict", "--noEmit"], [2, /TS2365: Operator '\+' cannot be applied to types 'boolean' and 'number'/]]
      }
      probes.map do |profile, (file, text, argv, rejection)|
        dir = Dir.mktmpdir("type", tmp)
        File.binwrite(File.join(dir, file), text + "\n")
        out = command(*argv, file, cwd: dir, rejection: rejection)
        raise "unexpected Python bool arithmetic" unless rejection || out.strip == "2"
        comparison = ProfileProbe.compare(profile)
        raise "#{profile} failed primitive checks: #{comparison['reason']}" unless comparison["status"] == "matched"
        comparison.merge("bool_plus_one" => { source: text, command: @commands.size - 1,
          observation: rejection ? @commands.last.fetch(:diagnostic) : out.strip })
      end
    end

    def typescript_compiler
      ENV["ML50_TSC_JS"] ? [Adapters::NODE_BIN, ENV.fetch("ML50_TSC_JS")] : ["tsc"]
    end

    def oracle
      command("lake", "env", "lean", "--version", version: /\ALean \(version 4\.36\.0/)
      command("lake", "build", "ML50.Policy")
      lines = command("lake", "env", "lean", "--run", "tools/ml50_policy_oracle.lean").lines
      @proofs = audit_proofs(lines, %w[ML50.Policy.correct ML50.Policy.payment_bound ML50.Policy.boundary])
      rows = decode(lines)
      raise "boundary disagreement" unless (BOUNDARIES - rows).empty?
      rows
    end

    def audit_proofs(lines, names)
      names.map do |name|
        line = lines.shift.to_s.strip
        prefix = "'#{name}' "
        suffix = line.delete_prefix(prefix)
        unless line.start_with?(prefix) && (suffix == "does not depend on any axioms" ||
          (suffix.match?(/\Adepends on axioms: \[[\w., ]+\]\z/) &&
           (suffix[/\[(.*)\]/, 1].split(", ") - AXIOMS).empty?))
          raise "unverified proof: #{line}"
        end
        line
      end
    end

    def decisions(tmp, expected)
      targets = EXT.keys.map { |lang| DecisionRoundtrip.new(ROOT, lang) }
      proof = "import ML50.Policy\nopen ML50.Policy\n" +
              targets.map { |target| target.theorems + target.counterexample }.join("\n")
      path = File.join(tmp, "Decisions.lean")
      File.binwrite(path, proof)
      lines = command("lake", "env", "lean", path).lines
      names = EXT.keys.product(DecisionRoundtrip::FIELDS + ["counterexample"]).map { |pair| pair.join("_") }
      audits = audit_proofs(lines, names)
      raise "unexpected Lean diagnostics" unless lines.empty?
      traces = targets.map do |target|
        target.verify_model!(expected)
        lang = target.language
        runs = { source: target.source, emitted: target.emitted }.transform_values do |expressions|
          dir = Dir.mktmpdir("decisions", tmp)
          file = "policy.#{EXT.fetch(lang)}"
          program = target.program(expressions)
          File.binwrite(File.join(dir, file), program)
          start = @commands.size
          values = decode(execute(lang, file, dir).lines)
          compare(expected, values, mutant: false)
          { sha256: Digest::SHA256.hexdigest(program), rows: values.size, commands: (start...@commands.size).to_a }
        end
        { language: lang, ir: target.packets.map { |p| p.fetch("sha256") },
          mutant_ir: target.boundary_mutant.fetch("sha256"), runs: runs }
      end
      { projection: "integer and proposition interpretation of parsed expressions",
        lean_sha256: Digest::SHA256.hexdigest(proof), axioms: audits, traces: traces }
    end

    def execute(lang, file, dir)
      case lang
      when "ruby"
        command(Adapters::RUBY_BIN, "--version", version: /\Aruby 4\./)
        command(Adapters::RUBY_BIN, file, cwd: dir)
      when "python"
        command(Adapters::PYTHON_BIN, "--version", version: /\APython 3\.12\./)
        command(Adapters::PYTHON_BIN, "-I", file, cwd: dir)
      when "go"
        command(Adapters::GO_BIN, "version", version: /\Ago version go1\.22\./)
        command(Adapters::GO_BIN, "run", file, cwd: dir)
      when "typescript"
        node = Adapters::NODE_BIN
        tsc = typescript_compiler
        command(node, "--version", version: /\Av24\./)
        command(*tsc, "--version", version: /\AVersion 5\.9\.3\z/)
        command(*tsc, "--strict", "--target", "ES2022", "--noEmitOnError", file, cwd: dir)
        command(node, "policy.js", cwd: dir)
      end
    end

    def run
      Dir.mktmpdir("policy95") do |tmp|
        @runner = SDK::ProcessRunner.new(stdout_path: File.join(tmp,"out"), stderr_path: File.join(tmp,"err"))
        @commands = []
        commit = command("git", "rev-parse", "HEAD").strip
        expected = oracle
        decision_checks = decisions(tmp, expected)
        runs = EXT.flat_map do |lang, ext|
          file = "policy.#{ext}"
          original = File.binread(File.join(ROOT, FIXTURES, file))
          raise "ambiguous mutation" unless original.scan("amount <= 500").size == 1
          [false,true].map do |mutant|
            dir = Dir.mktmpdir(lang, tmp)
            source = mutant ? original.sub("amount <= 500", "amount < 500") : original
            File.binwrite(File.join(dir,file),source)
            start = @commands.size
            rows = decode(execute(lang, file, dir).lines)
            differences = compare(expected, rows, mutant: mutant)
            { language: lang, mutant: mutant, source_sha256: Digest::SHA256.hexdigest(source),
              commands: (start...@commands.size).to_a, differences: differences, rows: rows.size }
          end
        end
        sdk = FeeRoundtrip.new(ROOT)
        replays = EXT.map do |lang, ext|
          sdk.run(lang, ext, tmp, expected) { |file, dir| execute(lang, file, dir) }
        end
        differences = language_differences(tmp)
        files = %w[formal/ML50/Policy.lean tools/ml50_policy_oracle.lean tools/ml50_policy.rb lean-toolchain lib/ml50/profile_probe.rb
                   lib/ml50/fee_roundtrip.rb lib/ml50/decision_roundtrip.rb lib/ml50/adapters.rb lib/ml50/adapter_sdk.rb] +
                Dir.chdir(ROOT) { Dir["lib/ml50/sdk/*.rb", "adapters/ml50/*/adapter.*", "test/fixtures/ml50/decisions/*.expr"].sort }
        { commit: commit, criteria: %w[95.C1 95.C2 95.C3 95.C4], scope: "native differential, expression SDK and LIR fee arithmetic",
          decisions: decision_checks,
          language_differences: differences,
          sdk_contract: FeeRoundtrip::CONTRACT, fee_roundtrips: replays,
          domain: "roles -1..3 x amounts -1..1001, exhaustive",
          inputs_sha256: Digest::SHA256.hexdigest(JSON.generate(INPUTS)),
          files: files.to_h { |f| [f, Digest::SHA256.file(File.join(ROOT,f)).hexdigest] },
          proofs: @proofs, commands: @commands, runs: runs,
          trusted: %w[Lean.kernel Lean.runtime Ruby.harness native.toolchains],
          unproved: %w[source_to_IR IR_to_Lean_translation full_policy_LIR_translation parameter_binding native_runtime_semantics release_authenticity] }
      end
    end
  end
end

puts JSON.pretty_generate(ML50::PolicyCheck.new.run) if $PROGRAM_NAME == __FILE__
