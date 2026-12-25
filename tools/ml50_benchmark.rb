# frozen_string_literal: true

require_relative "ml50_policy"
require_relative "../lib/ml50/benchmark"
require_relative "../lib/ml50/lean_audit"

module ML50
  class BenchmarkReplay < PolicyCheck
    B = Benchmark

    def timed(name)
      start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      yield
    ensure
      @times[name] = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - start) * 1000).round(2)
    end

    def program(lang, rows, expressions)
      values = expressions.map { |expr| "(#{expr})" }.join(", ")
      data = JSON.generate(rows)
      case lang
      when "ruby"
        "require 'json'\n#{data}.each { |role, amount| puts JSON.generate([role,amount,#{values}]) }"
      when "python"
        "import json\nfor role,amount in #{data}:\n    print(json.dumps([role,amount,#{values}]))"
      when "typescript"
        "for (const [role,amount] of #{data}) console.log(JSON.stringify([role,amount,#{values}]));"
      when "go"
        <<~GO
          package main
          import ("encoding/json"; "os")
          func main() {
            enc := json.NewEncoder(os.Stdout)
            for _, p := range [][2]int64#{data.tr("[]","{}")} {
              role, amount := p[0], p[1]
              if err := enc.Encode([]int64{role,amount,#{values}}); err != nil { panic(err) }
            }
          }
        GO
      end
    end

    def proof(target, variants)
      code = File.read(File.join(ROOT, B::FIX, "Reference.lean"), encoding: "UTF-8")
      code += "\n" + target.theorems(maximum: 750).lines.reject { |l| l.start_with?("#print") }.join
      names = B::FIELDS.map { |f| "#{target.language}_#{f}" }
      variants.each do |mutant|
        field = B::FIELDS.fetch(mutant[:field])
        name = "#{target.language}_#{mutant[:id]}"
        names << name
        role, amount = mutant[:witness]
        spec = "(decideRequest role amount).#{field}"
        spec = "(if #{spec} then (1 : Int) else 0)" if %w[authorized approved].include?(field)
        code += <<~LEAN
          theorem #{name} :
              let role : Int := #{role}
              let amount : Int := #{amount}
              #{target.lean_term(mutant[:packet].fetch("ir"))} ≠ #{spec} := by decide
        LEAN
      end
      %w[#print #check].each do |cmd|
        names.each { |name| code << "\n#{cmd}#{cmd == '#print' ? ' axioms' : ''} #{name}" }
      end
      code << "\nend Evaluation\n"
      path = File.join(@dir, "Proof.lean")
      File.binwrite(path, code)
      lines = command("lake", "env", "lean", path).lines(chomp: true)
      axioms, statements = LeanAudit.consume(lines, names, namespace: "Evaluation")
      raise "unexpected Lean output" unless lines.empty?
      @artifacts["proof"] = { sha256: Digest::SHA256.hexdigest(code), axioms: axioms, statements: statements }
      variants.to_h { |v| [v[:id], v[:witness]] }
    end

    def stage(target, variants, name, rows)
      lang = target.language
      file = "policy.#{EXT.fetch(lang)}"
      code = program(lang, rows, target.source + variants.map { |v| v[:source] })
      File.binwrite(File.join(@dir, file), code)
      @artifacts[name] = { sha256: Digest::SHA256.hexdigest(code), rows: rows.size,
                           inputs_sha256: Digest::SHA256.hexdigest(JSON.generate(rows)) }
      actual = execute(lang, file, @dir).lines.map { |line| JSON.parse(line) }
      raise "incomplete native corpus" unless actual.size == rows.size
      alarms = {}
      graph = { states: 0, edges: 0 }
      packets = target.packets + variants.map { |v| v[:packet] }
      rows.each_with_index do |input, i|
        result = actual[i]
        raise "input drift" unless result.take(2).eql?(input)
        values = result.drop(2)
        if name == "model"
          model = B.model_trace(packets, input)
          raise "model/native divergence #{lang} #{input}" unless values.eql?(model)
          hits = B.model_alarms(model, variants, input, graph)
        else
          expected = name == "holdout" ? B::HOLDOUT.fetch(i).drop(2) : B.expected(*input)
          hits = B.compare(values, expected, variants, input)
        end
        hits.each { |id, witness| alarms[id] ||= witness }
      end
      @artifacts[name][:graph] = graph if name == "model"
      alarms
    end

    def measure(lang, dir)
      @dir = dir
      @times = {}
      @artifacts = {}
      outcomes = {}
      target = DecisionRoundtrip.new(ROOT, lang, fixtures: B::FIX)
      variants = B.variants(target)
      inputs = B.domains
      errors = {}
      B::STAGES.each do |name|
        outcomes[name] = timed(name) do
          name == "proof" ? proof(target, variants) : stage(target, variants, name, inputs.fetch(name))
        end
      rescue StandardError => e
        errors[name] = e.message.gsub(dir, "$TMP").byteslice(0, 500)
      end
      unless errors.empty?
        return { status: "unknown", unknown: 16, errors: errors, completed: outcomes,
                 elapsed_ms: @times, artifacts: @artifacts }
      end
      summary = B.summarize(outcomes, variants.map { |v| v[:id] })
      { status: "measured", stages: summary, elapsed_ms: @times, artifacts: @artifacts }
    rescue StandardError => e
      { status: "unknown", unknown: 16, completed: outcomes.keys, elapsed_ms: @times,
        reason: e.message.gsub(dir, "$TMP").byteslice(0, 500) }
    end

    def run
      Dir.mktmpdir("benchmark108") do |dir|
        @runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
        @commands = []
        commit = command("git", "rev-parse", "HEAD").strip
        command("lake", "env", "lean", "--version", version: /Lean/)
        command("lake", "build", "ML50.Policy")
        results = B::PLAN.fetch("languages").to_h do |lang|
          work = File.join(dir, lang)
          Dir.mkdir(work)
          [lang, measure(lang, work)]
        end
        files = Dir.glob("#{B::FIX}/*", base: ROOT) + %w[tools/ml50_benchmark.rb tools/ml50_policy.rb
          lib/ml50/benchmark.rb lib/ml50/decision_roundtrip.rb lib/ml50/lean_audit.rb lib/ml50/adapters.rb
          lib/ml50/adapter_sdk.rb lib/ml50/sdk/process_runner.rb formal/ML50/Policy.lean lean-toolchain
          test/ml50_benchmark_test.rb .github/workflows/ml50-profiles.yml]
        totals = B::STAGES.to_h do |name|
          measured = results.values.select { |item| item[:status] == "measured" }
          rows = measured.map { |item| item[:stages].fetch(name) }
          [name, { mutant_denominator: 48, control_denominator: 16, unknown: (4 - measured.size) * 16,
                   detected: rows.sum { |row| row[:detected] },
                   incremental: rows.sum { |row| row[:additional_over_discovery] },
                   false_positives: rows.sum { |row| row[:false_positives] },
                   elapsed_ms: results.values.sum { |item| item[:elapsed_ms].fetch(name, 0) }.round(2) }]
        end
        { commit: commit, criteria: %w[108.C1 108.C2 108.C3 108.C4], seed: B::PLAN["seed"], commands: @commands,
          totals: totals, languages: results, files: files.to_h { |f| [f, Digest::SHA256.file(File.join(ROOT, f)).hexdigest] },
          trusted: %w[Lean.kernel Ruby adapter_parsers native_runtimes], excluded: %w[human_study universal_native_semantics],
          holdout: "independently authored by Antigravity from the written policy, no tools",
          proof_mode: "universal control equivalence, supplied mutation witnesses, no discovery credit" }
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  report = ML50::BenchmarkReplay.new.run
  puts JSON.pretty_generate(report)
  exit 1 unless report[:languages].keys == ML50::DecisionRoundtrip::TARGETS &&
    report[:totals].values.all? { |r| r[:unknown].zero? && r[:false_positives].zero? }
end
