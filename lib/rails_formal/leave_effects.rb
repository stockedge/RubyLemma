# frozen_string_literal: true

require_relative "leave_replay"

module RailsFormal
  module LeaveEffects
    ROOT = File.expand_path("../../test/fixtures/rf36", __dir__)
    CASES = %w[approved rejected].freeze
    THEOREM = "Rf36NeutralPolicy.ordered_effects"

    def self.observe(output, name, command, source, expected)
      row = { "status" => "incomplete", "argv" => command }
      Dir.mktmpdir("leave-effects") do |dir|
        path = File.join(dir, command.fetch(2))
        FileUtils.cp(File.join(ROOT, File.basename(path)), path)
        row["source_sha256"] = Digest::SHA256.file(path).hexdigest
        File.binwrite(File.join(dir, "policy.rb"), source) if name == "ruby"
        out, err, code = RailsFormalCLI.capture(command, chdir: dir, timeout: 120)
        log = out + "\n" + err
        File.binwrite(File.join(output, "#{name}.log"), log)
        row.merge!("exit" => code, "log_sha256" => Digest::SHA256.hexdigest(log))
        raise "execution failed" unless code == 0

        values = case name
                 when "ruby" then JSON.parse(out)
                 when "lean"
                   lines = out.lines.map(&:strip)
                   unless lines.size == 2 && lines.first == "'#{THEOREM}' does not depend on any axioms"
                     raise "missing axiom check"
                   end
                   row["theorem"] = THEOREM
                   JSON.parse(lines.last)
                 when "quint"
                   traces = Dir.glob(File.join(dir, "effects-*.itf.json"))
                   raise "expected one trace" unless traces.one?

                   bytes = File.binread(traces.first)
                   File.binwrite(File.join(output, "effects.itf.json"), bytes)
                   row["trace_sha256"] = Digest::SHA256.hexdigest(bytes)
                   JSON.parse(bytes).fetch("states").fetch(0).fetch("outcomes")
                 end
        unless values.is_a?(Array) && values.size == CASES.size &&
               values.all? { |events| events.is_a?(Array) && events.all?(String) }
          raise "invalid effect observations"
        end
        observed = row["observations"] = CASES.zip(values).to_h
        differences = row["differences"] = CASES.reject { |key| observed.fetch(key) == expected.fetch(key) }
        row["status"] = differences.empty? ? "matched" : "mismatch"
      end
      row
    rescue StandardError => e
      row.merge("error" => e.message)
    end

    def self.run(target, output, service: nil)
      source = File.binread(target)
      service_bytes = File.binread(service) if service
      controls = File.binread(File.join(ROOT, "independent_expectation.json"))
      expectation = JSON.parse(controls).fetch("expectation")
      expected = expectation.fetch("effects")
      Dir.mkdir(output, 0o700)
      commands = {
        "ruby" => [RbConfig.ruby, "--", "effects_probe.rb"],
        "lean" => [ENV.fetch("LEAN_BIN", "lean"), "--run", "LeaveEffects.lean"],
        "quint" => [ENV.fetch("QUINT_BIN", "quint"), "run", "leave_effects.qnt", "--backend=typescript",
                    "--seed=36", "--max-samples=1", "--max-steps=1", "--out-itf", "effects-{seq}.itf.json"]
      }
      runs = commands.to_h { |name, cmd| [name, observe(output, name, cmd, source, expected)] }
      if service
        require_relative "leave_database_effects"
        runs["database"] = LeaveDatabaseEffects.run(output, service_bytes, expected, source, expectation.fetch("policy_cases"))
        runs["database"]["service_commit"] = LeaveReplay.source_revision(service, service_bytes)
      end
      statuses = runs.values.map { |row| row.fetch("status") }
      status = %w[incomplete mismatch matched].find { |value| statuses.include?(value) }
      report = { status: status, normative_approved: false, target_sha256: Digest::SHA256.hexdigest(source),
                 mismatched: runs.select { |_, row| row["status"] == "mismatch" }.keys,
                 incomplete: runs.select { |_, row| row["status"] == "incomplete" }.keys,
                 target_commit: LeaveReplay.source_revision(target, source), expected: expected,
                 expectation_sha256: Digest::SHA256.hexdigest(controls), runs: runs }
      changed = LeaveReplay.changed_inputs(target, source, service, service_bytes)
      unless changed.empty?
        report[:changed_inputs] = changed
        report[:status] = "incomplete"
      end
      File.open(File.join(output, "report.json"), "wbx") { |file| file.write(JSON.pretty_generate(report)) }
      report[:status] == "matched"
    end
  end
end
