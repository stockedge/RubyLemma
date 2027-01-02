# frozen_string_literal: true

require "digest"
require "json"
require "tmpdir"
require_relative "../../tools/rails_formal"

module RailsFormal
  module LeaveModelReplay
    module_function

    def observe(fixture, output, witness)
      data = JSON.parse(witness)
      args = data.fetch("args")
      labels = args.fetch_values("role", "actor_tenant", "request_tenant")
      numbers = args.fetch_values("actor_id", "requester_id", "total", "used", "requested")
      unless labels.all? { |v| v.is_a?(String) && v.match?(/\A[a-zA-Z0-9_-]+\z/) } && numbers.all?(Integer)
        raise ArgumentError, "invalid model arguments"
      end

      report = { "minimum_sha256" => Digest::SHA256.hexdigest(witness) }
      ruby_decision = { true => "allow", false => "deny" }[data.fetch("result")]
      { "quint" => method(:quint), "lean" => method(:lean) }.each do |name, adapter|
        row = report[name] = { "files" => {}, "comparison" => "incomplete" }
        begin
          Dir.mktmpdir("minimum-model") do |dir|
            decision = adapter.call(fixture, dir, output, row, labels.map(&:inspect), numbers)
            next unless %w[allow deny invalid].include?(decision)

            row["decision"] = decision
            row["comparison"] = ruby_decision == decision ? "agree" : "disagree"
          end
        rescue Timeout::Error, SystemCallError, JSON::ParserError, KeyError, TypeError => error
          row["error"] = error.message
        end
      end
      report
    end

    def save(output, row, name, bytes)
      File.binwrite(File.join(output, name), bytes)
      row["files"][name] = Digest::SHA256.hexdigest(bytes)
    end

    def execute(dir, output, row, path, source, argv)
      File.binwrite(File.join(dir, path), source)
      save(output, row, path, source)
      row["argv"] = argv
      out, err, code = RailsFormalCLI.capture(argv, chdir: dir, timeout: 30)
      row["exit"] = code
      save(output, row, "#{path}.log", out + "\n" + err)
      unless code.zero?
        row["comparison"] = "execution_error"
        return
      end
      out
    end

    def quint(fixture, dir, output, row, labels, numbers)
      model = File.binread(File.join(fixture, "leave_policy.qnt"))
      return unless model.scan("/* inputs */").size == 1

      call = "decideLeave(#{(labels + [true] + numbers).join(', ')})"
      argv = [ENV.fetch("QUINT_BIN", "quint"), "run", "minimum.qnt", "--backend=typescript",
              "--seed=36", "--max-samples=1", "--max-steps=1", "--out-itf", "minimum-{seq}.itf.json"]
      return unless execute(dir, output, row, "minimum.qnt", model.sub("/* inputs */", call), argv)

      traces = Dir.glob("minimum-*.itf.json", base: dir)
      return unless traces.one?

      bytes = File.binread(File.join(dir, traces.first))
      save(output, row, "minimum.itf.json", bytes)
      values = JSON.parse(bytes).fetch("states").fetch(0).fetch("outcomes")
      values.first if values.is_a?(Array) && values.one?
    end

    def lean_version(dir)
      argv = [ENV.fetch("LEAN_BIN", "lean"), "--version"]
      out, err, code = RailsFormalCLI.capture(argv, chdir: dir, timeout: 15)
      { "argv" => argv, "exit" => code, "stdout" => out.strip, "stderr" => err.strip }
    rescue Timeout::Error, SystemCallError => error
      { "argv" => argv, "exit" => nil, "error" => error.message }
    end

    def lean(fixture, dir, output, row, labels, numbers)
      pin = File.binread(File.expand_path("../../lean-toolchain", __dir__))
      File.binwrite(File.join(dir, "lean-toolchain"), pin)
      row["toolchain_sha256"] = Digest::SHA256.hexdigest(pin)
      row["lean_version"] = lean_version(dir)
      source = File.read(File.join(fixture, "NeutralPolicy.lean"), encoding: "UTF-8")
      arguments = labels + numbers.map { |n| "(some (#{n}))" }
      source += <<~LEAN

        def main : IO Unit := do
          let decision := Rf36NeutralPolicy.decideLeave #{arguments.join(' ')}
          IO.println (match decision with
            | some true => "allow"
            | some false => "deny"
            | none => "invalid")
      LEAN
      argv = [ENV.fetch("LEAN_BIN", "lean"), "--run", "Minimum.lean"]
      out = execute(dir, output, row, "Minimum.lean", source, argv)
      return unless out

      decisions = out.lines(chomp: true).reject { |line| line.start_with?("'Rf36NeutralPolicy.") }
      decisions.first if decisions.one?
    end
  end
end
