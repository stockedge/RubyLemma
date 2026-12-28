# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "tmpdir"
require_relative "../../tools/rails_formal"

module RailsFormal
  module LeaveRSpecReplay
    RUNNER = File.expand_path("../../test/fixtures/rf36/run_rspec.rb", __dir__)

    # Run the same examples in isolation, without supplying reference answers.
    def self.run(output, name, source, calls, reference)
      argv = [RbConfig.ruby, "-e", 'STDIN.reopen("inputs.json", "rb"); load "run_rspec.rb"']
      record = { "status" => "incomplete", "argv" => argv }
      record["runner_sha256"] = Digest::SHA256.file(RUNNER).hexdigest
      raise "invalid reference" unless !calls.empty? && calls.size == reference.size && (reference - %w[allow deny]).empty?

      inputs = JSON.generate(calls)
      Dir.mktmpdir("leave-rspec") do |dir|
        FileUtils.cp(RUNNER, dir)
        File.binwrite(File.join(dir, "neutral_policy.rb"), source)
        File.binwrite(File.join(dir, "inputs.json"), inputs)
        out, err, code = RailsFormalCLI.capture(argv, chdir: dir, timeout: 180, env: { "SPEC_OPTS" => nil })
        log = err + "\n" + out
        File.binwrite(File.join(output, "#{name}.log"), log)
        record.merge!("exit" => code, "log_sha256" => Digest::SHA256.hexdigest(log))
        data = JSON.parse(out)
        raise "unexpected RSpec inputs" unless data.fetch("input_sha256") == Digest::SHA256.hexdigest(inputs)
        raise "unexpected RSpec target" unless data.fetch("target_sha256") == Digest::SHA256.hexdigest(source)

        decisions = data.fetch("decisions")
        unless data.fetch("example_count") == calls.size && data.fetch("pending_count") == 0 &&
               decisions.is_a?(Array) && decisions.size == calls.size && (decisions - [true, false]).empty?
          raise "missing RSpec decisions"
        end
        failed = decisions.each_index.select { |i| decisions[i] != (reference[i] == "allow") }
        unless data.fetch("failed_indices") == failed && data.fetch("failure_count") == failed.size &&
               code == (failed.empty? ? 0 : 1)
          raise "inconsistent RSpec failures"
        end
        record.merge!(data.slice("version", "input_sha256", "target_sha256", "example_count", "pending_count",
                                 "decisions", "failed_indices", "failure_count"))
        record["status"] = failed.empty? ? "matched" : "mismatch"
      end
      record
    rescue StandardError => e
      record.merge("error" => e.message)
    end
  end
end
