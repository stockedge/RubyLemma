#!/usr/bin/env ruby
# frozen_string_literal: true

# Aggregate ML50 IR evidence runner.  It does not turn blocked toolchains into
# success: the process exits 3 while any matrix criterion is blocked.
require "time"

require_relative "../../lib/ml50ir/common"
require_relative "../../lib/ml50ir/external"

module ML50IR
  class Verify
    TESTS = %w[
      test/ml50ir_lean_test.rb
      test/ml50ir_memory_test.rb
      test/ml50ir_functional_test.rb
      test/ml50ir_hardware_test.rb
      test/ml50ir_refinement_test.rb
      test/ml50ir_matrix_test.rb
      test/ml50ir_external_test.rb
    ].freeze

    def initialize(write: false)
      @write = write
    end

    def run
      build = ML50IR.run(["lake", "build", "ML50IR"], timeout: 600, chdir: ROOT)
      raise "lake build ML50IR failed: #{build.stderr}\n#{build.stdout}" unless build.success?

      test_results = TESTS.map { |test| run_test(test) }
      external = ExternalRunner.new.run_all.evidence
      matrix = ML50IR.read_json(File.join(ROOT, "external_evaluations", "ml50ir", "matrix.json"))
      evidence = build_evidence(build, test_results, external, matrix)
      write_files(evidence, test_results, external, matrix) if @write
      print_summary(evidence)
      exit(evidence.fetch("status") == "verified" ? 0 : 3)
    end

    private

    def run_test(test)
      result = ML50IR.run([RbConfig.ruby, "-w", test], timeout: 900, chdir: ROOT)
      summary = result.stdout[/^(\d+) runs, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips$/]
      match = result.stdout.match(/^(\d+) runs, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips$/)
      {
        "test" => test,
        "command" => "ruby -w #{test}",
        "status" => result.success? ? "passed" : "failed",
        "exitstatus" => result.exitstatus,
        "runs" => match && match[1].to_i,
        "assertions" => match && match[2].to_i,
        "failures" => match && match[3].to_i,
        "errors" => match && match[4].to_i,
        "skips" => match && match[5].to_i,
        "summary_line" => summary,
        "stdout_sha256" => ML50IR.sha256(result.stdout),
        "stderr_sha256" => ML50IR.sha256(result.stderr),
        "timed_out" => result.timed_out
      }
    end

    def build_evidence(build, test_results, external, matrix)
      commit = ML50IR.run(["git", "rev-parse", "HEAD"], timeout: 15, chdir: ROOT).stdout.strip
      tracked_dirty = !ML50IR.run(["git", "status", "--porcelain", "--untracked-files=no"],
                                  timeout: 15, chdir: ROOT).stdout.strip.empty?
      criteria = matrix.fetch("criteria")
      verified = criteria.count { |criterion| criterion.fetch("status") == "verified" }
      blocked = criteria.count { |criterion| criterion.fetch("status") == "blocked" }
      tests_ok = test_results.all? { |result| result["status"] == "passed" }
      status = if !tests_ok || blocked.positive?
                 "incomplete_due_to_blocked_toolchains"
               else
                 "verified"
               end
      {
        "schema_version" => 1,
        "issue_set" => matrix.fetch("issue_set"),
        "base_commit" => matrix.fetch("base_commit"),
        "commit" => commit,
        "tracked_tree_dirty" => tracked_dirty,
        "generated_at" => Time.now.utc.iso8601,
        "toolchain" => external.fetch("toolchain"),
        "build" => {
          "command" => "lake build ML50IR",
          "status" => "passed",
          "stdout_sha256" => ML50IR.sha256(build.stdout),
          "stderr_sha256" => ML50IR.sha256(build.stderr)
        },
        "tests" => test_results,
        "external" => external,
        "matrix" => {
          "criteria" => criteria.length,
          "verified" => verified,
          "blocked" => blocked,
          "status" => status,
          "blocked_ids" => criteria.select { |criterion| criterion.fetch("status") == "blocked" }
                                    .map { |criterion| criterion.fetch("id") }
        },
        "status" => status,
        "limitations" => [
          "Native Prolog/Haskell differentials are blocked because swipl/ghc/runghc are absent.",
          "Vendor HDL simulator and hardware-in-the-loop evidence are blocked.",
          "Uninitialised-read native detection is blocked because MemorySanitizer/Valgrind are absent.",
          "Aeneas/Charon, K and LLVM are candidates only, not executed.",
          "ASan/UBSan evidence is dynamic and input-specific, not a proof of absence of UB.",
          "The Lean printer, CRuby, GCC, rustc and Z3 are trusted/tested boundaries."
        ]
      }
    end

    def write_files(evidence, test_results, external, matrix)
      dir = File.join(ROOT, "external_evaluations", "ml50ir")
      File.write(File.join(dir, "evidence.json"), JSON.pretty_generate(evidence) + "\n")
      File.write(File.join(dir, "EVIDENCE.md"), markdown(evidence, test_results, external, matrix))
    end

    def markdown(evidence, test_results, external, matrix)
      lines = []
      lines << "# ML50 IR evidence (#99, #102, #103, #104, #105)"
      lines << ""
      lines << "- Base commit: `#{evidence['base_commit']}`"
      lines << "- Tested commit: `#{evidence['commit']}`"
      lines << "- Tracked tree dirty: `#{evidence['tracked_tree_dirty']}`"
      lines << "- Generated: #{evidence['generated_at']}"
      lines << "- Overall status: **#{evidence['status']}**"
      lines << ""
      lines << "## Toolchain"
      lines << ""
      lines << "| Tool | Available | Version |"
      lines << "| --- | --- | --- |"
      evidence.fetch("toolchain").each do |name, info|
        next unless info.is_a?(Hash)

        lines << "| #{name} | #{info['available']} | #{info['version_line'] || info['version'] || ''} |"
      end
      lines << ""
      lines << "## Tests"
      lines << ""
      lines << "| Test | Result | Runs | Assertions | Summary |"
      lines << "| --- | --- | ---: | ---: | --- |"
      test_results.each do |result|
        lines << "| `#{result['command']}` | #{result['status']} | #{result['runs']} | " \
                 "#{result['assertions']} | `#{result['summary_line']}` |"
      end
      lines << ""
      lines << "## External checks"
      lines << ""
      lines << "| Check | Verdict | Tool | Version | Detail |"
      lines << "| --- | --- | --- | --- | --- |"
      external.fetch("checks").each do |check|
        lines << "| #{check['id']} | #{check['verdict']} | #{check['tool']} | " \
                 "#{check['version']} | #{check['detail']} |"
      end
      lines << ""
      lines << "## Gates"
      lines << ""
      lines << "| Gate | Verdict |"
      lines << "| --- | --- |"
      external.fetch("gates").each { |name, verdict| lines << "| #{name} | #{verdict} |" }
      lines << ""
      lines << "## Matrix"
      lines << ""
      lines << "- Criteria: #{matrix.fetch('criteria').length}"
      lines << "- Verified: #{evidence.dig('matrix', 'verified')}"
      lines << "- Blocked: #{evidence.dig('matrix', 'blocked')}"
      lines << "- Blocked ids: #{evidence.dig('matrix', 'blocked_ids').join(', ')}"
      lines << ""
      lines << "## Limitations"
      lines << ""
      evidence.fetch("limitations").each { |limitation| lines << "- #{limitation}" }
      lines << ""
      lines.join("\n")
    end

    def print_summary(evidence)
      puts "ML50 IR status: #{evidence['status']}"
      evidence.fetch("tests").each do |test|
        puts "  #{test['command']}: #{test['status']} (#{test['summary_line']})"
      end
      puts "  matrix: #{evidence.dig('matrix', 'verified')} verified, " \
           "#{evidence.dig('matrix', 'blocked')} blocked"
      puts "  blocked: #{evidence.dig('matrix', 'blocked_ids').join(', ')}"
    end
  end
end

if $PROGRAM_NAME == __FILE__
  ML50IR::Verify.new(write: ARGV.include?("--write")).run
end
