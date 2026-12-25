# frozen_string_literal: true

require "json"
require "open3"
require "time"
require_relative "version"
require_relative "toolchain"

module ML50
  module SDK
    # Reproducibility manifest for adapter execution.  It records the commit,
    # toolchain versions, seed, input/artifact hashes, commands, outcomes, and
    # criterion IDs.  It deliberately has no "verified" boolean: the summary
    # shows what actually ran, and blocked cases stay blocked.
    module Evidence
      CRITERIA = {
        "ML50-04-SCHEMA" => "versioned envelope; source spans, types, symbols, and content hashes are mandatory",
        "ML50-04-FAILCLOSED" => "unknown nodes and unsupported schema versions fail closed",
        "ML50-04-CLI" => "Ruby, Python, TypeScript and Go adapters implement the same CLI contract",
        "ML50-04-SANDBOX" => "scrubbed child process, no shell, bounded output, timeout distinct from failure and success",
        "ML50-04-NEGATIVE" => "negative tests for unknown node/version, missing fields, timeout, crash, partial output, misrouting",
        "ML50-04-DOCS" => "documentation and fixtures describe only executed adapters"
      }.freeze

      class Manifest
        attr_reader :root, :cases, :issue

        def initialize(root:, issue: 89, toolchain: nil, seed: nil, criteria: CRITERIA)
          @criteria = criteria
          @root = root
          @issue = issue
          @toolchain = toolchain || Toolchain.new(root: root)
          @seed = seed || Integer(ENV.fetch("SEED", "20261213"))
          @cases = []
          @base_commit = git("rev-parse", "HEAD") || "unknown"
          @working_tree_dirty = !(git("status", "--porcelain", "--untracked-files=all") || "").strip.empty?
        end

        def add_case(entry)
          @cases << entry
          entry
        end

        def summary
          outcomes = Hash.new(0)
          @cases.each { |entry| outcomes[entry.fetch("outcome", "unknown")] += 1 }
          failed = @cases.reject { |entry| entry["matched"] }
          positives = @cases.select { |entry| entry["kind"] == "positive" }
          {
            "total" => @cases.length,
            "matched" => @cases.count { |entry| entry["matched"] },
            "failed" => failed.map { |entry| entry.fetch("id") },
            "outcomes" => outcomes.sort.to_h,
            "available_languages" => @cases.select { |entry| entry["adapter_status"] == "available" }
                                           .map { |entry| entry["language"] }.uniq.sort,
            "executed_languages" => positives.select { |entry| entry["outcome"] == "ok" }
                                              .map { |entry| entry["language"] }.uniq.sort,
            "blocked_languages" => @cases.select { |entry| entry["outcome"] == "blocked" }
                                         .map { |entry| entry["language"] }.uniq.sort,
            "all_matched" => failed.empty?
          }
        end

        def to_h
          {
            "schema_version" => EVIDENCE_SCHEMA_VERSION,
            "issue" => @issue,
            "sdk_version" => SDK_VERSION,
            "ir_schema_version" => IR_SCHEMA_VERSION,
            "protocol_version" => PROTOCOL_VERSION,
            "base_commit" => @base_commit,
            "working_tree_dirty" => @working_tree_dirty,
            "generated_at" => Time.now.utc.iso8601,
            "seed" => @seed,
            "toolchain" => @toolchain.to_h,
            "criteria" => @criteria,
            "cases" => @cases,
            "summary" => summary
          }
        end

        def write(directory)
          require "fileutils"

          FileUtils.mkdir_p(directory)
          path = File.join(directory, "evidence.json")
          File.write(path, JSON.pretty_generate(to_h) + "\n")
          path
        end

        private

        def git(*argv)
          stdout, _stderr, status = Open3.capture3("git", *argv, chdir: @root)
          status.success? ? stdout.strip : nil
        rescue StandardError
          nil
        end
      end
    end
  end
end
