# frozen_string_literal: true

# Summarize clean local replays without executing any ledger commands or
# modifying decisions. Evidence references identify scope, never approval.
require "json"
require "shellwords"
require_relative "../lib/rails_formal/assurance"

module ClosedTestReplays
  module_function

  A = RailsFormal::Assurance
  ROOT = File.expand_path("..", __dir__)

  def references(root)
    snapshot = A.catalog(File.join(root, "audit/github-issues-2026-12-13.json"))
    dir = File.join(root, "rails_formal/assurance")
    catalog = A.catalog(File.join(dir, "issues.json")).fetch("issues").to_h { |i| [i.fetch("number"), i] }
    entries = A.resolution(File.join(dir, "resolution.json")).fetch("issues")
    references = []
    snapshot.fetch("issues").each do |issue|
      next unless issue.fetch("state") == "CLOSED"

      n = issue.fetch("number")
      entry = entries.fetch(n.to_s)
      ids = catalog.fetch(n).fetch("criterion_ids")
      entry.fetch("evidence").each_with_index do |item, index|
        run = item["execution"]
        next unless run

        bound = entry.fetch("criterion_evidence").each_index.select { |i| entry["criterion_evidence"][i].include?(index) }
        references << { "issue" => n, "id" => item.fetch("id"), "criteria" => ids.values_at(*bound),
                        "input" => run.fetch("input"), "dependencies" => run.fetch("dependencies").keys,
                        "command" => run.fetch("command") }
      end
    end
    references
  end

  def match?(ref, record)
    return false unless ref["input"] == record["input"]

    original = Shellwords.split(ref.fetch("command"))
    argv = record.fetch("argv")
    return false unless [original, argv].all? { |args| args.first.tr("\\", "/").split("/").last.match?(/\Aruby(?:\.exe)?\z/i) }
    return true if original.drop(1) == argv.drop(1)

    # The full suite also runs the formerly excluded missing-source case.
    ref["input"] == "test/rspec_to_quint_test.rb" && argv.drop(1) == ["-w", ref["input"]] &&
      original.drop(1) == argv.drop(1) + ["--exclude", "/test_reports_missing_source_files/"]
  end

  def summarize(record, refs, root:, commit:)
    raise "wrong checkout" unless record.fetch("commit") == commit && record.fetch("dirty_worktree") == false &&
                                  record.fetch("inputs_unchanged") == true &&
                                  %w[before after].all? { |key| record.dig("worktree", key, "clean") == true }
    raise "invalid execution" unless record.fetch("kind") == "rails_formal_run_evidence" &&
                                     record.fetch("result") == "passed" && record.fetch("exit_code") == 0 &&
                                     record.fetch("command") == Shellwords.join(record.fetch("argv"))
    matches = refs.select { |ref| match?(ref, record) }
    raise "no matching closed issue command" if matches.empty?

    dependencies = record.fetch("dependencies")
    required = matches.flat_map { |ref| ref.fetch("dependencies") }.uniq
    raise "dependency omitted" unless (required - dependencies.keys).empty?
    dependencies.merge(record.fetch("input") => record.fetch("input_sha256")).each do |path, expected|
      absolute = A.resolve_inside(root, path)
      A.resolve_inside(root, File.realpath(absolute))
      raise "changed file #{path}" unless A.digest_file(absolute) == expected
    end
    summary = record.fetch("structured_result")
    raise "unverified result" unless summary == A.structured_result(record) && summary.fetch("status") == "passed"
    if record["input"].start_with?("test/")
      raise "missing clean test result" unless summary.fetch("runs").positive? && summary.fetch("assertions").positive? &&
                                                 summary.values_at("skips", "errors", "failures") == [0, 0, 0]
    end
    extra = {}
    if record["input"].start_with?("rails_example/test/postgres_")
      probe = JSON.parse(record.fetch("stdout_tail"))
      raise "invalid PostgreSQL probe" unless probe.values_at("status", "backend") == %w[passed postgresql]
      extra["probe"] = probe.slice("status", "backend", "server", "server_version")
    end
    seed = record["stdout_tail"].to_s[/--seed (\d+)/, 1]
    extra["seed"] = seed.to_i if seed
    record.slice("input", "input_sha256", "dependencies", "argv", "toolchain", "probed_tool_versions", "started_at", "finished_at",
                 "stdout_sha256", "stderr_sha256", "structured_result", "exit_code", "dirty_worktree",
                 "inputs_unchanged").merge(extra).merge("references" => matches.map { |ref| ref.slice("issue", "id", "criteria") })
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby scripts/closed_test_replays.rb RUN.json ..." if ARGV.empty?
  root = ClosedTestReplays::ROOT
  refs = ClosedTestReplays.references(root)
  commit = IO.popen(["git", "-C", root, "rev-parse", "HEAD"], &:read).strip
  abort "invalid HEAD" unless commit.match?(/\A[0-9a-f]{40}\z/)
  runs = ARGV.map do |file|
    ClosedTestReplays.summarize(JSON.parse(File.read(file)), refs, root: root, commit: commit)
  end.sort_by { |run| run.fetch("argv") }
  abort "duplicate command" unless runs.map { |run| run.fetch("argv") }.uniq.size == runs.size
  issues = runs.flat_map { |run| run.fetch("references").map { |ref| ref.fetch("issue") } }.uniq.sort
  puts JSON.pretty_generate("checkout" => commit, "issues" => issues, "closure_verified" => false,
                            "scope" => "Unsigned local reruns of commands referenced by closed issue evidence. " \
                                       "Criterion links describe historical usage only.", "runs" => runs)
end
