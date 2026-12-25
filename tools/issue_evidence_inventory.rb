# frozen_string_literal: true

require "json"
require_relative "../lib/rails_formal/assurance_sync"
require_relative "../lib/rails_formal/assurance"

# Inventory only. Never execute commands from issue bodies or archived evidence.
module IssueEvidenceInventory
  module_function

  def requirements(issue, catalog_issue, entry, problems)
    number = issue.fetch("number")
    previous = catalog_issue&.fetch("requirements", nil) || {}
    known = Array(previous["criteria"])
    parsed = RailsFormal::AssuranceSync.parse_conditions(number, issue.fetch("body"), known: known)
    previous_by_id = known.to_h { |c| [c.fetch("id"), c] }
    ids = catalog_issue ? RailsFormal::AssuranceSync.criterion_ids(catalog_issue) : []
    problems << "no_parsed_conditions" if parsed.empty?
    if catalog_issue && previous["issue_revision"] != issue.fetch("revision")
      problems << "stale_revision"
    end
    (ids - parsed.map { |c| c.fetch("id") }).each { |id| problems << "removed:#{id}" }
    parsed.map do |condition|
      id = condition.fetch("id")
      index = ids.index(id)
      unchanged = index && previous_by_id.dig(id, "normalized_sha256") == condition.fetch("normalized_sha256")
      problems << "new_or_changed:#{id}" if catalog_issue && !unchanged
      refs = Array(entry&.fetch("evidence", nil)).select { |e| Array(e["supported_criteria"]).include?(id) }
      { id: id, text: condition.fetch("text"), sha256: condition.fetch("normalized_sha256"),
        recorded_status: unchanged && entry ? entry.fetch("criteria").fetch(index, nil) : nil,
        evidence_ids: unchanged ? refs.map { |e| e.fetch("id") } : [] }
    end
  end

  def inventory(snapshot, ledger, root, catalog: nil)
    hashes = {}
    closures = {}
    catalog_by_number = catalog ? catalog.fetch("issues").to_h { |i| [i.fetch("number"), i] } : {}
    root = File.realpath(root)
    snapshot.fetch("issues").sort_by { |i| i.fetch("number") }.map do |issue|
      number = issue.fetch("number")
      entry = ledger.fetch("issues")[number.to_s]
      problems = []
      problems << "missing_ledger_entry" unless entry
      if (issue["state"] == "CLOSED") != (entry&.fetch("status") == "resolved")
        problems << "state_mismatch"
      end
      evidence = entry ? entry.fetch("evidence") : []
      problems << "no_evidence" if evidence.empty?
      checked = []
      evidence.each_with_index do |item, index|
        label = item["id"] || "evidence[#{index}]:#{item['path']}"
        execution = item["execution"]
        files = [[item["path"], item["sha256"]]]
        if %w[test command].include?(item["kind"]) && !execution.is_a?(Hash)
          problems << "missing_execution:#{label}"
        end
        execution = nil unless execution.is_a?(Hash)
        if execution
          files << [execution["path"], execution["sha256"]]
          files << [execution["input"], execution["input_sha256"]]
          dependencies = execution["dependencies"]
          unless dependencies.is_a?(Hash)
            problems << "missing_dependencies:#{label}"
            dependencies = {}
          end
          files.concat(dependencies.to_a)
          input = execution["input"]
          if input.is_a?(String) && input.end_with?(".rb")
            begin
              required = closures[input] ||= RailsFormal::Assurance.ruby_require_closure(input, root)
            rescue RailsFormal::Assurance::InvalidAssurance, SystemCallError, ArgumentError
              problems << "unreadable_dependencies:#{label}"
              required = []
            end
            (required - dependencies.keys).each do |path|
              problems << "undeclared_dependency:#{label}:#{path}"
            end
          end
        end
        files.each do |path, expected|
          unless path.is_a?(String) && expected.to_s.match?(/\A[0-9a-f]{64}\z/)
            problems << "missing_binding:#{label}"
            next
          end
          checked << path
          hashes[path] = digest(root, path) unless hashes.key?(path)
          problems << "missing_or_changed:#{path}" unless hashes[path] == expected
        end
      end
      criteria = requirements(issue, catalog_by_number[number], entry, problems) if catalog
      { number: number, state: issue["state"], title: issue["title"], revision: issue["revision"],
        body_sha256: issue["body_sha256"], criteria: criteria,
        ledger: entry&.fetch("status"), unique_paths: checked.uniq.size,
        problems: problems.uniq, closure_verified: false }
    end
  end

  def digest(root, path)
    file = File.realpath(path, root)
    return unless file.start_with?(root + "/") && File.file?(file)

    RailsFormal::ProofCarrying.digest_file(file)
  rescue SystemCallError, ArgumentError
    nil
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby tools/issue_evidence_inventory.rb SNAPSHOT" unless ARGV.size == 1
  root = File.expand_path("..", __dir__)
  snapshot = JSON.parse(File.read(ARGV.first, encoding: "utf-8"))
  RailsFormal::AssuranceSync.validate_snapshot!(snapshot, expected_repository: "stockedge/lean-ruby-transpiler")
  ledger = JSON.parse(File.read(File.join(root, "rails_formal/assurance/resolution.json"), encoding: "utf-8"))
  catalog = JSON.parse(File.read(File.join(root, "rails_formal/assurance/issues.json"), encoding: "utf-8"))
  rows = IssueEvidenceInventory.inventory(snapshot, ledger, root, catalog: catalog)
  puts JSON.pretty_generate(captured_at: snapshot["captured_at"], repository: snapshot["repository"],
                            criterion_count: rows.sum { |r| r[:criteria].length }, issues: rows)
  exit 1 if rows.any? { |row| !row[:problems].empty? }
end
