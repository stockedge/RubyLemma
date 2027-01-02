# frozen_string_literal: true

require_relative "assurance_sync"
require_relative "assurance"

module RailsFormal
  # Produces a review copy only. Contract requests never enter the approved
  # criteria map. The normal gate must continue to reject these gaps.
  module AssuranceImport
    module_function

    S = AssuranceSync
    Error = S::InvalidSnapshot

    def stale_files(entry, root, cache, criterion_ids: [])
      affected = Hash.new { |hash, key| hash[key] = [] }
      Array(entry["criterion_evidence"]).each_with_index do |indices, position|
        Array(indices).each { |index| affected[index] << criterion_ids.fetch(position) }
      end
      entry.fetch("evidence").each_with_index.flat_map do |item, index|
        next [] if item["source"] == "external"

        bindings = [[item.fetch("path"), item.fetch("sha256")]]
        if (run = item["execution"])
          bindings << [run.fetch("input"), run.fetch("input_sha256")]
          bindings << [run.fetch("path"), run.fetch("sha256")]
          dependencies = run["dependencies"]
          unless dependencies.is_a?(Hash) && !dependencies.empty?
            raise Error, "missing dependency bindings for #{run.fetch('path')}"
          end
          bindings.concat(dependencies.to_a)
        end
        bindings.filter_map do |path, expected|
          unless cache.key?(path)
            absolute = Assurance.resolve_inside(root, path)
            cache[path] = if File.file?(absolute)
                            Assurance.resolve_inside(root, File.realpath(absolute))
                            Assurance.digest_file(absolute)
                          end
          end
          actual = cache[path]
          next if actual && actual == expected

          { "path" => path, "expected" => expected, "actual" => actual,
            "evidence_index" => index, "criterion_ids" => affected[index].uniq }
        end
      end.uniq
    end

    def validate_pending!(issue, record, requests, decision, finding)
      ordered_ids = S.criterion_ids(issue)
      ids = ordered_ids.select { |id| requests.key?(id) }
      return if ids.empty?

      criteria = issue.fetch("requirements").fetch("criteria")
      catalog = criteria.to_h { |row| [row.fetch("id"), row] }
      parsed = S.parse_conditions(issue.fetch("number"), record.fetch("body"), known: criteria)
      current = parsed.to_h { |row| [row.fetch("id"), row] }
      ids.each do |id|
        position = ordered_ids.index(id)
        unless decision.fetch("criteria")[position] == "not_run" &&
               decision.fetch("criterion_evidence")[position] == [] &&
               decision.fetch("status") != "resolved" && finding.fetch("verdict") != "verified"
          raise Error, "pending contract #{id} cannot carry a decision or evidence"
        end

        request = requests.fetch(id)
        row = current[id]
        unless row && row.eql?(catalog[id]) && request.is_a?(Hash)
          raise Error, "invalid pending contract #{id}"
        end

        expected = row.slice("body_id", "normalized_sha256", "depends_on", "mandatory")
        expected["status"] = "requires_independent_contract"
        if request.key?("reason")
          reasons = %w[missing_contract criterion_changed contract_identity_differs contract_dependencies_differ]
          raise Error, "invalid pending contract reason #{id}" unless reasons.include?(request["reason"])

          expected["reason"] = request["reason"]
        end
        raise Error, "invalid pending contract #{id}" unless request.eql?(expected)
      end
    end

    def build(snapshot:, catalog:, resolution:, contracts:, audit:, now: Time.now.utc,
              root: File.expand_path("../..", __dir__))
      root = File.realpath(root)
      S.validate_snapshot!(snapshot, now: now, expected_repository_id: catalog.fetch("github_snapshot").fetch("repository_id"))
      catalog, resolution, contracts, audit = JSON.parse(JSON.generate([catalog, resolution, contracts, audit]))
      records = snapshot.fetch("issues").to_h { |r| [r.fetch("number"), r] }
      index = S.dependency_aliases(records.values)
      additions = S.pending_imports(snapshot: snapshot, catalog: catalog)
      requests = contracts.fetch("pending_contracts") { contracts["pending_contracts"] = {} }
      raise Error, "pending_contracts must be an object" unless requests.is_a?(Hash)
      contracts.fetch("criteria").each_key do |id|
        error = S.contract_error(contracts, id)
        raise Error, "invalid contract #{id}: #{error}" if error
      end
      reset = []
      archived = {}
      digests = {}
      catalog.fetch("issues").each do |issue|
        number = issue.fetch("number")
        record = records.fetch(number) { raise Error, "missing issue ##{number}" }
        req = issue.fetch("requirements")
        unless req["body_sha256"] == record["body_sha256"] && issue["title"] == record["title"]
          raise Error, "issue ##{number} changed scope and requires explicit migration"
        end
        required, conditional = S.declared_dependencies(record, req.fetch("criteria"), index)
        issue["blocking_dependencies"] = (Array(issue["blocking_dependencies"]) | required).sort
        issue["conditional_dependencies"] = conditional unless conditional.empty?
        key = number.to_s
        entry = resolution.fetch("issues").fetch(key)
        stale = stale_files(entry, root, digests, criterion_ids: S.criterion_ids(issue))
        reasons = []
        unless req["issue_revision"] == record["revision"]
          reset << { "number" => number, "old_revision" => req.fetch("issue_revision"),
                     "new_revision" => record.fetch("revision") }
          req["issue_revision"] = record.fetch("revision")
          req["captured_at"] = snapshot.fetch("captured_at")
          reasons << "GitHub revision changed"
        end
        reasons << "Evidence changed or missing" unless stale.empty?
        next if reasons.empty?

        archived[key] = { "resolution" => entry, "audit" => audit.fetch("issues").fetch(key),
                          "stale_files" => stale, "reasons" => reasons }
        clear_decision(number, S.criterion_ids(issue), resolution, audit, reasons.join("; "))
      end
      additions.each do |draft|
        number = draft.fetch("number")
        raise Error, "unparsed issue ##{number}" unless draft["catalog"]
        issue = draft.fetch("catalog")
        if resolution.fetch("issues").key?(number.to_s) || audit.fetch("issues").key?(number.to_s)
          raise Error, "orphaned decision for ##{number} requires review"
        end
        record = records.fetch(number)
        criteria = issue.fetch("requirements").fetch("criteria")
        required, conditional = S.declared_dependencies(record, criteria, index)
        issue.merge!("blocking_dependencies" => required, "conditional_dependencies" => conditional,
                     "priority" => issue["title"][/\[(P\d+)\]/, 1])
        catalog.fetch("issues") << issue
        draft.fetch("contract_requests").each do |id, request|
          if requests.key?(id) || contracts.fetch("criteria").key?(id)
            raise Error, "contract collision #{id}"
          end
          requests[id] = request.merge("status" => "requires_independent_contract")
        end
        clear_decision(number, S.criterion_ids(issue), resolution, audit, "Independent contracts and execution required")
      end
      issues = catalog.fetch("issues").sort_by! { |issue| issue.fetch("number") }
      numbers = issues.map { |issue| issue.fetch("number") }
      raise Error, "catalog does not cover full snapshot" unless numbers == records.keys.sort
      by_number = issues.to_h { |issue| [issue.fetch("number"), issue] }
      additions.each do |draft|
        record = records.fetch(draft.fetch("number"))
        next unless record.fetch("title").include?("[ML50-LANG]")
        gate = record.fetch("body")[/#(\d+)の先行縦断ゲートに成果を提供。/, 1]
        next unless gate
        target = by_number[gate.to_i]
        raise Error, "missing or previously tracked pilot gate ##{gate}" unless target && additions.any? { |d| d["number"] == gate.to_i }

        target["blocking_dependencies"] = (target.fetch("blocking_dependencies") | [record["number"]]).sort
      end
      # Index references after pilot edges are known. Criterion references
      # are not automatically prerequisites for closing an issue.
      issues.each do |issue|
        number = issue.fetch("number")
        criteria = issue.fetch("requirements").fetch("criteria")
        refs = issue.fetch("blocking_dependencies") | Array(issue["conditional_dependencies"]) |
               criteria.flat_map { |criterion| criterion.fetch("depends_on") }
        invalid = refs.reject { |ref| ref != number && by_number.key?(ref) }
        raise Error, "issue ##{number} invalid dependencies #{invalid}" unless invalid.empty?

        issue["dependencies"] = refs.sort.map { |ref| "##{ref}" }
        validate_pending!(issue, records.fetch(number), requests,
                          resolution.fetch("issues").fetch(number.to_s), audit.fetch("issues").fetch(number.to_s))
      end
      dependency_resets = invalidate_dependents(issues, resolution, audit, archived)
      ids = issues.flat_map { |issue| S.criterion_ids(issue) }
      unless ids.uniq == ids && ids.sort == (contracts.fetch("criteria").keys + requests.keys).sort
        raise Error, "contract coverage mismatch"
      end
      catalog["untracked_issue_allowlist"] = []
      [resolution, audit].each do |document|
        raise Error, "ledger issue set mismatch" unless document.fetch("issues").keys.sort == numbers.map(&:to_s).sort
      end
      catalog["issue_count"] = numbers.length
      catalog["acceptance_criteria_count"] = ids.length
      catalog["catalog_updated_at"] = snapshot.fetch("captured_at")
      catalog["github_snapshot"] = snapshot.slice("repository", "repository_id", "captured_at").merge(
        snapshot.fetch("pagination").slice("issue_records", "excluded_pull_requests"),
        "pagination_pages" => snapshot.dig("pagination", "pages"), "pagination_complete" => true
      )
      catalog.fetch("review_issue_catalog")["numbers"] = issues.select { |i| i["title"].include?("[review]") }.map { |i| i["number"] }
      audit.fetch("summary").each_key do |verdict|
        audit["summary"][verdict] = numbers.select { |n| audit.fetch("issues").fetch(n.to_s).fetch("verdict") == verdict }
      end
      summary = { "kind" => "unapproved_import", "close_allowed" => false, "snapshot_sha256" => S.snapshot_digest(snapshot),
                  "evidence_resets" => archived.filter_map { |k, v| k.to_i unless v["stale_files"].empty? }.sort,
                  "dependency_resets" => dependency_resets,
                  "added" => additions.map { |d| d["number"] }.sort, "revision_resets" => reset,
                  "issue_count" => numbers.length, "criterion_count" => ids.length, "pending_contract_count" => requests.length }
      { "issues" => catalog, "resolution" => resolution, "criterion_contracts" => contracts,
        "audit_findings" => audit, "github_issue_state" => snapshot, "import_review" => summary,
        "superseded_decisions" => { "close_allowed" => false, "history" => archived } }
    end

    def invalidate_dependents(issues, resolution, audit, archived)
      entries = resolution.fetch("issues")
      resets = []
      loop do
        before = resets.size
        issues.each do |issue|
          number = issue.fetch("number")
          key = number.to_s
          entry = entries.fetch(key)
          next unless %w[resolved partially_resolved].include?(entry.fetch("status"))

          unmet = S.blocking_dependencies(issue).reject { |n| entries.fetch(n.to_s).fetch("status") == "resolved" }
          next if unmet.empty?

          reason = "Unmet dependencies: #{unmet.sort.map { |n| "##{n}" }.join(', ')}"
          archived[key] = { "resolution" => entry, "audit" => audit.fetch("issues").fetch(key),
                            "stale_files" => [], "reasons" => [reason] }
          clear_decision(number, S.criterion_ids(issue), resolution, audit, reason)
          resets << number
        end
        break if resets.size == before
      end
      resets.sort
    end

    def clear_decision(number, ids, resolution, audit, reason)
      resolution.fetch("issues")[number.to_s] = {
        "status" => "open", "criteria" => ids.map { "not_run" }, "criterion_evidence" => ids.map { [] },
        "evidence" => [], "notes" => reason
      }
      audit.fetch("issues")[number.to_s] = {
        "verdict" => "partial", "blockers" => [reason], "required_to_close" => ids, "review_pending" => true
      }
    end
  end
end
