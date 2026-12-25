# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "time"
require_relative "assurance_sync"

module RailsFormal
  # Reconciles direct GitHub closes against the assurance ledger. The module is
  # deliberately reopen-only: it never closes an issue, and every write requires
  # an explicit, revision-bound approval. Planning is offline and is the default;
  # `apply` is a separate API used only by the CLI behind `--apply`.
  #
  # Platform permission limits are documented in `sync_gate.md`: GitHub does not
  # let a repository mechanically forbid a maintainer's direct close. The bot
  # detects unsupported closes, records an idempotent audit journal, and reopens
  # only when authorized. A human reopen is never overwritten.
  module AssuranceReconcile
    SCHEMA_VERSION = 1
    PLAN_KIND = "rails_formal_reconciliation_plan"
    JOURNAL_KIND = "rails_formal_reconciliation_journal_entry"
    MAX_REOPEN_ATTEMPTS = 3
    DEFAULT_REPOSITORY = AssuranceSync::DEFAULT_REPOSITORY

    class InvalidReconciliation < ArgumentError; end

    module_function

    def deep_dup(value)
      case value
      when Hash
        value.to_h { |key, item| [key, deep_dup(item)] }
      when Array
        value.map { |item| deep_dup(item) }
      else
        value
      end
    end

    # Builds a deterministic, offline reconciliation plan. It never mutates the
    # snapshot, the ledger, or GitHub. A CLOSED issue with insufficient evidence
    # becomes a non-executable action until an approval is supplied.
    def plan(snapshot:, catalog:, resolution:, audit:, contracts: nil, events: [],
             approvals: {}, now: Time.now.utc, max_age_hours: nil,
             expected_repository: DEFAULT_REPOSITORY)
      AssuranceSync.validate_snapshot!(
        snapshot, now: now, max_age_hours: max_age_hours,
        expected_repository: expected_repository
      )
      raise InvalidReconciliation, "contracts are required for reconciliation" unless contracts

      records = snapshot.fetch("issues").to_h { |record| [record.fetch("number"), record] }
      entries = resolution.fetch("issues")
      catalog_numbers = catalog.fetch("issues").map { |issue| issue.fetch("number") }
      sync = AssuranceSync.sync_blockers(
        snapshot: snapshot, catalog: catalog, resolution: resolution,
        contracts: contracts, audit: audit,
        now: now, max_age_hours: max_age_hours, expected_repository: expected_repository
      )
      conflicts, event_warnings = event_conflicts(
        events: events, snapshot: snapshot, catalog: catalog
      )
      warnings = event_warnings.dup
      actions = []
      untracked_closed = (records.keys - catalog_numbers).sort.select do |number|
        records.fetch(number)["state"] == "CLOSED"
      end
      untracked_closed.each do |number|
        warnings << "closed issue ##{number} is absent from the catalog; import before reconciliation"
      end

      issues = AssuranceSync.with_declared_dependencies(catalog.fetch("issues"), records, conflicts)
      by_number = issues.to_h { |item| [item.fetch("number"), item] }
      by_issue = sync.group_by { |message| AssuranceSync.blocker_issue(message) }
      issues.each do |issue|
        number = issue.fetch("number")
        record = records[number]
        unless record
          warnings << "issue ##{number} is missing from the snapshot; no reconciliation action is possible"
          next
        end
        entry = entries[number.to_s] || {}
        status = entry["status"]
        if record["state"] == "CLOSED"
          reasons = insufficient_closure_reasons(
            issue: issue, entry: entry, audit: audit, contracts: contracts,
            entries: entries, catalog_numbers: catalog_numbers
          )
          reasons.concat(by_issue.fetch(number, []))
          reasons.concat(AssuranceSync.dependency_evidence_blockers(issue, by_number, records, entries, audit, by_issue))
          reasons.uniq!
          if reasons.empty?
            next
          end
          approval = approval_for(approvals, number, record, now: now)
          action = {
            "action" => "reopen",
            "number" => number,
            "state" => "CLOSED",
            "node_id" => record["node_id"],
            "issue_revision" => record["revision"],
            "body_sha256" => record["body_sha256"],
            "ledger_status" => status,
            "reasons" => reasons,
            "approved" => !approval.nil?,
            "executable" => !approval.nil?,
            "approval" => approval,
            "idempotency_key" => idempotency_key(
              number: number, record: record, repository_id: snapshot["repository_id"],
              reasons: reasons
            ),
            "applied" => false
          }
          actions << action
          unless approval
            warnings << "closed issue ##{number} is not supported by the ledger; " \
                        "reopen requires explicit --approve approval"
          end
        elsif record["state"] == "OPEN" && status == "resolved"
          warnings << "open issue ##{number} is resolved in the ledger; " \
                      "the human reopen is preserved and must be re-audited (no automatic close)"
        end
      end

      executable = actions.select { |action| action["executable"] }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => PLAN_KIND,
        "generated_at" => now.utc.iso8601,
        "mode" => "dry_run",
        "repository" => snapshot["repository"],
        "repository_id" => snapshot["repository_id"],
        "captured_at" => snapshot["captured_at"],
        "pagination" => snapshot["pagination"],
        "actions" => actions,
        "untracked_closed" => untracked_closed,
        "conflicts" => conflicts,
        "warnings" => warnings,
        "summary" => {
          "closed_unsupported" => actions.length,
          "executable_reopens" => executable.length,
          "unapproved_reopens" => actions.length - executable.length,
          "conflicts" => conflicts.length,
          "warnings" => warnings.length,
          "close_actions" => 0
        }
      }
    end

    def insufficient_closure_reasons(issue:, entry:, audit:, contracts:, entries:, catalog_numbers:)
      number = issue.fetch("number")
      reasons = []
      status = entry["status"]
      unless status == "resolved"
        reasons << "ledger status is #{status.inspect}, not resolved"
      end
      ids = AssuranceSync.criterion_ids(issue)
      criteria = Array(entry["criteria"])
      if criteria.length != ids.length
        reasons << "resolution has #{criteria.length} statuses for #{ids.length} criteria"
      else
        incomplete = ids.each_index.reject do |index|
          AssuranceSync::COMPLETED_STATUSES.include?(criteria[index])
        end.map { |index| ids[index] }
        reasons << "incomplete criteria: #{incomplete.join(', ')}" unless incomplete.empty?
      end
      if contracts
        missing = ids - contracts.fetch("criteria").keys
        reasons << "criteria without contracts: #{missing.join(', ')}" unless missing.empty?
      end
      finding = (audit && audit.dig("issues", number.to_s)) || {}
      reasons << "independent review is pending" if finding["review_pending"]
      unless finding["verdict"] == "verified"
        reasons << "audit verdict is #{finding['verdict'].inspect}, not verified"
      end
      unless Array(finding["blockers"]).empty? && Array(finding["required_to_close"]).empty?
        reasons << "audit has open blockers or required-to-close items"
      end
      AssuranceSync.blocking_dependency_blockers(
        number, issue, entries, catalog_numbers
      ).each { |message| reasons << message }
      reasons
    end

    def approval_for(approvals, number, record, now:)
      approval = approvals[number] || approvals[number.to_s]
      return nil if approval.nil?
      unless approval.is_a?(Hash)
        raise InvalidReconciliation, "approval for issue ##{number} must be an object"
      end
      %w[approved_by approval reason].each do |field|
        value = approval[field]
        unless value.is_a?(String) && !value.strip.empty?
          raise InvalidReconciliation, "approval for issue ##{number} needs #{field}"
        end
      end
      if approval["issue_revision"] && approval["issue_revision"] != record["revision"]
        raise InvalidReconciliation,
              "approval for issue ##{number} is bound to a different issue revision"
      end
      if approval["expires_at"]
        begin
          expires = Time.iso8601(approval["expires_at"].to_s)
        rescue ArgumentError
          raise InvalidReconciliation, "approval for issue ##{number} has an invalid expires_at"
        end
        if now.utc >= expires.utc
          raise InvalidReconciliation, "approval for issue ##{number} expired at #{expires.iso8601}"
        end
      end
      {
        "approved_by" => approval["approved_by"],
        "approval" => approval["approval"],
        "reason" => approval["reason"],
        "issue_revision" => approval["issue_revision"] || record["revision"],
        "expires_at" => approval["expires_at"]
      }
    end

    def idempotency_key(number:, record:, repository_id:, reasons:)
      payload = {
        "action" => "reopen",
        "number" => number,
        "repository_id" => repository_id,
        "issue_revision" => record["revision"],
        "body_sha256" => record["body_sha256"],
        "reasons" => reasons.sort
      }
      Digest::SHA256.hexdigest(JSON.generate(payload))
    end

    # Duplicate and conflicting webhook/reconciliation events are rejected
    # rather than replayed. The final close/reopen event must also agree with
    # the snapshot that triggered the plan.
    def event_conflicts(events:, snapshot:, catalog: nil)
      events = Array(events)
      conflicts = []
      warnings = []
      seen = {}
      events.each do |event|
        unless event.is_a?(Hash) && event["id"].is_a?(String) && !event["id"].empty? &&
               event["event"].is_a?(String) && !event["event"].empty?
          conflicts << "event without an id or event kind"
          next
        end
        if seen.key?(event["id"])
          if seen[event["id"]] == event
            warnings << "duplicate event #{event['id']} ignored"
          else
            conflicts << "event id #{event['id']} was reused with a different payload"
          end
          next
        end
        seen[event["id"]] = event
      end

      records = snapshot.fetch("issues").to_h { |record| [record.fetch("number"), record] }
      catalog_numbers = catalog ? catalog.fetch("issues").map { |issue| issue.fetch("number") } : nil
      by_issue = Hash.new { |hash, key| hash[key] = [] }
      seen.each_value do |event|
        next unless %w[closed reopened].include?(event["event"])
        next unless event["issue"].is_a?(Integer)

        by_issue[event["issue"]] << event
      end
      by_issue.each do |number, issue_events|
        if catalog_numbers && !catalog_numbers.include?(number)
          warnings << "event for issue ##{number} is outside the catalog"
        end
        ordered = issue_events.sort_by { |event| event_time(event) }
        duplicate_sequence = ordered.each_cons(2).select do |left, right|
          left["event"] == right["event"] && left["issue_revision"] == right["issue_revision"]
        end
        duplicate_sequence.each do |left, right|
          conflicts << "issue ##{number} has two #{left['event']} events for revision " \
                       "#{left['issue_revision'].inspect} (#{left['id']}, #{right['id']})"
        end
        last = ordered.last
        next unless last

        record = records[number]
        unless record
          conflicts << "issue ##{number} has events but is absent from the snapshot"
          next
        end
        expected_state = last["event"] == "closed" ? "CLOSED" : "OPEN"
        if record["state"] != expected_state
          conflicts << "issue ##{number} final event says #{expected_state} but the snapshot says " \
                       "#{record['state']}; the event stream is stale or out of order"
        end
      end
      [conflicts, warnings]
    end

    def event_time(event)
      Time.iso8601(event["at"].to_s).utc
    rescue ArgumentError
      raise InvalidReconciliation, "event #{event['id'].inspect} has an invalid timestamp"
    end

    # Executes only approved reopen actions. Every write is preceded by an
    # idempotency and loop check and followed by a durable journal append. A
    # failed write is recorded and can be retried; a successful one is skipped
    # on replay. There is no close path.
    def apply(plan, writer:, journal_path:, approved_numbers:, reader: nil, now: nil,
              max_attempts: MAX_REOPEN_ATTEMPTS)
      raise InvalidReconciliation, "journal_path is required" if journal_path.to_s.strip.empty?
      raise InvalidReconciliation, "a writer callable is required" unless writer.respond_to?(:call)
      raise InvalidReconciliation, "resolve conflicting events before applying" unless plan["conflicts"] == []

      FileUtils.mkdir_p(File.dirname(journal_path))
      File.open("#{journal_path}.lock", "a") do |lock|
        raise InvalidReconciliation, "cannot lock reconciliation journal" unless lock.flock(File::LOCK_EX)

        apply_locked(plan, writer: writer, reader: reader, journal_path: journal_path, approved_numbers: approved_numbers,
                     now: now, max_attempts: max_attempts)
      end
    end

    def matching_issue?(issue, action, state)
      issue.is_a?(Hash) && !issue.key?("pull_request") &&
        issue["number"].eql?(action["number"]) && issue["state"].to_s.upcase == state &&
        issue["node_id"].is_a?(String) && !issue["node_id"].empty? && issue["node_id"] == action["node_id"] &&
        issue.key?("body") && AssuranceSync.body_sha256(issue["body"]) == action["body_sha256"]
    end

    def checked_reopen(plan, action, reader, writer, now)
      number = action.fetch("number")
      return "missing_reader" unless reader.respond_to?(:call)

      current = reader.call(number)
      return "repository_changed" unless current.is_a?(Hash) && plan["repository_id"].is_a?(String) &&
                                         !plan["repository_id"].empty? && current["repository_id"] == plan["repository_id"]
      return "issue_changed" unless matching_issue?(current, action, "CLOSED")

      record = AssuranceSync.snapshot_record(current)
      return "revision_changed" unless record["revision"] == action["issue_revision"] &&
                                       action.dig("approval", "issue_revision") == record["revision"]
      approval_for({ number => action.fetch("approval") }, number, record, now: now || Time.now.utc)
      expected_key = idempotency_key(number: number, record: record, repository_id: plan["repository_id"],
                                     reasons: action.fetch("reasons"))
      return "plan_changed" unless action["idempotency_key"] == expected_key

      response = writer.call(action)
      return "write_unconfirmed" unless response.is_a?(Hash) && response["ok"] == true &&
                                        matching_issue?(response["issue"], action, "OPEN")

      "reopened"
    rescue InvalidReconciliation
      "invalid_approval"
    rescue StandardError
      # API exceptions may include credentials or the issue body.
      "request_failed"
    end

    def apply_locked(plan, writer:, reader:, journal_path:, approved_numbers:, now:, max_attempts:)

      approved = approved_numbers.map(&:to_i).uniq
      journal = load_journal(journal_path)
      applied = journal.select { |entry| entry["result"] == "applied" }
                      .map { |entry| entry["idempotency_key"] }
      attempts = Hash.new(0)
      journal.each do |entry|
        attempts[entry["number"].to_i] += 1 if entry["action"] == "reopen"
      end

      results = []
      plan.fetch("actions").each do |action|
        next unless action["action"] == "reopen"

        number = action.fetch("number")
        unless approved.include?(number) && action["approved"] == true && action["executable"] == true
          results << result_for(action, "skipped_unapproved",
                                "explicit approval is required for issue ##{number}")
          next
        end
        key = action.fetch("idempotency_key")
        if applied.include?(key)
          results << result_for(action, "skipped_idempotent",
                                "this exact reopen was already applied")
          next
        end
        if attempts[number] >= max_attempts
          results << result_for(action, "skipped_loop_guard",
                                "reopen attempt limit #{max_attempts} reached for issue ##{number}")
          next
        end

        outcome = checked_reopen(plan, action, reader, writer, now)
        ok = outcome == "reopened"
        result = ok ? "applied" : "failed"
        entry = {
          "schema_version" => SCHEMA_VERSION,
          "kind" => JOURNAL_KIND,
          "recorded_at" => (now || Time.now.utc).utc.iso8601,
          "action" => "reopen",
          "number" => number,
          "idempotency_key" => key,
          "issue_revision" => action.dig("approval", "issue_revision"),
          "approved_by" => action.dig("approval", "approved_by"),
          "approval" => action.dig("approval", "approval"),
          "reasons" => action["reasons"],
          "result" => result,
          "response" => { "ok" => ok, "result" => outcome }
        }
        append_journal(journal_path, entry)
        attempts[number] += 1
        applied << key if ok
        results << result_for(action, result,
                              ok ? "issue ##{number} reopened" : "reopen failed for issue ##{number} (#{outcome})")
      end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_reconciliation_apply_result",
        "generated_at" => (now || Time.now.utc).utc.iso8601,
        "journal_path" => journal_path,
        "results" => results,
        "applied" => results.count { |item| item["result"] == "applied" },
        "failed" => results.count { |item| item["result"] == "failed" },
        "skipped" => results.count { |item| item["result"].to_s.start_with?("skipped") }
      }
    end
    private_class_method :apply_locked, :checked_reopen

    def result_for(action, result, message)
      {
        "number" => action["number"],
        "action" => action["action"],
        "idempotency_key" => action["idempotency_key"],
        "result" => result,
        "message" => message
      }
    end

    def load_journal(path)
      return [] unless File.file?(path)

      File.readlines(path, encoding: "utf-8").each_with_index.filter_map do |line, index|
        next if line.strip.empty?

        begin
          JSON.parse(line)
        rescue JSON::ParserError => error
          raise InvalidReconciliation, "journal #{path} line #{index + 1} is invalid JSON: #{error.message}"
        end
      end
    end

    def append_journal(path, entry)
      directory = File.dirname(path)
      FileUtils.mkdir_p(directory) unless directory.empty? || Dir.exist?(directory)
      File.open(path, "a", encoding: "utf-8") do |file|
        file.write(JSON.generate(entry) + "\n")
        file.flush
        file.fsync
      end
      path
    end

    def render_text(plan)
      lines = []
      lines << "reconciliation plan (#{plan['mode']}): #{plan.dig('summary', 'closed_unsupported')} " \
               "unsupported closed issue(s), #{plan.dig('summary', 'executable_reopens')} executable"
      lines << "repository: #{plan['repository']} captured: #{plan['captured_at']}"
      plan.fetch("actions").each do |action|
        state = action["executable"] ? "READY" : "APPROVAL REQUIRED"
        lines << "  #{state} reopen ##{action['number']} (#{action['ledger_status']})"
        action.fetch("reasons").each { |reason| lines << "    - #{reason}" }
      end
      plan.fetch("conflicts").each { |conflict| lines << "  CONFLICT: #{conflict}" }
      plan.fetch("warnings").each { |warning| lines << "  warning: #{warning}" }
      lines.join("\n")
    end
  end
end
