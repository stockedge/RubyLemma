# frozen_string_literal: true

require_relative "assurance_scope_review"

module RailsFormal
  module AssuranceMigrationDraft
    module_function

    R = AssuranceScopeReview
    S = AssuranceSync
    I = AssuranceImport

    # W84.4, RUNTIME-DESIGN-20261216-v1. This inventory is independent of
    # the Markdown parser and the candidate. Review amendments in both directions.
    RUNTIME_ISSUES = [84, 85, 95, 161, *(186..198)].freeze
    # W84.5: when #17's 2026-12-14 reopened body is in scope, keep the four
    # original IDs and require each appended acceptance condition to be present.
    REOPENED_SCOPE_IDS = {
      17 => %w[17.C1 17.C2 17.C3 17.C4 17.U1 17.U2 17.RF.17.C1].freeze
    }.freeze
    REOPENED_SCOPE_SINCE = Time.utc(2026, 12, 14)
    LEDGER_FILES = %w[issues.json resolution.json criterion_contracts.json audit_findings.json].freeze
    HISTORY_KIND = "rails_formal_source_ledger_history"

    # Keep a digest for each source document and each decision-bearing record.
    # The values themselves remain in `previous`, outside the active candidate.
    # Digests detect accidental or partial edits and do not claim authenticity.
    def history_manifest(previous, ledger_sha256:, checkout_head:, snapshot_sha256:)
      raise ArgumentError, "unexpected source ledger set" unless previous.keys.sort == LEDGER_FILES.sort

      documents = previous.to_h do |name, document|
        [name, Digest::SHA256.hexdigest(JSON.generate(document))]
      end
      records = {
        "issues.json" => {
          "issues" => digest_records(previous.fetch("issues.json").fetch("issues"), "number"),
          "untracked_issue_allowlist" => Digest::SHA256.hexdigest(
            JSON.generate(previous.fetch("issues.json").fetch("untracked_issue_allowlist"))
          )
        },
        "resolution.json" => {
          "issues" => digest_map(previous.fetch("resolution.json").fetch("issues"))
        },
        "criterion_contracts.json" => {
          "criteria" => digest_map(previous.fetch("criterion_contracts.json").fetch("criteria")),
          "changes" => digest_array(previous.fetch("criterion_contracts.json").fetch("changes", [])),
          "pending_contracts" => digest_map(previous.fetch("criterion_contracts.json").fetch("pending_contracts", {}))
        },
        "audit_findings.json" => {
          "issues" => digest_map(previous.fetch("audit_findings.json").fetch("issues"))
        }
      }

      {
        "kind" => HISTORY_KIND, "close_allowed" => false,
        "checkout_head" => checkout_head, "snapshot_sha256" => snapshot_sha256,
        "source_ledger_sha256" => ledger_sha256,
        "document_sha256" => documents, "record_sha256" => records
      }
    end

    def digest_records(rows, key)
      raise ArgumentError, "historical rows must be an array" unless rows.is_a?(Array)

      digest_map(rows.to_h { |row| [row.fetch(key).to_s, row] })
    end

    def digest_map(records)
      raise ArgumentError, "historical records must be an object" unless records.is_a?(Hash)

      records.to_h { |key, value| [key.to_s, Digest::SHA256.hexdigest(JSON.generate(value))] }
    end

    def digest_array(records)
      raise ArgumentError, "historical records must be an array" unless records.is_a?(Array)

      records.map { |record| Digest::SHA256.hexdigest(JSON.generate(record)) }
    end

    def trusted_source_bytes(root, checkout_head, name)
      raise ArgumentError, "invalid source checkout head" unless checkout_head.is_a?(String) && checkout_head.match?(/\A[0-9a-f]{40}\z/)
      raise ArgumentError, "unknown source ledger #{name}" unless LEDGER_FILES.include?(name)

      project_root = File.expand_path("../..", root)
      resolved, _, status = Open3.capture3(CheckoutGit::ENVIRONMENT, "git", "rev-parse", "--verify",
                                           "#{checkout_head}^{commit}", chdir: project_root)
      raise ArgumentError, "source checkout is unavailable" unless status.success? && resolved.strip == checkout_head

      relative = "rails_formal/assurance/#{name}"
      bytes, _, blob_status = Open3.capture3(CheckoutGit::ENVIRONMENT, "git", "show",
                                             "#{checkout_head}:#{relative}", chdir: project_root, binmode: true)
      raise ArgumentError, "source ledger blob is unavailable: #{name}" unless blob_status.success?

      bytes
    end

    # Reconstruct the source documents only after validating every source file,
    # document, and decision-bearing record digest. This returns data for review
    # and never writes it into an active ledger.
    # `expected_checkout_head` must come from the caller's trusted base
    # checkout, not be copied from an untrusted draft. Returned values are the
    # exact Git blob bytes so restoration is byte-for-byte, not reserialized.
    def restore_previous(result, expected_checkout_head:, root: R::ROOT)
      history = result.fetch("preserved_history")
      raise ArgumentError, "invalid source ledger history" unless history.is_a?(Hash) &&
        history.fetch("kind") == HISTORY_KIND && history.fetch("close_allowed") == false &&
        expected_checkout_head == result.fetch("checkout_head") &&
        history.fetch("checkout_head") == expected_checkout_head &&
        history.fetch("snapshot_sha256") == result.fetch("snapshot_sha256") &&
        history.fetch("source_ledger_sha256") == result.fetch("ledger_sha256")

      previous = result.fetch("previous")
      raise ArgumentError, "unexpected source ledger set" unless previous.is_a?(Hash) &&
        previous.keys.sort == LEDGER_FILES.sort

      source_digests = history.fetch("source_ledger_sha256")
      documents = history.fetch("document_sha256")
      records = history.fetch("record_sha256")
      expected = history_manifest(previous, ledger_sha256: source_digests,
                                  checkout_head: history.fetch("checkout_head"),
                                  snapshot_sha256: history.fetch("snapshot_sha256"))
      unless documents == expected.fetch("document_sha256") && records == expected.fetch("record_sha256")
        raise ArgumentError, "source ledger history digest mismatch"
      end
      LEDGER_FILES.each do |name|
        bytes = trusted_source_bytes(root, expected_checkout_head, name)
        digest = Digest::SHA256.hexdigest(bytes)
        raise ArgumentError, "source Git blob digest mismatch for #{name}" unless digest == source_digests.fetch(name)

        source_document = JSON.parse(bytes)
        raise ArgumentError, "source Git blob document mismatch for #{name}" unless source_document == previous.fetch(name)
      end

      LEDGER_FILES.to_h { |name| [name, trusted_source_bytes(root, expected_checkout_head, name)] }
    rescue KeyError, TypeError => error
      raise ArgumentError, "invalid source ledger history: #{error.message}"
    end

    def runtime_ids(number)
      base = case number
             when 84 then (1..9).map { |n| "SYNC.C#{n}" } + %w[U1 U2 DF.84.WG1 E18.84.1]
             when 85 then (1..81).map { |n| "C#{n}" } + %w[U1 U2 DF.85.C1 DF.85.WG1]
             when 95
               (1..7).map { |n| "C#{n}" } + %w[U1 U2] + (1..6).map { |n| "DF.95.C#{n}" } +
                 %w[DF.95.WG1 DF.95.WG2 RF.95.C1]
             when 161 then (1..7).map { |n| "USAP.E#{n}" } + %w[DF.161.C1 DF.161.WG1 RF.161.C1]
             when 186..198
               (1..(number == 198 ? 4 : 5)).map { |n| "C#{n}" }
             else raise ArgumentError, "outside runtime design scope"
             end
      if [186, 188, 191, 193, 196, 197].include?(number)
        base.concat(["DF.#{number}.C1", "DF.#{number}.WG1"])
      end
      base << "RF.190.C1" if number == 190
      base.concat(%w[GAP.191.1 GAP.191.2 E18.191.1]) if number == 191
      base << "DF.192.WG1" if number == 192
      base.concat(%w[GAP.198.1 GAP.198.2 GAP.198.3 E18.198.1]) if number == 198
      last = { 85 => 101, 186 => 103 }.fetch(number, 102)
      (base + (101..last).map { |n| "G#{n}" }).map { |suffix| "#{number}.#{suffix}" }
    end

    def verify_runtime_inventory!(records, candidate)
      entries = candidate.fetch("issues").fetch("issues").to_h { |row| [row.fetch("number"), row] }
      RUNTIME_ISSUES.each do |number|
        record = records[number]
        entry = entries[number]
        raise S::InvalidSnapshot, "missing runtime design issue ##{number}" unless record && entry

        expected = runtime_ids(number)
        req = entry.fetch("requirements")
        parsed = S.parse_conditions(number, record.fetch("body"))
        [parsed.map { |c| c.fetch("id") }, entry.fetch("criterion_ids"),
         req.fetch("criteria").map { |c| c.fetch("id") }].each do |ids|
          next if ids.tally == expected.tally

          duplicates = ids.tally.select { |_, count| count > 1 }.keys
          raise S::InvalidSnapshot, "runtime inventory ##{number}: missing #{expected - ids}, " \
                                    "unexpected #{ids - expected}, duplicates #{duplicates}"
        end
        actual = req.fetch("criteria").to_h { |c| [c.fetch("id"), c.fetch("normalized_sha256")] }
        unless req.fetch("body_sha256") == S.body_sha256(record.fetch("body")) &&
               req.fetch("issue_revision") == record.fetch("revision") &&
               parsed.all? { |c| actual.fetch(c.fetch("id")) == c.fetch("normalized_sha256") }
          raise S::InvalidSnapshot, "stale runtime inventory ##{number}"
        end
      end
    end

    def verify_reopened_scope_inventory!(records, candidate)
      entries = candidate.fetch("issues").fetch("issues").to_h { |row| [row.fetch("number"), row] }
      REOPENED_SCOPE_IDS.each do |number, expected|
        record = records.fetch(number)
        updated_at = Time.iso8601(record.fetch("revision").split("@", 2).last)
        next if updated_at < REOPENED_SCOPE_SINCE

        entry = entries.fetch(number)
        requirements = entry.fetch("requirements")
        parsed = S.parse_conditions(number, record.fetch("body"), known: requirements.fetch("criteria"))
        id_sets = [parsed.map { |criterion| criterion.fetch("id") }, entry.fetch("criterion_ids"),
                   requirements.fetch("criteria").map { |criterion| criterion.fetch("id") }]
        id_sets.each do |ids|
          next if ids.tally == expected.tally

          duplicates = ids.tally.select { |_, count| count > 1 }.keys
          raise S::InvalidSnapshot, "reopened issue ##{number}: missing #{expected - ids}, " \
                                    "unexpected #{ids - expected}, duplicates #{duplicates}"
        end
        unless requirements.fetch("body_sha256") == record.fetch("body_sha256") &&
               requirements.fetch("issue_revision") == record.fetch("revision")
          raise S::InvalidSnapshot, "stale reopened scope for ##{number}"
        end
      end
    end

    # Independently reconcile every migration candidate against the source
    # snapshot and pinned historical ledger. Current requirements must be
    # fully parsed; removed historical IDs and claims from old execution
    # decisions cannot survive into the unapproved candidate. Existing
    # contracts remain active only when the normalized condition is unchanged.
    def verify_scope_reconciliation!(snapshot, previous, candidate)
      unique_numbers = lambda do |rows, source|
        numbers = rows.map { |row| row.fetch("number") }
        duplicates = numbers.tally.select { |_number, count| count > 1 }.keys
        unless duplicates.empty?
          raise S::InvalidSnapshot, "migration scope reconciliation: duplicate issue numbers in #{source}: #{duplicates}"
        end
        numbers
      end
      record_rows = snapshot.fetch("issues")
      record_numbers = unique_numbers.call(record_rows, "snapshot")
      old_rows = previous.fetch("issues.json").fetch("issues")
      unique_numbers.call(old_rows, "historical ledger")
      candidate_rows = candidate.fetch("issues").fetch("issues")
      candidate_numbers = unique_numbers.call(candidate_rows, "candidate")
      records = record_rows.to_h { |record| [record.fetch("number"), record] }
      old_issues = old_rows.to_h do |issue|
        [issue.fetch("number"), issue]
      end
      current_issues = candidate_rows.to_h do |issue|
        [issue.fetch("number"), issue]
      end
      unless candidate_numbers.sort == record_numbers.sort
        raise S::InvalidSnapshot, "migration scope reconciliation: candidate issue set differs from snapshot"
      end

      decisions = candidate.fetch("resolution").fetch("issues")
      findings = candidate.fetch("audit_findings").fetch("issues")
      expected_decision_keys = record_numbers.map(&:to_s).sort
      unless decisions.keys.sort == expected_decision_keys && findings.keys.sort == expected_decision_keys
        raise S::InvalidSnapshot, "migration scope reconciliation: orphaned or missing decisions/audit findings"
      end
      contract_doc = candidate.fetch("criterion_contracts")
      active_contracts = contract_doc.fetch("criteria")
      pending_contracts = contract_doc.fetch("pending_contracts")
      overlapping_contracts = active_contracts.keys & pending_contracts.keys
      unless overlapping_contracts.empty?
        raise S::InvalidSnapshot, "migration scope reconciliation: contract is both active and pending #{overlapping_contracts}"
      end
      expected_contract_ids = []

      records.each do |number, record|
        old_issue = old_issues[number]
        known = old_issue ? old_issue.dig("requirements", "criteria") : []
        parsed = S.parse_conditions(number, record.fetch("body"), known: known)
        ids = parsed.map { |criterion| criterion.fetch("id") }
        duplicates = ids.tally.select { |_id, count| count > 1 }.keys
        unless duplicates.empty?
          raise S::InvalidSnapshot, "migration scope reconciliation ##{number}: duplicate criteria #{duplicates}"
        end

        if old_issue
          lost = S.criterion_ids(old_issue) - ids
          unless lost.empty?
            raise S::InvalidSnapshot, "migration scope reconciliation ##{number}: lost historical criteria #{lost}"
          end
        end

        current_issue = current_issues.fetch(number)
        requirements = current_issue.fetch("requirements")
        current_ids = S.criterion_ids(current_issue)
        expected_contract_ids.concat(ids)
        current_criteria = requirements.fetch("criteria")
        expected_conditions = parsed.map do |criterion|
          criterion.slice("id", "body_id", "normalized_sha256", "depends_on", "mandatory")
        end
        actual_conditions = current_criteria.map do |criterion|
          criterion.slice("id", "body_id", "normalized_sha256", "depends_on", "mandatory")
        end
        unless current_ids == ids && current_issue.fetch("acceptance_criteria") == parsed.map { |criterion| criterion.fetch("text") } &&
               actual_conditions == expected_conditions &&
               requirements.fetch("body_sha256") == record.fetch("body_sha256") &&
               requirements.fetch("issue_revision") == record.fetch("revision")
          raise S::InvalidSnapshot, "migration scope reconciliation ##{number}: candidate requirements do not match parsed snapshot"
        end

        old_criteria = old_issue ? old_issue.dig("requirements", "criteria").to_h do |criterion|
          [criterion.fetch("id"), criterion]
        end : {}
        parsed.each do |criterion|
          id = criterion.fetch("id")
          digest = criterion.fetch("normalized_sha256")
          historical = old_criteria[id]
          unchanged = historical && historical.fetch("normalized_sha256") == digest
          active = active_contracts[id]
          pending = pending_contracts[id]
          if unchanged && active
            unless active.fetch("normalized_sha256") == digest && pending.nil?
              raise S::InvalidSnapshot, "migration scope reconciliation ##{number}: contract claim mismatch for #{id}"
            end
          elsif active || !pending || pending.fetch("status") != "requires_independent_contract" ||
                pending.fetch("normalized_sha256") != digest
            raise S::InvalidSnapshot, "migration scope reconciliation ##{number}: changed or new criterion #{id} is not pending"
          end
        end

        decision = decisions.fetch(number.to_s)
        expected_empty_evidence = ids.map { [] }
        unless decision.fetch("status") == "open" && decision.fetch("criteria") == ["not_run"] * ids.length &&
               decision.fetch("criterion_evidence") == expected_empty_evidence && decision.fetch("evidence").empty?
          raise S::InvalidSnapshot, "migration scope reconciliation ##{number}: candidate retained historical completion or evidence"
        end
        finding = findings.fetch(number.to_s)
        unless finding.fetch("verdict") == "partial" && finding.fetch("review_pending") == true &&
               finding.fetch("required_to_close") == ids
          raise S::InvalidSnapshot, "migration scope reconciliation ##{number}: candidate retained a historical audit claim"
        end
      end
      actual_contract_ids = active_contracts.keys + pending_contracts.keys
      unless actual_contract_ids.uniq.sort == expected_contract_ids.uniq.sort
        missing = expected_contract_ids.uniq - actual_contract_ids
        orphaned = actual_contract_ids.uniq - expected_contract_ids.uniq
        raise S::InvalidSnapshot, "migration scope reconciliation: contract coverage mismatch; missing #{missing}, orphaned #{orphaned}"
      end
      true
    rescue KeyError, TypeError => error
      raise S::InvalidSnapshot, "migration scope reconciliation: malformed candidate: #{error.message}"
    end

    # Report closed snapshot issues whose candidate ledger is still incomplete.
    # This lives only in the unapproved draft envelope; it is never written to
    # resolution.json or the snapshot's closure_pending field.
    def closed_issue_reconciliation_diagnostics(snapshot, candidate)
      issue_rows = candidate.fetch("issues").fetch("issues").to_h do |issue|
        [issue.fetch("number"), issue]
      end
      decisions = candidate.fetch("resolution").fetch("issues")
      snapshot.fetch("issues").filter_map do |record|
        next unless record.fetch("state") == "CLOSED"

        number = record.fetch("number")
        decision = decisions[number.to_s]
        ledger_status = decision ? decision.fetch("status") : "missing"
        next if ledger_status == "resolved"

        criterion_ids = Array(issue_rows.dig(number, "criterion_ids"))
        statuses = decision ? decision.fetch("criteria") : []
        incomplete = criterion_ids.each_with_index.filter_map do |id, index|
          status = statuses[index]
          next if S::COMPLETED_STATUSES.include?(status)

          { "id" => id, "status" => status || "missing" }
        end
        {
          "issue_number" => number,
          "reason" => "snapshot_closed_candidate_not_resolved",
          "source_snapshot" => {
            "repository_id" => snapshot.fetch("repository_id"),
            "revision" => record.fetch("revision"),
            "state" => record.fetch("state"),
            "body_sha256" => record.fetch("body_sha256")
          },
          "ledger_status" => ledger_status,
          "incomplete_criteria" => incomplete,
          "diagnostic_only" => true,
          "review_required" => true,
          "reviewed_exception_present" => false,
          "approval_present" => false,
          "gate_effect" => "none"
        }
      end
    end

    def build(snapshot, review, now: Time.now.utc)
      fresh = R.build(snapshot, :migration, now: now)
      raise ArgumentError, "stale or altered migration review" unless JSON.parse(JSON.generate(fresh)) == review

      previous = fresh.fetch(:ledger_sha256).to_h do |name, digest|
        bytes = File.binread(File.join(R::ROOT, name))
        raise ArgumentError, "ledger changed: #{name}" unless Digest::SHA256.hexdigest(bytes) == digest
        source_bytes = trusted_source_bytes(R::ROOT, fresh.fetch(:checkout_head), name)
        unless Digest::SHA256.hexdigest(source_bytes) == digest && JSON.parse(source_bytes) == JSON.parse(bytes)
          raise ArgumentError, "ledger is not the pinned checkout blob: #{name}"
        end

        [name, JSON.parse(bytes)]
      end
      docs = JSON.parse(JSON.generate(previous))
      catalog = docs.fetch("issues.json")
      resolution = docs.fetch("resolution.json")
      contracts = docs.fetch("criterion_contracts.json")
      audit = docs.fetch("audit_findings.json")
      pending = contracts["pending_contracts"] ||= {}
      records = snapshot.fetch("issues").to_h { |r| [r.fetch("number"), r] }
      rows = fresh.fetch(:issues).to_h { |r| [r.fetch(:number), r] }
      catalog.fetch("issues").each do |issue|
        number = issue.fetch("number")
        record = records.fetch(number)
        row = rows.fetch(number)
        req = issue.fetch("requirements")
        criteria = S.parse_conditions(number, record.fetch("body"), known: req.fetch("criteria"))
        ids = criteria.map { |c| c.fetch("id") }
        if ids.empty? || !(S.criterion_ids(issue) - ids).empty?
          raise ArgumentError, "missing or removed criteria for ##{number}"
        end

        req.merge!("criteria" => criteria, "body_sha256" => record.fetch("body_sha256"),
                   "issue_revision" => record.fetch("revision"), "captured_at" => snapshot.fetch("captured_at"))
        issue.merge!("title" => record.fetch("title"), "criterion_ids" => ids,
                     "acceptance_criteria" => criteria.map { |c| c.fetch("text") })
        row.fetch(:contract_requests).each do |id, request|
          contracts.fetch("criteria").delete(id)
          pending[id] = request.merge("status" => "requires_independent_contract")
        end
        I.clear_decision(number, ids, resolution, audit, "Unapproved migration: independent review and execution required")
      end
      index = S.dependency_aliases(records.values)
      blockers = records.values.filter_map do |record|
        number = record.fetch("number")
        parsed = S.parse_conditions(number, record.fetch("body"), known: [])
        begin
          S.declared_dependencies(record, parsed, index)
          nil
        rescue S::InvalidSnapshot => e
          "##{number}: #{e.message}"
        end
      end
      raise S::InvalidSnapshot, blockers.join("\n") unless blockers.empty?

      candidate = I.build(snapshot: snapshot, catalog: catalog, resolution: resolution,
                          contracts: contracts, audit: audit, now: now)
      verify_scope_reconciliation!(snapshot, previous, candidate)
      # Historical replays use their original review clock. A backdated
      # capture alone cannot disable the current inventory check.
      verify_runtime_inventory!(records, candidate) if now >= Time.utc(2026, 12, 16)
      verify_reopened_scope_inventory!(records, candidate)
      unless fresh.fetch(:checkout_head) == R.checkout_head && fresh.fetch(:ledger_sha256) == R.ledger_digests
        raise ArgumentError, "checkout or ledger changed during migration"
      end

      ledger_sha256 = fresh.fetch(:ledger_sha256)
      snapshot_sha256 = fresh.fetch(:snapshot_sha256)
      checkout_head = fresh.fetch(:checkout_head)
      { "kind" => "unapproved_migration_draft", "close_allowed" => false,
        "checkout_head" => checkout_head, "snapshot_sha256" => snapshot_sha256,
        "ledger_sha256" => ledger_sha256, "previous" => previous,
        "preserved_history" => history_manifest(previous, ledger_sha256: ledger_sha256,
                                                checkout_head: checkout_head, snapshot_sha256: snapshot_sha256),
        "candidate" => candidate,
        "closed_issue_reconciliation_diagnostics" => closed_issue_reconciliation_diagnostics(snapshot, candidate) }
    end

    def write(path, result)
      data = JSON.generate(result)
      File.open(path, "wbx", 0o600) { |file| file.write(data) }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    draft = RailsFormal::AssuranceMigrationDraft
    if ARGV.first == "restore-history"
      raise ArgumentError, "usage: ruby tools/assurance_migration_draft.rb restore-history DRAFT EXPECTED_HEAD EXISTING_EXTERNAL_DIR" unless ARGV.size == 4

      result = RailsFormal::AssuranceSync.catalog_file(ARGV.fetch(1))
      output_dir = File.realpath(ARGV.fetch(3))
      repo_root = File.realpath(File.expand_path("../..", draft::R::ROOT))
      if output_dir == repo_root || output_dir.start_with?(repo_root + File::SEPARATOR)
        raise ArgumentError, "history restore output must be outside the repository"
      end
      restored = draft.restore_previous(result, expected_checkout_head: ARGV.fetch(2))
      collisions = restored.keys.select { |name| File.exist?(File.join(output_dir, name)) || File.symlink?(File.join(output_dir, name)) }
      raise ArgumentError, "history restore output already exists: #{collisions.join(', ')}" unless collisions.empty?

      restored.each do |name, bytes|
        File.open(File.join(output_dir, name), "wbx", 0o600) { |file| file.write(bytes) }
      end
      puts JSON.generate("kind" => "restored_source_ledger_history", "close_allowed" => false,
                         "checkout_head" => ARGV.fetch(2),
                         "files" => restored.transform_values { |bytes| Digest::SHA256.hexdigest(bytes) })
      exit 0
    end

    raise ArgumentError, "usage: ruby tools/assurance_migration_draft.rb SNAPSHOT REVIEW NEW_FILE" unless ARGV.size == 3

    result = draft.build(*ARGV.first(2).map { |path| RailsFormal::AssuranceSync.catalog_file(path) })
    draft.write(ARGV.last, result)
    puts JSON.generate(result.dig("candidate", "import_review"))
  rescue ArgumentError, KeyError, SystemCallError, JSON::ParserError, RailsFormal::AssuranceSync::InvalidSnapshot => e
    warn "migration draft: #{e.message}"
    exit 2
  end
end
