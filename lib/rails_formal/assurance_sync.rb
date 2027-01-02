# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "time"
require_relative "assurance"

module RailsFormal
  # Reads, validates, and compares the checked-in GitHub issue snapshot with the
  # assurance catalog. The snapshot is the only network-derived input: tests use
  # checked-in or temporary fixtures, and the CLI refreshes it explicitly with
  # `gh api`.
  #
  # The comparison is deliberately fail-closed. An API error, a missing page, a
  # missing issue, a body/revision change, a new checkbox condition, or an
  # unparseable requirement list is a blocker, never an empty successful set.
  module AssuranceSync
    SNAPSHOT_SCHEMA_VERSION = 2
    SNAPSHOT_KIND = "rails_formal_github_issue_state_snapshot"
    DEFAULT_REPOSITORY = "stockedge/RubyLemma-private"
    DEFAULT_MAX_AGE_HOURS = 168
    COMPLETED_STATUSES = %w[proved model_checked tested translation_validated documented_boundary].freeze
    REQUIRED_SNAPSHOT_FIELDS = %w[
      number state title body body_sha256 updated_at url labels revision
    ].freeze
    REVIEW_TITLE = /\[review\]/i
    CRITERION_HEADING = /受入条件|受け入れ条件|Definition of Done|\A共通Closeゲート\z/i
    NON_REQUIREMENT_HEADING = /追加|再監査|再Close|同期ゲート|作業一覧/
    BULLET = /\A\s*-\s*\[[ xX]\]\s*(.*)\z/
    EXPLICIT_ISSUE_ID = /\A(\d+)\.((?:R|G|S)\d+)\b/
    EXPLICIT_ADDITIONAL_ID = /\A(?:USAP\.)?(\d+)\.((?:U|A)\d+)\b/
    NAMESPACED_ISSUE_ID = /\A(GAP|E18|AXON|DF|RF)\.(\d+)\.((?:[A-Z]*\d+)(?:\.\d+)*)(?=\s|\z)/
    LANGUAGE_ISSUE_ID = /\ALANG(\d+)\.(U\d+)(?=\s|\z)/
    USAP_LOCAL_ID = /\AUSAP\.([A-Z]+\d+(?:\.\d+)*)(?=\s|\z)/
    SYNC_ID = /\ASYNC\.(C\d+)\b/
    ISSUE_REF = /\A#(\d+)\s+/
    HASH_PATTERN = /\A[0-9a-f]{64}\z/

    class InvalidSnapshot < ArgumentError; end

    module_function

    def catalog_file(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    end

    # GitHub bodies use CRLF on some clients. All identity checks use this
    # normalization so a line-ending change alone cannot invalidate evidence.
    def normalize_body(body)
      body.to_s.gsub("\r\n", "\n").gsub(/\r/, "\n")
          .lines.map { |line| line.sub(/[ \t]+$/, "") }.join
    end

    def body_sha256(body)
      Digest::SHA256.hexdigest(normalize_body(body))
    end

    def condition_sha256(text)
      Digest::SHA256.hexdigest(normalize_body(text).strip)
    end

    # Parses the current issue body into a stable requirement set. It accepts
    # the original acceptance-criteria lists, explicit `<issue>.R/G/S` reopen
    # conditions, `SYNC.C<n>` synchronization gates, and the epic's work-item
    # checklist. Anything else that looks like a requirement and cannot be
    # classified is an error: an ambiguous parse never counts as complete.
    #
    # Original criteria have no stable identifier in the GitHub body. When the
    # caller supplies the checked-in requirement set, unchanged statements are
    # matched by normalized text first, so moving a bullet within the list does
    # not change its criterion ID. Changed statements fall back to their former
    # position, additions receive the next free `C<n>`, and deletions leave the
    # known ID unmatched for the caller to report.
    def parse_conditions(number, body, known: nil)
      conditions = []
      explicit_seen = {}
      in_original = false
      original_level = nil
      current = nil

      flush = lambda do
        if current
          statement = current.delete("_statement")
          current["normalized_sha256"] = condition_sha256(statement)
          # Leading issue numbers are excluded from the historic text hash.
          # Bind them independently, including references in continuation lines.
          current["depends_on"] = issue_references([current["text"], statement].join("\n")) - [number]
          conditions << current
          current = nil
        end
      end

      normalize_body(body).each_line do |raw|
        line = raw.chomp
        heading = line.match(/\A(\#{1,6})\s+(.*)\z/)
        if heading
          flush.call
          level = heading[1].length
          title = heading[2].strip
          in_original = false if original_level && level <= original_level
          if title.match?(CRITERION_HEADING) && !title.match?(NON_REQUIREMENT_HEADING)
            in_original = true
            original_level = level
          end
          next
        end

        bullet = line.match(BULLET)
        unless bullet
          if current && !line.strip.empty? && line.strip != "---"
            current["_statement"] << "\n#{line.strip}"
          end
          next
        end

        flush.call
        content = bullet[1].strip
        current = condition_from_bullet(number, content, in_original)
        next if current["id"].nil?

        if explicit_seen.key?(current["id"])
          raise InvalidSnapshot, "issue ##{number}: duplicate criterion id #{current['id']} in the issue body"
        end
        explicit_seen[current["id"]] = true
      end
      flush.call
      assign_automatic_ids!(number, conditions, known)
      conditions
    end

    def condition_from_bullet(number, content, in_original)
      if (match = content.match(EXPLICIT_ISSUE_ID))
        owner = match[1].to_i
        unless owner == number
          raise InvalidSnapshot,
                "issue ##{number}: condition #{match[2]} is prefixed with issue ##{owner}"
        end
        body_id = match[2]
        source = explicit_source(body_id)
        id = "#{number}.#{body_id}"
      elsif (match = content.match(EXPLICIT_ADDITIONAL_ID))
        owner = match[1].to_i
        unless owner == number
          raise InvalidSnapshot,
                "issue ##{number}: condition #{match[2]} is prefixed with issue ##{owner}"
        end
        body_id = match[2]
        source = "additional"
        id = "#{number}.#{body_id}"
      elsif (match = content.match(NAMESPACED_ISSUE_ID))
        namespace, owner, suffix = match.captures
        unless owner.to_i == number
          raise InvalidSnapshot,
                "issue ##{number}: condition #{namespace}.#{suffix} is prefixed with issue ##{owner}"
        end
        body_id = "#{namespace}.#{owner}.#{suffix}"
        source = "additional"
        id = "#{number}.#{body_id}"
      elsif (match = content.match(LANGUAGE_ISSUE_ID))
        owner, suffix = match.captures
        unless owner.to_i == number
          raise InvalidSnapshot,
                "issue ##{number}: condition LANG#{owner}.#{suffix} is prefixed with issue ##{owner}"
        end
        body_id = "LANG#{owner}.#{suffix}"
        source = "additional"
        id = "#{number}.#{body_id}"
      elsif (match = content.match(USAP_LOCAL_ID))
        body_id = "USAP.#{match[1]}"
        source = "additional"
        id = "#{number}.#{body_id}"
      elsif (match = content.match(SYNC_ID))
        body_id = "SYNC.#{match[1]}"
        source = "sync"
        id = "#{number}.#{body_id}"
      elsif content.match?(ISSUE_REF) || in_original
        body_id = nil
        source = in_original ? "original" : "work_item"
        id = nil
      else
        raise InvalidSnapshot,
              "issue ##{number}: unparsed checkbox condition #{content.inspect}"
      end

      statement = statement_text(content, number)
      {
        "id" => id,
        "body_id" => body_id,
        "text" => content,
        "source" => source,
        "kind" => body_id.to_s.start_with?("SYNC.") ? "sync_gate" : source,
        "mandatory" => true,
        "normalized_sha256" => nil,
        "_statement" => statement
      }
    end

    def assign_automatic_ids!(number, conditions, known)
      automatic = conditions.select { |condition| condition["id"].nil? }
      return conditions if automatic.empty?

      hashes = automatic.map { |condition| condition["normalized_sha256"] }
      duplicates = hashes.tally.select { |_hash, count| count > 1 }.keys
      unless duplicates.empty?
        raise InvalidSnapshot,
              "issue ##{number}: duplicate automatic criterion text cannot be assigned stable IDs"
      end

      known_automatic = Array(known).select do |condition|
        condition["body_id"].to_s.match?(/\AC\d+\z/) &&
          %w[original work_item].include?(condition["source"].to_s)
      end
      if known_automatic.empty?
        automatic.each_with_index do |condition, index|
          assign_criterion_id!(number, condition, "C#{index + 1}")
        end
        return conditions
      end

      used = conditions.reject { |condition| condition["id"].nil? }.map { |condition| condition["id"] }
      by_hash = {}
      known_automatic.each do |condition|
        (by_hash[condition["normalized_sha256"]] ||= []) << condition
      end
      matched = {}
      unmatched = []
      automatic.each do |condition|
        candidates = Array(by_hash[condition["normalized_sha256"]]).reject do |candidate|
          matched[candidate["id"]] || used.include?(candidate["id"])
        end
        if candidates.length > 1
          raise InvalidSnapshot,
                "issue ##{number}: several checked-in criteria have the same normalized text; " \
                "the condition cannot be assigned a stable ID"
        end
        if candidates.length == 1
          candidate = candidates.first
          assign_criterion_id!(number, condition, candidate["body_id"])
          used << condition["id"]
          matched[candidate["id"]] = true
        else
          unmatched << condition
        end
      end

      leftover = known_automatic.reject { |condition| matched[condition["id"]] || used.include?(condition["id"]) }
      unmatched.each do |condition|
        candidate = leftover.shift
        next unless candidate

        assign_criterion_id!(number, condition, candidate["body_id"])
        used << condition["id"]
        matched[candidate["id"]] = true
      end

      highest = known_automatic.map { |condition| condition["body_id"][/\d+/].to_i }.max || conditions.length
      next_index = highest + 1
      unmatched.each do |condition|
        next unless condition["id"].nil?

        loop do
          candidate = "C#{next_index}"
          next_index += 1
          next if used.include?("#{number}.#{candidate}")

          assign_criterion_id!(number, condition, candidate)
          used << condition["id"]
          break
        end
      end

      ids = conditions.map { |condition| condition["id"] }
      duplicate_ids = ids.tally.select { |_id, count| count > 1 }.keys
      unless duplicate_ids.empty?
        raise InvalidSnapshot,
              "issue ##{number}: duplicate criterion id #{duplicate_ids.join(', ')} in the issue body"
      end
      conditions
    end

    def assign_criterion_id!(number, condition, body_id)
      condition["body_id"] = body_id
      condition["id"] = "#{number}.#{body_id}"
    end

    def explicit_source(body_id)
      case body_id
      when /\AR/ then "reopen"
      when /\AG/ then "gate"
      when /\AS/ then "sync_gate"
      else "additional"
      end
    end

    def issue_references(text)
      text.scan(/#(\d+)(?:[ \t]*[-–—][ \t]*#(\d+))?/).flat_map do |first, last|
        lo = first.to_i
        hi = (last || first).to_i
        raise InvalidSnapshot, "invalid issue range ##{lo}–##{hi}" unless lo.positive? && (hi - lo).between?(0, 1000)

        (lo..hi).to_a
      end.uniq.sort
    end

    def statement_text(content, number)
      text = content.to_s.dup
      text.sub!(/\A#{Regexp.escape(number.to_s)}\.(?:R|G|S)\d+\s+/, "")
      text.sub!(/\A(?:USAP\.)?#{Regexp.escape(number.to_s)}\.(?:U|A)\d+\s+/, "")
      text.sub!(/\A(?:GAP|E18|AXON|DF|RF)\.#{Regexp.escape(number.to_s)}\.(?:[A-Z]*\d+)(?:\.\d+)*\s+/, "")
      text.sub!(/\ALANG#{Regexp.escape(number.to_s)}\.U\d+\s+/, "")
      text.sub!(/\AUSAP\.[A-Z]+\d+(?:\.\d+)*\s+/, "")
      text.sub!(/\ASYNC\.C\d+\s+/, "")
      text.sub!(/\A#\d+\s+/, "")
      text.strip
    end

    def requirement_set(number, body, revision: nil)
      {
        "issue" => number,
        "body_sha256" => body_sha256(body),
        "issue_revision" => revision,
        "criteria" => parse_conditions(number, body)
      }
    end

    def criterion_ids(issue)
      ids = issue["criterion_ids"]
      if ids
        raise InvalidSnapshot, "issue ##{issue['number']}: criterion_ids must be an array" unless ids.is_a?(Array)
        unless ids.length == Array(issue["acceptance_criteria"]).length
          raise InvalidSnapshot,
                "issue ##{issue['number']}: #{ids.length} criterion_ids for " \
                "#{Array(issue['acceptance_criteria']).length} acceptance criteria"
        end
        return ids
      end

      Array(issue["acceptance_criteria"]).each_index.map do |index|
        "#{issue.fetch('number')}.C#{index + 1}"
      end
    end

    def validate_snapshot!(snapshot, now: Time.now.utc, max_age_hours: nil,
                           expected_repository: DEFAULT_REPOSITORY,
                           expected_repository_id: nil)
      raise InvalidSnapshot, "GitHub issue-state snapshot must be an object" unless snapshot.is_a?(Hash)
      unless snapshot["schema_version"] == SNAPSHOT_SCHEMA_VERSION &&
             snapshot["kind"] == SNAPSHOT_KIND
        raise InvalidSnapshot,
              "unsupported GitHub issue-state snapshot schema #{snapshot['schema_version'].inspect}; " \
              "refresh it with `assurance_sync.rb refresh`"
      end

      repository = snapshot["repository"].to_s
      raise InvalidSnapshot, "GitHub issue-state snapshot has no repository" if repository.empty?
      if expected_repository && repository != expected_repository
        raise InvalidSnapshot,
              "GitHub issue-state snapshot is for #{repository}, expected #{expected_repository}"
      end
      if expected_repository_id && snapshot["repository_id"] != expected_repository_id
        raise InvalidSnapshot,
              "GitHub issue-state snapshot repository id #{snapshot['repository_id'].inspect} " \
              "does not match #{expected_repository_id}"
      end

      captured_at = parse_time(snapshot["captured_at"], "captured_at")
      max_age = max_age_hours || snapshot.dig("freshness", "max_age_hours") || DEFAULT_MAX_AGE_HOURS
      max_age = max_age.to_f
      raise InvalidSnapshot, "snapshot max age must be positive" unless max_age.positive?

      age = now.utc - captured_at
      if age > max_age * 3600
        raise InvalidSnapshot,
              "GitHub issue-state snapshot is stale: captured at #{snapshot['captured_at']} " \
              "(#{format('%.1f', age / 3600.0)}h old, limit #{max_age}h); refresh it with `assurance_sync.rb refresh`"
      end
      if age < -300
        raise InvalidSnapshot,
              "GitHub issue-state snapshot captured_at #{snapshot['captured_at']} is in the future"
      end

      pagination = snapshot["pagination"]
      raise InvalidSnapshot, "GitHub issue-state snapshot has no pagination record" unless pagination.is_a?(Hash)
      unless pagination["complete"] == true
        raise InvalidSnapshot, "GitHub issue-state snapshot pagination is incomplete"
      end

      pages = integer_field(pagination, "pages")
      per_page = integer_field(pagination, "per_page")
      requested = pagination["requested_pages"]
      unless requested.is_a?(Array) && requested == (1..pages).to_a
        raise InvalidSnapshot,
              "GitHub issue-state snapshot requested_pages #{requested.inspect} do not cover 1..#{pages}"
      end
      raise InvalidSnapshot, "GitHub issue-state snapshot pages must be positive" unless pages.positive?
      raise InvalidSnapshot, "GitHub issue-state snapshot per_page must be positive" unless per_page.positive?
      if pagination["last_page"] && pagination["last_page"].to_i != pages
        raise InvalidSnapshot,
              "GitHub issue-state snapshot last_page #{pagination['last_page'].inspect} does not match pages #{pages}"
      end

      issues = snapshot["issues"]
      raise InvalidSnapshot, "GitHub issue-state issues must be an array" unless issues.is_a?(Array)
      raise InvalidSnapshot, "GitHub issue-state snapshot is empty" if issues.empty?

      issue_records = integer_field(pagination, "issue_records")
      unless issue_records == issues.length
        raise InvalidSnapshot,
              "GitHub issue-state snapshot records #{issue_records} issues but contains #{issues.length}"
      end
      fetched = integer_field(pagination, "fetched_records")
      excluded = integer_field(pagination, "excluded_pull_requests")
      unless fetched == issue_records + excluded
        raise InvalidSnapshot,
              "GitHub issue-state snapshot fetched_records #{fetched} != " \
              "issue_records #{issue_records} + excluded_pull_requests #{excluded}"
      end

      by_number = {}
      issues.each do |record|
        raise InvalidSnapshot, "GitHub issue-state record must be an object" unless record.is_a?(Hash)
        REQUIRED_SNAPSHOT_FIELDS.each do |field|
          unless record.key?(field)
            raise InvalidSnapshot,
                  "GitHub issue-state record ##{record['number'].inspect} is missing #{field}"
          end
        end
        number = record["number"]
        unless number.is_a?(Integer) && number.positive?
          raise InvalidSnapshot, "invalid GitHub issue number #{number.inspect}"
        end
        raise InvalidSnapshot, "duplicate GitHub issue-state record for ##{number}" if by_number.key?(number)
        unless %w[OPEN CLOSED].include?(record["state"])
          raise InvalidSnapshot, "invalid GitHub issue state for ##{number}: #{record['state'].inspect}"
        end
        raise InvalidSnapshot, "issue ##{number} has no title" unless record["title"].is_a?(String)
        raise InvalidSnapshot, "issue ##{number} has no body" unless record["body"].is_a?(String)
        unless record["body_sha256"].is_a?(String) && record["body_sha256"].match?(HASH_PATTERN)
          raise InvalidSnapshot, "issue ##{number} has no body SHA-256"
        end
        actual = body_sha256(record["body"])
        unless actual == record["body_sha256"]
          raise InvalidSnapshot,
                "issue ##{number} body SHA-256 does not match the recorded body"
        end
        parse_time(record["updated_at"], "issue ##{number} updated_at")
        unless record["url"].is_a?(String) && !record["url"].empty?
          raise InvalidSnapshot, "issue ##{number} has no URL"
        end
        raise InvalidSnapshot, "issue ##{number} labels must be an array" unless record["labels"].is_a?(Array)
        unless record["revision"].is_a?(String) && !record["revision"].empty?
          raise InvalidSnapshot, "issue ##{number} has no revision"
        end
        by_number[number] = record
      end
      true
    end

    def integer_field(hash, field)
      value = hash[field]
      raise InvalidSnapshot, "pagination.#{field} must be a nonnegative integer" unless
        value.is_a?(Integer) && value >= 0

      value
    end

    def parse_time(value, label)
      raise InvalidSnapshot, "#{label} must be an ISO-8601 timestamp" unless value.is_a?(String) && !value.empty?

      Time.iso8601(value)
    rescue ArgumentError
      raise InvalidSnapshot, "#{label} must be an ISO-8601 timestamp: #{value.inspect}"
    end

    def valid_pending_closure?(record)
      return false unless record.is_a?(Hash)

      %w[reason approved_by approval].all? do |field|
        record[field].is_a?(String) && !record[field].strip.empty?
      end
    end

    def contract_error(contracts, id)
      pending = contracts.fetch("pending_contracts", {})
      return "pending_contracts must be an object" unless pending.is_a?(Hash)
      return "still pending independent review" if pending.key?(id)

      Assurance.validate_contract!(id, contracts.fetch("criteria").fetch(id))
      nil
    rescue Assurance::InvalidAssurance, KeyError => error
      error.message
    end

    # Returns every mismatch as a human-readable blocker. Structural snapshot
    # errors are returned as a single blocker and stop the comparison because
    # no trustworthy record set exists.
    def sync_blockers(snapshot:, catalog:, resolution:, contracts:, audit:,
                      now: Time.now.utc, max_age_hours: nil, expected_repository: DEFAULT_REPOSITORY)
      blockers = []
      begin
        validate_snapshot!(
          snapshot, now: now, max_age_hours: max_age_hours,
          expected_repository: expected_repository
        )
      rescue InvalidSnapshot => error
        return [error.message]
      end

      expected_repository_id = catalog.dig("github_snapshot", "repository_id")
      if expected_repository_id && snapshot["repository_id"] != expected_repository_id
        blockers << "GitHub issue-state snapshot repository id #{snapshot['repository_id'].inspect} " \
                    "does not match the catalog #{expected_repository_id}"
      end

      issues = catalog.fetch("issues")
      entries = resolution.fetch("issues")
      definitions = contracts.fetch("criteria")
      findings = audit && audit.fetch("issues")
      records = snapshot.fetch("issues").to_h { |record| [record.fetch("number"), record] }
      issues = with_declared_dependencies(issues, records, blockers)
      catalog_numbers = issues.map { |issue| issue.fetch("number") }
      allowlist = Array(catalog["untracked_issue_allowlist"])
      allowed = {}

      allowlist.each_with_index do |entry, index|
        unless entry.is_a?(Hash) && entry["number"].is_a?(Integer) &&
               entry["reason"].is_a?(String) && !entry["reason"].strip.empty? &&
               entry["approved_by"].is_a?(String) && !entry["approved_by"].strip.empty? &&
               entry["approval"].is_a?(String) && !entry["approval"].strip.empty?
          blockers << "untracked issue allowlist entry #{index} needs number, reason, approved_by, and approval"
          next
        end
        allowed[entry["number"]] = entry
      end

      records.each do |number, record|
        next if catalog_numbers.include?(number)

        if allowed.key?(number)
          next
        end
        if record["state"] == "OPEN" && record["title"].to_s.match?(REVIEW_TITLE)
          blockers << "open review issue ##{number} is outside the ledger; add it to the catalog and audit findings"
        else
          blockers << "GitHub issue ##{number} is outside the ledger and is not in the approved allowlist"
        end
      end

      allowed.each do |number, entry|
        unless records.key?(number)
          blockers << "allowlisted issue ##{number} is absent from the GitHub snapshot"
        end
        if catalog_numbers.include?(number)
          blockers << "allowlisted issue ##{number} is already in the ledger; remove it from untracked_issue_allowlist"
        end
        next unless records.key?(number)

        record = records.fetch(number)
        if record["state"] == "OPEN" && entry["allow_open"] != true
          blockers << "allowlisted issue ##{number} is OPEN; only closed issues may use the default allowlist"
        end
      end

      issues.each do |issue|
        number = issue.fetch("number")
        record = records[number]
        unless record
          blockers << "GitHub issue ##{number} is missing from the snapshot"
          next
        end
        entry = entries[number.to_s]
        unless entry
          blockers << "issue ##{number} has no resolution entry"
          next
        end
        status = entry["status"]
        if record["state"] == "CLOSED" && status != "resolved"
          blockers << "issue ##{number} is CLOSED on GitHub but the ledger says #{status.inspect}; " \
                      "closed issues must be resolved or explicitly reconciled"
        end
        if record["state"] == "OPEN" && status == "resolved" &&
           !valid_pending_closure?(record["closure_pending"])
          blockers << "issue ##{number} is OPEN on GitHub but the ledger says resolved; " \
                      "record a reviewed closure_pending exception or close the issue"
        end
        if issue["title"] != record["title"]
          blockers << "issue ##{number} title changed on GitHub; re-audit the scope before closing"
        end

        requirements = issue["requirements"]
        unless requirements.is_a?(Hash)
          blockers << "issue ##{number} has no checked-in requirement set; run the synchronization"
          next
        end

        expected_hash = requirements["body_sha256"]
        unless expected_hash == record["body_sha256"]
          blockers << "issue ##{number} body changed since the catalog sync " \
                      "(#{record['body_sha256'][0, 12]} != #{expected_hash.to_s[0, 12]}); " \
                      "refresh the requirements and invalidate old close tokens"
        end
        if requirements["issue_revision"] &&
           requirements["issue_revision"] != record["revision"]
          blockers << "issue ##{number} revision changed since the catalog sync; re-fetch and re-audit"
        end

        begin
          parsed = parse_conditions(number, record["body"], known: Array(requirements["criteria"]))
        rescue InvalidSnapshot => error
          blockers << "issue ##{number}: #{error.message}"
          next
        end

        expected_ids = criterion_ids(issue)
        requirement_ids = Array(requirements["criteria"]).map { |condition| condition["id"] }
        unless requirement_ids == expected_ids
          blockers << "issue ##{number} requirement metadata ids do not match the catalog: " \
                      "#{requirement_ids.inspect} != #{expected_ids.inspect}"
        end
        parsed_ids = parsed.map { |condition| condition.fetch("id") }
        missing = expected_ids - parsed_ids
        extra = parsed_ids - expected_ids
        unless missing.empty?
          blockers << "issue ##{number} has GitHub conditions missing from the catalog: #{missing.join(', ')}"
        end
        unless extra.empty?
          blockers << "issue ##{number} has new or unparsed conditions not in the catalog: #{extra.join(', ')}"
        end

        expected_by_id = Array(requirements["criteria"]).to_h { |item| [item["id"], item] }
        parsed.each do |condition|
          expected = expected_by_id[condition.fetch("id")]
          next unless expected

          unless expected["normalized_sha256"] == condition["normalized_sha256"]
            blockers << "issue ##{number} condition #{condition['id']} text changed; " \
                        "old evidence and close tokens are invalidated"
          end
          unless Array(expected["depends_on"]).sort == condition.fetch("depends_on")
            blockers << "issue ##{number} condition #{condition['id']} dependency references changed"
          end
          contract = definitions[condition.fetch("id")]
          # Neither local record may downgrade a required GitHub checkbox.
          { "catalog" => expected, "contract" => contract }.each do |source, metadata|
            next unless metadata.is_a?(Hash)
            next if metadata["mandatory"] == condition.fetch("mandatory")

            blockers << "issue ##{number} condition #{condition['id']} #{source} mandatory flag differs from GitHub"
          end
          next unless contract.is_a?(Hash)

          unless contract["body_id"] == condition["body_id"]
            blockers << "issue ##{number} condition #{condition['id']} contract body_id does not match the GitHub body"
          end
          unless contract["normalized_sha256"] == condition["normalized_sha256"]
            blockers << "issue ##{number} condition #{condition['id']} contract normalized hash does not match the GitHub body"
          end
        end

        referenced = parsed.flat_map { |condition| Array(condition["depends_on"]) }.uniq.sort
        unresolved = referenced - catalog_numbers
        unless unresolved.empty?
          blockers << "issue ##{number} conditions reference issues outside the catalog: " \
                      "#{unresolved.map { |value| "##{value}" }.join(', ')}"
        end
        if status == "resolved"
          blocking_dependency_blockers(
            number, issue, entries, catalog_numbers
          ).each do |message|
            blockers << "issue ##{number} #{message}"
          end
        end

        missing_contracts = expected_ids - definitions.keys
        (expected_ids - missing_contracts).each do |id|
          error = contract_error(contracts, id)
          blockers << "issue ##{number} invalid contract #{id}: #{error}" if error
        end
        unless missing_contracts.empty?
          blockers << "issue ##{number} criteria lack independent contracts: #{missing_contracts.join(', ')}"
        end
        unless Array(entry["criteria"]).length == expected_ids.length
          blockers << "issue ##{number} resolution has #{Array(entry['criteria']).length} statuses " \
                      "for #{expected_ids.length} criteria"
        end
        if entry["criterion_evidence"] &&
           Array(entry["criterion_evidence"]).length != expected_ids.length
          blockers << "issue ##{number} criterion_evidence has #{Array(entry['criterion_evidence']).length} " \
                      "entries for #{expected_ids.length} criteria"
        end
        unless findings.nil? || findings.key?(number.to_s)
          blockers << "issue ##{number} has no audit finding"
        end
      end

      expected_all = issues.flat_map { |issue| criterion_ids(issue) }
      extra_contracts = definitions.keys - expected_all
      unless extra_contracts.empty?
        blockers << "criterion contracts contain criteria outside the catalog: #{extra_contracts.join(', ')}"
      end
      unless findings.nil?
        extra_audit = findings.keys.map(&:to_i) - catalog_numbers
        unless extra_audit.empty?
          blockers << "audit findings contain issues outside the catalog: #{extra_audit.sort.join(', ')}"
        end
      end

      blockers
    end

    # Scope diagnostics by their leading subject, never by issue references
    # embedded in the explanation (e.g. a dependency's number).
    def blocker_issue(message)
      message[/\A(?:(?:GitHub|allowlisted|open review) )?issue #?(\d+)\b/i, 1]&.to_i
    end

    # A close action is eligible only when the issue is open, the ledger has no
    # incomplete criterion, dependencies are resolved, the audit is verified,
    # the snapshot is fresh, and the issue itself has no synchronization
    # blocker. `close_allowed` is false for an offline snapshot even when the
    # local gate passes: a stale or disconnected snapshot must never authorize
    # a GitHub write. No command in this repository performs an automatic close.
    def close_eligibility(snapshot:, catalog:, resolution:, contracts:, audit:,
                          now: Time.now.utc, max_age_hours: nil,
                          expected_repository: DEFAULT_REPOSITORY, sync_blockers: nil,
                          fresh_snapshot: nil, live: false)
      sync = Array(sync_blockers) | self.sync_blockers(
        snapshot: snapshot, catalog: catalog, resolution: resolution,
        contracts: contracts, audit: audit, now: now,
        max_age_hours: max_age_hours, expected_repository: expected_repository
      )
      drift = if fresh_snapshot
                snapshot_drift(
                  previous: snapshot, current: fresh_snapshot, now: now,
                  max_age_hours: max_age_hours, expected_repository: expected_repository
                )
              else
                []
              end
      by_issue = (sync + drift).group_by { |message| blocker_issue(message) }
      global_blockers = by_issue.fetch(nil, [])
      if live && !fresh_snapshot
        global_blockers << "a fresh pre-close snapshot is required for live authorization"
      end
      records = snapshot.fetch("issues").to_h { |record| [record.fetch("number"), record] }
      issues = with_declared_dependencies(catalog.fetch("issues"), records, global_blockers)
      issues_by_number = issues.to_h { |item| [item.fetch("number"), item] }
      entries = resolution.fetch("issues")
      catalog_numbers = catalog.fetch("issues").map { |issue| issue.fetch("number") }
      captured_at = begin
        Time.iso8601(snapshot["captured_at"].to_s)
      rescue ArgumentError
        nil
      end
      age_hours = captured_at && ((now.utc - captured_at) / 3600.0).round(2)
      max_age = (max_age_hours || snapshot.dig("freshness", "max_age_hours") || DEFAULT_MAX_AGE_HOURS).to_f

      issues.map do |issue|
        number = issue.fetch("number")
        entry = entries[number.to_s]
        record = records[number]
        blockers = global_blockers.dup
        blockers << "GitHub issue ##{number} is not in the snapshot" unless record
        if record && record["state"] == "CLOSED"
          blockers << "GitHub issue ##{number} is already CLOSED"
        end
        status = entry && entry["status"]
        blockers << "ledger status is #{status.inspect}, not resolved" unless status == "resolved"
        criteria = criterion_ids(issue).each_with_index.map do |id, index|
          criterion_status = Array(entry && entry["criteria"])[index]
          ok = COMPLETED_STATUSES.include?(criterion_status)
          {
            "id" => id,
            "status" => criterion_status,
            "ok" => ok,
            "reason" => ok ? "criterion completed as #{criterion_status}" :
                            "criterion status is #{criterion_status.inspect}"
          }
        end
        incomplete = criteria.reject { |criterion| criterion["ok"] }.map { |criterion| criterion["id"] }
        blockers << "incomplete criteria: #{incomplete.join(', ')}" unless incomplete.empty?
        blocking_dependency_blockers(
          number, issue, entries, catalog_numbers
        ).each { |message| blockers << message }
        finding = (audit && audit.fetch("issues")[number.to_s]) || {}
        blockers << "independent review is pending" if finding["review_pending"]
        blockers << "audit verdict is #{finding['verdict'].inspect}" unless finding["verdict"] == "verified"
        unless Array(finding["blockers"]).empty? && Array(finding["required_to_close"]).empty?
          blockers << "audit has open blockers or required-to-close items"
        end
        blockers.concat(by_issue.fetch(number, []))
        blockers.concat(dependency_evidence_blockers(issue, issues_by_number, records, entries, audit, by_issue))
        blockers.compact!
        blockers.uniq!
        {
          "number" => number,
          "state" => record && record["state"],
          "ledger_status" => status,
          "eligible" => blockers.empty?,
          "close_allowed" => blockers.empty? && live,
          "mode" => live ? "live" : "offline",
          "criteria" => criteria,
          "blockers" => blockers,
          "freshness" => {
            "captured_at" => snapshot["captured_at"],
            "age_hours" => age_hours,
            "max_age_hours" => max_age
          },
          "snapshot_sha256" => snapshot_digest(snapshot),
          "evaluated_at" => now.utc.iso8601
        }
      end
    end

    # Blocking dependencies are curated separately from the advisory
    # `dependencies` list. A reopened or incomplete dependency makes the
    # dependent issue ineligible; unrelated issues are unaffected.
    def dependency_evidence_blockers(issue, issues, records, entries, audit, by_issue)
      blockers = []
      stack = [[issue.fetch("number"), false]]
      state = {}
      until stack.empty?
        number, leaving = stack.pop
        if leaving
          state[number] = :done
          next
        end
        if state[number] == :active
          blockers << "cyclic blocking dependency for issue ##{number}"
          next
        end
        next if state[number] == :done

        state[number] = :active
        stack << [number, true]
        node = issues[number]
        unless node
          blockers << "blocking dependency ##{number} is outside the catalog"
          next
        end

        blocking_dependencies(node).each { |child| stack << [child, false] }
        next if number == issue.fetch("number")

        entry = entries[number.to_s] || {}
        finding = audit&.dig("issues", number.to_s) || {}
        statuses = Array(entry["criteria"])
        unless records.dig(number, "state") == "CLOSED" && entry["status"] == "resolved" &&
               statuses.size == criterion_ids(node).size && statuses.all? { |s| COMPLETED_STATUSES.include?(s) } &&
               finding["verdict"] == "verified" && !finding["review_pending"] &&
               Array(finding["blockers"]).empty? && Array(finding["required_to_close"]).empty? &&
               by_issue.fetch(number, []).empty?
          blockers << "blocking dependency ##{number} is not closed with current verified evidence"
        end
      end
      blockers
    end

    # Never let a missing catalog edge erase a prerequisite in the issue body.
    def with_declared_dependencies(issues, records, blockers)
      index = dependency_aliases(records.values)
      edges = Hash.new { |h, key| h[key] = [] }
      issues.each do |issue|
        number = issue.fetch("number")
        record = records[number]
        next unless record

        required, = declared_dependencies(record, Array(issue.dig("requirements", "criteria")), index)
        edges[number].concat(required)
        if record["title"].include?("[ML50-LANG]") && (gate = record["body"][/#(\d+)の先行縦断ゲートに成果を提供。/, 1])
          edges[gate.to_i] << number
        end
      end
      issues.map do |issue|
        issue.merge("blocking_dependencies" => Array(issue["blocking_dependencies"]) | edges[issue.fetch("number")])
      end
    rescue InvalidSnapshot, KeyError => error
      blockers << "invalid dependency graph: #{error.message}"
      issues
    end

    def dependency_aliases(records)
      records.each_with_object({}) do |issue, index|
        title = issue.fetch("title")
        key = title[/\[ML50-(\d{2})\]/, 1]
        key ||= title[/\[([A-Z]+-\d+)\]/, 1]
        language = title[/\[ML50-LANG\]\s+(.+?)\s+—/, 1]
        key = "LANG-#{language}" if language
        next unless key
        raise InvalidSnapshot, "duplicate dependency identifier #{key}" if index.key?(key)

        index[key] = issue.fetch("number")
      end
    end

    def declared_dependencies(record, criteria, index)
      title = record.fetch("title")
      body = record.fetch("body")
      required = criteria.select { |c| c["source"] == "work_item" }.flat_map { |c| c.fetch("depends_on") }
      section = body[/^## 依存[ \t]*\r?\n(.*?)(?=^## |\z)/m, 1].to_s.strip
      conditional = []
      # The gate consumes both lanes. Neither pilot waits for gate completion.
      if record["number"] == 95 && title.include?("[ML50-10]") && section.include?("レーン")
        lanes = section.match(/\AML50: (02–09)。レーンA ((?:#\d+ ){3}#\d+)、レーンB ((?:#\d+ ){3}#\d+)。各言語は本Issueの完了待ちにしない。\z/)
        raise InvalidSnapshot, "unrecognized gate lanes for #95" unless lanes && index["10"] == 95

        [%w[Rust Python Ruby Kotlin], %w[Python Ruby Go TypeScript]].each_with_index do |names, i|
          members = names.map { |name| index["LANG-#{name}"] }
          unless members.all? && lanes[i + 2] == members.map { |id| "##{id}" }.join(" ")
            raise InvalidSnapshot, "unexpected gate lane membership for #95"
          end
          required.concat(members)
        end
        section = "ML50: #{lanes[1]}"
      end

      if title.include?("[ML50-LANG]")
        first, next_step = section.split("。", 2)
        required.concat(issue_references(first.to_s))
        case next_step
        when /\A#95の実務先行縦断ゲートへ成果を提供する（#95の完了待ちにしない）。必要な専用IR（(#\d+–#\d+)）は並行開発し、統合保証に必要な依存だけをゲートとする。\z/
          ir = Regexp.last_match(1)
          language = { 119 => "Rust", 137 => "Kotlin" }[record["number"]]
          unless language && index["LANG-#{language}"] == record["number"] && index["10"] == 95 &&
                 first == "#86–#93、#104" && ir == "#96–#103"
            raise InvalidSnapshot, "unrecognized practical pilot prerequisites for ##{record['number']}"
          end
          conditional = issue_references(ir)
        when /\A#\d+の先行縦断ゲートに成果を提供。(?:\r?\n#(\d+)の移行成果を再利用し、同じ実装を二重要求しない。)?\z/
          # The pilot supplies results to the gate, it does not wait for it.
          required << Regexp.last_match(1).to_i if Regexp.last_match(1)
        when /\A#(\d+)のSDK安定化後に着手し、必要な専用IR（(.+)）を利用。\z/
          required << Regexp.last_match(1).to_i
          conditional = issue_references(Regexp.last_match(2))
          raise InvalidSnapshot, "empty IR reference" if conditional.empty?
        else
          raise InvalidSnapshot, "unrecognized language prerequisites for ##{record['number']}"
        end
        raise InvalidSnapshot, "missing shared language prerequisites" if issue_references(first.to_s).empty?
      elsif title.match?(/\[ML50-\d+\]/)
        raise InvalidSnapshot, "missing ML50 dependency declaration" unless section.start_with?("ML50:")
        tokens = section.delete_prefix("ML50:").strip.split(/,\s*/, -1)
        raise InvalidSnapshot, "empty ML50 dependency declaration" if tokens.empty?
        return [[], []] if tokens == ["なし"]

        tokens.each do |token|
          case token
          when /\A#\d+(?:[-–—]#\d+)?\z/
            required.concat(issue_references(token))
          when /\A(\d{2})(?:[-–—](\d{2}))?\z/
            lo, hi = Regexp.last_match.captures
            raise InvalidSnapshot, "descending ML50 range" if hi && hi < lo
            (lo..(hi || lo)).each { |key| required << index.fetch(key) { raise InvalidSnapshot, "unknown ML50 #{key}" } }
          else
            required << index.fetch(token) { raise InvalidSnapshot, "unknown dependency #{token.inspect}" }
          end
        end
      elsif !section.empty? && section != "なし"
        section.split(/,\s*/, -1).each do |token|
          required << if token.match?(/\A#\d+\z/)
                        token.delete_prefix("#").to_i
                      else
                        index.fetch(token) { raise InvalidSnapshot, "unknown dependency #{token.inspect}" }
                      end
        end
      end
      [required.uniq.sort, conditional.uniq.sort]
    end

    def blocking_dependencies(issue)
      children = Array(issue.dig("requirements", "criteria")).select { |row| row["source"] == "work_item" }
      (Array(issue["blocking_dependencies"]) + children.flat_map { |row| Array(row["depends_on"]) }).map(&:to_i).uniq
    end

    def blocking_dependency_blockers(number, issue, entries, catalog_numbers)
      dependencies = blocking_dependencies(issue)
      return [] if dependencies.empty?

      blockers = []
      missing = dependencies - catalog_numbers
      unless missing.empty?
        blockers << "blocking dependencies are outside the catalog: #{missing.map { |value| "##{value}" }.join(', ')}"
      end
      dependencies.each do |dependency|
        next unless catalog_numbers.include?(dependency)
        next if dependency == number

        status = entries.fetch(dependency.to_s, {})["status"]
        unless status == "resolved"
          blockers << "blocking dependency ##{dependency} is #{status.inspect}, not resolved"
        end
      end
      blockers
    end

    # Detect state/body/revision drift between the snapshot used for an
    # eligibility decision and a snapshot fetched immediately before the write.
    def snapshot_drift(previous:, current:, now: Time.now.utc, max_age_hours: nil,
                       expected_repository: DEFAULT_REPOSITORY)
      validate_snapshot!(
        previous, now: now, max_age_hours: max_age_hours,
        expected_repository: expected_repository
      )
      validate_snapshot!(
        current, now: now, max_age_hours: max_age_hours,
        expected_repository: expected_repository
      )
      blockers = []
      if Time.iso8601(current.fetch("captured_at")) < Time.iso8601(previous.fetch("captured_at"))
        blockers << "pre-close snapshot predates the eligibility snapshot"
      end
      %w[repository repository_id].each do |field|
        next if previous[field] == current[field]

        blockers << "repository #{field} changed between close evaluation and the fresh snapshot"
      end
      before = previous.fetch("issues").to_h { |record| [record.fetch("number"), record] }
      after = current.fetch("issues").to_h { |record| [record.fetch("number"), record] }
      (before.keys | after.keys).sort.each do |number|
        old = before[number]
        fresh = after[number]
        if old.nil?
          blockers << "issue ##{number} appeared between close evaluation and the fresh snapshot"
          next
        end
        if fresh.nil?
          blockers << "issue ##{number} disappeared between close evaluation and the fresh snapshot"
          next
        end
        if old["state"] != fresh["state"]
          blockers << "issue ##{number} state changed from #{old['state']} to #{fresh['state']} before the close write"
        end
        if old["body_sha256"] != fresh["body_sha256"]
          blockers << "issue ##{number} body changed between close evaluation and the fresh snapshot"
        end
        if old["revision"] != fresh["revision"]
          blockers << "issue ##{number} revision changed between close evaluation and the fresh snapshot"
        end
        if old["title"] != fresh["title"]
          blockers << "issue ##{number} title changed between close evaluation and the fresh snapshot"
        end
        if old["updated_at"] != fresh["updated_at"] || old["labels"].sort != fresh["labels"].sort
          blockers << "issue ##{number} metadata changed between close evaluation and the fresh snapshot"
        end
      end
      blockers
    end

    def snapshot_digest(snapshot)
      Digest::SHA256.hexdigest(JSON.generate(snapshot))
    end

    # Stage new requirements for review without assigning a verifier, a
    # signature, a successful result, or an independent audit verdict.
    def pending_imports(snapshot:, catalog:)
      tracked = catalog.fetch("issues").map { |issue| issue.fetch("number") }
      excluded = Array(catalog["untracked_issue_allowlist"]).filter_map do |row|
        next unless row.is_a?(Hash) && row["number"].is_a?(Integer)
        next unless %w[reason approved_by approval].all? { |key| row[key].is_a?(String) && !row[key].strip.empty? }

        row["number"]
      end
      snapshot.fetch("issues").filter_map do |record|
        number = record.fetch("number")
        next if tracked.include?(number)
        next if record["state"] == "CLOSED" && excluded.include?(number)

        draft = {
          "number" => number, "repository_id" => snapshot.fetch("repository_id"),
          "github_state" => record.fetch("state"), "close_allowed" => false
        }
        begin
          %w[body revision title].each do |key|
            unless record[key].is_a?(String) && !record[key].strip.empty?
              raise InvalidSnapshot, "issue ##{number} missing #{key} for import"
            end
          end
          requirements = requirement_set(number, record.fetch("body"), revision: record.fetch("revision"))
          criteria = requirements.fetch("criteria")
          raise InvalidSnapshot, "no mandatory conditions parsed" if criteria.empty?

          ids = criteria.map { |item| item.fetch("id") }
          draft.merge(
            "catalog" => { "number" => number, "title" => record.fetch("title"),
                           "criterion_ids" => ids, "requirements" => requirements,
                           "acceptance_criteria" => criteria.map { |item| item.fetch("text") } },
            "contract_requests" => criteria.to_h do |item|
              [item.fetch("id"), item.slice("body_id", "normalized_sha256", "depends_on", "mandatory")]
            end,
            "resolution" => { "status" => "open", "criteria" => Array.new(ids.size, "not_run"),
                              "criterion_evidence" => ids.map { [] }, "evidence" => [] },
            "audit_request" => { "required_to_close" => ids, "verdict" => nil }
          )
        rescue InvalidSnapshot => error
          draft.merge("parse_error" => error.message)
        end
      end.sort_by { |entry| entry.fetch("number") }
    end

    # A machine-readable comparison of the live issue set and the checked-in
    # ledger. It reports each tracked issue's state, body/revision agreement,
    # every body-stable condition ID, and missing/extra contracts or statuses.
    def diff_report(snapshot:, catalog:, resolution:, contracts:, audit: nil,
                    now: Time.now.utc, max_age_hours: nil,
                    expected_repository: DEFAULT_REPOSITORY)
      blockers = sync_blockers(
        snapshot: snapshot, catalog: catalog, resolution: resolution,
        contracts: contracts, audit: audit, now: now,
        max_age_hours: max_age_hours, expected_repository: expected_repository
      )
      records = snapshot.fetch("issues").to_h { |record| [record.fetch("number"), record] }
      entries = resolution.fetch("issues")
      issues = catalog.fetch("issues").map do |issue|
        number = issue.fetch("number")
        record = records[number]
        entry = entries[number.to_s] || {}
        requirements = issue["requirements"] || {}
        expected_ids = criterion_ids(issue)
        parsed = begin
          record ? parse_conditions(number, record["body"], known: Array(requirements["criteria"])) : []
        rescue InvalidSnapshot => error
          blockers << "issue ##{number}: #{error.message}"
          []
        end
        github_ids = parsed.map { |condition| condition.fetch("id") }
        {
          "number" => number,
          "title" => issue["title"],
          "github_state" => record && record["state"],
          "ledger_status" => entry["status"],
          "criterion_count" => expected_ids.length,
          "catalog_condition_ids" => expected_ids,
          "github_condition_ids" => github_ids,
          "additional_criterion_ids" => expected_ids.reject do |id|
            id.match?(/\A\d+\.C\d+\z/)
          end,
          "missing_from_github" => expected_ids - github_ids,
          "extra_on_github" => github_ids - expected_ids,
          "body_hash_matches" => record && record["body_sha256"] == requirements["body_sha256"],
          "revision_matches" => record && (requirements["issue_revision"].nil? ||
            record["revision"] == requirements["issue_revision"]),
          "contracts_complete" => expected_ids.all? { |id| contract_error(contracts, id).nil? },
          "resolution_complete" => Array(entry["criteria"]).length == expected_ids.length,
          "audit_verdict" => audit && audit.dig("issues", number.to_s, "verdict")
        }
      end
      pending = pending_imports(snapshot: snapshot, catalog: catalog)
      # Count current bodies, including additions and removals since import.
      counts = {}
      issues.each do |issue|
        ids = issue.fetch("github_condition_ids")
        counts[issue.fetch("number")] = ids.length unless ids.empty?
      end
      pending.each do |draft|
        ids = draft.dig("catalog", "criterion_ids")
        counts[draft.fetch("number")] = ids.length if ids
      end
      uncounted = (records.keys - counts.keys).sort
      {
        "snapshot_counts" => {
          "issue_count" => records.size,
          "pending_issue_count" => pending.size,
          "uncounted_issue_numbers" => uncounted,
          "parsed_criterion_count" => counts.values.sum,
          "total_criterion_count" => uncounted.empty? ? counts.values.sum : nil,
          "parsed_closed_criterion_count" => counts.sum do |number, count|
            records.fetch(number)["state"] == "CLOSED" ? count : 0
          end
        },
        "schema_version" => 1,
        "kind" => "rails_formal_sync_diff_report",
        "pending_imports" => pending,
        "pending_criterion_count" => pending.sum { |row| Array(row.dig("catalog", "criterion_ids")).size },
        "generated_at" => now.utc.iso8601,
        "repository" => snapshot["repository"],
        "repository_id" => snapshot["repository_id"],
        "captured_at" => snapshot["captured_at"],
        "pagination" => snapshot["pagination"],
        "issue_count" => issues.length,
        "criterion_count" => issues.sum { |issue| issue["criterion_count"] },
        "additional_condition_count" => issues.sum { |issue| issue["additional_criterion_ids"].length },
        "issues" => issues,
        "blockers" => blockers
      }
    end

    # Fetches every page with `gh api --include`. The injectable fetcher returns
    # `{ records:, last_page:, status: }`; the default implementation parses the
    # real gh output. Any transport, permission, HTTP, JSON, or pagination error
    # raises instead of producing a partial snapshot.
    def fetch_snapshot(repository: DEFAULT_REPOSITORY, fetcher: nil, per_page: 100,
                       now: Time.now.utc, repository_id: nil)
      raise InvalidSnapshot, "per_page must be positive" unless per_page.is_a?(Integer) && per_page.positive?

      page_fetcher = fetcher || method(:gh_page_fetcher)
      pages = {}
      last_page = nil
      page = 1

      loop do
        response = page_fetcher.call(page_url(repository, page, per_page))
        unless response.is_a?(Hash)
          raise InvalidSnapshot, "GitHub API fetcher returned an invalid response for page #{page}"
        end
        status = response[:status].to_i
        unless status == 200
          raise InvalidSnapshot, "GitHub API page #{page} returned HTTP #{status}"
        end
        records = response[:records]
        unless records.is_a?(Array)
          raise InvalidSnapshot, "GitHub API page #{page} did not return an issue array"
        end
        pages[page] = records
        last_page ||= response[:last_page]
        if last_page
          if last_page < page
            raise InvalidSnapshot, "GitHub API page #{page} exceeds reported last page #{last_page}"
          end
          break if page >= last_page
        elsif records.length < per_page
          break
        end
        page += 1
        raise InvalidSnapshot, "GitHub API pagination exceeded 1000 pages" if page > 1000
      end

      requested_pages = pages.keys.sort
      if last_page
        expected_pages = (1..last_page).to_a
        missing_pages = expected_pages - requested_pages
        unless missing_pages.empty?
          raise InvalidSnapshot, "GitHub API pagination is incomplete; missing pages #{missing_pages.join(', ')}"
        end
      end

      all_records = requested_pages.flat_map { |number| pages.fetch(number) }
      numbers = all_records.map { |record| record["number"] }
      duplicate_numbers = numbers.tally.select { |_number, count| count > 1 }.keys
      unless duplicate_numbers.empty?
        raise InvalidSnapshot, "GitHub API returned duplicate issue records: #{duplicate_numbers.join(', ')}"
      end

      issue_records = all_records.reject { |record| record.key?("pull_request") }
      excluded = all_records.length - issue_records.length
      if issue_records.empty?
        raise InvalidSnapshot, "GitHub API returned no non-pull-request issue records"
      end
      issues = issue_records.map { |record| snapshot_record(record) }.sort_by { |record| record["number"] }
      repository_id ||= fetch_repository_id(repository)

      {
        "schema_version" => SNAPSHOT_SCHEMA_VERSION,
        "kind" => SNAPSHOT_KIND,
        "source" => "https://github.com/#{repository}/issues",
        "provider" => "gh_api",
        "repository" => repository,
        "repository_id" => repository_id,
        "captured_at" => now.utc.iso8601,
        "freshness" => { "max_age_hours" => DEFAULT_MAX_AGE_HOURS },
        "pagination" => {
          "complete" => true,
          "per_page" => per_page,
          "pages" => requested_pages.length,
          "requested_pages" => requested_pages,
          "last_page" => last_page || requested_pages.last,
          "termination" => last_page ? "link_last_page" : "short_page",
          "fetched_records" => all_records.length,
          "excluded_pull_requests" => excluded,
          "issue_records" => issues.length
        },
        "issues" => issues
      }
    end

    def snapshot_record(record)
      body = normalize_body(record["body"])
      {
        "number" => record.fetch("number"),
        "state" => record.fetch("state").to_s.upcase,
        "state_reason" => record["state_reason"],
        "title" => record.fetch("title").to_s,
        "body" => body,
        "body_sha256" => body_sha256(body),
        "created_at" => record["created_at"],
        "updated_at" => record.fetch("updated_at"),
        "closed_at" => record["closed_at"],
        "url" => record["html_url"] || record["url"],
        "api_url" => record["url"],
        "labels" => Array(record["labels"]).map { |label| label.is_a?(Hash) ? label["name"] : label.to_s }.sort,
        "revision" => "#{record['node_id']}@#{record['updated_at']}",
        "node_id" => record["node_id"],
        "author" => record.dig("user", "login"),
        "comments" => record["comments"]
      }
    end

    def page_url(repository, page, per_page)
      "repos/#{repository}/issues?state=all&per_page=#{per_page}&page=#{page}"
    end

    def gh_page_fetcher(url)
      out, err, status = Open3.capture3("gh", "api", "--include", url)
      unless status.success?
        raise InvalidSnapshot, "gh api failed for #{url}: #{err.strip}"
      end

      header_text, body = out.split(/\r?\n\r?\n/, 2)
      raise InvalidSnapshot, "gh api returned no response body for #{url}" if body.nil?

      status_line = header_text.lines.first.to_s.strip
      code = status_line[/\s(\d{3})\s/, 1].to_i
      unless code == 200
        raise InvalidSnapshot, "gh api returned #{status_line.inspect} for #{url}"
      end
      headers = {}
      header_text.lines.drop(1).each do |line|
        key, value = line.split(":", 2)
        headers[key.downcase] = value.strip if value
      end
      { records: JSON.parse(body), last_page: link_last_page(headers["link"]), status: code }
    rescue JSON::ParserError => error
      raise InvalidSnapshot, "gh api returned invalid JSON for #{url}: #{error.message}"
    rescue Errno::ENOENT => error
      raise InvalidSnapshot, "gh CLI is unavailable: #{error.message}"
    end

    def link_last_page(link)
      return nil unless link.is_a?(String) && !link.empty?

      match = link.scan(/<([^>]+)>;\s*rel="([^"]+)"/).find { |_url, rel| rel == "last" }
      return nil unless match

      page = match[0][/[?&]page=(\d+)/, 1]
      page && page.to_i
    end

    def fetch_repository_id(repository)
      out, err, status = Open3.capture3("gh", "api", "repos/#{repository}", "--jq", ".node_id")
      unless status.success? && !out.strip.empty?
        raise InvalidSnapshot, "cannot fetch repository id for #{repository}: #{err.strip}"
      end
      out.strip
    rescue Errno::ENOENT => error
      raise InvalidSnapshot, "gh CLI is unavailable: #{error.message}"
    end

    def write_snapshot(path, snapshot)
      File.write(path, JSON.pretty_generate(snapshot) + "\n", encoding: "utf-8")
      path
    end
  end
end
