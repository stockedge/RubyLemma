# frozen_string_literal: true

require "open3"
require_relative "../lib/rails_formal/checkout_git"
require_relative "../lib/rails_formal/assurance_import"

module RailsFormal
  # Read-only review of scope changes. Never issue a verdict or import evidence.
  module AssuranceScopeReview
    module_function

    ROOT = File.expand_path("../rails_formal/assurance", __dir__)
    S = AssuranceSync
    WORK_ID = /\A((?:RF\d+|GEN-\d+)\.W\d+|W(?:-RF)?\d+\.[A-Z]*\d+)(?=\s|\z)/

    # Historical partial-review cohort. Membership is independent of today's results.
    PARTIAL_58 = [
      3, 5, 7, 10, 13, 17, 22, 26, 27, 28, 29, 30, 32, 33, 36, 37, 39, 40, 41, 43,
      44, 46, 48, 52, 53, 55, 56, 57, 59, 61, 64, 65, 84, 87, 88, 89, 90, 92, 94,
      97, 98, 100, 101, 108, 109, 163, 164, 165, 166, 167, 172, 173, 178, 179, 181, 211, 212, 226
    ].freeze

    def work_items(body, criteria = [])
      lines = S.normalize_body(body).lines
      headings = []
      fence = nil
      lines.each_with_index do |line, index|
        if fence
          fence = nil if line.chomp.match?(/\A {0,3}#{Regexp.escape(fence[0])}{#{fence.size},}\s*\z/)
          next
        end
        fence = line[/\A {0,3}(~{3,}|\x60{3,})/, 1]
        next if fence

        match = line.match(/\A {0,3}(\#{1,6})[ \t]+(.+)/)
        headings << [index, match[1].size, match[2].strip] if match
      end
      headings.filter_map do |start, depth, title|
        id = title[WORK_ID, 1]
        next unless id

        ending = headings.find { |i, level, _| i > start && level <= depth }
        limit = ending ? ending.first : lines.size
        section = lines[start...limit].join
        ids = criteria.filter_map { |c| c[:id] if c[:snapshot_line]&.between?(start + 2, limit) }
        { id: id, line: start + 1, heading: title, criterion_ids: ids, sha256: Digest::SHA256.hexdigest(section) }
      end
    end

    def identities(rows)
      rows.to_h do |row|
        [row.fetch("id"), row.slice("body_id", "normalized_sha256", "depends_on", "mandatory", "source", "kind")]
      end
    end

    # Keep source locations separate from the sync parser's criterion identities.
    def sources(number, body, parsed)
      blocks = []
      active = nil
      S.normalize_body(body).each_line.with_index(1) do |raw, line|
        text = raw.chomp
        if text.match?(/\A\#{1,6}\s+/)
          active = nil
        elsif (bullet = text.match(S::BULLET))
          active = [line, bullet[1].strip]
          blocks << active
        elsif active && !text.strip.empty? && text.strip != "---"
          active << text.strip
        end
      end
      raise ArgumentError, "criterion count mismatch for ##{number}" unless blocks.size == parsed.size

      parsed.zip(blocks).to_h do |row, (line, label, *rest)|
        statement = [S.statement_text(label, number), *rest].join("\n")
        unless label == row.fetch("text") && S.condition_sha256(statement) == row.fetch("normalized_sha256")
          raise ArgumentError, "criterion source mismatch for ##{number} line #{line}"
        end
        [row.fetch("id"), [line, [label, *rest].join("\n")]]
      end
    end

    def issue(record, entry, contracts)
      number = record.fetch("number")
      requirements = entry ? entry.fetch("requirements") : {}
      known = requirements.fetch("criteria", [])
      body = record.fetch("body")
      before = identities(known)
      labels = entry ? entry.fetch("acceptance_criteria") : []
      ids = entry ? entry.fetch("criterion_ids") : []
      unless ids.size == labels.size && ids.sort == before.keys.sort
        raise ArgumentError, "catalog criteria cannot be paired for ##{number}"
      end
      previous = ids.zip(labels).to_h
      parsed = S.parse_conditions(number, body, known: known)
      current = sources(number, body, parsed)
      after = identities(parsed)
      criteria = (before.keys | after.keys).map do |id|
        change = if !before.key?(id)
                   "added"
                 elsif !after.key?(id)
                   "removed"
                 elsif before[id] == after[id]
                   "unchanged"
                 else
                   "changed"
                 end
        contract = contracts[id]&.slice("body_id", "normalized_sha256", "depends_on", "mandatory")
        { id: id, change: change, before: before[id], after: after[id],
          catalog_text: previous[id], snapshot_line: current.dig(id, 0), snapshot_text: current.dig(id, 1),
          contract: contract, execution: "not_run" }
      end
      work = work_items(body, criteria)
      outside = after.keys - work.flat_map { |w| w[:criterion_ids] }
      { number: number, title: record.fetch("title"), catalog_title: entry&.fetch("title"),
        revision: record.fetch("revision"), catalog_revision: requirements["issue_revision"],
        body_sha256: record.fetch("body_sha256"), catalog_body_sha256: requirements["body_sha256"],
        work: work, outside_work: outside, criteria: criteria }
    end

    def local_evidence(entry, ids, cache, root)
      items = entry.fetch("evidence")
      external = items.count { |item| item["source"] == "external" }
      stale = AssuranceImport.stale_files(entry, root, cache, criterion_ids: ids)
      { local_records: items.size - external, external_records: external, stale_files: stale }
    end

    # Group historical references, never commands or acceptance decisions.
    def evidence_review(issues, resolution)
      executions = {}
      without_execution = []
      issues.each do |issue|
        number = issue.fetch(:number)
        local = issue.fetch(:local_evidence)
        next unless local

        items = resolution.fetch(number.to_s).fetch("evidence")
        local.fetch(:stale_files).group_by { |file| file.fetch("evidence_index") }.each do |index, files|
          reference = { issue: number, evidence_index: index,
                        criterion_ids: files.flat_map { |file| file.fetch("criterion_ids") }.uniq.sort,
                        stale_paths: files.map { |file| file.fetch("path") }.uniq.sort }
          run = items.fetch(index)["execution"]
          if run
            key = { "path" => run.fetch("path"), "sha256" => run.fetch("sha256") }
            (executions[key] ||= []) << reference
          else
            without_execution << reference
          end
        end
      end
      { executions: executions.map { |record, refs| { record: record, references: refs } },
        without_execution: without_execution }
    end

    def summary(issues)
      files = []
      unregistered = []
      stale = []
      unlinked = []
      issues.each do |issue|
        number = issue.fetch(:number)
        evidence = issue.fetch(:local_evidence)
        unless evidence
          unregistered << number
          next
        end
        rows = evidence.fetch(:stale_files)
        stale << number unless rows.empty?
        files.concat(rows)
        rows.each do |row|
          unlinked << [number, row.fetch("evidence_index")] if row.fetch("criterion_ids").empty?
        end
      end
      criteria = issues.flat_map { |i| i.fetch(:criteria) }
      { unregistered_issues: unregistered, issues_with_stale_evidence: stale,
        stale_file_occurrences: files.size, distinct_stale_paths: files.map { |f| f.fetch("path") }.uniq.size,
        stale_criterion_ids: files.flat_map { |f| f.fetch("criterion_ids") }.uniq.sort,
        unlinked_stale_records: unlinked.uniq, criterion_changes: criteria.map { |c| c.fetch(:change) }.tally,
        work_sections: issues.sum { |i| i.fetch(:work).size } }
    end

    def migration_row(row, entry, decision, audit)
      reasons = []
      if entry
        reasons << "scope_changed" if row[:title] != row[:catalog_title] || row[:body_sha256] != row[:catalog_body_sha256]
        reasons << "revision_changed" if row[:revision] != row[:catalog_revision]
        reasons << "stale_evidence" unless row.dig(:local_evidence, :stale_files).empty?
        ids = S.criterion_ids(entry)
        results = decision.fetch("criteria")
        links = decision["criterion_evidence"]
        evidence = decision.fetch("evidence")
        unless results.size == ids.size && (!links || links.size == ids.size)
          raise ArgumentError, "historical ledger length mismatch for ##{row[:number]}"
        end
        previous = ids.each_with_index.to_h do |id, index|
          indices = links&.fetch(index)
          if indices && !indices.all? { |i| i.is_a?(Integer) && i.between?(0, evidence.size - 1) }
            raise ArgumentError, "invalid evidence index for #{id}"
          end
          [id, { result: results.fetch(index), evidence_indices: indices }]
        end
        history = { catalog_revision: row[:catalog_revision], catalog_body_sha256: row[:catalog_body_sha256],
                    status: decision.fetch("status"), criteria: previous, evidence: evidence,
                    audit_verdict: audit.fetch("verdict") }
      else
        reasons << "unregistered"
      end
      current = row[:criteria].select { |c| c[:after] }
      reasons << "no_current_criteria" if current.empty?
      requests = current.filter_map do |c|
        identity = c[:after].slice("body_id", "normalized_sha256", "depends_on", "mandatory")
        contract = c[:contract]
        reason = if !contract
                   "missing_contract"
                 elsif c[:change] != "unchanged"
                   "criterion_changed"
                 elsif contract.except("depends_on") != identity.except("depends_on")
                   "contract_identity_differs"
                 elsif Array(contract["depends_on"]).sort != identity.fetch("depends_on").sort
                   "contract_dependencies_differ"
                 end
        [c[:id], identity.merge("reason" => reason, "status" => "review_required")] if reason
      end.to_h
      row.merge(review_reasons: reasons, history: history, contract_requests: requests)
    end

    # Dependencies name issues, but only individual criteria declare edges.
    def recheck_plan(review, changed)
      roots = changed.uniq.sort
      rows = review.fetch(:issues)
      unknown = roots - rows.map { |row| row.fetch(:number) }
      raise ArgumentError, "select known prerequisites: #{unknown.inspect}" if roots.empty? || !unknown.empty?

      edges = Hash.new { |h, k| h[k] = [] }
      rows.each do |row|
        row.fetch(:criteria).each do |criterion|
          next unless criterion.fetch(:after)

          criterion[:after].fetch("depends_on").each do |parent|
            edges[parent] << [row.fetch(:number), criterion.fetch(:id)]
          end
        end
      end
      queue = roots.dup
      reached = roots.to_h { |n| [n, true] }
      targets = Hash.new { |h, k| h[k] = [] }
      queue.each do |parent|
        edges[parent].each do |number, id|
          targets[id] << parent
          next if reached[number]

          reached[number] = true
          queue << number
        end
      end
      { kind: "dependency_recheck_only", execution: "not_run", close_allowed: false,
        snapshot_sha256: review.fetch(:snapshot_sha256), checkout_head: review.fetch(:checkout_head),
        changed_issues: roots, targets: targets.sort.to_h.transform_values { |ids| ids.uniq.sort } }
    end

    def checkout_head
      sha, status = Open3.capture2(CheckoutGit::ENVIRONMENT, "git", "rev-parse", "--verify", "HEAD^{commit}", chdir: ROOT,
                                   err: File::NULL)
      raise ArgumentError, "cannot identify review checkout" unless status.success?

      sha.strip
    end

    def ledger_digests
      %w[issues.json resolution.json criterion_contracts.json audit_findings.json].to_h do |name|
        [name, Digest::SHA256.file(File.join(ROOT, name)).hexdigest]
      end
    end

    def build(snapshot, numbers, now: Time.now.utc)
      migration = numbers == :migration
      head = checkout_head
      digests = ledger_digests
      catalog = S.catalog_file(File.join(ROOT, "issues.json"))
      contracts = S.catalog_file(File.join(ROOT, "criterion_contracts.json")).fetch("criteria")
      S.validate_snapshot!(snapshot, now: now, max_age_hours: [snapshot.dig("freshness", "max_age_hours")&.to_f,
                                                             S::DEFAULT_MAX_AGE_HOURS].compact.min,
                           expected_repository_id: catalog.fetch("github_snapshot").fetch("repository_id"))
      entries = catalog.fetch("issues").to_h { |entry| [entry.fetch("number"), entry] }
      records = snapshot.fetch("issues").to_h { |record| [record.fetch("number"), record] }
      if migration
        numbers = (entries.keys | records.keys).sort
        audit = S.catalog_file(File.join(ROOT, "audit_findings.json")).fetch("issues")
      end
      raise ArgumentError, "select distinct issue numbers" if numbers.empty? || numbers.uniq != numbers
      resolution = S.catalog_file(File.join(ROOT, "resolution.json")).fetch("issues")
      root = File.realpath(File.join(ROOT, "../.."))
      cache = {}
      issues = numbers.map do |number|
        record = records.fetch(number) { raise ArgumentError, "missing issue ##{number}" }
        entry = entries[number]
        evidence = if entry
                     local_evidence(resolution.fetch(number.to_s), S.criterion_ids(entry), cache, root)
                   end
        row = issue(record, entry, contracts).merge(local_evidence: evidence)
        next row unless migration

        migration_row(row, entry, resolution[number.to_s], entry && audit.fetch(number.to_s))
      end
      report = { kind: "scope_review_only", close_allowed: false, repository_id: snapshot.fetch("repository_id"),
                 snapshot_sha256: S.snapshot_digest(snapshot), captured_at: snapshot.fetch("captured_at"),
                 summary: summary(issues), evidence_review: evidence_review(issues, resolution), issues: issues }
      raise ArgumentError, "checkout changed during review" unless head == checkout_head
      raise ArgumentError, "ledger changed during review" unless digests == ledger_digests

      report.merge!(checkout_head: head, ledger_sha256: digests)
      return report unless migration

      report[:summary][:scope_changes] = issues.filter_map { |i| i[:number] if i[:review_reasons].include?("scope_changed") }
      requests = issues.flat_map { |i| i[:contract_requests].values }
      report[:summary][:contract_requests] = requests.size
      report[:summary][:contract_review_reasons] = requests.map { |r| r.fetch("reason") }.tally
      report.merge(kind: "migration_review_only")
    end
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    raise ArgumentError, "Usage: ruby tools/assurance_scope_review.rb SNAPSHOT (--recheck-dependents NUMBER ... | --migration-review | --partial-58 | NUMBER [NUMBER ...])" unless ARGV.size >= 2
    snapshot = RailsFormal::AssuranceSync.catalog_file(ARGV.shift)
    review = RailsFormal::AssuranceScopeReview
    if ARGV.first == "--recheck-dependents"
      roots = ARGV.drop(1).map { |n| Integer(n, 10) }
      puts JSON.pretty_generate(review.recheck_plan(review.build(snapshot, :migration), roots))
      exit 0
    end
    numbers = case ARGV
              when ["--migration-review"] then :migration
              when ["--partial-58"] then review::PARTIAL_58
              else ARGV.map { |n| Integer(n, 10) }
              end
    puts JSON.pretty_generate(review.build(snapshot, numbers))
  rescue KeyError, ArgumentError, SystemCallError, JSON::ParserError => error
    warn "scope review: #{error.message}"
    exit 2
  end
end
