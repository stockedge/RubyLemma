# frozen_string_literal: true

require_relative "quote_recheck"

module RailsFormal
  # Advisory comparison of unsigned observations. Never restores prior approval.
  module QuoteImpact
    module_function

    def observations(run, decisions)
      calls = run.fetch("native").fetch("calls")
      events = run["method_events"]
      raise ArgumentError, "incomplete ABI calls" unless calls.is_a?(Array) && calls.size == decisions.size
      if events && !(events.is_a?(Array) && events.size == decisions.size)
        raise ArgumentError, "incomplete method events"
      end

      abi_errors = []
      order_errors = []
      boundaries = []
      decisions.each_with_index do |(input, response), index|
        call = calls[index]
        unless call.is_a?(Array) && call.size == 4 && call.take(2) == input && call.all?(Integer)
          raise ArgumentError, "misaligned ABI call at #{index}"
        end
        amount = input.last
        expected = amount == 751 ? [1, 0xA5A5A5A5] : [0, QuoteReference.decision(*input)[2]]
        actual = call.last(2)
        abi_errors << { input: input, expected: expected, observed: actual } unless actual == expected
        if events
          row = events[index]
          unless row.is_a?(Array) && row.take(2) == input && row.drop(2).all?(String)
            raise ArgumentError, "misaligned method events at #{index}"
          end
          order = %w[allowed? approved? quote_fee observe]
          order << "fee" if amount == 751
          order << "net"
          order_errors << { input: input, expected: order, observed: row.drop(2) } unless row.drop(2) == order
        end
        if [374, 375, 751].include?(amount)
          boundaries << { input: input, abi: actual, rails_fee: response[2], methods: events && events[index].drop(2) }
        end
      end
      { abi_differences: abi_errors, method_differences: events && order_errors, boundaries: boundaries }
    end

    def snapshot(report, side)
      quote = report.fetch("native_quote")
      raise ArgumentError, "expected W198.2" unless quote.fetch("task") == "W198.2"

      run = quote.fetch(side)
      rule = quote.fetch("static_rule")
      source = rule.fetch("source")
      observed = run.fetch("sources")["fee"]
      bound = observed.is_a?(Hash) && observed["file"] == File.basename(source.fetch("path")) &&
              observed["calls"].is_a?(Integer) && observed["calls"].positive? &&
              observed["sha256"] == source.fetch("sha256") &&
              observed["lines"] == source.fetch_values("line", "end_line")
      rows = run.fetch("decisions")
      raise ArgumentError, "expected quote rows" unless rows.is_a?(Array)

      decisions = {}
      rows.each do |row|
        unless row.is_a?(Array) && row.size == 6 && row.all?(Integer) &&
               row[2].between?(0, 1) && row[3].between?(0, 1) &&
               row[0].between?(0, 3) && row[1].between?(0, 751)
          raise ArgumentError, "invalid quote row"
        end
        key = row.take(2)
        raise ArgumentError, "duplicate quote input" if decisions.key?(key)

        decisions[key] = row.drop(2)
      end
      raise ArgumentError, "incomplete quote observations" unless decisions.size == 3008

      identity = {
        "source" => source.fetch("sha256"), "wrapper" => quote.fetch("wrapper_sha256"),
        "forwarder" => run.fetch("native").fetch("library_sha256"),
        "observed_backend" => run.fetch("native")["dependency_sha256"],
        "backend" => report.fetch(side).fetch("dependency_sha256"),
        "oracle" => report.fetch("oracle_sha256"), "symbol" => quote.fetch("symbol")
      }
      identity.except("symbol", "observed_backend").each_value do |digest|
        raise ArgumentError, "invalid digest" unless digest.is_a?(String) && digest.match?(/\A[0-9a-f]{64}\z/)
      end
      db = run.fetch("database")
      statements = db.fetch("statements")
      raise ArgumentError, "expected ordered SQL statements" unless statements.is_a?(Array)

      frames = db.fetch_values("before", "visible", "durable")
      raise ArgumentError, "expected database snapshots" unless frames.all?(Hash)

      { observations: observations(run, decisions), calls: run.dig("native", "calls"), events: run["method_events"],
        database_frames: frames,
        statements: statements, rule: rule.fetch("id"), location: source.slice("path", "line", "end_line"),
        identity: identity, dispatch: bound ? "source_correlated" : "unresolved",
        decisions: decisions, database_changes: run.fetch("database").fetch("changes") }
    end

    # Recompute from raw rows. The producer's comparisons are not inputs.
    def runtime_replay(report)
      replay = report.fetch("runtime_replay")
      raise ArgumentError, "expected W195.2" unless replay.fetch("task") == "W195.2"

      quote = report.fetch("native_quote")
      runs = [quote.fetch("before"), replay.fetch("upgrade"), replay.fetch("rollback")]
      records = runs.map do |run|
        runtime = run.fetch("runtime")
        %w[description revision executable_sha256 sqlite].each do |key|
          value = runtime.fetch(key)
          raise ArgumentError, "missing runtime #{key}" unless value.is_a?(String) && !value.strip.empty?
        end
        unless runtime["executable_sha256"].match?(/\A[0-9a-f]{64}\z/) &&
               runtime["gems"].is_a?(Hash) && !runtime["gems"].empty?
          raise ArgumentError, "invalid runtime identity"
        end
        report.merge("native_quote" => quote.merge("before" => run))
      end
      base, upgrade, rollback = records
      steps = { upgrade: compare(base, upgrade), rollback: compare(upgrade, rollback),
                restoration: compare(base, rollback) }
      issues = []
      if runs[0].dig("runtime", "revision") == runs[1].dig("runtime", "revision")
        issues << "upgrade_revision_unchanged"
      end
      issues << "runtime_not_restored" unless runs.first.fetch("runtime") == runs.last.fetch("runtime")
      %w[baseline upgrade rollback].zip(runs).each do |label, run|
        issues << "#{label}_rejections_mismatch" unless run["rejections"].eql?([422] * 7)
        issues << "#{label}_isolation_unconfirmed" unless run.dig("database", "read_uncommitted") == 0
      end
      { kind: "runtime_replay_impact", status: "full_recheck_required", normative_approved: false,
        runtimes: runs.map { |run| run.fetch("runtime") }, issues: issues, comparisons: steps }
    end

    def compare(base, head = nil)
      base_key = QuoteRecheck.context
      left = snapshot(base, "before")
      left[:reference] = QuoteReference.review(left.fetch(:decisions))
      right = head ? snapshot(head, "before") : snapshot(base, "after")
      recheck = QuoteRecheck.compare(left, right, base_key)
      recheck[:runtime] = QuoteRecheck.invalidations(base, head || base, head ? "before" : "after")
      changed = left[:identity].keys.select { |key| left[:identity][key] != right[:identity][key] }
      differences = left[:decisions].keys.sort.filter_map do |input|
        prior = left[:decisions].fetch(input)
        current = right[:decisions].fetch(input)
        { input: input, base: prior, head: current } unless prior == current
      end
      reasons = changed.map { |key| "#{key}_changed" }
      reasons << "rule_changed" if left[:rule] != right[:rule]
      reasons << "dispatch_unresolved" if [left, right].any? { |s| s[:dispatch] == "unresolved" }
      if [left, right].any? { |s| s[:identity]["observed_backend"] != s[:identity]["backend"] }
        reasons << "backend_observation_unresolved"
      end
      reasons << "response_changed" unless differences.empty?
      reasons << "abi_sequence_changed" unless left[:calls] == right[:calls]
      reasons << "method_sequence_changed" unless left[:events] == right[:events]
      %i[base head].zip([left, right]).each do |side, snapshot|
        observed = snapshot.fetch(:observations)
        reasons << "#{side}_abi_mismatch" unless observed[:abi_differences].empty?
        if observed[:method_differences].nil?
          reasons << "#{side}_method_events_missing"
        elsif !observed[:method_differences].empty?
          reasons << "#{side}_method_order_mismatch"
        end
        reasons << "#{side}_reference_mismatch" unless snapshot[:reference][:differences].empty?
      end
      if [left, right].any? { |s| s[:database_changes] != 0 || s[:database_frames].uniq.size != 1 || !s[:statements].empty? }
        reasons << "database_effect"
      end
      reasons << "database_frames_changed" unless left[:database_frames] == right[:database_frames]
      reasons << "sql_sequence_changed" unless left[:statements] == right[:statements]
      reasons.concat(%w[provider_unverified native_proof_unverified transitive_dependencies_unknown])
      { kind: "quote_impact", status: "full_recheck_required", normative_approved: false,
        base: left.except(:decisions, :database_frames, :statements, :calls, :events), head: right.except(:decisions, :database_frames, :statements, :calls, :events),
        recheck: recheck, reasons: reasons, differences: differences }
    end
  end
end
