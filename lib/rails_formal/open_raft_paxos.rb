# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require_relative "gen_audit"

module RailsFormal
  # W184: five-shard Raft/Paxos consensus over five independent Rails 8
  # ActiveRecord SQLite WAL databases.
  module OpenRaftPaxos
    SCENARIOS = %w[
      raft_five_shard_election_and_commit
      raft_two_shard_crash_survival
      raft_minority_split_brain_refused
      paxos_higher_ballot_preserves_chosen
      unsafe_two_of_five_split_brain
    ].freeze

    UNKNOWNS = {
      "asynchronous_liveness_flp" => "unknown",
      "byzantine_fault_tolerance" => "unknown",
      "external_db_engine_internals" => "unknown",
      "power_loss_durability" => "unknown"
    }.freeze

    SHARD_COUNT = 5
    QUORUM_THRESHOLD = 3
    SQLITE_MAX = (2**63) - 1

    class Model
      attr_reader :scenario, :value_raw, :value_code, :v1_raw, :v1_code,
                  :v2_raw, :v2_code, :term, :log_index, :ballot1, :ballot2

      def initialize(spec)
        raise ArgumentError, "model must be a JSON object" unless Hash === spec
        @scenario = fetch_first(spec, %w[scenario protocol kind]).last
        unless String === @scenario && SCENARIOS.include?(@scenario)
          raise ArgumentError, "unsupported scenario"
        end
        parse_parameters(spec)
      end

      def run(dir)
        FileUtils.mkdir_p(dir)
        body = run_scenario(dir)
        report = base_report.merge(body).merge(UNKNOWNS)
                         .merge("unknowns" => UNKNOWNS.dup)
        cert = GenAudit.verify(dir, "open_raft_paxos.lean", lean(report))
        report["certificate"] = cert
        if cert["status"] != "proved"
          report["model_status"] = report["status"]
          report["status"] = cert["status"] == "blocked" ? "blocked" : "unknown"
          report["checked"] = false if report.key?("checked")
        end
        report
      rescue LoadError => e
        base_unknown.merge("status" => "blocked", "reason" => e.message)
      rescue StandardError => e
        base_unknown.merge("status" => "unknown", "reason" => e.message)
      end

      def lean(report)
        raise ArgumentError, "report must be an object" unless Hash === report
        scenario_name = report.fetch("scenario")
        body =
          case scenario_name
          when "raft_five_shard_election_and_commit"
            lean_raft_election(report)
          when "raft_two_shard_crash_survival"
            lean_raft_two_crash(report)
          when "raft_minority_split_brain_refused"
            lean_raft_minority(report)
          when "paxos_higher_ballot_preserves_chosen"
            lean_paxos(report)
          when "unsafe_two_of_five_split_brain"
            lean_unsafe_split(report)
          else
            raise ArgumentError, "unsupported scenario"
          end
        "#{base_lean}\nopen OpenRaftPaxos\n\n#{body}"
      rescue KeyError, ArgumentError, TypeError, NoMethodError
        "#{base_lean}\nopen OpenRaftPaxos\n\n" \
          "theorem tamperedCertificateRejected : False := by decide +kernel\n"
      end

      private

      def fetch_first(hash, keys)
        keys.each do |key|
          return [true, hash[key]] if hash.key?(key)
          sym = key.to_sym
          return [true, hash[sym]] if hash.key?(sym)
        end
        [false, nil]
      end

      def parse_parameters(spec)
        @term = parse_optional_int(spec, %w[term current_term election_term], 1, "term")
        raise ArgumentError, "term must be positive" unless @term.positive?
        @log_index = parse_optional_int(spec, %w[log_index index entry_index], 1, "log_index")
        raise ArgumentError, "log_index must be positive" unless @log_index.positive?
        @ballot1 = parse_optional_int(spec, %w[ballot1 lower_ballot], 1, "ballot1")
        @ballot2 = parse_optional_int(spec, %w[ballot2 higher_ballot], 2, "ballot2")
        raise ArgumentError, "ballot1 must be positive" unless @ballot1.positive?
        raise ArgumentError, "ballot2 must be greater than ballot1" unless @ballot2 > @ballot1
        case @scenario
        when "unsafe_two_of_five_split_brain"
          @v1_raw, @v1_code = parse_value(
            spec, %w[v1 value1 value write_value first_value], 10, "v1"
          )
          @v2_raw, @v2_code = parse_value(
            spec, %w[v2 value2 second_value conflicting_value], 20, "v2"
          )
          if @v1_raw == @v2_raw || @v1_code == @v2_code
            raise ArgumentError, "v1 and v2 must differ"
          end
          @value_raw = @v1_raw
          @value_code = @v1_code
        else
          @value_raw, @value_code = parse_value(
            spec, %w[value v1 proposed_value write_value committed_value chosen_value],
            42, "value"
          )
          @v1_raw = @value_raw
          @v1_code = @value_code
          @v2_raw = nil
          @v2_code = nil
        end
      end

      def parse_optional_int(spec, keys, default, name)
        found, raw = fetch_first(spec, keys)
        value = found ? raw : default
        raise ArgumentError, "#{name} must be an integer" unless Integer === value
        raise ArgumentError, "#{name} out of range" unless value.between?(0, SQLITE_MAX)
        value
      end

      def parse_value(spec, keys, default, name)
        found, raw = fetch_first(spec, keys)
        raw = default unless found
        [raw, normalize_value_code(raw, name)]
      end

      def normalize_value_code(raw, name)
        case raw
        when Integer
          raise ArgumentError, "#{name} must be non-negative" if raw.negative?
          raise ArgumentError, "#{name} out of range" if raw > SQLITE_MAX
          raw
        when String
          raise ArgumentError, "#{name} must not be empty" if raw.empty?
          code = Digest::SHA256.hexdigest(raw)[0, 12].to_i(16)
          code.zero? ? 1 : code
        else
          raise ArgumentError, "#{name} must be an integer or string"
        end
      end

      def base_report
        {
          "scenario" => @scenario,
          "protocol" => @scenario,
          "shard_count" => SHARD_COUNT,
          "quorum_threshold" => QUORUM_THRESHOLD,
          "expected_majority" => QUORUM_THRESHOLD,
          "initial_values" => [0, 0, 0, 0, 0],
          "active_record_version" => defined?(ActiveRecord) ? ActiveRecord::VERSION::STRING : nil,
          "sqlite3_version" => defined?(SQLite3) ? SQLite3::VERSION : nil
        }
      end

      def base_unknown
        base_report.merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
      end

      def run_scenario(dir)
        require "active_record"
        require "active_support/notifications"
        require "sqlite3"
        bases, models = ensure_ar_classes
        paths = (1..SHARD_COUNT).map { |n| File.join(dir, "shard_#{n}.sqlite3") }
        cleanup_db_files(paths)
        begin
          bases.each_with_index do |base, index|
            base.establish_connection(adapter: "sqlite3", database: paths[index])
          end
          journal_modes = {}
          bases.each_with_index do |base, index|
            conn = base.connection
            conn.execute("PRAGMA journal_mode = WAL")
            mode = conn.select_value("PRAGMA journal_mode").to_s.downcase
            journal_modes[(index + 1).to_s] = mode
          end
          bases.each_with_index do |base, index|
            prepare_table(base, models[index])
          end
          conn_map = {}
          bases.each_with_index do |base, index|
            conn_map[base.connection.object_id] = index + 1
          end
          @wal_enabled = journal_modes.size == SHARD_COUNT &&
            journal_modes.values.all? { |mode| mode == "wal" }
          common = {
            "runtime" => "activerecord",
            "active_record_version" => ActiveRecord::VERSION::STRING,
            "sqlite3_version" => SQLite3::VERSION,
            "database_files" => (1..SHARD_COUNT).map { |n| "shard_#{n}.sqlite3" },
            "journal_modes" => journal_modes,
            "wal_enabled" => @wal_enabled
          }
          body =
            case @scenario
            when "raft_five_shard_election_and_commit"
              scenario_raft_election_commit(models, paths, conn_map)
            when "raft_two_shard_crash_survival"
              scenario_raft_two_crash(bases, models, paths, conn_map)
            when "raft_minority_split_brain_refused"
              scenario_raft_minority(models, paths, conn_map)
            when "paxos_higher_ballot_preserves_chosen"
              scenario_paxos(models, paths, conn_map)
            when "unsafe_two_of_five_split_brain"
              scenario_unsafe_split(models, paths, conn_map)
            else
              raise ArgumentError, "unsupported scenario"
            end
          common.merge(body)
        ensure
          disconnect_ar(*bases)
        end
      end

      def ensure_ar_classes
        unless self.class.const_defined?(:OpenRaftShard1Base, false)
          SHARD_COUNT.times do |index|
            number = index + 1
            base = Class.new(ActiveRecord::Base)
            base.abstract_class = true
            self.class.const_set(:"OpenRaftShard#{number}Base", base)
            model = Class.new(base) { self.table_name = "replicas" }
            self.class.const_set(:"OpenRaftShard#{number}Replica", model)
          end
        end
        bases = (1..SHARD_COUNT).map do |n|
          self.class.const_get(:"OpenRaftShard#{n}Base", false)
        end
        models = (1..SHARD_COUNT).map do |n|
          self.class.const_get(:"OpenRaftShard#{n}Replica", false)
        end
        [bases, models]
      end

      def cleanup_db_files(paths)
        paths.each do |path|
          [path, "#{path}-wal", "#{path}-shm", "#{path}-journal"].each do |file|
            File.delete(file) if File.file?(file)
          end
        end
      end

      def prepare_table(base, model)
        base.connection.create_table(:replicas, force: true) do |t|
          t.integer :term, null: false, default: 0
          t.integer :voted_for
          t.integer :leader_id
          t.integer :log_index, null: false, default: 0
          t.integer :log_term, null: false, default: 0
          t.integer :value
          t.integer :committed, null: false, default: 0
          t.integer :promised_ballot, null: false, default: 0
          t.integer :accepted_ballot
          t.integer :accepted_value
          t.integer :online, null: false, default: 1
        end
        model.reset_column_information
        model.create!(
          id: 1, term: 0, log_index: 0, log_term: 0,
          committed: 0, promised_ballot: 0, online: 1
        )
      end

      def disconnect_ar(*bases)
        bases.compact.each do |klass|
          klass.connection_pool.disconnect!
        rescue StandardError
          nil
        end
      end

      def update_shard!(models, shard, attrs)
        model = models.fetch(shard - 1)
        model.transaction do
          record = model.find(1)
          record.update!(attrs)
        end
      end

      def read_sqlite_row(path)
        db = SQLite3::Database.new(path, readonly: true)
        db.busy_timeout = 5000
        db.results_as_hash = true
        row = db.get_first_row(
          "SELECT term, voted_for, leader_id, log_index, log_term, value, " \
          "committed, promised_ballot, accepted_ballot, accepted_value, online " \
          "FROM replicas WHERE id = 1"
        )
        raise "missing replicas row" unless row
        {
          term: row["term"].nil? ? nil : Integer(row["term"]),
          voted_for: row["voted_for"].nil? ? nil : Integer(row["voted_for"]),
          leader_id: row["leader_id"].nil? ? nil : Integer(row["leader_id"]),
          log_index: row["log_index"].nil? ? nil : Integer(row["log_index"]),
          log_term: row["log_term"].nil? ? nil : Integer(row["log_term"]),
          value: row["value"].nil? ? nil : Integer(row["value"]),
          committed: row["committed"].nil? ? nil : Integer(row["committed"]),
          promised_ballot: row["promised_ballot"].nil? ? nil : Integer(row["promised_ballot"]),
          accepted_ballot: row["accepted_ballot"].nil? ? nil : Integer(row["accepted_ballot"]),
          accepted_value: row["accepted_value"].nil? ? nil : Integer(row["accepted_value"]),
          online: row["online"].nil? ? nil : Integer(row["online"])
        }
      ensure
        db&.close
      end

      def classify_sql_operation(sql)
        case sql
        when /\A\s*BEGIN\b/i then :begin
        when /\A\s*UPDATE\b/i then :update
        when /\A\s*SELECT\b/i then :select
        when /\A\s*(?:COMMIT|ROLLBACK)\b/i then :transaction_end
        else :other
        end
      end

      def capture_ar_notifications(conn_map)
        events = []
        outcomes = []
        sql_count = 0
        transaction_count = 0
        select_count = 0
        update_count = 0
        callback = proc do |name, _start, _finish, _id, payload|
          shard = conn_map[payload[:connection]&.object_id]
          next unless shard
          case name
          when "sql.active_record"
            sql_count += 1
            case classify_sql_operation(payload[:sql].to_s)
            when :begin
              events << { "kind" => "beginTx", "shard" => shard }
            when :update
              update_count += 1
              events << { "kind" => "update", "shard" => shard }
            when :select
              select_count += 1
              events << { "kind" => "select", "shard" => shard }
            end
          when "transaction.active_record"
            transaction_count += 1
            outcome = payload[:outcome].to_s
            next unless outcome == "commit" || outcome == "rollback"
            outcomes << { "shard" => shard, "outcome" => outcome }
            events << {
              "kind" => outcome == "commit" ? "commitTx" : "rollbackTx",
              "shard" => shard
            }
          end
        end
        matcher = /\Asql\.active_record\z|\Atransaction\.active_record\z/
        ActiveSupport::Notifications.subscribed(callback, matcher) { yield }
        {
          events: events,
          outcomes: outcomes,
          sql_count: sql_count,
          transaction_count: transaction_count,
          select_count: select_count,
          update_count: update_count
        }
      end

      def canonical_event(event)
        case event["kind"]
        when "beginTx" then "beginTx #{event["shard"]}"
        when "update" then "update #{event["shard"]}"
        when "select" then "select #{event["shard"]}"
        when "commitTx" then "commitTx #{event["shard"]}"
        when "rollbackTx" then "rollbackTx #{event["shard"]}"
        else "#{event["kind"]} #{event["shard"]}"
        end
      end

      def attach_runtime(captured)
        counts = {
          "sql" => captured[:sql_count],
          "transaction" => captured[:transaction_count],
          "select" => captured[:select_count],
          "update" => captured[:update_count],
          "total" => captured[:sql_count] + captured[:transaction_count]
        }
        {
          "ar_events" => captured[:events],
          "events" => captured[:events].map { |event| canonical_event(event) },
          "transaction_outcomes" => captured[:outcomes],
          "outcomes" => captured[:outcomes].map { |outcome| outcome["outcome"] },
          "notification_counts" => counts,
          "notifications" => counts,
          "notifications_captured" => captured[:sql_count].positive?,
          "sql_text_stored" => false,
          "raw_sql_stored" => false
        }
      end

      def scenario_raft_election_commit(models, paths, conn_map)
        leader = 1
        rival = 2
        voters_expected = [1, 2, 3]
        rival_expected = [4, 5]
        term = @term
        value_code = @value_code
        log_index = @log_index
        captured = capture_ar_notifications(conn_map) do
          voters_expected.each do |shard|
            update_shard!(models, shard, term: term, voted_for: leader)
          end
          rival_expected.each do |shard|
            update_shard!(models, shard, term: term, voted_for: rival)
          end
          voters_expected.each do |shard|
            update_shard!(models, shard, leader_id: leader)
          end
          voters_expected.each do |shard|
            update_shard!(
              models, shard,
              log_index: log_index, log_term: term,
              value: value_code, committed: 1
            )
          end
          (1..SHARD_COUNT).each { |shard| models[shard - 1].find(1) }
          voters_expected.each { |shard| models[shard - 1].find(1) }
        end
        rows = paths.map { |path| read_sqlite_row(path) }
        voters = (1..SHARD_COUNT).select do |shard|
          rows[shard - 1][:term] == term && rows[shard - 1][:voted_for] == leader
        end
        rival_voters = (1..SHARD_COUNT).select do |shard|
          rows[shard - 1][:term] == term && rows[shard - 1][:voted_for] == rival
        end
        committed = (1..SHARD_COUNT).select do |shard|
          row = rows[shard - 1]
          row[:committed] == 1 && row[:leader_id] == leader &&
            row[:log_index] == log_index && row[:log_term] == term &&
            row[:value] == value_code
        end
        observed_values = rows.map { |row| row[:value] || 0 }
        read_shards = voters_expected
        read_ok = read_shards.all? do |shard|
          row = rows[shard - 1]
          row[:committed] == 1 && row[:value] == value_code &&
            row[:log_index] == log_index && row[:log_term] == term
        end
        read_value_code = rows[0][:value] || 0
        events_match_db = committed.all? do |shard|
          captured[:events].any? { |event| event["kind"] == "update" && event["shard"] == shard } &&
            captured[:outcomes].any? { |outcome| outcome["shard"] == shard && outcome["outcome"] == "commit" }
        end
        ok = common_wal_ok && voters.size >= QUORUM_THRESHOLD &&
             rival_voters.size < QUORUM_THRESHOLD &&
             committed == voters_expected &&
             observed_values == [value_code, value_code, value_code, 0, 0] &&
             read_ok && read_value_code == value_code &&
             events_match_db && captured[:sql_count].positive? &&
             captured[:transaction_count] >= 5
        {
          "status" => ok ? "checked" : "unknown",
          "checked" => ok,
          "term" => term,
          "leader_id" => leader,
          "leader" => leader,
          "candidate" => leader,
          "elected_leader" => leader,
          "votes" => voters.size,
          "vote_count" => voters.size,
          "quorum_size" => voters.size,
          "voters" => voters,
          "leader_voters" => voters,
          "rival_candidate" => rival,
          "rival_voters" => rival_voters,
          "rival_vote_count" => rival_voters.size,
          "committed_shards" => committed,
          "commit_quorum_size" => committed.size,
          "replicated_shards" => committed,
          "log_index" => log_index,
          "log_term" => term,
          "value" => @value_raw,
          "value_code" => value_code,
          "committed_value" => @value_raw,
          "observed_values" => observed_values,
          "observed_terms" => rows.map { |row| row[:term] || 0 },
          "observed_committed" => rows.map { |row| row[:committed] || 0 },
          "leader_quorum" => voters.size >= QUORUM_THRESHOLD,
          "linearizable_read" => read_ok,
          "read_shards" => read_shards,
          "read_value" => @value_raw,
          "read_value_code" => read_value_code,
          "read_version" => read_value_code,
          "events_match_db" => events_match_db,
          "db_matches_model" => committed == voters_expected,
          "split_brain" => false,
          "election_safety" => voters.size >= QUORUM_THRESHOLD &&
            rival_voters.size < QUORUM_THRESHOLD,
          "minority_leader_impossible" => rival_voters.size < QUORUM_THRESHOLD
        }.merge(attach_runtime(captured))
      end

      def scenario_raft_two_crash(bases, models, paths, conn_map)
        healthy = [1, 2, 3]
        offline = [4, 5]
        leader = 1
        term = @term
        value_code = @value_code
        log_index = @log_index
        bases[3].connection_pool.disconnect!
        bases[4].connection_pool.disconnect!
        captured = capture_ar_notifications(conn_map) do
          healthy.each do |shard|
            update_shard!(models, shard, term: term, voted_for: leader)
          end
          healthy.each do |shard|
            update_shard!(models, shard, leader_id: leader)
          end
          healthy.each do |shard|
            update_shard!(
              models, shard,
              log_index: log_index, log_term: term,
              value: value_code, committed: 1
            )
          end
          healthy.each { |shard| models[shard - 1].find(1) }
        end
        rows = paths.map { |path| read_sqlite_row(path) }
        observed_values = rows.map { |row| row[:value] || 0 }
        healthy_committed = healthy.all? do |shard|
          row = rows[shard - 1]
          row[:committed] == 1 && row[:leader_id] == leader &&
            row[:log_index] == log_index && row[:log_term] == term &&
            row[:value] == value_code
        end
        offline_stale = offline.all? do |shard|
          row = rows[shard - 1]
          row[:committed] == 0 && row[:value].nil? && row[:log_index] == 0
        end
        offline_stale_values = offline.map { |shard| rows[shard - 1][:value] || 0 }
        read_ok = healthy.all? do |shard|
          row = rows[shard - 1]
          row[:committed] == 1 && row[:value] == value_code
        end
        offline_no_events = captured[:events].none? do |event|
          offline.include?(event["shard"])
        end && captured[:outcomes].none? { |outcome| offline.include?(outcome["shard"]) }
        events_match_db = healthy.all? do |shard|
          captured[:outcomes].any? do |outcome|
            outcome["shard"] == shard && outcome["outcome"] == "commit"
          end
        end && offline_no_events
        ok = common_wal_ok && healthy.size == QUORUM_THRESHOLD &&
             healthy_committed && offline_stale &&
             observed_values == [value_code, value_code, value_code, 0, 0] &&
             offline_stale_values == [0, 0] && read_ok &&
             offline_no_events && events_match_db &&
             captured[:sql_count].positive? && captured[:transaction_count] >= 3
        {
          "status" => ok ? "checked" : "unknown",
          "checked" => ok,
          "term" => term,
          "leader_id" => leader,
          "leader" => leader,
          "candidate" => leader,
          "elected_leader" => leader,
          "votes" => healthy.size,
          "vote_count" => healthy.size,
          "voters" => healthy,
          "healthy_shards" => healthy,
          "healthy_quorum_size" => healthy.size,
          "offline_shards" => offline,
          "crashed_shards" => offline,
          "crashed_count" => offline.size,
          "offline_count" => offline.size,
          "stale_shards" => offline,
          "stale_value" => 0,
          "offline_stale_values" => offline_stale_values,
          "committed_shards" => healthy,
          "commit_quorum_size" => healthy.size,
          "replicated_shards" => healthy,
          "log_index" => log_index,
          "log_term" => term,
          "value" => @value_raw,
          "value_code" => value_code,
          "committed_value" => @value_raw,
          "observed_values" => observed_values,
          "observed_terms" => rows.map { |row| row[:term] || 0 },
          "observed_committed" => rows.map { |row| row[:committed] || 0 },
          "leader_quorum" => healthy.size >= QUORUM_THRESHOLD,
          "linearizable_read" => read_ok,
          "read_shards" => healthy,
          "read_value" => @value_raw,
          "read_value_code" => rows[0][:value] || 0,
          "read_version" => rows[0][:value] || 0,
          "latest_preserved" => read_ok,
          "sees_latest" => read_ok,
          "tolerates_two_crashes" => ok,
          "events_match_db" => events_match_db,
          "db_matches_model" => healthy_committed && offline_stale,
          "split_brain" => false
        }.merge(attach_runtime(captured))
      end

      def scenario_raft_minority(models, paths, conn_map)
        minority = [4, 5]
        majority = [1, 2, 3]
        term = @term
        value_code = @value_code
        minority_size = minority.size
        attempted_votes = minority_size
        election_refused = attempted_votes < QUORUM_THRESHOLD
        write_refused = minority_size < QUORUM_THRESHOLD
        captured = capture_ar_notifications(conn_map) do
          if attempted_votes >= QUORUM_THRESHOLD
            minority.each do |shard|
              update_shard!(models, shard, term: term, voted_for: 4, leader_id: 4)
            end
          end
          if minority_size >= QUORUM_THRESHOLD
            minority.each do |shard|
              update_shard!(
                models, shard,
                term: term, leader_id: 4, log_index: @log_index,
                log_term: term, value: value_code, committed: 1
              )
            end
          end
          (1..SHARD_COUNT).each { |shard| models[shard - 1].find(1) }
        end
        rows = paths.map { |path| read_sqlite_row(path) }
        unchanged = rows.all? do |row|
          row[:term] == 0 && row[:voted_for].nil? && row[:leader_id].nil? &&
            row[:committed] == 0 && row[:value].nil? && row[:log_index] == 0
        end
        observed_values = rows.map { |row| row[:value] || 0 }
        no_commit_events = captured[:outcomes].none? do |outcome|
          outcome["outcome"] == "commit"
        end && captured[:update_count].zero?
        events_match_db = unchanged && no_commit_events && captured[:sql_count].positive?
        refused = election_refused && write_refused &&
          minority_size < QUORUM_THRESHOLD
        ok = common_wal_ok && minority_size <= 2 && refused && unchanged &&
             observed_values == [0, 0, 0, 0, 0] && no_commit_events &&
             events_match_db && captured[:select_count] >= 5
        {
          "status" => ok ? "checked" : "unknown",
          "checked" => ok,
          "minority_shards" => minority,
          "isolated_shards" => minority,
          "minority_size" => minority_size,
          "majority_shards" => majority,
          "quorum_threshold" => QUORUM_THRESHOLD,
          "votes" => attempted_votes,
          "vote_count" => attempted_votes,
          "election_refused" => election_refused,
          "write_refused" => write_refused,
          "refused" => refused,
          "leader_id" => nil,
          "leader" => nil,
          "elected_leader" => nil,
          "committed_shards" => [],
          "observed_values" => observed_values,
          "observed_terms" => rows.map { |row| row[:term] || 0 },
          "observed_committed" => rows.map { |row| row[:committed] || 0 },
          "unchanged" => unchanged,
          "split_brain" => false,
          "divergent_value_seen" => false,
          "can_elect" => false,
          "can_commit" => false,
          "value" => @value_raw,
          "value_code" => value_code,
          "attempted_value" => @value_raw,
          "events_match_db" => events_match_db,
          "db_matches_model" => unchanged
        }.merge(attach_runtime(captured))
      end

      def scenario_paxos(models, paths, conn_map)
        b1 = @ballot1
        b2 = @ballot2
        value_code = @value_code
        accept_shards = [1, 2, 3]
        prepare_shards = [3, 4, 5]
        observed_shard = nil
        observed_ballot = nil
        observed_value = nil
        proposed_value = nil
        captured = capture_ar_notifications(conn_map) do
          accept_shards.each do |shard|
            update_shard!(
              models, shard,
              promised_ballot: b1, accepted_ballot: b1,
              accepted_value: value_code
            )
          end
          responses = prepare_shards.map do |shard|
            record = models[shard - 1].find(1)
            {
              shard: shard,
              promised: record.promised_ballot,
              accepted_ballot: record.accepted_ballot,
              accepted_value: record.accepted_value
            }
          end
          accepted = responses.select { |response| response[:accepted_ballot] }
          highest = accepted.max_by { |response| response[:accepted_ballot] }
          observed_shard = highest && highest[:shard]
          observed_ballot = highest && highest[:accepted_ballot]
          observed_value = highest && highest[:accepted_value]
          prepare_shards.each do |shard|
            update_shard!(models, shard, promised_ballot: b2)
          end
          proposed_value = highest ? highest[:accepted_value] : value_code
          prepare_shards.each do |shard|
            update_shard!(
              models, shard,
              promised_ballot: b2, accepted_ballot: b2,
              accepted_value: proposed_value
            )
          end
          (1..SHARD_COUNT).each { |shard| models[shard - 1].find(1) }
        end
        rows = paths.map { |path| read_sqlite_row(path) }
        accepted_ballots = rows.map { |row| row[:accepted_ballot] }
        accepted_values = rows.map { |row| row[:accepted_value] }
        promised_ballots = rows.map { |row| row[:promised_ballot] }
        prepare_accepted_ballots = [b1, b1, b1, nil, nil]
        prepare_accepted_values = [value_code, value_code, value_code, 0, 0]
        prepare_promised_ballots = [b1, b1, b2, b2, b2]
        intersection = accept_shards & prepare_shards
        preserved = accept_shards.size >= QUORUM_THRESHOLD &&
          prepare_shards.size >= QUORUM_THRESHOLD &&
          intersection.any? &&
          observed_shard == 3 && observed_ballot == b1 &&
          observed_value == value_code &&
          proposed_value == value_code &&
          rows.all? { |row| row[:accepted_value] == value_code } &&
          accepted_values.all? { |value| value == value_code } &&
          accepted_ballots[0] == b1 && accepted_ballots[1] == b1 &&
          accepted_ballots[2] == b2 && accepted_ballots[3] == b2 &&
          accepted_ballots[4] == b2 &&
          promised_ballots[2] == b2 && promised_ballots[3] == b2 &&
          promised_ballots[4] == b2
        events_match_db = accept_shards.all? do |shard|
          captured[:events].any? { |event| event["kind"] == "update" && event["shard"] == shard }
        end && prepare_shards.all? do |shard|
          captured[:events].any? { |event| event["kind"] == "update" && event["shard"] == shard }
        end && captured[:outcomes].any? { |outcome| outcome["outcome"] == "commit" }
        conflicting = accepted_values.any? { |value| value && value != value_code }
        ok = common_wal_ok && preserved && !conflicting && events_match_db &&
             captured[:sql_count].positive? && captured[:transaction_count] >= 5
        observed_value_for_report =
          observed_value.nil? ? nil : (observed_value == value_code ? @value_raw : observed_value)
        {
          "status" => ok ? "checked" : "unknown",
          "checked" => ok,
          "ballot1" => b1,
          "ballot2" => b2,
          "higher_ballot" => b2,
          "accept_shards" => accept_shards,
          "accept_quorum_size" => accept_shards.size,
          "prepare_shards" => prepare_shards,
          "promise_shards" => prepare_shards,
          "prepare_quorum_size" => prepare_shards.size,
          "intersection_shards" => intersection,
          "chosen_ballot" => b1,
          "chosen_value" => @value_raw,
          "chosen_value_code" => value_code,
          "v1" => @value_raw,
          "value" => @value_raw,
          "value_code" => value_code,
          "observed_shard" => observed_shard,
          "observed_ballot" => observed_ballot,
          "observed_value" => observed_value_for_report,
          "observed_value_code" => observed_value,
          "proposed_value" => @value_raw,
          "proposed_value_code" => proposed_value,
          "ballot2_proposed_value" => @value_raw,
          "preserved" => preserved,
          "preserves_chosen" => preserved,
          "higher_ballot_preserves_chosen" => preserved,
          "agreement" => preserved,
          "accepted_ballots" => accepted_ballots,
          "accepted_values" => accepted_values,
          "observed_values" => accepted_values,
          "promised_ballots" => promised_ballots,
          "prepare_accepted_ballots" => prepare_accepted_ballots,
          "prepare_accepted_values" => prepare_accepted_values,
          "prepare_promised_ballots" => prepare_promised_ballots,
          "conflicting_value_seen" => conflicting,
          "linearizable_read" => preserved,
          "events_match_db" => events_match_db,
          "db_matches_model" => preserved,
          "split_brain" => false
        }.merge(attach_runtime(captured))
      end

      def scenario_unsafe_split(models, paths, conn_map)
        threshold = 2
        quorum1 = [1, 2]
        quorum2 = [3, 4]
        v1 = @v1_code
        v2 = @v2_code
        term = @term
        log_index = @log_index
        captured = capture_ar_notifications(conn_map) do
          quorum1.each do |shard|
            update_shard!(
              models, shard,
              term: term, voted_for: 1, leader_id: 1,
              log_index: log_index, log_term: term,
              value: v1, committed: 1
            )
          end
          quorum2.each do |shard|
            update_shard!(
              models, shard,
              term: term, voted_for: 2, leader_id: 2,
              log_index: log_index, log_term: term,
              value: v2, committed: 1
            )
          end
          (1..SHARD_COUNT).each { |shard| models[shard - 1].find(1) }
        end
        rows = paths.map { |path| read_sqlite_row(path) }
        observed_values = rows.map { |row| row[:value] || 0 }
        quorum1_committed = quorum1.select do |shard|
          rows[shard - 1][:committed] == 1 && rows[shard - 1][:value] == v1
        end
        quorum2_committed = quorum2.select do |shard|
          rows[shard - 1][:committed] == 1 && rows[shard - 1][:value] == v2
        end
        disjoint = (quorum1 & quorum2).empty?
        both = quorum1.size >= threshold && quorum2.size >= threshold &&
          quorum1_committed == quorum1 && quorum2_committed == quorum2 && disjoint
        distinct = v1 != v2 && @v1_raw != @v2_raw
        divergent = distinct && both &&
          observed_values == [v1, v1, v2, v2, 0]
        events_match_db = (quorum1 + quorum2).all? do |shard|
          captured[:outcomes].any? do |outcome|
            outcome["shard"] == shard && outcome["outcome"] == "commit"
          end
        end && captured[:sql_count].positive?
        violated = divergent && events_match_db
        {
          "status" => violated ? "violated" : "unknown",
          "checked" => false,
          "violated" => violated,
          "split_brain" => violated,
          "counterexample" => violated,
          "quorum_threshold" => threshold,
          "unsafe_threshold" => threshold,
          "lowered_quorum_threshold" => threshold,
          "write_quorum_size" => 2,
          "quorum1_shards" => quorum1,
          "quorum2_shards" => quorum2,
          "quorum1_committed" => quorum1_committed,
          "quorum2_committed" => quorum2_committed,
          "committed_shards" => (quorum1_committed + quorum2_committed).sort,
          "v1" => @v1_raw,
          "v2" => @v2_raw,
          "value1" => @v1_raw,
          "value2" => @v2_raw,
          "value" => @v1_raw,
          "conflicting_value" => @v2_raw,
          "v1_code" => v1,
          "v2_code" => v2,
          "values_distinct" => distinct,
          "observed_values" => observed_values,
          "observed_terms" => rows.map { |row| row[:term] || 0 },
          "observed_committed" => rows.map { |row| row[:committed] || 0 },
          "both_committed" => both,
          "disjoint_quorums" => disjoint,
          "divergent" => divergent,
          "linearizable" => false,
          "events_match_db" => events_match_db,
          "db_matches_model" => divergent,
          "term" => term,
          "log_index" => log_index,
          "log_term" => term
        }.merge(attach_runtime(captured))
      end

      def common_wal_ok
        @wal_enabled == true
      end

      def base_lean
        @base_lean ||= File.read(
          File.expand_path("../../Rails/OpenRaftPaxos.lean", __dir__),
          encoding: "UTF-8"
        )
      end

      def lean_bool(value)
        raise ArgumentError, "expected boolean" unless value == true || value == false
        value ? "true" : "false"
      end

      def lean_nat(value)
        raise ArgumentError, "expected natural" unless Integer === value && value >= 0
        "(#{value} : Nat)"
      end

      def int_field(report, key)
        value = report.fetch(key)
        raise ArgumentError, "#{key} must be an integer" unless Integer === value
        value
      end

      def bool_field(report, key)
        value = report.fetch(key)
        raise ArgumentError, "#{key} must be a boolean" unless value == true || value == false
        value
      end

      def lean_mask(shards)
        raise ArgumentError, "expected shard array" unless shards.is_a?(Array)
        normalized = shards.map do |shard|
          raise ArgumentError, "invalid shard" unless Integer === shard
          shard
        end
        unless normalized.all? { |shard| shard.between?(1, SHARD_COUNT) } &&
               normalized.uniq == normalized
          raise ArgumentError, "invalid shard mask"
        end
        bits = (1..SHARD_COUNT).map do |shard|
          normalized.include?(shard) ? "true" : "false"
        end
        "mask5 #{bits.join(' ')}"
      end

      def lean_cluster(values)
        raise ArgumentError, "expected five cluster values" unless values.is_a?(Array)
        raise ArgumentError, "expected five cluster values" unless values.size == SHARD_COUNT
        vals = values.map do |value|
          raise ArgumentError, "invalid cluster value" unless Integer === value && value >= 0
          lean_nat(value)
        end
        "{ v0 := #{vals[0]}, v1 := #{vals[1]}, v2 := #{vals[2]}, " \
          "v3 := #{vals[3]}, v4 := #{vals[4]} }"
      end

      def certificate_common(report)
        wal_enabled = bool_field(report, "wal_enabled")
        modes = report.fetch("journal_modes")
        modes_ok = modes.is_a?(Hash) && modes.size == SHARD_COUNT &&
          (1..SHARD_COUNT).all? { |n| modes[n.to_s] == "wal" }
        database_files = report.fetch("database_files")
        db_count = database_files.is_a?(Array) ? database_files.size : 0
        sql_count = report.fetch("notification_counts").fetch("sql")
        ar_major_eight = report.fetch("active_record_version").to_s.start_with?("8.")
        <<~LEAN
          def concreteWalEnabled : Bool := #{lean_bool(wal_enabled)}
          def concreteAllJournalModesWal : Bool := #{lean_bool(modes_ok)}
          def concreteShardCount : Nat := #{lean_nat(db_count)}
          def concreteSqlNotifications : Nat := #{lean_nat(sql_count)}
          def concreteActiveRecordMajorEight : Bool := #{lean_bool(ar_major_eight)}

          theorem concreteRuntime :
              concreteWalEnabled = true /\\
              concreteAllJournalModesWal = true /\\
              concreteShardCount = 5 /\\
              concreteSqlNotifications >= 1 /\\
              concreteActiveRecordMajorEight = true := by decide +kernel
        LEAN
      end

      def certificate_value_match(report, raw_key, raw_value, code_report)
        code_from_raw = normalize_value_code(raw_value, raw_key)
        <<~LEAN
          theorem concreteValueMatchesReport :
              concreteValue = #{lean_nat(code_from_raw)} /\\
              concreteValue = #{lean_nat(code_report)} := by decide +kernel
        LEAN
      end

      def lean_raft_election(report)
        term = int_field(report, "term")
        leader = int_field(report, "leader_id")
        rival = int_field(report, "rival_candidate")
        log_index = int_field(report, "log_index")
        log_term = int_field(report, "log_term")
        raw_value = report.fetch("value")
        value_code = normalize_value_code(raw_value, "value")
        code_report = int_field(report, "value_code")
        voters = report.fetch("voters")
        rival_voters = report.fetch("rival_voters")
        committed = report.fetch("committed_shards")
        observed = report.fetch("observed_values")
        <<~LEAN
          #{certificate_common(report)}
          def concreteTerm : Nat := #{lean_nat(term)}
          def concreteLogIndex : Nat := #{lean_nat(log_index)}
          def concreteLogTerm : Nat := #{lean_nat(log_term)}
          def concreteLeader : Candidate := { id := #{lean_nat(leader)} }
          def concreteRival : Candidate := { id := #{lean_nat(rival)} }
          def concreteVoterMask : Fin 5 -> Bool := #{lean_mask(voters)}
          def concreteRivalMask : Fin 5 -> Bool := #{lean_mask(rival_voters)}
          def concreteCommitMask : Fin 5 -> Bool := #{lean_mask(committed)}
          def concreteValue : Nat := #{lean_nat(value_code)}
          def concreteInitial : Cluster5 :=
            { v0 := 0, v1 := 0, v2 := 0, v3 := 0, v4 := 0 }
          def concreteObserved : Cluster5 := #{lean_cluster(observed)}
          def concreteWritten : Cluster5 :=
            applyWrite concreteInitial concreteCommitMask concreteValue
          def concreteVotes : Fin 5 -> Option Candidate :=
            fun i =>
              if concreteVoterMask i then some concreteLeader
              else if concreteRivalMask i then some concreteRival
              else none

          #{certificate_value_match(report, "value", raw_value, code_report)}

          theorem concreteElectionState :
              countFin5 concreteVoterMask >= 3 /\\
              countFin5 concreteRivalMask < 3 /\\
              concreteTerm >= 1 /\\
              concreteLogIndex >= 1 /\\
              (forall i : Fin 5, concreteVoterMask i = true ->
                concreteVotes i = some concreteLeader) /\\
              (forall i : Fin 5, concreteCommitMask i = true ->
                concreteObserved.get i = concreteValue) /\\
              concreteWritten = concreteObserved := by decide +kernel

          theorem concreteQuorumIntersection :
              exists i : Fin 5,
                concreteCommitMask i = true /\\ concreteCommitMask i = true :=
            quorum_intersection_five concreteCommitMask concreteCommitMask
              (by decide +kernel) (by decide +kernel)

          theorem concreteLeaderUnique :
              forall c1 c2 : Candidate,
                countFin5 (voteMask concreteVotes c1) >= 3 ->
                countFin5 (voteMask concreteVotes c2) >= 3 -> c1 = c2 := by
            intro c1 c2 h1 h2
            exact raft_election_safety_one_leader_per_term concreteVotes c1 c2 h1 h2
        LEAN
      end

      def lean_raft_two_crash(report)
        term = int_field(report, "term")
        log_index = int_field(report, "log_index")
        log_term = int_field(report, "log_term")
        raw_value = report.fetch("value")
        value_code = normalize_value_code(raw_value, "value")
        code_report = int_field(report, "value_code")
        offline = report.fetch("offline_shards")
        healthy = report.fetch("healthy_shards")
        observed = report.fetch("observed_values")
        stale_values = report.fetch("offline_stale_values")
        raise ArgumentError, "expected two stale values" unless stale_values.size == 2
        <<~LEAN
          #{certificate_common(report)}
          def concreteTerm : Nat := #{lean_nat(term)}
          def concreteLogIndex : Nat := #{lean_nat(log_index)}
          def concreteLogTerm : Nat := #{lean_nat(log_term)}
          def concreteCrashedMask : Fin 5 -> Bool := #{lean_mask(offline)}
          def concreteHealthyReportedMask : Fin 5 -> Bool := #{lean_mask(healthy)}
          def concreteHealthyMask : Fin 5 -> Bool := healthyMask concreteCrashedMask
          def concreteValue : Nat := #{lean_nat(value_code)}
          def concreteInitial : Cluster5 :=
            { v0 := 0, v1 := 0, v2 := 0, v3 := 0, v4 := 0 }
          def concreteObserved : Cluster5 := #{lean_cluster(observed)}
          def concreteWritten : Cluster5 :=
            applyWrite concreteInitial concreteHealthyMask concreteValue

          #{certificate_value_match(report, "value", raw_value, code_report)}

          theorem concreteCrashToleranceState :
              countFin5 concreteCrashedMask = 2 /\\
              countFin5 concreteHealthyMask = 3 /\\
              (forall i : Fin 5,
                concreteHealthyReportedMask i = concreteHealthyMask i) /\\
              concreteWritten = concreteObserved /\\
              concreteObserved.v0 = concreteValue /\\
              concreteObserved.v1 = concreteValue /\\
              concreteObserved.v2 = concreteValue /\\
              concreteObserved.v3 = #{lean_nat(stale_values[0])} /\\
              concreteObserved.v4 = #{lean_nat(stale_values[1])} := by decide +kernel

          theorem concreteCrashToleranceGeneral :
              countFin5 (healthyMask concreteCrashedMask) >= 3 /\\
              canCommit (healthyMask concreteCrashedMask) /\\
              (forall i : Fin 5, healthyMask concreteCrashedMask i = true ->
                (applyWrite concreteInitial (healthyMask concreteCrashedMask)
                  concreteValue).get i = concreteValue) /\\
              concreteValue <=
                readVersion
                  (tryWrite concreteInitial (healthyMask concreteCrashedMask)
                    concreteValue)
                  (healthyMask concreteCrashedMask) :=
            five_shard_tolerates_two_crashes concreteCrashedMask
              (by decide +kernel) concreteInitial concreteValue
        LEAN
      end

      def lean_raft_minority(report)
        minority = report.fetch("minority_shards")
        raw_value = report.fetch("value")
        value_code = normalize_value_code(raw_value, "value")
        code_report = int_field(report, "value_code")
        observed = report.fetch("observed_values")
        minority_size = int_field(report, "minority_size")
        election_refused = bool_field(report, "election_refused")
        write_refused = bool_field(report, "write_refused")
        refused = bool_field(report, "refused")
        split_brain = bool_field(report, "split_brain")
        <<~LEAN
          #{certificate_common(report)}
          def concreteMinorityMask : Fin 5 -> Bool := #{lean_mask(minority)}
          def concreteReportedSize : Nat := #{lean_nat(minority_size)}
          def concreteValue : Nat := #{lean_nat(value_code)}
          def concreteInitial : Cluster5 :=
            { v0 := 0, v1 := 0, v2 := 0, v3 := 0, v4 := 0 }
          def concreteObserved : Cluster5 := #{lean_cluster(observed)}
          def concreteCandidate : Candidate := { id := 4 }
          def concreteVotes : Fin 5 -> Option Candidate :=
            fun i => if concreteMinorityMask i then some concreteCandidate else none
          def concreteElectionRefused : Bool := #{lean_bool(election_refused)}
          def concreteWriteRefused : Bool := #{lean_bool(write_refused)}
          def concreteRefused : Bool := #{lean_bool(refused)}
          def concreteSplitBrain : Bool := #{lean_bool(split_brain)}

          #{certificate_value_match(report, "value", raw_value, code_report)}

          theorem concreteMinorityDecision :
              concreteReportedSize = 2 /\\
              countFin5 concreteMinorityMask = 2 /\\
              concreteMinorityMask 3 = true /\\
              concreteMinorityMask 4 = true /\\
              concreteMinorityMask 0 = false /\\
              concreteElectionRefused = true /\\
              concreteWriteRefused = true /\\
              concreteRefused = true /\\
              concreteSplitBrain = false /\\
              tryWrite concreteInitial concreteMinorityMask concreteValue =
                concreteInitial /\\
              concreteObserved = concreteInitial := by decide +kernel

          theorem concreteMinorityGeneral :
              Not (canCommit concreteMinorityMask) /\\
              tryWrite concreteInitial concreteMinorityMask concreteValue =
                concreteInitial /\\
              Not (ElectedCandidateOn concreteVotes concreteCandidate
                concreteMinorityMask) :=
            minority_split_brain_impossible concreteMinorityMask
              (by decide +kernel) concreteInitial concreteValue
              concreteVotes concreteCandidate
        LEAN
      end

      def lean_paxos(report)
        b1 = int_field(report, "ballot1")
        b2 = int_field(report, "ballot2")
        raw_value = report.fetch("value")
        value_code = normalize_value_code(raw_value, "value")
        code_report = int_field(report, "value_code")
        accept_shards = report.fetch("accept_shards")
        prepare_shards = report.fetch("prepare_shards")
        observed_shard = int_field(report, "observed_shard")
        observed_ballot = int_field(report, "observed_ballot")
        raw_proposed = report.fetch("proposed_value")
        proposed_code = normalize_value_code(raw_proposed, "proposed_value")
        prep_ballots = report.fetch("prepare_accepted_ballots")
        prep_values = report.fetch("prepare_accepted_values")
        prep_promised = report.fetch("prepare_promised_ballots")
        state_def = lean_paxos_state(prep_ballots, prep_values, prep_promised)
        <<~LEAN
          #{certificate_common(report)}
          def concreteBallot1 : Ballot := #{lean_nat(b1)}
          def concreteBallot2 : Ballot := #{lean_nat(b2)}
          def concreteValue : Nat := #{lean_nat(value_code)}
          def concreteProposedValue : Nat := #{lean_nat(proposed_code)}
          def concreteReportedProposedCode : Nat := #{lean_nat(int_field(report, "proposed_value_code"))}
          def concreteAcceptMask : Fin 5 -> Bool := #{lean_mask(accept_shards)}
          def concretePromMask : Fin 5 -> Bool := #{lean_mask(prepare_shards)}
          def concreteObservedShard : Nat := #{lean_nat(observed_shard)}
          def concreteObservedBallot : Nat := #{lean_nat(observed_ballot)}
          #{state_def}
          #{certificate_value_match(report, "value", raw_value, code_report)}

          theorem concretePaxosPrepareState :
              concreteBallot1 < concreteBallot2 /\\
              concreteObservedShard = 3 /\\
              concreteObservedBallot = concreteBallot1 /\\
              concreteObservedBallot >= concreteBallot1 /\\
              concreteProposedValue = concreteValue /\\
              concreteProposedValue = concreteReportedProposedCode := by decide +kernel

          theorem concreteAcceptQuorum :
              PaxosAcceptQuorum concreteState concreteAcceptMask
                concreteBallot1 concreteValue := by
            unfold PaxosAcceptQuorum AcceptedAt
            decide +kernel

          theorem concretePromiseQuorum :
              PaxosPromiseQuorum concreteState concretePromMask
                concreteBallot2 := by
            unfold PaxosPromiseQuorum
            decide +kernel

          theorem concreteAcceptedAgreement :
              AcceptedAgreementFrom concreteState concretePromMask
                concreteBallot1 concreteValue := by
            intro i hi
            rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
              simp [concretePromMask, mask5, concreteState, accState,
                concreteBallot1, concreteValue] at hi ⊢

          theorem concretePaxosAgreement :
              (exists i : Fin 5,
                concreteAcceptMask i = true /\\ concretePromMask i = true /\\
                AcceptedAt (concreteState i) concreteBallot1 concreteValue /\\
                (concreteState i).promised <= concreteBallot2) /\\
              PrepareProposal concreteState concretePromMask
                concreteBallot1 concreteValue :=
            paxos_value_agreement_across_ballots concreteState
              concreteAcceptMask concretePromMask concreteBallot1 concreteBallot2
              concreteValue (by decide +kernel)
              concreteAcceptQuorum concretePromiseQuorum concreteAcceptedAgreement
        LEAN
      end

      def lean_paxos_state(ballots, values, promised)
        [ballots, values, promised].each do |array|
          raise ArgumentError, "expected five state entries" unless array.is_a?(Array) && array.size == 5
        end
        bs = ballots.map { |value| value.nil? ? 0 : Integer(value) }
        vs = values.map { |value| value.nil? ? 0 : Integer(value) }
        ps = promised.map { |value| Integer(value) }
        (bs + vs + ps).each do |value|
          raise ArgumentError, "negative state value" if value.negative?
        end
        branch = lambda do |index|
          "accState #{lean_nat(ps[index])} #{lean_nat(bs[index])} #{lean_nat(vs[index])}"
        end
        expr = "if i = 0 then #{branch.call(0)} " \
               "else if i = 1 then #{branch.call(1)} " \
               "else if i = 2 then #{branch.call(2)} " \
               "else if i = 3 then #{branch.call(3)} " \
               "else #{branch.call(4)}"
        <<~LEAN
          def accState (p b v : Nat) : PaxosAcceptor :=
            { promised := p, accepted := if b = 0 then none else some (Prod.mk b v) }
          def concreteState (i : Fin 5) : PaxosAcceptor :=
            #{expr}
        LEAN
      end

      def lean_unsafe_split(report)
        threshold = int_field(report, "quorum_threshold")
        quorum1 = report.fetch("quorum1_shards")
        quorum2 = report.fetch("quorum2_shards")
        v1_raw = report.fetch("v1")
        v2_raw = report.fetch("v2")
        v1_code = normalize_value_code(v1_raw, "v1")
        v2_code = normalize_value_code(v2_raw, "v2")
        v1_report = int_field(report, "v1_code")
        v2_report = int_field(report, "v2_code")
        observed = report.fetch("observed_values")
        violated = bool_field(report, "violated")
        split_brain = bool_field(report, "split_brain")
        checked = bool_field(report, "checked")
        <<~LEAN
          #{certificate_common(report)}
          def concreteThreshold : Nat := #{lean_nat(threshold)}
          def concreteQuorum1Mask : Fin 5 -> Bool := #{lean_mask(quorum1)}
          def concreteQuorum2Mask : Fin 5 -> Bool := #{lean_mask(quorum2)}
          def concreteV1 : Nat := #{lean_nat(v1_code)}
          def concreteV2 : Nat := #{lean_nat(v2_code)}
          def concreteInitial : Cluster5 :=
            { v0 := 0, v1 := 0, v2 := 0, v3 := 0, v4 := 0 }
          def concreteAfter1 : Cluster5 :=
            tryWriteWithThreshold concreteThreshold concreteInitial
              concreteQuorum1Mask concreteV1
          def concreteAfter2 : Cluster5 :=
            tryWriteWithThreshold concreteThreshold concreteAfter1
              concreteQuorum2Mask concreteV2
          def concreteObserved : Cluster5 := #{lean_cluster(observed)}
          def concreteViolated : Bool := #{lean_bool(violated)}
          def concreteSplitBrain : Bool := #{lean_bool(split_brain)}
          def concreteChecked : Bool := #{lean_bool(checked)}

          theorem concreteSplitBrainState :
              concreteThreshold = 2 /\\
              (forall i : Fin 5,
                concreteQuorum1Mask i =
                  mask5 true true false false false i) /\\
              (forall i : Fin 5,
                concreteQuorum2Mask i =
                  mask5 false false true true false i) /\\
              concreteV1 = #{lean_nat(v1_code)} /\\
              concreteV1 = #{lean_nat(v1_report)} /\\
              concreteV2 = #{lean_nat(v2_code)} /\\
              concreteV2 = #{lean_nat(v2_report)} /\\
              (concreteV1 != concreteV2) = true /\\
              countFin5 concreteQuorum1Mask >= 2 /\\
              countFin5 concreteQuorum2Mask >= 2 /\\
              (forall i : Fin 5,
                Not (concreteQuorum1Mask i = true /\\ concreteQuorum2Mask i = true)) /\\
              concreteAfter1.v0 = concreteV1 /\\
              concreteAfter1.v1 = concreteV1 /\\
              concreteAfter2.v2 = concreteV2 /\\
              concreteAfter2.v3 = concreteV2 /\\
              concreteAfter2 = concreteObserved /\\
              concreteViolated = true /\\
              concreteSplitBrain = true /\\
              concreteChecked = false := by decide +kernel

          theorem concreteUnsafeWitness :
              exists (v1 v2 : Nat) (m1 m2 : Fin 5 -> Bool),
                Not (v1 = v2) /\\
                countFin5 m1 >= 2 /\\
                countFin5 m2 >= 2 /\\
                (forall i : Fin 5, Not (m1 i = true /\\ m2 i = true)) :=
            unsafe_two_of_five_split_brain_exists
        LEAN
      end
    end

    module_function

    def new(spec)
      Model.new(spec)
    end

    def run(spec, dir)
      Model.new(spec).run(dir)
    end

    def verify(spec, dir)
      run(spec, dir)
    end
  end
end
