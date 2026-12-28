# frozen_string_literal: true
require "fileutils"
require "json"
require_relative "gen_audit"

module RailsFormal
  # W90: three-shard majority quorum intersection and Rails 8 ActiveRecord
  # three-database SQLite WAL consensus verification.
  class GenMultiDbQuorum
    SCENARIOS = %w[
      quorum_commit_and_read
      quorum_single_shard_crash
      minority_partition_refused
      non_quorum_stale_read
    ].freeze

    UNKNOWNS = {
      "external_db_engine_correctness" => "unknown",
      "power_loss_durability" => "unknown",
      "partition_tolerant_strong_consistency" => "unknown",
      "arbitrary_sql_equivalence" => "unknown"
    }.freeze

    QUORUM_THRESHOLD = 2
    SQLITE_MAX = (2**63) - 1

    attr_reader :scenario, :initial_version, :write_version, :write_shards,
                :read_shards, :crashed_shard, :isolated_shard

    def initialize(spec)
      raise ArgumentError, "model must be a JSON object" unless Hash === spec
      @scenario = fetch_first(spec, %w[scenario protocol kind]).last
      unless String === @scenario && SCENARIOS.include?(@scenario)
        raise ArgumentError, "unsupported scenario"
      end
      parse_versions(spec)
      parse_shards_and_faults(spec)
      validate_parameters
    end

    def run(dir)
      FileUtils.mkdir_p(dir)
      body = run_activerecord(dir)
      report = base_report.merge(body).merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
      cert = GenAudit.verify(dir, "multi_db_quorum.lean", lean(report))
      report["certificate"] = cert
      if cert["status"] != "proved"
        report["model_status"] = report["status"]
        report["status"] = cert["status"] == "blocked" ? "blocked" : "unknown"
      end
      report
    rescue LoadError => e
      base_unknown.merge("status" => "blocked", "reason" => e.message)
    rescue StandardError => e
      base_unknown.merge("status" => "unknown", "reason" => e.message)
    end

    def lean(report)
      raise ArgumentError, "report must be an object" unless Hash === report
      scenario = report.fetch("scenario")
      body = case scenario
             when "quorum_commit_and_read" then lean_quorum_read(report)
             when "quorum_single_shard_crash" then lean_single_crash(report)
             when "minority_partition_refused" then lean_minority_refused(report)
             when "non_quorum_stale_read" then lean_non_quorum_stale(report)
             else raise ArgumentError, "unsupported scenario"
             end
      "#{base_lean}\nopen GenMultiDbQuorum\n\n#{body}"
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

    def parse_versions(spec)
      found_initial, raw_initial = fetch_first(
        spec, %w[initial_version initialVersion init_version initial]
      )
      @initial_version =
        if found_initial
          if Hash === raw_initial
            found_nested, nested = fetch_first(
              raw_initial, %w[version initial_version v value]
            )
            found_nested ? validate_version(nested, "initial_version") : 1
          else
            validate_version(raw_initial, "initial_version")
          end
        else
          1
        end

      found_write, raw_write = fetch_first(
        spec, %w[write_version writeVersion new_version newVersion target_version version]
      )
      @write_version =
        if found_write
          validate_version(raw_write, "write_version")
        else
          @initial_version + 1
        end
      ensure_version_range(@write_version)
    end

    def validate_version(value, name)
      raise ArgumentError, "#{name} must be a non-negative integer" unless Integer === value && value >= 0
      raise ArgumentError, "#{name} out of range" unless value.between?(0, SQLITE_MAX)
      value
    end

    def ensure_version_range(value)
      raise ArgumentError, "version out of range" unless Integer === value && value.between?(0, SQLITE_MAX)
      value
    end

    def parse_shards_and_faults(spec)
      found_crashed, raw_crashed = fetch_first(
        spec, %w[crashed_shard offline_shard stale_shard failed_shard crashed]
      )
      @crashed_shard = found_crashed ? validate_shard(raw_crashed, "crashed_shard") : 3

      found_isolated, raw_isolated = fetch_first(
        spec, %w[isolated_shard minority_shard partition_shard isolated]
      )
      @isolated_shard = found_isolated ? validate_shard(raw_isolated, "isolated_shard") : 3

      found_write, raw_write = fetch_first(
        spec, %w[write_shards writeShards write_quorum writeQuorum shards]
      )
      if found_write
        @write_shards = parse_shard_list(raw_write, "write_shards")
        if @scenario == "minority_partition_refused" && !found_isolated &&
           @write_shards.size == 1
          @isolated_shard = @write_shards.first
        end
      else
        @write_shards =
          case @scenario
          when "quorum_commit_and_read" then [1, 2]
          when "quorum_single_shard_crash" then ([1, 2, 3] - [@crashed_shard])
          when "minority_partition_refused" then [@isolated_shard]
          when "non_quorum_stale_read" then [1]
          end
      end

      found_read, raw_read = fetch_first(
        spec, %w[read_shards readShards read_quorum readQuorum]
      )
      @read_shards =
        if found_read
          parse_shard_list(raw_read, "read_shards")
        else
          case @scenario
          when "quorum_commit_and_read" then [2, 3]
          when "quorum_single_shard_crash" then ([1, 2, 3] - [@crashed_shard])
          when "minority_partition_refused" then [1, 2]
          when "non_quorum_stale_read" then [2, 3]
          end
        end
    end

    def validate_shard(value, name)
      unless Integer === value && value.between?(1, 3)
        raise ArgumentError, "#{name} must be a shard index in 1..3"
      end
      value
    end

    def parse_shard_list(raw, name)
      list =
        case raw
        when Array then raw
        when Integer then [raw]
        else raise ArgumentError, "#{name} must be an array of shard indices"
        end
      raise ArgumentError, "#{name} must not be empty" if list.empty?
      shards = list.map { |value| validate_shard(value, name) }
      raise ArgumentError, "#{name} must not contain duplicates" unless shards.uniq == shards
      shards.sort
    end

    def validate_parameters
      raise ArgumentError, "write_version must be greater than initial_version" unless @write_version > @initial_version
      case @scenario
      when "quorum_commit_and_read"
        raise ArgumentError, "write quorum must have at least 2 shards" if @write_shards.size < QUORUM_THRESHOLD
        raise ArgumentError, "read quorum must have at least 2 shards" if @read_shards.size < QUORUM_THRESHOLD
      when "quorum_single_shard_crash"
        healthy = [1, 2, 3] - [@crashed_shard]
        unless @write_shards.size == 2 && @write_shards == healthy
          raise ArgumentError, "healthy write quorum must be the two non-crashed shards"
        end
        if @read_shards.include?(@crashed_shard) || @read_shards.size < QUORUM_THRESHOLD
          raise ArgumentError, "read quorum must use healthy shards"
        end
      when "minority_partition_refused"
        raise ArgumentError, "minority partition must have at most 1 shard" if @write_shards.size > 1
        if @write_shards.size == 1 && @write_shards.first != @isolated_shard
          raise ArgumentError, "minority partition must match the isolated shard"
        end
        raise ArgumentError, "read quorum must have at least 2 shards" if @read_shards.size < QUORUM_THRESHOLD
      when "non_quorum_stale_read"
        unless @write_shards.size == 1 && @read_shards.size >= QUORUM_THRESHOLD &&
               (@write_shards & @read_shards).empty?
          raise ArgumentError, "non-quorum write needs one shard and a disjoint two-shard read"
        end
      end
    end

    def base_report
      {
        "scenario" => @scenario,
        "protocol" => @scenario,
        "initial_version" => @initial_version,
        "write_version" => @write_version,
        "version" => @write_version,
        "initial_versions" => [@initial_version, @initial_version, @initial_version],
        "quorum_threshold" => QUORUM_THRESHOLD,
        "write_quorum_size" => @write_shards.size,
        "read_quorum_size" => @read_shards.size
      }
    end

    def base_unknown
      base_report.merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
    end

    def ensure_ar_classes
      unless self.class.const_defined?(:QuorumShard1Base, false)
        3.times do |index|
          base = Class.new(ActiveRecord::Base)
          base.abstract_class = true
          self.class.const_set(:"QuorumShard#{index + 1}Base", base)
          model = Class.new(base) { self.table_name = "replicas" }
          self.class.const_set(:"QuorumReplica#{index + 1}", model)
        end
      end
      bases = (1..3).map { |n| self.class.const_get(:"QuorumShard#{n}Base", false) }
      models = (1..3).map { |n| self.class.const_get(:"QuorumReplica#{n}", false) }
      [bases, models]
    end

    def cleanup_db_files(paths)
      paths.each do |path|
        [path, "#{path}-wal", "#{path}-shm", "#{path}-journal"].each do |file|
          File.delete(file) if File.file?(file)
        end
      end
    end

    def prepare_table(base, model, version)
      base.connection.create_table(:replicas, force: true) do |t|
        t.integer :version, null: false
      end
      model.reset_column_information
      model.create!(id: 1, version: version)
    end

    def run_activerecord(dir)
      require "active_record"
      require "active_support/notifications"
      require "sqlite3"
      bases, models = ensure_ar_classes
      paths = (1..3).map { |n| File.join(dir, "shard_#{n}.sqlite3") }
      cleanup_db_files(paths)
      begin
        bases.each_with_index do |base, index|
          base.establish_connection(adapter: "sqlite3", database: paths[index])
        end
        journal_modes = {}
        bases.each_with_index do |base, index|
          conn = base.connection
          conn.execute("PRAGMA journal_mode = WAL")
          journal_modes[index + 1] = conn.select_value("PRAGMA journal_mode").to_s.downcase
        end
        models.each_with_index do |model, index|
          prepare_table(bases[index], model, @initial_version)
        end
        conn_map = {}
        bases.each_with_index do |base, index|
          conn_map[base.connection.object_id] = index + 1
        end
        offline_shard = nil
        if @scenario == "quorum_single_shard_crash"
          offline_shard = @crashed_shard
          bases[offline_shard - 1].connection_pool.disconnect!
        elsif @scenario == "minority_partition_refused"
          offline_shard = @isolated_shard
          bases[offline_shard - 1].connection_pool.disconnect!
        end

        write_result = nil
        read_result = nil
        captured = capture_ar_notifications(conn_map) do
          enforce_quorum = @scenario != "non_quorum_stale_read"
          write_result = apply_write(models, @write_shards, @write_version,
                                     enforce_quorum: enforce_quorum)
          read_result = read_quorum(models, @read_shards)
        end
        observed_versions = paths.map { |path| read_sqlite_version(path) }
        build_report(captured, write_result, read_result, observed_versions,
                     journal_modes, offline_shard)
      ensure
        disconnect_ar(*bases)
      end
    end

    def apply_write(models, shards, version, enforce_quorum:)
      if enforce_quorum && shards.size < QUORUM_THRESHOLD
        return { refused: true, applied: [] }
      end
      applied = []
      shards.each do |shard|
        model = models[shard - 1]
        model.transaction do
          record = model.find(1)
          record.update!(version: version)
        end
        applied << shard
      end
      { refused: false, applied: applied }
    end

    def read_quorum(models, shards)
      reads = shards.map do |shard|
        model = models[shard - 1]
        record = model.find(1)
        [shard, record.version]
      end
      versions = reads.map(&:last)
      {
        shards: reads.map(&:first),
        versions: versions,
        max_version: versions.max || 0
      }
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

    def extract_update_version(payload)
      binds = payload[:binds]
      return nil unless binds.is_a?(Array)
      version_bind = binds.find { |b| b.respond_to?(:name) && b.name.to_s == "version" }
      return nil unless version_bind
      value = version_bind.respond_to?(:value) ? version_bind.value : nil
      Integer === value ? value : nil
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
            version = extract_update_version(payload)
            events << if Integer === version
                        { "kind" => "update", "shard" => shard, "version" => version }
                      else
                        { "kind" => "unknownUpdate", "shard" => shard }
                      end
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

    def read_sqlite_version(path)
      db = SQLite3::Database.new(path, readonly: true)
      db.busy_timeout = 5000
      value = db.get_first_value("SELECT version FROM replicas WHERE id = 1")
      raise "missing version row" unless Integer === value
      value
    ensure
      db&.close
    end

    def disconnect_ar(*bases)
      bases.compact.each do |klass|
        klass.connection_pool.disconnect!
      rescue StandardError
        nil
      end
    end

    def simulate_events(events)
      versions = [@initial_version, @initial_version, @initial_version]
      events.each do |event|
        next unless event["kind"] == "update"
        shard = event["shard"]
        version = event["version"]
        return nil unless shard.is_a?(Integer) && shard.between?(1, 3) && Integer === version
        versions[shard - 1] = version
      end
      versions
    end

    def canonical_event(event)
      case event["kind"]
      when "beginTx" then "beginTx #{event["shard"]}"
      when "update" then "update #{event["shard"]} #{event["version"]}"
      when "commitTx" then "commitTx #{event["shard"]}"
      when "rollbackTx" then "rollbackTx #{event["shard"]}"
      when "select" then "select #{event["shard"]}"
      else "#{event["kind"]} #{event["shard"]}"
      end
    end

    def build_report(captured, write_result, read_result, observed_versions,
                     journal_modes, offline_shard)
      events = captured[:events]
      outcomes = captured[:outcomes]
      simulated = simulate_events(events)
      events_match_db = simulated == observed_versions
      expected_versions = [@initial_version, @initial_version, @initial_version]
      write_result[:applied].each { |shard| expected_versions[shard - 1] = @write_version }
      db_matches_model = observed_versions == expected_versions

      counts = {
        "sql" => captured[:sql_count],
        "transaction" => captured[:transaction_count],
        "select" => captured[:select_count],
        "update" => captured[:update_count],
        "total" => captured[:sql_count] + captured[:transaction_count]
      }
      common = {
        "runtime" => "activerecord",
        "active_record_version" => ActiveRecord::VERSION::STRING,
        "sqlite3_version" => SQLite3::VERSION,
        "database_files" => ["shard_1.sqlite3", "shard_2.sqlite3", "shard_3.sqlite3"],
        "journal_modes" => journal_modes.transform_keys(&:to_s),
        "wal_enabled" => journal_modes.size == 3 && journal_modes.values.all? { |m| m == "wal" },
        "write_shards" => @write_shards,
        "read_shards" => @read_shards,
        "write_shards_written" => write_result[:applied],
        "write_refused" => write_result[:refused],
        "write_applied" => !write_result[:refused] && write_result[:applied] == @write_shards,
        "write_quorum_size" => @write_shards.size,
        "read_quorum_size" => @read_shards.size,
        "read_shards_read" => read_result[:shards],
        "read_shard_versions" => read_result[:shards].zip(read_result[:versions]).to_h,
        "read_version" => read_result[:max_version],
        "observed_versions" => observed_versions,
        "observed" => {
          "shard_1" => observed_versions[0],
          "shard_2" => observed_versions[1],
          "shard_3" => observed_versions[2]
        },
        "simulated_versions" => simulated,
        "events_match_db" => events_match_db,
        "db_matches_model" => db_matches_model,
        "ar_events" => events,
        "events" => events.map { |event| canonical_event(event) },
        "transaction_outcomes" => outcomes,
        "outcomes" => outcomes.map { |outcome| outcome["outcome"] },
        "notification_counts" => counts,
        "notifications" => counts,
        "sql_text_stored" => false,
        "raw_sql_stored" => false
      }

      body = case @scenario
             when "quorum_commit_and_read"
               ok = common["wal_enabled"] && common["write_applied"] &&
                    common["events_match_db"] && common["db_matches_model"] &&
                    @write_shards.size >= QUORUM_THRESHOLD &&
                    @read_shards.size >= QUORUM_THRESHOLD &&
                    read_result[:max_version] == @write_version &&
                    read_result[:max_version] >= @write_version
               {
                 "status" => ok ? "checked" : "unknown",
                 "checked" => ok,
                 "latest_version" => @write_version,
                 "read_version" => read_result[:max_version],
                 "sees_latest" => read_result[:max_version] >= @write_version,
                 "linearizable_read" => read_result[:max_version] == @write_version
               }
             when "quorum_single_shard_crash"
               stale_version = observed_versions[offline_shard - 1]
               healthy_versions = ([1, 2, 3] - [offline_shard]).map { |s| observed_versions[s - 1] }
               ok = common["wal_enabled"] && common["write_applied"] &&
                    common["events_match_db"] && common["db_matches_model"] &&
                    @write_shards.size == 2 &&
                    stale_version == @initial_version &&
                    stale_version < @write_version &&
                    healthy_versions.all? { |v| v == @write_version } &&
                    read_result[:max_version] >= @write_version
               {
                 "status" => ok ? "checked" : "unknown",
                 "checked" => ok,
                 "crashed_shard" => offline_shard,
                 "stale_shard" => offline_shard,
                 "offline_shards" => [offline_shard],
                 "offline_shard_version" => stale_version,
                 "stale_version" => stale_version,
                 "healthy_shards" => @write_shards,
                 "healthy_quorum_size" => @write_shards.size,
                 "latest_version" => @write_version,
                 "read_version" => read_result[:max_version],
                 "latest_preserved" => read_result[:max_version] >= @write_version,
                 "sees_latest" => read_result[:max_version] >= @write_version
               }
             when "minority_partition_refused"
               all_initial = observed_versions.all? { |v| v == @initial_version }
               divergent = observed_versions.any? { |v| v == @write_version }
               ok = common["wal_enabled"] && common["write_refused"] &&
                    write_result[:applied].empty? &&
                    common["events_match_db"] && common["db_matches_model"] &&
                    @write_shards.size <= 1 && all_initial && !divergent &&
                    read_result[:max_version] == @initial_version
               {
                 "status" => ok ? "checked" : "unknown",
                 "checked" => ok,
                 "minority_shard" => @isolated_shard,
                 "isolated_shard" => @isolated_shard,
                 "isolated_shards" => [@isolated_shard],
                 "minority_size" => @write_shards.size,
                 "refused" => common["write_refused"],
                 "split_brain" => divergent,
                 "divergent_version_seen" => divergent,
                 "latest_version" => @initial_version,
                 "read_version" => read_result[:max_version],
                 "unchanged" => all_initial
               }
             when "non_quorum_stale_read"
               write_applied = !write_result[:refused] && write_result[:applied] == @write_shards
               stale = read_result[:max_version] < @write_version &&
                       read_result[:max_version] == @initial_version
               violated = common["wal_enabled"] && write_applied &&
                          common["events_match_db"] && common["db_matches_model"] &&
                          @write_shards.size == 1 && stale
               {
                 "status" => violated ? "violated" : "unknown",
                 "checked" => false,
                 "violated" => violated,
                 "non_quorum_write" => @write_shards.size == 1,
                 "stale_read" => stale,
                 "stale" => stale,
                 "latest_version" => @write_version,
                 "returned_version" => read_result[:max_version],
                 "read_version" => read_result[:max_version],
                 "difference" => @write_version - read_result[:max_version],
                 "linearizable" => !stale,
                 "lost_update" => violated
               }
             end
      common.merge(body)
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/GenMultiDbQuorum.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def lean_nat(value)
      raise ArgumentError, "expected natural" unless Integer === value && value >= 0
      "(#{value} : Nat)"
    end

    def lean_shard_fin(shard)
      raise ArgumentError, "invalid shard" unless Integer === shard && shard.between?(1, 3)
      "(#{shard - 1} : Fin 3)"
    end

    def lean_cluster(versions)
      raise ArgumentError, "expected three versions" unless versions.is_a?(Array) && versions.size == 3
      "{ v0 := #{lean_nat(versions[0])}, v1 := #{lean_nat(versions[1])}, " \
        "v2 := #{lean_nat(versions[2])} }"
    end

    def lean_mask(shards)
      raise ArgumentError, "invalid shard mask" unless shards.is_a?(Array)
      b1 = shards.include?(1) ? "true" : "false"
      b2 = shards.include?(2) ? "true" : "false"
      b3 = shards.include?(3) ? "true" : "false"
      "mask3 #{b1} #{b2} #{b3}"
    end

    def lean_prelude(report, gated: false)
      initial = report.fetch("initial_version")
      write_version = report.fetch("write_version")
      write_mask = lean_mask(report.fetch("write_shards"))
      read_mask = lean_mask(report.fetch("read_shards"))
      writer = gated ? "tryWrite" : "applyWrite"
      <<~LEAN
        def concreteInitial : Cluster := #{lean_cluster([initial, initial, initial])}
        def concreteInitialVersion : Nat := #{lean_nat(initial)}
        def concreteWriteVersion : Nat := #{lean_nat(write_version)}
        def concreteWriteMask : Fin 3 → Bool := #{write_mask}
        def concreteReadMask : Fin 3 → Bool := #{read_mask}
        def concreteWritten : Cluster :=
          #{writer} concreteInitial concreteWriteMask concreteWriteVersion
        def concreteReadVersion : Nat :=
          readVersion concreteWritten concreteReadMask
      LEAN
    end

    def lean_state_conjunction(report)
      versions = report.fetch("observed_versions")
      read_version = report.fetch("read_version")
      <<~LEAN
        concreteWritten.get 0 = #{lean_nat(versions[0])} ∧
        concreteWritten.get 1 = #{lean_nat(versions[1])} ∧
        concreteWritten.get 2 = #{lean_nat(versions[2])} ∧
        concreteReadVersion = #{lean_nat(read_version)}
      LEAN
    end

    def lean_quorum_read(report)
      state = lean_state_conjunction(report).strip
      <<~LEAN
        #{lean_prelude(report)}
        theorem concreteQuorumReadState :
            #{state} ∧
            concreteReadVersion ≥ concreteWriteVersion := by decide +kernel

        theorem concreteQuorumReadGeneral :
            concreteWriteVersion ≤
              readVersion (applyWrite concreteInitial concreteWriteMask concreteWriteVersion)
                concreteReadMask :=
          majority_quorum_read_sees_latest_write concreteWriteMask concreteReadMask
            concreteWriteVersion concreteInitial (by decide +kernel) (by decide +kernel)
      LEAN
    end

    def lean_single_crash(report)
      crashed = report.fetch("crashed_shard")
      fin = lean_shard_fin(crashed)
      initial = report.fetch("initial_version")
      state = lean_state_conjunction(report).strip
      <<~LEAN
        #{lean_prelude(report)}
        def concreteCrashedIndex : Fin 3 := #{fin}
        def concreteHealthyMask : Fin 3 → Bool := healthyMask concreteCrashedIndex

        theorem concreteCrashState :
            #{state} ∧
            concreteWritten.get concreteCrashedIndex = concreteInitialVersion ∧
            concreteReadVersion ≥ concreteWriteVersion := by decide +kernel

        theorem concreteCrashToleranceGeneral :
            let wmask := healthyMask concreteCrashedIndex
            let c' := applyWrite concreteInitial wmask concreteWriteVersion
            countFin3 wmask = 2 ∧
            wmask concreteCrashedIndex = false ∧
            c'.get concreteCrashedIndex = concreteInitialVersion ∧
            concreteInitialVersion < concreteWriteVersion ∧
            concreteWriteVersion ≤ readVersion c' concreteReadMask :=
          single_shard_crash_tolerated concreteInitial concreteCrashedIndex
            concreteInitialVersion concreteWriteVersion concreteReadMask
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
      LEAN
    end

    def lean_minority_refused(report)
      isolated = report.fetch("minority_shard")
      fin = lean_shard_fin(isolated)
      state = lean_state_conjunction(report).strip
      <<~LEAN
        #{lean_prelude(report, gated: true)}
        def concreteIsolatedIndex : Fin 3 := #{fin}
        def concreteMinorityMask : Fin 3 → Bool := concreteWriteMask

        theorem concreteMinorityState :
            countFin3 concreteMinorityMask ≤ 1 ∧
            tryWrite concreteInitial concreteMinorityMask concreteWriteVersion =
              concreteInitial ∧
            #{state} ∧
            concreteReadVersion = concreteInitialVersion := by decide +kernel

        theorem concreteMinorityNoSplitBrainGeneral :
            ¬ canCommit concreteMinorityMask ∧
            tryWrite concreteInitial concreteMinorityMask concreteWriteVersion =
              concreteInitial ∧
            tryWrite
                (tryWrite concreteInitial concreteMinorityMask concreteWriteVersion)
                concreteReadMask concreteWriteVersion =
              tryWrite concreteInitial concreteReadMask concreteWriteVersion :=
          minority_partition_unavailable_no_split_brain concreteInitial
            concreteMinorityMask concreteReadMask concreteWriteVersion
            concreteWriteVersion (by decide +kernel)
      LEAN
    end

    def lean_non_quorum_stale(report)
      state = lean_state_conjunction(report).strip
      <<~LEAN
        #{lean_prelude(report)}
        theorem concreteNonQuorumStaleState :
            countFin3 concreteWriteMask = 1 ∧
            countFin3 concreteReadMask = 2 ∧
            #{state} ∧
            concreteReadVersion < concreteWriteVersion := by decide +kernel

        theorem concreteNonQuorumCounterexample :
            ∃ (c : Cluster) (writeMask readMask : Fin 3 → Bool) (v : Nat),
              countFin3 writeMask = 1 ∧
              countFin3 readMask = 2 ∧
              readVersion (applyWrite c writeMask v) readMask = 1 ∧
              readVersion (applyWrite c writeMask v) readMask < v :=
          non_quorum_write_loses_linearizability
      LEAN
    end
  end
end
