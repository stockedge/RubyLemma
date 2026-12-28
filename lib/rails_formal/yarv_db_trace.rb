# frozen_string_literal: true
require_relative "gen_db_delta"
require_relative "yarv_db_workers"
require_relative "yarv_db_updates"

module RailsFormal
  # Read the current SQLite view on the issuing connection. Never open another.
  class YarvDbTrace
    attr_reader :traces, :errors, :workers

    def initialize(mapping)
      targets = GenDbDelta.snapshot_mapping(mapping)
      @targets = targets
      @keys = targets.map(&:last)
      @query = targets.each_with_index.map do |(_,table,column,key,_),i|
        %Q{SELECT #{i} AS pos, COUNT(*) AS cnt, MIN(t."#{column}") AS val FROM "#{table}" AS t WHERE t."#{key}" = ?}
      end.join(" UNION ALL ")
      @traces = {}
      @connections = {}
      @sessions = {}
      @pending = {}
      @databases = {}
      @errors = []
      @workers = YarvDbWorkers.new(@errors)
    end

    def self.operation(sql)
      match = /\A(SAVEPOINT|RELEASE(?:\s+SAVEPOINT)?|ROLLBACK(?:\s+TRANSACTION)?\s+TO(?:\s+SAVEPOINT)?)\s+(?:"([a-z_]\w*)"|([a-z_]\w*))\s*;?\z/i.match(sql)
      if match
        op = match[1].split.first.upcase
        return [op == "ROLLBACK" ? "ROLLBACK_TO" : op,(match[2] || match[3]).downcase]
      end
      case sql
      when /\ABEGIN(?:\s+(?:DEFERRED|IMMEDIATE|EXCLUSIVE))?(?:\s+TRANSACTION)?\s*;?\z/i then ["BEGIN"]
      when /\A(?:COMMIT|END)(?:\s+TRANSACTION)?\s*;?\z/i then ["COMMIT"]
      when /\AROLLBACK(?:\s+TRANSACTION)?\s*;?\z/i then ["ROLLBACK"]
      when /\A(INSERT|UPDATE|DELETE)\b/i then [Regexp.last_match(1).upcase]
      else raise ArgumentError,"unsupported SQL"
      end
    end

    def install
      @workers.install
      ActiveSupport::Notifications.subscribe("sql.active_record",self)
    end

    def intervals
      @workers.intervals(@sessions).each do |id,spans|
        first = @traces[id]&.first
        first["overlap_count"] = spans.size if first
      end
    end

    # Before the first write we can still sample the pre-write state.
    def start(_name,_token,event)
      connection = event[:connection]
      sql = event[:sql].to_s.strip
      raw = connection&.instance_variable_get(:@raw_connection)
      id = @workers.enter(event,raw:raw,adapter:connection,read:sql.match?(/\ASELECT\b/i))
      return unless id
      if sql.match?(/\ASAVEPOINT\b/i)
        raw = connection.instance_variable_get(:@raw_connection)
        event[:yarv_implicit_start] = !raw.transaction_active?
        return
      end
      return unless @pending.dig(id,connection) && sql.match?(/\A(INSERT|UPDATE|DELETE)\b/i)
      acquire(id,connection)
    rescue StandardError
      @errors << "missing pre-write snapshot for #{id}"
    end

    def finish(_name,_token,event)
      id = @workers.current
      return unless id
      sql = event[:sql].to_s.strip
      return if event[:name] == "SCHEMA"
      raise ArgumentError if event[:exception]
      connection = event[:connection]
      if sql.match?(/\ASELECT\b/i)
        return if event[:cached]
        @connections[[id,Thread.current]] = connection
        if @pending.dig(id,connection)
          raw = connection.instance_variable_get(:@raw_connection)
          # EXPLAIN only compiles the query. SELECT 1 has no main transaction.
          plan = raw.execute("EXPLAIN #{sql}")
          acquire(id,connection) if plan.any? do |row|
            opcode,db = Hash === row ? row.values_at("opcode","p1") : row.values_at(1,2)
            opcode == "Transaction" && db == 0
          end
        end
        return
      end
      op,name = self.class.operation(sql)
      if op == "SAVEPOINT" && event.fetch(:yarv_implicit_start)
        record(id,connection,"IMPLICIT_START",nil,name)
        (@pending[id] ||= {}.compare_by_identity)[connection] = true
        return
      end
      if op == "BEGIN" && !sql.match?(/\b(IMMEDIATE|EXCLUSIVE)\b/i)
        record(id,connection,"DEFER")
        (@pending[id] ||= {}.compare_by_identity)[connection] = true
        return
      end
      if @pending.dig(id,connection)
        if %w[COMMIT ROLLBACK].include?(op)
          record(id,connection,"EMPTY_#{op}")
          @pending.fetch(id).delete(connection)
          return
        end
        raise ArgumentError unless %w[SAVEPOINT ROLLBACK_TO RELEASE].include?(op)
        record(id,connection,"DEFER_#{op}",nil,name)
        raw = connection.instance_variable_get(:@raw_connection)
        @pending.fetch(id).delete(connection) unless raw.transaction_active?
        return
      end
      update = YarvDbUpdates.parse(@targets,sql,event[:type_casted_binds]) if op == "UPDATE"
      record(id,connection,op,nil,name,update)
    rescue StandardError
      @errors << "unsupported SQL or snapshot for #{id}"
    ensure
      @workers.leave(event)
    end

    def acquire(id,connection)
      record(id,connection,"ACQUIRE")
      @pending.fetch(id).delete(connection)
    end

    def observe(id,index)
      token = Object.new
      connection = @connections[[id,Thread.current]] || ActiveRecord::Base.connection_pool.active_connection?
      raw = connection&.instance_variable_get(:@raw_connection)
      raise ArgumentError unless @workers.enter(token,raw:raw,read:true) == id
      raise ArgumentError if @pending.dig(id,connection)
      record(id,connection,"observe",index)
    rescue StandardError
      @errors << "missing snapshot for #{id}"
    ensure
      @workers.leave(token)
    end

    def record(id,connection,op,index=nil,name=nil,update=nil)
      @connections[[id,Thread.current]] = connection
      raw = connection.instance_variable_get(:@raw_connection)
      raise ArgumentError unless SQLite3::Database === raw
      sessions = (@sessions[id] ||= {}.compare_by_identity)
      unless sessions.key?(raw)
        path = raw.filename
        database = path.nil? || path.empty? ? raw : File.realpath(path)
        @databases[id] ||= database
        raise ArgumentError unless @databases[id] == database
        sessions[raw] = sessions.size
      end
      entry = {"connection"=>sessions.fetch(raw),"op"=>op,"event"=>index,"savepoint"=>name}.compact
      entry["update"] = update if update
      worker = @workers.register(id)
      entry["worker"] = worker if worker
      if op == "IMPLICIT_START" || op == "DEFER" || op.start_with?("DEFER_")
        @workers.append((@traces[id] ||= []),entry.merge("state"=>[]))
        return
      end
      rows = raw.execute(@query,@keys)
      raise ArgumentError unless rows.size == @keys.size
      values = rows.each_with_index.map do |row,i|
        pos,count,value = Hash === row ? row.values_at("pos","cnt","val") : row
        raise ArgumentError unless pos == i && ((count == 0 && value.nil?) || (count == 1 && Integer === value))
        value
      end
      @workers.append((@traces[id] ||= []),entry.merge("state"=>values))
    end
  end
end
