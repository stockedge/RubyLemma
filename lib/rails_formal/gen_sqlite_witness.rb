# frozen_string_literal: true
require "tmpdir"

module RailsFormal
  # One writer connection per worker plus an independent committed-state reader.
  class GenSqliteWitness
    def initialize(path,db,count)
      @connections = []
      @depth = Array.new(count,0)
      @keys = db.keys
      (count+1).times do
        conn = SQLite3::Database.new(path)
        @connections << conn
        conn.busy_timeout = 0
      end
      reader = @connections.last
      reader.execute("CREATE TABLE cells (id INTEGER PRIMARY KEY, v INTEGER NOT NULL CHECK(typeof(v)='integer'))")
      db.values.each_with_index { |v,i| reader.execute("INSERT INTO cells VALUES (?,?)",[i,v]) }
      raise "initial mismatch" unless values(reader) == db
    rescue StandardError
      close
      raise
    end

    def values(conn)
      @keys.zip(conn.execute("SELECT v FROM cells ORDER BY id").flatten).to_h
    end

    def execute(i,cmd)
      conn = @connections.fetch(i)
      op,key,n = cmd
      case op
      when "begin" then conn.execute("BEGIN IMMEDIATE")
      when "db_add"
        raise "invalid update" unless cmd.size == 3 && (slot = @keys.index(key))
        conn.execute("UPDATE cells SET v=v+? WHERE id=?",[n,slot])
        raise "missing cell" unless conn.changes == 1
      when "commit","rollback"
        raise "open savepoint" unless @depth[i].zero?
        conn.execute(op == "commit" ? "COMMIT" : "ROLLBACK")
      when "savepoint"
        raise "no transaction" unless conn.transaction_active?
        conn.execute("SAVEPOINT nested")
        @depth[i] += 1
      when "release","rollback_to"
        raise "no savepoint" unless @depth[i].positive?
        conn.execute("ROLLBACK TO nested") if op == "rollback_to"
        conn.execute("RELEASE nested")
        @depth[i] -= 1
      when "writer" then return conn.transaction_active?
      when "busy"
        return false if conn.transaction_active?
        begin
          execute(i,key)
          return false
        rescue SQLite3::BusyException
          return true
        end
      else return false
      end
      true
    end

    def abort_worker(i)
      conn = @connections.fetch(i)
      conn.execute("ROLLBACK") if conn.transaction_active?
      @depth[i] = 0
    end

    def compare(state)
      db = values(@connections.last)
      return unless db == state.fetch("db")
      tx = state.fetch(:tx) { state.fetch("tx") }
      active = @connections.each_index.select { |i| @connections[i].transaction_active? }
      return unless active == (tx ? [tx[0]] : [])
      pending = tx && values(@connections.fetch(tx[0]))
      return if tx && (pending != tx[1] || @depth.fetch(tx[0]) != tx[3].size)
      {"db"=>db,"pending"=>pending,"scope"=>"controlled_sqlite_threads"}
    end

    def close
      @connections.reverse_each(&:close)
    end
  end
end
