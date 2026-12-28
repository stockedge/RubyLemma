# frozen_string_literal: true

module RailsFormal
  # Distinct slots run concurrently. Reopening a slot supersedes its old worker.
  class GenDurableFifo
    def initialize(conn, slot: 1)
      raise ArgumentError,"invalid worker slot" unless Integer === slot && slot.between?(1,2**63-1)
      @slot = slot
      @db = conn
      @db.execute_batch(<<~SQL)
        CREATE TABLE IF NOT EXISTS ready(seq INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT UNIQUE NOT NULL);
        CREATE TABLE IF NOT EXISTS workers(slot INTEGER PRIMARY KEY, epoch INTEGER NOT NULL CHECK(typeof(epoch)='integer'));
        CREATE TABLE IF NOT EXISTS inflight(slot INTEGER PRIMARY KEY, name TEXT UNIQUE NOT NULL);
        CREATE TABLE IF NOT EXISTS dispatches(name TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS completions(name TEXT NOT NULL, slot INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS recoveries(name TEXT NOT NULL);
      SQL
      @db.transaction(:immediate) do
        @db.execute("INSERT INTO workers VALUES (?,1) ON CONFLICT(slot) DO UPDATE SET epoch=epoch+1",[slot])
        @epoch = @db.get_first_value("SELECT epoch FROM workers WHERE slot=?",[slot])
        @db.execute("INSERT INTO recoveries SELECT name FROM inflight WHERE slot=?",[slot])
        @db.execute("INSERT INTO ready(name) SELECT name FROM inflight WHERE slot=?",[slot])
        @db.execute("DELETE FROM inflight WHERE slot=?",[slot])
      end
    end

    def enqueue(key)
      current_worker do
        @db.execute("INSERT INTO jobs VALUES (?, 'pending')",[key])
        @db.execute("INSERT INTO ready(name) VALUES (?)",[key])
      end
    end

    def claim
      key = nil
      current_worker do
        key = @db.get_first_value("SELECT name FROM ready ORDER BY seq LIMIT 1")
        raise "empty FIFO" unless key
        @db.execute("INSERT INTO inflight VALUES (?,?)",[@slot,key])
        @db.execute("DELETE FROM ready WHERE name=?",[key])
        @db.execute("INSERT INTO dispatches VALUES (?)",[key])
      end
      key
    end

    def with_claim(key)
      current_worker do
        owner = @db.get_first_value("SELECT name FROM inflight WHERE slot=?",[@slot])
        raise "wrong FIFO owner" unless owner && owner == key
        yield
      end
    end

    def finish(key,outcome)
      with_claim(key) do
        @db.execute("DELETE FROM inflight WHERE slot=?",[@slot])
        case outcome
        when "retry"
          @db.execute("INSERT INTO ready(name) VALUES (?)",[key])
        when "ok","drop"
          @db.execute("UPDATE jobs SET phase=? WHERE name=?",[outcome == "ok" ? "ack" : "lost",key])
          @db.execute("INSERT INTO completions VALUES (?,?)",[key,@slot])
        else raise "unexpected FIFO outcome"
        end
      end
    end

    private

    def current_worker
      @db.transaction(:immediate) do
        epoch = @db.get_first_value("SELECT epoch FROM workers WHERE slot=?",[@slot])
        raise "stale FIFO worker" unless epoch == @epoch
        yield
      end
    end
  end
end
