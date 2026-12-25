# frozen_string_literal: true
require "tmpdir"
require "json"
require "rbconfig"
require_relative "gen_sqlite_witness"

module RailsFormal
  class GenDeliverySqlite < GenSqliteWitness
    def self.replay(db,jobs,mode,trace,expected)
      require "sqlite3"
      unknown = {"status"=>"unknown"}
      return unknown if trace.count { |e| e[2] == "crash" } > 8
      Dir.mktmpdir do |dir|
        path = File.join(dir,"state.sqlite")
        worker = new(path,db,1)
        worker.setup
        exits = []
        trace.slice_after { |event| event[2] == "crash" }.each do |segment|
          file = File.join(dir,"segment.json")
          File.binwrite(file,JSON.generate([db.keys,mode,segment]))
          system(RbConfig.ruby,__FILE__,file,path)
          code = $?.exitstatus
          return unknown unless code == (segment.last[2] == "crash" ? 73 : 0)
          exits << code
        end
        attempts = trace.filter_map do |_,(op,key,*),outcome|
          [key,op,outcome] if outcome && %w[attempt once].include?(op)
        end
        active = {"status"=>"unobserved","adapter"=>"test"}
        final = SQLite3::Database.open(path) do |reader|
          if reader.get_first_value("SELECT count(*) FROM missing_adapter").positive?
            active["status"] = "blocked"
          elsif !attempts.empty?
            rows = reader.execute(<<~SQL)
              SELECT a.name,a.op,a.outcome,a.job_id,e.job_id FROM attempts a
              LEFT JOIN envelopes e ON a.name=e.name ORDER BY a.rowid
            SQL
            return unknown unless rows.map { |row| row.take(3) } == attempts
            return unknown unless rows.all? { |row| row[3] && row[3] == row[4] }
            active.merge!("status"=>"reproduced","attempts"=>rows.size,
                          "job_ids"=>rows.map { |row| row[3] }.uniq.size)
          end
          queue = reader.execute("SELECT name,phase FROM jobs").to_h
          live = reader.execute("SELECT name FROM live_at_end").flatten
          reader.execute("SELECT name FROM intents").each do |(name)|
            queue[name] ||= live.include?(name) ? "callback" : "lost"
          end
          effects = jobs.to_h { |j| [j,reader.get_first_value("SELECT count(*) FROM effects WHERE name=?",[j])] }
          {"db"=>worker.values(reader),"queue"=>queue,"effects"=>effects}
        end
        return unknown unless final == expected
        final.merge("status"=>"reproduced","exit_codes"=>exits,"active_job"=>active)
      end
    rescue LoadError
      {"status"=>"blocked","reason"=>"sqlite3"}
    rescue StandardError
      {"status"=>"unknown"}
    end

    def setup
      @connections.first.execute_batch(<<~SQL)
        CREATE TABLE jobs(name TEXT PRIMARY KEY,phase TEXT);
        CREATE TABLE effects(name TEXT);
        CREATE TABLE envelopes(name TEXT PRIMARY KEY,job_id TEXT UNIQUE NOT NULL,payload TEXT);
        CREATE TABLE attempts(name TEXT,job_id TEXT,op TEXT,outcome TEXT);
        CREATE TABLE missing_adapter(reason TEXT);
        CREATE TABLE intents(name TEXT PRIMARY KEY);
        CREATE TABLE live_at_end(name TEXT PRIMARY KEY);
      SQL
    ensure
      close
    end

    def self.segment(file,path)
      require "sqlite3"
      keys,mode,trace = JSON.parse(File.binread(file))
      new_worker = allocate
      new_worker.consume(path,keys,mode,trace)
    end

    def consume(path,keys,mode,trace)
      conn = SQLite3::Database.new(path)
      @connections,@keys,@depth = [conn],keys,[0]
      owner = nil
      # Callback intents are logged only for observation. Their pending
      # callbacks are process-local and cannot be recovered from this log.
      conn.execute("CREATE TEMP TABLE callbacks(name TEXT PRIMARY KEY)")
      trace.each do |i,cmd,outcome|
        op,key = cmd
        raise "overlapping producer" if owner && owner != i
        case op
        when "enqueue"
          if owner && mode == "callback"
            conn.execute("INSERT INTO intents VALUES (?)",[key])
            conn.execute("INSERT INTO callbacks VALUES (?)",[key])
          else
            conn.execute("INSERT INTO jobs VALUES (?,?)",[key,owner ? mode : "pending"])
          end
        when "publish","recover","attempt","once"
          raise "delivery during transaction" if owner
          phase = conn.get_first_value("SELECT phase FROM jobs WHERE name=?",[key])
          if !phase && op == "publish" && conn.get_first_value("SELECT 1 FROM callbacks WHERE name=?",[key])
            exit! 73 if outcome == "crash"
            conn.execute("INSERT INTO jobs VALUES (?, 'pending')",[key])
            next
          end
          raise "missing job" unless phase
          if op == "publish" || op == "recover"
            next unless phase == mode
            exit! 73 if outcome == "crash"
            conn.execute("UPDATE jobs SET phase='pending' WHERE name=?",[key])
          elsif phase == "pending"
            action = lambda do
              next unless %w[crash ok].include?(outcome)
              if op == "once"
                conn.execute("INSERT INTO effects SELECT ? WHERE NOT EXISTS (SELECT 1 FROM effects WHERE name=?)",[key,key])
              else
                conn.execute("INSERT INTO effects VALUES (?)",[key])
              end
              exit! 73 if outcome == "crash"
            end
            begin
              require_relative "gen_delivery_job"
            rescue LoadError
              conn.execute("INSERT INTO missing_adapter VALUES ('active_job')")
              action.call
            else
              GenDeliveryJob.dispatch(conn,key,op,outcome,&action)
            end
            if %w[ok drop].include?(outcome)
              conn.execute("UPDATE jobs SET phase=? WHERE name=?",[outcome == "ok" ? "ack" : "lost",key])
            end
          end
        else
          raise "invalid transaction" unless execute(0,cmd)
          owner = i if op == "begin"
          owner = nil if %w[commit rollback].include?(op)
        end
      end
      raise "open transaction" if owner
      # The final, normally exiting segment reports live callbacks. Crashed
      # processes never persist this observation, and no worker consumes it.
      conn.execute("INSERT INTO live_at_end SELECT name FROM callbacks")
    ensure
      conn&.close
    end
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    RailsFormal::GenDeliverySqlite.segment(*ARGV)
  rescue StandardError
    exit 74
  end
end
