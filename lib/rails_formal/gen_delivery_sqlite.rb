# frozen_string_literal: true
require "tmpdir"
require "json"
require "rbconfig"
require_relative "gen_sqlite_witness"
require_relative "gen_thread_fault"
require_relative "gen_durable_fifo"
require_relative "gen_partitioned_cells"

module RailsFormal
  class GenDeliverySqlite < GenSqliteWitness
    def self.replay(db,jobs,mode,trace,expected,fifo: nil,deltas: {},routes: nil,retry_limit: nil,restart_after_retry: false,partial_retry: false,db_prefixes: nil)
      require "sqlite3"
      unknown = {"status"=>"unknown"}
      return unknown if trace.count { |e| e[2] == "crash" } > 8
      Dir.mktmpdir do |dir|
        path = File.join(dir,"state.sqlite")
        worker = new(path,db,1)
        layout = GenPartitionedCells.new(path,routes) if routes
        worker.setup(deltas,layout)
        if retry_limit
          initial = layout ? layout.read(db.keys).reduce({},:merge) : SQLite3::Database.open(path) { |c| worker.values(c) }
          File.binwrite(path+".prefixes",JSON.generate(initial.values_at(*db.keys))+"\n")
        end
        exits = []
        counts = Hash.new(0)
        segments = trace.slice_after do |_,cmd,r|
          r == "crash" || (restart_after_retry && %w[raise_before raise_after].include?(r) &&
            (counts[cmd[1]] += 1) <= retry_limit)
        end.to_a
        return unknown if segments.length > 9
        segments << [] if fifo && (trace.empty? || trace.last[2] == "crash")
        segments.each_with_index do |segment,index|
          restart = restart_after_retry && index+1 < segments.length
          file = File.join(dir,"segment.json")
          if fifo
            segment = segment.map do |i,cmd,r|
              raise "invalid FIFO operation" unless %w[enqueue once].include?(cmd.first)
              [i,cmd.first == "once" ? ["once"] : cmd,r]
            end
          end
          File.binwrite(file,JSON.generate([db.keys,mode,segment,!fifo.nil?,routes,retry_limit,restart]))
          system(RbConfig.ruby,__FILE__,file,path)
          code = $?.exitstatus
          return unknown unless code == (restart ? 75 : (segment.last&.at(2) == "crash" ? 73 : 0))
          exits << code
        end
        attempts = trace.filter_map do |_,(op,key,*),outcome|
          [key,op,outcome] if outcome && %w[attempt once].include?(op)
        end
        active = {"status"=>"unobserved","adapter"=>"test"}
        evidence = {}
        final = SQLite3::Database.open(path) do |reader|
          if retry_limit
            observed = File.readlines(path+".prefixes").map { |line| JSON.parse(line) }
            return unknown unless observed.size == trace.size+1 && (!db_prefixes || observed == db_prefixes)
            evidence["db_prefixes"] = observed
            pending = reader.execute("SELECT name FROM retries ORDER BY name").flatten
            wanted = []
            if partial_retry
              wanted = attempts.group_by(&:first).filter_map do |key,rows|
                key if rows.length <= retry_limit && %w[raise_before raise_after].include?(rows.last.last)
              end.sort
              evidence["pending_retries"] = pending
            end
            return unknown unless pending == wanted
            pending.each do |key|
              entry = JSON.parse(reader.get_first_value("SELECT payload FROM retries WHERE name=?",[key]))
              id = reader.get_first_value("SELECT job_id FROM envelopes WHERE name=?",[key])
              return unknown unless id && entry["job_id"] == id && entry["arguments"] == [key] &&
                entry["job_class"] == "RailsFormal::GenDeliveryJob" &&
                entry["executions"] == attempts.count { |row| row.first == key }
            end
            evidence["redeliveries"] = reader.execute("SELECT name,num FROM redeliveries ORDER BY rowid")
            seen = Hash.new(0)
            expected_order = attempts.filter_map do |key,_,_|
              n = seen[key] += 1
              [key,n] if n > 1
            end
            return unknown unless evidence["redeliveries"] == expected_order
          end
          errors = reader.execute("SELECT name,phase,effects FROM body_errors ORDER BY rowid")
          counts = Hash.new(0)
          requested = attempts.filter_map do |key,op,r|
            if %w[ok crash raise_after].include?(r) && (op == "attempt" || counts[key].zero?)
              counts[key] += 1
            end
            [key,r,counts[key]] if %w[raise_before raise_after].include?(r)
          end
          return unknown unless errors == requested
          evidence["body_errors"] = errors unless errors.empty?
          if fifo
            order = reader.execute("SELECT name FROM dispatches ORDER BY rowid").flatten
            recovered = reader.execute("SELECT name FROM recoveries ORDER BY rowid").flatten
            pending = reader.execute("SELECT name FROM ready ORDER BY seq").flatten
            return unknown unless order == attempts.map(&:first) && pending == fifo &&
              recovered == attempts.filter_map { |key,_,r| key if r == "crash" } &&
              reader.get_first_value("SELECT count(*) FROM inflight").zero?
            evidence["fifo"] = {"dispatches"=>order,"recovered"=>recovered,"pending"=>pending}
            completed = reader.execute("SELECT name,slot FROM completions ORDER BY rowid")
            evidence["fifo"]["completions"] = completed
            if reader.get_first_value("SELECT count(*) FROM missing_adapter").zero?
              return unknown unless completed == completion_order(trace)
            end
          end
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
          if layout
            evidence["partitions"] = layout.read(db.keys)
            values = evidence["partitions"].reduce({},:merge)
          else
            values = worker.values(reader)
          end
          {"db"=>values,"queue"=>queue,"effects"=>effects}
        end
        log = path + ".failures"
        final["failures"] = File.readlines(log).map { |line| JSON.parse(line) } if File.exist?(log)
        return unknown unless final == expected
        final.merge(evidence).merge("status"=>"reproduced","exit_codes"=>exits,"active_job"=>active)
      end
    rescue LoadError
      {"status"=>"blocked","reason"=>"sqlite3"}
    rescue StandardError
      {"status"=>"unknown"}
    end

    def self.completion_order(trace)
      order = []
      trace.chunk { |_,cmd,r| cmd.first == "once" && r == "ok" }.each do |success,events|
        if success
          events.each_slice(2) do |a,b|
            order << [b[1][1],2] if b
            order << [a[1][1],1]
          end
        else
          events.each { |_,cmd,r| order << [cmd[1],1] if r == "drop" }
        end
      end
      order
    end

    def setup(deltas={},layout=nil)
      @layout = layout
      @layout&.split(@connections.first)
      @connections.first.execute_batch(<<~SQL)
        CREATE TABLE jobs(name TEXT PRIMARY KEY,phase TEXT);
        CREATE TABLE effects(name TEXT);
        CREATE TABLE body_errors(name TEXT,phase TEXT,effects INTEGER);
        CREATE TABLE redeliveries(name TEXT,num INTEGER);
        CREATE TABLE retries(name TEXT PRIMARY KEY,payload TEXT NOT NULL);
        CREATE TABLE postings(name TEXT NOT NULL, cell INTEGER NOT NULL, delta INTEGER NOT NULL,
          PRIMARY KEY(name,cell));
        CREATE TABLE envelopes(name TEXT PRIMARY KEY,job_id TEXT UNIQUE NOT NULL,payload TEXT);
        CREATE TABLE attempts(name TEXT,job_id TEXT,op TEXT,outcome TEXT);
        CREATE TABLE missing_adapter(reason TEXT);
        CREATE TABLE intents(name TEXT PRIMARY KEY);
        CREATE TABLE live_at_end(name TEXT PRIMARY KEY);
      SQL
      deltas.each do |job,changes|
        changes.each do |key,delta|
          @connections.first.execute("INSERT INTO postings VALUES (?,?,?)",[job,@keys.index(key),delta])
        end
      end
    ensure
      close
    end

    def self.segment(file,path)
      require "sqlite3"
      keys,mode,trace,fifo,routes,retry_limit,restart = JSON.parse(File.binread(file))
      new_worker = allocate
      new_worker.consume(path,keys,mode,trace,fifo,routes,retry_limit,restart)
    end

    def paired_delivery(path,conn,first)
      key = first.claim
      GenDeliveryJob.dispatch(conn,key,"once","ok",worker:first) do
        # Pause inside perform, with no write transaction open.
        Thread.new do
          SQLite3::Database.open(path) do |db|
            @layout&.attach(db)
            second = GenDurableFifo.new(db,slot:2)
            other = second.claim
            raise "missing overlap" unless db.get_first_value("SELECT count(*) FROM inflight") == 2
            second.with_claim(other) do
              GenDeliveryJob.dispatch(db,other,"once","ok") { apply_once(db,other) }
            end
            second.finish(other,"ok")
          end
        end.value
        first.with_claim(key) { apply_once(conn,key) }
      end
      first.finish(key,"ok")
    end

    def apply_once(conn,key)
      unless conn.transaction_active?
        return conn.transaction(:immediate) { apply_once(conn,key) }
      end
      conn.execute("INSERT INTO effects SELECT ? WHERE NOT EXISTS (SELECT 1 FROM effects WHERE name=?)",[key,key])
      return if conn.changes.zero?
      conn.execute("SELECT cell,delta FROM postings WHERE name=? ORDER BY cell",[key]).each do |cell,delta|
        conn.execute("UPDATE #{@layout ? @layout.table(cell) : 'cells'} SET v=v+? WHERE id=?",[delta,cell])
        raise "missing posting cell" unless conn.changes == 1
      end
    end

    def attach_layout(conn,path,routes)
      @layout = routes && GenPartitionedCells.new(path,routes)
      @layout&.attach(conn)
    end

    def consume(path,keys,mode,trace,fifo=false,routes=nil,retry_limit=nil,restart=false)
      require_relative "gen_delivery_job" if retry_limit
      conn = SQLite3::Database.new(path)
      attach_layout(conn,path,routes)
      durable = GenDurableFifo.new(conn) if fifo
      @connections,@keys,@depth = [conn],keys,[0]
      owner = nil
      log = path + ".failures"
      failed = {}
      File.foreach(log) { |line| failed[JSON.parse(line).first] = true } if File.exist?(log)
      # Callback intents are logged only for observation. Their pending
      # callbacks are process-local and cannot be recovered from this log.
      conn.execute("CREATE TEMP TABLE callbacks(name TEXT PRIMARY KEY)")
      if durable
        begin
          require_relative "gen_delivery_job"
          pairs = true
        rescue LoadError
          pairs = false
        end
      end
      until trace.empty?
        if pairs && trace.length >= 2 && trace.first(2).all? { |_,cmd,r| cmd.first == "once" && r == "ok" }
          paired_delivery(path,conn,durable)
          trace.shift(2)
          next
        end
        i,cmd,outcome = trace.shift
        op,key = cmd
        raise "failed worker resumed" if failed[i]
        raise "overlapping producer" if owner && owner != i && op != "raise"
        case op
        when "raise"
          klass = GenThreadFault::CLASSES.fetch(key)
          begin
            raise klass
          rescue StandardError => error
            raise unless error.instance_of?(klass)
            failed[i] = true
            if owner == i
              abort_worker(0)
              owner = nil
            end
            File.open(path + ".failures","a") { |f| f.puts JSON.generate([i,error.class.name]) }
          end
        when "enqueue"
          if durable
            durable.enqueue(key)
          elsif owner && mode == "callback"
            conn.execute("INSERT INTO intents VALUES (?)",[key])
            conn.execute("INSERT INTO callbacks VALUES (?)",[key])
          else
            conn.execute("INSERT INTO jobs VALUES (?,?)",[key,owner ? mode : "pending"])
          end
        when "publish","recover","attempt","once"
          raise "delivery during transaction" if owner
          key = durable.claim if durable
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
              next unless %w[crash ok raise_after].include?(outcome)
              if op == "once"
                apply_once(conn,key)
              else
                conn.execute("INSERT INTO effects VALUES (?)",[key])
              end
              exit! 73 if !durable && outcome == "crash"
            end
            begin
              require_relative "gen_delivery_job"
            rescue LoadError
              raise if retry_limit || %w[raise_before raise_after].include?(outcome)
              conn.execute("INSERT INTO missing_adapter VALUES ('active_job')")
              dispatch = action
            else
              dispatch = -> { GenDeliveryJob.dispatch(conn,key,op,outcome,retry_limit:retry_limit,&action) }
            end
            durable ? durable.with_claim(key,&dispatch) : dispatch.call
            if durable
              exit! 73 if outcome == "crash"
              durable.finish(key,outcome)
            elsif !retry_limit && %w[ok drop].include?(outcome)
              conn.execute("UPDATE jobs SET phase=? WHERE name=?",[outcome == "ok" ? "ack" : "lost",key])
            end
          end
        else
          raise "invalid transaction" unless execute(0,cmd)
          owner = i if op == "begin"
          owner = nil if %w[commit rollback].include?(op)
        end
        if retry_limit
          cells = @layout ? @layout.read(keys).reduce({},:merge) : SQLite3::Database.open(path) { |c| values(c) }
          File.open(path+".prefixes","a") { |f| f.puts JSON.generate(cells.values_at(*keys)) }
          if restart && trace.empty?
            raise "missing durable retry" unless conn.get_first_value("SELECT 1 FROM retries WHERE name=?",[key])
            exit! 75
          end
        end
      end
      raise "open transaction" if owner
      raise "unconsumed retry" if retry_limit && !GenDeliveryJob.queue_adapter.enqueued_jobs.empty?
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
