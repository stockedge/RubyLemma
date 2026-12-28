# frozen_string_literal: true
require "tmpdir"
require_relative "gen_audit"
require_relative "gen_wal_guard"
require_relative "gen_wal_plan"
require_relative "gen_wal_series"
require_relative "gen_wal_bounds"
require_relative "gen_wal_crash"
require_relative "gen_wal_receipt"
require_relative "gen_wal_outbox"

module RailsFormal
  # Concurrent SQLite transactions with a controlled, reproducible order.
  class GenWal
    include GenWalPlan
    include GenWalSeries
    include GenWalBounds
    include GenWalCrash
    include GenWalReceipt
    include GenWalOutbox
    def initialize(spec)
      raise ArgumentError unless Hash === spec && spec.keys.all?(String) && (spec.keys - %w[bounds guards crash_after lost_ack outbox attempts orders]).sort == %w[db invariants threads]
      threads = spec.fetch("threads")
      raise ArgumentError unless Array === threads && threads.size >= 2
      @series = threads.size > 2 || spec.key?("orders")
      @branching = true if @series
      db = spec.fetch("db")
      raise ArgumentError unless Hash === db && db.size.between?(1,64) && db.keys.all?(String)
      @keys = db.keys.sort
      @initial = @keys.map { |key| integer(db[key]) }
      if spec.key?("guards")
        guards = spec["guards"]
        raise ArgumentError unless Array === guards && guards.size == threads.size && guards.any?
        @guards = guards.map { |g| GenWalGuard.new(@keys,g) unless g.nil? }
      end
      bounds = spec.fetch("bounds",{})
      raise ArgumentError unless Hash === bounds && (!spec.key?("bounds") || !bounds.empty?)
      @bounds = bounds.map do |key,range|
        k = @keys.index(key)
        raise ArgumentError unless k && Array === range && range.size == 2
        lo,hi = range.map { |v| integer(v) }
        raise ArgumentError unless @initial[k].between?(lo,hi)
        [k,lo,hi]
      end
      checks = spec.fetch("invariants")
      raise ArgumentError unless Array === checks && checks.size.between?(1,64)
      @checks = checks.map do |item|
        raise ArgumentError unless Array === item && item.size == 2
        keys,value = item
        if Array === keys
          raise ArgumentError unless keys.uniq == keys
          keys = keys.to_h { |key| [key,1] }
        end
        raise ArgumentError unless Hash === keys && !keys.empty?
        slots = keys.to_h do |key,weight|
          slot = @keys.index(key) || raise(ArgumentError)
          raise ArgumentError if integer(weight).zero?
          [slot,weight]
        end
        raise ArgumentError unless weighted_total(slots,@initial) == integer(value)
        [slots,value]
      end
      @tx = threads.map do |ops|
        raise ArgumentError unless Array === ops && ops.size.between?(3,66) &&
          ops.first == ["begin"] && ops.last == ["commit"]
        @remaining = 64
        parse_steps(ops[1...-1])
      end
      configure_crashes(spec) if spec.key?("crash_after")
      configure_receipts(spec) if spec.key?("lost_ack")
      @outbox = spec.fetch("outbox",false)
      raise ArgumentError unless @outbox == false || ([true,"delta"].include?(@outbox) && @requests)
      if spec.key?("attempts")
        @attempts = spec.fetch("attempts")
        raise ArgumentError unless @outbox == "delta" && Array === @attempts &&
          @attempts.size.between?(1,64)
        @attempts = @attempts.map do |entry|
          entry = [0,entry] if String === entry
          raise ArgumentError unless Array === entry && entry.size == 2
          rank,outcome = entry
          raise ArgumentError if integer(rank).negative? || !%w[drop lost ok].include?(outcome)
          [rank,outcome]
        end
      end
      @guards ||= Array.new(@tx.size) if @branching
      ids = @tx.each_index.to_a
      @orders = @bounds.empty? && !@guards ? [ids] : [ids,ids.reverse]
      configure_orders(spec.fetch("orders"),ids) if spec.key?("orders")
      @orders.each do |order|
        expected = @initial.dup
        order.each do |i|
          next if @guards && @guards[i] && !@guards[i].enabled?(expected)
          simulate(@tx[i],expected)
        end
      end
    end

    def run(dir)
      require "sqlite3"
      breaches = []
      runs = @orders.each_with_index.map do |transactions,i|
        order = Dir.mktmpdir { |tmp| replay(File.join(tmp,"wal.db"),transactions) }
        if @requests
          Dir.mktmpdir do |tmp|
            source = File.join(tmp,"requests.db")
            order["receipts"] = replay_receipts(source,transactions)
            if @outbox
              alternate = File.join(tmp,"alternate.db")
              SQLite3::Database.open(source) { |db| db.execute("VACUUM INTO ?",[alternate]) }
              if @attempts
                copy = File.join(tmp,"retry.db")
                SQLite3::Database.open(source) { |db| db.execute("VACUUM INTO ?",[copy]) }
                order["attempts"] = retry_probe(copy,File.join(tmp,"inbox.db"))
              end
              order["delivery"] = delivery_probe(source,File.join(tmp,"receiver.db"),transactions)
              order["reordered"] = delivery_probe(alternate,File.join(tmp,"late.db"),transactions.reverse,latest:true)
            end
          end
        end
        order["order"] = transactions.dup if @series
        order["violations"] = []
        order.fetch("commits") { [order["fresh"],order["final"]] }.each_with_index do |row,t|
          @checks.each_with_index do |(slots,value),j|
            order["violations"] << [t,j] unless weighted_total(slots,row) == value
          end
          @bounds.each do |k,lo,hi|
            breaches << [i,t,@keys[k],row[k]] unless row[k].between?(lo,hi)
          end
        end
        order
      end
      result,reverse = runs
      result["additional_orders"] = runs.drop(2) if runs.size > 2
      result.merge!("reverse"=>reverse,"bound_violations"=>breaches) if reverse
      cert = GenAudit.verify(dir,"wal.lean",lean(result))
      status = cert["status"]
      result["any_order_invariants"] = @checks.map do |slots,_|
        status == "proved" && invariant_preserved?(slots) ? "proved" : "unknown"
      end
      result["any_order_int64"] = @keys.each_with_index.to_h do |key,k|
        [key,status == "proved" && (int64_safe?(k) || guarded_limits(k)) ? "proved" : "unknown"]
      end
      repeated = repeated_strategies
      result["repeated_int64"] = repeated.to_h do |k,proof|
        [@keys[k],status == "proved" && proof&.fetch(:safe) ? "proved" : "unknown"]
      end
      unless @bounds.empty?
        result["repeated_bounds"] = @bounds.to_h do |k,_,_|
          [@keys[k],status == "proved" && repeated[k]&.fetch(:bounded) ? "proved" : "unknown"]
        end
        result["any_order_bounds"] = bound_strategies.to_h do |k,mode|
          [@keys[k],status == "proved" && mode ? "proved" : "unknown"]
        end
      end
      violations = runs.flat_map { |r| r.fetch("violations") } + breaches
      status = violations.empty? ? "reproduced" : "violated" if status == "proved"
      if @attempts && runs.any? { |r| r.fetch("attempts").last.fetch("pending").positive? }
        result["reason"] = "delivery attempts exhausted"
        status = "unknown" if status == "reproduced"
      end
      result.merge("keys"=>@keys,"status"=>status,"certificate"=>cert)
    rescue LoadError => e
      {"status"=>"blocked","reason"=>e.message}
    rescue SQLite3::Exception, RuntimeError => e
      {"status"=>"unknown","reason"=>e.message}
    end

    def lean(result)
      raise ArgumentError unless @series || result.fetch("code") == 517
      code = File.read(File.expand_path("../../Rails/GenWal.lean",__dir__),encoding:"UTF-8")
      code += "\nopen GenWal\n"
      code += "def initial : State := fun i => (#{@initial.inspect} : List Int).getD i 0\n"
      if @branching
        code << plan_lean(result)
        code << crash_lean(result) if @cuts
        code << receipt_lean(result) if @requests
        code << delivery_lean(result) if @outbox
        code << retry_lean(result) if @attempts
      else
        @tx.each_with_index do |tx,i|
          ops = tx.map { |k,d| "(#{k}, #{d})" }.join(", ")
          code += "def tx#{i} : Tx := [#{ops}]\n"
        end
        if @guards
          code << guarded_lean(result)
        else
          code += "def firstCommit := execute initial tx0\ndef secondCommit := execute firstCommit tx1\n"
          code += "theorem retryOrder : commit 1 0 firstCommit tx1 = none /\\ commit 1 1 firstCommit tx1 = some secondCommit := stale_retry 0 initial tx0 tx1\n"
        end
      end
      code << invariant_prefix_lean
      code << all_bounds_lean
      return code if @series
      {"stale"=>"initial","fresh"=>"firstCommit","final"=>"secondCommit"}.each do |key,state|
        values = result.fetch(key).map { |v| integer(v) }
        code += "theorem #{key}Rows : (List.range #{@keys.size}).map #{state} = #{values.inspect} := by decide +kernel\n"
      end
      @checks.each_with_index do |(slots,v),i|
        %w[firstCommit secondCommit].each_with_index do |state,t|
          rel = result.fetch("violations").include?([t,i]) ? "!=" : "=="
          code += "theorem check#{t}_#{i} : (total #{lean_keys(slots)} #{state} #{rel} (#{v} : Int)) = true := by decide +kernel\n"
        end
        next if @guards || result.fetch("violations").any? { |_,j| i == j }
        code += "theorem balance#{i} (s : State) : total #{lean_keys(slots)} (execute s tx0) = total #{lean_keys(slots)} s /\\ " \
                "total #{lean_keys(slots)} (execute (execute s tx0) tx1) = total #{lean_keys(slots)} s := by\n" \
                "  exact both_commits #{lean_keys(slots)} s tx0 tx1 (by decide +kernel) (by decide +kernel)\n"
      end
      code << bounds_lean(result) if result["reverse"]
      code
    end

    private

    def guarded_lean(result)
      code = +""
      @guards.each_with_index do |guard,i|
        condition = guard ? guard.lean : "true"
        code << "def guard#{i} (s : State) : Bool := #{condition}\n"
        next_index = 0
        guard&.lower&.each do |k,limit|
          debit = -@tx[i].sum { |slot,d| slot == k ? d : 0 }
          next unless debit.positive? && limit >= debit
          suffix = next_index.zero? ? "" : "_#{k}"
          next_index += 1
          code << "theorem funded#{i}#{suffix} (s : State) (h : 0 <= s #{k}) : 0 <= guarded guard#{i} tx#{i} s #{k} := by\n" \
                  "  apply funded_guard s guard#{i} #{k} tx#{i} h\n" \
                  "  intro enabled\n" \
                  "  have hd : -delta #{k} tx#{i} = #{debit} := by decide +kernel\n" \
                  "  rw [hd]\n" \
                  "  simp [guard#{i}] at enabled <;> omega\n"
        end
        @checks.each_with_index do |(slots,_),j|
          next unless @tx[i].sum { |slot,d| slots.fetch(slot,0) * d }.zero?
          code << "theorem guardedSum#{i}_#{j} (s : State) : total #{lean_keys(slots)} (guarded guard#{i} tx#{i} s) = total #{lean_keys(slots)} s := by\n" \
                  "  exact guarded_total #{lean_keys(slots)} guard#{i} tx#{i} (by decide +kernel) s\n"
        end
      end
      [result,result.fetch("reverse")].each_with_index do |row,i|
        a,b = @orders[i]
        first,last = i.zero? ? %w[firstCommit secondCommit] : %w[revFirst revFinal]
        choices = row.fetch("decisions")
        raise ArgumentError unless Array === choices && choices.size == 3 && choices.all? { |x| [true,false].include?(x) }
        code << "def #{first} := guarded guard#{a} tx#{a} initial\n"
        code << "def #{last} := guarded guard#{b} tx#{b} #{first}\n"
        code << "theorem choices#{i} : [guard#{a} initial, guard#{b} initial, guard#{b} #{first}] = #{choices.inspect} := by decide +kernel\n"
        code << "theorem retry#{i} : commit 1 0 #{first} (selectTx guard#{b} tx#{b} initial) = none /\\ " \
                "commit 1 1 #{first} (selectTx guard#{b} tx#{b} #{first}) = some #{last} := by\n" \
                "  exact guarded_retry 0 initial #{first} guard#{b} tx#{b}\n"
      end
      code
    end

    def bounds_lean(result)
      rev = result.fetch("reverse")
      raise ArgumentError unless rev.fetch("code") == 517 && rev["stale"] == @initial
      code = @guards ? +"" : +"def revFirst := execute initial tx1\ndef revFinal := execute revFirst tx0\n"
      %w[revFirst revFinal].each_with_index do |state,t|
        values = rev.fetch(t.zero? ? "fresh" : "final").map { |v| integer(v) }
        code << "theorem reverseRows#{t} : (List.range #{@keys.size}).map #{state} = #{values.inspect} := by decide +kernel\n"
        @checks.each_with_index do |(slots,v),j|
          rel = rev.fetch("violations").include?([t,j]) ? "!=" : "=="
          code << "theorem revSum#{t}_#{j} : (total #{lean_keys(slots)} #{state} #{rel} (#{v} : Int)) = true := by decide +kernel\n"
        end
      end
      @bounds.each do |k,lo,hi|
        bad = result.fetch("bound_violations").select { |v| v[2] == @keys[k] }
        [%w[firstCommit secondCommit],%w[revFirst revFinal]].each_with_index do |states,i|
          states.each_with_index do |state,t|
            row = (i.zero? ? result : rev).fetch(t.zero? ? "fresh" : "final")
            ok = !bad.include?([i,t,@keys[k],row.fetch(k)])
            code << "theorem range#{i}_#{t}_#{k} : decide ((#{lo} : Int) <= #{state} #{k} /\\ #{state} #{k} <= (#{hi} : Int)) = #{ok} := by decide +kernel\n"
          end
        end
        next if @guards || !bad.empty?
        code << "theorem safeRow#{k} (pre post : List Tx) (h : [tx0, tx1].Perm (pre ++ post)) :\n" \
                "    (#{lo} : Int) <= finish initial pre #{k} /\\ finish initial pre #{k} <= (#{hi} : Int) := by\n" \
                "  exact any_order initial [tx0, tx1] #{k} (#{lo}) (#{hi}) (by decide +kernel) (by decide +kernel) pre post h\n"
      end
      code
    end

    # Use Ruby and Lean integers for products, never SQLite REAL promotion.
    def weighted_total(slots,row)
      slots.sum { |k,w| row.fetch(k) * w }
    end

    def lean_keys(slots)
      return "(#{slots.keys.inspect} : List Nat)" if slots.values.all? { |w| w == 1 }
      terms = slots.map { |k,w| "(#{k},#{w})" }
      "([#{terms.join(',')}] : List (Prod Nat Int))"
    end

    def integer(v)
      raise ArgumentError unless Integer === v && v.between?(-2**63,2**63-1)
      v
    end

    def rows(db)
      db.execute("SELECT v FROM cells ORDER BY id").flatten
    end

    def attempt(db,index,trace=[])
      guard = @guards && @guards[index]
      allowed = !guard || guard.select(db)
      yield allowed if block_given?
      # Guarded attempts also commit their version, including skipped writes.
      db.execute("UPDATE revision SET n=n+1") if @guards
      apply(db,@tx[index],trace) if allowed
      allowed
    end

    def open_cells(path)
      writer = SQLite3::Database.new(path)
      raise "WAL unavailable" unless writer.get_first_value("PRAGMA journal_mode=WAL") == "wal"
      writer.execute("CREATE TABLE cells(id INTEGER PRIMARY KEY,v INTEGER NOT NULL)")
      @initial.each_with_index { |v,i| writer.execute("INSERT INTO cells VALUES(?,?)",[i,v]) }
      writer.execute_batch("CREATE TABLE revision(n INTEGER); INSERT INTO revision VALUES(0)") if @guards
      writer
    rescue StandardError
      writer&.close
      raise
    end

    def replay(path,transactions)
      return replay_series(path,transactions) if @series
      writer = open_cells(path)
      reader = SQLite3::Database.new(path)
      reader.extended_result_codes = true
      reader.execute("BEGIN")
      before = rows(reader)
      paths = [[],[]]
      crashes = []
      crash_probe(path,transactions.first,crashes)
      first = nil
      writer.transaction(:immediate) { first = attempt(writer,transactions.first,paths.first) }
      stale = rows(reader)
      raise "snapshot changed" unless before == @initial && before == stale
      prior = nil
      begin
        attempt(reader,transactions.last) { |allowed| prior = allowed }
        raise "stale write not rejected"
      rescue SQLite3::BusyException => e
        code = e.code
        raise unless code == 517
        reader.execute("ROLLBACK")
      end
      crash_probe(path,transactions.last,crashes)
      reader.execute("BEGIN")
      fresh = rows(reader)
      retried = attempt(reader,transactions.last,paths.last)
      raise "uncommitted rows visible" unless rows(writer) == fresh
      reader.execute("COMMIT")
      result = {"code"=>code,"stale"=>stale,"fresh"=>fresh,"final"=>rows(writer)}
      if @guards
        raise "unexpected revision" unless writer.get_first_value("SELECT n FROM revision") == 2
        result["decisions"] = [first,prior,retried]
        result["branches"] = paths if @branching
        result["crashes"] = crashes if @cuts
      end
      result
    ensure
      reader&.close
      writer&.close
    end
  end
end
