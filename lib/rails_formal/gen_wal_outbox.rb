# frozen_string_literal: true
require "json"
require "open3"
require "rbconfig"

module RailsFormal
  module GenWalOutbox
    CONSUMER = <<~'RUBY'
      source,target,latest = JSON.parse(STDIN.read)
      message = RailsFormal::GenWalOutbox.pending(source,latest)
      outcome = RailsFormal::GenWalOutbox.consume(target,*message)
      exit! (outcome == :new ? 77 : 78)
    RUBY

    def self.pending(source,latest,rank=0)
      row = nil
      SQLite3::Database.open(source,readonly:true) do |db|
        row = db.get_first_row(<<~SQL,[rank])
          SELECT id,body FROM outbox WHERE ack=0 ORDER BY rowid #{latest ? "DESC" : "ASC"}
          LIMIT 1 OFFSET COALESCE(? % (SELECT count(*) FROM outbox WHERE ack=0),0)
        SQL
      end
      row
    end

    def self.consume(target,key,body)
      result = nil
      SQLite3::Database.open(target) do |db|
        db.transaction(:immediate) do
          prior = db.get_first_value("SELECT body FROM inbox WHERE id=?",[key])
          if prior
            result = prior == body ? :duplicate : :conflict
          else
            msg = JSON.parse(body)
            rev = msg.fetch("revision")
            raise "invalid revision" unless Integer === rev && rev.positive?
            db.execute("INSERT INTO inbox VALUES(?,?,?)",[key,body,rev])
            if msg.key?("delta")
              validate_delta(msg,JSON.parse(db.get_first_value("SELECT data FROM projection")).size)
              drain(db)
            else
              db.execute("UPDATE projection SET data=?, revision=? WHERE revision < ?",
                         [JSON.generate(msg.fetch("rows")),rev,rev])
              db.execute("UPDATE projection SET effects=effects+1") if msg.fetch("allowed")
            end
            result = :new
          end
        end
      end
      result
    end

    def self.validate_delta(msg,size)
      patch = msg.fetch("delta")
      raise ArgumentError unless [true,false].include?(msg["allowed"]) && !msg.key?("rows")
      raise ArgumentError unless Array === patch && patch.size <= size && (msg["allowed"] || patch.empty?)
      used = {}
      patch.each do |pair|
        raise ArgumentError unless Array === pair && pair.size == 2
        k,d = pair
        raise ArgumentError unless Integer === k && k.between?(0,size-1) && !used[k]
        raise ArgumentError unless Integer === d && d.abs.between?(1,2**64-1)
        used[k] = true
      end
    end

    def self.drain(db)
      data,rev,effects = db.get_first_row("SELECT data,revision,effects FROM projection")
      values = JSON.parse(data)
      while (body = db.get_first_value("SELECT body FROM inbox WHERE revision=?",[rev+1]))
        msg = JSON.parse(body)
        msg.fetch("delta").each do |k,d|
          values[k] += d
          raise RangeError unless values[k].between?(-2**63,2**63-1)
        end
        effects += 1 if msg.fetch("allowed")
        rev += 1
      end
      db.execute("UPDATE projection SET data=?, revision=?, effects=?",[JSON.generate(values),rev,effects])
    end

    private

    def create_receiver(target)
      SQLite3::Database.open(target) do |db|
        db.execute("CREATE TABLE inbox(id TEXT PRIMARY KEY, body TEXT NOT NULL,revision INTEGER UNIQUE NOT NULL)")
        db.execute("CREATE TABLE projection(data TEXT, effects INTEGER NOT NULL,revision INTEGER NOT NULL)")
        db.execute("INSERT INTO projection VALUES(?,0,0)",[JSON.generate(@initial)])
      end
    end

    def retry_probe(source,target)
      create_receiver(target)
      @attempts.map do |rank,outcome|
        message = GenWalOutbox.pending(source,true,rank)
        selected = JSON.parse(message.last).fetch("revision") if message
        SQLite3::Database.open(source) do |sender|
          if message && outcome != "drop"
            key,body = message
            result = GenWalOutbox.consume(target,key,body)
            raise "conflicting delivery" unless [:new,:duplicate].include?(result)
            if outcome == "ok"
              sender.execute("UPDATE outbox SET ack=1 WHERE id=? AND body=? AND ack=0",[key,body])
              raise "ack failed" unless sender.changes == 1
            end
          end
          pending = sender.get_first_value("SELECT count(*) FROM outbox WHERE ack=0")
          SQLite3::Database.open(target,readonly:true) do |db|
            data,effects,revision = db.get_first_row("SELECT data,effects,revision FROM projection")
            {"rank"=>rank,"selected_revision"=>selected,
             "outcome"=>outcome,"pending"=>pending,"rows"=>JSON.parse(data),"effects"=>effects,
             "revision"=>revision,"received"=>db.get_first_value("SELECT count(*) FROM inbox")}
          end
        end
      end
    end

    def retry_lean(result)
      code = +""
      ordered_runs(result).each_with_index do |order,i|
        trace = order.fetch("attempts")
        raise ArgumentError unless trace.size == @attempts.size
        prior = "(#{@tx.size.downto(1).to_a.inspect}, [])"
        @attempts.each_with_index do |(rank,outcome),t|
          event = trace.fetch(t)
          raise ArgumentError unless event.fetch("outcome") == outcome && event.fetch("rank").eql?(rank)
          selected = event.fetch("selected_revision")
          raise ArgumentError unless selected.nil? || integer(selected).positive?
          selection = selected.nil? ? "none" : "(some #{selected})"
          values = event.fetch("rows").map { |v| integer(v) }
          counts = %w[revision effects received pending].map do |field|
            n = integer(event.fetch(field))
            raise ArgumentError if n.negative?
            n
          end
          id = "#{i}_#{t}"
          code << <<~LEAN
            theorem selected#{id} : (prioritize ((#{prior} : Transit).1) #{rank}).head? = #{selection} := by decide +kernel
            def transit#{id} : Transit := tickAt #{prior} (#{rank}, .#{outcome})
            def applied#{id} := replayDelta initial transit#{id}.2 changesLate#{i}
            theorem attempt#{id} :
                (rowView applied#{id}.1, applied#{id}.2.1, applied#{id}.2.2,
                 transit#{id}.2.eraseDups.length, transit#{id}.1.length) =
                (#{values.inspect}, #{counts.join(", ")}) := by decide +kernel
          LEAN
          prior = "transit#{id}"
        end
      end
      code
    end

    def delivery_probe(source,target,order,latest:false)
      create_receiver(target)
      order.map do |index|
        _,_,status = Open3.capture3(RbConfig.ruby,"-rsqlite3","-r#{File.expand_path('gen_wal_outbox',__dir__)}",
          "-e",CONSUMER,stdin_data:JSON.generate([source,target,latest]))
        raise "receiver did not commit" unless status.exitstatus == 77
        key,body = GenWalOutbox.pending(source,latest)
        raise "unexpected outbox order" unless key == @requests.fetch(index)
        row = {"transaction"=>index,"source_revision"=>JSON.parse(body).fetch("revision")}
        row["delta"] = JSON.parse(body).fetch("delta") if @outbox == "delta"
        SQLite3::Database.open(source) do |sender|
          count = "SELECT count(*) FROM outbox WHERE ack=0"
          row["pending_before_retry"] = sender.get_first_value(count)
          raise "missing inbox record" unless GenWalOutbox.consume(target,key,body) == :duplicate
          raise "payload conflict accepted" unless GenWalOutbox.consume(target,key,"{}") == :conflict
          sender.execute("UPDATE outbox SET ack=1 WHERE id=? AND body=? AND ack=0",[key,body])
          raise "ack failed" unless sender.changes == 1
          sender.execute("UPDATE outbox SET ack=1 WHERE id=? AND body=? AND ack=0",[key,body])
          raise "duplicate ack changed a row" unless sender.changes.zero?
          row["pending_after_retry"] = sender.get_first_value(count)
        end
        SQLite3::Database.open(target,readonly:true) do |db|
          data,row["effects"],row["revision"] = db.get_first_row("SELECT data,effects,revision FROM projection")
          row["rows"] = JSON.parse(data)
          row["received"] = db.get_first_value("SELECT count(*) FROM inbox")
        end
        row
      end
    end

    def delta_log(events,i,name)
      code = +""
      entries = @orders[i].each_with_index.map do |id,pos|
        event = events.find { |e| e["transaction"] == id }
        patch = event.fetch("delta")
        GenWalOutbox.validate_delta({"delta"=>patch,"allowed"=>true},@initial.size)
        pairs = patch.map { |k,d| "(#{k}, #{d})" }.join(", ")
        base = commit_state(i,pos)
        reply = "(request#{id} #{base}).2"
        var = "patch#{name}_#{pos}"
        code << <<~LEAN
          def #{var} : Tx := [#{pairs}]
          theorem #{var}Rows : rowView (execute #{base} #{var}) = #{reply}.1 := by decide +kernel
        LEAN
        "(#{pos+1}, #{var}, #{reply}.2.1)"
      end
      code << "def changes#{name} : List Change := [#{entries.join(', ')}]\n"
    end

    def delivery_lean(result)
      code = +"def receiverStart : Receiver := Receiver.mk (rowView initial) 0 0 (fun _ => none)\n"
      code << "def pendingStart : Pending := fun k => decide (k < #{@tx.size})\n"
      code << "def pendingCount (p : Pending) : Nat := ((List.range #{@tx.size}).filter p).length\n"
      ordered_runs(result).each_with_index do |run,i|
        {"delivery"=>"","reordered"=>"Late"}.each do |scenario,prefix|
          prior = "receiverStart"
          count = "pendingStart"
          events = run.fetch(scenario)
          raise ArgumentError unless events.size == @tx.size
          seen = []
          code << delta_log(events,i,"#{prefix}#{i}") if @outbox == "delta"
          view = "(0, rowView initial)"
          ids = scenario == "delivery" ? @orders[i] : @orders[i].reverse
          ids.each_with_index do |id,t|
            event = events.fetch(t)
            raise ArgumentError unless event["transaction"] == id
            observed = event.fetch("rows").map { |v| integer(v) }
            nums = %w[effects received pending_before_retry pending_after_retry].map do |field|
              v = integer(event.fetch(field))
              raise ArgumentError if v.negative?
              v
            end
            revision = @orders[i].index(id) + 1
            raise ArgumentError unless event["source_revision"] == revision
            current = integer(event.fetch("revision"))
            raise ArgumentError if current.negative?
            base = commit_state(i,revision-1)
            suffix = "#{prefix}#{i}_#{t}"
            if @outbox == "delta"
              seen.concat([revision,revision])
              model = "replayDelta initial #{seen.inspect} changes#{prefix}#{i}"
              fields = "rowView view#{suffix}.1, view#{suffix}.2.1, view#{suffix}.2.2"
            else
              model = "advance (advance #{view} (#{revision}, msg#{suffix}.1)) (#{revision}, msg#{suffix}.1)"
              fields = "view#{suffix}.2, view#{suffix}.1, recv#{suffix}.effects"
            end
            code << <<~LEAN
              def msg#{suffix} := (request#{id} #{base}).2
              def recv#{suffix} := redeliver #{id} msg#{suffix} #{prior} 2
              def pending#{suffix}Ack := acknowledge #{id} msg#{suffix} recv#{suffix} #{count}
              def again#{suffix} := acknowledge #{id} msg#{suffix} recv#{suffix} pending#{suffix}Ack
              def view#{suffix} := #{model}
              theorem delivery#{suffix} :
                  (#{fields}, recv#{suffix}.received, pendingCount #{count}, pendingCount again#{suffix}) =
                  (#{observed.inspect}, #{current}, #{nums.join(", ")}) := by decide +kernel
            LEAN
            view = "view#{suffix}"
            prior = "recv#{suffix}"
            count = "again#{suffix}"
          end
        end
      end
      code
    end
  end
end
