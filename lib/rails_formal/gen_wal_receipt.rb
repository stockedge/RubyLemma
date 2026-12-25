# frozen_string_literal: true
require "json"
require "open3"
require "rbconfig"

module RailsFormal
  module GenWalReceipt
    LOST_ACK = <<~'RUBY'
      spec,path,index = JSON.parse(STDIN.read)
      run = RailsFormal::GenWal.new(spec)
      db = SQLite3::Database.new(path)
      kind, = run.send(:deliver,db,index)
      exit! (kind == :new ? 75 : 76)
    RUBY

    private

    def configure_receipts(spec)
      @requests = spec.fetch("lost_ack")
      raise ArgumentError unless Array === @requests && @requests.size == @tx.size && @requests.uniq == @requests &&
        @requests.all? { |k| String === k && k.bytesize.between?(1,128) && !k.include?("\0") }
      @payloads = @tx.each_index.map { |i| JSON.generate([@keys,spec.dig("guards",i),spec["threads"][i]]) }
      @receipt_spec = JSON.generate(spec)
      @branching = true
    end

    def deliver(db,index,payload=@payloads.fetch(index))
      key = @requests.fetch(index)
      result = nil
      db.transaction(:immediate) do
        found = db.get_first_row("SELECT payload, reply FROM receipts WHERE id=?",[key])
        if found
          result = found.first == payload ? [:duplicate,JSON.parse(found.last)] : [:conflict,nil]
        else
          path = []
          before = rows(db) if @outbox == "delta"
          allowed = attempt(db,index,path)
          reply = {"rows"=>rows(db),"allowed"=>allowed,"path"=>path}
          db.execute("INSERT INTO receipts VALUES(?,?,?)",[key,payload,JSON.generate(reply)])
          if @outbox
            revision = db.get_first_value("SELECT n FROM revision")
            message = reply.merge("revision"=>revision)
            if before
              changes = reply.fetch("rows").each_with_index.filter_map do |v,k|
                [k,v-before[k]] if v != before[k]
              end
              message = {"revision"=>revision,"delta"=>changes,"allowed"=>allowed}
            end
            db.execute("INSERT INTO outbox VALUES(?,?,0)",[key,JSON.generate(message)])
          end
          result = [:new,reply]
        end
      end
      result
    end

    def replay_receipts(path,order)
      setup = open_cells(path)
      setup.execute("CREATE TABLE receipts(id TEXT PRIMARY KEY,payload TEXT NOT NULL,reply TEXT NOT NULL)")
      setup.execute("CREATE TABLE outbox(id TEXT PRIMARY KEY,body TEXT NOT NULL,ack INTEGER NOT NULL)") if @outbox
      setup.close
      (order + [order.first]).each_with_index.map do |index,t|
        if t < @tx.size
          input = "[#{@receipt_spec},#{JSON.generate(path)},#{index}]"
          _,_,status = Open3.capture3(RbConfig.ruby,"-rsqlite3","-r#{File.expand_path('gen_wal',__dir__)}",
                                      "-e",LOST_ACK,stdin_data:input)
          raise "commit worker failed" unless status.exitstatus == 75
        end
        record = nil
        SQLite3::Database.open(path) do |db|
          kind,reply = deliver(db,index)
          raise "missing receipt" unless kind == :duplicate
          raise "reused key accepted" unless deliver(db,index,JSON.generate(["changed",index])).first == :conflict
          record = {"transaction"=>index,"rows"=>rows(db),"reply"=>reply,
                    "revision"=>db.get_first_value("SELECT n FROM revision")}
        end
        record
      end
    end

    def receipt_lean(result)
      code = +"def rowView (s : State) := (List.range #{@keys.size}).map s\n"
      code << "def emptyLog : Journal := { rows := initial, revision := 0, receipts := fun _ => none }\n"
      @tx.each_index do |i|
        code << "def request#{i} (s : State) : Prod State Reply := ((act#{i} s).1, rowView (act#{i} s).1, guard#{i} s, (act#{i} s).2)\n"
      end
      ordered_runs(result).each_with_index do |run,i|
        log = "emptyLog"
        events = run.fetch("receipts")
        raise ArgumentError unless events.size == @tx.size + 1
        (@orders[i]+[@orders[i].first]).each_with_index do |id,t|
          e = events.fetch(t)
          reply = e.fetch("reply")
          flag = reply.fetch("allowed")
          path = reply.fetch("path")
          raise ArgumentError unless id == e.fetch("transaction") && Array === path &&
            (path + [flag]).all? { |v| [true,false].include?(v) }
          vals = e.fetch("rows").map { |v| integer(v) }
          prior = reply.fetch("rows").map { |v| integer(v) }
          revision = integer(e.fetch("revision"))
          suffix = "#{i}_#{t}"
          if t < @tx.size
            code << "def committed#{suffix} := (arrive #{id} #{id} request#{id} #{log}).1\n"
            log = "committed#{suffix}"
          end
          code << <<~LEAN
            def resent#{suffix} := arrive #{id} #{id} request#{id} #{log}
            theorem receipt#{suffix} :
                (rowView resent#{suffix}.1.rows, resent#{suffix}.1.revision, resent#{suffix}.2) =
                (#{vals.inspect}, #{revision}, some (#{prior.inspect}, #{flag}, #{path.inspect})) := by decide +kernel
          LEAN
          log = "resent#{suffix}.1"
        end
      end
      code
    end
  end
end
