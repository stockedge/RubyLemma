# frozen_string_literal: true
require "open3"
require "json"
require "rbconfig"

module RailsFormal
  module GenWalCrash
    # Exit without closing the connection or running Ruby cleanup handlers.
    CHILD = <<~'RUBY'
      spec,path,index = JSON.parse(STDIN.read)
      run = RailsFormal::GenWal.new(spec)
      run.send(:interrupt_at_write,path,index) do |evidence|
        STDOUT.write(JSON.generate(evidence))
        STDOUT.flush
        exit! 73
      end
      exit 74
    RUBY

    private

    def configure_crashes(spec)
      @cuts = spec.fetch("crash_after")
      raise ArgumentError unless Array === @cuts && @cuts.size == @tx.size && @cuts.any? &&
        @cuts.all? { |n| n.nil? || (Integer === n && n.between?(1,64)) }
      @crash_spec = JSON.generate(spec)
      @branching = true
    end

    def interrupt_at_write(path,index)
      db = SQLite3::Database.new(path)
      db.execute("BEGIN IMMEDIATE")
      before = rows(db)
      count = 0
      @after_write = lambda do
        count += 1
        if count == @cuts.fetch(index)
          yield({"before"=>before,"pending"=>rows(db),"writes"=>count,"transaction"=>index})
        end
      end
      attempt(db,index)
    ensure
      db&.close
    end

    def crash_probe(path,index,events)
      return unless @cuts && @cuts[index]
      input = "[#{@crash_spec},#{JSON.generate(path)},#{index}]"
      library = File.expand_path("gen_wal",__dir__)
      out,_,status = Open3.capture3(RbConfig.ruby,"-rsqlite3","-r#{library}","-e",CHILD,stdin_data:input)
      raise "crash point not reached" if status.exitstatus == 74
      raise "crash worker failed" unless status.exitstatus == 73
      evidence = JSON.parse(out)
      SQLite3::Database.open(path,readonly:true) do |db|
        evidence["recovered"] = rows(db)
        raise "uncommitted data survived" unless evidence["before"] == evidence["recovered"]
      end
      events << evidence
    end

    def crash_lean(result)
      code = +""
      ordered_runs(result).each_with_index do |order,i|
        events = order.fetch("crashes").dup
        @orders[i].each_with_index do |index,t|
          n = @cuts[index]
          next unless n
          event = events.shift
          raise ArgumentError unless event && event["transaction"] == index && event["writes"] == n
          base = commit_state(i,t)
          rows = %w[before pending recovered].map { |key| event.fetch(key).map { |v| integer(v) } }
          code << <<~LEAN
            theorem reached#{i}_#{t} : guard#{index} #{base} = true /\\
                #{n} <= (writes plan#{index} #{base}).length := by decide +kernel
            def pending#{i}_#{t} := execute #{base} ((writes plan#{index} #{base}).take #{n})
            theorem recovery#{i}_#{t} :
                [#{base}, pending#{i}_#{t}, publish false #{base} pending#{i}_#{t}].map
                  (fun s => (List.range #{@keys.size}).map s) = #{rows.inspect} := by decide +kernel
            theorem replay#{i}_#{t} :
                let s := publish false #{base} pending#{i}_#{t}
                publish true s (execute s (writes plan#{index} s)) = (runPlan plan#{index} #{base}).1 := by
              exact crash_retry plan#{index} #{base} #{n}
          LEAN
        end
        raise ArgumentError unless events.empty?
      end
      code
    end
  end
end
