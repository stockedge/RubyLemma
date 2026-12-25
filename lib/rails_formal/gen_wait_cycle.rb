# frozen_string_literal: true
require_relative "gen_sqlite_witness"
module RailsFormal
  module GenWaitCycle
    def wait_cycle(s)
      waits = {}
      @threads.each_with_index do |program,i|
        op,key = program[s[:pc][i]]
        if op == "lock"
          owner = s[:locks][key]
          kind = "mutex"
        elsif %w[begin db_add enqueue].include?(op) && s[:tx]
          owner = s[:tx][0]
          next if owner == i && op != "begin"
          kind = "transaction"
          key = nil
        else
          next
        end
        waits[i] = {"waiter"=>i,"owner"=>owner,"kind"=>kind,"key"=>key} if owner
      end
      done = {}
      waits.each_key do |start|
        path,positions = [],{}
        node = start
        while waits[node] && !done[node]
          return path.drop(positions[node]) if positions.key?(node)
          positions[node] = path.size
          path << waits[node]
          node = waits[node]["owner"]
        end
        done.merge!(positions)
      end
      nil
    end

    # A strict order of first advances would put every owner before its waiter.
    def cycle_lean(cycle)
      facts = cycle.map { |e| "(h#{e["waiter"]} : time #{e["owner"]} < time #{e["waiter"]})" }
      proof = cycle.map { |e| "h#{e["waiter"]}" }.reduce { |p,h| "(Nat.lt_trans #{h} #{p})" }
      "import Std\ntheorem noFirstAdvance (time : Nat -> Nat) #{facts.join(" ")} : False :=\n  Nat.lt_irrefl _ #{proof}\n"
    end

    # Reconstruct the pending commands from the programs, not the reported PCs.
    def trace_prefix?(trace,cycle,reason,waiting)
      pc = Array.new(@threads.size,0)
      trace.each do |event|
        return false unless Array === event && event.size == 2
        i,cmd = event
        return false unless Integer === i && i.between?(0,@threads.size-1) && @threads[i][pc[i]] == cmd
        pc[i] += 1
      end
      return cycle.empty? if %w[stale_write committed_invariant].include?(reason)
      return false unless reason == "deadlock" && cycle.size >= 2
      return false unless cycle.map { |e| e["waiter"] }.uniq.size == cycle.size
      cycle.each_with_index.all? do |edge,j|
        i = edge["waiter"]
        next false unless Integer === i && i.between?(0,@threads.size-1)
        next false unless edge["owner"] == cycle[(j+1)%cycle.size]["waiter"]
        cmd = @threads[i][pc[i]]
        waiting[i] = cmd
        if edge["kind"] == "transaction"
          edge["key"].nil? && cmd && %w[begin db_add].include?(cmd.first)
        else
          cmd == ["lock",edge["key"]]
        end
      end
    end

    # Drive one real Ruby thread per participant, one instruction at a time.
    # Only try_lock is used. The test never deliberately blocks on a mutex.
    def sqlite_replay(result)
      return {"status"=>"unknown"} if @threads.size > 32
      require "sqlite3"
      Dir.mktmpdir do |dir|
        sql = GenSqliteWitness.new(File.join(dir,"witness.db"),@initial.fetch("db"),@threads.size)
        begin
          replay(result,sql:sql)
        ensure
          sql.close
        end
      end
    rescue LoadError
      {"status"=>"blocked","reason"=>"sqlite3"}
    rescue StandardError
      {"status"=>"unknown"}
    end

    def replay(result,sql:nil)
      unknown = {"status"=>"unknown"}
      trace = result.fetch("trace")
      cycle = result["wait_cycle"] || []
      allowed = %w[lock unlock read inc write add]
      allowed += GenTraceWitness::TX_OPS.keys + ["db_add"] if sql
      kinds = sql ? %w[mutex transaction] : %w[mutex]
      waiting = {}
      return unknown if trace.size > 2048 || @threads.size > 32 ||
        cycle.any? { |e| !kinds.include?(e["kind"]) || e["owner"] == e["waiter"] } ||
        trace.any? { |_,cmd| !allowed.include?(cmd.first) }
      return unknown unless trace_prefix?(trace,cycle,result["reason"],waiting)
      memory = @initial["memory"].dup
      locks = Hash.new { |h,k| h[k] = Mutex.new }
      history = []
      responses = Queue.new
      queues = @threads.map { Queue.new }
      workers = []
      queues.each_with_index do |queue,i|
        workers << Thread.new do
          value = source = offset = nil
          while (cmd = queue.pop)
            op,key,n = cmd
            answer = true
            case op
            when "lock" then answer = locks[key].try_lock
            when "unlock" then locks[key].unlock
            when "owns" then answer = locks[key].owned?
            when "blocked" then answer = !locks[key].try_lock
            when "read"
              value,source,offset = memory.fetch(key),key,history.length
            when "inc" then value += key
            when "write"
              answer = :stale if key == source && history.drop(offset).include?(key)
              memory[key] = value
              history << key
              source,offset = key,history.length
            when "add"
              memory[key] += n
              history << key
            else
              answer = sql && sql.execute(i,cmd)
            end
            responses << answer
          end
        rescue StandardError
          responses << false
        end
      end
      run = lambda do |i,cmd|
        queues.fetch(i) << cmd
        responses.pop(timeout: 2)
      end
      last = nil
      trace.each_with_index do |(i,cmd),index|
        return unknown unless (last = run.call(i,cmd))
        return unknown if last == :stale && index != trace.size-1
      end
      return unknown unless memory == result["state"]["memory"]
      evidence = sql ? sql.compare(result.fetch("state")) : {"scope"=>"controlled_ruby_threads"}
      return unknown unless evidence
      if result["reason"] == "committed_invariant"
        return unknown if !sql || last == :stale
        return unknown unless @invariants.any? { |keys,total| keys.sum { |k| evidence["db"].fetch(k) } != total }
      elsif result["reason"] == "stale_write"
        key = result["state"].fetch(:stale) { result["state"].fetch("stale") }
        return unknown unless last == :stale && trace.last.last == ["write",key]
      else
        return unknown if last == :stale || cycle.empty?
        cycle.each do |edge|
          if edge["kind"] == "transaction"
            return unknown unless run.call(edge["owner"],["writer"]) &&
              run.call(edge["waiter"],["busy",waiting.fetch(edge["waiter"])])
            next
          end
          return unknown unless run.call(edge["owner"],["owns",edge["key"]]) &&
            run.call(edge["waiter"],["blocked",edge["key"]])
        end
      end
      evidence.merge("status"=>"reproduced","memory"=>memory)
    rescue StandardError
      {"status"=>"unknown"}
    ensure
      queues&.each(&:close)
      workers&.each(&:join)
    end
  end
end
