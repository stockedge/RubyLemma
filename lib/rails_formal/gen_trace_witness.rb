# frozen_string_literal: true

module RailsFormal
  module GenTraceWitness
    MODEL = File.read(File.join(__dir__,"trace_witness.lean"),encoding:"UTF-8").freeze

    TX_OPS = {"begin"=>"startTx","rollback"=>"rollback","commit"=>"commit",
      "savepoint"=>"savepoint","rollback_to"=>"rollbackTo","release"=>"release"}.freeze

    def trace_lean(result,transactions:false)
      trace = result.fetch("trace")
      cycle = result.fetch("wait_cycle",[])
      return if trace.size > 256 || @threads.size > 32 || @threads.sum(&:size) > 1024
      kinds = transactions ? %w[mutex transaction join] : %w[mutex join]
      return if cycle.size > 32 || cycle.any? { |e| !kinds.include?(e["kind"]) }
      db = @initial.fetch("db")
      db_slots = db.keys.each_with_index.to_h
      return if transactions && (db.size > 256 || !db.keys.all?(String))
      memory = @initial.fetch("memory")
      return if memory.size > 256 || !memory.keys.all?(String)
      return unless memory.keys.sort == result.fetch("state").fetch("memory").keys.sort
      slots = memory.keys.each_with_index.to_h
      locks = {}
      number = lambda do |n|
        return unless Integer === n && n.bit_length <= 4096
        "(#{n})"
      end
      command = lambda do |cmd|
        return unless Array === cmd
        op,key,n = cmd
        if transactions
          return ".#{TX_OPS[op]}" if TX_OPS.key?(op) && cmd.one?
          return ".dbAdd #{db_slots.fetch(key)} #{number.call(n) || (return)}" if op == "db_add" && cmd.size == 3
        end
        if %w[read inc write].include?(op)
          return unless cmd.size == 2 || (cmd.size == 3 && Integer === n && n.between?(1,255))
          operand = op == "inc" ? number.call(key) : slots.fetch(key)
          return unless operand
          next ".#{op} #{operand} #{n || 0}"
        end
        if %w[save_handle copy_handle save_poll branch_saved].include?(op)
          return unless cmd.size == 3 && Integer === key && Integer === n
          if op == "copy_handle"
            return unless key.between?(0,255) && n.between?(0,255)
            next ".copyHandle #{key} #{n}"
          end
          if op == "save_poll" || op == "save_handle"
            return unless key.between?(0,@threads.size-1) && n.between?(0,255)
            next ".#{op == 'save_handle' ? 'saveHandle' : 'savePoll'} #{key} #{n}"
          end
          return unless key.between?(0,255) && n.between?(1,1024)
          next ".branchSaved #{key} #{n}"
        end
        if op == "guarded_join"
          return unless cmd.size == 4 && Integer === key && key.between?(0,@threads.size-1) &&
            [true,false].include?(n) && Hash === cmd[3]
          routes = cmd[3].sort.map do |name,offset|
            return unless GenThreadFault::CLASSES.key?(name) && Integer === offset && offset.between?(1,1024)
            "(#{name.dump},#{offset})"
          end
          next ".guardedJoin #{key} #{n} [#{routes.join(',')}]"
        end
        if op == "branch_memory"
          return unless cmd.size == 5 && String === key && slots.key?(key) &&
            %w[== != < <= > >=].include?(n) && Integer === cmd[4] && cmd[4].positive?
          cmp = %w[== != < <= > >=].index(n)
          rhs = number.call(cmd[3])
          return unless rhs
          next ".branchMemory #{slots.fetch(key)} #{cmp} #{rhs} #{cmd[4]}"
        end
        if op == "join_branch"
          return unless cmd.size == 3 && Integer === key && key.between?(0,@threads.size-1) &&
            Integer === n && n.between?(1,1024)
          next ".branchExit #{key} #{n}"
        end
        return unless cmd.size == (op == "add" ? 3 : 2)
        case op
        when "raise"
          return unless GenThreadFault::CLASSES.key?(key)
          ".fault #{key.dump}"
        when "join_saved"
          return unless Integer === key && key.between?(0,255)
          ".joinSaved #{key}"
        when "skip"
          return unless Integer === key && key.between?(0,1024)
          ".skip #{key}"
        when "join","join_poll"
          return unless Integer === key && key.between?(0,@threads.size-1)
          ".#{op == 'join' ? 'awaitExit' : 'pollExit'} #{key}"
        when "lock","unlock" then ".#{op} #{locks[key] ||= locks.size}"
        when "add" then ".add #{slots.fetch(key)} #{number.call(n) || (return)}"
        else return
        end
      end
      programs = @threads.map { |p| "[" + p.map { |cmd| command.call(cmd) || (return) }.join(",") + "]" }
      events = trace.map do |event|
        return unless Array === event && event.size == 2
        i,cmd = event
        return unless Integer === i && i.between?(0,@threads.size-1)
        "(#{i},#{command.call(cmd) || (return)})"
      end
      values = memory.values.map { |v| number.call(v) || (return) }
      final = memory.keys.map { |k| number.call(result["state"]["memory"].fetch(k)) || (return) }
      case result.fetch("reason")
      when "deadlock"
        return unless cycle.map { |e| e["waiter"] }.uniq.size == cycle.size
        edges = cycle.map do |edge|
          a,b = edge.values_at("waiter","owner")
          return unless [a,b].all? { |i| Integer === i && i.between?(0,@threads.size-1) }
          resource = if edge["kind"] == "join"
            return unless edge["key"] == b
            locks.size + 1 + b
          elsif edge["kind"] == "transaction"
            return unless edge["key"].nil?
            locks.size
          else
            locks.fetch(edge.fetch("key"))
          end
          "(#{a},#{b},#{resource})"
        end
        claim = "cycle s [#{edges.join(',')}]"
      when "committed_invariant"
        return unless transactions && cycle.empty? && !@invariants.empty?
        claim = @invariants.map do |keys,total|
          terms = keys.map { |key| "(s.db[#{db_slots.fetch(key)}]?).getD 0" }
          "((#{terms.join(' + ')}) != #{number.call(total) || (return)})"
        end.join(" || ")
      when "worker_exception"
        return unless cycle.empty? && GenThreadFault.supported?(@threads,transactions:transactions)
        return if transactions && result["state"].fetch(:tx) { result["state"].fetch("tx") }
        failures = result["state"].fetch(:failures) { result["state"].fetch("failures") }
        return unless Array === failures && failures.size == @threads.size && failures.any?
        tags = failures.map do |name|
          next "none" if name.nil?
          return unless GenThreadFault::CLASSES.key?(name)
          "some #{name.dump}"
        end
        claim = "s.todo.all List.isEmpty && s.locks.all Option.isNone && s.stale.isNone && s.failures == [#{tags.join(',')}]"
        claim += " && s.saves.isEmpty" if transactions
      when "final_state"
        return unless cycle.empty? && !transactions && @jobs.empty? && @final.keys == ["memory"]
        mismatches = @final.fetch("memory").map do |key,expected|
          "(s.cells[#{slots.fetch(key)}]?.map Prod.fst != some #{number.call(expected) || (return)})"
        end
        return if mismatches.empty?
        claim = "s.todo.all List.isEmpty && s.locks.all Option.isNone && s.stale.isNone && (#{mismatches.join(' || ')})"
      when "stale_write"
        return unless cycle.empty?
        key = result["state"][:stale] || result["state"]["stale"]
        claim = "s.stale == some #{slots.fetch(key)}"
      else return
      end
      start = "initial [#{programs.join(',')}] #{locks.size} [#{values.join(',')}]"
      if transactions
        vector = lambda do |h|
          return unless h.keys.sort == db.keys.sort
          vals = db.keys.map { |k| number.call(h.fetch(k)) || (return) }
          "[#{vals.join(',')}]"
        end
        state = result.fetch("state")
        tx = state.fetch(:tx) { state.fetch("tx") }
        owner = "none"
        pending = "[]"
        if tx
          return unless Integer === tx[0] && tx[0].between?(0,@threads.size-1)
          owner = "some #{tx[0]}"
          pending = vector.call(tx[1]) || (return)
        end
        start = "{ (#{start}) with db := #{vector.call(db) || (return)} }"
        claim = "(#{claim}) && s.db == #{vector.call(state.fetch('db')) || (return)} && s.owner == #{owner} && s.pending == #{pending}"
      end
      proof = MODEL + <<~LEAN

        open TraceWitness
        def start := #{start}
        theorem reachableWitness :
            (run start [#{events.join(',')}]).map (fun s =>
              (s.cells.map Prod.fst == [#{final.join(',')}]) && (#{claim})) = some true := by decide
      LEAN
      proof if proof.bytesize <= 131072
    rescue KeyError,TypeError,ArgumentError
      nil
    end
  end
end
