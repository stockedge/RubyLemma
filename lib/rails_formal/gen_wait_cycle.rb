# frozen_string_literal: true
require_relative "gen_sqlite_witness"
module RailsFormal
  module GenWaitCycle
    def wait_edges(s)
      waits = {}
      @threads.each_with_index do |program,i|
        op,key = program[s[:pc][i]]
        op = "join" if op == "guarded_join" && !program[s[:pc][i]][2]
        if op == "join_saved"
          key = s.fetch(:polls).fetch(i*256+key)
          raise ArgumentError, "nil join receiver" if key.nil?
          op = "join"
        end
        if op == "lock"
          owner = s[:locks][key]
          kind = "mutex"
        elsif op == "join" && s[:pc][key] < @threads[key].size
          owner = key
          kind = "join"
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
      waits
    end

    # This search is independent of the first-failure safety check. Continue
    # scheduling runnable workers even when a different component is blocked.
    def wait_catalog(snapshots: nil, controls: nil)
      rows = []
      report = {"search"=>"unknown","cycles"=>rows,"omitted_transitions"=>0}
      if @threads.flatten(1).any? { |cmd| cmd.first == "raise" } &&
          !(@jobs.empty? ? GenThreadFault.supported?(@threads,transactions:true) : GenThreadFault.delivery_supported?(@threads))
        return report.merge("reason"=>"unsupported worker exception context")
      end
      states = [initial_state]
      seen = {states.first=>0}
      parents = {}
      found = {}
      states.each_with_index do |state,id|
        report["states"] = id+1
        snapshots << wait_edges(state).values if snapshots
        controls << [state[:pc],state[:locks],state[:tx]&.first,state.fetch(:polls,{}),state[:failures],state["memory"],state[:reg],parents[id]&.first,parents[id]&.last&.first] if controls
        groups = wait_components(state)
        groups.each do |group|
          cycle = group.fetch("cycle")
          if cycle.size < 2
            report["reason"] ||= "self_wait"
            next
          end
          signature = cycle.sort_by { |edge| edge.fetch("waiter") }
          next if found.key?(signature)
          found[signature] = true
          trace = []
          cursor = id
          while parents.key?(cursor)
            cursor,event = parents.fetch(cursor)
            trace << event
          end
          row = {"reason"=>"deadlock","wait_cycle"=>cycle,"trace"=>trace.reverse,"state"=>state}
          row["wait_components"] = groups if groups.size > 1
          row["wait_dependents"] = group["dependents"] unless group["dependents"].empty?
          yield row,rows.size if block_given?
          rows << row
        end
        @threads.each_index do |i|
          successors(state,i).each do |child,event|
            # Only catalog exploration follows CRuby's implicit mutex release.
            # The safety audit still diagnoses unclosed resources at exit.
            if child[:pc][i] == @threads[i].size
              child[:locks].delete_if { |_,owner| owner == i }
            end
            next if seen.key?(child)
            if states.size >= @limit
              report["omitted_transitions"] += 1
              report["reason"] ||= "state_limit"
              next
            end
            parents[states.size] = [id,event]
            seen[child] = states.size
            states << child
          end
        end
      end
      report["search"] = "exhausted" unless report["reason"]
      report
    rescue KeyError, ArgumentError => e
      report.merge("reason"=>e.message)
    end

    # Distances to a sink or a ring, computed independently of cycle discovery.
    def wait_ranks(edges)
      owners = edges.to_h { |e| e.values_at("waiter","owner") }
      ranks = Array.new(@threads.size)
      owners.each_key do |start|
        path = {}
        id = start
        while owners.key?(id) && !ranks[id] && !path.key?(id)
          path[id] = path.size
          id = owners.fetch(id)
        end
        ring_start = path[id]
        path.keys.reverse_each do |w|
          ranks[w] = ring_start && path[w] >= ring_start ? 0 : ranks[owners.fetch(w)].to_i + 1
        end
      end
      ranks.map(&:to_i)
    end

    def wait_coverage(snapshots,rows)
      resources = {}
      encode = lambda do |edges|
        terms = edges.map do |edge|
          w,o,kind,key = edge.values_at("waiter","owner","kind","key")
          resource = resources[[kind,key]] ||= resources.size
          "(#{w},#{o},#{resource})"
        end
        "[#{terms.join(',')}]"
      end
      catalog = rows.map { |row| encode.call(row.fetch("wait_cycle")) }
      indices = {}
      state_ids = snapshots.map { |edges| indices[edges] ||= indices.size }
      distinct = indices.keys
      cycle_sets = distinct.map do |edges|
        rows.each_index.select { |i| (rows[i].fetch("wait_cycle") - edges).empty? }
      end.uniq
      entries = distinct.map { |edges| "(#{encode.call(edges)},#{wait_ranks(edges).inspect})" }
      code = File.read(File.join(__dir__,"wait_coverage.lean"),encoding:"UTF-8") + <<~LEAN

        open WaitCoverage
        set_option maxRecDepth 4096
        set_option maxHeartbeats 4000000
        def catalog : List Graph := [#{catalog.join(",")}]
        def snapshots : List Snapshot := [#{entries.join(",")}]
        def graphIds : List Nat := #{state_ids.inspect}
        def activeCycleIds (g : Graph) : List Nat :=
          catalog.zipIdx.filterMap fun (xs,i) => if active g xs then some i else none
        def cycleSets : List (List Nat) := #{cycle_sets.inspect}
        theorem cycleSetsExact : cycleSets = (snapshots.map (fun g => activeCycleIds g.1)).eraseDups := by decide
        theorem stateCount : graphIds.length = #{snapshots.size} := by decide
        theorem validIds : graphIds.all (fun i => decide (i < snapshots.length)) = true := by decide
        theorem snapshotsUsed : snapshots.all (fun g => graphIds.any (fun id =>
            decide (snapshots[id]? = some g))) = true := by decide
        theorem checkedSnapshots : snapshots.all (covers catalog) = true := by decide
        theorem listedOccurs : catalog.all (fun xs => snapshots.any (fun s => active s.1 xs)) = true := by decide
        theorem catalogCoverage (s : Snapshot) (hs : s ∈ snapshots)
            (part : Graph) (nonempty : part ≠ []) (sub : ∀ e ∈ part, e ∈ s.1)
            (closed : ∀ e ∈ part, ∃ f ∈ part, f.1 = e.2.1) :
            ∃ xs ∈ catalog, active s.1 xs = true ∧ ∃ e ∈ part, e ∈ xs :=
          intersects catalog s (List.all_eq_true.mp checkedSnapshots s hs) part nonempty sub closed
        theorem stateCoverage (i : Nat) (hi : i ∈ graphIds) :
            ∃ s, snapshots[i]? = some s ∧ covers catalog s = true := by
          have bound : i < snapshots.length := of_decide_eq_true (List.all_eq_true.mp validIds i hi)
          exact ⟨snapshots[i], List.getElem?_eq_getElem bound,
            List.all_eq_true.mp checkedSnapshots _ (List.getElem_mem bound)⟩
      LEAN
      [code,{"states"=>snapshots.size,"active_cycle_sets"=>cycle_sets,"distinct_graphs"=>distinct.size,"resources"=>resources.keys}]
    end

    # Shared integers and registers are retained to evaluate branches. Reject operations needing unmodeled data.
    def wait_control(controls,resources)
      keys = resources.dup
      key = ->(kind,id=nil) { keys.index([kind,id]) || (keys << [kind,id]).size-1 }
      slots = {}
      classes = GenThreadFault::CLASSES.keys
      cells = @initial["memory"].keys
      initial_memory = @initial["memory"].values
      regs = {}
      programs = @threads.each_with_index.map do |thread,worker|
        slot = ->(id) { slots[worker*256+id] ||= slots.size }
        instructions = thread.map do |op,k,v,handlers,skip|
          case op
          when "raise" then ".fault #{classes.index(k)}"
          when "save_handle","save_poll" then ".save #{k} #{slot.call(v)} #{op == 'save_poll'}"
          when "copy_handle" then ".copy #{slot.call(k)} #{slot.call(v)}"
          when "branch_saved" then ".branchSaved #{slot.call(k)} #{v}"
          when "join_saved"
            targets = @threads.each_index.map { |j| key.call("join",j) }
            ".joinSaved #{slot.call(k)} #{targets.inspect}"
          when "lock" then ".acquire #{key.call('mutex',k)}"
          when "unlock" then ".release #{key.call('mutex',k)}"
          when "begin" then ".acquire #{key.call('transaction')}"
          when "commit","rollback" then ".release #{key.call('transaction')}"
          when "db_add","enqueue" then ".access #{key.call('transaction')}"
          when "join" then ".join #{k} #{key.call('join',k)}"
          when "guarded_join"
            jumps = handlers.map { |name,n| "(#{classes.index(name)},#{n})" }
            ".guarded #{k} #{key.call('join',k)} #{v} [#{jumps.join(',')}]"
          when "join_poll" then ".poll #{k} 0"
          when "join_branch" then ".poll #{k} #{v}"
          when "skip" then ".move #{k}"
          when "read", "write"
            r = regs[worker + (v || 0) * @threads.size] ||= regs.size
            ".#{op} #{cells.index(k)} #{r}"
          when "inc"
            r = regs[worker + (v || 0) * @threads.size] ||= regs.size
            ".inc #{r} (#{k})"
          when "add"
            ".add #{cells.index(k)} (#{v})"
          when "branch_memory"
            ".branchMemory #{cells.index(k)} #{%w[== != < <= > >=].index(v)} (#{handlers}) #{skip}"
          when "savepoint","rollback_to","release" then ".move 0"
          else return
          end
        end
        "[#{instructions.join(',')}]"
      end
      states = controls.map do |pc,locks,tx,polls,failures,memory,registers|
        owners = keys.map do |kind,k|
          id = kind == "transaction" ? tx : (locks[k] if kind == "mutex")
          id ? "some #{id}" : "none"
        end
        handles = slots.keys.map do |id|
          next "none" unless polls.key?(id)
          polls[id].nil? ? "some none" : "some (some #{polls[id]})"
        end
        errors = @threads.each_index.map { |i| failures && failures[i] ? "some #{classes.index(failures[i])}" : "none" }
        memory_state = cells.map { |k| memory[k] }.inspect
        register_state = "[" + regs.keys.map { |id| registers.key?(id) ? "some (#{registers.fetch(id)})" : "none" }.join(",") + "]"
        "(#{pc.inspect},[#{owners.join(',')}],[#{handles.join(',')}],[#{errors.join(',')}],#{memory_state},#{register_state})"
      end
      links = controls.drop(1).each_with_index.map do |row,i|
        parent,worker = row.values_at(7,8)
        return unless Integer === parent && parent.between?(0,i) && Integer === worker
        "(#{i-parent},#{worker})"
      end
      code = File.read(File.join(__dir__,"wait_control.lean"),encoding:"UTF-8") + <<~LEAN

        open WaitCoverage.Control
        def threads : Program := ⟨[#{programs.join(",")}],#{keys.each_index.select { |k| keys[k].first == "mutex" }.inspect},#{initial_memory.inspect},#{regs.size}⟩
        def controls : List State := [#{states.join(",")}]
        theorem initialPresent : initial threads (#{keys.size},#{slots.size}) ∈ controls := by decide
        def parentLinks : List (Nat × Nat) := [#{links.join(",")}]
        theorem treeChecked : replayTree threads [initial threads (#{keys.size},#{slots.size})]
            controls.tail parentLinks = true := by decide
        theorem allControlsReachable (s : State) (hs : s ∈ controls) :
            Reach threads (#{keys.size},#{slots.size}) s := by
          have root : controls = initial threads (#{keys.size},#{slots.size}) :: controls.tail := by rfl
          rw [root] at hs
          rcases List.mem_cons.mp hs with rfl | tail
          · exact .start
          · exact replayTree_sound (by simp; exact .start) treeChecked s tail
        theorem transitionsClosed : closed threads controls = true := by decide
        theorem sameCount : controls.length = graphIds.length := by decide
        theorem waitsChecked : (controls.zip graphIds).all (fun pair =>
            decide ((snapshots[pair.2]?).map Prod.fst = some (waits threads pair.1))) = true := by decide
        theorem snapshotReachable (g : Snapshot) (hg : g ∈ snapshots) :
            ∃ s, Reach threads (#{keys.size},#{slots.size}) s ∧ waits threads s = g.1 := by
          obtain ⟨id,hid,lookup⟩ := List.any_eq_true.mp (List.all_eq_true.mp snapshotsUsed g hg)
          obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hid
          have hc : i < controls.length := by rw [sameCount]; exact hi
          have hk : i < (controls.zip graphIds).length := by rw [List.length_zip]; omega
          have same := List.all_eq_true.mp waitsChecked _ (List.getElem_mem hk)
          simp only [List.getElem_zip, decide_eq_true_eq] at same
          rw [of_decide_eq_true lookup] at same
          exact ⟨controls[i], allControlsReachable _ (List.getElem_mem hc), (Option.some.inj same).symm⟩
        theorem listedCycleReachable (xs : Graph) (hx : xs ∈ catalog) :
            ∃ s, Reach threads (#{keys.size},#{slots.size}) s ∧ active (waits threads s) xs = true := by
          obtain ⟨g,hg,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp listedOccurs xs hx)
          obtain ⟨s,hs,eq⟩ := snapshotReachable g hg
          exact ⟨s,hs,by rw [eq]; exact hit⟩
        theorem reachableSnapshot (s : State) (h : Reach threads (#{keys.size},#{slots.size}) s) :
            ∃ g ∈ snapshots, g.1 = waits threads s := by
          have mem := reachable_mem initialPresent transitionsClosed h
          obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
          have hj : i < graphIds.length := sameCount ▸ hi
          have hk : i < (controls.zip graphIds).length := by rw [List.length_zip]; omega
          have hw := List.all_eq_true.mp waitsChecked _ (List.getElem_mem hk)
          simp only [List.getElem_zip, eq, decide_eq_true_eq] at hw
          obtain ⟨g,hg,same⟩ := Option.map_eq_some_iff.mp hw
          exact ⟨g,List.mem_of_getElem? hg,same⟩
        theorem cycleSetReachableIff (ids : List Nat) :
            ids ∈ cycleSets ↔ ∃ s, Reach threads (#{keys.size},#{slots.size}) s ∧
              activeCycleIds (waits threads s) = ids := by
          rw [cycleSetsExact, List.mem_eraseDups, List.mem_map]
          constructor
          · rintro ⟨g,hg,eq⟩
            obtain ⟨s,hs,same⟩ := snapshotReachable g hg
            exact ⟨s,hs,by rw [same]; exact eq⟩
          · rintro ⟨s,hs,eq⟩
            obtain ⟨g,hg,same⟩ := reachableSnapshot s hs
            exact ⟨g,hg,by rw [same]; exact eq⟩
        theorem reachableCoverage (s : State) (h : Reach threads (#{keys.size},#{slots.size}) s)
            (part : Graph) (nonempty : part ≠ []) (sub : ∀ e ∈ part, e ∈ waits threads s)
            (closure : ∀ e ∈ part, ∃ f ∈ part, f.1 = e.2.1) :
            ∃ xs ∈ catalog, active (waits threads s) xs = true ∧ ∃ e ∈ part, e ∈ xs := by
          obtain ⟨g,hg,same⟩ := reachableSnapshot s h
          rw [← same] at sub ⊢
          exact catalogCoverage g hg part nonempty sub closure
      LEAN
      branches = []
      @threads.each_with_index do |thread,worker|
        thread.each_with_index do |(op,cell,cmp,rhs,skip),pc|
          next unless op == "branch_memory"
          values = controls.filter_map { |row| row[5].fetch(cell) if row[0][worker] == pc }.uniq.sort
          edges = values.map { |v| [v,pc+1+(v.public_send(cmp,rhs) ? 0 : skip)] }
          branches << {"worker"=>worker,"pc"=>pc,"cell"=>cell,"value_next_pc"=>edges}
          name = "memoryBranch#{worker}_#{pc}"
          table = edges.map { |v,dest| "(#{v},#{dest})" }.join(",")
          code << <<~LEAN

            def #{name} : List (Int × Nat) := [#{table}]
            theorem #{name}Listed : #{name}.Nodup ∧
                #{name}.all (fun edge => controls.any (fun s =>
                  s.1[#{worker}]? == some #{pc} &&
                  memoryEdge threads s #{worker} #{cells.index(cell)} == some edge)) = true := by decide
            theorem #{name}Reachable (edge : Int × Nat) (listed : edge ∈ #{name}) :
                ∃ s, Reach threads (#{keys.size},#{slots.size}) s ∧ s.1[#{worker}]? = some #{pc} ∧
                  memoryEdge threads s #{worker} #{cells.index(cell)} = some edge := by
              obtain ⟨s,hs,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp #{name}Listed.2 edge listed)
              simp only [Bool.and_eq_true, beq_iff_eq] at hit
              exact ⟨s,allControlsReachable s hs,hit⟩
            theorem #{name}Checked : controls.all (fun s =>
                if s.1[#{worker}]? = some #{pc} then
                  decide (memoryEdge threads s #{worker} #{cells.index(cell)} ∈ #{name}.map some)
                else true) = true := by decide
            theorem #{name}Coverage (s : State) (h : Reach threads (#{keys.size},#{slots.size}) s)
                (atPC : s.1[#{worker}]? = some #{pc}) :
                memoryEdge threads s #{worker} #{cells.index(cell)} ∈ #{name}.map some := by
              have checked := List.all_eq_true.mp #{name}Checked s (reachable_mem initialPresent transitionsClosed h)
              simpa only [atPC, ite_true, decide_eq_true_eq] using checked
          LEAN
        end
      end
      [code,{"control_states"=>states.size,"memory_branches"=>branches,"resources"=>keys,"exception_classes"=>classes,
             "handle_slots"=>slots.keys.map { |id| id.divmod(256) }}]
    end

    def wait_cycle(s)
      wait_cycles(wait_edges(s)).first
    end

    def wait_cycles(waits)
      cycles = []
      done = {}
      waits.each_key do |start|
        path,positions = [],{}
        node = start
        while waits[node] && !done[node]
          if positions.key?(node)
            cycles << path.drop(positions.fetch(node))
            break
          end
          positions[node] = path.size
          path << waits[node]
          node = waits[node]["owner"]
        end
        done.merge!(positions)
      end
      cycles
    end

    def reverse_wait_edges(waits)
      incoming = Hash.new { |h,k| h[k] = [] }
      waits.each_value { |edge| incoming[edge.fetch("owner")] << edge }
      incoming
    end

    def wait_dependents(s,cycle)
      incoming_waiters(reverse_wait_edges(wait_edges(s)),cycle)
    end

    def wait_components(s)
      waits = wait_edges(s)
      incoming = reverse_wait_edges(waits)
      wait_cycles(waits).map do |cycle|
        {"cycle"=>cycle,"dependents"=>incoming_waiters(incoming,cycle)}
      end
    end

    def incoming_waiters(incoming,cycle)
      queue = cycle.map { |edge| edge.fetch("waiter") }
      visited = queue.to_h { |id| [id,true] }
      extra = []
      queue.each do |owner|
        incoming[owner].each do |edge|
          id = edge.fetch("waiter")
          next if visited[id]
          visited[id] = true
          queue << id
          extra << edge
        end
      end
      extra
    end

    def components_lean(groups)
      pairs = ->(edges) { "[" + edges.map { |e| "(#{e.fetch('waiter')},#{e.fetch('owner')})" }.join(",") + "]" }
      terms = groups.map { |g| "(#{pairs.call(g.fetch('cycle'))},#{pairs.call(g.fetch('dependents'))})" }
      File.read(File.join(__dir__,"wait_graph.lean"),encoding:"UTF-8") + <<~LEAN

        def groups : List (WaitGraph.Edges × WaitGraph.Edges) := [#{terms.join(",")}]
        def combined := groups.flatMap fun g => g.1 ++ g.2
        set_option maxRecDepth 4096
        set_option maxHeartbeats 2000000
        theorem connectedGroups : groups.all WaitGraph.validComponent = true := by decide
        theorem separateGroups : (combined.map Prod.fst).Nodup := by decide
        theorem combinedClosed : ∀ e ∈ combined, e.2 ∈ combined.map Prod.fst := by decide
        theorem simultaneousWaits (trace : List Nat) :
            WaitGraph.Respects combined trace ↔ ∀ w ∈ combined.map Prod.fst, w ∉ trace :=
          WaitGraph.respects_iff _ combinedClosed trace
      LEAN
    end

    def dependents_lean(cycle,extra)
      pairs = extra.map { |e| "(#{e.fetch('waiter')},#{e.fetch('owner')})" }
      cycle_lean(cycle) + <<~LEAN
        def dependents : WaitGraph.Edges := [#{pairs.join(",")}]
        set_option maxRecDepth 4096 in
        set_option maxHeartbeats 2000000 in
        theorem connected : WaitGraph.attached (pending.map Prod.fst) dependents = true := by decide
        theorem dependentAdvances (trace : List Nat) :
            WaitGraph.Respects (pending ++ dependents) trace ↔
              ∀ w ∈ (pending ++ dependents).map Prod.fst, w ∉ trace :=
          WaitGraph.respects_iff _ (WaitGraph.extendClosed pending dependents pendingClosed connected) trace
      LEAN
    end

    # A strict order of first advances would put every owner before its waiter.
    def cycle_lean(cycle)
      facts = cycle.map { |e| "(h#{e["waiter"]} : time #{e["owner"]} < time #{e["waiter"]})" }
      proof = cycle.map { |e| "h#{e["waiter"]}" }.reduce { |p,h| "(Nat.lt_trans #{h} #{p})" }
      edges = cycle.map { |e| "(#{e.fetch('waiter')},#{e.fetch('owner')})" }
      File.read(File.join(__dir__,"wait_graph.lean"),encoding:"UTF-8") + <<~LEAN

        def pending : WaitGraph.Edges := [#{edges.join(",")}]
        set_option maxRecDepth 4096 in
        set_option maxHeartbeats 2000000 in
        theorem pendingClosed : ∀ e ∈ pending, e.2 ∈ pending.map Prod.fst := by decide
        theorem futureAdvances (trace : List Nat) :
            WaitGraph.Respects pending trace ↔ ∀ w ∈ pending.map Prod.fst, w ∉ trace :=
          WaitGraph.respects_iff pending pendingClosed trace
        theorem noFirstAdvance (time : Nat -> Nat) #{facts.join(" ")} : False :=
          Nat.lt_irrefl _ #{proof}
      LEAN
    end

    # Reconstruct the pending commands from the programs, not the reported PCs.
    def trace_prefix?(trace,cycle,reason,waiting,poll_results={},saved_joins={},exits={},branches={})
      mem = @initial["memory"].dup
      regs = {}
      pc = Array.new(@threads.size,0)
      failed = {}
      saved = {}
      trace.each_with_index do |event,index|
        return false unless Array === event && event.size == 2
        i,cmd = event
        return false unless Integer === i && i.between?(0,@threads.size-1) && @threads[i][pc[i]] == cmd
        return false if cmd.first == "join" && pc[cmd.last] != @threads[cmd.last].size
        pc[i] += 1
        case cmd.first
        when "read"
          regs[[i, cmd[2]]] = mem.fetch(cmd[1])
        when "inc"
          register = regs.fetch([i, cmd[2]]) { return false }
          register += cmd[1]
          regs[[i, cmd[2]]] = register
        when "write"
          register = regs.fetch([i, cmd[2]]) { return false }
          mem[cmd[1]] = register
        when "add"
          mem[cmd[1]] += cmd[2]
        when "branch_memory"
          key, operator, rhs, skip = cmd[1], cmd[2], cmd[3], cmd[4]
          return false unless %w[== != < <= > >=].include?(operator)
          branches[index] = mem.fetch(key).public_send(operator, rhs)
          pc[i] += skip unless branches[index]
        end
        if cmd.first == "raise" || (cmd.first == "join" && failed[cmd[1]])
          failed[i] = cmd.first == "raise" ? cmd[1] : failed[cmd[1]]
          pc[i] = @threads[i].size
        end
        pc[i] += cmd[1] if cmd.first == "skip"
        if cmd.first == "guarded_join"
          target = cmd[1]
          finished = pc[target] == @threads[target].size
          return false unless finished || cmd[2]
          poll_results[index] = finished
          pc[i] += cmd[3].fetch(failed[target]) if failed[target]
        elsif GenThreadFault::TIMED.include?(cmd.first)
          target = cmd[1]
          finished = poll_results[index] = pc[target] == @threads[target].size
          if failed[target]
            failed[i] = failed[target]
            pc[i] = @threads[i].size
            next
          end
          saved[[i,cmd[2]]] = finished ? target : nil if cmd.first == "save_poll"
          pc[i] += cmd[2] if cmd.first == "join_branch" && !finished
        elsif cmd.first == "save_handle"
          saved[[i,cmd[2]]] = cmd[1]
        elsif cmd.first == "copy_handle"
          return false unless saved.key?([i,cmd[1]])
          saved[[i,cmd[2]]] = saved.fetch([i,cmd[1]])
        elsif cmd.first == "join_saved"
          target = saved[[i,cmd[1]]]
          return false unless target && pc[target] == @threads[target].size
          saved_joins[index] = target
          if failed[target]
            failed[i] = failed[target]
            pc[i] = @threads[i].size
          end
        elsif cmd.first == "branch_saved"
          return false unless saved.key?([i,cmd[1]])
          pc[i] += cmd[2] unless saved.fetch([i,cmd[1]])
        end
        exits[index] = true if pc[i] == @threads[i].size && !failed[i]
      end
      if reason == "worker_exception"
        return !failed.empty? && cycle.empty? && @threads.each_index.all? { |i| pc[i] == @threads[i].size }
      end
      if reason == "final_state"
        return cycle.empty? && @threads.each_index.all? { |i| pc[i] == @threads[i].size }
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
        if edge["kind"] == "join"
          target = edge["owner"]
          receiver = cmd && cmd.first == "join_saved" ? saved[[i,cmd[1]]] : nil
          guarded = cmd && cmd.take(3) == ["guarded_join",target,false]
          edge["key"] == target && (cmd == ["join",target] || receiver == target || guarded) &&
            pc[target] < @threads[target].size
        elsif edge["kind"] == "transaction"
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

    # Supplemental observations never promote the primary cycle replay.
    def probe_dependents(result,run,sql,evidence)
      unknown = {"status"=>"unknown"}
      evidence["components_probe"] = unknown if result.key?("wait_components")
      state = initial_state
      result.fetch("trace").each do |event|
        choices = successors(state,event.first)
        return unknown unless choices.one? && choices.first.last.eql?(event)
        state = choices.first.first
      end
      groups = wait_components(state)
      group = groups.find { |g| g.fetch("cycle").eql?(result.fetch("wait_cycle")) }
      return unknown unless group
      extra = group.fetch("dependents")
      return unknown unless extra.eql?(result.fetch("wait_dependents",[]))
      if groups.size > 1
        evidence["components_probe"] = unknown
        if groups.eql?(result["wait_components"]) && groups.all? { |g| g["cycle"].size >= 2 }
          edges = groups.flat_map { |g| g["cycle"] + g["dependents"] }
          evidence["components_probe"] = probe_edges(edges,state,run,sql)
        end
      end
      probe_edges(extra,state,run,sql) unless extra.empty?
    rescue StandardError
      {"status"=>"unknown"}
    end

    def probe_edges(extra,state,run,sql)
      unknown = {"status"=>"unknown"}
      extra.each do |edge|
        i,owner,key = edge.values_at("waiter","owner","key")
        observed = case edge.fetch("kind")
        when "join"
          run.call(i,["waiting_for_exit",owner])
        when "mutex"
          run.call(owner,["owns",key]) && run.call(i,["blocked",key])
        when "transaction"
          cmd = @threads.fetch(i).fetch(state[:pc].fetch(i))
          sql && %w[begin db_add].include?(cmd.first) &&
            run.call(owner,["writer"]) && run.call(i,["busy",cmd])
        end
        return unknown unless observed == true
      end
      {"status"=>"reproduced","edges"=>extra}
    rescue StandardError
      {"status"=>"unknown"}
    end

    def replay(result,sql:nil)
      unknown = {"status"=>"unknown"}
      trace = result.fetch("trace")
      cycle = result["wait_cycle"] || []
      allowed = %w[lock unlock read inc write add join join_poll join_branch skip save_poll branch_saved branch_memory join_saved
                   save_handle copy_handle guarded_join]
      allowed += GenTraceWitness::TX_OPS.keys + ["db_add"] if sql
      faults = result["reason"] == "worker_exception"
      if faults
        return unknown if Thread.abort_on_exception || !GenThreadFault.supported?(@threads,transactions:!!sql)
        allowed = sql ? GenThreadFault::OPS + GenThreadFault::DB_OPS : GenThreadFault::OPS
      end
      kinds = sql ? %w[mutex transaction join] : %w[mutex join]
      waiting = {}
      return unknown if trace.size > 2048 || @threads.size > 32 ||
        cycle.any? { |e| !kinds.include?(e["kind"]) || e["owner"] == e["waiter"] } ||
        trace.any? { |_,cmd| !allowed.include?(cmd.first) }
      poll_results = {}
      saved_joins = {}
      exits = {}
      branches = {}
      return unknown unless trace_prefix?(trace,cycle,result["reason"],waiting,poll_results,saved_joins,exits,branches)
      memory = @initial["memory"].dup
      locks = Hash.new { |h,k| h[k] = Mutex.new }
      history = []
      responses = Queue.new
      queues = @threads.map { Queue.new }
      workers = []
      failures = Array.new(@threads.size)
      queues.each_with_index do |queue,i|
        workers << Thread.new do
          Thread.current.report_on_exception = false if faults
          registers = {}
          while (cmd = queue.pop)
            op,key,n = cmd
            answer = true
            case op
            when "raise" then raise GenThreadFault::CLASSES.fetch(key)
            when "lock" then answer = locks[key].try_lock
            when "unlock" then locks[key].unlock
            when "owns" then answer = locks[key].owned?
            when "blocked" then answer = !locks[key].try_lock
            when "caught_join"
              queues.fetch(key).close
              begin
                answer = !!workers.fetch(key).join(1)
              rescue StandardError => caught
                answer = [:caught,caught.class.name]
              end
            when "join"
              queues.fetch(key).close
              answer = !!workers.fetch(key).join(1)
            when "waiting_for_exit" then answer = workers.fetch(key).join(0).nil?
            when "branch_memory"
              answer = %w[== != < <= > >=].include?(n) && (memory.fetch(key).public_send(n,cmd[3]) == cmd[5])
            when "read"
              registers[n] = [memory.fetch(key),key,history.length]
            when "inc" then registers.fetch(n)[0] += key
            when "write"
              value,source,offset = registers.fetch(n)
              answer = :stale if key == source && history.drop(offset).include?(key)
              memory[key] = value
              history << key
              registers[n] = [value,key,history.length]
            when "add"
              memory[key] += n
              history << key
            else
              answer = sql && sql.execute(i,cmd)
            end
            responses << answer
          end
        rescue StandardError => error
          if faults
            sql&.abort_worker(i)
            responses << error
            raise
          end
          responses << false
        end
      end
      run = lambda do |i,cmd|
        queues.fetch(i) << cmd
        responses.pop(timeout: 2)
      end
      last = nil
      polls = []
      finish = lambda do |i|
        queues[i].close
        workers[i].join(2)
      end
      trace.each_with_index do |(i,cmd),index|
        action = cmd
        action = cmd + [branches.fetch(index)] if cmd.first == "branch_memory"
        if %w[skip branch_saved save_handle copy_handle].include?(cmd.first)
          return unknown if exits[index] && !finish.call(i)
          next
        end
        if saved_joins.key?(index)
          action = ["join",saved_joins.fetch(index)]
        elsif poll_results.key?(index)
          target = cmd[1]
          finished = poll_results.fetch(index)
          action = [finished ? "join" : "waiting_for_exit",target]
          action = ["caught_join",target] if finished && cmd.first == "guarded_join"
          outcome = failures[target] ? "raised" : (finished ? "exited" : "timeout")
          polls << {"step"=>index,"target"=>target,"outcome"=>outcome}
        end
        return unknown unless (last = run.call(i,action))
        return unknown if exits[index] && !finish.call(i)
        if action.first == "caught_join"
          name = failures[action[1]]
          return unknown unless last == (name ? [:caught,name] : true)
        end
        if faults
          expected = case action.first
                     when "raise" then action[1]
                     when "join" then failures[action[1]]
                     end
          if expected
            return unknown unless last.instance_of?(GenThreadFault::CLASSES.fetch(expected))
            begin
              workers.fetch(i).join(2)
              return unknown
            rescue StandardError => error
              return unknown unless error.equal?(last)
            end
            failures[i] = expected
          elsif Exception === last
            return unknown
          end
        end
        return unknown if last == :stale && index != trace.size-1
      end
      return unknown unless memory == result["state"]["memory"]
      evidence = sql ? sql.compare(result.fetch("state")) : {"scope"=>"controlled_ruby_threads"}
      return unknown unless evidence
      if faults
        return unknown if locks.values.any?(&:locked?) || last == :stale
        return unknown unless failures == result["state"].fetch(:failures) { result["state"].fetch("failures") }
        evidence["failures"] = failures
      elsif result["reason"] == "final_state"
        return unknown unless !sql && @jobs.empty? && @final.keys == ["memory"] && last != :stale
        return unknown if locks.values.any?(&:locked?)
        return unknown unless @final.fetch("memory").any? { |k,v| memory.fetch(k) != v }
      elsif result["reason"] == "committed_invariant"
        return unknown if !sql || last == :stale
        return unknown unless @invariants.any? { |keys,total| keys.sum { |k| evidence["db"].fetch(k) } != total }
      elsif result["reason"] == "stale_write"
        key = result["state"].fetch(:stale) { result["state"].fetch("stale") }
        return unknown unless last == :stale && trace.last.last.take(2) == ["write",key]
      else
        return unknown if last == :stale || cycle.empty?
        cycle.each do |edge|
          if edge["kind"] == "join"
            return unknown unless run.call(edge["waiter"],["waiting_for_exit",edge["owner"]])
            next
          end
          if edge["kind"] == "transaction"
            return unknown unless run.call(edge["owner"],["writer"]) &&
              run.call(edge["waiter"],["busy",waiting.fetch(edge["waiter"])])
            next
          end
          return unknown unless run.call(edge["owner"],["owns",edge["key"]]) &&
            run.call(edge["waiter"],["blocked",edge["key"]])
        end
        probe = probe_dependents(result,run,sql,evidence)
        evidence["dependent_probe"] = probe if probe
      end
      evidence["join_polls"] = polls unless polls.empty?
      evidence["saved_joins"] = saved_joins.map { |step,target| {"step"=>step,"target"=>target} } unless saved_joins.empty?
      evidence.merge("status"=>"reproduced","memory"=>memory)
    rescue StandardError
      {"status"=>"unknown"}
    ensure
      queues&.each(&:close)
      workers&.each do |worker|
        worker.join
      rescue StandardError
        raise unless faults
      end
    end
  end
end
