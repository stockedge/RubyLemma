# frozen_string_literal: true
require_relative "gen_thread_fault"
require_relative "gen_job_projection"
require_relative "gen_wait_cycle"
require_relative "gen_trace_witness"
require_relative "gen_delivery_witness"
require_relative "gen_db_projection"
module RailsFormal
  # Finite, explicit transition systems. A transition consumes one instruction.
  # Database transactions are serialized and enqueue to the same atomic outbox.
  class GenSchedule
    include GenJobProjection
    include GenWaitCycle
    include GenTraceWitness
    include GenDeliveryWitness
    include GenDbProjection
    attr_reader :graph

    def initialize(spec, limit: 5000)
      spec = expand_auto_retry(spec) if Hash === spec && %w[auto_retry max_retries restart_after_retry].any? { |k| spec.key?(k) }
      spec = expand_fifo(spec) if Hash === spec && spec.key?("fifo")
      spec = expand_rotation(spec) if Hash === spec && spec.key?("round_robin")
      raise ArgumentError, "invalid schedule model" unless Hash === spec &&
        (spec.keys - %w[threads memory db invariants final jobs publication worker_process outbox_table job_classes job_outcomes job_delivery db_operations db_snapshots]).empty? && limit.positive?
      @threads = spec.fetch("threads")
      @jobs = spec.fetch("jobs", [])
      @publication = spec["publication"]
      if spec.key?("publication")
        raise ArgumentError,"invalid publication" unless %w[outbox callback].include?(@publication) &&
          Array === @jobs && !@jobs.empty?
      end
      @job_classes = spec["job_classes"]
      @job_outcomes = spec.fetch("job_outcomes",false)
      raise ArgumentError, "invalid job outcomes" unless [true,false].include?(@job_outcomes) && (!@job_outcomes || @job_classes)
      @job_delivery = spec.fetch("job_delivery",false)
      raise ArgumentError,"delivery requires outcomes" unless @job_delivery == false || (@job_delivery == true && @job_outcomes)
      if spec.key?("job_classes")
        raise ArgumentError, "invalid job class mapping" unless Hash === @job_classes &&
          Array === @jobs && !@jobs.empty? && @job_classes.keys.sort == @jobs.sort &&
          @job_classes.values.uniq.size == @jobs.size &&
          @job_classes.values.all? { |v| String === v && !v.empty? }
      end
      @initial = {"memory"=>spec.fetch("memory",{}), "db"=>spec.fetch("db",{})}
      @invariants = spec.fetch("invariants", [])
      @final = spec.fetch("final", {})
      @limit = limit
      @counted = spec.key?("db_operations") && Array === @threads &&
        @threads.any? { |t| Array === t && t.any? { |c| Array === c && c.first == "db_add" && c.size == 4 } }
      validate
      configure_projection(spec)
    end

    def validate
      raise ArgumentError, "invalid threads" unless Array === @threads && !@threads.empty? &&
        @threads.all?(Array) && Array === @jobs && @jobs.uniq == @jobs && @jobs.all?(String)
      @initial.each do |key,h|
        raise ArgumentError, "bad initial values" unless Hash === h && h.values.all?(Integer)
      end
      raise ArgumentError, "invalid final" unless Hash === @final && @final.all? { |k,h|
        @initial.key?(k) && Hash === h && (h.keys - @initial[k].keys).empty? && h.values.all?(Integer) }
      raise ArgumentError, "invalid invariants" unless Array === @invariants && @invariants.all? { |pair|
        Array === pair && pair.size == 2 && Array === pair[0] && !pair[0].empty? &&
          (pair[0] - @initial["db"].keys).empty? && Integer === pair[1] }
      @threads.each_with_index do |program,worker|
        initialized = {}
        program.each_with_index do |cmd,pc|
          raise ArgumentError, "bad instruction" unless Array === cmd && String === cmd.first
          op, key, value = cmd
          valid = case op
                  when "begin","commit","rollback","savepoint","release","rollback_to" then cmd.size == 1
                  when "raise" then cmd.size == 2 && GenThreadFault::CLASSES.key?(key)
                  when "lock","unlock" then cmd.size == 2 && String === key
                  when "join","join_poll" then cmd.size == 2 && Integer === key &&
                    key.between?(0,@threads.size-1) && key != worker
                  when "guarded_join" then cmd.size == 4 && Integer === key &&
                    key.between?(0,@threads.size-1) && key != worker && [true,false].include?(value) &&
                    Hash === cmd[3] && cmd[3].all? { |name,n| GenThreadFault::CLASSES.key?(name) &&
                      Integer === n && n.between?(1,program.size-pc-1) }
                  when "join_saved" then cmd.size == 2 && Integer === key && key.between?(0,255)
                  when "copy_handle" then cmd.size == 3 && Integer === key && key.between?(0,255) &&
                    Integer === value && value.between?(0,255)
                  when "save_handle","save_poll" then cmd.size == 3 && Integer === key &&
                    key.between?(0,@threads.size-1) && key != worker &&
                    Integer === value && value.between?(0,255)
                  when "branch_memory" then cmd.size == 5 && @initial["memory"].key?(key) &&
                    %w[== != < <= > >=].include?(value) && Integer === cmd[3] && Integer === cmd[4] &&
                    cmd[4].between?(1,program.size-pc-1)
                  when "branch_saved" then cmd.size == 3 && Integer === key &&
                    key.between?(0,255) && Integer === value && value.between?(1,program.size-pc-1)
                  when "join_branch" then cmd.size == 3 && Integer === key &&
                    key.between?(0,@threads.size-1) && key != worker &&
                    Integer === value && value.between?(1,program.size-pc-1)
                  when "skip" then cmd.size == 2 && Integer === key && key.between?(0,program.size-pc-1)
                  when "read","write","inc"
                    (cmd.size == 2 || (cmd.size == 3 && Integer === value && value.between?(1,255))) &&
                      (op == "inc" ? Integer === key : @initial["memory"].key?(key))
                  when "add","db_add" then Integer === value &&
                    (@counted && op == "db_add" ? cmd.size == 4 && Integer === cmd[3] && cmd[3] >= 0 : cmd.size == 3) &&
                    @initial[op == "add" ? "memory" : "db"].key?(key)
                  when "enqueue" then cmd.size == 2 && @jobs.include?(key)
                  when "recover" then @publication == "outbox" && cmd.size == 2 && @jobs.include?(key)
                  when "publish" then @publication && cmd.size == 3 && @jobs.include?(key) &&
                    Array === value && !value.empty? && (value - %w[ok crash]).empty?
                  when "attempt","once" then cmd.size == 3 && @jobs.include?(key) &&
                    Array === value && !value.empty? && (value - %w[ok retry crash drop raise_before raise_after]).empty?
                  end
          raise ArgumentError, "invalid instruction #{op}" unless valid
          if op == "read"
            initialized[value] = true
          elsif %w[inc write].include?(op) && !initialized[value]
            raise ArgumentError, "uninitialized worker register"
          end
        end
      end
    end

    def fail_worker(state,i,name)
      state[:tx] = nil if state[:tx]&.first == i
      state[:pc][i] = @threads[i].size
      state[:locks].delete_if { |_,owner| owner == i }
      (state[:failures] ||= Array.new(@threads.size))[i] = name
    end

    def successors(s, i)
      cmd = @threads[i][s[:pc][i]]
      return [] unless cmd
      op, key, value = cmd
      t = Marshal.load(Marshal.dump(s))
      t[:pc][i] += 1
      if GenThreadFault::TIMED.include?(op) && s.dig(:failures,key)
        fail_worker(t,i,s[:failures][key])
        return [[t,[i,cmd]]]
      end
      slot = i + (value || 0) * @threads.size if %w[read inc write].include?(op)
      case op
      when "raise"
        fail_worker(t,i,key)
      when "save_handle"
        (t[:polls] ||= {})[i*256+value] = key
      when "copy_handle"
        t.fetch(:polls)[i*256+value] = s.fetch(:polls).fetch(i*256+key)
      when "save_poll"
        (t[:polls] ||= {})[i*256+value] = s[:pc][key] == @threads[key].size ? key : nil
      when "guarded_join"
        return [] unless value || s[:pc][key] == @threads[key].size
        name = s.dig(:failures,key)
        t[:pc][i] += cmd[3].fetch(name) if name
      when "join_saved"
        target = s.fetch(:polls).fetch(i*256+key)
        raise ArgumentError, "nil join receiver" if target.nil?
        return [] unless s[:pc][target] == @threads[target].size
        fail_worker(t,i,s[:failures][target]) if s.dig(:failures,target)
      when "branch_memory"
        t[:pc][i] += cmd[4] unless s["memory"].fetch(key).public_send(value,cmd[3])
      when "branch_saved"
        t[:pc][i] += value unless s.fetch(:polls).fetch(i*256+key)
      when "join_branch"
        t[:pc][i] += value unless s[:pc][key] == @threads[key].size
      when "skip"
        t[:pc][i] += key
      when "join"
        return [] unless s[:pc][key] == @threads[key].size
        fail_worker(t,i,s[:failures][key]) if s.dig(:failures,key)
      when "join_poll"
        # The deadline may expire while the target is still runnable.
        # Only the caller advances. Other workers can run before this step.
        return [[t,[i,cmd]]]
      when "lock"
        return [] if t[:locks].key?(key)
        t[:locks][key] = i
      when "unlock"
        raise ArgumentError, "unlock without ownership" unless t[:locks].delete(key) == i
      when "read"
        t[:reg][slot] = t["memory"][key]
        t[:read][slot] = [key,t[:version][key]]
      when "write"
        t[:stale] = key if t[:read].fetch(slot).first == key && t[:read][slot].last != t[:version][key]
        t["memory"][key] = t[:reg].fetch(slot)
        t[:version][key] += 1
        t[:read][slot] = [key,t[:version][key]]
      when "inc" then t[:reg][slot] = t[:reg].fetch(slot) + key
      when "add"
        t["memory"][key] += value
        t[:version][key] += 1
      when "begin"
        return [] if t[:tx]
        t[:tx] = [i,t["db"].dup,[],[]]
      when "savepoint","release","rollback_to"
        raise ArgumentError, "savepoint ownership" unless t[:tx] && t[:tx][0] == i
        stack = t[:tx][3]
        if op == "savepoint"
          stack << [t[:tx][1].dup,t[:tx][2].dup]
        else
          raise ArgumentError, "no savepoint" if stack.empty?
          saved = stack.pop
          t[:tx][1,2] = saved if op == "rollback_to"
        end
      when "db_add","enqueue"
        return [] if t[:tx] && t[:tx][0] != i
        if op == "db_add"
          (t[:tx] ? t[:tx][1] : t["db"])[key] += value
        elsif t[:tx]
          t[:tx][2] << key
        else
          enqueue(t,key)
        end
      when "rollback","commit"
        raise ArgumentError, "transaction ownership" unless t[:tx] && t[:tx][0] == i
        raise ArgumentError, "unclosed savepoint" unless t[:tx][3].empty?
        if op == "commit"
          t["db"] = t[:tx][1]
          t[:tx][2].each { |job| enqueue(t,job,@publication || "pending") }
        end
        t[:tx] = nil
      when "recover"
        return [] unless t[:queue][key] == "outbox"
        t[:queue][key] = "pending"
      when "publish"
        return [] unless t[:queue].key?(key)
        if t[:queue][key] == @publication
          return value.uniq.map do |outcome|
            branch = Marshal.load(Marshal.dump(t))
            if outcome == "ok"
              branch[:queue][key] = "pending"
            elsif @publication == "callback"
              branch[:queue].transform_values! { |v| v == "callback" ? "lost" : v }
            end
            [branch,[i,cmd,outcome]]
          end
        end
      when "attempt","once"
        return [] unless t[:queue].key?(key) && t[:queue][key] != @publication
        if t[:queue][key] == "pending"
          return value.uniq.map do |outcome|
            branch = Marshal.load(Marshal.dump(t))
            if %w[ok crash raise_after].include?(outcome)
              unless op == "once" && branch[:effects][key].positive?
                branch[:effects][key] += 1
                @job_deltas&.fetch(key,{})&.each { |cell,delta| branch["db"][cell] += delta }
              end
            end
            branch[:queue][key] = "ack" if outcome == "ok"
            branch[:queue][key] = "lost" if outcome == "drop"
            [branch, [i,cmd,outcome]]
          end
        end
      end
      [[t,[i,cmd]]]
    end

    def enqueue(t,key,status = "pending")
      raise ArgumentError, "duplicate job id" if t[:queue].key?(key)
      t[:queue][key] = status
    end

    def violation(s, done)
      return "stale_write" if s[:stale]
      return "committed_invariant" unless @invariants.all? { |keys,v| keys.sum { |k| s["db"][k] } == v }
      return "duplicate_effect" if s[:effects].values.any? { |n| n > 1 }
      return "lost_job" if s[:queue].value?("lost")
      owners = s[:locks].values
      owners << s[:tx].first if s[:tx]
      return "unclosed_resource" if owners.any? { |i| s[:pc][i] == @threads[i].size }
      return unless done
      return "worker_exception" if s[:failures]
      return "unclosed_resource" if s[:tx] || !s[:locks].empty?
      return "delivery_incomplete" unless @jobs.all? { |k| s[:queue][k] == "ack" && s[:effects][k] == 1 }
      return "final_state" unless @final.all? { |key,h| h.all? { |k,v| s[key][k] == v } }
      nil
    end

    def initial_state
      @initial.merge(pc: Array.new(@threads.size,0), reg: {}, read: {}, version: @initial["memory"].transform_values { 0 }, locks: {}, tx: nil,
                               queue: {}, effects: @jobs.to_h { |k| [k,0] })
    end

    def explore
      if @threads.any? { |p| p.any? { |cmd| cmd.first == "raise" } } &&
          !(@jobs.empty? ? GenThreadFault.supported?(@threads,transactions:true) : GenThreadFault.delivery_supported?(@threads))
        return {"status"=>"unknown","reason"=>"unsupported worker exception context"}
      end
      initial = initial_state
      states, ids, parents = [initial], {initial=>0}, {}
      @graph = []
      @attempt_edges = []
      count = @threads.sum(&:length)
      states.each_with_index do |s,id|
        rank = count - s[:pc].sum
        bad = violation(s, rank.zero?)
        cycle = bad ? nil : wait_cycle(s)
        bad = "deadlock" if cycle
        choices = bad ? [] : @threads.each_index.flat_map { |i| successors(s,i) }
        bad ||= "deadlock" if rank.positive? && choices.empty?
        if bad
          trace = []
          while parents.key?(id)
            id, event = parents[id]
            trace.unshift(event)
          end
          failure = {"status"=>"refuted","reason"=>bad,"trace"=>trace,"state"=>s}
          if cycle
            failure["wait_cycle"] = cycle
            groups = wait_components(s)
            failure["wait_components"] = groups if groups.size > 1
            extra = groups.first.fetch("dependents")
            failure["wait_dependents"] = extra unless extra.empty?
          end
          return failure
        end
        @attempt_edges[id] = []
        edges = choices.map do |child,event|
          unless ids.key?(child)
            return {"status"=>"unknown","reason"=>"state_limit"} if states.size >= @limit
            parents[states.size] = [id,event]
            ids[child] = states.size
            states << child
          end
          @attempt_edges[id] << [ids.fetch(child),edge_label(event,child,s)] if @job_classes || @db_labels
          ids.fetch(child)
        end
        sums = @invariants.map { |keys,v| [keys.map { |k| s["db"].fetch(k) },v] }
        jobs = @jobs.map { |k| [s[:effects].fetch(k),s[:queue][k] == "ack"] }
        final = @final.flat_map { |k,h| h.map { |key,v| [s[k].fetch(key),v] } }
        @graph << [rank, edges.uniq, sums, jobs, final, s[:locks].size + (s[:tx] ? 1 : 0)]
      end
      {"status"=>"checked","states"=>states.size,"transitions"=>graph.sum { |_,edges| edges.size }}
    rescue KeyError, ArgumentError => e
      {"status"=>"unknown","reason"=>e.message}
    end
  end
end
