# frozen_string_literal: true

module RailsFormal
  module GenWalSeries
    private

    # Keep the first two report positions stable even if requested again.
    def configure_orders(request,ids)
      if request == "all"
        raise ArgumentError, "use explicit orders above four transactions" if ids.size > 4
        @all_orders = true
        request = ids.permutation.to_a
      end
      raise ArgumentError unless Array === request && !request.empty?
      request.each do |order|
        raise ArgumentError unless Array === order && order.size == ids.size &&
          order.all?(Integer) && order.sort == ids
      end
      @orders |= request.map(&:dup)
    end

    def ordered_runs(result)
      extra = result.fetch("additional_orders",[])
      raise ArgumentError unless Array === extra && extra.size == @orders.size-2
      runs = [result,result.fetch("reverse"),*extra]
      if @series
        raise ArgumentError unless runs.map { |run| run.fetch("order") }.eql?(@orders)
      end
      runs
    end

    # Keep one read transaction open across each commit. The next request
    # must fail on that snapshot, then retry against the current revision.
    def replay_series(path,order)
      writer = open_cells(path)
      reader = SQLite3::Database.new(path)
      reader.extended_result_codes = true
      commits, codes, decisions, paths, crashes = [], [], [], [], []
      order.each_with_index do |id,t|
        crash_probe(path,id,crashes)
        reader.execute("BEGIN")
        before = commits.last || @initial
        raise "unexpected snapshot" unless rows(reader) == before
        paths << []
        writer.transaction(:immediate) do
          decisions << attempt(writer,id,paths.last)
          raise "uncommitted rows visible" unless rows(reader) == before
        end
        raise "snapshot changed" unless rows(reader) == before
        raise "unexpected revision" unless writer.get_first_value("SELECT n FROM revision") == t+1
        commits << rows(writer)
        if t+1 < order.size
          begin
            attempt(reader,order[t+1]) { |allowed| decisions << allowed }
            raise "stale write not rejected"
          rescue SQLite3::BusyException => e
            raise unless e.code == 517
            codes << e.code
          end
        end
        reader.execute("ROLLBACK")
      end
      result = {"codes"=>codes,"commits"=>commits,"decisions"=>decisions,"branches"=>paths,
                "fresh"=>commits.first,"final"=>commits.last}
      result["crashes"] = crashes if @cuts
      result
    ensure
      reader&.close
      writer&.close
    end

    def commit_state(i,count)
      return "initial" if count.zero?
      return "state#{i}_#{count}" if @series
      i.zero? ? "firstCommit" : "revFirst"
    end

    def invariant_preserved?(slots)
      @tx.all? { |ops| balanced_steps?(ops,slots) }
    end

    def invariant_prefix_lean
      code = +""
      unless @branching
        @tx.each_index do |i|
          guard = @guards ? "guard#{i}" : "(fun _ => true)"
          code << "def act#{i} (s : State) : State \u00d7 List Bool := (guarded #{guard} tx#{i} s, [])\n"
        end
      end
      actions = @tx.each_index.map { |i| "act#{i}" }
      @checks.each_with_index do |(slots,value),j|
        next unless invariant_preserved?(slots)
        unless @branching
          actions.each_index do |i|
            proof = @guards ? "guardedSum#{i}_#{j} s" : "guarded_total #{lean_keys(slots)} (fun _ => true) tx#{i} (by decide +kernel) s"
            code << "theorem planSum#{i}_#{j} (s : State) : total #{lean_keys(slots)} (act#{i} s).1 = total #{lean_keys(slots)} s := #{proof}\n"
          end
        end
        code << "theorem initialTotal#{j} : total #{lean_keys(slots)} initial = (#{value} : Int) := by decide +kernel\n"
        code << <<~LEAN
          theorem everyPrefix#{j} (schedule : List (State -> State \u00d7 List Bool))
              (allowed : forall f, f \u2208 schedule -> f \u2208 [#{actions.join(", ")}]) (n : Nat) (s : State) :
              total #{lean_keys(slots)} ((schedule.take n).foldl (fun a f => (f a).1) s) = total #{lean_keys(slots)} s := by
            apply schedule_preserves _ _ _ schedule allowed n s
            intro f hf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with #{(["rfl"] * actions.size).join(" | ")}
        LEAN
        actions.each_index { |i| code << "  exact planSum#{i}_#{j}\n" }
        code << <<~LEAN
          theorem invariantPrefix#{j} (schedule : List (State -> State \u00d7 List Bool))
              (allowed : forall f, f \u2208 schedule -> f \u2208 [#{actions.join(", ")}]) (n : Nat) :
              total #{lean_keys(slots)} ((schedule.take n).foldl (fun a f => (f a).1) initial) = (#{value} : Int) :=
            (everyPrefix#{j} schedule allowed n initial).trans initialTotal#{j}
        LEAN
      end
      code
    end

    def series_lean(result)
      code = +""
      code << "def commitOrders : List (List Nat) := #{@orders.inspect}\n"
      code << "theorem uniqueOrders : commitOrders.Nodup := by decide +kernel\n"
      if @all_orders
        code << "theorem orderCount : commitOrders.length = (List.range #{@tx.size}).foldl (fun acc i => acc * (i+1)) 1 := by decide +kernel\n"
      end
      breaches = []
      ordered_runs(result).each_with_index do |run,i|
        code << "theorem orderValid#{i} : (commitOrders.getD #{i} []).Perm (List.range #{@tx.size}) := by decide +kernel\n"
        commits = run.fetch("commits")
        decisions = run.fetch("decisions")
        paths = run.fetch("branches")
        n = @tx.size
        raise ArgumentError unless run.fetch("codes") == [517]*(n-1) &&
          commits.size == n && commits.first == run.fetch("fresh") && commits.last == run.fetch("final") &&
          paths.size == n && paths.all? { |p| Array === p && p.size <= 64 } &&
          decisions.size == 2*n-1 && (decisions + paths.flatten(1)).all? { |v| [true,false].include?(v) }
        violations = []
        @orders[i].each_with_index do |id,t|
          base = commit_state(i,t)
          state = commit_state(i,t+1)
          tag = "#{i}_#{t}"
          observed = commits.fetch(t).map { |v| integer(v) }
          code << <<~LEAN
            def #{state} := (act#{id} #{base}).1
            theorem commitRows#{tag} :
                ((List.range #{@keys.size}).map #{state}, guard#{id} #{base}, (act#{id} #{base}).2) =
                (#{observed.inspect}, #{decisions[2*t]}, #{paths[t].inspect}) := by decide +kernel
          LEAN
          if t.positive?
            code << <<~LEAN
              theorem staleGuard#{tag} : guard#{id} #{commit_state(i,t-1)} = #{decisions[2*t-1]} := by decide +kernel
              theorem retry#{tag} : tryPlan #{t} #{t-1} guard#{id} plan#{id} #{base} = none /\\
                  tryPlan #{t} #{t} guard#{id} plan#{id} #{base} = some (act#{id} #{base}) :=
                plan_retry #{t-1} guard#{id} plan#{id} #{base}
            LEAN
          end
          @checks.each_with_index do |(slots,v),j|
            ok = weighted_total(slots,observed) == v
            violations << [t,j] unless ok
            code << "theorem check#{tag}_#{j} : (total #{lean_keys(slots)} #{state} == (#{v} : Int)) = #{ok} := by decide +kernel\n"
          end
          @bounds.each do |k,lo,hi|
            ok = observed.fetch(k).between?(lo,hi)
            breaches << [i,t,@keys[k],observed[k]] unless ok
            code << "theorem bound#{tag}_#{k} : decide ((#{lo} : Int) <= #{state} #{k} /\\ #{state} #{k} <= (#{hi} : Int)) = #{ok} := by decide +kernel\n"
          end
        end
        raise ArgumentError unless violations == run.fetch("violations")
      end
      raise ArgumentError unless breaches == result.fetch("bound_violations")
      code
    end
  end
end
