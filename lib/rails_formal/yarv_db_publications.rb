# frozen_string_literal: true
require_relative "yarv_db_transactions"

module RailsFormal
  module YarvDbPublications
    module_function

    # Called only after DbHistory.isolated has checked the complete trace,
    # including read-only snapshots and each writer's version at first write.
    def writers(traces,intervals={})
      streams = {}
      groups = []
      traces.each do |example,events|
        spans = intervals.fetch(example,[])
        unless spans.size == events.first.fetch("overlap_count",0) && spans.size != 1
          raise ArgumentError,"unbound SQL overlap evidence"
        end
        active = {}
        group = []
        events.each_with_index do |e,index|
          raise ArgumentError,"misplaced interval count" if index > 0 && e.key?("overlap_count")
          id = e.fetch("connection")
          op = e.fetch("op")
          if %w[BEGIN DEFER IMPLICIT_START].include?(op)
            raise ArgumentError,"nested transaction start" if active.key?(id)
            active[id] = {events:[],frames:[],implicit:op == "IMPLICIT_START"}
          end
          next if op == "observe" && !active.key?(id)
          tx = active.fetch(id)
          tx[:events] << e
          close = %w[COMMIT ROLLBACK EMPTY_COMMIT EMPTY_ROLLBACK].include?(op)
          case op
          when "IMPLICIT_START"
            tx[:frames].push(e.fetch("savepoint"))
          when "SAVEPOINT","DEFER_SAVEPOINT","RELEASE","DEFER_RELEASE","ROLLBACK_TO","DEFER_ROLLBACK_TO"
            YarvDbTransactions.adjust(tx[:frames],op.delete_prefix("DEFER_"),e.fetch("savepoint"))
            close = tx[:implicit] && tx[:frames].empty?
          when "UPDATE"
            tx[:writes] = true
          when "BEGIN","DEFER","ACQUIRE","observe","COMMIT","ROLLBACK","EMPTY_COMMIT","EMPTY_ROLLBACK"
            # No frame or write-set change.
          else
            raise ArgumentError,"unsupported transaction event"
          end
          next unless close
          active.delete(id)
          next unless tx[:writes]
          group << streams.size
          streams[[example,streams.size]] = tx[:events]
        end
        raise ArgumentError,"open connection transaction" unless active.empty?
        groups << group unless group.empty?
      end
      [streams,groups]
    end

    # DbHistory.checkOverlaps separately checks read classification, prior
    # snapshots and event clocks. Here require strict order even for writes
    # nested on the same fiber, which are not independent publication slots.
    def interval_proof(intervals)
      windows = intervals.values.reject(&:empty?).map do |spans|
        data = spans.map do |s|
          first,last,read = s.fetch_values("start","stop","read")
          raise ArgumentError unless Integer === first && Integer === last && first >= 0 &&
            last > first && (true.equal?(read) || false.equal?(read))
          "(#{first},#{last},#{read})"
        end
        "[#{data.join(',')}]"
      end
      return "" if windows.empty?
      <<~LEAN

        abbrev SqlWindow := Nat × Nat × Bool
        def sqlWindows : List (List SqlWindow) := [#{windows.join(",")}]
        def writeWindows (xs : List SqlWindow) := xs.filter fun x => !x.2.2
        def strictlyOrdered : List SqlWindow → Bool
          | [] => true
          | x :: xs => xs.all (fun y => decide (x.2.1 < y.1)) && strictlyOrdered xs
        theorem checkedWriteOrder :
            sqlWindows.all (fun xs => strictlyOrdered (writeWindows xs)) = true := by decide
        theorem writesDisjoint (xs : List SqlWindow) (h : xs ∈ sqlWindows) :
            (writeWindows xs).Pairwise (fun x y => x.2.1 < y.1) := by
          have ok : strictlyOrdered (writeWindows xs) = true :=
            List.all_eq_true.mp checkedWriteOrder xs h
          generalize writeWindows xs = ws at ok ⊢
          induction ws with
          | nil => exact .nil
          | cons x rest ih =>
            simp only [strictlyOrdered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
            exact .cons ok.1 (ih ok.2)
      LEAN
    end

    def proof(groups,cross,bounds)
      instances = cross.keys.filter_map do |key|
        next unless bounds.fetch(key)["lower"] == bounds.fetch(key)["upper"]
        n = bounds.keys.sort.index(key)
        timelines = groups.map do |group|
          "[" + group.map { |i| "recordedTx#{n}[#{i}]'(by decide)" }.join(",") + "]"
        end
        <<~LEAN
          def timelines#{n} : List (List NestedRecord) := [#{timelines.join(",")}]
          theorem writerChain#{n} :
              timelines#{n}.all (chainOK samples#{n}) = true := by decide
          theorem published#{n} (s final : Point) (txs : List NestedRecord)
              (initial : cellMeasure rule#{n} s = law#{n}.lo)
              (ok : publishAll samples#{n} s txs = some final) :
              cellMeasure rule#{n} final = law#{n}.lo :=
            publishPreserves rule#{n} samples#{n} replay#{n} s final txs initial ok
        LEAN
      end
      <<~LEAN

        def publishAll (samples : TxSamples) (s : Point) : List NestedRecord → Option Point
          | [] => some s
          | t :: rest =>
            match compileTx samples t with
            | none => none
            | some b =>
              if t.1 = s ∧ settle s b = t.2.2.2 then
                publishAll samples (settle s b) rest
              else none

        def chainOK (samples : TxSamples) : List NestedRecord → Bool
          | [] => false
          | t :: rest => (publishAll samples t.1 (t :: rest)).isSome

        theorem publishPreserves (r : CellRule) (samples : TxSamples)
            (checked : samples.all (matchesUpdate r) = true)
            (s final : Point) (txs : List NestedRecord)
            (initial : cellMeasure r s = r.2.2.2.lo)
            (ok : publishAll samples s txs = some final) :
            cellMeasure r final = r.2.2.2.lo := by
          induction txs generalizing s with
          | nil =>
            simp [publishAll] at ok
            exact ok ▸ initial
          | cons t rest ih =>
            rw [publishAll] at ok
            cases h : compileTx samples t with
            | none => simp [h] at ok
            | some b =>
              rw [h] at ok
              simp only at ok
              split at ok
              · apply ih (settle s b) _ ok
                apply preserveNested r samples checked s [b] initial
                intro u hu
                simp only [List.mem_singleton] at hu
                exact ⟨t,hu.symm ▸ h⟩
              · contradiction

        #{instances.join("\n")}
      LEAN
    end
  end
end
