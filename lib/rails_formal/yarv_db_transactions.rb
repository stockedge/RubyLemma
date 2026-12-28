# frozen_string_literal: true

module RailsFormal
  module YarvDbTransactions
    module_function

    # W127 supplies the ordered update list and checks its connection and effects.
    def blocks(traces,steps)
      index = 0
      blocks = []
      traces.each_value do |events|
        current = start = nil
        names = {}
        frames = []
        implicit = pending = false
        updates = []
        events.each do |event|
          state = event.fetch("state")
          op = event.fetch("op")
          if op == "IMPLICIT_START" || op.end_with?("SAVEPOINT","ROLLBACK_TO","RELEASE")
            name = event.fetch("savepoint")
            raise ArgumentError,"missing savepoint name" unless String === name && !name.empty?
            names[name] ||= names.size
            id = names.fetch(name)
          end
          if pending
            case op
            when "DEFER_SAVEPOINT","DEFER_RELEASE","DEFER_ROLLBACK_TO"
              raise ArgumentError,"premature state" unless state == []
              adjust(frames,op.delete_prefix("DEFER_"),id)
              pending = implicit = false if implicit && frames.empty?
              next
            when "ACQUIRE","EMPTY_COMMIT","EMPTY_ROLLBACK"
              raise ArgumentError,"invalid acquisition" if state.empty? || (current && current != state)
              pending = false
              if op == "ACQUIRE"
                start = state
                updates << ["PIN",frames.dup,state]
              else
                blocks << [state,[],op == "EMPTY_COMMIT",state]
                implicit = false
                frames.clear
              end
              current = state
              next
            else
              raise ArgumentError,"missing acquisition"
            end
          end
          case op
          when "DEFER","IMPLICIT_START"
            raise ArgumentError,"invalid pending start" if start || state != []
            pending = true
            implicit = op == "IMPLICIT_START"
            frames.unshift(id) if implicit
            next
          when "observe"
            raise ArgumentError,"unmodeled state change" if current && current != state
          when "BEGIN"
            raise ArgumentError,"invalid transaction start" if start || (current && current != state)
            start = state
          when "UPDATE"
            raise ArgumentError,"expected explicit transaction" unless start
            before,_,after = steps.fetch(index)
            raise ArgumentError,"unbound update" unless before == current && after == state
            updates << index
            index += 1
          when "SAVEPOINT","ROLLBACK_TO","RELEASE"
            raise ArgumentError,"savepoint outside explicit transaction" unless start
            adjust(frames,op,id)
            updates << [op,id,state]
            if implicit && frames.empty?
              blocks << [start,updates,true,state]
              implicit = false
              start = nil
              updates = []
            end
          when "COMMIT","ROLLBACK"
            raise ArgumentError,"missing transaction start" unless start
            blocks << [start,updates,event["op"] == "COMMIT",state]
            implicit = false
            frames.clear
            start = nil
            updates = []
          else
            raise ArgumentError,"unsupported transaction event"
          end
          current = state
        end
        raise ArgumentError,"open transaction" if start || pending
      end
      raise ArgumentError,"incomplete transactions" if blocks.empty? || index != steps.size
      blocks
    end

    # Newest frame first, as in DbHistory.Pending.pin.
    def adjust(frames,op,id)
      if op == "SAVEPOINT"
        frames.unshift(id)
      else
        pos = frames.index(id)
        raise ArgumentError,"unknown savepoint" unless pos
        frames.shift(pos + (op == "RELEASE" ? 1 : 0))
      end
    end

    def proof(blocks,cross,bounds)
      proofs = cross.filter_map do |key,(i,j,_)|
        next unless bounds.fetch(key)["lower"] == bounds.fetch(key)["upper"]
        n = bounds.keys.sort.index(key)
        cases = blocks.map do |start,indices,commit,finish|
          actions = indices.map do |item|
            next ".write #{item}" if Integer === item
            op,id,state = item
            next ".pin #{JSON.generate(id)}" if op == "PIN"
            action = {"SAVEPOINT"=>"save","ROLLBACK_TO"=>"undo","RELEASE"=>"release"}.fetch(op)
            ".#{action} #{id} (#{state[i]},#{state[j]})"
          end
          "((#{start[i]},#{start[j]}),[#{actions.join(', ')}],#{commit},(#{finish[i]},#{finish[j]}))"
        end
        <<~LEAN
          def recordedTx#{n} : List NestedRecord := [#{cases.join(", ")}]
          theorem txReplay#{n} : recordedTx#{n}.all (nestedMatches samples#{n}) = true := by decide
          theorem nestedPreserved#{n} (s : Point) (txs : List TxBlock)
              (initial : cellMeasure rule#{n} s = law#{n}.lo)
              (valid : ∀ b ∈ txs, ∃ t, compileTx samples#{n} t = some b) :
              cellMeasure rule#{n} (txs.foldl settle s) = law#{n}.lo :=
            preserveNested rule#{n} samples#{n} replay#{n} s txs initial valid
          theorem txPreserved#{n} (s : Point) (txs : List TxBlock)
              (initial : cellMeasure rule#{n} s = law#{n}.lo)
              (allowed : ∀ tx ∈ txs, ∀ u ∈ tx.2, u ∈ samples#{n}.map (fun t => t.2.1)) :
              cellMeasure rule#{n} (txs.foldl settle s) = law#{n}.lo :=
            preserveTransactions rule#{n} samples#{n} replay#{n} s txs initial allowed
        LEAN
      end
      <<~LEAN

        abbrev TxBlock := Bool × List UpdatePair
        abbrev TxRecord := Point × List Nat × Bool × Point
        def settle (s : Point) (tx : TxBlock) : Point :=
          if tx.1 then tx.2.foldl applyUpdate s else s

        theorem rollbackRestores (s : Point) (ops : List UpdatePair) :
            settle s (false,ops) = s := by rfl

        def txMatches (samples : List (Point × UpdatePair × Point)) (t : TxRecord) : Bool :=
          let replay := t.2.1.foldl (fun current i => do
            let s ← current
            let (before,u,after) ← samples[i]?
            guard (s == before && applyUpdate s u == after)
            pure after) (some t.1)
          match replay with
          | none => false
          | some finalState =>
            let ops := t.2.1.filterMap fun i => samples[i]?.map (fun v => v.2.1)
            ops.length == t.2.1.length && ops.foldl applyUpdate t.1 == finalState &&
              settle t.1 (t.2.2.1, ops) == t.2.2.2

        theorem preserveTransactions (r : CellRule) (samples : List (Point × UpdatePair × Point))
            (checked : samples.all (matchesUpdate r) = true) (s : Point) (txs : List TxBlock)
            (initial : cellMeasure r s = r.2.2.2.lo)
            (allowed : ∀ tx ∈ txs, ∀ u ∈ tx.2, u ∈ samples.map (fun t => t.2.1)) :
            cellMeasure r (txs.foldl settle s) = r.2.2.2.lo := by
          induction txs generalizing s with
          | nil => exact initial
          | cons tx rest ih =>
            apply ih (settle s tx)
            · unfold settle
              split
              · exact preserveSequence r samples checked s tx.2 initial (allowed tx (by simp))
              · exact initial
            · exact fun v hv => allowed v (List.mem_cons_of_mem _ hv)

        inductive TxAction where
          | pin (names : List Nat)
          | write (i : Nat)
          | save (name : Nat) (expected : Point)
          | undo (name : Nat) (expected : Point)
          | release (name : Nat) (expected : Point)
        abbrev NestedRecord := Point × List TxAction × Bool × Point
        abbrev TxStack := List Nat × List (Nat × List Nat)
        abbrev TxSamples := List (Point × UpdatePair × Point)

        def nestedStep (samples : TxSamples) (start : Point) (st : TxStack)
            (a : TxAction) : Option TxStack := do
          let (ids,frames) := st
          let (next,stack,expected) ← match a with
            | .pin names => do
              guard (ids.isEmpty && frames.isEmpty)
              pure ([],names.map (fun n => (n,[])),start)
            | .write i => do
              let t ← samples[i]?
              pure (ids ++ [i],frames,t.2.2)
            | .save n p => some (ids,(n,ids)::frames,p)
            | .undo n p => do
              let found := frames.dropWhile (fun f => f.1 != n)
              let f ← found.head?
              pure (f.2,found,p)
            | .release n p => do
              let found := frames.dropWhile (fun f => f.1 != n)
              guard (!found.isEmpty)
              pure (ids,found.tail,p)
          guard (txMatches samples (start,next,true,expected))
          pure (next,stack)

        theorem pinAtAcquisition (samples : TxSamples) (start : Point) (names : List Nat) :
            nestedStep samples start ([],[]) (.pin names) =
              some ([],names.map (fun n => (n,[]))) := by
          simp [nestedStep, txMatches, settle, guard]

        def compileTx (samples : TxSamples) (t : NestedRecord) : Option TxBlock := do
          let (ids,_) ← t.2.1.foldlM (nestedStep samples t.1) ([],[])
          guard (txMatches samples (t.1,ids,t.2.2))
          pure (t.2.2.1,ids.filterMap fun i => samples[i]?.map (fun v => v.2.1))

        def nestedMatches (samples : TxSamples) (t : NestedRecord) : Bool :=
          (compileTx samples t).isSome

        theorem preserveNested (r : CellRule) (samples : TxSamples)
            (checked : samples.all (matchesUpdate r) = true) (s : Point) (txs : List TxBlock)
            (initial : cellMeasure r s = r.2.2.2.lo)
            (valid : ∀ b ∈ txs, ∃ t, compileTx samples t = some b) :
            cellMeasure r (txs.foldl settle s) = r.2.2.2.lo := by
          apply preserveTransactions r samples checked s txs initial
          intro b hb u hu
          obtain ⟨t, ht⟩ := valid b hb
          unfold compileTx at ht
          cases h : t.2.1.foldlM (nestedStep samples t.1) ([],[]) with
          | none => simp [h] at ht
          | some v =>
            simp [h, guard] at ht
            split at ht
            case isFalse => contradiction
            simp at ht
            subst b
            obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hu
            obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
            exact List.mem_map.mpr ⟨v, List.mem_of_getElem? hv, rfl⟩

        #{proofs.join("\n")}
      LEAN
    end
  end
end
