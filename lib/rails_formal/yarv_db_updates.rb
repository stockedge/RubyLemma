# frozen_string_literal: true

module RailsFormal
  module YarvDbUpdates
    module_function

    # Each component is [retain old value?, signed constant].
    def parse(targets,sql,binds)
      table,key,id = targets.first.values_at(1,3,4)
      return unless targets.all? { |t| t.values_at(1,3,4) == [table,key,id] }
      columns = targets.map { |t| t[2] }
      return if columns.include?(key) || columns.map(&:downcase).uniq.size != columns.size
      ident = ->(s) { "(?:\"#{s}\"|#{s})" }
      tab = ident.call(table)
      m = /\AUPDATE\s+#{tab}\s+SET\s+(.+?)\s+WHERE\s+(?:#{tab}\.)?#{ident.call(key)}\s*=\s*(\?|-?\d+)\s*;?\z/i.match(sql)
      return unless m && Array === binds
      args = binds.dup
      value = ->(s) { s == "?" ? args.shift : Integer(s,10) }
      effects = {}
      m[1].split(",",-1).each do |term|
        lhs,rhs = term.strip.split(/\s*=\s*/,2)
        col = columns.find { |c| /\A#{ident.call(c)}\z/i.match?(lhs) }
        return unless col && !effects.key?(col) && rhs
        expr = /\A(?:#{ident.call(col)}\s*([+-])\s*)?(\?|-?\d+)\z/i.match(rhs)
        return unless expr && !rhs.include?("--")
        n = value.call(expr[2])
        return unless Integer === n && n.bit_length <= 63
        effects[col] = [!expr[1].nil?,expr[1] == "-" ? -n : n]
      end
      return unless value.call(m[2]).eql?(id) && args.empty?
      columns.map { |c| effects.fetch(c,[true,0]) }
    end

    def steps(traces)
      extract_steps(traces,isolated:false)
    end

    def extract_steps(traces,isolated:)
      results = []
      traces.each_value do |events|
        previous = nil
        connection = isolated ? events.first.fetch("connection") : 0
        events.each do |e|
          raise ArgumentError,"requires sequential single-connection updates" unless e.fetch("connection") == connection &&
            (isolated || e.fetch("overlap_count",0) == 0) && !%w[INSERT DELETE].include?(e["op"])
          state = e.fetch("state")
          if e["op"] == "UPDATE"
            effect = e.fetch("update")
            raise ArgumentError,"missing pre-state" unless previous && effect.size == previous.size
            predicted = effect.each_with_index.map { |(keep,n),i| (keep ? previous[i] : 0) + n }
            raise ArgumentError,"SQL model disagrees with snapshot" unless predicted == state
            results << [previous,effect,state]
          end
          previous = state unless state.empty?
        end
      end
      raise ArgumentError,"no SQL updates" if results.empty?
      results
    end

    def proof(steps,cross,bounds)
      fixed = cross.select { |key,_| bounds.fetch(key)["lower"] == bounds.fetch(key)["upper"] }
      raise ArgumentError,"no constant sum or difference" if fixed.empty?
      instances = fixed.map do |key,(i,j,_)|
        index = bounds.keys.sort.index(key)
        rule = cross.keys.index(key)
        samples = steps.map do |before,effect,after|
          a,x = effect.fetch(i)
          b,y = effect.fetch(j)
          "((#{before[i]},#{before[j]}), (#{a},#{x},#{b},#{y}), (#{after[i]},#{after[j]}))"
        end
        <<~LEAN
          def samples#{index} : List (Point × UpdatePair × Point) := [#{samples.join(", ")}]
          def rule#{index} := cellRules[#{rule}]'(by decide)
          theorem replay#{index} :
              samples#{index}.all (matchesUpdate rule#{index}) = true := by decide
          theorem preserved#{index} (s : Point) (ops : List UpdatePair)
              (initial : cellMeasure rule#{index} s = law#{index}.lo)
              (allowed : ∀ u ∈ ops, u ∈ samples#{index}.map (fun t => t.2.1)) :
              cellMeasure rule#{index} (ops.foldl applyUpdate s) = law#{index}.lo :=
            preserveSequence rule#{index} samples#{index} replay#{index} s ops initial allowed
        LEAN
      end
      <<~LEAN

        abbrev Point := Int × Int
        abbrev UpdatePair := Bool × Int × Bool × Int
        def cellMeasure (r : CellRule) (s : Point) : Int :=
          if r.2.2.1 then s.1 + s.2 else s.1 - s.2
        def applyUpdate (s : Point) (u : UpdatePair) : Point :=
          ((if u.1 then s.1 else 0) + u.2.1,
           (if u.2.2.1 then s.2 else 0) + u.2.2.2)
        def matchesUpdate (r : CellRule) (t : Point × UpdatePair × Point) : Bool :=
          let u := t.2.1
          decide (applyUpdate t.1 u = t.2.2 ∧ r.2.2.2.lo = r.2.2.2.hi ∧
            u.1 = u.2.2.1 ∧ cellMeasure r (u.2.1,u.2.2.2) = (if u.1 then 0 else r.2.2.2.lo))

        theorem preserveSequence (r : CellRule) (samples : List (Point × UpdatePair × Point))
            (checked : samples.all (matchesUpdate r) = true) (s : Point) (ops : List UpdatePair)
            (initial : cellMeasure r s = r.2.2.2.lo)
            (allowed : ∀ u ∈ ops, u ∈ samples.map (fun t => t.2.1)) :
            cellMeasure r (ops.foldl applyUpdate s) = r.2.2.2.lo := by
          induction ops generalizing s with
          | nil => exact initial
          | cons u rest ih =>
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (allowed u (by simp))
            have ok := List.all_eq_true.mp checked t ht
            simp only [matchesUpdate, decide_eq_true_eq] at ok
            obtain ⟨_, _, same, offset⟩ := ok
            apply ih (applyUpdate s t.2.1)
            · cases op : r.2.2.1 <;> cases keep : t.2.1.1 <;>
                simp [cellMeasure, applyUpdate, op, ← same, keep] at initial offset ⊢ <;> omega
            · exact fun v hv => allowed v (List.mem_cons_of_mem _ hv)

        #{instances.join("\n")}
      LEAN
    end
  end
end
