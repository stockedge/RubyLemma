# frozen_string_literal: true

module RailsFormal
  module GenWalPlan
    Branch = Struct.new(:guard,:yes,:no)

    private

    def parse_steps(ops,depth=0)
      raise ArgumentError unless Array === ops && depth <= 8 && ops.size <= 64
      ops.map do |op|
        raise ArgumentError unless Array === op && (@remaining -= 1) >= 0
        if op.first == "db_if"
          raise ArgumentError unless op.size == 4
          @branching = true
          Branch.new(GenWalGuard.new(@keys,op[1]),parse_steps(op[2],depth+1),parse_steps(op[3],depth+1))
        else
          raise ArgumentError unless op.size == 3 && op.first == "db_add"
          [@keys.index(op[1]) || raise(ArgumentError), integer(op[2])]
        end
      end
    end

    def simulate(ops,row)
      ops.each do |op|
        if Branch === op
          simulate(op.guard.enabled?(row) ? op.yes : op.no,row)
        else
          slot,d = op
          row[slot] = integer(row[slot]+d)
        end
      end
    end

    def apply(db,ops,trace)
      ops.each do |op|
        if Branch === op
          selected = op.guard.select(db)
          trace << selected
          apply(db,selected ? op.yes : op.no,trace)
        else
          slot,d = op
          db.execute("UPDATE cells SET v=v+? WHERE id=?",[d,slot])
          @after_write&.call
        end
      end
    end

    def batches(ops)
      ops.chunk_while { |x,y| Array === x && Array === y }
    end

    def balanced_steps?(ops,slots)
      batches(ops).all? do |batch|
        b = batch.first
        if Branch === b
          balanced_steps?(b.yes,slots) && balanced_steps?(b.no,slots)
        else
          batch.sum { |k,d| slots.fetch(k,0) * d }.zero?
        end
      end
    end

    def plan_term(ops)
      batches(ops).map do |batch|
        b = batch.first
        if Branch === b
          "(.branch (fun s => #{b.guard.lean}) #{plan_term(b.yes)} #{plan_term(b.no)})"
        else
          "(.batch [#{batch.map { |k,d| "(#{k}, #{d})" }.join(", ")}])"
        end
      end.reduce { |x,y| "(.seq #{x} #{y})" } || "(.batch [])"
    end

    def plan_lean(result)
      code = +""
      @tx.each_with_index do |ops,i|
        code << "def guard#{i} (#{@guards[i] ? "s" : "_s"} : State) : Bool := #{@guards[i]&.lean || 'true'}\n"
        code << "def plan#{i} : Plan := #{plan_term(ops)}\n"
        code << "def act#{i} (s : State) := if guard#{i} s then runPlan plan#{i} s else (s, [])\n"
        @checks.each_with_index do |(slots,_),j|
          next unless balanced_steps?(ops,slots)
          code << <<~LEAN
            theorem planSum#{i}_#{j} (s : State) : total #{lean_keys(slots)} (act#{i} s).1 = total #{lean_keys(slots)} s := by
              unfold act#{i}
              split
              next => exact plan_preserves #{lean_keys(slots)} plan#{i} (by decide +kernel) s
              next => rfl
          LEAN
        end
      end
      return code << series_lean(result) if @series
      [result,result.fetch("reverse")].each_with_index do |row,i|
        a,b = @orders[i]
        x,y = i.zero? ? %w[firstCommit secondCommit] : %w[revFirst revFinal]
        paths = row.fetch("branches")
        choices = row.fetch("decisions")
        raise ArgumentError unless Array === paths && paths.size == 2 && paths.all? { |p| Array === p && p.size <= 64 }
        raise ArgumentError unless Array === choices && choices.size == 3 &&
          (choices + paths.first + paths.last).all? { |v| [true,false].include?(v) }
        code << <<~LEAN
          def #{x} := (act#{a} initial).1
          def #{y} := (act#{b} #{x}).1
          theorem decisions#{i} : [guard#{a} initial, guard#{b} initial, guard#{b} #{x}] = #{choices.inspect} := by decide +kernel
          theorem path#{i} : [(act#{a} initial).2, (act#{b} #{x}).2] = #{paths.inspect} := by decide +kernel
          theorem retry#{i} : tryPlan 1 0 guard#{b} plan#{b} #{x} = none /\\
              tryPlan 1 1 guard#{b} plan#{b} #{x} = some (act#{b} #{x}) := by
            exact plan_retry 0 guard#{b} plan#{b} #{x}
        LEAN
      end
      code
    end
  end
end
