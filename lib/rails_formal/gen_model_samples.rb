# frozen_string_literal: true
require_relative "gen_nested_law"

module RailsFormal
  module GenModelSamples
    module_function

    def axis_boundary(body,captures,axis)
      axis_boundaries(body,captures,axis).first
    end

    # Follow known comparisons through loops within the instruction budget.
    # Explore unknown forward edges separately. A path can suggest a probe even
    # when unreachable. Only evaluating the full model supplies its label.
    def axis_boundaries(body,captures,axis)
      code = body.fetch(13)
      labels = {}
      code.each_with_index { |ins,i| labels[ins] = i if Symbol === ins && ins.to_s.start_with?("label_") }
      locals = {body.fetch(10).length+2=>[axis.zero? ? 1 : 0,0]}
      pending = [[0,locals,[]]]
      roots = []
      budget = 4096
      until pending.empty? || roots.size >= 64
        pc,locals,stack = pending.pop
        while pc < code.size
          return roots if (budget -= 1) < 0
          ins = code[pc]
          pc += 1
          next if Integer === ins || (Symbol === ins && (labels.key?(ins) || ins.to_s.start_with?("RUBY_EVENT_")))
          break unless Array === ins
          op,arg = ins
          case op
          when :nop then next
          when :putnil then stack << nil
          when :dup
            break if stack.empty?
            stack << stack.last
          when :pop
            break if stack.empty?
            stack.pop
          when :branchif,:branchunless,:jump
            target = labels[arg]
            break unless target
            if op == :jump
              pc = target+1
            else
              break if stack.empty?
              condition = stack.pop
              if condition == :comparison
                break if target < pc
                pending << [target+1,locals.dup,stack.dup] if pending.size < 64
              elsif !!condition == (op == :branchif)
                pc = target+1
              end
            end
          when :putobject_INT2FIX_0_ then stack << [0,0]
          when :putobject_INT2FIX_1_ then stack << [0,1]
          when :putobject
            break unless Integer === arg && arg.bit_length <= 64
            stack << [0,arg]
          when :getlocal_WC_0
            break unless locals.key?(arg)
            stack << locals.fetch(arg)
          when :getlocal_WC_1
            stack << [captures+3-arg == axis ? 1 : 0,0]
          when :setlocal_WC_0
            break if stack.empty?
            locals[arg] = stack.pop
          when :opt_plus,:opt_minus,:opt_mult,:opt_lt,:opt_le,:opt_gt,:opt_ge,:opt_eq
            break if stack.size < 2
            break unless Array === stack[-1] && Array === stack[-2]
            c,d = stack.pop
            a,b = stack.pop
            case op
            when :opt_plus then stack << [a+c,b+d]
            when :opt_minus then stack << [a-c,b-d]
            when :opt_mult
              break unless a.zero? || c.zero?
              stack << [a*d+b*c,b*d]
            else
              if a == c
                stack << case op
                         when :opt_lt then b < d
                         when :opt_le then b <= d
                         when :opt_gt then b > d
                         when :opt_ge then b >= d
                         when :opt_eq then b == d
                         end
              else
                roots << (d-b).div(a-c)
                stack << :comparison
              end
              next
            end
            break if stack.last.any? { |x| x.bit_length > 128 }
          else
            break
          end
        end
      end
      roots
    end

    def input_hints(body,captures)
      roots = [captures+1,16].min.times.flat_map { |axis| axis_boundaries(body,captures,axis) }
      literals = body.fetch(13).grep(Array).filter_map do |op,value|
        value if op == :putobject && Integer === value
      end
      (roots+literals).map(&:abs).select { |n| n.between?(2,1_000_000) }.uniq.take(16)
    end

    def base_inputs(arity)
      values = [-8,-3,-1,0,1,3,8]
      return values.repeated_permutation(arity).to_a if arity <= 2
      zero = Array.new(arity,0)
      vectors = [zero]
      [-1,1,-8,8].each do |n|
        arity.times do |i|
          vectors << zero.dup.tap { |v| v[i] = n }
          return vectors if vectors.size >= 96
        end
      end
      random = Random.new(0)
      96.times { vectors << Array.new(arity) { values.sample(random:random) } }
      vectors.uniq.take(96)
    end

    # Candidate constants guide input selection only. Labels come from Lean.
    def inputs(arity,hints = [])
      base = base_inputs(arity)
      return base if hints.empty?
      probes = []
      hints.each do |magnitude|
        arity.times do |axis|
          [magnitude,-magnitude].each do |center|
            [0,-1,1].each do |delta|
              probes << Array.new(arity,0).tap { |v| v[axis] = center + delta }
            end
          end
          break if probes.size >= 72
        end
        break if probes.size >= 72
      end
      (base.take(24) + probes + base).uniq.take(96)
    end

    # Opposite endpoint labels guarantee at least one change, even for a
    # nonmonotone predicate. Keep both endpoints of one adjacent transition.
    def boundary_samples(text,samples,interior: false)
      limit = [(96-samples.size)/2,8].min
      return [] if limit <= 0
      gaps = []
      same = []
      samples.first.first.size.times do |axis|
        groups = samples.group_by { |v,_| v.dup.tap { |p| p.delete_at(axis) } }
        groups.each_value do |rows|
          rows.sort_by { |v,_| v[axis] }.each_cons(2) do |(l,a),(r,b)|
            next if r[axis]-l[axis] <= 1
            (a == b ? same : gaps) << [axis,l,r,a]
          end
        end
        break if gaps.size >= limit
      end
      gaps = gaps.first(limit)
      same = same.sort_by { |axis,l,r,_| l[axis]-r[axis] }.take((limit-gaps.size)/2)
      return [] if gaps.empty? && same.empty?
      calls = gaps.each_with_index.map do |(axis,l,r,a),i|
        args = l.each_with_index.map { |v,j| j == axis ? "z" : "(#{v})" }.join(" ")
        "  findModelEdge (fun z => nestedModel #{args}) #{i} #{a} 24 (#{l[axis]}) (#{r[axis]})"
      end
      same.each_with_index do |(axis,l,r,a),i|
        args = l.each_with_index.map { |v,j| j == axis ? "z" : "(#{v})" }.join(" ")
        calls << "  scanModelGap (fun z => nestedModel #{args}) #{i} #{a} (#{l[axis]}) (#{r[axis]})"
      end
      query = <<~LEAN
        def scanModelGap (f : Int -> Option Bool) (idx : Nat) (label : Bool) (lo hi : Int) : IO Unit := do
          if f lo != some label || f hi != some label then return
          let width := (hi - lo).toNat
          let mut found := 0
          let budget := #{interior ? 2176 : 256}
          let mut previous := lo
          let mut last := label
          for i in [:min budget width] do
            let x := if width <= budget || i < 128 then lo + i
              else if i < 256 then hi - 256 + i
              else
                let offset := i - 256
                let start := ((width - 256) * (2 * (offset / 128) + 1)) / 30
                lo + 64 + start + offset % 128
            let some a := (if x == previous then some last else f x) | return
            let some b := f (x+1) | return
            previous := x+1
            last := b
            if a != b then
              IO.println s!"CHANGE {idx} {x} {a}"
              found := found+1
              if found == 2 then break
          IO.println s!"SCANNED {idx}"
        def findModelEdge (f : Int -> Option Bool) (idx : Nat) (left : Bool) :
            Nat -> Int -> Int -> IO Unit
          | 0, _, _ => pure ()
          | fuel+1, lo, hi => do
            if hi - lo == 1 then
              if f lo == some left && f hi == some (!left) then
                IO.println s!"EDGE {idx} {lo}"
            else
              let mid := lo + (hi - lo) / 2
              if let some b := f mid then
                if b == left then findModelEdge f idx left fuel mid hi
                else findModelEdge f idx left fuel lo mid
        #eval do
        #{calls.join("\n")}
      LEAN
      out,_,status,timeout = Gen05.run_lean(text + "\n" + query)
      return nil unless status&.success? && !timeout
      edges = out.scan(/^EDGE (\d+) (-?\d+)\r?$/)
      return nil unless edges.map(&:first) == gaps.each_index.map(&:to_s)
      return nil unless out.scan(/^SCANNED (\d+)\r?$/).flatten == same.each_index.map(&:to_s)
      changes = out.scan(/^CHANGE (\d+) (-?\d+) (true|false)\r?$/)
      return nil if changes.size > 2*same.size
      changes.each do |id,value,label|
        gap = same[id.to_i]
        return nil unless gap
        edges << [gaps.size.to_s,value]
        gaps << [*gap.first(3),label=="true"]
      end
      edges.flat_map do |id,value|
        axis,l,r,a = gaps.fetch(id.to_i)
        x = value.to_i
        return nil unless l[axis] <= x && x < r[axis]
        [[l.dup.tap { |v| v[axis] = x },a],[l.dup.tap { |v| v[axis] = x+1 },!a]]
      end.uniq
    end

    def infer(row,text,dir,id,&proposal)
      arity = row.fetch("captures").size+1
      vectors = inputs(arity,row.fetch("model_input_hints",[]))
      calls = vectors.map { |v| "nestedModel " + v.map { |x| "(#{x})" }.join(" ") }
      query = <<~LEAN
        #eval ([#{calls.join(", ")}] : List (Option Bool)).zipIdx.forM fun (v,i) => do
          if let some b := v then IO.println s!"MODEL {i} {b}"
      LEAN
      out,_,status,timeout = Gen05.run_lean(text + "\n" + query)
      return {"status"=>"blocked"} unless status
      answers = out.scan(/^MODEL (\d+) (true|false)\r?$/)
      unless status.success? && !timeout && answers.map(&:first) == vectors.each_index.map(&:to_s)
        return {"status"=>"unknown","reason"=>"incomplete_model_evaluation"}
      end
      samples = vectors.zip(answers.map { |_,b| b=="true" })
      edges = boundary_samples(text,samples,interior: true)
      return {"status"=>"unknown","reason"=>"incomplete_boundary_evaluation"} unless edges
      samples |= edges
      row["model_samples"] = samples
      GenNestedLaw.refine(text,samples,arity,dir,"model_#{id}",&proposal)
    end

    def cover(rows,certificates,dir,&proposal)
      statuses = rows.each_with_index.map do |row,id|
        next row["status"] unless row["status"] == "proved"
        # Incomplete observations are not an unexecuted definition.
        next "unknown" if row.dig("observation_check","reason") == "incomplete_returns"
        if row.key?("samples")
          next "unknown" unless row.dig("observation_check","status") == "proved"
          row["law"] = GenNestedLaw.refine(certificates.fetch(id),row["samples"],row.fetch("captures").size+1,dir,id,&proposal)
          row["law"]["status"]
        else
          row["model_law"] = infer(row,certificates.fetch(id),dir,id,&proposal)
          row["model_law"]["status"]
        end
      end
      return "blocked" if statuses.include?("blocked")
      !statuses.empty? && statuses.all?("proved") ? "proved" : "unknown"
    end
  end
end
