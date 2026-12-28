# frozen_string_literal: true

module RailsFormal
  # Decode only the argument slice between the implicit receiver and eval.
  # Collapse a comparison after checking both loads, their node IDs and slots.
  class YarvEvalBranch
    COMPARISONS = {opt_lt: :<,opt_le: :<=,opt_gt: :>,opt_ge: :>=,opt_eq: :==,opt_neq: :!=}.freeze

    def initialize(outer,atoms,subjects={},patterns={},guarded={})
      @guarded = guarded
      @outer,@atoms = outer,atoms
      @subjects,@patterns = subjects,patterns
      @tables = []
    end

    def check(ok)
      throw :unsupported_branch unless ok
    end

    def load_matches?(op,node)
      case node
      when Prism::IntegerNode
        op == [:putobject,node.value] ||
          (node.value == 0 && op == [:putobject_INT2FIX_0_]) ||
          (node.value == 1 && op == [:putobject_INT2FIX_1_])
      when Prism::LocalVariableReadNode
        d = node.depth
        table = @outer.fetch(d)
        slot = table.length + 2 - table.index(node.name)
        op == [:getlocal,slot,d] || (d < 2 && op == [:"getlocal_WC_#{d}",slot])
      end
    end

    def operand(op)
      name,arg,depth = op
      case name
      when :getlocal_WC_0 then ".get 0 #{arg}"
      when :getlocal_WC_1 then ".get 1 #{arg}"
      when :getlocal then ".get #{depth} #{arg}"
      when :putobject_INT2FIX_0_ then ".push 0"
      when :putobject_INT2FIX_1_ then ".push 1"
      when :putobject then ".push (#{arg})"
      else throw :unsupported_branch
      end
    end

    ARITHMETIC = {opt_plus: [:+,".add"],opt_minus: [:-,".sub"],opt_mult: [:*,".mul"]}.freeze

    # Walk backwards from the actual comparison. Each opcode must correspond
    # to the source node at that point in postfix order, including both loads.
    def decode_integer(ops,ids,pc,node,reverse,denominators = {})
      while Prism::ParenthesesNode === node
        check(Prism::StatementsNode === node.body && node.body.body.one?)
        node = node.body.body.first
      end
      check(pc >= 0 && ids[pc] == node.node_id)
      op = ops.fetch(pc)
      if Prism::CallNode === node
        if %i[succ next pred].include?(node.name)
          opcode = node.name == :succ ? :opt_succ : :opt_send_without_block
          check(!node.arguments && !node.block && !node.safe_navigation? &&
            op.eql?([opcode,{mid:node.name,flag:16,orig_argc:0}]))
          reverse << ".step .#{node.name}"
          return decode_integer(ops,ids,pc-1,node.receiver,reverse,denominators)
        end
        if %i[+@ -@ abs magnitude ~].include?(node.name)
          check(!node.arguments && !node.block && !node.safe_navigation? &&
            op.eql?([:opt_send_without_block,{mid:node.name,flag:16,orig_argc:0}]))
          if node.name == :~
            reverse << ".step .pred" << ".negate"
          else
            reverse << {:-@ => ".negate", :+@ => ".positive", abs:".magnitude", magnitude:".magnitude"}.fetch(node.name)
          end
          return decode_integer(ops,ids,pc-1,node.receiver,reverse,denominators)
        end
        if %i[/ % div modulo].include?(node.name)
          opcode = {:/ => :opt_div, :% => :opt_mod}.fetch(node.name,:opt_send_without_block)
          args = node.arguments&.arguments
          check(!node.block && !node.safe_navigation? && args&.one? &&
            ((Prism::IntegerNode === args.first && !args.first.value.zero?) ||
             denominators.key?(args.first.node_id)))
          check(op.eql?([opcode,{mid:node.name,flag:16,orig_argc:1}]))
          term = %i[/ div].include?(node.name) ? ".floorDiv" : ".floorMod"
        else
          mid,term = ARITHMETIC.fetch(op.first)
          check(mid == node.name && op.eql?([op.first,{mid:mid,flag:16,orig_argc:1}]))
        end
        reverse << term
        pc = decode_integer(ops,ids,pc-1,node.arguments.arguments.first,reverse,denominators)
        decode_integer(ops,ids,pc,node.receiver,reverse,denominators)
      else
        check(load_matches?(op,node))
        reverse << operand(op)
        pc-1
      end
    end

    PREDICATES = {
      zero?: [".push 0",".cmp .eq"],negative?: [".push 0",".cmp .lt"],positive?: [".push 0",".cmp .gt"],
      even?: [".modTwo",".push 0",".cmp .eq"],odd?: [".modTwo",".push 1",".cmp .eq"]
    }.freeze

    def comparison_programs(ops,ids)
      starts = {}
      ops.each_with_index do |(op,*info),pc|
        next unless (entry = @atoms[ids[pc]])
        node = entry.first
        denominators = @guarded.dig(node.node_id,1) || {}
        if op == :opt_send_without_block && Prism::CallNode === node && (steps = PREDICATES[node.name])
          check(node.receiver && !node.arguments && !node.block && !node.safe_navigation?)
          check(info.eql?([{mid:node.name,flag:16,orig_argc:0}]))
          reverse = steps.reverse
          start = decode_integer(ops,ids,pc-1,node.receiver,reverse,denominators)+1
          check(!starts.key?(start))
          starts[start] = [node,reverse.reverse,pc-start+1]
          next
        end
        if op == :opt_send_without_block && Prism::CallNode === node && %i[eql? ===].include?(node.name)
          check(node.receiver && !node.block && !node.safe_navigation? && node.arguments&.arguments&.one?)
          comparison = :opt_eq
        else
          next unless COMPARISONS.key?(op)
          check(Prism::CallNode === node && COMPARISONS[op] == node.name)
          comparison = op
        end
        mids = op == :opt_neq ? [:==,:!=] : [node.name]
        check(info.eql?(mids.map { |m| {mid:m,flag:16,orig_argc:1} }))
        reverse = [".cmp .#{comparison.to_s.delete_prefix('opt_')}"]
        before = decode_integer(ops,ids,pc-1,node.arguments.arguments.first,reverse,denominators)
        start = decode_integer(ops,ids,before,node.receiver,reverse,denominators)+1
        check(!starts.key?(start))
        # One Ruby call can lower to several operand instructions.
        starts[start] = [node,reverse.reverse,pc-start+1]
      end
      starts
    end

    def frame_term(types)
      frames = @outer.each_with_index.map do |table,d|
        cells = table.each_index.map do |i|
          name = "x#{d}_#{i}"
          types[name] ? "some (.#{types[name].downcase} #{name})" : "none"
        end
        "[#{cells.join(',')}]"
      end
      "[#{frames.join(',')}]"
    end

    def integer_literal(op)
      return 0 if op == [:putobject_INT2FIX_0_]
      return 1 if op == [:putobject_INT2FIX_1_]
      check(op.first == :putobject && Integer === op[1])
      op[1]
    end

    # Only use the linear fallback when the fast dispatch table has the
    # same first target for every key and the same default target.
    def dispatch(ops,labels,pc)
      _,pairs,otherwise = ops.fetch(pc)
      check(Array === pairs && pairs.size.even?)
      tests = []
      pos = pc+1
      # Find the end of the fallback independently of the jump table.
      until ops.fetch(pos) == [:pop]
        key = integer_literal(ops.fetch(pos))
        check(ops[pos+1] == [:topn,1])
        check(ops[pos+2] == [:opt_send_without_block,{mid: :===,flag:20,orig_argc:1}])
        branch = ops.fetch(pos+3)
        check(branch.first == :branchif)
        tests << [key,labels.fetch(branch[1])]
        pos += 4
      end
      table = pairs.each_slice(2).map do |key,target|
        check(Integer === key)
        [key,labels.fetch(target)]
      end
      check(pos == labels.fetch(otherwise) && !tests.empty?)
      check(table.size == table.to_h.size && table.to_h == tests.reverse.to_h)
      @tables << [table,labels.fetch(otherwise),tests,pos,pc+1]
    end

    def dispatch_proofs
      return "" if @tables.empty?
      proof = "\n" + GenAudit.base("EvalDispatch")
      @tables.each_with_index do |(table,miss,tests,fallthrough),i|
        fast,slow = [table,tests].map do |entries|
          "[" + entries.map { |key,target| "(#{key},#{target})" }.join(",") + "]"
        end
        proof << <<~LEAN

          def dispatch#{i} : EvalDispatch.Dispatch := ⟨#{fast},#{miss},#{slow},#{fallthrough}⟩
          theorem dispatchAgreement#{i} (x : Int) :
              EvalDispatch.fast dispatch#{i} x = EvalDispatch.slow dispatch#{i} x :=
            EvalDispatch.sound dispatch#{i} (by decide) x
        LEAN
      end
      proof
    end

    def relocation_proofs(bs)
      return "" if @tables.empty?
      proof = <<~LEAN

        def rawStarts : List Nat := [#{@positions.keys.join(',')}]
        def branchFlow := fun (op : EvalBranch.Op) =>
          match op with
          | .caseTest _ _ _ => EvalDispatch.Flow.test
          | .branch true dest => .branch dest
          | .pop => .pop
          | _ => .other
        def projectedCode (#{bs} : Bool) := (branchCode #{bs}).map branchFlow

        theorem popBoundary (code : List EvalBranch.Op) (pc raw fuel id : Nat)
            (s : List EvalBranch.Value) (seen : List Nat)
            (h : EvalDispatch.lands rawStarts (code.map branchFlow) raw pc = true) :
            rawStarts[pc+1]? = some (raw+1) ∧
            EvalBranch.run code (fuel+1) pc (.subject id::s) seen =
              EvalBranch.run code fuel (pc+1) s seen := by
          simp only [EvalDispatch.lands,Bool.and_eq_true,List.getElem?_map] at h
          refine ⟨eq_of_beq h.1.2, ?_⟩
          have hp : code[pc]? = some .pop := by
            have test := h.2
            cases e : code[pc]? with
            | none => rw [e] at test; contradiction
            | some op =>
              rw [e] at test
              cases op <;> first | rfl | contradiction | skip
              rename_i polarity target
              cases polarity <;> contradiction
          simp only [EvalBranch.run,EvalBranch.step,hp]
      LEAN
      @tables.each_with_index do |(_,_,_,_,raw),i|
        pc = @positions.fetch(raw)
        subject = @dispatch_subjects.fetch(raw)
        proof << <<~LEAN
          theorem relocatedDispatch#{i} (#{bs} : Bool) (x : Int) :
              EvalDispatch.lands rawStarts (projectedCode #{bs}) (EvalDispatch.fast dispatch#{i} x)
                (EvalDispatch.route (projectedCode #{bs}) x #{pc} dispatch#{i}.tests) = true :=
            EvalDispatch.relocated dispatch#{i} rawStarts (projectedCode #{bs}) #{pc} #{raw}
              (by decide) (by rfl) x
          theorem dispatchStack#{i} (#{bs} : Bool) (x : Int) (fuel : Nat)
              (s : List EvalBranch.Value) (seen : List Nat) :
              let tail := s.map EvalDispatch.Cell.saved
              let dest := EvalDispatch.fast dispatch#{i} x
              let pc := EvalDispatch.route (projectedCode #{bs}) x #{pc} dispatch#{i}.tests
              EvalDispatch.fastRun dispatch#{i} (.key x::tail) = some (dest+1,tail) ∧
              EvalDispatch.fallbackRun dispatch#{i}.fallthrough dispatch#{i}.tests (.key x::tail) =
                some (dest+1,tail) ∧
              rawStarts[pc+1]? = some (dest+1) ∧
              EvalBranch.run (branchCode #{bs}) (fuel+1) pc (.subject #{subject}::s) seen =
                EvalBranch.run (branchCode #{bs}) fuel (pc+1) s seen := by
            have hs := EvalDispatch.stackAgreement dispatch#{i} (by decide) x (s.map EvalDispatch.Cell.saved)
            exact ⟨hs.1,hs.2,popBoundary _ _ _ _ _ _ _ (relocatedDispatch#{i} #{bs} x)⟩
        LEAN
      end
      proof
    end

    def dispatch_paths(bs,values,params,args)
      @tables.each_with_index.map do |(_,_,tests,fallthrough,raw),i|
        id = @dispatch_subjects.fetch(raw)
        node = @subjects.fetch(id)
        x = if Prism::IntegerNode === node
          "(#{node.value} : Int)"
        else
          "x#{node.depth}_#{@outer.fetch(node.depth).index(node.name)}"
        end
        pc = @positions.fetch(raw)
        offsets = tests.each_index.map { |j| @case_offsets.fetch(raw+4*j) }
        cases = offsets.map { |offset| "cases b#{offset}" }.join(" <;> ")
        exit_pc = tests.each_with_index.map do |(_,target),j|
          "if b#{offsets[j]} then #{@positions.fetch(target)} else "
        end.join + @positions.fetch(fallthrough).to_s
        trace = offsets.each_with_index.map do |offset,j|
          "if b#{offset} then #{offsets.take(j+1).reverse.inspect} else "
        end.join + offsets.reverse.inspect
        <<~LEAN
          def dispatchExit#{i} (#{bs} : Bool) : Nat := #{exit_pc}
          def dispatchSeen#{i} (#{bs} : Bool) : List Nat := #{trace}
          theorem dispatchPrefix#{i} (#{bs} : Bool) (fuel : Nat)
              (s : List EvalBranch.Value) (seen : List Nat) :
              EvalBranch.run (branchCode #{bs}) (fuel+1+2*(dispatchSeen#{i} #{bs}).length+1)
                #{pc-1} s seen =
              EvalBranch.run (branchCode #{bs}) (fuel+1) (dispatchExit#{i} #{bs})
                (.subject #{id}::s) (dispatchSeen#{i} #{bs} ++ seen) := by
            #{cases} <;> rfl
          theorem dispatchRoute#{i} #{params} :
              dispatchExit#{i} #{values} =
                EvalDispatch.route (projectedCode #{values}) #{x} #{pc} dispatch#{i}.tests := by
            simp [dispatchExit#{i}, EvalDispatch.route, projectedCode, branchCode, branchFlow, dispatch#{i}]
          theorem dispatchRun#{i} #{params} (fuel : Nat) (s : List EvalBranch.Value) (seen : List Nat) :
              let visited := dispatchSeen#{i} #{values}
              let dest := dispatchExit#{i} #{values}
              let tail := s.map EvalDispatch.Cell.saved
              EvalDispatch.fastRun dispatch#{i} (.key #{x}::tail) =
                some (EvalDispatch.fast dispatch#{i} #{x}+1,tail) ∧
              rawStarts[dest+1]? = some (EvalDispatch.fast dispatch#{i} #{x}+1) ∧
              (decodedCode #{args}).bind (fun code =>
                EvalBranch.run code (fuel+1+2*visited.length+1) #{pc-1} s seen) =
              EvalBranch.run (branchCode #{values}) fuel (dest+1) s (visited ++ seen) := by
            have h := dispatchStack#{i} #{values} #{x} fuel s (dispatchSeen#{i} #{values} ++ seen)
            rw [← dispatchRoute#{i} #{args}] at h
            refine ⟨h.1,h.2.2.1,?_⟩
            rw [operandAgreement]
            exact (dispatchPrefix#{i} #{values} fuel s seen).trans h.2.2.2
        LEAN
      end.join("\n")
    end

    def entry_proofs(bs,values,params,args,index,abstract,cases)
      @tables.each_with_index.map do |(_,_,_,_,raw),i|
        start = @positions.fetch(raw)-1
        first = @case_offsets.fetch(raw)
        <<~LEAN
          theorem entryCases#{i} (#{bs} : Bool) :
              let point := EvalBranch.entry (branchCode #{bs}) #{start}
              point.isSome = (traced (fun n => #{abstract}) source#{index}).2.contains #{first} ∧
              (match point with
               | none => true
               | some c => decide (2*(dispatchSeen#{i} #{bs}).length+2 ≤ c.remaining)) = true := by
            #{cases} <;> exact ⟨rfl,rfl⟩
          def checkpoint#{i} #{params} := (decodedCode #{args}).bind (fun code => EvalBranch.entry code #{start})
          theorem reachesDispatch#{i} #{params} :
              (checkpoint#{i} #{args}).isSome = (sourceTrace #{args}).2.contains #{first} := by
            unfold checkpoint#{i}
            rw [operandAgreement]
            exact (entryCases#{i} #{values}).1
          theorem resumeDispatch#{i} #{params} (c : EvalBranch.Checkpoint)
              (hit : checkpoint#{i} #{args} = some c) :
              let visited := dispatchSeen#{i} #{values}
              let dest := dispatchExit#{i} #{values}
              EvalBranch.run (branchCode #{values}) (c.remaining - (2*visited.length+2))
                (dest+1) c.stack (visited ++ c.seen) =
                  some ((evaluatedSite#{index} #{args}).1,(sourceTrace #{args}).2) := by
            unfold checkpoint#{i} at hit
            rw [operandAgreement] at hit
            change EvalBranch.entry (branchCode #{values}) #{start} = some c at hit
            have bound := (entryCases#{i} #{values}).2
            rw [hit] at bound
            let n := (dispatchSeen#{i} #{values}).length
            change decide (2*n+2 ≤ c.remaining) = true at bound
            have enough := of_decide_eq_true bound
            let fuel := c.remaining - (2*n+2)
            have budget : fuel+1+2*n+1 = c.remaining := by unfold fuel; omega
            have path := (dispatchRun#{i} #{args} fuel c.stack c.seen).2.2
            rw [operandAgreement] at path
            change EvalBranch.run (branchCode #{values}) (fuel+1+2*n+1) #{start} c.stack c.seen = _ at path
            rw [budget] at path
            have resumed := EvalBranch.resume _ _ _ _ _ _ _ hit
            have result := compiledSite#{index} #{args}
            rw [operandAgreement] at result
            exact path.symm.trans (resumed.symm.trans result)
        LEAN
      end.join("\n")
    end

    def pattern_program(subject,op)
      if op.first == :putobject && Range === op[1]
        r = op[1]
        bounds = [r.begin,r.end].map do |n|
          check(n.nil? || Integer === n)
          n.nil? ? "none" : "(some (#{n}))"
        end
        [subject,".interval #{bounds.join(' ')} #{r.exclude_end?}"]
      else
        [".push (#{integer_literal(op)})",subject,".cmp .eq"]
      end
    end

    attr_reader :programs

    def decode(seq,call,caller_prefix:false)
      @programs = {}
      @tables.clear
      @dispatch_subjects = {}
      @case_offsets = {}
      subjects = {}
      ids = seq[4].fetch(:node_ids)
      labels = {}
      ops = []
      seq[13].each do |item|
        labels[item] = ops.size if Symbol === item && item.to_s.start_with?("label_")
        ops << item if Array === item
      end
      check(ids.size == ops.size)
      comparisons = comparison_programs(ops,ids)
      starts = ops.each_index.select { |i| ids[i] == call.node_id && ops[i] == [:putself] }
      check(starts.one?)
      pc = caller_prefix ? 0 : starts.first + 1
      code = []
      positions = {}
      @positions = positions
      loop do
        check(pc < ops.size && code.size < 96)
        positions[pc] = code.size
        op,arg = ops[pc]
        if caller_prefix && pc == starts.first
          code << ".halt"
          break
        end
        if op == :opt_send_without_block
          check(ids[pc] == call.node_id && arg[:mid] == :eval && arg[:orig_argc] == 1 && arg[:flag] == 20)
          code << ".sendEval"
          break
        end
        if (subject = @subjects[ids[pc]]) && load_matches?(ops[pc],subject)
          subjects[subject.node_id] = operand(ops[pc])
          code << ".subject #{subject.node_id}"
          if ops[pc+1] == [:dup] && ops[pc+2]&.first == :opt_case_dispatch
            dispatch(ops,labels,pc+2)
            @dispatch_subjects[pc+3] = subject.node_id
            pc += 2
          end
        elsif (key = @patterns[ids[pc]]) && ops[pc+1] == [:topn,1]
          check(ids[pc,3].uniq.size == 1)
          check(ops[pc+2] == [:opt_send_without_block,{mid: :===,flag:20,orig_argc:1}])
          @programs[ids[pc]] = pattern_program(subjects.fetch(key),ops[pc])
          offset = @atoms.fetch(ids[pc]).first.location.start_offset
          @case_offsets[pc] = offset
          code << ".caseTest #{key} #{offset} b#{offset}"
          pc += 2
        elsif %i[getlocal getlocal_WC_0 getlocal_WC_1].include?(op) &&
            (entry = @atoms[ids[pc]]) && Prism::LocalVariableReadNode === entry.first
          check(load_matches?(ops[pc],entry.first))
          @programs[ids[pc]] = [operand(ops[pc])]
          code << test_op(entry.first)
        elsif (program = comparisons[pc])
          node,loads,width = program
          @programs[node.node_id] = loads
          code << test_op(node)
          pc += width-1
        else
          code << case op
                  when :opt_not
                    check(arg == {mid: :!,flag:16,orig_argc:0})
                    ".neg"
                  when :dup,:pop then ".#{op}"
                  when :opt_plus
                    check(arg == {mid: :+,flag:16,orig_argc:1})
                    ".concat"
                  when :jump,:branchif,:branchunless
                    target = labels.fetch(arg)
                    check(target > pc)
                    [op,target]
                  when :leave
                    check(caller_prefix)
                    ".halt"
                  when :putnil,:putobject_INT2FIX_0_,:putobject_INT2FIX_1_
                    check(caller_prefix)
                    ".literal []"
                  when :putstring,:putchilledstring,:putobject
                    if caller_prefix && (Integer === arg || arg == true || arg == false)
                      ".literal []"
                    else
                      check(String === arg && arg.bytesize <= 4096)
                      ".literal #{YarvEvalCandidates.bytes(arg)}"
                    end
                  else throw :unsupported_branch
                  end
        end
        pc += 1
      end
      code.map do |item|
        next item if String === item
        op,target = item
        dest = caller_prefix && target > starts.first ? code.size : positions.fetch(target)
        op == :jump ? ".jump #{dest}" : ".branch #{op == :branchif} #{dest}"
      end
    end

    def test_op(node)
      i = node.location.start_offset
      ".test #{i} b#{i}"
    end

    def verify(dir,index,seq,call,trees,types,header)
      unknown = {"status"=>"unknown","reason"=>"unsupported_argument_bytecode"}
      catch(:unsupported_branch) do
        check(seq && !trees.empty? && @atoms.size.between?(1,5))
        code = decode(seq,call)
        params = types.map { |id,t| "(#{id} : #{t})" }.join(" ")
        args = types.keys.join(" ")
        abstract = trees.map { |key,t| "if n = #{key} then EvalGuard.run #{t} else " }.join + "(false,[])"
        concrete = trees.keys.each_with_index.map do |key,i|
          "if n = #{key} then EvalGuard.run (guardTree#{i} #{args}) else "
        end.join + "(false,[])"
        atoms = @atoms.values.map do |node,term|
          i = node.location.start_offset
          check(abstract.sub!("(.atom #{i} #{term})","(.atom #{i} b#{i})"))
          "b#{i}"
        end
        values = @atoms.values.map(&:last).join(" ")
        bs = atoms.join(" ")
        cases = atoms.map { |b| "cases #{b}" }.join(" <;> ")
        helpers = []
        rewrites = []
        loads = @atoms.values.zip(atoms).map do |(node,term),b|
          program = @programs.fetch(node.node_id).join(',')
          next "  let #{b} ← EvalOperand.run frames [#{program}] []" unless @guarded.key?(node.node_id)
          tree,denominators,offset = @guarded.fetch(node.node_id)
          divisors = denominators.values.uniq
          check(offset == node.location.start_offset && !divisors.empty?)
          facts = divisors.each_with_index.map do |divisor,i|
            "have nz#{i} : #{divisor} ≠ 0 := by\n" \
              "      intro h\n      rw [skippedAtZero#{offset}_#{i} #{args} h] at seen\n      contradiction"
          end
          names = divisors.each_index.map { |i| "nz#{i}" }
          helpers << <<~LEAN
            def checked#{offset} #{params} : Option Bool :=
              if (EvalGuard.run (guardTree#{tree} #{args})).2.contains #{offset} then
                EvalOperand.run #{frame_term(types)} [#{program}] []
              else some #{term}
            theorem checkedAgreement#{offset} #{params} : checked#{offset} #{args} = some #{term} := by
              unfold checked#{offset}
              split
              · rename_i seen
                #{facts.join("\n    ")}
                simp [EvalOperand.run, EvalOperand.readSlot, EvalOperand.compare, #{names.join(', ')}]
              · rfl
          LEAN
          rewrites << "checkedAgreement#{offset}"
          "  let #{b} ← checked#{offset} #{args}"
        end
        agreement = rewrites.empty? ? "rfl" : "unfold decodedCode; simp only [#{rewrites.join(',')}]; rfl"
        proof = header + "\n" + GenAudit.base("EvalBranch") + "\n" + GenAudit.base("EvalOperand") + dispatch_proofs + <<~LEAN

          #{helpers.join("\n")}
          def branchCode (#{bs} : Bool) : List EvalBranch.Op := [#{code.join(',')}]
          #{relocation_proofs(bs)}
          def decodedCode #{params} : Option (List EvalBranch.Op) := do
            let frames : EvalOperand.Frames := #{frame_term(types)}
          #{loads.join("\n")}
            pure (branchCode #{bs})
          theorem operandAgreement #{params} :
              decodedCode #{args} = some (branchCode #{values}) := by #{agreement}
          #{dispatch_paths(bs,values,params,args)}
          theorem branchAgreement (#{bs} : Bool) :
              EvalBranch.execute (branchCode #{bs}) =
                some (traced (fun n => #{abstract}) source#{index}) := by
            #{cases} <;> rfl
          def sourceTrace #{params} := traced (fun n => #{concrete}) source#{index}
          theorem compiledSite#{index} #{params} :
              (decodedCode #{args}).bind EvalBranch.execute =
                some ((evaluatedSite#{index} #{args}).1,(sourceTrace #{args}).2) := by
            rw [operandAgreement]
            change EvalBranch.execute (branchCode #{values}) = _
            rw [branchAgreement]
            apply congrArg some
            apply Prod.ext
            · rw [tracedRender]
              rfl
            · rfl
          #{entry_proofs(bs,values,params,args,index,abstract,cases)}
        LEAN
        cert = GenAudit.verify(dir,"eval_branch_#{index}.lean",proof)
        if cert["status"] == "proved"
          cert["theorem"] = "compiledSite#{index}"
          cert["dispatch_theorems"] = @tables.each_index.map { |i| "dispatchAgreement#{i}" }
          cert["relocation_theorems"] = @tables.each_index.map { |i| "relocatedDispatch#{i}" }
          cert["stack_theorems"] = @tables.each_index.map { |i| "dispatchStack#{i}" }
          cert["path_theorems"] = @tables.each_index.map { |i| "dispatchRun#{i}" }
          cert["entry_theorems"] = @tables.each_index.map { |i| ["reachesDispatch#{i}","resumeDispatch#{i}"] }
        end
        return cert.merge("scope"=>"normalized_eval_argument","instructions"=>code.size,
                          "checked_dispatch_tables"=>@tables.size,
                          "operand_instructions"=>@programs.values.sum(&:size),
                          "iseq_sha256"=>Digest::SHA256.hexdigest(Marshal.dump(seq)))
      end
      unknown
    rescue KeyError,IndexError,TypeError
      unknown
    end
  end
end
