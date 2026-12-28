# frozen_string_literal: true
require_relative "yarv_eval_state"

module RailsFormal
  class YarvEvalWritePath < YarvEvalState
    UPDATED = File.read(File.join(__dir__,"eval_updated_guard.lean"),encoding:"UTF-8")
    MODEL = File.read(File.join(__dir__,"eval_write_path.lean"),encoding:"UTF-8")

    def self.write_block?(node)
      case node
      when Prism::StatementsNode then node.body.all? { |s| write_block?(s) }
      when Prism::ElseNode then write_block?(node.statements)
      when Prism::IfNode, Prism::UnlessNode
        write_block?(node.statements) && write_block?(alternate(node))
      when nil then true
      else assignment?(node)
      end
    end

    def self.alternate(node)
      Prism::IfNode === node ? node.subsequent : node.else_clause
    end

    def initialize(seq,statements,types)
      @tables = [seq[10]]
      @types = types
      @lead = seq[11].fetch(:lead_num,0)
      @inputs,@guards,@writes = {},{},[]
      @guarded,@programs = {},{}
      @initial = Array.new(seq[10].size)
      @slots = [@initial.dup]
      reject if seq[10].size > 64 || statements.size > 64
      @budget = 256
      @source_ids = {}
      @assigned = {}
      statements.each { |stmt| inspect_node(stmt) }
      reject unless @guards.size.between?(1,4)
      types.each { |id,t| require_input(id,t) if id.delete_prefix("x0_").to_i < @lead }
      @inputs = @inputs.sort_by { |id,_| id.delete_prefix("x0_").to_i }.to_h
      @inputs.each { |id,t| @initial[id.delete_prefix("x0_").to_i] = id if t == "Int" }
      @cut = decode_writes(seq)
      @paths = [true,false].repeated_permutation(@guards.size).map do |truth|
        @lets,@depths,@slots,@budget = [],{},[@initial.dup],256
        @trace = []
        statements.each { |stmt| evaluate(stmt,@guards.keys.zip(truth).to_h) }
        types.each do |id,type|
          pos = id.delete_prefix("x0_").to_i
          reject if type == "Int" && !@slots.first.fetch(pos)
          reject if type == "Bool" && (pos >= @lead || @slots.first.fetch(pos))
        end
        [@lets.join,frames,@slots.first,@trace]
      end
      @writes = @assigned.keys.map(&:to_s)
    end

    def require_input(id,type)
      reject if @inputs.key?(id) && @inputs[id] != type
      @inputs[id] = type
    end

    def inspect_node(node,guard=false)
      return unless node
      reject if (@budget -= 1).negative?
      @source_ids[node.node_id] = true
      case node
      when Prism::IfNode, Prism::UnlessNode
        predicate = node.predicate
        parser = YarvEvalGuards.new(@tables,guarded:@guarded)
        parser.tree(predicate)
        @guards.merge!(parser.atoms)
        @dependent = true if parser.computed || !parser.atoms.key?(predicate.node_id)
        inspect_node(predicate,true)
        inspect_node(node.statements)
        inspect_node(self.class.alternate(node))
        return
      when Prism::LocalVariableReadNode, Prism::LocalVariableOperatorWriteNode, Prism::LocalVariableWriteNode
        pos = @tables.first.index(node.name) || reject
        reject unless node.depth.zero?
        @dependent = true if guard && (@assigned[node.name] || pos >= @lead)
        bool = guard && @guards.key?(node.node_id)
        reject if bool && (pos >= @lead || @assigned[node.name])
        require_input("x0_#{pos}",bool ? "Bool" : "Int") if pos < @lead
        @assigned[node.name] = true if self.class.assignment?(node)
      end
      node.compact_child_nodes.each { |n| inspect_node(n,guard) }
    end

    def evaluate(node,truth)
      case node
      when nil then return
      when Prism::StatementsNode then node.body.each { |s| evaluate(s,truth) }
      when Prism::ElseNode then evaluate(node.statements,truth)
      when Prism::IfNode, Prism::UnlessNode
        take = evaluate_guard(node.predicate,truth)
        take = !take if Prism::UnlessNode === node
        evaluate(take ? node.statements : self.class.alternate(node),truth)
      else expr(node)
      end
    end

    def evaluate_guard(node,truth)
      case node
      when Prism::ParenthesesNode then evaluate_guard(node.body.body.first,truth)
      when Prism::AndNode then evaluate_guard(node.left,truth) && evaluate_guard(node.right,truth)
      when Prism::OrNode then evaluate_guard(node.left,truth) || evaluate_guard(node.right,truth)
      else
        return !evaluate_guard(node.receiver,truth) if Prism::CallNode === node && node.name == :!
        take = truth.fetch(node.node_id)
        if @dependent
          resolve = lambda do |id|
            @inputs[id] == "Bool" ? id : (@slots.first.fetch(id.delete_prefix("x0_").to_i) || reject)
          end
          render = ->(expr) { "(#{@lets.join}#{expr.gsub(/\bx0_(\d+)\b/) { |id| resolve.call(id) }})" }
          term = render.call(@guards.fetch(node.node_id).last)
          test = "some #{term}"
          nz = []
          if (guard = @guarded[node.node_id])
            nz = guard[1].values.uniq.map(&render)
            cells = @slots.first.map { |v| v ? "some (.int #{v})" : "none" }
            test = "(#{@lets.join}EvalOperand.run [[#{cells.join(',')}]] [#{@programs.fetch(node.node_id).join(',')}] [])"
          end
          @trace << [term,take,test,nz,node.location.start_offset]
        end
        take
      end
    end

    # CRuby can target the branch after a comparison, bypassing the
    # comparison itself with a duplicate retained on the Boolean stack.
    def decode_tests(seq,ops,ids,labels,cut)
      decoder = YarvEvalBranch.new(@tables,@guards,{},{},@guarded)
      starts = decoder.comparison_programs(ops.take(cut),ids)
      ids.take(cut).each_with_index do |id,pc|
        next unless @guards.key?(id)
        node = @guards.fetch(id).first
        next unless Prism::LocalVariableReadNode === node && decoder.load_matches?(ops[pc],node)
        reject if starts.key?(pc)
        starts[pc] = [node,[decoder.operand(ops[pc])],1]
      end
      positions,items,seen = {},[],{}
      pc = 0
      while pc < cut
        positions[pc] = items.size
        if starts.key?(pc)
          node,loads,width = starts.fetch(pc)
          reject if seen[node.node_id]
          seen[node.node_id] = true
          @programs[node.node_id] = loads
          items << ".test #{node.location.start_offset} [#{loads.join(',')}]"
          pc += width
          next
        end
        op,arg = ops.fetch(pc)
        case op
        when :branchif,:branchunless,:jump
          dest = labels.fetch(arg)
          reject unless ops[pc].size == 2 && dest > pc
          items << [op == :jump ? ".jump" : ".branch #{op == :branchif}",dest]
        when :dup,:pop,:opt_not
          reject unless ops[pc] == (op == :opt_not ? [op,{mid: :!,flag:16,orig_argc:0}] : [op])
          items << (op == :opt_not ? ".neg" : ".#{op}")
        else
          items << emit_instruction(seq,ops[pc])
        end
        pc += 1
      end
      reject unless seen.size == @guards.size
      positions[cut] = items.size
      @code = items.map { |v| Array === v ? "#{v.first} #{positions.fetch(v.last)}" : v } << ".finish"
      cut
    end

    def emit_instruction(seq,op)
      chunk = seq.dup
      chunk[13] = [op]
      norm = self.class.normalize(chunk) || reject
      ".emit (#{instruction(*norm.first)})"
    end

    def decode_writes(seq)
      ids = seq[4].fetch(:node_ids)
      labels,ops = {},[]
      seq[13].each do |item|
        labels[item] = ops.size if Symbol === item && item.to_s.start_with?("label_")
        ops << item if Array === item
      end
      cut = ids.take_while { |id| @source_ids[id] }.length
      reject unless cut.between?(1,256) && ids.length == ops.size
      return decode_tests(seq,ops,ids,labels,cut) if @dependent
      @loads = {}
      positions,items = {},[]
      written = {}
      pc = 0
      while pc < cut
        positions[pc] = items.size
        op,arg = ops[pc]
        reject if [:jump,:branchif,:branchunless].include?(op) && ops[pc].length != 2
        written[arg] = true if [:setlocal_WC_0,:setlocal].include?(op)
        if op == :jump
          dest = labels.fetch(arg)
          reject unless dest > pc
          items << [".jump",dest]
        elsif [:branchif,:branchunless].include?(op)
          node = @guards.fetch(ids[pc]).first
          size = Prism::CallNode === node ? 3 : 1
          reject if pc < size || items.size < size
          start = pc-size
          reject unless positions[start] == items.size-size && items.last(size).all? { |v| String === v }
          items.pop(size)
          (start+1..pc).each { |i| positions.delete(i) }
          # Hoisting a pure guard to the entry frame requires unchanged operands.
          loads = ops[start,size]
          reject if loads.any? { |name,slot| [:getlocal_WC_0,:getlocal].include?(name) && written[slot] }
          reject if @loads.key?(node.node_id)
          @loads[node.node_id] = decode_guard(loads,node)
          dest = labels.fetch(arg)
          reject unless dest > pc
          items << [".branch",dest,node.node_id,op == :branchif]
        elsif YarvEvalBranch::COMPARISONS.key?(op)
          reject unless @guards.key?(ids[pc]) && [:branchif,:branchunless].include?(ops.fetch(pc+1).first)
          items << "comparison"
        else
          items << emit_instruction(seq,ops[pc])
        end
        pc += 1
      end
      positions[cut] = items.size
      reject if items.include?("comparison") || @guards.size != @loads.size
      @code = items.map do |v|
        next v if String === v
        kind,dest,id,polarity = v
        target = positions.fetch(dest)
        next ".jump #{target}" unless id
        ".branch b#{id} #{polarity} #{target}"
      end << ".finish"
      cut
    end

    def decode_guard(ops,node)
      decoder = YarvEvalBranch.new(@tables,{})
      if Prism::LocalVariableReadNode === node
        reject unless decoder.load_matches?(ops.first,node)
        return [decoder.operand(ops.first)]
      end
      op,*info = ops.last
      reject unless YarvEvalBranch::COMPARISONS.fetch(op) == node.name
      mids = op == :opt_neq ? [:==,:!=] : [node.name]
      reject unless info == mids.map { |m| {mid:m,flag:16,orig_argc:1} }
      reject unless decoder.load_matches?(ops.first,node.receiver) &&
                    decoder.load_matches?(ops[1],node.arguments.arguments.first)
      [decoder.operand(ops.first),decoder.operand(ops[1]),".cmp .#{op.to_s.delete_prefix('opt_')}"]
    end

    def choose(bools,terms)
      return terms.fetch(0) if bools.empty?
      yes,no = terms.each_slice(terms.size/2).to_a
      "(if #{bools.first} then #{choose(bools.drop(1),yes)} else #{choose(bools.drop(1),no)})"
    end

    # Omit unvisited conditions from the source tree. Each leaf retains the
    # sequence of assignments evaluated on that path, including local temporaries.
    def updated_tree(rows,depth,frames,results,proofs)
      trace = @paths.fetch(rows.first).last
      if depth == trace.size
        i = rows.first
        return [frames[i],results[i],proofs[i],"some #{trace.map(&:last).inspect}"]
      end
      term = trace.fetch(depth).first
      yes,no = rows.partition { |i| @paths[i].last.fetch(depth)[1] }
      a,b = [yes,no].map { |group| updated_tree(group,depth+1,frames,results,proofs) }
      ["(if #{term} then #{a[0]} else #{b[0]})",
       "(if #{term} then #{a[1]} else #{b[1]})",
       "(EvalUpdated.join (#{a[2]}) (#{b[2]}))",
       "(if #{term} then #{a[3]} else #{b[3]})"]
    end

    # Retain partial operand evaluation until the path facts establish safety.
    def checked_tree(rows,depth,frames)
      trace = @paths.fetch(rows.first).last
      if depth == trace.size
        return [frames.fetch(rows.first),"some #{trace.map(&:last).inspect}","rfl"]
      end
      _,_,test,nz = trace.fetch(depth)
      a,b = rows.partition { |i| @paths[i].last.fetch(depth)[1] }.map do |group|
        checked_tree(group,depth+1,frames)
      end
      ok = "rfl"
      unless nz.empty?
        facts = nz.each_with_index.map { |d,i| "have nz#{i} : #{d} ≠ 0 := (by simp_all <;> omega)" }
        ok = "(by #{facts.join('; ')}; simp_all [EvalOperand.run, EvalOperand.readSlot, EvalOperand.compare])"
      end
      ["(EvalUpdated.choose (#{test}) (#{a[0]}) (#{b[0]}))",
       "(EvalUpdated.choose (#{test}) (#{a[1]}) (#{b[1]}))",
       "(EvalUpdated.choose_eq #{ok} (fun h#{depth} => #{a[2]}) (fun h#{depth} => #{b[2]}))"]
    end

    def updated_proof(index,params,values,initial,reads,frames,results,proofs)
      slots = @initial.each_index.map do |i|
        id = "x0_#{i}"
        @inputs[id] == "Bool" ? "some (.bool #{id})" : "(frame[#{i}]?).join.map EvalOperand.Value.int"
      end
      expected,result,proof,visited = updated_tree(@paths.each_index.to_a,0,frames,results,proofs)
      visits_proof = writes_proof = "rfl"
      unless @guarded.empty?
        states,traces,agreement = checked_tree(@paths.each_index.to_a,0,frames)
        visits_proof = "change #{traces} = _; exact #{agreement}"
        writes_proof = "change #{states} = _; exact #{agreement}"
      end
      UPDATED + "\n" + <<~LEAN
        def observeWrites {α : Type} (done : List Nat → EvalUpdated.State → Option α) #{params} : Option α :=
          let code : List EvalUpdated.Op := [#{@code.join(',')}]
          EvalUpdated.run done code (fun frame => [[#{slots.join(',')}]]) code.length 0 [#{initial}] [] [] []
        def initialWrites #{params} := observeWrites (fun _ state => state) #{values}
        def visitedGuards #{params} := observeWrites (fun trace state => state.map (fun _ => trace)) #{values}
        theorem shortCircuitAgreement #{params} :
            visitedGuards #{values} = #{visited} := by #{visits_proof}
        theorem writesAgreement #{params} :
            initialWrites #{values} = #{expected} := by #{writes_proof}
        def continueWrites #{params} (state : EvalUpdated.State) : Option EvalBranch.Result := do
          let (_, [frame]) ← state | none
        #{reads.join("\n")}
          pure (callerResult #{@types.keys.join(" ")})
        def stateResult #{params} := continueWrites #{values} (initialWrites #{values})
        theorem stateAgreement#{index} #{params} :
            stateResult #{values} = #{result} := by
          unfold stateResult
          rw [writesAgreement]
          exact #{proof}
      LEAN
    end

    def proof(index,argument_names)
      params = @inputs.map { |id,t| "(#{id} : #{t})" }.join(" ")
      values = @inputs.keys.join(" ")
      initial = @initial.map { |v| v ? "some #{v}" : "none" }.join(",")
      reads = @types.filter_map do |id,t|
        "  let #{id} ← (frame[#{id.delete_prefix('x0_')}]?).join" if t == "Int"
      end
      expected_frames = @paths.map { |lets,f,_| "(#{lets}some (0,#{f}))" }
      results,proofs = @paths.map do |lets,_,slots|
        refs = @types.to_h { |id,t| [id,t == "Bool" ? id : slots.fetch(id.delete_prefix("x0_").to_i)] }
        after = refs.values.join(" ")
        args = argument_names.map { |id| refs.fetch(id) }.join(" ")
        ["(#{lets}some (if reachesEval #{after} then some ((evaluatedSite#{index} #{args}).1,(sourceTrace #{args}).2) else none))",
         "congrArg some (#{lets}callerAgreement#{index} #{after})"]
      end.transpose
      if @dependent
        return updated_proof(index,params,values,initial,reads,expected_frames,results,proofs)
      end
      bs = @guards.keys.map { |id| "b#{id}" }
      bools = bs.join(" ")
      binders = "(#{bools} : Bool)"
      tests = @guards.values.map(&:last).join(" ")
      loads = @guards.keys.map { |id| "  let b#{id} ← EvalOperand.run frames [#{@loads.fetch(id).join(',')}] []" }
      cases = bs.map { |b| "cases #{b}" }.join(" <;> ")
      frame = YarvEvalBranch.new(@tables,{}).frame_term(@inputs)
      MODEL + "\n" + <<~LEAN
        def pathWrites #{params} #{binders} := EvalWritePath.run [#{@code.join(',')}] [#{initial}]
        theorem writesAgreement #{params} #{binders} :
            pathWrites #{values} #{bools} = #{choose(bs,expected_frames)} := by
          #{cases} <;> rfl
        def initialWrites #{params} : Option (Int × List EvalScope.Frame) := do
          let frames : EvalOperand.Frames := #{frame}
        #{loads.join("\n")}
          pathWrites #{values} #{bools}
        theorem guardAgreement #{params} :
            initialWrites #{values} = pathWrites #{values} #{tests} := by rfl
        def continueWrites #{params} (state : Option (Int × List EvalScope.Frame)) : Option EvalBranch.Result := do
          let (_, [frame]) ← state | none
        #{reads.join("\n")}
          pure (callerResult #{@types.keys.join(" ")})
        def expectedState #{params} #{binders} : Option EvalBranch.Result := #{choose(bs,results)}
        theorem pathAgreement #{params} #{binders} :
            continueWrites #{values} (pathWrites #{values} #{bools}) = expectedState #{values} #{bools} := by
          rw [writesAgreement]
          #{cases}
        #{proofs.reverse.map { |pr| "  · exact #{pr}" }.join("\n")}
        def stateResult #{params} := continueWrites #{values} (initialWrites #{values})
        theorem stateAgreement#{index} #{params} :
            stateResult #{values} = expectedState #{values} #{tests} := by
          unfold stateResult
          rw [guardAgreement,pathAgreement]
      LEAN
    end
  end
end
