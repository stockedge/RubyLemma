# frozen_string_literal: true

module RailsFormal
  module YarvValueExpectations
    COMPARISONS = { :< => "<", :<= => "≤", :> => ">", :>= => "≥" }.freeze
    BUILTINS = %i[eq eql be be_truthy be_falsey be_falsy].freeze

    def self.parse(node,definitions)
      target = node.receiver
      matcher = node.arguments.arguments.first
      return unless Prism::CallNode === matcher
      comparison = COMPARISONS.key?(matcher.name)
      factory = comparison ? matcher.receiver : matcher
      return unless Prism::CallNode === factory && BUILTINS.include?(factory.name) &&
        !definitions.key?(factory.name.to_s)
      raise ArgumentError unless Prism::CallNode === target && target.name == :expect &&
        !target.receiver && !target.block && target.arguments&.arguments&.one? &&
        !factory.receiver && !factory.block && !matcher.block && !matcher.safe_navigation?
      expected = matcher.arguments&.arguments || []
      if comparison
        raise ArgumentError unless factory.name == :be && !factory.arguments &&
          expected.one? && node.name == :to
      elsif %i[eq eql].include?(factory.name)
        raise ArgumentError unless expected.one?
      elsif factory.name == :be
        raise ArgumentError unless expected.size <= 1
      else
        raise ArgumentError unless expected.empty?
      end
      {value_call:node,"direct_expression"=>true,"matcher"=>matcher.name.to_s,
       "positive"=>node.name == :to,"line"=>node.location.start_line,
       "source_sha256"=>Digest::SHA256.hexdigest(node.slice)}
    end

    # Locate the two argument segments inside the original example, including
    # calls on a shared source line. Validate dispatch before extracting either.
    def value_segments(node,exception_block:nil,entry:nil)
      code,ids,last,raw,offsets = @value_calls.fetch(node.node_id)
      if exception_block
        block = @blocks.fetch(exception_block)
        raise ArgumentError unless block.fetch(13) == raw && block.fetch(4).fetch(:node_ids) == ids &&
          code[(last+1)..] == [[:leave]]
      end
      if node.name == :new
        raise ArgumentError unless exception_block
        head = entry || (code.first == [:nop] ? 1 : 0)
        receiver_end = factory_receiver_end(node,code,ids,head,last)
        return [nil,raw[(offsets.fetch(receiver_end)+1)...offsets.fetch(last)]]
      end
      raise ArgumentError unless code[last] == [:opt_send_without_block,{mid:node.name,flag:16,orig_argc:1}]
      if %i[matches? does_not_match?].include?(node.name)
        # A direct predicate evaluates the factory before its actual argument.
        factory = node.receiver
        send_at = (0...last).find { |i| ids[i] == factory.node_id && code[i].first == :opt_send_without_block }
        raise ArgumentError unless send_at && exception_block
        head = entry || (code.first == [:nop] ? 1 : 0)
        receiver_end = factory_receiver_end(factory,code,ids,head,send_at)
        return [raw[(offsets.fetch(send_at)+1)...offsets.fetch(last)],
                raw[(offsets.fetch(receiver_end)+1)...offsets.fetch(send_at)]]
      end
      target = node.receiver
      matcher = node.arguments.arguments.first
      comparison = COMPARISONS.key?(matcher.name)
      factory = comparison ? matcher.receiver : matcher
      start,stop = ids.each_index.select { |i| ids[i] == target.node_id }
      raise ArgumentError if entry && entry != start
      raise ArgumentError unless start && stop && start < stop && stop < last &&
        code[start] == [:putself] && code[stop] == [:opt_send_without_block,{mid: :expect,flag:20,orig_argc:1}]
      send_at = comparison ? stop+2 : last-1
      receiver_end = factory_receiver_end(factory,code,ids,stop+1,send_at)
      if comparison
        op = :"opt_#{YarvSourceBridge::BINARY.fetch(matcher.name)}"
        raise ArgumentError unless ids[last-1] == matcher.node_id &&
          code[last-1] == [op,{mid:matcher.name,flag:16,orig_argc:1}]
      end
      # Include labels at the dispatch boundary, even on a shared source line.
      [[start,stop],[comparison ? send_at : receiver_end,last-1]].map do |left,right|
        raw[(offsets.fetch(left)+1)...offsets.fetch(right)]
      end
    end

    def factory_receiver_end(factory,code,ids,head,send_at)
      constructor = factory.name == :new && Prism::ConstantReadNode === factory.receiver
      if constructor
        raise ArgumentError unless code[head,3] == [[:putnil],[:putobject,true],[:getconstant,factory.receiver.name]] &&
          ids[head,3] == [factory.receiver.node_id]*3
      else
        raise ArgumentError unless code[head] == [:putself] && ids[head] == factory.node_id
      end
      argc = factory.arguments&.arguments&.size || 0
      meta = {mid:factory.name,flag:argc.zero? && !factory.opening_loc ? 28 : 20,orig_argc:argc}
      meta[:flag] = 16 if constructor
      raise ArgumentError unless ids[send_at] == factory.node_id &&
        code[send_at] == [:opt_send_without_block,meta]
      constructor ? head+2 : head
    end

    # Reconstruct the local state at this dispatch from preceding statements.
    # A prior expectation consumes its own arguments and leaves a discarded result.
    def local_state(row,node)
      history = row.delete(:history)
      return [{},[],[],[], "fun _ => .nilVal"] unless history
      _,ids,_,_,_,locals = @value_calls.fetch(node.node_id)
      raise ArgumentError unless locals == row.delete(:local_names)
      scope = locals.each_with_index.to_h { |name,i| [name,[i,nil]] }
      defs = ["def state0 : Nat → YarvVal := fun _ => .nilVal"]
      checks = []
      row["assignments"] = []
      pc = append_writes(node,history,scope,defs,checks,row["assignments"])
      raise ArgumentError unless ids[pc] == node.receiver.node_id
      [scope,locals,defs,checks,"state#{checks.size}"]
    end

    def append_writes(node,history,scope,defs,checks,assignments,parent:nil)
      code,ids,_,body,offsets,locals = @value_calls.fetch(node.node_id)
      pc = code.first == [:nop] ? 1 : 0
      decoder = parent ? "decodeClosure #{parent.size} #{locals.size}" : "decodeProc #{locals.size}"
      history.each do |stmt|
        if Prism::CallNode === stmt
          prior,_,last = @value_calls.fetch(stmt.node_id)
          raise ArgumentError unless prior.equal?(code) && ids[pc] == stmt.receiver.node_id &&
            last > pc && code[last+1] == [:pop]
          # The previous exception block has already certified every write.
          # Reuse its final frame, dropping block-private slots on return.
          if (update = @parent_updates[stmt.node_id])
            ns,before,types = update
            scope.merge!(types)
            i = checks.size
            defs << <<~LEAN
              def state#{i+1} := projectParent #{locals.size} #{ns}.env
              def valid#{i} : Prop := #{ns}.holds ∧ state#{i} = #{ns}.#{before} ∧
                ∀ j, state#{i+1} j = if j < #{locals.size} then #{ns}.env j else .nilVal
              theorem write#{i} : valid#{i} := ⟨#{ns}.checked,rfl,fun _ => rfl⟩
            LEAN
            checks << "valid#{i}"
          end
          pc = last+2
          next
        end
        depth = parent && parent.include?(stmt.name) ? 1 : 0
        raise ArgumentError unless stmt.depth == depth
        idx,type,captured = scope.fetch(stmt.name)
        raise ArgumentError if captured
        source = YarvLiteralEval.alias_source(stmt,scope)
        source = nil unless source && Integer === scope.fetch(source)[2]
        scripts = YarvLiteralEval.parent_scripts(scope,locals)
        plan = YarvLiteralEval.script_assignment(stmt,scripts)
        if source || YarvLiteralEval.capture?(stmt) || plan
          raise ArgumentError if parent || type
          slot = locals.size+2-idx
          if plan
            flag = plan.text
            expected = YarvLiteralEval.script_store(plan,code,pc,slot,locals,[],scripts)
          elsif source
            src,_,flag = scope.fetch(source)
            expected = [[:getlocal_WC_0,locals.size+2-src],[:setlocal_WC_0,slot]]
            origin = "(#{code.fetch(pc).last} : Nat) = #{locals.size} + 2 - #{src}"
          else
            flag = YarvLiteralEval.capture?(stmt)
            expected = [[:putself],[:opt_send_without_block,{mid: :binding,flag: flag,orig_argc: 0}],[:setlocal_WC_0,slot]]
          end
          count = expected.size
          raise ArgumentError unless code[pc,count].eql?(expected) &&
            ids[pc,count] == (plan ? plan.ids : [stmt.value.node_id] * (count-1)) + [stmt.node_id]
          if String === flag
            origin = "(#{plan.lean} : List Nat) = #{flag.bytes.inspect}"
          elsif !source
            origin = "(#{code[pc+1].last[:flag]} : Nat) = #{flag}"
          end
          # Binding flags and literal scripts are opaque to the numeric interpreter.
          scope[stmt.name] = [idx,nil,flag,source]
          assignments << stmt.slice
          i = checks.size
          defs << <<~LEAN
            def state#{i+1} := state#{i}
            def valid#{i} : Prop := (#{code[pc+count-1].last} : Nat) = #{locals.size} + 2 - #{idx} ∧
              #{origin} ∧ state#{i+1} = state#{i}
            theorem write#{i} : valid#{i} := ⟨rfl,rfl,rfl⟩
          LEAN
          checks << "valid#{i}"
          pc += count
          next
        end
        if Prism::LocalVariableWriteNode === stmt
          idx = scope.fetch(stmt.name).first
          term,type = argument_plan(stmt.value,scope)
        else
          idx,expr,type = YarvSourceBridge.assignment(stmt,scope,outcomes:true,depth:depth)
          term = YarvSourceBridge.tree_term(expr)
        end
        stop = (pc...code.size).find { |i| %i[setlocal_WC_0 setlocal_WC_1].include?(code[i].first) }
        raise ArgumentError unless stop && ids[stop] == stmt.node_id && code[stop].first == :"setlocal_WC_#{depth}"
        segment = body[offsets.fetch(pc)..offsets.fetch(stop)]
        raw = YarvSourceBridge.check_block_segment(segment,branches:true,locals:locals,
          captures:parent ? parent.size : 0,writable:depth == 1,integer_unary:true)
        store_decoder = depth == 1 ? "decodeWritableClosure #{parent.size} #{locals.size}" : decoder
        pc = stop+1
        scope[stmt.name] = [idx,type]
        assignments << stmt.slice
        i = checks.size
        defs << <<~LEAN
          def rhs#{i} : ProcPlan := #{term}
          #{YarvSourceBridge.named_proc_block("store#{i}",raw)}
          def state#{i+1} := updateLocal state#{i} #{idx} ((rhs#{i}.denote state#{i}).getD .nilVal)
          def valid#{i} : Prop :=
            (rhs#{i}.denote state#{i}).isSome = true ∧
            #{store_decoder} store#{i} = some (rhs#{i}.lower 0 ++ [.setlocal #{idx}]) ∧
            ∀ stack, (#{store_decoder} store#{i}).bind
              (fun code => execArgument code code.length 0 stack state#{i}) = some (stack, state#{i+1})
          theorem write#{i} : valid#{i} := ⟨rfl,rfl,fun _ => rfl⟩
        LEAN
        checks << "valid#{i}"
      end
      pc
    end

    def argument_plan(node,scope)
      tree = YarvSourceBridge.decision(node,scope,outcomes:true)
      [YarvSourceBridge.tree_term(tree),:int]
    rescue ArgumentError
      tree = YarvSourceBridge.decision(node,scope,outcomes: :predicate)
      [YarvSourceBridge.tree_term(tree),:bool]
    end

    def value_certificate(row,index)
      node = row.delete(:value_call)
      matcher = node.arguments.arguments.first
      scope,locals,defs,checks,initial = local_state(row,node)
      segments = value_segments(node)
      nodes = [node.receiver.arguments.arguments.first] + (matcher.arguments&.arguments || [])
      raise ArgumentError if nodes.one? && !segments.last.empty?
      names = %w[actual expected].take(nodes.size)
      flow = segments.flatten(1).any? do |op|
        Array === op && (%i[branchunless branchif jump].include?(op.first) ||
          YarvSourceBridge::IMPORT.integer_call(op) || YarvSourceBridge::IMPORT.integer_binary_call(op))
      end
      terms = nodes.map { |n| flow ? argument_plan(n,scope) : YarvSourceBridge.expression(n,scope,outcomes:true) }
      declarations = names.each_with_index.map do |name,i|
        raw = YarvSourceBridge.check_block_segment(segments.fetch(i),branches:flow,locals:locals,integer_unary:flow)
        if flow
          next <<~LEAN
            def #{name} : ProcPlan := #{terms[i].first}
            #{YarvSourceBridge.named_proc_block("#{name}Code",raw)}
            theorem #{name}Decoded : decodeProc #{locals.size} #{name}Code = some (#{name}.lower 0) := by rfl
          LEAN
        end
        <<~LEAN
          def #{name} : HighExpr := #{terms[i].first}
          def #{name}Code : List ExpressionInsn := [#{raw.join(", ")}]
          theorem #{name}Decoded : #{name}Code.mapM (decodeExpressionInsn #{locals.size}) =
              some (compileHighExpr #{name}) := by rfl
        LEAN
      end
      condition = if comparison = COMPARISONS[matcher.name]
                    raise ArgumentError unless terms.all? { |_,type| type == :int }
                    "(match x,y with | .int a,.int b => decide (a #{comparison} b) | _,_ => false)"
                  elsif nodes.one?
                    %i[be_falsey be_falsy].include?(matcher.name) ? "(!isTruthy x)" : "isTruthy x"
                  else
                    raise ArgumentError if matcher.name == :be && terms.last.last != :bool
                    "(x == y)"
                  end
      ns = "Expression#{index}"
      row.merge!("definition"=>ns,"node_id"=>node.node_id,"iseq_sha256"=>@digest,
        "actual"=>nodes.first.slice,"expected"=>nodes[1]&.slice)
      vars = %w[x y].take(nodes.size)
      values = names.zip(vars).map do |name,v|
        flow ? "#{name}.denote env = some #{v}" : "evalHighExpr env #{name} = some #{v}"
      end
      runs = names.zip(vars).map do |name,v|
        if flow
          next "(∀ stack, (decodeProc #{locals.size} #{name}Code).bind " \
            "(fun code => execArgument code code.length 0 stack env) = some (#{v} :: stack, env))"
        end
        "(∀ stack, (#{name}Code.mapM (decodeExpressionInsn #{locals.size})).bind " \
          "(fun code => execStraight code stack env) = some (#{v} :: stack))"
      end
      goals = checks + values + ["#{condition} = #{row.fetch('positive')}"] + runs
      steps = names.map do |name|
        next "  · intro stack\n    rw [#{name}Decoded]\n    rfl" if flow
        "  · intro stack\n    rw [#{name}Decoded]\n    exact compileHighExpr_refines_evalHighExpr #{name} env stack _ rfl"
      end
      <<~LEAN
        namespace #{ns}
        #{declarations.join}
        #{defs.join("\n")}
        def env : Nat → YarvVal := #{initial}
        def holds : Prop := ∃ #{vars.join(" ")} : YarvVal, #{goals.join(" ∧\n    ")}
        theorem checked : holds := by
          refine ⟨#{(Array.new(nodes.size,"_") + checks.each_index.map { |i| "write#{i}" } + Array.new(nodes.size+1,"rfl") + Array.new(nodes.size,"?_")).join(",")}⟩
        #{steps.join("\n")}
        end #{ns}
        def check#{index} : Prop := #{ns}.holds
        theorem case#{index} : check#{index} := #{ns}.checked
      LEAN
    end
  end
end
