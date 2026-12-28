# frozen_string_literal: true

require_relative "yarv_literal_eval"

module RailsFormal
  module YarvMatcherInputs
    # Supply concrete observations to inference without executing the spec.
    # Every proposed integer is checked independently against source and VM below.
    def self.evaluate(node,env)
      case node
      when Prism::IntegerNode then node.value
      when Prism::TrueNode then true
      when Prism::FalseNode then false
      when Prism::LocalVariableReadNode then env.fetch(node.name)
      when Prism::ParenthesesNode then evaluate(node.body,env)
      when Prism::StatementsNode
        raise ArgumentError unless node.body.one?
        evaluate(node.body.first,env)
      when Prism::ElseNode then evaluate(node.statements,env)
      when Prism::IfNode, Prism::UnlessNode
        inverted = Prism::UnlessNode === node
        other = inverted ? node.else_clause : node.subsequent
        test = evaluate(node.predicate,env)
        evaluate((!!test != inverted) ? node.statements : other,env)
      when Prism::AndNode then evaluate(node.left,env) && evaluate(node.right,env)
      when Prism::OrNode then evaluate(node.left,env) || evaluate(node.right,env)
      when Prism::CallNode
        raise ArgumentError if node.block || node.safe_navigation?
        left = evaluate(node.receiver,env)
        return !left if node.name == :! && !node.arguments
        if !node.arguments && Integer === left && %i[succ next pred +@ -@ ~ zero? negative? positive? even? odd?].include?(node.name)
          return left.public_send(node.name)
        end
        raise ArgumentError unless node.arguments&.arguments&.one?
        binary(left,node.name,evaluate(node.arguments.arguments.first,env))
      else raise ArgumentError
      end
    end

    ArithmeticFault = Class.new(ArgumentError)

    def self.binary(left,op,right)
      op = YarvSourceBridge::INTEGER_BINARY_ALIASES.fetch(op,op)
      raise ArgumentError unless Integer === left && Integer === right &&
        %i[+ - * / % == != < > <= >=].include?(op)
      raise ArithmeticFault if YarvSourceBridge::QUOTIENT_OPS.key?(op) && right.zero?
      left.public_send(op,right)
    end

    def self.parent_targets(node,available,scripts=nil)
      scripts ||= {}
      case node
      when Prism::CallNode
        text = YarvLiteralEval.literal(node,nil,scripts)
        text ? YarvLiteralEval.targets(text,available).filter_map { |s| s.name if s.depth == 1 } : []
      when Prism::LocalVariableWriteNode, Prism::LocalVariableOperatorWriteNode
        plan = YarvLiteralEval.script_assignment(node,scripts)
        scripts[node.name] = plan.text if plan
        names = node.depth == 1 ? [node.name] : []
        if Prism::LocalVariableWriteNode === node && Prism::CallNode === node.value && node.value.name == :eval
          names |= parent_targets(node.value,available,scripts)
        end
        names
      when Prism::StatementsNode, Prism::ParenthesesNode, Prism::IfNode, Prism::UnlessNode, Prism::ElseNode,
           Prism::WhileNode, Prism::UntilNode, Prism::BeginNode, Prism::EnsureNode, Prism::RescueNode
        node.compact_child_nodes.flat_map { |child| parent_targets(child,available,scripts) }.uniq
      else []
      end
    end

    SAVED_FRAMES = Object.new.freeze
    EXAMPLE_SCOPE = Object.new.freeze

    def self.replay_block(body,env)
      # Snapshot the visible names, but read their live values at each eval.
      env[EXAMPLE_SCOPE] = [env.keys - [SAVED_FRAMES],env.fetch(SAVED_FRAMES,{}).values]
      replay(body,env)
    ensure
      env.delete(EXAMPLE_SCOPE)
    end

    def self.replay_eval(node,env)
      sites = []
      text = YarvLiteralEval.literal(node,sites,env)
      owner = sites.first.saved
      private_vars = owner ? env.fetch(SAVED_FRAMES).fetch(owner) : {}
      names,outer_frames = env.fetch(EXAMPLE_SCOPE,[[],[]])
      caller = if owner && outer_frames.any? { |vars| vars.equal?(private_vars) }
                 env.slice(*names)
               else
                 env.except(SAVED_FRAMES,EXAMPLE_SCOPE)
               end
      program = YarvLiteralEval.parse(text,caller.keys,private_vars.keys)
      frame = caller.merge(private_vars)
      value = nil
      program.writes.each do |stmt|
        value = write_local(stmt,frame)
        (stmt.depth == 1 ? env : private_vars)[stmt.name] = value
      end
      program.result ? evaluate(program.result,frame) : value
    end

    def self.write_local(stmt,env)
      value = evaluate(stmt.value,env)
      if Prism::LocalVariableOperatorWriteNode === stmt
        value = binary(env.fetch(stmt.name),stmt.binary_operator,value)
      end
      env[stmt.name] = value
    end

    # Replay the selected path only. A fault unwinds the whole block.
    LOOP_STEPS = 128
    ExitLoop = Class.new(ArgumentError)
    NextIteration = Class.new(ArgumentError)
    RestartBody = Class.new(ArgumentError)

    def self.replay(node,env,terminal:true,budget:LOOP_STEPS.times)
      case node
      when Prism::StatementsNode
        node.body.each_with_index { |stmt,i| replay(stmt,env,budget:budget,terminal:terminal && i == node.body.size-1) }
      when Prism::ParenthesesNode then replay(node.body,env,budget:budget,terminal:terminal)
      when Prism::ElseNode then replay(node.statements,env,budget:budget,terminal:terminal)
      when Prism::BeginNode
        raise ArgumentError unless node.statements && (node.ensure_clause&.statements || node.rescue_clause) &&
          (!node.rescue_clause || YarvEnsure.zero_rescue?(node.rescue_clause)) &&
          (!node.else_clause || node.rescue_clause)
        begin
          replay(node.statements,env,terminal:false,budget:budget)
        rescue ArithmeticFault
          raise unless node.rescue_clause
          replay(node.rescue_clause.statements,env,terminal:false,budget:budget) if node.rescue_clause.statements
        else
          replay(node.else_clause.statements,env,terminal:false,budget:budget) if node.else_clause&.statements
        ensure
          replay(node.ensure_clause.statements,env,terminal:false,budget:budget) if node.ensure_clause&.statements
        end
      when Prism::WhileNode, Prism::UntilNode
        statements = YarvSourceBridge.loop_statements(node,allow_ensure:true)
        cleanup = node.statements.body.first.ensure_clause if node.begin_modifier?
        first = node.begin_modifier?
        while first || (!!evaluate(node.predicate,env) != (Prism::UntilNode === node))
          first = false
          begin
            budget.next
          rescue StopIteration
            raise ArgumentError, "loop budget exhausted"
          end
          begin
            begin
              replay(statements,env,terminal:false,budget:budget)
            ensure
              replay(cleanup.statements,env,terminal:false,budget:budget) if cleanup&.statements
            end
          rescue ExitLoop
            break
          rescue NextIteration
            next
          rescue RestartBody
            redo
          end
        end
      when Prism::RedoNode
        raise RestartBody
      when Prism::BreakNode, Prism::NextNode
        if node.arguments
          raise ArgumentError unless node.arguments.arguments.one?
          evaluate(node.arguments.arguments.first,env)
        end
        raise(Prism::BreakNode === node ? ExitLoop : NextIteration)
      when Prism::IfNode, Prism::UnlessNode
        inverted = Prism::UnlessNode === node
        other = inverted ? node.else_clause : node.subsequent
        branch = (!!evaluate(node.predicate,env) != inverted) ? node.statements : other
        replay(branch,env,terminal:terminal,budget:budget) if branch
      when Prism::LocalVariableWriteNode, Prism::LocalVariableOperatorWriteNode
        if (plan = YarvLiteralEval.script_assignment(node,env))
          env[node.name] = plan.text
        elsif YarvLiteralEval.capture?(node)
          (env[SAVED_FRAMES] ||= {})[node.name] = {}
        elsif (source = YarvLiteralEval.alias_source(node,env.fetch(SAVED_FRAMES,{}),allow_parent:true))
          env[SAVED_FRAMES][node.name] = env[SAVED_FRAMES].fetch(source)
        elsif Prism::LocalVariableWriteNode === node && YarvLiteralEval.literal(node.value,nil,env)
          env[node.name] = replay_eval(node.value,env)
        else
          write_local(node,env)
        end
      else
        # Terminal expressions without stores have their own outcome proof.
        if YarvLiteralEval.literal(node,nil,env)
          replay_eval(node,env)
        else
          evaluate(node,env) unless terminal
        end
      end
    end

    def self.environment(history,initial={})
      history.each_with_object(initial.dup) do |stmt,env|
        unless Prism::CallNode === stmt
          if (plan = YarvLiteralEval.script_assignment(stmt,env))
            env[stmt.name] = plan.text
            next
          elsif YarvLiteralEval.capture?(stmt)
            (env[SAVED_FRAMES] ||= {})[stmt.name] = {}
            next
          elsif (source = YarvLiteralEval.alias_source(stmt,env.fetch(SAVED_FRAMES,{})))
            env[SAVED_FRAMES][stmt.name] = env[SAVED_FRAMES].fetch(source)
            next
          end
          write_local(stmt,env)
          next
        end
        block = stmt.receiver&.block
        next unless Prism::BlockNode === block
        parents = parent_targets(block.body,env.keys - [SAVED_FRAMES],env.select { |_,v| String === v })
        next if parents.empty? && !env.key?(SAVED_FRAMES)
        frame = env.dup
        if env[SAVED_FRAMES]
          # Equal contents do not imply identity. Copy once per Binding.
          copies = {}.compare_by_identity
          frame[SAVED_FRAMES] = env[SAVED_FRAMES].transform_values { |vars| copies[vars] ||= vars.dup }
        end
        begin
          replay_block(block.body,frame)
        rescue ArithmeticFault
          # Keep only assignments completed before the exception.
        end
        parents.each { |name| env[name] = frame.fetch(name) }
        # Only bindings declared in the example survive block return.
        env[SAVED_FRAMES]&.each_key do |owner|
          env[SAVED_FRAMES][owner] = frame.fetch(SAVED_FRAMES).fetch(owner)
        end
      end
    end

    def matcher_certificate(row,index)
      node = row.delete(:matcher_call)
      block_id = row.delete(:exception_block)
      if block_id
        block = @blocks.fetch(block_id)
        outer = row.delete(:outer_call)
        scope,parent,defs,checks,initial = exception_state(row,outer,block)
        locals = block.fetch(10)
        raise ArgumentError unless locals == row.delete(:inner_names) && (parent & locals).empty?
        locals.each_with_index { |name,i| scope[name] = [parent.size+i,nil] }
        writes = row.delete(:inner_writes)
        if writes.any?
          before = initial
          defs << "def state0 : Nat → YarvVal := fun _ => .nilVal" if defs.empty?
          row["block_assignments"] = []
          entry = append_writes(node,writes,scope,defs,checks,row["block_assignments"],parent:parent)
          initial = "state#{checks.size}"
          changed = writes.select { |s| s.depth == 1 }.map(&:name).uniq
          unless changed.empty?
            raise ArgumentError unless outer
            row["parent_writes"] = changed.map(&:to_s)
            @parent_updates[outer.node_id] = ["Bound#{index}",before,scope.slice(*changed)]
          end
        end
        decoder = "decodeClosure #{parent.size} #{locals.size}"
        row["captures"] = parent.map(&:to_s)
      else
        scope,locals,defs,checks,initial = local_state(row,node)
        parent = []
        decoder = "decodeProc #{locals.size}"
      end
      segments = value_segments(node,exception_block:block_id,entry:entry)
      direct = %i[matches? does_not_match?].include?(node.name)
      actual = direct ? node : node.receiver
      factory = if node.name == :new
                  node
                else
                  direct ? node.receiver : node.arguments.arguments.first
                end
      captures = factory.arguments&.arguments || []
      # Nested expect evaluates its argument before construction. In a direct
      # predicate call a raising receiver prevents evaluation of that argument.
      with_actual = !row["constructor_only"] || row.key?("pre_constructor_actual")
      values = row.fetch("arguments").dup
      values << row.fetch(row["constructor_only"] ? "pre_constructor_actual" : "actual") if with_actual
      ns = "Bound#{index}"
      row.merge!("input_namespace"=>ns,"iseq_sha256"=>@digest,"node_id"=>node.node_id)
      defs << "def inputs : List Int := [#{values.map { |v| "(#{v})" }.join(', ')}]"
      defs << "def env : Nat → YarvVal := #{initial}"
      proofs = checks.each_index.map { |i| "write#{i}" }
      # getD 0 must not allow a missing zero-valued argument.
      checks << "inputs.length = #{captures.size + (with_actual ? 1 : 0)}"
      proofs << "rfl"
      groups = {1=>[captures,0]}
      groups[0] = [actual.arguments.arguments,captures.size] if with_actual
      groups.each do |i,(nodes,offset)|
        raw = YarvSourceBridge.check_block_segment(segments.fetch(i),branches:true,locals:locals,
                                                   captures:parent.size,integer_unary:true)
        defs << YarvSourceBridge.named_proc_block("raw#{i}",raw)
        defs << "def code#{i}_0 : List YarvInstr := []"
        stack = "stack"
        nodes.each_with_index do |arg,j|
          term,type = argument_plan(arg,scope)
          raise ArgumentError unless type == :int
          value = "(.int (inputs[#{offset+j}]?.getD 0))"
          plan = "plan#{i}_#{j}"
          code = "code#{i}_#{j}"
          defs << "def #{plan} : ProcPlan := #{term}"
          defs << "def code#{i}_#{j+1} := #{code} ++ #{plan}.lower #{code}.length"
          checks << "#{plan}.denote env = some #{value}"
          proofs << "rfl"
          stack = "#{value} :: #{stack}"
        end
        checks << "#{decoder} raw#{i} = some code#{i}_#{nodes.size}"
        checks << "(∀ stack, (#{decoder} raw#{i}).bind " \
          "(fun code => execArgument code code.length 0 stack env) = some (#{stack}, env))"
        proofs.push("rfl","(fun _ => rfl)")
      end
      <<~LEAN
        namespace #{ns}
        #{defs.join("\n")}
        def holds : Prop := #{checks.join(" ∧\n  ")}
        theorem checked : holds := ⟨#{proofs.join(", ")}⟩
        end #{ns}
      LEAN
    end
  end
end
