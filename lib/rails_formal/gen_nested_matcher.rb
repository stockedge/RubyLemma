# frozen_string_literal: true
require_relative "gen_nested_assign"
require_relative "gen_nested_loop"
require_relative "gen_predicate_bridge"

module RailsFormal
  module GenNestedMatcher
    extend GenMatcherTranslation
    module_function

    OPS = {opt_plus: [:+,"add"], opt_minus: [:-,"sub"], opt_mult: [:*,"mul"],
           opt_lt: [:<,"lt"], opt_le: [:<=,"le"], opt_gt: [:>,"gt"],
           opt_ge: [:>=,"ge"], opt_eq: [:==,"eq"]}.freeze

    def block_sequence(parent, call)
      loc = call.block.location
      where = [loc.start_line,loc.start_column,loc.end_line,loc.end_column]
      matches = parent.fetch(13).grep(Array).select do |ins|
        ins.first == :send && ins[1][:mid] == call.name && Array === ins[2] &&
          ins[2][9] == :block && ins[2][4][:code_location] == where
      end
      raise ArgumentError unless matches.one?
      matches.first[2]
    end

    def flatten_read(ins, inner, outer)
      case ins
      in [:getlocal_WC_1, Integer => slot] if slot.between?(3,outer+2)
        [:getlocal_WC_0,slot]
      in [:getlocal_WC_0 | :setlocal_WC_0, Integer => slot] if slot.between?(3,inner+2)
        [ins.first,slot+outer]
      else
        raise ArgumentError if Array === ins && ins.first.to_s.start_with?("getlocal","setlocal")
        ins
      end
    end

    def test_op(ins, width)
      case ins
      in [:getlocal_WC_0, slot] then ".read #{width+2-slot}"
      in [:putobject_INT2FIX_0_] then ".lit 0"
      in [:putobject_INT2FIX_1_] then ".lit 1"
      in [:putobject, true] then ".flag true"
      in [:putobject, false] then ".flag false"
      in [:putobject, Integer => n] then ".lit (#{n})"
      in [Symbol => op, Hash => info]
        mid, name = OPS.fetch(op)
        raise ArgumentError unless info == {mid: mid,flag: 16,orig_argc: 1}
        ".#{name}"
      else raise ArgumentError
      end
    end

    # A forward label closes all nested short-circuit branches targeting it.
    def tail_groups(ops,width)
      frames = []
      closed = {}
      current = []
      leaves = 1
      until ops.empty?
        ins = ops.shift
        if ins == [:dup]
          branch = ops.shift
          raise ArgumentError unless !current.empty? && leaves < 8 &&
            Array === branch && branch.size == 2 && [:branchif,:branchunless].include?(branch.first) &&
            ops.shift == [:pop]
          label = branch.last
          raise ArgumentError unless Symbol === label && /\Alabel_\d+\z/.match?(label.to_s) && !closed[label]
          frames << [label,branch.first == :branchif ? "Or" : "And",current]
          current = []
          leaves += 1
        elsif Symbol === ins
          raise ArgumentError if current.empty? || closed[ins] || frames.last&.first != ins
          closed[ins] = true
          while frames.last&.first == ins
            _,gate,left = frames.pop
            current = {gate:gate,left:left,right:current}
          end
        else
          raise ArgumentError unless Array === current
          current << test_op(ins,width)
        end
      end
      raise ArgumentError unless frames.empty? && !current.empty?
      current
    end

    # Recover the end of a short-circuit guard from its actual jump targets.
    # A nested dup/pop expression owns its own conditional jump.
    def short_circuit_choice(ops,width,depth,exit_op,finish)
      first = ops.each_index.find do |i|
        Array === ops[i] && ops[i].first == :branchunless && (i.zero? || ops[i-1] != [:dup])
      end
      return unless first
      negative = ops[first].last
      return unless Symbol === negative && /\Alabel_\d+\z/.match?(negative.to_s)
      target = ops.index(negative)
      return unless target && target > first+2 && ops[target-1] == exit_op
      boundary = (first...target).reverse_each.find { |i| ops[i] == [:branchunless,negative] }
      return unless boundary && boundary.positive? && ops[boundary-1] != [:dup]
      start_arm = boundary+1
      positive = ops[start_arm] if Symbol === ops[start_arm]
      return if positive && !/\Alabel_\d+\z/.match?(positive.to_s)
      start_arm += 1 if positive
      yes = ops[start_arm...(target-1)]
      no = ops.drop(target+1)
      return if yes.empty? || no.empty?
      guard = ops.take(boundary)
      parts = []
      start = 0
      guard.each_with_index do |op,i|
        next unless Array === op && [:branchif,:branchunless].include?(op.first)
        next if i.positive? && guard[i-1] == [:dup]
        gate = if op == [:branchunless,negative]
                 "And"
               elsif positive && op == [:branchif,positive]
                 "Or"
               else
                 return
               end
        return if parts.size >= 7
        parts << [gate,tail_groups(guard[start...i],width)]
        start = i+1
      end
      return if parts.empty? || (!!positive != parts.any? { |gate,_| gate == "Or" })
      tree = tail_groups(guard.drop(start),width)
      parts.reverse_each { |gate,left| tree = {gate:gate,left:left,right:tree} }
      {gate:"Choice",guard:tree,left:terminal_tree(yes,width,depth+1,exit_op,finish),
       right:terminal_tree(no,width,depth+1,exit_op,finish)}
    end

    # Each non-fallthrough arm must end in the same exit instruction.
    def terminal_tree(ops,width,depth = 0,exit_op = [:leave],finish = nil)
      if depth.zero?
        labels = ops.grep(Symbol)
        raise ArgumentError unless labels.uniq.size == labels.size
      end
      # CRuby can thread a dup/branch from either arm directly to the
      # final leave or the shared assignment. Only that label is in scope.
      if depth.zero? && exit_op == [:leave] && Symbol === ops.last &&
          ops.any? { |op| op == [:branchif,ops.last] || op == [:branchunless,ops.last] }
        finish = ops.last
        ops = ops[0...-1]
      end
      index = ops.each_index.find do |i|
        Array === ops[i] && [:branchif,:branchunless].include?(ops[i].first) &&
          (i.zero? || ops[i-1] != [:dup])
      end
      # A short-circuit operand may itself choose between two results.
      # Split only at a jump past the entire choice, never at a local join.
      if finish && index && depth < 8
        split = (1...index).find do |i|
          ops[i-1] == [:dup] && (ops[i] == [:branchif,finish] || ops[i] == [:branchunless,finish])
        end
        if split
          raise ArgumentError unless ops[split+1] == [:pop]
          gate = ops[split].first == :branchif ? "Or" : "And"
          return {gate:gate,left:tail_groups(ops.take(split-1),width),
                  right:terminal_tree(ops.drop(split+2),width,depth+1,exit_op,finish)}
        end
      end
      # Both arms of a left-hand choice must rejoin immediately before
      # dup. Only the subsequent short-circuit branch may skip the RHS.
      if finish && index && depth < 8
        target = ops.index(ops[index].last)
        jump = ops[target-1] if target && target > index
        if Array === jump && jump.first == :jump && jump != exit_op
          join = ops.index(jump.last)
          if join && join > target && ops[join+1] == [:dup]
            # A mixed chain can join at another dup before the final
            # exit. Reparse the entire prefix below, checking every jump.
            branch = ops[join+2]
            while Array === branch && [:branchif,:branchunless].include?(branch.first) && branch.last != finish
              next_join = ops.index(branch.last)
              raise ArgumentError unless next_join && next_join > join+3 && ops[next_join+1] == [:dup]
              join = next_join
              branch = ops[join+2]
            end
            raise ArgumentError unless (branch == [:branchif,finish] || branch == [:branchunless,finish]) &&
              ops[join+3] == [:pop]
            gate = branch.first == :branchif ? "Or" : "And"
            left = joined_choice(ops.take(join+1),width,depth+1)
            return {gate:gate,left:left,right:terminal_tree(ops.drop(join+4),width,depth+1,exit_op,finish)}
          end
        end
      end
      choice = short_circuit_choice(ops,width,depth,exit_op,finish) if depth < 8
      return choice if choice
      unless index
        if finish && ops.any? { |op| op == [:branchif,finish] || op == [:branchunless,finish] }
          ops = ops + [finish]
        end
        return tail_groups(ops,width)
      end
      branch = ops.fetch(index)
      label = branch.last
      raise ArgumentError unless depth < 8 && branch.size == 2 &&
        Symbol === label && /\Alabel_\d+\z/.match?(label.to_s)
      target = ops.index(label)
      raise ArgumentError unless target && target > index+2 && ops[target-1] == exit_op
      guard = tail_groups(ops.take(index),width)
      yes = terminal_tree(ops[(index+1)...(target-1)],width,depth+1,exit_op,finish)
      no = terminal_tree(ops.drop(target+1),width,depth+1,exit_op,finish)
      yes,no = no,yes if branch.first == :branchif
      {gate:"Choice",guard:guard,left:yes,right:no}
    end

    def joined_choice(ops, width, depth = 0)
      finish = ops.last
      raise ArgumentError unless Symbol === finish && /\Alabel_\d+\z/.match?(finish.to_s)
      body = ops[0...-1]
      raise ArgumentError if body.include?(finish)
      tree = terminal_tree(body,width,depth,[:jump,finish],finish)
      raise ArgumentError unless Hash === tree && (tree[:gate] == "Choice" ||
        (%w[And Or].include?(tree[:gate]) && Hash === tree[:left] && tree[:left][:gate] == "Choice"))
      tree
    end

    def replace_reads(tree,loads)
      if Array === tree
        if tree.one? && loads.key?(tree.first)
          read = Integer(tree.first.delete_prefix(".read "),10)
          return loads.fetch(tree.first).merge(read:read)
        end
        raise ArgumentError if tree.any? { |token| loads.key?(token) }
        return tree
      end
      tree = tree.merge(guard:replace_reads(tree[:guard],loads)) if tree[:guard]
      tree.merge(left:replace_reads(tree.fetch(:left),loads),right:replace_reads(tree.fetch(:right),loads))
    end

    # Consume straight-line integer stores before the Boolean control-flow graph.
    def integer_updates(ops,width)
      updates = []
      loop do
        stop = ops.index { |op| Array === op && op.first == :setlocal_WC_0 }
        break unless stop
        rhs = ops.take(stop)
        break unless rhs.all? do |op|
          next false unless Array === op
          next op.size == 2 && Integer === op.last if op.first == :putobject
          %i[getlocal_WC_0 putobject_INT2FIX_0_ putobject_INT2FIX_1_ opt_plus opt_minus opt_mult].include?(op.first)
        end
        raise ArgumentError if rhs.empty?
        instructions = rhs.map { |op| test_op(op,width) }
        updates << "(#{width+2-ops[stop].last}, [#{instructions.join(', ')}])"
        ops.shift(stop+1)
      end
      updates
    end

    def joined_tail(ops,width,updates=[])
      labels = ops.grep(Symbol)
      raise ArgumentError unless labels.uniq.size == labels.size
      stores = ops.each_index.select { |i| Array === ops[i] && ops[i].first == :setlocal_WC_0 }
      raise ArgumentError unless stores.size.between?(1,32)
      tail = ops.drop(stores.last+1)
      loads = {}
      start = 0
      index = 0
      stores.each do |store|
        slot = ops.fetch(store).last
        token = test_op([:getlocal_WC_0,slot],width)
        rhs = ops[start...store]
        start = store+1
        uses_bool = rhs.any? do |op|
          Array === op && op.first == :getlocal_WC_0 && loads.key?(test_op(op,width))
        end
        unless uses_bool
          integer = integer_updates(rhs + [ops.fetch(store)],width)
          unless integer.empty?
            updates.concat(integer)
            loads.delete(token)
            next
          end
        end
        raise ArgumentError if index >= 8
        choice = rhs.any? { |op| Array === op && op.first == :jump }
        tree = choice ? joined_choice(rhs,width) : tail_groups(rhs,width)
        # Resolve against the previous versions before replacing this slot.
        value = replace_reads(tree,loads)
        loads[token] = {gate:"Reload",store:width+2-slot,value:value,index:index,version:updates.size}
        index += 1
      end
      replace_reads(terminal_tree(tail,width),loads)
    end

    RELOAD = <<~LEAN
      def nestedReload (store read : Nat) (value : Option Bool) : Option Bool :=
        if read = store then value else none

      theorem nestedReloadCorrect {slot : Nat} {value : Option Bool} {b : Bool}
          (h : value = some b) : nestedReload slot slot value = some b := by
        simp [nestedReload, h]
    LEAN

    def emit_tail(tree,prefix,joins,steps,bindings)
      raise ArgumentError if steps.size >= 512
      if Array === tree
        steps << "exact rfl"
        return "#{prefix.last} [#{tree.join(', ')}]"
      end
      gate = tree.fetch(:gate)
      joins << gate
      steps << "apply nested#{gate}Correct"
      if gate == "Reload"
        value = emit_tail(tree.fetch(:value),prefix.take(tree.fetch(:version)+1),joins,steps,bindings)
        bindings[tree.fetch(:index)] = value
        return "nestedReload #{tree[:store]} #{tree[:read]} saved#{tree[:index]}"
      end
      if gate == "Choice"
        guard = emit_tail(tree.fetch(:guard),prefix,joins,steps,bindings)
      end
      left = emit_tail(tree.fetch(:left),prefix,joins,steps,bindings)
      right = emit_tail(tree.fetch(:right),prefix,joins,steps,bindings)
      return "nestedChoice (#{guard}) (fun _ => #{left}) (fun _ => #{right})" if guard
      "nested#{gate} (#{left}) (fun _ => #{right})"
    end

    CHOICE = <<~LEAN
      def nestedChoice (guard : Option Bool) (yes no : Unit → Option Bool) : Option Bool :=
        match guard with
        | none => none
        | some g => if g then yes () else no ()

      theorem nestedChoiceCorrect {guard : Option Bool} {yes no : Unit → Option Bool} {g y n : Bool}
          (hg : guard = some g) (hy : yes () = some y) (hn : no () = some n) :
          nestedChoice guard yes no = some ((g && y) || (!g && n)) := by
        rw [hg]
        cases g <;> simp [nestedChoice, hy, hn]
    LEAN

    def gate_source(joins)
      joins.uniq.map do |gate|
        next RELOAD if gate == "Reload"
        next CHOICE if gate == "Choice"
        op,stop = gate == "And" ? ["&&","false"] : ["||","true"]
        <<~LEAN
          def nested#{gate} (left : Option Bool) (right : Unit -> Option Bool) : Option Bool :=
            match left with
            | none => none
            | some #{stop} => some #{stop}
            | _ => right ()

          theorem nested#{gate}Correct {l : Option Bool} {r : Unit -> Option Bool} {a b : Bool}
              (hl : l = some a) (hr : r () = some b) :
              nested#{gate} l r = some (a #{op} b) := by
            rw [hl]
            cases a <;> simp [nested#{gate}, hr]
        LEAN
      end.join("\n")
    end

    def certificate(source, compiled, invariant_steps: false)
      parsed = Prism.parse(source)
      raise ArgumentError unless parsed.success? && parsed.value.statements.body.one?
      node = parsed.value.statements.body.first
      block_certificate(node, (compiled || RubyVM::InstructionSequence.compile(source)).to_a,invariant_steps:invariant_steps)
    end

    def matcher_ops(seq,inner,outer)
      ops = seq[13].reject { |v| Integer === v || (Symbol === v && v.to_s.start_with?("RUBY_EVENT_")) }
                   .map { |ins| flatten_read(ins, inner, outer) }
      ops.shift if ops.first == [:nop]
      raise ArgumentError unless ops.pop == [:leave]
      ops
    end

    def path_render(node,call,body,stmts,args,location)
      raise ArgumentError unless node.block.body.body == [call]
      match = call.copy(block:call.block.copy(body:body.copy(body:stmts)))
      projected = node.copy(block:node.block.copy(body:node.block.body.copy(body:[match])))
      predicate = GenAutoMatcher.decode(projected,node.arguments.arguments.first.unescaped,args,location)
      GenPredicateBridge.render(predicate,:bool,[256],args.size) || raise(ArgumentError)
    end

    def branch_arms(branch)
      inverted = Prism::UnlessNode === branch
      other = inverted ? branch.else_clause : branch.subsequent
      positive = branch.statements&.body || []
      negative = case other
                 when Prism::ElseNode then other.statements&.body || []
                 when Prism::IfNode then [other]
                 when nil then []
                 else raise ArgumentError
                 end
      inverted ? [negative,positive] : [positive,negative]
    end

    # Execute the forward instruction graph alongside each projected source path.
    class IntegerPaths
      include GenNestedMatcher
      include GenNestedLoop

      def initialize(node,call,seq,captures,ops,initial,vars)
        @node,@call,@seq,@ops,@initial,@vars = node,call,seq,ops,initial,vars
        @width = @seq[10].size + captures.size
        @args = captures.each_index.map { |i| GenSatisfy::LocalTerm.new([{"op"=>"capture","index"=>i+1},:int]) }
        @bindings = captures.map(&:to_s).zip(@args).to_h.merge(seq[10].first.to_s=>:actual)
        @read = Prism.parse("local = 0; local").value.statements.body.last
        @labels = {}
        ops.each_with_index do |op,i|
          next unless Symbol === op
          raise ArgumentError unless /\Alabel_\d+\z/.match?(op.to_s) && !@labels.key?(op)
          @labels[op] = i
        end
        @seen = {}
        @claims = []
        @steps = []
        @branches = 0
      end

      def certificate(pre,rest,invariant_steps)
        @invariant_steps = invariant_steps
        expression,rendered = walk(0,pre,rest,[])
        raise ArgumentError unless @seen.size == @ops.size
        model = %w[GenNestedMatcher GenNestedInteger].map do |name|
          File.read(File.expand_path("../../Rails/#{name}.lean.inc",__dir__),encoding:"UTF-8")
        end.join("\n")
        GenAudit.base("GenNestedAssign") + model + CHOICE + @claims.join("\n") + <<~LEAN

          def nestedModel (#{@vars.join(' ')} : Int) : Option Bool :=
            #{expression}

          set_option maxRecDepth 4096 in
          theorem nestedMatcherTranslation (#{@vars.join(' ')} : Int) :
              nestedModel #{@vars.join(' ')} = some #{rendered} := by
            unfold nestedModel
            #{@steps.join("\n  ")}
        LEAN
      end

      private

      def target(pc,op)
        raise ArgumentError unless op.size == 2 && @labels.fetch(op.last) > pc
        @labels.fetch(op.last)
      end

      def advance(pc)
        while pc < @ops.size
          op = @ops.fetch(pc)
          @seen[pc] = true
          if Symbol === op
            pc += 1
          elsif Array === op && op.first == :jump
            pc = target(pc,op)
          else
            break
          end
        end
        pc
      end

      def claim(path,updates,slot)
        raise ArgumentError if @claims.size >= 128
        probe = @call.block.body.copy(body:path + [@read.copy(name:path.last.name)])
        term = GenSatisfy.send(:statements_term,probe,@bindings)
        raise ArgumentError unless term && term.last == :int
        value = GenPredicateBridge.render(term.first,:int,[256],@args.size)
        raise ArgumentError unless value
        @claims << <<~LEAN
          set_option maxRecDepth 4096 in
          theorem nestedJoin#{@claims.size}Slot#{slot} (#{@vars.join(' ')} : Int) :
            (NestedAssign.integerState #{@initial} [#{updates.join(', ')}]).bind
              (fun slots => slots[#{slot}]?.join) = some (.atom #{value}) := by rfl
        LEAN
      end

      def walk(pc,path,rest,updates)
        stmt = rest.first
        return counted_loop(pc,path,rest,updates) if loop_node?(stmt)
        pc = advance(pc)
        start = pc
        while pc < @ops.size
          op = @ops.fetch(pc)
          raise ArgumentError unless Array === op
          @seen[pc] = true
          break if [:setlocal_WC_0,:branchunless,:branchif].include?(op.first)
          pc += 1
        end
        ops = @ops[start...pc]
        if rest.size > 1 && (Prism::LocalVariableWriteNode === stmt || Prism::LocalVariableOperatorWriteNode === stmt)
          slot = @seq[10].index(stmt.name)
          raise ArgumentError unless slot && @ops[pc] == [:setlocal_WC_0,@width+2-slot] && updates.size < 32
          ops << @ops[pc]
          next_updates = updates + integer_updates(ops,@width)
          raise ArgumentError unless ops.empty?
          claim(path+[stmt],next_updates,slot)
          return walk(pc+1,path+[stmt],rest.drop(1),next_updates)
        end
        raise ArgumentError unless rest.one? || Prism::IfNode === stmt || Prism::UnlessNode === stmt
        expr = rest.one? ? stmt : stmt.predicate
        rendered = path_render(@node,@call,@call.block.body,path+[expr],@args,@seq[4][:code_location])
        tests = ops.map { |op| test_op(op,@width) }
        model = "NestedAssign.matcherInts #{@initial} [#{updates.join(', ')}] [#{tests.join(', ')}]"
        if rest.one?
          raise ArgumentError unless pc == @ops.size
          @steps << "exact rfl"
          return [model,rendered]
        end
        branch = @ops.fetch(pc)
        raise ArgumentError unless [:branchif,:branchunless].include?(branch.first) && (@branches += 1) <= 31
        @steps.concat(["apply nestedChoiceCorrect","exact rfl"])
        entries = [pc+1,target(pc,branch)]
        entries.reverse! if branch.first == :branchif
        (yes,y),(no,n) = entries.zip(branch_arms(stmt)).map do |entry,arm|
          walk(entry,path,arm+rest.drop(1),updates)
        end
        ["nestedChoice (#{model}) (fun _ => #{yes}) (fun _ => #{no})",
         "((#{rendered} && #{y}) || (!#{rendered} && #{n}))"]
      end
    end

    def integer_branch(node,call,seq,captures,position,invariant_steps)
      body = call.block.body.body
      multi = body.take_while { |stmt| Prism::MultiWriteNode === stmt }
      inner = seq[10].size
      ops = matcher_ops(seq,inner,captures.size)
      split = ops.index { |op| Array === op && [:jump,:branchif,:branchunless].include?(op.first) }
      raise ArgumentError unless split
      stores = (0...split).select { |i| Array === ops[i] && ops[i].first == :setlocal_WC_0 }
      last = multi.empty? ? -1 : stores[-1-(position-multi.size)]
      raise ArgumentError unless last
      frame = seq.dup
      frame[13] = ops.shift(last+1)
      assignments = GenNestedAssign.decode(frame,inner+captures.size)
      vars = ["x"] + captures.each_index.map { |i| "x#{i+1}" }
      locals = ["some (.atom x)"] + ["none"]*(inner-1) + vars.drop(1).map { |v| "some (.atom #{v})" }
      initial = "[#{locals.join(', ')}] [#{assignments.join(', ')}]"
      IntegerPaths.new(node,call,seq,captures,ops,initial,vars).certificate(multi,body.drop(multi.size),invariant_steps)
    end

    def block_certificate(node, enclosing, invariant_steps: false)
      raise ArgumentError unless Prism::CallNode === node && node.name == :define &&
        Prism::BlockNode === node.block && Prism::SymbolNode === node.arguments&.arguments&.first
      calls, = GenMatcherDsl.bodies(node.block)
      raise ArgumentError unless calls&.one? && calls.first.name == :match
      call = calls.first
      parent = block_sequence(enclosing, node)
      seq = block_sequence(parent, call)
      captures = block_names(node.block,parent)
      actual = block_names(call.block,seq,locals:true)
      raise ArgumentError unless captures && actual&.one? && captures.size <= 32 &&
        (captures & seq[10]).empty? && seq[10].size <= 64
      body = call.block.body
      raise ArgumentError unless Prism::StatementsNode === body && body.body.size.between?(1,33)
      writes = body.body[0...-1]
      position = writes.index { |stmt| [Prism::IfNode,Prism::UnlessNode,Prism::WhileNode,Prism::UntilNode].any? { |type| type === stmt } }
      return integer_branch(node,call,seq,captures,position,invariant_steps) if position
      if seq[13].include?(GenNestedLoop::POWER_CALL)
        return PowerPredicate.new.build(node,call,seq,captures)
      end
      if writes.empty?
        result = body.body.last
        conditional = Prism::IfNode === result || Prism::UnlessNode === result
        literal = seq[13].any? { |op| op == [:putobject,true] || op == [:putobject,false] }
        compound = (Prism::AndNode === result || Prism::OrNode === result) &&
          seq[13].any? { |op| Array === op && op.first == :jump }
        raise ArgumentError unless conditional || literal || compound
      end
      count = writes.reverse.take_while do |stmt|
        Prism::LocalVariableWriteNode === stmt || Prism::LocalVariableOperatorWriteNode === stmt
      end.size
      writes.pop(count)
      raise ArgumentError unless writes.all?(Prism::MultiWriteNode)
      args = captures.each_index.map { |i| GenSatisfy::LocalTerm.new([{"op"=>"capture","index"=>i+1},:int]) }
      predicate = GenAutoMatcher.decode(node,node.arguments.arguments.first.unescaped,args,seq[4][:code_location])
      rendered = GenPredicateBridge.render(predicate,:bool,[256],captures.size)
      raise ArgumentError unless rendered

      inner = seq[10].size
      width = inner + captures.size
      ops = matcher_ops(seq,inner,captures.size)
      stores = ops.each_index.select { |i| Array === ops[i] && ops[i].first == :setlocal_WC_0 }
      last = writes.empty? ? -1 : stores[-1-count]
      raise ArgumentError unless last
      frame = seq.dup
      frame[13] = ops.take(last+1)
      assignments = GenNestedAssign.decode(frame,width)
      tail = ops.drop(last+1)
      updates = integer_updates(tail,width)
      joined = count > updates.size
      tree = joined ? joined_tail(tail,width,updates) : terminal_tree(tail,width)
      count -= updates.size
      raise ArgumentError if count.negative?
      vars = ["x"] + captures.each_index.map { |i| "x#{i+1}" }
      locals = ["some (.atom x)"] + ["none"]*(inner-1) + vars.drop(1).map { |v| "some (.atom #{v})" }
      model = File.read(File.expand_path("../../Rails/GenNestedMatcher.lean.inc",__dir__), encoding:"UTF-8")
      joins = []
      steps = ["unfold nestedModel"]

      initial = "[#{locals.join(', ')}] [#{assignments.join(', ')}]"
      prefix = ["NestedAssign.matcher #{initial}"]
      unless updates.empty?
        model << File.read(File.expand_path("../../Rails/GenNestedInteger.lean.inc",__dir__),encoding:"UTF-8")
        1.upto(updates.size) do |n|
          prefix << "NestedAssign.matcherInts #{initial} [#{updates.take(n).join(', ')}]"
        end
        model << <<~LEAN

          set_option maxRecDepth 4096 in
          theorem nestedUpdatesValid (#{vars.join(' ')} : Int) :
            (NestedAssign.integerState #{initial} [#{updates.join(", ")}]).isSome = true := by rfl
        LEAN
      end
      bindings = {}
      expression = emit_tail(tree,prefix,joins,steps,bindings)
      raise ArgumentError unless bindings.size == count
      bindings.sort.reverse_each { |index,value| expression = "let saved#{index} := #{value}\n  #{expression}" }
      unless joined || compound || joins.include?("Choice")
        steps.insert(1,"try simp only [Bool.and_assoc, Bool.or_assoc]")
      end
      proof = joins.empty? ? " rfl" : "\n  " + steps.join("\n  ")
      # Infer the result from the instruction tree first. Only then compare
      # with the original predicate, up to associativity without reordering.
      if joins.include?("Choice") && joins.intersect?(%w[And Or])
        derivation = steps.drop(1)
        proof = "\n  " + (["unfold nestedModel","apply Eq.trans"] + derivation +
          ["first | rfl | simp only [Bool.and_assoc, Bool.or_assoc]"]).join("\n  ")
      elsif joined && %w[And Or].include?(tree[:gate]) && tree[:right].is_a?(Hash) &&
          tree[:right][:gate] == tree[:gate]
        assoc = tree[:gate] == "And" ? "Bool.and_assoc" : "Bool.or_assoc"
        tactics = steps.drop(1).join("\n      ")
        proof = "\n  unfold nestedModel\n  first\n    | #{tactics}\n    | rw [#{assoc}]\n      #{tactics}"
      end
      GenAudit.base("GenNestedAssign") + model + <<~LEAN

        #{gate_source(joins)}
        def nestedModel (#{vars.join(' ')} : Int) : Option Bool :=
          #{expression}

        set_option maxRecDepth 4096 in
        theorem nestedMatcherTranslation (#{vars.join(' ')} : Int) :
          nestedModel #{vars.join(' ')} = some #{rendered} := by#{proof}
      LEAN
    end

    def check(source, dir, compiled: nil, invariant_steps: false)
      report = {"status"=>"unknown","whole_program"=>"unknown","scope"=>"nested_match_predicate",
                "sha256_source"=>Digest::SHA256.hexdigest(source)}
      text = certificate(source,compiled,invariant_steps:invariant_steps)
      report.merge(GenAudit.verify(dir,"nested_matcher.lean",text))
    rescue ArgumentError, KeyError, IndexError, SyntaxError, SystemStackError
      report.merge("reason"=>"unsupported_shape")
    end
  end
end

require_relative "gen_nested_power_predicate"
