# frozen_string_literal: true

module RailsFormal
  # CRuby emits both an inline cleanup and a child ISeq for exceptional exit.
  module YarvEnsure
    B = YarvSourceBridge
    Certificate = Struct.new(:term,:raw,:definitions,:claims,:rescues,:cleanup,:expanded,:private_slots)
    module_function

    def block_statements(body)
      return body.body if Prism::StatementsNode === body && !body.body.empty?
      return [body] if Prism::BeginNode === body && (body.ensure_clause || body.rescue_clause)
      raise ArgumentError
    end

    def stores(statements,scope,parents)
      raise ArgumentError unless statements && statements.all? { |s|
        Prism::LocalVariableWriteNode === s || Prism::LocalVariableOperatorWriteNode === s
      }
      entries = B.statement_prefix(statements,scope,parents)
      "[#{entries.map { |i,e| "(#{i},#{e})" }.join(', ')}]"
    end

    def zero_rescue?(node)
      node && !node.reference && !node.subsequent && node.exceptions.one? &&
        Prism::ConstantReadNode === node.exceptions.first && node.exceptions.first.name == :ZeroDivisionError
    end

    def handler_ops(child,locals,parents,kind: :ensure,eval_sites:[],temps:[],slots:{},owners:{},scripts:{})
      raise ArgumentError unless child[9] == kind && child[10] == [:$!] &&
        child[11] == {} && child[12] == []
      ops = child.fetch(13).reject { |i| Integer === i || (Symbol === i && i.to_s.start_with?("RUBY_EVENT_")) }
      raise ArgumentError unless ops.pop(2) == [[:getlocal_WC_0,3],[:throw,0]]
      if kind == :rescue
        raise ArgumentError unless ops.shift(5) == [[:getlocal_WC_0,3],[:putnil],[:putobject,true],
          [:getconstant,:ZeroDivisionError],[:checkmatch,3]]
        branch,jump,matched = ops.shift(3)
        missed = ops.pop
        raise ArgumentError unless Symbol === matched && Symbol === missed && matched != missed &&
          branch == [:branchif,matched] && jump == [:jump,missed] && ops.last == [:leave]
        B.label_number(matched)
        B.label_number(missed)
      end
      # The child adds one lexical level. Its own only slot contains $!.
      mapped = ops.map do |ins|
        raise ArgumentError unless Array === ins
        op,slot,depth = ins
        case op
        when :getlocal, :setlocal
          raise ArgumentError unless ins.size == 3 && depth == 2
          [op == :getlocal ? :getlocal_WC_1 : :setlocal_WC_1,slot]
        when :getlocal_WC_1, :setlocal_WC_1
          raise ArgumentError unless ins.size == 2
          [op == :getlocal_WC_1 ? :getlocal_WC_0 : :setlocal_WC_0,slot]
        when :getlocal_WC_0, :setlocal_WC_0
          raise ArgumentError
        else ins
        end
      end
      mapped = YarvLiteralEval.expand(mapped,parents,eval_sites,temps,slots,owners:owners,scripts:scripts,block_locals:locals.take(locals.size-temps.size))
      B.check_block_segment(mapped,branches:true,locals:locals,captures:parents.size,writable:true,integer_unary:true)
    end

    def scoped_eval(text,parents,scope,site)
      frame = scope.dup
      owner = site.saved && (scope.fetch(site.saved)[3] || site.saved)
      shared = parents.include?(owner) ? [] : scope.keys.grep(Symbol) - parents
      scope.each do |key,slot|
        next unless Array === key && key.first == owner
        frame[key.last] = slot
        shared << key.last if site.saved
      end
      [YarvLiteralEval.parse(text,parents,shared),frame]
    end

    def arm_steps(statements,scope,parents,eval_sites,scripts={})
      statements.flat_map do |stmt|
        text = YarvLiteralEval.arm_literal(stmt,eval_sites,scripts)
        unless text
          raise ArgumentError unless Prism::LocalVariableWriteNode === stmt || Prism::LocalVariableOperatorWriteNode === stmt
          next B.statement_prefix([stmt],scope,parents).map { |i,e| "(.store #{i} #{e})" }
        end
        program,frame = scoped_eval(text,parents,scope,eval_sites.last)
        writes = program.writes.dup
        value = program.result || writes.pop
        steps = arm_steps(writes,frame,parents,eval_sites)
        outer = Prism::LocalVariableWriteNode === stmt
        if outer
          raise ArgumentError unless stmt.depth == (parents.include?(stmt.name) ? 1 : 0)
          dst = scope.fetch(stmt.name).first
        end
        if program.result
          e,type = B.expression(value,frame,outcomes:true)
          steps << (outer ? "(.store #{dst} #{e})" : "(.drop #{e})")
        else
          i,e,type = B.assignment(value,frame,outcomes:true,depth:value.depth)
          steps << (outer ? "(.evalStore #{i} #{dst} #{e})" : "(.evalDrop #{i} #{e})")
        end
        raise ArgumentError unless type == :int
        scope[stmt.name] = [dst,:int] if outer
        steps
      end
    end

    def protected_body(statements,scope,parents,terminal,eval_sites,scripts)
      raise ArgumentError if !statements || statements.empty?
      steps = arm_steps(statements[0...-1],scope,parents,eval_sites,scripts)
      ending = arm_end(statements.last,steps,scope,parents,terminal,eval_sites,scripts)
      ["[#{steps.join(', ')}]",ending]
    end

    def arm_end(last,steps,scope,parents,terminal,eval_sites,scripts)
      if (text = YarvLiteralEval.arm_literal(last,eval_sites,scripts))
        program,scope = scoped_eval(text,parents,scope,eval_sites.last)
        writes = program.writes
        if program.result
          value = Prism::LocalVariableWriteNode === last ? last.copy(value:program.result) : program.result
          steps.concat(arm_steps(writes,scope,parents,eval_sites))
          return arm_end(value,steps,scope,parents,terminal,eval_sites,scripts)
        end
        steps.concat(arm_steps(writes[0...-1],scope,parents,eval_sites))
        i,e,type = B.assignment(writes.last,scope,outcomes:true,depth:writes.last.depth)
        raise ArgumentError unless type == :int
        if Prism::LocalVariableWriteNode === last
          raise ArgumentError unless last.depth == (parents.include?(last.name) ? 1 : 0)
          dst = scope.fetch(last.name).first
          return "(.evalStore #{i} #{dst} #{e} #{terminal})"
        end
        return "(.#{terminal ? 'assign' : 'evalDrop'} #{i} #{e})"
      end
      assignment = Prism::LocalVariableWriteNode === last || Prism::LocalVariableOperatorWriteNode === last
      if assignment && !terminal
        steps.concat(arm_steps([last],scope,parents,eval_sites))
        return ".discard"
      end

      if Prism::CallNode === last && last.name == :raise && !last.receiver && !last.block &&
         last.arguments&.arguments&.one? && Prism::StringNode === (message = last.arguments.arguments.first)
        return "(.raiseLiteral #{message.unescaped.bytes.inspect} #{terminal})"
      end
      if assignment
        i,e,type = B.assignment(last,scope,outcomes:true,depth:parents.include?(last.name) ? 1 : 0)
        result = "(.assign #{i} #{e})"
      else
        e,type = B.expression(last,scope,outcomes:true)
        result = "(.#{terminal ? 'value' : 'drop'} #{e})"
      end
      raise ArgumentError unless type == :int
      result
    end

    def script_claims(label,plan,ops)
      raise ArgumentError unless plan.ops == ops
      return ["",[]] if ops.one?
      raw = ops.map { |op| op == YarvLiteralEval::STRING_PLUS ? "none" : "some #{op.last.bytes.inspect}" }
      defs = "def #{label} : ScriptExpr := #{plan.tree}\n" \
             "def #{label}Code : List (Option (List Nat)) := [#{raw.join(', ')}]\n"
      [defs,["#{label}.code = #{label}Code",
             "ScriptExpr.run #{label}Code [] = some [#{plan.text.bytes.inspect}]"]]
    end

    def compile(nodes,scope,parents,locals,code,inherited:[])
      index = nodes.index { |s| Prism::BeginNode === s || Prism::WhileNode === s || Prism::UntilNode === s }
      raise ArgumentError unless index
      aliases,roots,owners = {},{},{}
      names,slots = {},{}
      # Flatten WC_1 after the original WC_0 slots, excluding synthetic eval locals.
      parents.each do |name|
        idx,_,flag,source = scope.fetch(name)
        next unless Integer === flag
        aliases[name] = source if source
        slot = locals.size + parents.size + 2 - idx
        names[name] = slot
        slots[slot] = flag
      end
      numeric,scripts,script_ops = [],YarvLiteralEval.parent_scripts(scope,parents),{}
      _,_,main = YarvLiteralEval.captures(nodes.take(index),locals,code.fetch(13),
                                         aliases:aliases,names:names,slots:slots,stores:numeric,scripts:scripts,script_ops:script_ops,parents:parents)
      script_names = scripts.keys.to_h do |name|
        slot = parents.include?(name) ? locals.size+parents.size+2-parents.index(name) : locals.size+2-locals.index(name)
        [name,slot]
      end
      script_slots = scripts.to_h { |name,text| [script_names.fetch(name),text] }
      prefix = stores(numeric,scope,parents)
      aliases.each do |dst,src|
        roots[dst] = roots.fetch(src,src)
        owners[names.fetch(dst)] = names.fetch(roots.fetch(dst))
      end
      node,*rest = nodes.drop(index)
      looping = Prism::WhileNode === node || Prism::UntilNode === node
      if looping
        raise ArgumentError unless node.begin_modifier? && node.statements&.body&.one?
        wrapper = node.statements.body.first
      else
        wrapper = node
      end
      raise ArgumentError unless Prism::BeginNode === wrapper
      cleanup = wrapper.ensure_clause
      clause = wrapper.rescue_clause
      raise ArgumentError if wrapper.else_clause && !clause
      raise ArgumentError unless cleanup || clause
      raise ArgumentError if clause && (looping || !zero_rescue?(clause))
      B.check_block_header(code,[],locals)
      # A saved Binding owns a private table. Fresh eval calls still
      # require initialization within the same fragment.
      temps = [wrapper,clause,wrapper.else_clause,cleanup].compact.flat_map do |arm|
        Array(arm.statements&.body).flat_map do |stmt|
          sites = []
          text = YarvLiteralEval.arm_literal(stmt,sites,scripts)
          next [] unless text
          owner = sites.first.saved
          owner = roots.fetch(owner,owner)
          YarvLiteralEval.targets(text,parents).filter_map do |s|
            next unless s.depth.zero?
            next if locals.include?(s.name) && !parents.include?(owner)
            [owner,s.name]
          end
        end
      end.uniq
      temps |= inherited
      shadowed = []
      private_slots = {}
      temps.each_with_index do |key,i|
        if (local = locals.index(key.last))
          # Only an example binding excludes the current block's lexical locals.
          raise ArgumentError unless parents.include?(key.first)
          shadowed << "(#{parents.size+local} : Nat) < #{parents.size+locals.size+i}"
        end
        private_slots[key] = parents.size+locals.size+i if parents.include?(key.first)
      end
      scope = scope.dup
      temps.each_with_index { |key,i| scope[key] = [parents.size+locals.size+i,key.first ? :int : nil] }
      roots.each do |dst,root|
        idx,type,flag = scope.fetch(dst)
        scope[dst] = [idx,type,flag,root]
      end
      temps = temps.map { |owner,name| [owner && names.fetch(owner),name] }
      locals = locals + temps
      vm_sites,source_sites = [],[]
      cleanup_sites,child_sites,recovery_sites = [],[],[]
      expanded = code.dup
      expanded[10] = locals
      expanded[13] = YarvLiteralEval.expand(main,parents,vm_sites,temps,slots,owners:owners,scripts:script_slots,block_locals:code.fetch(10))
      entries = code.fetch(12).reject do |entry|
        %i[break next redo].include?(entry[0]) && entry[1].nil? && entry.size == 6 && entry.last == 0
      end
      if clause
        caught,retry_entry = entries.shift(2)
        raise ArgumentError unless caught && caught.size == 6 && caught[0] == :rescue &&
          Array === caught[1] && caught.last == 0 &&
          retry_entry == [:retry,nil,caught[3],caught[4],caught[2],0]
        rescue_ops = handler_ops(caught[1],locals,parents,kind: :rescue,eval_sites:vm_sites,temps:temps,slots:slots,owners:owners,scripts:script_slots)
      end
      terminal = !looping && rest.empty?
      if cleanup
        raise ArgumentError unless entries.one?
        kind,child,first,last,continuation,depth = entries.first
        raise ArgumentError unless kind == :ensure && entries.first.size == 6 &&
          depth == (terminal ? 1 : 0) && Array === child
        handler = handler_ops(child,locals,parents,temps:temps,eval_sites:child_sites,slots:slots,owners:owners,scripts:script_slots)
      else
        raise ArgumentError unless entries.empty?
        handler = []
      end
      raw = B.check_block_segment(expanded.fetch(13),branches:true,locals:locals,captures:parents.size,
                                  writable:true,integer_unary:true)
      local = scope.dup
      protected_stores,ending = protected_body(wrapper.statements&.body,local,parents,terminal || !!clause,source_sites,scripts)
      success = "none"
      if wrapper.else_clause
        branch = wrapper.else_clause.statements&.body
        xs,e = branch ? protected_body(branch,local.dup,parents,terminal,source_sites,scripts) : ["[]",terminal ? ".nilResult" : ".discard"]
        success = "(some (#{xs},#{e}))"
      end
      if clause
        recovery,returned = if clause.statements
          protected_body(clause.statements.body,scope.dup,parents,true,recovery_sites,scripts)
        else
          ["[]",".nilResult"]
        end
        local = scope.dup
      end
      cleanup_steps = cleanup ? arm_steps(Array(cleanup.statements&.body),local,parents,cleanup_sites,scripts) : []
      # The inline cleanup precedes the separately decoded rescue child.
      source_sites.concat(cleanup_sites).concat(recovery_sites)
      tail = B.loop_plan(rest,looping ? scope.dup : local,parents)
      protected_term = ".protect protectedStores ending cleanupStores"
      protected_term = ".catchZero protectedStores ending (some (recoveryStores,recoveryEnd)) successArm cleanupStores #{terminal}" if clause
      if looping
        guard = B.guard_term(B.guard_expr(node.predicate,local,outcomes:true))
        plan = "(.loop true #{Prism::UntilNode === node} #{guard} (#{protected_term} .done) #{tail})"
      else
        plan = "(#{protected_term} #{tail})"
      end
      term = "LoopPlan.stores prefixStores #{plan}"
      defs = <<~LEAN
        def prefixStores : EnsureStores := #{prefix}
        def protectedStores : List ArmStep := #{protected_stores}
        def ending : EnsureEnd := #{ending}
        def cleanupStores : List ArmStep := [#{cleanup_steps.join(', ')}]
        #{B.named_proc_block("cleanupRaw",handler)}
        def protectedStart := (ensureCode prefixStores).length + #{looping ? 4 : 0}
        def protectedStop := protectedStart + (armCode protectedStores ++ ending.code).length
        def successArm : Option (List ArmStep × EnsureEnd) := #{success}
        def resumePC := protectedStop + (successCode successArm #{terminal}).length
        def entry : EnsureEntry := ⟨protectedStart,resumePC + #{clause && !terminal ? 1 : 0},armCode cleanupStores⟩
      LEAN
      claims = ["ending.depth = #{clause ? 1 : depth}"] + shadowed.map { |lt| "decide (#{lt}) = true" }
      nodes.take(index).each_with_index do |stmt,i|
        next unless script_ops.key?(stmt.name)
        plan = YarvLiteralEval.script_assignment(stmt,scripts)
        next unless plan
        extra,proofs = script_claims("storedScript#{i}",plan,script_ops.fetch(stmt.name))
        defs += extra
        claims.concat(proofs)
      end
      if temps.any?(&:first)
        layout = temps.map { |owner,name| "(#{owner || 0},#{name.to_s.bytes.inspect})" }
        defs += "def privateLayout : List (Nat × List Nat) := [#{layout.join(', ')}]\n"
        claims << "decide privateLayout.Nodup = true"
        claims << "privateLayout.length = #{temps.size}"
      end
      if cleanup
        claims += ["decodeWritableClosure #{parents.size} #{locals.size} cleanupRaw = some entry.handler",
          "(procLabels rawBlock 0).lookup #{B.label_number(first)} = some entry.start",
          "(procLabels rawBlock 0).lookup #{B.label_number(last)} = some entry.stop",
          "(procLabels rawBlock 0).lookup #{B.label_number(continuation)} = some (entry.stop + entry.handler.length)"]
      else
        claims << "entry.handler = []"
      end
      if clause
        defs += <<~LEAN
          def recoveryStores : List ArmStep := #{recovery}
          def recoveryEnd : EnsureEnd := #{returned}
          #{B.named_proc_block("recoveryRaw",rescue_ops)}
          def recoveryEntry : RescueEntry := ⟨protectedStop,resumePC,armCode recoveryStores ++ recoveryEnd.code ++ [.leave]⟩
        LEAN
        claims += ["recoveryEnd.depth = 1",
          "decodeWritableClosure #{parents.size} #{locals.size} recoveryRaw = some recoveryEntry.handler",
          "(procLabels rawBlock 0).lookup #{B.label_number(caught[2])} = some entry.start",
          "(procLabels rawBlock 0).lookup #{B.label_number(caught[3])} = some recoveryEntry.stop",
          "(procLabels rawBlock 0).lookup #{B.label_number(caught[4])} = some recoveryEntry.resume"]
      end
      captures = slots.map { |slot,flag| "(#{slot},#{flag})" }
      unless aliases.empty?
        copies = aliases.map { |dst,src| "(#{names.fetch(dst)},#{names.fetch(src)})" }
        defs += "def bindingCopies : List (Nat × Nat) := [#{copies.join(', ')}]\n"
        owners.each { |dst,root| claims << "bindingOwners bindingCopies #{dst} = #{root}" }
      end
      defs += "def capturedFrames : List (Nat × Nat) := [#{captures.join(', ')}]\n" unless slots.empty?
      [["cleanup",child_sites,cleanup_sites],["eval",vm_sites,source_sites]].each do |name,raw_sites,source_sites|
        next if raw_sites.empty? && source_sites.empty?
        defs += "def #{name}Bytes : List (List Nat) := #{raw_sites.map(&:bytes).inspect}\n"
        claims << "#{name}Bytes = #{source_sites.map(&:bytes).inspect}"
        source_sites.each_with_index do |site,i|
          next unless site.expression
          extra,proofs = script_claims("#{name}Script#{i}",site.expression,raw_sites.fetch(i).expression)
          defs += extra
          claims.concat(proofs)
        end
        unless scripts.empty?
          actual_scripts = raw_sites.map { |site| site.script || 0 }
          expected_scripts = source_sites.map { |site| site.script ? script_names.fetch(site.script) : 0 }
          defs += "def #{name}ScriptSlots : List Nat := #{actual_scripts.inspect}\n"
          claims << "#{name}ScriptSlots = #{expected_scripts.inspect}"
        end
        calls = raw_sites.map { |site| "(#{site.arity},#{site.flag ? "some #{site.flag}" : "none"})" }
        frames = source_sites.map do |site|
          flag = site.saved ? slots.fetch(names.fetch(site.saved)) : site.flag
          {nil=>".implicitFrame",28=>".current",20=>".parenthesized"}.fetch(flag)
        end
        expected = source_sites.map { |site| site.saved ? "some #{names.fetch(site.saved)}" : "none" }
        if !slots.empty?
          actual = raw_sites.map { |site| site.saved ? "some #{site.saved}" : "none" }
          defs += "def #{name}Slots : List (Option Nat) := [#{actual.join(', ')}]\n"
          claims << "#{name}Slots = [#{expected.join(', ')}]"
          claims << "checkEvalSlots capturedFrames #{name}Slots #{name}Calls = true"
        end
        defs += "def #{name}Calls : List (Nat × Option Nat) := [#{calls.join(', ')}]\n"
        claims << "#{name}Calls.mapM decodeEvalFrame = some [#{frames.join(', ')}]"
      end
      Certificate.new(term,raw,defs,claims,!!clause,!!cleanup,expanded,private_slots)
    end
  end
end
