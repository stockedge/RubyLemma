# frozen_string_literal: true
module RailsFormal
  module GenLocals
    BINARY = {:+ =>"add", :- =>"sub", :* =>"mul", :& =>"bitAnd", :| =>"bitOr"}.freeze
    OPS = {"minimum"=>"minimum","maximum"=>"maximum","plus"=>"add","minus"=>"sub","times"=>"mul","bitAnd"=>"bitAnd","bitOr"=>"bitOr","divide"=>"quot","modulo"=>"rem"}.freeze

    def local_translation(node,seq)
      return unless seq[12].empty? && node.locals == seq[10] && node.body.body.size.between?(2,128)
      names = node.parameters.requireds.map(&:name)
      return loop_translation(node,seq,names) if node.body.body.any? { |n| Prism::WhileNode === n || Prism::UntilNode === n }
      assignments = local_assignments(node.body.body[0...-1],names)
      return unless assignments
      value = expression(node.body.body.last,names) || local_predicate(node.body.body.last,names)
      return unless value && names == node.locals
      code = local_instructions(seq)
      return unless code.last == [:leave]
      local_pair(code[0...-1],seq,assignments,value,original:code)
    rescue KeyError,ArgumentError
      nil
    end

    def local_pair(code,seq,assignments,value,original:,inner:seq[10].size,outer:0)
      early = assignments.any? { |slot,_| [:early,:early_test].include?(slot) }
      ops = local_ops(code,seq,early:early)
      return unless ops
      symbolic = []
      slots = {}
      events = []
      raw = local_ops(code,seq,early:early,symbolic:symbolic,original:original[0...-1],slots:slots,events:events)
      return unless raw
      framed = symbolic.each_with_index.map { |op,j| slots.fetch(j,op).dup }
      layout = [inner,outer,framed]
      compact = framed.map(&:dup)
      events.reverse_each { |start,width,input| compact[start,width] = [input] }
      tree = ["locals",assignments,value,raw,symbolic,layout,compact,original]
      [tree,ops]
    end

    def local_predicate(node,names)
      return unless Prism::CallNode === node && GenBranch::SOURCE.key?(node.name) &&
        !node.block && !node.safe_navigation? && node.arguments&.arguments&.one?
      a = expression(node.receiver,names)
      b = expression(node.arguments.arguments.first,names)
      ["predicate",GenBranch::SOURCE.fetch(node.name),a,b] if a && b
    end

    def local_instructions(seq)
      seq[13].reject { |v| Integer === v || (Symbol === v && v.to_s.start_with?("RUBY_EVENT_")) }
    end

    def local_assignments(statements,names)
      statements.map do |stmt|
        if Prism::IfNode === stmt || Prism::UnlessNode === stmt
          inverted = Prism::UnlessNode === stmt
          alt = inverted ? stmt.else_clause : stmt.subsequent
          return unless Prism::ElseNode === alt && stmt.statements&.body&.one? && alt.statements&.body&.one?
          arms = [stmt.statements.body.first,alt.statements.body.first]
          arms.reverse! if inverted
          return unless arms.all? { |v| Prism::LocalVariableWriteNode === v && v.depth.zero? }
          targets = arms.map(&:name)
          return unless targets.uniq.size == 1 || (targets - names).empty?
          values = arms.map { |v| expression(v.value,names) }
          return unless values.all?
          test = GenBranch.condition(stmt.predicate,names,["value",values[0]],["value",values[1]],&method(:expression))
          return unless test && test[4].first == "value" && test[5].first == "value"
          names << targets.first unless names.include?(targets.first)
          next [targets.map { |v| names.index(v) },test]
        end
        if Prism::MultiWriteNode === stmt
          return unless stmt.lefts.size == 2 && !stmt.rest && stmt.rights.empty? &&
            stmt.lefts.all? { |v| Prism::LocalVariableTargetNode === v && v.depth.zero? } &&
            Prism::ArrayNode === stmt.value && !stmt.value.opening_loc && stmt.value.elements.size == 2
          values = stmt.value.elements.map { |v| expression(v,names) }
          return unless values.all?
          slots = stmt.lefts.map do |v|
            names << v.name unless names.include?(v.name)
            names.index(v.name)
          end
          next [slots,values]
        end
        return unless (Prism::LocalVariableWriteNode === stmt || Prism::LocalVariableOperatorWriteNode === stmt) && stmt.depth.zero?
        if Prism::LocalVariableWriteNode === stmt &&
           (Prism::IfNode === stmt.value || Prism::UnlessNode === stmt.value)
          choice = GenBranch.source(stmt.value,names,&method(:expression))
          return unless choice && choice.first == "ite" &&
            choice[4].first == "value" && choice[5].first == "value"
          names << stmt.name unless names.include?(stmt.name)
          next [names.index(stmt.name),choice]
        end
        rhs = expression(stmt.value,names)
        return unless rhs
        if Prism::LocalVariableOperatorWriteNode === stmt
          op = BINARY[stmt.binary_operator]
          i = names.index(stmt.name)
          return unless op && i
          rhs = [op,i.zero? ? ["var"] : ["bound",i],rhs]
        end
        names << stmt.name unless names.include?(stmt.name)
        [names.index(stmt.name),rhs]
      end
    end

    # A parenthesized condition can leave its Boolean on the stack at
    # the join. Thread the known duplicated value through the final branch.
    def thread_guard_branches(code)
      code = code.dup
      while (i = code.index([:dup]))
        branch = code[i+1]
        return unless i.positive? && Array === code[i-1] && GenBranch.comparison_method(code[i-1])
        return unless Array === branch && branch.size == 2 && [:branchif,:branchunless].include?(branch.first) &&
          code[i+2] == [:pop] && Symbol === branch.last && branch.last.to_s.start_with?("label_")
        join = code.index(branch.last)
        return unless join && join > i+3 && code.count(branch.last) == 1
        final = code[join+1]
        return unless Array === final && final.size == 2 && [:branchif,:branchunless].include?(final.first)
        # No other edge may enter the join with an unknown stack value.
        incoming = code.each_index.select { |j| Array === code[j] && code[j].last == branch.last }
        return unless incoming.all? { |j| j.positive? && j < join && code[j-1] == [:dup] }
        dest = final.last
        if branch.first != final.first
          dest = :"label_thread_#{join}_#{i}"
          return if code.include?(dest) || code.any? { |op| Array === op && op.last == dest }
          code.insert(join+2,dest)
        end
        code.delete_at(join) if incoming.one?
        code[i,3] = [[branch.first,dest]]
      end
      code
    end

    def local_ops(code,seq,early:false,symbolic:nil,original:nil,slots:nil,events:nil)
      raw = !symbolic.nil?
      labels = {}
      ops = []
      expanded = GenBranch.expand_integer_ops(code)
      if raw
        source = GenBranch.expand_integer_ops(original,events:events)
        positions = {}
        return unless source.size == expanded.size
      end
      expanded = thread_guard_branches(expanded) if early && !raw
      return unless expanded
      expanded.each_with_index do |ins,i|
        positions[i] = symbolic.size if raw && !events.empty?
        if raw && Array === source[i] && FRAME_OPS.key?(source[i].first)
          slots[symbolic.size] = source[i]
        end
        if early
          next if ins == [:nop]
          if ins == [:putobject,true] || ins == [:putobject,false]
            return unless expanded[i+1] == [:leave]
            ops << ["exitBool",ins.last]
            symbolic << ops.last if raw
            next
          end
          if ins == [:leave] && ops.last&.first == "compare"
            return if labels.value?(ops.size)
            ops.last[0] = "exitCompare"
            next
          end
          next if ins == [:leave] && i.positive? && [[:putobject,true],[:putobject,false]].include?(expanded[i-1])
        end
        if Symbol === ins
          return unless ins.to_s.start_with?("label_") && !labels.key?(ins)
          symbolic << ["mark",ins] if raw
          labels[ins] = ops.size
          next
        end
        return unless Array === ins
        ops << case ins.first
        when *GenBranch::YARV.keys
          return unless (name = GenBranch.comparison_method(ins))
          ["compare",GenBranch::SOURCE.fetch(name)]
        when :dup,:pop
          return unless raw && ins.size == 1
          [ins.first.to_s]
        when :branchunless,:branchif
          if raw
            return unless ins.size == 2
            ["branchBool",ins.first == :branchif,ins.last]
          else
            return unless ins.size == 2 && ops.last&.first == "compare" && !labels.value?(ops.size)
            return if ins.first == :branchif && !early
            [ins.first == :branchif ? "branchIf" : "branch",ops.pop.last,ins.last]
          end
        when :jump
          return unless ins.size == 2
          ["jump",ins.last]
        when :swap
          return unless ins == [:swap]
          ["swap"]
        when :getlocal_WC_0,:setlocal_WC_0
          return unless ins.size == 2 && Integer === ins.last
          slot = seq[10].size + 2 - ins.last
          return unless slot.between?(0,seq[10].size-1)
          [ins.first == :getlocal_WC_0 ? "load" : "store",slot]
        else
          normalized = GenBranch.normalize([ins]).first
          case normalized
          when Integer then ["push",normalized]
          when "negate" then ["neg"]
          when "magnitude" then ["magnitude"]
          else ["binary",OPS.fetch(normalized)]
          end
        end
        symbolic << ops.last if raw
      end
      ops.each_with_index do |op,index|
        next unless op.first == "compare" && index != ops.size-1
        return unless raw
        op[0] = "testBool"
      end
      if raw && !events.empty?
        positions[expanded.size] = symbolic.size
        events.each do |event|
          start,width = event
          return unless positions.fetch(start+width) == positions.fetch(start) + width
          event[0] = positions.fetch(start)
        end
      end
      # Retain the symbolic targets before mutating offsets in the numeric copy.
      ops = ops.map(&:dup) if raw
      ops.each_with_index do |op,index|
        next unless %w[branch branchIf branchBool jump].include?(op.first)
        dest = labels.fetch(op.last)
        return unless dest > index
        op[-1] = dest - index - 1
      end
      ops
    end

    def self.expr(tree)
      op,a,b = tree
      case op
      when "var" then "(.read 0)"
      when "bound" then "(.read #{Integer(a)})"
      when "lit" then "(.lit (#{Integer(a)} : Int))"
      when "neg","magnitude" then "(.#{op} #{expr(a)})"
      when *OPS.values then "(.binary .#{op} #{expr(a)} #{expr(b)})"
      else raise ArgumentError
      end
    end

    def self.guard_term(g)
      kind,a,b,c = g
      case kind
      when "both","either"
        "(.#{kind} #{guard_term(a)} #{guard_term(b)})"
      when "predicate"
        raise ArgumentError unless GenBranch::SOURCE.value?(a)
        "(.atom .#{a} #{expr(b)} #{expr(c)})"
      else
        raise ArgumentError
      end
    end

    def self.program(tree)
      _,assignments,value = tree
      terminal = if value.first == "predicate"
                   _,cmp,a,b = value
                   raise ArgumentError unless GenBranch::SOURCE.value?(cmp)
                   "(.predicate .#{cmp} #{expr(a)} #{expr(b)})"
                 else
                   "(.ret #{expr(value)})"
                 end
      assignments.reverse_each.reduce(terminal) do |tail,(slot,rhs)|
        if slot == :early_test
          _,guard,inverted,out,x,y = rhs
          raise ArgumentError unless GenBranch::SOURCE.value?(out) && [true,false].include?(inverted)
          "(.earlyTest #{guard_term(guard)} #{inverted} .#{out} #{expr(x)} #{expr(y)} #{tail})"
        elsif slot == :early
          _,guard,inverted,result = rhs
          raise ArgumentError unless [true,false].include?(inverted) && [true,false].include?(result)
          "(.early #{guard_term(guard)} #{inverted} #{result} #{tail})"
        elsif rhs.first == "ite"
          _,cmp,a,b,yes,no = rhs
          raise ArgumentError unless GenBranch::SOURCE.value?(cmp)
          kind = Array === slot ? ".split #{Integer(slot[0])} #{Integer(slot[1])}" : ".choose #{Integer(slot)}"
          "(#{kind} .#{cmp} #{expr(a)} #{expr(b)} #{expr(yes[1])} #{expr(no[1])} #{tail})"
        elsif Array === slot
          "(.pair #{Integer(slot[0])} #{Integer(slot[1])} #{expr(rhs[0])} #{expr(rhs[1])} #{tail})"
        else
          "(.assign #{Integer(slot)} #{expr(rhs)} #{tail})"
        end
      end
    end

    def self.instructions(ops)
      ops.map do |op,arg,offset|
        case op
        when "push" then ".push (#{Integer(arg)} : Int)"
        when "compare","exitCompare","testBool"
          raise ArgumentError unless GenBranch::SOURCE.value?(arg)
          ".#{op} .#{arg}"
        when "exitBool"
          raise ArgumentError unless [true,false].include?(arg)
          ".exitBool #{arg}"
        when "dup","pop" then ".#{op}"
        when "branchBool"
          raise ArgumentError unless [true,false].include?(arg)
          ".branchBool #{arg} #{Integer(offset)}"
        when "branch","branchIf"
          raise ArgumentError unless GenBranch::SOURCE.value?(arg)
          ".#{op} .#{arg} #{Integer(offset)}"
        when "jump","load","store" then ".#{op} #{Integer(arg)}"
        when "neg","magnitude","swap" then ".#{op}"
        when "binary"
          raise ArgumentError unless OPS.value?(arg)
          ".binary .#{arg}"
        else raise ArgumentError
        end
      end
    end

    FRAME_OPS = {getlocal_WC_0:"readLocal",getlocal_WC_1:"readOuter",setlocal_WC_0:"writeLocal"}.freeze

    def self.label_term(ins)
      case ins.first
      when "mark","jump","branchBool"
        id = label_id(ins.last)
        if ins.first == "branchBool"
          raise ArgumentError unless [true,false].include?(ins[1])
          ".branch #{ins[1]} #{id}"
        else
          ".#{ins.first} #{id}"
        end
      else
        ".instr (#{instructions([ins]).first})"
      end
    end

    def self.frame_term(ins)
      if (kind = FRAME_OPS[ins.first])
        raise ArgumentError unless ins.size == 2 && Integer === ins.last
        ".#{kind} #{ins.last}"
      else
        ".other (#{label_term(ins)})"
      end
    end

    YARV_NAMES = %i[getlocal_WC_0 getlocal_WC_1 setlocal_WC_0 putobject_INT2FIX_0_
      putobject_INT2FIX_1_ putobject branchif branchunless jump nop leave swap dup pop
      opt_newarray_send opt_plus opt_minus opt_mult opt_div opt_mod opt_and opt_or
      opt_lt opt_le opt_gt opt_ge opt_eq opt_neq opt_not opt_send_without_block opt_ltlt opt_succ].freeze

    def self.yarv_term(ins)
      return ".mark #{label_id(ins)}" if Symbol === ins
      op,*args = ins
      return ".invalid" unless YARV_NAMES.include?(op)
      if op == :putobject && (args == [true] || args == [false])
        return ".boolean #{args.first}"
      end
      # Preserve the distinction between numeric operands and label symbols.
      valid = case op
              when :jump,:branchif,:branchunless
                args.size == 1 && Symbol === args.first && /\Alabel_(0|[1-9]\d*)\z/.match?(args.first.to_s)
              when :getlocal_WC_0,:getlocal_WC_1,:setlocal_WC_0,:putobject
                args.size == 1 && Integer === args.first
              when :opt_newarray_send
                args.size == 2 && args.all?(Integer)
              when :opt_neq
                args.size == 2 && args.all?(Hash)
              else
                op.to_s.start_with?("opt_") ? args.size == 1 && Hash === args.first : args.empty?
              end
      return ".invalid" unless valid
      terms = args.map do |arg|
        case arg
        when Hash
          mid,flag,argc = arg.values_at(:mid,:flag,:orig_argc)
          return ".invalid" unless arg.size == 3 && Symbol === mid && Integer === flag && Integer === argc &&
            /\A[a-zA-Z0-9_+*%&|=<>!@\/-]+\z/.match?(mid.to_s)
          "(GenLocals.YARV.Call.mk #{mid.to_s.dump} #{flag} #{argc})"
        when Symbol then label_id(arg)
        when Integer then op == :putobject ? "(#{arg} : Int)" : arg.to_s
        else return ".invalid"
        end
      end
      [".#{op}",*terms].join(" ")
    end

    def self.label_id(id)
      match = /\Alabel_(0|[1-9]\d*)\z/.match(id.to_s)
      raise ArgumentError unless match && Symbol === id
      match[1]
    end

    def self.decision_term(tree,shape)
      case tree.first
      when "value" then "(.value #{expr(tree[1])})"
      when "boolean"
        raise ArgumentError unless [true,false].include?(tree[1])
        "(.boolean #{tree[1]})"
      when "ite"
        _,cmp,a,b,yes,no = tree
        raise ArgumentError unless GenBranch::SOURCE.value?(cmp)
        test = ".#{cmp} #{expr(a)} #{expr(b)}"
        return "(.comparison #{test})" if shape == "comparison"
        "(.branch #{test} #{decision_term(yes,shape[0])} #{decision_term(no,shape[1])})"
      else raise ArgumentError
      end
    end

    def self.decision_proof(i,tree,input,params)
      inner,outer,shape,code = input
      raise ArgumentError unless Integer === inner && Integer === outer && inner + outer == params.size + 1
      terms = code.map { |ins| yarv_term(ins) }
      args = ["x"] + params
      env = "(fun k : Nat => ([#{args.join(', ')}] : List Int).getD k 0)"
      binder = "(#{args.join(' ')} : Int)"
      source = "(source#{i} #{params.join(' ')})"
      decoded = "GenLocals.Decision.decode #{inner} #{outer} directCode#{i}"
      shared = shape.first == "shared"
      shape = shape.last if shared
      check = if shared
                "theorem sharedPaths#{i} : (#{decoded}).map (GenLocals.Decision.check decision#{i}) = some true := by rfl"
              else
                "theorem directLower#{i} : #{decoded} = some (GenLocals.Decision.lower decision#{i}) := by rfl"
              end
      run = if shared
              "exact GenLocals.Decision.run_checked sharedPaths#{i} #{env}"
            else
              "rw [directLower#{i}, Option.bind_some]\n  simpa only [List.append_nil] using GenLocals.Decision.correct decision#{i} #{env} []"
            end
      <<~LEAN
        def directCode#{i} : List GenLocals.YARV.Ins := [#{terms.join(", ")}]
        def decision#{i} : GenLocals.Decision.Tree := #{decision_term(tree,shape)}
        set_option exponentiation.threshold 4096 in
        #{check}
        theorem decisionAgreement#{i} #{binder} :
            GenLocals.Decision.denote #{env} decision#{i} = GenBranch.denote x #{source} := by rfl
        theorem directTranslation#{i} #{binder} :
            (#{decoded}).bind (fun ops => GenLocals.exec 0 ops #{env} []) =
              GenLocals.Decision.finish #{env} (GenBranch.denote x #{source}) := by
          rw [<- decisionAgreement#{i} #{args.join(" ")}]
          #{run}
      LEAN
    end

    def self.direct_proof(i,tree,input,params)
      return decision_proof(i,tree,input,params) if input.size == 4
      inner,outer,code = input
      raise ArgumentError unless inner + outer == params.size + 1
      terms = code.map { |ins| yarv_term(ins) }
      env = "(fun k : Nat => ([#{(['x'] + params).join(', ')}] : List Int).getD k 0)"
      binder = "(#{(['x'] + params).join(' ')} : Int)"
      source = "(source#{i} #{params.join(' ')})"
      if tree.first == "ite"
        _,cmp,a,b = tree
        raise ArgumentError unless GenBranch::SOURCE.value?(cmp)
        body = ".predicate .#{cmp} #{expr(a)} #{expr(b)}"
        test = "GenBranch.test .#{cmp} (GenRuby.compile #{GenJoint.expression(a)} x) (GenRuby.compile #{GenJoint.expression(b)} x)"
        value = "(if #{test} then 1 else 0)"
        bridge = <<~LEAN
          theorem directPredicate#{i} #{binder} :
              GenBranch.denote x #{source} =
                (if #{test} then .inr (.inl true) else .inr (.inl false)) := by rfl
        LEAN
      else
        body = ".ret #{expr(tree)}"
        value = "GenRuby.compile #{source} x"
      end
      <<~LEAN
        def directCode#{i} : List GenLocals.YARV.Ins := [#{terms.join(", ")}]
        def directBody#{i} : GenLocals.Program := #{body}
        set_option exponentiation.threshold 4096 in
        theorem directLower#{i} : GenLocals.YARV.lower #{inner} #{outer} directCode#{i} =
            some (GenLocals.lower directBody#{i}) := by rfl
        #{bridge}
        theorem directTranslation#{i} #{binder} :
            (GenLocals.YARV.lower #{inner} #{outer} directCode#{i}).bind
              (fun ops => GenLocals.exec 0 ops #{env} []) = some (#{env}, #{value}) := by
          rw [GenLocals.direct_correct _ _ _ _ directLower#{i}]
          rfl
      LEAN
    end


    def self.yarv_proof(i,layout,code)
      inner,outer = layout
      terms = code.map { |ins| yarv_term(ins) }
      <<~LEAN
        def yarv#{i} : List GenLocals.YARV.Ins := [#{terms.join(", ")}]
        theorem decoding#{i} : GenLocals.YARV.decode yarv#{i} = some compact#{i} := by rfl
        theorem yarvTranslation#{i} (env : GenLocals.Env) :
            ((((GenLocals.YARV.decode yarv#{i}).bind GenLocals.IntegerOp.expand).bind
              (GenLocals.Frame.flatten #{Integer(inner)} #{Integer(outer)})).bind
              GenLocals.LabelOp.resolve).bind (fun code => GenLocals.exec 0 code env []) =
              some (GenLocals.denote source#{i} env) := by
          rw [decoding#{i}, Option.bind_some]
          exact expandedTranslation#{i} env
      LEAN
    end


    def self.integer_proof(i,layout,compact)
      inner,outer = layout
      terms = compact.map do |ins|
        case ins.first
        when :succ,:next then ".#{ins.first}"
        when :shift
          raise ArgumentError unless [true,false].include?(ins[1])
          ".shift #{ins[1]} (#{Integer(ins[2])} : Int)"
        when :extrema then ".extrema #{Integer(ins[1])} #{Integer(ins[2])}"
        else ".other (#{frame_term(ins)})"
        end
      end
      <<~LEAN
        def compact#{i} : List GenLocals.IntegerOp.Input := [#{terms.join(", ")}]
        set_option exponentiation.threshold 4096 in
        theorem expansion#{i} : GenLocals.IntegerOp.expand compact#{i} = some framed#{i} := by rfl
        theorem expandedTranslation#{i} (env : GenLocals.Env) :
            (((GenLocals.IntegerOp.expand compact#{i}).bind (GenLocals.Frame.flatten #{Integer(inner)} #{Integer(outer)})).bind
              GenLocals.LabelOp.resolve).bind (fun code => GenLocals.exec 0 code env []) =
              some (GenLocals.denote source#{i} env) := by
          rw [expansion#{i}, Option.bind_some]
          exact frameTranslation#{i} env
      LEAN
    end

    def self.frame_proof(i,layout)
      inner,outer,framed = layout
      raise ArgumentError unless Array === framed
      terms = framed.map { |ins| frame_term(ins) }
      <<~LEAN
        def framed#{i} : List GenLocals.Frame.Instruction := [#{terms.join(", ")}]
        theorem slots#{i} : GenLocals.Frame.flatten #{Integer(inner)} #{Integer(outer)} framed#{i} = some labelled#{i} := by rfl
        theorem frameTranslation#{i} (env : GenLocals.Env) :
            ((GenLocals.Frame.flatten #{Integer(inner)} #{Integer(outer)} framed#{i}).bind GenLocals.LabelOp.resolve).bind
              (fun code => GenLocals.exec 0 code env []) = some (GenLocals.denote source#{i} env) := by
          rw [slots#{i}, Option.bind_some]
          exact labelTranslation#{i} env
      LEAN
    end

    def self.label_proof(i,symbolic)
      raise ArgumentError unless Array === symbolic
      terms = symbolic.map { |ins| label_term(ins) }
      <<~LEAN
        def labelled#{i} : List GenLocals.LabelOp := [#{terms.join(", ")}]
        theorem resolution#{i} : GenLocals.LabelOp.resolve labelled#{i} = some raw#{i} := by rfl
        theorem labelTranslation#{i} (env : GenLocals.Env) :
            (GenLocals.LabelOp.resolve labelled#{i}).bind (fun code => GenLocals.exec 0 code env []) =
              some (GenLocals.denote source#{i} env) := by
          rw [resolution#{i}, Option.bind_some]
          exact rawTranslation#{i} env
      LEAN
    end

    # Supply candidate suffix correspondences. Lean checks both concrete
    # offsets by reduction, including the value left on a taken dup edge.
    def self.branch_proof(i,raw,ops)
      pos = 0
      lines = ops.each_with_index.map do |(kind,cmp,n),j|
        start = pos
        pos += 1
        proof = case kind
                when "branch","branchIf"
                  n = Integer(n)
                  dup = raw[pos] == ["dup"]
                  pos += 1 if dup
                  m = Integer(raw.fetch(pos).fetch(2))
                  pos += dup ? 2 : 1
                  "GenLocals.same_#{dup ? 'dup' : 'test'} .#{cmp} #{kind == 'branchIf'} #{m} #{n} h#{j+1} (fun e st => h#{j+1+n} e st)"
                when "jump"
                  cmp = Integer(cmp)
                  "GenLocals.same_jump #{Integer(raw.fetch(start).fetch(1))} #{cmp} (raw#{i}.drop #{pos}) (bytecode#{i}.drop #{j+1}) (fun e st => h#{j+1+cmp} e st)"
                when "compare"
                  "fun _ _ => rfl"
                else
                  "GenLocals.same_step (#{instructions([ops[j]]).first}) rfl h#{j+1}"
                end
        "  have h#{j} : GenLocals.SameCode (raw#{i}.drop #{start}) (bytecode#{i}.drop #{j}) :=\n    #{proof}"
      end
      raise ArgumentError unless pos == raw.size
      unless ops.last.first == "compare"
        lines << "  have h#{ops.size} : GenLocals.SameCode [] [] := fun _ _ => rfl"
      end
      <<~LEAN
        def raw#{i} : List GenLocals.Op := [#{instructions(raw).join(", ")}]
        theorem normalization#{i} : GenLocals.SameCode raw#{i} bytecode#{i} := by
        #{lines.reverse.join("\n")}
          exact h0
        theorem rawTranslation#{i} (env : GenLocals.Env) :
            GenLocals.exec 0 raw#{i} env [] = some (GenLocals.denote source#{i} env) :=
          (normalization#{i} env []).trans (translation#{i} env)
      LEAN
    rescue IndexError
      raise ArgumentError, "incomplete branch instructions"
    end

    def self.proof(i,tree,ops)
      source = program(tree)
      code = instructions(ops)
      text = <<~LEAN
        def source#{i} : GenLocals.Program := #{source}
        def bytecode#{i} : List GenLocals.Op := [#{code.join(", ")}]
        theorem translation#{i} (env : GenLocals.Env) :
            GenLocals.exec 0 bytecode#{i} env [] = some (GenLocals.denote source#{i} env) := by
          have h : bytecode#{i} = GenLocals.lower source#{i} := by rfl
          rw [h, GenLocals.preserves]
      LEAN
      raise ArgumentError, "missing pre-threading instructions" unless Array === tree[3]
      if tree[3].any? { |op| %w[branchBool jump].include?(op.first) }
        text << branch_proof(i,tree[3],ops)
      else
        text << <<~LEAN
          def raw#{i} : List GenLocals.Op := [#{instructions(tree[3]).join(", ")}]
          theorem rawTranslation#{i} (env : GenLocals.Env) :
              GenLocals.exec 0 raw#{i} env [] = some (GenLocals.denote source#{i} env) := by
            have h : raw#{i} = bytecode#{i} := by rfl
            rw [h, translation#{i}]
        LEAN
      end
      text << label_proof(i,tree[4]) << frame_proof(i,tree[5])
      text << integer_proof(i,tree[5],tree[6]) << yarv_proof(i,tree[5],tree[7])
      return text unless tree[2].first == "predicate"
      text + <<~LEAN
        theorem booleanResult#{i} (s : GenLocals.Env) :
            ∃ b : Bool, (GenLocals.denote source#{i} s).2 = (if b then 1 else 0) ∧
              GenLocals.exec 0 bytecode#{i} s [] =
                some ((GenLocals.denote source#{i} s).1, if b then 1 else 0) := by
          have h : bytecode#{i} = GenLocals.lower source#{i} := by rfl
          rw [h]
          exact GenLocals.boolean_result source#{i} rfl s
      LEAN
    end
  end
end
