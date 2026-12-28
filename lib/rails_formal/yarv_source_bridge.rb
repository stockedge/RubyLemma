# frozen_string_literal: true
require "prism"
require "digest"
require_relative "cruby_yarv_importer"
require_relative "gen_audit"
require_relative "yarv_array_expression"

module RailsFormal
  # Prism and the emitted proc are translated independently. Never eval the input.
  module YarvSourceBridge
    module_function
    IMPORT = CrubyYarvImporter
    BINARY = {:+ => "add", :- => "sub", :* => "mul", :< => "lt", :<= => "le",
              :> => "gt", :>= => "ge", :== => "eq", :!= => "neq"}.freeze
    INTEGER_BINARY_ALIASES = {div: :/,modulo: :%,eql?: :==,:=== => :==}.freeze
    QUOTIENT_OPS = {:/ => "floorDiv", :% => "floorMod"}.freeze
    CALLS = {opt_plus: [:+],opt_minus: [:-],opt_mult: [:*],opt_div: [:/],opt_mod: [:%],opt_lt: [:<],opt_le: [:<=],
             opt_gt: [:>],opt_ge: [:>=],opt_eq: [:==],opt_neq: [:==,:!=],opt_not: [:!]}.freeze

    def expression(node,params,outcomes:false)
      case node
      when Prism::StatementsNode
        raise ArgumentError unless node.body.one?
        expression(node.body.first,params,outcomes:outcomes)
      when Prism::ParenthesesNode
        expression(node.body,params,outcomes:outcomes)
      when Prism::InstanceVariableReadNode then params.fetch(node.name)
      when Prism::LocalVariableReadNode
        idx,type = params.fetch(node.name)
        raise ArgumentError unless type
        ["(.var #{idx})",type]
      when Prism::IntegerNode
        ["(.litInt (#{node.value}))",:int]
      when Prism::TrueNode, Prism::FalseNode
        ["(.litBool #{Prism::TrueNode === node})",:bool]
      when Prism::CallNode
        raise ArgumentError if node.block || node.safe_navigation? || !node.receiver
        left,lt = expression(node.receiver,params,outcomes:outcomes)
        if node.name == :! && !node.arguments
          return ["(.boolNot #{left})",:bool]
        end
        if lt == :int && !node.arguments
          case node.name
          when :zero? then return ["(.eq #{left} (.litInt 0))",:bool]
          when :negative? then return ["(.lt #{left} (.litInt 0))",:bool]
          when :positive? then return ["(.gt #{left} (.litInt 0))",:bool]
          when :even?, :odd?
            parity = node.name == :odd? ? 1 : 0
            return ["(.eq (.floorMod #{left} (.litInt 2)) (.litInt #{parity}))",:bool]
          when :succ,:next then return ["(.add #{left} (.litInt 1))",:int]
          when :pred then return ["(.sub #{left} (.litInt 1))",:int]
          when :+@ then return ["(.add #{left} (.litInt 0))",:int]
          when :-@ then return ["(.mul #{left} (.litInt (-1)))",:int]
          when :~ then return ["(.sub (.mul #{left} (.litInt (-1))) (.litInt 1))",:int]
          end
        end
        raise ArgumentError unless node.arguments&.arguments&.one?
        arg = node.arguments.arguments.first
        right,rt = expression(arg,params,outcomes:outcomes)
        raise ArgumentError unless lt == :int && rt == :int
        operator = INTEGER_BINARY_ALIASES.fetch(node.name,node.name)
        if kind = QUOTIENT_OPS[operator]
          raise ArgumentError unless outcomes || (Prism::IntegerNode === arg && !arg.value.zero?)
          return ["(.#{kind} #{left} #{right})",:int]
        end
        op = BINARY.fetch(operator)
        ["(.#{op} #{left} #{right})",%w[add sub mul].include?(op) ? :int : :bool]
      else
        raise ArgumentError
      end
    end

    Short = Struct.new(:flag,:left,:right)

    def value_expr(node,params,boolean:false,outcomes:false)
      case node
      when Prism::ParenthesesNode
        value_expr(node.body,params,boolean:boolean,outcomes:outcomes)
      when Prism::StatementsNode
        raise ArgumentError unless node.body.one?
        value_expr(node.body.first,params,boolean:boolean,outcomes:outcomes)
      when Prism::AndNode, Prism::OrNode
        Short.new(Prism::OrNode === node,value_expr(node.left,params,boolean:boolean,outcomes:outcomes),
                  value_expr(node.right,params,boolean:boolean,outcomes:outcomes))
      else
        e,type = expression(node,params,outcomes:outcomes)
        local_bool = Prism::LocalVariableReadNode === node && node.depth.zero? && type == :bool
        if outcomes && !(Prism::TrueNode === node || Prism::FalseNode === node || local_bool)
          raise ArgumentError unless Prism::CallNode === node &&
            (BINARY.key?(node.name) || %i[zero? negative? positive? even? odd? eql? ===].include?(node.name))
        end
        raise ArgumentError if boolean && type != :bool
        e
      end
    end

    def value_term(v)
      return "(.atom #{v})" if String === v
      "(.short #{v.flag} #{value_term(v.left)} #{value_term(v.right)})"
    end

    def value_proof(v,code,pc,outcomes:false)
      if String === v
        stop = pc
        stop += 1 until %w[dup branchunless jump leave setlocal].include?(code.fetch(stop)["op"])
        return [stop,"(OutcomesAt.atom #{v} #{stop} ⟨rfl,by decide,rfl⟩ rfl)"] if outcomes
        return [stop,"(AtPC.atom #{v} rfl (by decide) (Exists.intro _ rfl))"]
      end
      mid,left = value_proof(v.left,code,pc,outcomes:outcomes)
      stop,right = value_proof(v.right,code,mid+3,outcomes:outcomes)
      ns = outcomes ? "OutcomesAt" : "AtPC"
      [stop,"(#{ns}.short #{v.flag} #{mid} #{stop} #{left} rfl rfl rfl (by decide) #{right})"]
    end

    def guard_expr(node,params,outcomes:false)
      case node
      when Prism::AndNode, Prism::OrNode
        op = Prism::AndNode === node ? :both : :either
        [op,guard_expr(node.left,params,outcomes:outcomes),guard_expr(node.right,params,outcomes:outcomes)]
      else
        value_expr(node,params,boolean:true,outcomes:outcomes)
      end
    end

    def guard_term(g)
      return "(.atom #{value_term(g)})" unless Array === g
      "(.#{g[0]} #{guard_term(g[1])} #{guard_term(g[2])})"
    end

    # Expand only for the proof traversal. Lean derives its own tree from the plan.
    def expand_guard(g,yes,no)
      return [g,yes,no] unless Array === g
      rest = expand_guard(g[2],yes,no)
      g[0] == :both ? expand_guard(g[1],rest,no) : expand_guard(g[1],yes,rest)
    end


    BindingStep = Struct.new(:index,:value,:body)
    Joined = Struct.new(:prefix,:tail)
    Continuation = Struct.new(:tree,:initialized,:pc,:name)

    # Statement branches discard their result. Only slots initialized on
    # both paths can be read after the join.
    def statement_arms(node,scope)
      guard = guard_expr(node.predicate,scope,outcomes:true)
      inverted = Prism::UnlessNode === node
      other = inverted ? node.else_clause : node.subsequent
      left,right = scope.dup,scope.dup
      yes = yield(node.statements&.body || [],left)
      alternative = Prism::ElseNode === other ? (other.statements&.body || []) : [other].compact
      no = yield(alternative,right)
      left.each { |name,slot| scope[name] = slot if right[name] == slot }
      inverted ? [guard,no,yes] : [guard,yes,no]
    end

    def statement_prefix(nodes,scope,parents)
      nodes.map do |node|
        if Prism::IfNode === node || Prism::UnlessNode === node
          arms = statement_arms(node,scope) { |stmts,local| statement_prefix(stmts,local,parents) }
          initialized = scope.values.filter_map { |idx,type| idx if type == :int }
          [*arms,initialized]
        else
          raise ArgumentError unless Prism::LocalVariableWriteNode === node || Prism::LocalVariableOperatorWriteNode === node
          i,e,type = assignment(node,scope,outcomes:true,depth:parents.include?(node.name) ? 1 : 0)
          raise ArgumentError unless type == :int
          scope[node.name] = [i,type]
          [i,e]
        end
      end
    end

    def block_sequence(nodes,scope,parents,outcomes)
      prefix = nodes[0...-1]
      unless prefix.any? { |n| Prism::IfNode === n || Prism::UnlessNode === n }
        return sequence(nodes,scope,outcomes:outcomes,parents:parents)
      end
      local = scope.dup
      steps = statement_prefix(prefix,local,parents)
      Joined.new(steps,sequence([nodes.last],local,outcomes:outcomes,parents:parents))
    end

    def prefix_term(steps)
      steps.reverse_each.reduce(".done") do |rest,(a,b,c)|
        c ? "(.branch #{guard_term(a)} #{prefix_term(b)} #{prefix_term(c)} #{rest})" :
          "(.store #{a} #{b} #{rest})"
      end
    end

    def prefix_paths(steps,tail)
      steps.reverse_each.reduce(tail) do |rest,(a,b,c,initialized)|
        next BindingStep.new(a,b,rest) unless c
        shared = Continuation.new(rest,initialized)
        [a,prefix_paths(b,shared),prefix_paths(c,shared)]
      end
    end

    def assignment(node,scope,outcomes:false,depth:0)
      case node
      when Prism::LocalVariableWriteNode
        raise ArgumentError unless node.depth == depth
        idx = scope.fetch(node.name).first
        return [idx,*expression(node.value,scope,outcomes:true)] if outcomes
        value = value_expr(node.value,scope)
        type = Short === value ? :value : expression(node.value,scope).last
        [idx,value,type]
      when Prism::LocalVariableOperatorWriteNode
        idx,type = scope.fetch(node.name)
        raise ArgumentError unless node.depth == depth && type == :int
        if kind = QUOTIENT_OPS[node.binary_operator]
          raise ArgumentError unless outcomes || (Prism::IntegerNode === node.value && !node.value.value.zero?)
          rhs,rtype = expression(node.value,scope,outcomes:outcomes)
          raise ArgumentError unless rtype == :int
          return [idx,"(.#{kind} (.var #{idx}) #{rhs})",:int]
        end
        op = BINARY.fetch(node.binary_operator)
        rhs,rtype = expression(node.value,scope,outcomes:outcomes)
        raise ArgumentError unless %w[add sub mul].include?(op) && rtype == :int
        [idx,"(.#{op} (.var #{idx}) #{rhs})",:int]
      else
        raise ArgumentError
      end
    end

    # Each arm gets its own initialized locals. Slot order is fixed for the block.
    def sequence(nodes,params,outcomes:false,parents:[])
      raise ArgumentError if nodes.empty?
      scope = params.dup
      writes = nodes[0...-1].map do |node|
        depth = !parents.empty? && node.respond_to?(:name) && parents.include?(node.name) ? 1 : 0
        idx,value,type = assignment(node,scope,outcomes:outcomes,depth:depth)
        raise ArgumentError if outcomes && type != :int
        scope[node.name] = [idx,type]
        [idx,value]
      end
      last = nodes.last
      result = if outcomes == true && (Prism::LocalVariableWriteNode === last || Prism::LocalVariableOperatorWriteNode === last)
                 idx,value,type = assignment(last,scope,outcomes:true,depth:parents.include?(last.name) ? 1 : 0)
                 raise ArgumentError unless type == :int
                 BindingStep.new(idx,value,nil)
               else
                 decision(last,scope,outcomes:outcomes,parents:parents)
               end
      writes.reverse_each.reduce(result) do |tail,(idx,value)|
        BindingStep.new(idx,value,tail)
      end
    end

    def decision(node,params,outcomes:false,parents:[])

      case node
      when Prism::ParenthesesNode, Prism::StatementsNode
        body = node.body
        return decision(body,params,outcomes:outcomes,parents:parents) if Prism::ParenthesesNode === node
        sequence(body,params,outcomes:outcomes,parents:parents)
      when Prism::LocalVariableOperatorWriteNode
        raise ArgumentError if outcomes
        idx,value = assignment(node,params)
        BindingStep.new(idx,value,nil)
      when Prism::IfNode, Prism::UnlessNode
        test = guard_expr(node.predicate,params,outcomes:outcomes)
        inverted = Prism::UnlessNode === node
        other = inverted ? node.else_clause : node.subsequent
        other = other.statements if Prism::ElseNode === other
        yes = decision(node.statements,params,outcomes:outcomes,parents:parents)
        no = decision(other,params,outcomes:outcomes,parents:parents)
        inverted ? [test,no,yes] : [test,yes,no]
      else
        return value_expr(node,params) unless outcomes
        return value_expr(node,params,boolean:true,outcomes:true) if outcomes == :predicate
        value,type = expression(node,params,outcomes:true)
        raise ArgumentError unless type == :int
        value
      end
    end

    def label_number(sym)
      raise ArgumentError unless Symbol === sym && /\Alabel_(0|[1-9]\d*)\z/.match?(sym.to_s)
      Integer(sym.to_s.delete_prefix("label_"))
    end

    def tree_term(tree)
      return "#{tree.name}Plan" if Continuation === tree
      if BindingStep === tree
        return "(.storeReturn #{tree.index} #{value_term(tree.value)})" unless tree.body
        return "(.bind #{tree.index} #{value_term(tree.value)} #{tree_term(tree.body)})"
      end
      return "(.leaf #{value_term(tree)})" unless Array === tree
      "(.choose #{guard_term(tree[0])} #{tree_term(tree[1])} #{tree_term(tree[2])})"
    end

    def finish_path(code,pc)
      jumps = []
      while code.fetch(pc)["op"] == "jump"
        target = code[pc].fetch("target")
        raise ArgumentError unless pc < target
        jumps << "(AtPC.forward (target := #{target}) rfl (by decide) "
        pc = target
      end
      raise ArgumentError unless code[pc]["op"] == "leave"
      jumps.join + "(AtPC.leave rfl)" + ")" * jumps.size
    end

    # The imported offsets suggest the proof. Lean checks each instruction,
    # both successors and the fuel bound independently of this traversal.
    def path_proof(tree,code,pc)
      if BindingStep === tree
        stop,proof = value_proof(tree.value,code,pc)
        unless tree.body
          return "(AtPC.storeReturn #{tree.index} #{value_term(tree.value)} #{stop} #{proof} rfl rfl (fun _ => #{finish_path(code,stop+2)}))"
        end
        tail = path_proof(tree.body,code,stop+1)
        return "(AtPC.bind #{tree.index} #{value_term(tree.value)} #{stop} #{proof} rfl #{tail})"
      end
      tree = expand_guard(*tree) if Array === tree && Array === tree[0]
      value = Array === tree ? tree[0] : tree
      stop,proof = value_proof(value,code,pc)
      unless Array === tree
        return "(AtPC.leaf #{value_term(value)} #{stop} #{proof} (fun _ => #{finish_path(code,stop)}))"
      end
      raise ArgumentError unless code[stop]["op"] == "branchunless" && code.fetch(stop+1)["op"] == "jump"
      left = code[stop+1].fetch("target")
      right = code[stop].fetch("target")
      raise ArgumentError unless left > stop+1 && right > stop
      "(AtPC.choose #{value_term(value)} #{stop} #{left} #{right} #{proof} " \
        "rfl rfl (by decide) (by decide) #{path_proof(tree[1],code,left)} #{path_proof(tree[2],code,right)})"
    end

    def decision_proof(tree,code,raw,slots,arity,captures:nil)
      decoder = captures ? "decodeClosure #{captures} #{slots-captures}" : "decodeProc #{slots}"
      env = "fun i => YarvVal.int (args i)"
      env = "fun i => if i < #{arity} then YarvVal.int (args i) else YarvVal.nilVal" if slots > arity
      proof = <<~LEAN

        open Rails.CrubyYarvSemantics
        def sourcePlan : ProcPlan := #{tree_term(tree)}
        def sourceTree : ProcTree := sourcePlan.expand
        def emitted : List YarvInstr := [#{code.map { |i| IMPORT.lean_instr(i) }.join(", ")}]
        #{proc_block_declaration(raw)}
        theorem decodedBlock : #{decoder} rawBlock = some emitted := by rfl
        theorem emittedMatches : emitted = sourcePlan.lower 0 ++ [.leave] := by rfl
        theorem sourcePaths (args : Nat -> Int) :
            ReturnsAt emitted (#{env}) 0 sourceTree :=
          #{path_proof(tree,code,0)}
        theorem rawSourceReturns (args : Nat -> Int) :
            let env := #{env}
            Exists fun prog => #{decoder} rawBlock = some prog /\\
              Exists fun v => sourceTree.denote env = some v /\\
                evalYarv prog.length prog env = .returned v := by
          obtain \u27e8v, source, run\u27e9 := sourcePaths args
          exact \u27e8emitted, decodedBlock, v, source, run emitted.length (by omega)\u27e9
      LEAN
      return proof unless captures

      proof + <<~LEAN
        theorem matchBlockTruth (args : Nat -> Int) :
            let env := #{env}
            Exists fun v => evalYarv emitted.length emitted env = .returned v /\\
              (sourceTree.denote env).map isTruthy = some (isTruthy v) := by
          obtain \u27e8v, source, run\u27e9 := sourcePaths args
          exact \u27e8v, run emitted.length (by omega), by simp [source]\u27e9
      LEAN
    end

    def check_block(block,params,branches:false,locals:params,captures:0,writable:false,integer_unary:false)
      raise ArgumentError unless block[12] == []
      check_block_header(block,params,locals)
      check_block_segment(block.fetch(13),branches:branches,locals:locals,captures:captures,writable:writable,integer_unary:integer_unary)
    end

    def check_block_header(block,params,locals)
      raise ArgumentError unless block[9] == :block && block[10] == locals
      raise ArgumentError unless block[11].fetch(:lead_num,0) == params.size &&
        (block[11].keys - [:lead_num,:ambiguous_param0]).empty?
    end

    def check_block_segment(instructions,branches:false,locals:[],captures:0,writable:false,integer_unary:false)
      instructions = IMPORT.fold_literal_raises(instructions) if branches
      instructions.filter_map do |ins|
        next ".raiseLiteral #{ins.bytes.inspect}" if IMPORT::LiteralRaise === ins
        next if Integer === ins || (Symbol === ins && ins.to_s.start_with?("RUBY_EVENT_"))
        if branches
          if Array === ins && (ins.first == :getlocal_WC_1 || (writable && ins.first == :setlocal_WC_1))
            raise ArgumentError unless ins.size == 2 && Integer === ins.last && ins.last.between?(3,captures+2)
            next ".#{ins.first} #{ins.last}"
          end
          next ".mark #{label_number(ins)}" if Symbol === ins
          next ".nop" if ins == [:nop]
          next ".putnil" if ins == [:putnil]
          next ".dup" if ins == [:dup]
          next ".pop" if ins == [:pop]
          if Array === ins && ins.size == 2 && [:branchunless,:branchif,:jump].include?(ins.first)
            next ".#{ins.first} #{label_number(ins.last)}"
          end
        end
        raise ArgumentError unless Array === ins
        op,*args = ins
        if integer_unary && (IMPORT.integer_call(ins) || IMPORT.integer_binary_call(ins))
          term = %(.send #{op.to_s.dump} [(#{args.first[:mid].to_s.dump},16,#{args.first[:orig_argc]})])
          next branches ? ".plain (#{term})" : term
        end
        term = case op
        when :putobject
          raise ArgumentError unless args.size == 1 && (Integer === args[0] || [true,false].include?(args[0]))
          ".putobject #{IMPORT.lean_val(IMPORT.encode_val(args.first))}"
        when :getlocal_WC_0, :setlocal_WC_0
          raise ArgumentError unless args.size == 1 && Integer === args[0] && args[0].between?(3,locals.size+2)
          next ".setlocal_WC_0 #{args.first}" if branches && op == :setlocal_WC_0
          raise ArgumentError unless op == :getlocal_WC_0
          ".getlocal_WC_0 #{args.first}"
        when :putobject_INT2FIX_0_, :putobject_INT2FIX_1_, :leave
          raise ArgumentError unless args.empty?
          ".#{op}"
        else
          expected = CALLS.fetch(op).map { |mid| {mid:mid,flag:16,orig_argc:mid == :! ? 0 : 1} }
          raise ArgumentError unless args.eql?(expected)
          calls = args.map { |c| "(#{c[:mid].to_s.dump},#{c[:flag]},#{c[:orig_argc]})" }
          ".send #{op.to_s.dump} [#{calls.join(', ')}]"
        end
        branches ? ".plain (#{term})" : term
      end
    end

    def sole_expression(node)
      while Prism::ParenthesesNode === node || Prism::StatementsNode === node
        return unless Prism::ParenthesesNode === node || node.body.one?
        node = Prism::ParenthesesNode === node ? node.body : node.body.first
      end
      node
    end

    def division_operands(node,scope)
      node = sole_expression(node)
      return unless Prism::CallNode === node && node.name == :/ && node.receiver &&
        !node.safe_navigation? && !node.block && node.arguments&.arguments&.one?
      arg = node.arguments.arguments.first
      return if Prism::IntegerNode === arg
      [node.receiver,arg].map do |operand|
        term,type = expression(operand,scope)
        raise ArgumentError unless type == :int
        term
      end
    end

    def unary_proc?(raw)
      raw.any? { |i| i.start_with?('.plain (.send "opt_succ"', '.plain (.send "opt_send_without_block"') }
    end

    def named_proc_block(name,raw)
      return "def #{name} : List ProcInsn := [#{raw.join(', ')}]" unless unary_proc?(raw)

      <<~LEAN
        namespace Segment_#{name}
        #{proc_block_declaration(raw)}
        end Segment_#{name}
        def #{name} : List ProcInsn := Segment_#{name}.rawBlock
      LEAN
    end

    def proc_block_declaration(raw)
      original = %([#{raw.join(", ")}])
      unless unary_proc?(raw)
        return "def rawBlock : List ProcInsn := #{original}"
      end

      # Resolve branch targets only after expanding calls that change instruction counts.
      <<~LEAN
        #{File.read(File.join(__dir__,"yarv_integer_calls.lean"),encoding:"UTF-8")}
        def originalBlock : List ProcInsn := #{original}
        def expandProcCall : ProcInsn -> List ProcInsn
          | .plain x => (expandIntegerCall x).map ProcInsn.plain
          | x => [x]
        def rawBlock : List ProcInsn := originalBlock.flatMap expandProcCall
      LEAN
    end

    def straight_proof(source,imported,raw,names,division:nil,outcomes:false)
      ops = imported.fetch("instructions").map { |ins| IMPORT.lean_instr(ins) }
      unary = raw.any? { |i| i.start_with?('.send "opt_succ"', '.send "opt_send_without_block"') }
      decode = unary ? "decodeIntegerBlock #{names.size} rawBlock" : "rawBlock.mapM (decodeExpressionInsn #{names.size})"
      header = unary ? "\n" + File.read(File.join(__dir__,"yarv_integer_calls.lean"),encoding:"UTF-8") : ""
      header = header + <<~LEAN

        open Rails.CrubyYarvSemantics
        def sourceExpr : HighExpr := #{source}
        def emitted : List YarvInstr := [#{ops.join(", ")}]
        def rawBlock : List ExpressionInsn := [#{raw.join(", ")}]
        theorem decodedBlock : #{decode} = some emitted := by rfl
        theorem emittedMatches : emitted = compileHighExpr sourceExpr ++ [.leave] := by rfl
      LEAN
      if outcomes
        return header + <<~LEAN
          theorem rawArithmeticOutcome (args : Nat → Int) :
              let env := fun i => YarvVal.int (args i)
              #{decode} = some emitted ∧
              evalYarv emitted.length emitted env = arithmeticResult (evalHighExpr env sourceExpr) :=
            ⟨decodedBlock, arithmeticOutcome args sourceExpr rfl emitted emittedMatches⟩
        LEAN
      end
      if division
        return header + <<~LEAN
          theorem rawDivisionOutcome (args : Nat → Int) :
              let env := fun i => YarvVal.int (args i)
              #{decode} = some emitted ∧
              ∃ x y, evalHighExpr env #{division.first} = some (.int x) ∧
                evalHighExpr env #{division.last} = some (.int y) ∧
                evalYarv emitted.length emitted env =
                  if y = 0 then .raised "ZeroDivisionError" else .returned (.int (Int.fdiv x y)) := by
            intro env
            exact ⟨decodedBlock, _, _, rfl, rfl, divisionOutcome #{division.first} #{division.last}
              env _ _ rfl rfl emitted emittedMatches⟩
        LEAN
      end
      header + <<~LEAN
        theorem sourceReturns (args : Nat -> Int) :
            let env := fun i => YarvVal.int (args i)
            Exists fun v => evalHighExpr env sourceExpr = some v /\\
              evalYarv emitted.length emitted env = .returned v := by
          intro env
          exact Exists.intro _ (And.intro rfl
            (importedExpression_returns sourceExpr emitted emittedMatches env _ rfl))
        theorem rawSourceReturns (args : Nat -> Int) :
            let env := fun i => YarvVal.int (args i)
            Exists fun prog => #{decode} = some prog /\\
              Exists fun v => evalHighExpr env sourceExpr = some v /\\
                evalYarv prog.length prog env = .returned v := by
          exact Exists.intro emitted (And.intro decodedBlock (sourceReturns args))
      LEAN
    end

    def local_arithmetic(nodes,scope)
      writes = []
      nodes.each_with_index do |node,i|
        last = i == nodes.size-1
        if last && !(Prism::LocalVariableWriteNode === node || Prism::LocalVariableOperatorWriteNode === node)
          value,type = expression(node,scope,outcomes:true)
          raise ArgumentError unless type == :int
          return writes.join + "(.result #{value})" + ")" * writes.size
        end
        slot,value,type = assignment(node,scope,outcomes:true)
        raise ArgumentError unless type == :int
        scope[node.name] = [slot,type]
        return writes.join + "(.store #{slot} #{value})" + ")" * writes.size if last
        writes << "(.bind #{slot} #{value} "
      end
      raise ArgumentError
    end

    def local_arithmetic_proof(source,code,raw,slots,arity)
      <<~LEAN

        open Rails.CrubyYarvSemantics
        def sourceProgram : LocalArithmetic := #{source}
        def emitted : List YarvInstr := [#{code.map { |i| IMPORT.lean_instr(i) }.join(", ")}]
        #{proc_block_declaration(raw)}
        theorem decodedBlock : decodeProc #{slots} rawBlock = some emitted := by rfl
        theorem emittedMatches : emitted = sourceProgram.code := by rfl
        theorem rawLocalOutcome (args : Nat → Int) :
            let env := fun i => if i < #{arity} then YarvVal.int (args i) else YarvVal.nilVal
            decodeProc #{slots} rawBlock = some emitted ∧
            evalYarv emitted.length emitted env = arithmeticResult (sourceProgram.denote env) := by
          intro env
          refine ⟨decodedBlock, ?_⟩
          have init : Initialized (fun i => decide (i < #{arity})) env := by
            intro i hi
            exact ⟨args i, ite_eq_left (of_decide_eq_true hi)⟩
          exact LocalArithmetic.sound sourceProgram [] env _ init rfl
      LEAN
    end

    def outcome_path(tree,code,pc,predicate:false,joins:nil)
      if code.fetch(pc)["op"] == "jump"
        target = code.fetch(pc).fetch("target")
        raise ArgumentError unless target > pc
        return "(OutcomesAt.forward (target := #{target}) rfl (by decide) #{outcome_path(tree,code,target,predicate:predicate,joins:joins)})"
      end
      if Continuation === tree
        raise ArgumentError if tree.pc && tree.pc != pc
        unless tree.name
          tree.pc = pc
          path = outcome_path(tree.tree,code,pc,predicate:predicate,joins:joins)
          tree.name = "join#{joins[:defs].size}"
          live = tree.initialized.reject { |i| i < joins[:arity] }.map { |i| "i == #{i}" }
          live << "decide (i < #{joins[:arity]})"
          joins[:defs] << <<~LEAN
            def #{tree.name}Plan : ProcPlan := #{tree_term(tree.tree)}
            theorem #{tree.name}Path : OutcomesAt emitted (fun i => #{live.join(" || ")}) #{pc} #{tree.name}Plan.expand :=
              #{path}
          LEAN
        end
        return "(OutcomesAt.weaken #{tree.name}Path (by intro i h; first | exact h | simp only [Bool.or_eq_true] at h ⊢ <;> grind))"
      end
      tree = expand_guard(*tree) if Array === tree && Array === tree[0]
      value = case tree
              when BindingStep then tree.value
              when Array then tree.first
              else tree
              end
      stop,guard = value_proof(value,code,pc,outcomes:true)
      segment = "⟨rfl,by decide,rfl⟩ rfl"
      if BindingStep === tree
        unless tree.body
          return "(OutcomesAt.storeReturn #{tree.index} #{value} #{stop} #{segment} rfl rfl (fun _ _ => #{finish_path(code,stop+2)}))"
        end
        tail = outcome_path(tree.body,code,stop+1,predicate:predicate,joins:joins)
        return "(OutcomesAt.bind #{tree.index} #{value} #{stop} #{segment} rfl #{tail})"
      end
      unless Array === tree
        if predicate
          return "(OutcomesAt.predicate #{value_term(value)} #{stop} #{guard} (fun _ _ => #{finish_path(code,stop)}))"
        end
        return "(OutcomesAt.leaf #{value} #{stop} #{segment} (fun _ _ => #{finish_path(code,stop)}))"
      end
      raise ArgumentError unless code[stop]["op"] == "branchunless" && code.fetch(stop+1)["op"] == "jump"
      left = code[stop+1].fetch("target")
      right = code[stop].fetch("target")
      raise ArgumentError unless left > stop+1 && right > stop
      "(OutcomesAt.choose #{value_term(value)} #{stop} #{left} #{right} #{guard} rfl rfl (by decide) (by decide) " \
        "#{outcome_path(tree[1],code,left,predicate:predicate,joins:joins)} #{outcome_path(tree[2],code,right,predicate:predicate,joins:joins)})"
    end

    def loop_statements(node,allow_ensure:false)
      statements = node.statements
      raise ArgumentError unless statements
      return statements unless node.begin_modifier?

      wrapper = statements.body.first
      raise ArgumentError unless statements.body.one? && Prism::BeginNode === wrapper &&
        wrapper.statements && !wrapper.rescue_clause && !wrapper.else_clause && (allow_ensure || !wrapper.ensure_clause)
      wrapper.statements
    end

    def loop_plan(nodes,scope,parents,body:false,in_loop:false)
      return ".done" if nodes.empty?
      node,*rest = nodes
      case node
      when Prism::RedoNode
        raise ArgumentError unless in_loop
        "(.restart #{loop_plan(rest,scope,parents,body:body,in_loop:true)})"
      when Prism::BreakNode, Prism::NextNode
        raise ArgumentError unless in_loop
        value = "none"
        if node.arguments
          raise ArgumentError unless node.arguments.arguments.one?
          e,type = expression(node.arguments.arguments.first,scope,outcomes:true)
          raise ArgumentError unless type == :int
          value = "(some #{e})"
        end
        tail = loop_plan(rest,scope,parents,body:body,in_loop:true)
        "(.control #{Prism::BreakNode === node} #{value} #{tail})"
      when Prism::IfNode, Prism::UnlessNode
        raise ArgumentError if !body && rest.empty?
        guard,yes,no = statement_arms(node,scope) do |stmts,local|
          loop_plan(stmts,local,parents,body:true,in_loop:in_loop)
        end
        tail = loop_plan(rest,scope,parents,body:body,in_loop:in_loop)
        "(.branch #{guard_term(guard)} #{yes} #{no} #{tail})"
      when Prism::WhileNode, Prism::UntilNode
        local = scope.dup
        inner = loop_plan(loop_statements(node).body,local,parents,body:true,in_loop:true)
        guard_scope = node.begin_modifier? ? local : scope
        guard = guard_term(guard_expr(node.predicate,guard_scope,outcomes:true))
        tail = loop_plan(rest,scope,parents,body:body,in_loop:in_loop)
        "(.loop #{node.begin_modifier?} #{Prism::UntilNode === node} #{guard} #{inner} #{tail})"
      when Prism::LocalVariableWriteNode, Prism::LocalVariableOperatorWriteNode
        raise ArgumentError if !body && rest.empty?
        i,e,type = assignment(node,scope,outcomes:true,depth:parents.include?(node.name) ? 1 : 0)
        raise ArgumentError unless type == :int
        scope[node.name] = [i,type]
        "(.store #{i} #{e} #{loop_plan(rest,scope,parents,body:body,in_loop:in_loop)})"
      else
        raise ArgumentError if body || !rest.empty?
        e,type = expression(node,scope,outcomes:true)
        raise ArgumentError unless type == :int
        "(.result #{e})"
      end
    end

    def outcome_lowering(tree)
      Joined === tree ? "prefixPlan.lower 0 ++ terminalPlan.lower (prefixPlan.lower 0).length" : "sourcePlan.lower 0"
    end

    def branch_outcome_proof(tree,code,raw,slots,arity,captures:nil,predicate:!captures.nil?,writable:false)
      lowering = outcome_lowering(tree)
      if Joined === tree
        plan = "def prefixPlan : StatementPrefix := #{prefix_term(tree.prefix)}\n" \
          "def terminalPlan : ProcPlan := #{tree_term(tree.tail)}\n" \
          "def sourcePlan : ProcPlan := prefixPlan.thenPlan terminalPlan"
        tree = prefix_paths(tree.prefix,tree.tail)
      else
        plan = "def sourcePlan : ProcPlan := #{tree_term(tree)}"
      end
      decoder = captures ? "decodeClosure #{captures} #{slots-captures}" : "decodeProc #{slots}"
      decoder = "decodeWritableClosure #{captures} #{slots-captures}" if writable
      joins = {defs:[],arity:arity}
      path = outcome_path(tree,code,0,predicate:predicate,joins:joins)
      proof = <<~LEAN
        open Rails.CrubyYarvSemantics
        #{plan}
        def sourceTree : ProcTree := sourcePlan.expand
        def emitted : List YarvInstr := [#{code.map { |i| IMPORT.lean_instr(i) }.join(", ")}]
        #{proc_block_declaration(raw)}
        #{'set_option maxRecDepth 4096 in' unless joins[:defs].empty?}
        theorem decodedBlock : #{decoder} rawBlock = some emitted := by rfl
        theorem emittedMatches : emitted = #{lowering} ++ [.leave] := by rfl
        #{joins[:defs].join}
        theorem sourcePaths : OutcomesAt emitted (fun i => decide (i < #{arity})) 0 sourceTree :=
          #{path}
        theorem rawBranchOutcome (args : Nat → Int) :
            let env := fun i => if i < #{arity} then YarvVal.int (args i) else YarvVal.nilVal
            #{decoder} rawBlock = some emitted ∧
            evalYarv emitted.length emitted env = arithmeticResult (sourcePlan.denote env) := by
          intro env
          rw [← ProcPlan.expand_denote]
          have init : Initialized (fun i => decide (i < #{arity})) env := by
            intro i hi
            exact ⟨args i, ite_eq_left (of_decide_eq_true hi)⟩
          exact ⟨decodedBlock, sourcePaths env init emitted.length (by omega)⟩
      LEAN
      return proof unless captures

      proof + <<~LEAN
        theorem matchBlockOutcome (args : Nat → Int) :
            let env := fun i => if i < #{arity} then YarvVal.int (args i) else YarvVal.nilVal
            matcherResult (evalYarv emitted.length emitted env) =
              some (sourceMatcherResult (sourcePlan.denote env)) := by
          intro env
          rw [(rawBranchOutcome args).2, matcherResult_eq]
      LEAN
    end

    def analyze(params:,body:,dir:,outcomes:false)
      raise ArgumentError unless Array === params && params.uniq == params &&
        params.all? { |name| String === name && /\A[a-z_][a-zA-Z0-9_]*\z/.match?(name) } && String === body
      names = params.map(&:to_sym)
      ast = Prism.parse(body,scopes:[names])
      raise ArgumentError unless ast.success?
      locals = ast.value.locals
      raise ArgumentError unless locals.take(names.length) == names && locals.uniq == locals
      scope = locals.each_with_index.to_h { |name,i| [name,[i,i < names.size ? :int : nil]] }
      root = sole_expression(ast.value.statements)
      array = !outcomes && Prism::CallNode === root && Prism::ArrayNode === sole_expression(root.receiver)
      outcomes = true if Prism::CallNode === root && root.name == :%
      if array
        source = YarvArrayExpression.translate(root,scope)
      elsif outcomes
        nodes = ast.value.statements.body
        stores = nodes.size > 1 || Prism::LocalVariableWriteNode === nodes.first ||
          Prism::LocalVariableOperatorWriteNode === nodes.first
        guarded = Prism::IfNode === nodes.last || Prism::UnlessNode === nodes.last
        if guarded
          source = decision(ast.value.statements,scope,outcomes:true)
        elsif stores
          source = local_arithmetic(nodes,scope)
        else
          source,type = expression(ast.value.statements,scope,outcomes:true)
          raise ArgumentError unless type == :int
        end
      else
        division = division_operands(ast.value.statements,scope)
        source = division ? "(.floorDiv #{division.join(' ')})" : decision(ast.value.statements,scope)
      end
      branches = stores || !(String === source)
      raw = binary_hash = nil
      unary = !array
      imported = IMPORT.import_expression(params:params,body:body,integer_unary:unary) do |block,compiled|
        raw = array ? YarvArrayExpression.raw_block(block,names) : check_block(block,names,branches:branches,locals:locals,integer_unary:unary)
        binary_hash = Digest::SHA256.hexdigest(compiled.to_binary)
      end
      proof = GenAudit.base("CrubyYarvSemantics")
      proof << "\n" << File.read(File.join(__dir__,"yarv_outcomes.lean"),encoding:"UTF-8") if outcomes
      proof << "\n" << File.read(File.join(__dir__,"yarv_outcome_paths.lean"),encoding:"UTF-8") if guarded
      proof << if array
                 YarvArrayExpression.proof(source,imported,raw,names)
               elsif guarded
                 branch_outcome_proof(source,imported.fetch("instructions"),raw,locals.size,names.size)
               elsif stores
                 local_arithmetic_proof(source,imported.fetch("instructions"),raw,locals.size,names.size)
               elsif branches
                 decision_proof(source,imported.fetch("instructions"),raw,locals.size,names.size)
               else
                 straight_proof(source,imported,raw,names,division:division,outcomes:outcomes)
               end
      cert = GenAudit.verify(dir,"source_yarv.lean",proof)
      scope_name = array ? source.last : (outcomes ? "integer_arithmetic_outcomes" : "integer_proc_expression")
      {"status"=>cert.fetch("status"),"scope"=>scope_name,"runtime"=>imported["runtime"],
       "body_sha256"=>Digest::SHA256.hexdigest(body),"params"=>params,"iseq_sha256"=>binary_hash,
       "instructions"=>imported["instructions"],"certificate"=>cert}
    rescue ArgumentError, KeyError, IndexError, SyntaxError, IMPORT::UnsupportedInstructionError
      {"status"=>"unknown","reason"=>"unsupported source or instruction sequence"}
    end
  end
end
