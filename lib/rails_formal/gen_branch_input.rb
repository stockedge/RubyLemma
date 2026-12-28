# frozen_string_literal: true
require_relative "gen_local_input"

module RailsFormal
  module GenBranchInput
    module_function

    VM = <<~LEAN
      inductive BranchOp where
        | push (n : Int)
        | load (i : Nat)
        | store (i : Nat)
        | dup
        | flipFlag
        | popFlag
        | add
        | sub
        | mul
        | div
        | mod
        | neg
        | pos
        | lt
        | le
        | gt
        | ge
        | eq
        | neq
        | jump (i : Nat)
        | brFalse (i : Nat)
        | brTrue (i : Nat)
        | leave
      deriving Repr, DecidableEq

      -- Resume integer evaluation only once all comparison flags are consumed.
      def runFlags (code : List BranchOp) : Nat → Nat → List Bool → Option Nat
        | _, pc, [] => some pc
        | 0, _, _::_ => none
        | fuel+1, pc, b::bs =>
          match code[pc]? with
          | some (.jump target) =>
            if pc < target && target < code.length then runFlags code fuel target (b::bs) else none
          | some .flipFlag => runFlags code fuel (pc+1) ((!b)::bs)
          | some .dup => runFlags code fuel (pc+1) (b::b::bs)
          | some .popFlag => runFlags code fuel (pc+1) bs
          | some (.brFalse target) => runFlags code fuel (if b then pc+1 else target) bs
          | some (.brTrue target) => runFlags code fuel (if b then target else pc+1) bs
          | _ => none

      theorem flagJump_correct (code : List BranchOp) (fuel pc target : Nat) (b : Bool) (bs : List Bool)
          (h : code[pc]? = some (.jump target)) (forward : pc < target) (inside : target < code.length) :
          runFlags code (fuel+1) pc (b::bs) = runFlags code fuel target (b::bs) := by
        simp [runFlags, h, forward, inside]

      theorem flipFlag_correct (code : List BranchOp) (fuel pc : Nat) (b : Bool) (bs : List Bool)
          (h : code[pc]? = some .flipFlag) :
          runFlags code (fuel+1) pc (b::bs) = runFlags code fuel (pc+1) ((!b)::bs) := by
        simp [runFlags, h]

      def runBranch (code : List BranchOp) : Nat → Nat → List Int → List (Option Int) → Option (Int × List (Option Int))
        | 0, _, _, _ => none
        | fuel + 1, pc, stack, locals =>
            match code[pc]? with
            | none => none
            | some op =>
                let next (stack' : List Int) (locals' : List (Option Int)) :=
                  runBranch code fuel (pc + 1) stack' locals'
                let binary (f : Int → Int → Int) :=
                  match stack with
                  | y :: x :: rest => next (f x y :: rest) locals
                  | _ => none
                let compare (p : Int → Int → Bool) :=
                  match stack with
                  | y :: x :: rest =>
                      match runFlags code code.length (pc+1) [p x y] with
                      | some target => runBranch code fuel target rest locals
                      | none => none
                  | _ => none
                match op with
                | .push n => next (n :: stack) locals
                | .load i =>
                    match locals[i]? with
                    | some (some n) => next (n :: stack) locals
                    | _ => none
                | .store i =>
                    match stack with
                    | n :: rest =>
                        if i < locals.length then
                          next rest (locals.set i (some n))
                        else
                          none
                    | _ => none
                | .dup =>
                    match stack with
                    | n :: _ => next (n :: stack) locals
                    | _ => none
                | .add => binary (· + ·)
                | .sub => binary (· - ·)
                | .mul => binary (· * ·)
                | .div =>
                    match stack with
                    | y :: x :: rest => if y = 0 then none else next (Int.fdiv x y :: rest) locals
                    | _ => none
                | .mod =>
                    match stack with
                    | y :: x :: rest => if y = 0 then none else next (Int.fmod x y :: rest) locals
                    | _ => none
                | .neg =>
                    match stack with
                    | x :: rest => next (-x :: rest) locals
                    | _ => none
                | .pos =>
                    match stack with
                    | x :: _ => next stack locals
                    | _ => none
                | .lt => compare (· < ·)
                | .le => compare (· ≤ ·)
                | .gt => compare (· > ·)
                | .ge => compare (· ≥ ·)
                | .eq => compare (· = ·)
                | .neq => compare (· ≠ ·)
                | .jump target => runBranch code fuel target stack locals
                | .brFalse _ | .brTrue _ | .flipFlag | .popFlag => none
                | .leave =>
                    match stack with
                    | [result] => some (result, locals)
                    | _ => none
    LEAN

    CMP = {opt_lt: :<, opt_le: :<=, opt_gt: :>, opt_ge: :>=, opt_eq: :==}.freeze

    GUARD_CMP = CMP.merge(opt_neq: :!=).freeze

    def comparison_op(op)
      name = op.first
      mid = GUARD_CMP.fetch(name) { throw :unsupported }
      # CRuby carries both the equality fallback and inequality call sites.
      methods = name == :opt_neq ? [:==,mid] : [mid]
      expected = methods.map { |m| {mid:m,flag:16,orig_argc:1} }
      throw :unsupported unless op.drop(1) == expected
      ".#{name.to_s.delete_prefix('opt_')}"
    end

    CONDITIONAL = [:branchif,:branchunless].freeze
    JUMPS = (CONDITIONAL + [:jump]).freeze

    # Nested joins can test the saved Boolean again before consuming it.
    # Follow only forward edges. A failed duplicate test pops the saved copy
    # and resumes evaluation of the next operand.
    def guard_successor(ops,branch,j)
      while ops[j] == [:dup]
        throw :unsupported unless ops[j+2] == [:pop]
        sense,target = ops[j+1]
        throw :unsupported unless CONDITIONAL.include?(sense) &&
          Integer === target && target > j+2 && target < ops.size
        return j+3 unless sense == branch
        j = target
      end
      join,dest = ops[j]
      throw :unsupported unless CONDITIONAL.include?(join)
      branch == join ? dest : j+1
    end

    # A taken dup/branch/pop keeps the tested Boolean for the join branch.
    # Its value is known on that edge, so jump directly to its successor.
    def normalize_guards(ops)
      return ops unless ops.include?([:pop])
      kept = {}
      ops.each_with_index do |op,i|
        next if kept.key?(i)
        if op == [:dup] && ops[i+2] == [:pop]
          branch,j = ops[i+1]
          throw :unsupported unless i > 0 && GUARD_CMP.key?(ops[i-1].first) &&
            CONDITIONAL.include?(branch) && Integer === j && j > i+2 && j < ops.size
          kept[i] = [branch,guard_successor(ops,branch,j)]
          kept[i+1] = kept[i+2] = nil
        else
          throw :unsupported if op == [:pop]
          kept[i] = op
        end
      end
      compact = kept.compact
      positions = compact.keys.each_with_index.to_h
      positions[ops.size] = compact.size
      compact.values.map do |op|
        next op unless JUMPS.include?(op.first)
        [op.first,positions.fetch(op.last) { throw :unsupported }]
      end
    end

    def program(iseq,names,unfused:false)
      throw :unsupported unless RubyVM::InstructionSequence === iseq
      frame = iseq.to_a
      throw :unsupported unless frame[9] == :top && frame[10] == names && frame[12].empty?
      labels = {}
      ops = []
      frame.last.each do |op|
        next if Integer === op || op == :RUBY_EVENT_LINE
        if Symbol === op && op.match?(/\Alabel_\d+\z/)
          labels[op] = ops.length
        else
          throw :unsupported unless Array === op
          ops << op
        end
      end
      throw :unsupported unless ops.size.between?(1,512)
      ops = ops.map do |op|
        JUMPS.include?(op.first) ? [op.first,labels.fetch(op.last) { throw :unsupported }] : op
      end
      # A conditional producing a Boolean can jump to a shared dup/branch.
      # Keep its original PCs so the flag VM sees the complete join sequence.
      raw_flags = ops.each_with_index.any? do |op,i|
        op.first == :opt_not || (op.first == :jump && i > 0 && GUARD_CMP.key?(ops[i-1].first))
      end
      ops = normalize_guards(ops) unless unfused || raw_flags
      ops.each_with_index.map do |op,pc|
        next ".leave" if op == [:leave]
        next ".flipFlag" if op == [:opt_not,{mid: :!,flag:16,orig_argc:0}]
        if op == [:pop]
          throw :unsupported unless pc >= 2 && ops[pc-2] == [:dup] &&
            CONDITIONAL.include?(ops[pc-1].first) && !labels.value?(pc) && !labels.value?(pc-1)
          next ".popFlag"
        end
        next ".dup" if op == [:dup]
        name,arg = op
        if op.size == 2 && [:getlocal_WC_0,:setlocal_WC_0].include?(name)
          slot = names.size + 2 - arg
          throw :unsupported unless slot.between?(0,names.size-1)
          next ".#{name == :getlocal_WC_0 ? 'load' : 'store'} #{slot}"
        end
        next comparison_op(op) if GUARD_CMP.key?(name)
        branch = {jump:"jump",branchif:"brTrue",branchunless:"brFalse"}[name]
        if branch
          target = arg
          throw :unsupported unless target && target > pc && target < ops.size
          next ".#{branch} #{target}"
        end
        GenInputBytecode.decode(op) || throw(:unsupported)
      end
    end

    def guard_expr(node,depth,model:false,&render)
      throw :unsupported if depth >= 64
      child = ->(n) { guard_expr(n,depth+1,model:model,&render) }
      case node
      when Prism::ParenthesesNode
        throw :unsupported unless Prism::StatementsNode === node.body && node.body.body.one?
        child.call(node.body.body.first)
      when Prism::IfNode, Prism::UnlessNode
        throw :unsupported if model
        predicate = child.call(node.predicate)
        yes,no = guard_arms(node).map(&child)
        "(do let flag ← #{predicate}; if flag then #{yes} else #{no} : Option Bool)"
      when Prism::AndNode, Prism::OrNode
        both = Prism::AndNode === node
        left = child.call(node.left)
        right = child.call(node.right)
        return ".#{both ? 'both' : 'either'} (#{left}) (#{right})" if model
        yes,no = both ? [right,"some false"] : ["some true",right]
        "(do let flag ← #{left}; if flag then #{yes} else #{no} : Option Bool)"
      when Prism::CallNode
        if node.name == :!
          throw :unsupported if model || !node.receiver || node.block || node.safe_navigation? || node.arguments
          return "(#{child.call(node.receiver)}).map Bool.not"
        end
        throw :unsupported unless node.receiver && !node.block && !node.safe_navigation? &&
          node.arguments&.arguments&.one?
        cmp = GUARD_CMP.key(node.name) || throw(:unsupported)
        x = render.call(node.receiver)
        y = render.call(node.arguments.arguments.first)
        return ".cmp .#{cmp.to_s.delete_prefix('opt_')} (#{x}) (#{y})" if model
        op = { :!= => "≠", :== => "=", :<= => "≤", :>= => "≥" }.fetch(node.name,node.name.to_s)
        "(do let a ← #{x}; let b ← #{y}; return decide (a #{op} b) : Option Bool)"
      else
        throw :unsupported
      end
    end

    # Return expressions in predicate-true, predicate-false order.
    def guard_arms(node)
      inverted = Prism::UnlessNode === node
      other = inverted ? node.else_clause : node.subsequent
      throw :unsupported unless node.statements&.body&.one?
      body = node.statements.body.first
      case other
      when Prism::IfNode
        [body,other]
      when Prism::ElseNode
        throw :unsupported unless other.statements&.body&.one?
        fallback = other.statements.body.first
        inverted ? [fallback,body] : [body,fallback]
      else
        throw :unsupported
      end
    end

    def guard_case(node,depth,model:false,&render)
      fallback = node.else_clause
      throw :unsupported unless node.predicate.nil? && !node.conditions.empty? &&
        Prism::ElseNode === fallback && fallback.statements&.body&.one?
      arms = []
      node.conditions.each do |clause|
        throw :unsupported unless Prism::WhenNode === clause && clause.statements&.body&.one? &&
          !clause.conditions.empty?
        body = render.call(clause.statements.body.first)
        throw :unsupported if depth + arms.size + clause.conditions.size > 64
        guards = clause.conditions.map { |c| guard_expr(c,depth+1,model:model,&render) }
        # Keep the arm body once, even when it contains another case.
        combined = guards.reverse_each.reduce do |rest,g|
          if model
            ".either (#{g}) (#{rest})"
          else
            "(do let flag ← #{g}; if flag then some true else #{rest} : Option Bool)"
          end
        end
        arms << [combined,body]
      end
      last = render.call(fallback.statements.body.first)
      if model
        pairs = arms.map { |g,b| "(#{g}, #{b})" }
        return "lowerCase (#{last}) [#{pairs.join(', ')}]"
      end
      arms.reverse_each.reduce(last) do |rest,(g,b)|
        "(do let flag ← #{g}; if flag then #{b} else #{rest} : Option Int)"
      end
    end

    def expr(node,env,depth=0)
      throw :unsupported if depth >= 64
      child = ->(n) { expr(n,env,depth+1) }
      case node
      when Prism::IntegerNode
        throw :unsupported if node.value.bit_length > 4096
        "some (#{node.value})"
      when Prism::LocalVariableReadNode
        env.fetch(node.name) { throw :unsupported }
      when Prism::ParenthesesNode
        throw :unsupported unless Prism::StatementsNode === node.body && node.body.body.one?
        child.call(node.body.body.first)
      when Prism::CaseNode
        guard_case(node,depth,&child)
      when Prism::IfNode, Prism::UnlessNode
        cond = guard_expr(node.predicate,depth+1,&child)
        yes,no = guard_arms(node).map(&child)
        "(do let flag ← #{cond}; if flag then #{yes} else #{no} : Option Int)"
      when Prism::CallNode
        throw :unsupported if !node.receiver || node.safe_navigation? || node.block
        left = child.call(node.receiver)
        args = node.arguments&.arguments || []
        return "sourceNeg (#{left})" if args.empty? && node.name == :-@
        return left if args.empty? && node.name == :+@
        throw :unsupported unless args.one?
        helper = GenLocalInput::OPS.fetch(node.name) { throw :unsupported }
        "#{helper} (#{left}) (#{child.call(args.first)})"
      else
        throw :unsupported
      end
    end

    def check(expressions,dir,compiled:nil,expected:nil)
      catch(:unsupported) do
        throw :unsupported if expressions.empty? || [compiled,expected].compact.any? { |a| a.size != expressions.size }
        claims = expressions.each_with_index.map do |src,i|
          parsed = Prism.parse(src)
          nodes = parsed.value.statements.body
          throw :unsupported unless parsed.success? && nodes.size.between?(1,128)
          env = {}
          lines = nodes.each_with_index.map do |node,j|
            write = Prism::LocalVariableWriteNode === node
            throw :unsupported unless write || j == nodes.size-1
            term = expr(write ? node.value : node,env)
            env[node.name] = "some v#{j}" if write
            "  let v#{j} ← #{term}"
          end
          source_iseq = RubyVM::InstructionSequence.compile(src)
          actual = compiled ? compiled[i] : source_iseq
          ops = program(actual,env.keys)
          raw = program(actual,env.keys,unfused:true)
          agreement = ""
          if compiled
            reference = program(source_iseq,env.keys,unfused:true)
            agreement = <<~LEAN
              set_option maxRecDepth 4096 in
              theorem branchAgreement#{i} :
                  branchOps#{i} = [#{reference.join(", ")}] := by decide +kernel
            LEAN
          end
          throw :unsupported if expected && !(Integer === expected[i])
          extra = expected ? " ∧ (branchSource#{i}.map Prod.fst = some (#{expected[i]}))" : ""
          <<~LEAN
            def branchSource#{i} : Option (Int × List (Option Int)) := do
            #{lines.join("\n")}
              return (v#{nodes.size-1}, [#{env.values.join(", ")}])
            def branchOps#{i} : List BranchOp := [#{raw.join(", ")}]
            #{agreement}
            theorem branchCompilation#{i} :
                runBranch branchOps#{i} #{raw.size} 0 [] (List.replicate #{env.size} none) = branchSource#{i} ∧
                branchSource#{i}.isSome = true ∧
                runBranch [#{ops.join(", ")}] #{ops.size} 0 [] (List.replicate #{env.size} none) = branchSource#{i}#{extra} := by decide
          LEAN
        end
        return GenAudit.verify(dir,"branch_input.lean",GenSourceArithmetic::PRELUDE + VM + claims.join("\n"))
      end
      {"status"=>"unknown","reason"=>"unsupported_branch_program"}
    rescue SyntaxError, EncodingError, ArgumentError
      {"status"=>"unknown","reason"=>"invalid_branch_program"}
    end
  end
end
