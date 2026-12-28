# frozen_string_literal: true
require_relative "gen_loop_state"

module RailsFormal
  class GenLoopControl < GenBranchState
    CONTROL = <<~LEAN
      inductive BranchOp where
        | push (n : Int)
        | load (i : Nat)
        | store (i : Nat)
        | dup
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
        | jump (i : Nat)
        | brFalse (i : Nat)
        | brTrue (i : Nat)
        | putNil
        | pop
        | leave
      deriving Repr, DecidableEq

      def runBranch (code : List BranchOp) : Nat → Nat → List (Option Int) → List (Option Int) → Option (Int × List (Option Int))
        | 0, _, _, _ => none
        | fuel + 1, pc, stack, locals =>
            match code[pc]? with
            | none => none
            | some op =>
                let next (stack' : List (Option Int)) (locals' : List (Option Int)) :=
                  runBranch code fuel (pc + 1) stack' locals'
                let binary (f : Int → Int → Int) :=
                  match stack with
                  | some y :: some x :: rest => next (some (f x y) :: rest) locals
                  | _ => none
                let compare (p : Int → Int → Bool) :=
                  match stack with
                  | some y :: some x :: rest =>
                      match code[pc + 1]? with
                      | some (.brFalse target) =>
                          runBranch code fuel (if p x y then pc + 2 else target) rest locals
                      | some (.brTrue target) =>
                          runBranch code fuel (if p x y then target else pc + 2) rest locals
                      | _ => none
                  | _ => none
                match op with
                | .push n => next (some n :: stack) locals
                | .load i =>
                    match locals[i]? with
                    | some (some n) => next (some n :: stack) locals
                    | _ => none
                | .store i =>
                    match stack with
                    | some n :: rest =>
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
                    | some y :: some x :: rest => if y = 0 then none else next (some (Int.fdiv x y) :: rest) locals
                    | _ => none
                | .mod =>
                    match stack with
                    | some y :: some x :: rest => if y = 0 then none else next (some (Int.fmod x y) :: rest) locals
                    | _ => none
                | .neg =>
                    match stack with
                    | some x :: rest => next (some (-x) :: rest) locals
                    | _ => none
                | .pos =>
                    match stack with
                    | some _ :: _ => next stack locals
                    | _ => none
                | .lt => compare (· < ·)
                | .le => compare (· ≤ ·)
                | .gt => compare (· > ·)
                | .ge => compare (· ≥ ·)
                | .eq => compare (· = ·)
                | .jump target => runBranch code fuel target stack locals
                | .brFalse _ | .brTrue _ => none
                | .putNil => next (none :: stack) locals
                | .pop =>
                    match stack with
                    | _ :: rest => next rest locals
                    | _ => none
                | .leave =>
                    match stack with
                    | [some result] => some (result, locals)
                    | _ => none

      inductive Signal where
        | normal
        | stop
        | skip
        deriving DecidableEq, Repr

      abbrev Env430 := List (Option Int)
      abbrev Action := Env430 → Option (Signal × Env430)

      def seq430 (first second : Action) : Action :=
        fun env =>
          match first env with
          | none => none
          | some (.stop, nextEnv) => some (.stop, nextEnv)
          | some (.skip, nextEnv) => some (.skip, nextEnv)
          | some (.normal, nextEnv) => second nextEnv

      def loop430 (untilFlag : Bool) (guardFn : Env430 → Option Bool) (body : Action) : Nat → Action
        | 0 => fun _ => none
        | fuel + 1 => fun env =>
            match guardFn env with
            | none => none
            | some guard =>
                if guard == untilFlag then
                  some (.normal, env)
                else
                  match body env with
                  | none => none
                  | some (.stop, nextEnv) => some (.normal, nextEnv)
                  | some (.skip, nextEnv) => loop430 untilFlag guardFn body fuel nextEnv
                  | some (.normal, nextEnv) => loop430 untilFlag guardFn body fuel nextEnv
    LEAN

    def actions(nodes,depth=0,inside=false)
      throw :unsupported if depth > 32
      env = @names.each_with_index.to_h { |name,i| [name,"(st[#{i}]?).join"] }
      steps = nodes.map do |node|
        throw :unsupported if (@count += 1) > 128
        case node
        when Prism::BreakNode, Prism::NextNode
          throw :unsupported unless inside && !node.arguments
          "(fun st => some (.#{Prism::BreakNode === node ? 'stop' : 'skip'}, st))"
        when Prism::WhileNode, Prism::UntilNode
          throw :unsupported if node.begin_modifier?
          body = actions(node.statements&.body || [],depth+1,true)
          "(loop430 #{Prism::UntilNode === node} (fun st => #{condition(node.predicate,env)}) #{body} 65)"
        when Prism::IfNode
          alt = node.subsequent
          throw :unsupported unless !alt || Prism::IfNode === alt || Prism::ElseNode === alt
          yes = actions(node.statements&.body || [],depth+1,inside)
          no = actions(Prism::IfNode === alt ? [alt] : alt&.statements&.body || [],depth+1,inside)
          "(fun st => do let c ← #{condition(node.predicate,env)}; (if c then #{yes} else #{no} : Action) st)"
        when Prism::LocalVariableWriteNode, Prism::LocalVariableOperatorWriteNode
          part = block([node],"st")
          "(fun st => do let p ← #{part}; return (.normal, p.2))"
        else
          throw :unsupported
        end
      end
      steps.reverse_each.reduce("(fun st => some (.normal, st))") { |rest,step| "(seq430 #{step} #{rest})" }
    end

    def source(nodes)
      throw :unsupported if nodes.empty?
      action = actions(nodes[0...-1])
      tail = block([nodes.last],"finalState")
      "(do let res ← (#{action} : Action) initial; guard (res.1 = Signal.normal); let finalState := res.2; #{tail})"
    end

    CMP = GenBranchInput::CMP
    def self.program(iseq,names)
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
      ops.each_with_index.map do |op,pc|
        next ".putNil" if op == [:putnil]
        next ".pop" if op == [:pop]
        next ".leave" if op == [:leave]
        next ".dup" if op == [:dup]
        name,arg = op
        if op.size == 2 && [:getlocal_WC_0,:setlocal_WC_0].include?(name)
          slot = names.size + 2 - arg
          throw :unsupported unless slot.between?(0,names.size-1)
          next ".#{name == :getlocal_WC_0 ? 'load' : 'store'} #{slot}"
        end
        if CMP.key?(name)
          throw :unsupported unless op == [name,{mid:CMP[name],flag:16,orig_argc:1}]
          next ".#{name.to_s.delete_prefix('opt_')}"
        end
        branch = {jump:"jump",branchif:"brTrue",branchunless:"brFalse"}[name]
        if branch
          target = labels[arg]
          throw :unsupported unless target && target < ops.size
          next ".#{branch} #{target}"
        end
        GenInputBytecode.decode(op) || throw(:unsupported)
      end
    end

    def self.check(expressions,dir,compiled:nil,expected:nil)
      catch(:unsupported) do
        throw :unsupported if expressions.empty? || [compiled,expected].compact.any? { |a| a.size != expressions.size }
        claims = expressions.each_with_index.map do |src,i|
          parsed = Prism.parse(src)
          throw :unsupported unless parsed.success?
          names = parsed.value.locals
          body = new(names).source(parsed.value.statements.body)
          ops = program(compiled ? compiled[i] : RubyVM::InstructionSequence.compile(src),names)
          throw :unsupported if expected && !(Integer === expected[i])
          extra = expected ? " ∧ (controlSource#{i}.map Prod.fst = some (#{expected[i]}))" : ""
          <<~LEAN
            def controlSource#{i} : Option (Int × List (Option Int)) := do
              let initial : List (Option Int) := List.replicate #{names.size} none
              let pair ← #{body}
              let value ← pair.1
              return (value, pair.2)
            set_option maxRecDepth 4096 in
            theorem controlCompilation#{i} :
                controlSource#{i}.isSome = true ∧
                runBranch [#{ops.join(", ")}] 512 0 [] (List.replicate #{names.size} none) = controlSource#{i}#{extra} := by decide
          LEAN
        end
        return GenAudit.verify(dir,"loop_control.lean",GenSourceArithmetic::PRELUDE + CONTROL + claims.join("\n"))
      end
      {"status"=>"unknown","reason"=>"unsupported_loop_control"}
    rescue SyntaxError, EncodingError, ArgumentError
      {"status"=>"unknown","reason"=>"invalid_loop_control"}
    end
  end
end
