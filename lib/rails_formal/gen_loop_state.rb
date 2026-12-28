# frozen_string_literal: true
require_relative "gen_branch_state"

module RailsFormal
  class GenLoopState < GenBranchState
    LOOP = <<~LEAN
      def sourceLoop (untilFlag : Bool) (guardFn : List (Option Int) → Option Bool) (body : List (Option Int) → Option (Option Int × List (Option Int))) : Nat → List (Option Int) → Option (List (Option Int))
        | 0, _ => none
        | fuel + 1, state =>
            match guardFn state with
            | some guard =>
                if guard == untilFlag then some state
                else
                  match body state with
                  | some (_, nextState) => sourceLoop untilFlag guardFn body fuel nextState
                  | none => none
            | none => none
    LEAN

    def block(nodes,state,depth=0)
      throw :unsupported if depth > 32
      idx = nodes.index { |n| Prism::WhileNode === n || Prism::UntilNode === n }
      return super unless idx
      node = nodes[idx]
      throw :unsupported if node.begin_modifier?
      id = @count += 1
      throw :unsupported if id > 128
      before = super(nodes.take(idx),state,depth)
      local = "loopEnv#{id}"
      env = @names.each_with_index.to_h { |name,i| [name,"(#{local}[#{i}]?).join"] }
      guard = condition(node.predicate,env)
      body = block(node.statements&.body || [],local,depth+1)
      rest = block(nodes.drop(idx+1),"after#{id}",depth)
      "(do let pre#{id} ← #{before}; " \
        "let after#{id} ← sourceLoop #{Prism::UntilNode === node} " \
        "(fun #{local} => #{guard}) (fun #{local} => #{body}) 65 pre#{id}.2; #{rest})"
    end

    CMP = GenBranchInput::CMP
    def self.program(iseq,names)
      throw :unsupported unless RubyVM::InstructionSequence === iseq
      frame = iseq.to_a
      throw :unsupported unless frame[9] == :top && frame[10] == names && frame[12].empty?
      labels = {}
      ops = []
      # Do not fold across a label: it could be a jump into the pair.
      raw = frame.last.reject { |v| Integer === v || v == :RUBY_EVENT_LINE }
      raw.each_with_index do |op,i|
        next if op == [:putnil] && raw[i+1] == [:pop]
        next if op == [:pop] && i.positive? && raw[i-1] == [:putnil]
        if Symbol === op && op.match?(/\Alabel_\d+\z/)
          labels[op] = ops.length
        else
          throw :unsupported unless Array === op
          ops << op
        end
      end
      throw :unsupported unless ops.size.between?(1,512)
      ops.each_with_index.map do |op,pc|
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
          body = new(names).block(parsed.value.statements.body,"initial")
          ops = program(compiled ? compiled[i] : RubyVM::InstructionSequence.compile(src),names)
          throw :unsupported if expected && !(Integer === expected[i])
          extra = expected ? " ∧ (loopSource#{i}.map Prod.fst = some (#{expected[i]}))" : ""
          <<~LEAN
            def loopSource#{i} : Option (Int × List (Option Int)) := do
              let initial : List (Option Int) := List.replicate #{names.size} none
              let pair ← #{body}
              let value ← pair.1
              return (value, pair.2)
            set_option maxRecDepth 4096 in
            theorem loopCompilation#{i} :
                loopSource#{i}.isSome = true ∧
                runBranch [#{ops.join(", ")}] 512 0 [] (List.replicate #{names.size} none) = loopSource#{i}#{extra} := by decide
          LEAN
        end
        return GenAudit.verify(dir,"loop_state.lean",GenSourceArithmetic::PRELUDE + GenBranchInput::VM + LOOP + claims.join("\n"))
      end
      {"status"=>"unknown","reason"=>"unsupported_loop_state"}
    rescue SyntaxError, EncodingError, ArgumentError
      {"status"=>"unknown","reason"=>"invalid_loop_state"}
    end
  end
end
