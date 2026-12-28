# frozen_string_literal: true
require_relative "gen_branch_input"

module RailsFormal
  class GenBranchState
    def initialize(names)
      @names = names
      @count = 0
    end

    def condition(pred,env)
      throw :unsupported unless Prism::CallNode === pred && !pred.block && !pred.safe_navigation? &&
        GenBranchInput::CMP.value?(pred.name) && pred.arguments&.arguments&.one?
      left = GenBranchInput.expr(pred.receiver,env)
      right = GenBranchInput.expr(pred.arguments.arguments.first,env)
      op = { :== => "=", :<= => "≤", :>= => "≥" }.fetch(pred.name,pred.name.to_s)
      "(do let a ← #{left}; let b ← #{right}; return decide (a #{op} b) : Option Bool)"
    end

    def block(nodes,state,depth=0)
      throw :unsupported if depth > 32
      lines = []
      result = "none"
      nodes.each do |node|
        id = @count += 1
        throw :unsupported if id > 128
        env = @names.each_with_index.to_h { |name,i| [name,"(#{state}[#{i}]?).join"] }
        write = Prism::LocalVariableWriteNode === node || Prism::LocalVariableOperatorWriteNode === node
        rhs = write ? node.value : node
        if Prism::IfNode === rhs
          cond = condition(rhs.predicate,env)
          other = rhs.subsequent
          throw :unsupported unless !other || Prism::ElseNode === other || Prism::IfNode === other
          yes = block(rhs.statements&.body || [],state,depth+1)
          no = block(Prism::IfNode === other ? [other] : other&.statements&.body || [],state,depth+1)
          lines << "let c#{id} ← #{cond}"
          lines << "let p#{id} ← (if c#{id} then #{yes} else #{no})"
          state = "p#{id}.2"
          term = "p#{id}.1"
          unless write
            result = term
            next
          end
        else
          term = GenBranchInput.expr(rhs,env)
        end
        if Prism::LocalVariableOperatorWriteNode === node
          helper = GenLocalInput::OPS.fetch(node.binary_operator) { throw :unsupported }
          term = "#{helper} (#{env.fetch(node.name)}) (#{term})"
        end
        lines << "let v#{id} ← #{term}"
        result = "some v#{id}"
        if write
          idx = @names.index(node.name) || throw(:unsupported)
          lines << "let s#{id} := #{state}.set #{idx} (#{result})"
          state = "s#{id}"
        end
      end
      lines << "return (#{result}, #{state})"
      "(do #{lines.join('; ')} : Option (Option Int × List (Option Int)))"
    end

    def self.check(expressions,dir,compiled:nil,expected:nil)
      catch(:unsupported) do
        throw :unsupported if expressions.empty? || [compiled,expected].compact.any? { |a| a.size != expressions.size }
        claims = expressions.each_with_index.map do |src,i|
          parsed = Prism.parse(src)
          throw :unsupported unless parsed.success?
          names = parsed.value.locals
          body = new(names).block(parsed.value.statements.body,"initial")
          ops = GenBranchInput.program(compiled ? compiled[i] : RubyVM::InstructionSequence.compile(src),names)
          throw :unsupported if expected && !(Integer === expected[i])
          extra = expected ? " ∧ (stateSource#{i}.map Prod.fst = some (#{expected[i]}))" : ""
          <<~LEAN
            def stateSource#{i} : Option (Int × List (Option Int)) := do
              let initial : List (Option Int) := List.replicate #{names.size} none
              let pair ← #{body}
              let value ← pair.1
              return (value, pair.2)
            theorem stateCompilation#{i} :
                stateSource#{i}.isSome = true ∧
                runBranch [#{ops.join(", ")}] #{ops.size} 0 [] (List.replicate #{names.size} none) = stateSource#{i}#{extra} := by decide
          LEAN
        end
        return GenAudit.verify(dir,"branch_state.lean",GenSourceArithmetic::PRELUDE + GenBranchInput::VM + claims.join("\n"))
      end
      {"status"=>"unknown","reason"=>"unsupported_branch_state"}
    rescue SyntaxError, EncodingError, ArgumentError
      {"status"=>"unknown","reason"=>"invalid_branch_state"}
    end
  end
end
