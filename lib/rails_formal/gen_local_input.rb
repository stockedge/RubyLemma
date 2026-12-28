# frozen_string_literal: true
require_relative "gen_input_bytecode"

module RailsFormal
  module GenLocalInput
    module_function

    VM = <<~LEAN
      inductive LocalOp where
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
      deriving Repr, DecidableEq

      def runLocal : List LocalOp → List Int → List Int → Option (Int × List Int)
        | [], [value], locals => some (value, locals)
        | [], _, _ => none
        | .push n :: program, stack, locals =>
            runLocal program (n :: stack) locals
        | .load i :: program, stack, locals =>
            match locals[i]? with
            | some value => runLocal program (value :: stack) locals
            | none => none
        | .store i :: program, value :: stack, locals =>
            match locals[i]? with
            | some _ => runLocal program stack (locals.set i value)
            | none => none
        | .store _ :: _, [], _ => none
        | .dup :: program, value :: stack, locals =>
            runLocal program (value :: value :: stack) locals
        | .dup :: _, [], _ => none
        | .add :: program, right :: left :: stack, locals =>
            match sourceAdd (some left) (some right) with
            | some value => runLocal program (value :: stack) locals
            | none => none
        | .add :: _, _, _ => none
        | .sub :: program, right :: left :: stack, locals =>
            match sourceSub (some left) (some right) with
            | some value => runLocal program (value :: stack) locals
            | none => none
        | .sub :: _, _, _ => none
        | .mul :: program, right :: left :: stack, locals =>
            match sourceMul (some left) (some right) with
            | some value => runLocal program (value :: stack) locals
            | none => none
        | .mul :: _, _, _ => none
        | .div :: program, right :: left :: stack, locals =>
            match sourceDiv (some left) (some right) with
            | some value => runLocal program (value :: stack) locals
            | none => none
        | .div :: _, _, _ => none
        | .mod :: program, right :: left :: stack, locals =>
            match sourceMod (some left) (some right) with
            | some value => runLocal program (value :: stack) locals
            | none => none
        | .mod :: _, _, _ => none
        | .neg :: program, value :: stack, locals =>
            match sourceNeg (some value) with
            | some result => runLocal program (result :: stack) locals
            | none => none
        | .neg :: _, [], _ => none
        | .pos :: program, value :: stack, locals =>
            match sourcePos (some value) with
            | some result => runLocal program (result :: stack) locals
            | none => none
        | .pos :: _, [], _ => none
    LEAN

    OPS = {:+ => "sourceAdd", :- => "sourceSub", :* => "sourceMul", :/ => "sourceDiv", :% => "sourceMod"}.freeze

    def binary(op,left,right)
      helper = OPS.fetch(op) { throw :unsupported }
      x,a = left
      y,b = right
      throw :unsupported if y.zero? && [:/,:%].include?(op)
      value = x.public_send(op,y)
      throw :unsupported if value.bit_length > 4096
      [value,"#{helper} (#{a}) (#{b})"]
    end

    def expr(node,env,depth=0)
      throw :unsupported if depth >= 96
      case node
      when Prism::IntegerNode
        throw :unsupported if node.value.bit_length > 4096
        [node.value,"some (#{node.value})"]
      when Prism::ParenthesesNode
        throw :unsupported unless Prism::StatementsNode === node.body && node.body.body.one?
        expr(node.body.body.first,env,depth+1)
      when Prism::LocalVariableReadNode
        env.fetch(node.name) { throw :unsupported }
      when Prism::CallNode
        throw :unsupported if !node.receiver || node.safe_navigation? || node.block
        args = node.arguments&.arguments || []
        left = expr(node.receiver,env,depth+1)
        return binary(node.name,left,expr(args.first,env,depth+1)) if args.one?
        throw :unsupported unless args.empty? && [:+@,:-@].include?(node.name)
        node.name == :-@ ? [-left[0],"sourceNeg (#{left[1]})"] : left
      else
        throw :unsupported
      end
    end

    def source_body(src)
      parsed = Prism.parse(src)
      nodes = parsed.value.statements.body
      throw :unsupported unless parsed.success? && nodes.size.between?(1,128)
      env = {}
      lines = []
      value = nil
      nodes.each_with_index do |node,j|
        write = Prism::LocalVariableWriteNode === node || Prism::LocalVariableOperatorWriteNode === node
        throw :unsupported unless write || j == nodes.size-1
        pair = expr(write ? node.value : node,env)
        if Prism::LocalVariableOperatorWriteNode === node
          pair = binary(node.binary_operator,env.fetch(node.name) { throw :unsupported },pair)
        end
        value,term = pair
        lines << "  let v#{j} ← #{term}"
        env[node.name] = [value,"some v#{j}"] if write
      end
      throw :unsupported if env.empty?
      names = env.values.map { |_,ref| ref.delete_prefix("some ") }
      lines << "  return (v#{nodes.size-1}, [#{names.join(", ")}])"
      [env,value,lines.join("\n")]
    end

    def program(iseq,names)
      throw :unsupported unless RubyVM::InstructionSequence === iseq
      frame = iseq.to_a
      throw :unsupported unless frame[9] == :top && frame[10] == names && frame[12].empty?
      ops = frame.last.reject { |v| Integer === v || v == :RUBY_EVENT_LINE }
      throw :unsupported unless ops.pop == [:leave] && ops.size.between?(1,512)
      initialized = {}
      ops.map do |op|
        next ".dup" if op == [:dup]
        if Array === op && op.size == 2 && [:getlocal_WC_0,:setlocal_WC_0].include?(op.first)
          slot = names.size+2-op.last
          throw :unsupported unless slot.between?(0,names.size-1)
          if op.first == :setlocal_WC_0
            initialized[slot] = true
            next ".store #{slot}"
          end
          throw :unsupported unless initialized[slot]
          next ".load #{slot}"
        end
        GenInputBytecode.decode(op) || throw(:unsupported)
      end
    end

    def check(expressions,dir,compiled:nil)
      catch(:unsupported) do
        throw :unsupported if expressions.empty? || (compiled && compiled.size != expressions.size)
        values = []
        claims = expressions.each_with_index.map do |src,i|
          env,value,body = source_body(src)
          ops = program(compiled ? compiled[i] : RubyVM::InstructionSequence.compile(src),env.keys)
          values << value
          <<~LEAN
            def localSource#{i} : Option (Int × List Int) := do
            #{body}
            theorem localCompilation#{i} :
                localSource#{i} = some (#{value}, #{env.values.map(&:first)}) ∧
                runLocal [#{ops.join(", ")}] [] (List.replicate #{env.size} 0) = localSource#{i} := by decide
          LEAN
        end
        result = GenAudit.verify(dir,"local_input.lean",GenSourceArithmetic::PRELUDE + VM + claims.join("\n"))
        result["values"] = values if result["status"] == "proved"
        return result
      end
      {"status"=>"unknown","reason"=>"unsupported_local_program"}
    rescue SyntaxError, ArgumentError, EncodingError
      {"status"=>"unknown","reason"=>"invalid_local_program"}
    end
  end
end
