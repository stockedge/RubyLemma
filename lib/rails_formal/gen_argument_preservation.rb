# frozen_string_literal: true
require_relative "gen_argument_code"

module RailsFormal
  module GenArgumentPreservation
    module_function

    def term(node, locals, depth = 0)
      throw :unsupported if depth >= 64

      child = ->(n) { term(n, locals, depth + 1) }

      case node
      when Prism::IntegerNode
        throw :unsupported if node.value.bit_length > 4096
        ".lit (#{node.value})"
      when Prism::LocalVariableReadNode
        slot = locals.fetch(node.name) { throw :unsupported }
        ".localSlot #{slot}"
      when Prism::ParenthesesNode
        throw :unsupported unless Prism::StatementsNode === node.body && node.body.body.one?
        child.call(node.body.body.first)
      when Prism::CallNode
        throw :unsupported if !node.receiver || node.safe_navigation? || node.block
        args = node.arguments&.arguments || []

        if args.empty?
          case node.name
          when :+@
            ".unary .pos (#{child.call(node.receiver)})"
          when :-@
            ".unary .neg (#{child.call(node.receiver)})"
          else
            throw :unsupported
          end
        else
          throw :unsupported unless args.one?
          op = {
            :+ => ".add",
            :- => ".sub",
            :* => ".mul",
            :/ => ".div",
            :% => ".mod"
          }.fetch(node.name) { throw :unsupported }
          ".binary #{op} (#{child.call(node.receiver)}) (#{child.call(args.first)})"
        end
      else
        throw :unsupported
      end
    end

    def opcode(op)
      case op
      when ".neg", ".pos" then ".unary #{op}"
      when ".add", ".sub", ".mul", ".div", ".mod" then ".binary #{op}"
      when /\A[.]push \(-?\d+\)\z/, /\A[.]load \d+\z/ then op
      else throw :unsupported
      end
    end

    def claim(i,block,frame)
      outer = block.body.body.last
      matcher = outer.arguments.arguments.first
      throw :unsupported unless Prism::CallNode === matcher && !matcher.receiver && !matcher.block
      args = matcher.arguments&.arguments || []
      throw :unsupported if args.empty?
      slots = block.locals.each_with_index.to_h
      terms = args.map { |arg| term(arg,slots) }
      ops = GenArgumentCode.program(block,frame).map { |op| opcode(op) }
      <<~LEAN
        def actualOps#{i} : List Op := [#{ops.join(", ")}]
        def sourceArgs#{i} : List Expr := [#{terms.join(", ")}]
        set_option maxRecDepth 4096 in
        theorem opcodeAgreement#{i} :
            actualOps#{i} = sourceArgs#{i}.foldr emit [] := by decide
        theorem argumentPreservation#{i} (env : Env) (stack : Stack) :
            run env actualOps#{i} stack = evalArgs env sourceArgs#{i} stack := by
          rw [opcodeAgreement#{i}]
          exact args_correct env sourceArgs#{i} stack
      LEAN
    end

    def check(source,dir)
      unknown = {"status"=>"unknown","reason"=>"unsupported_argument_translation"}
      catch(:unsupported) do
        parsed = Prism.parse(source)
        return unknown unless parsed.success?
        scanner = GenSpecInput.new
        scanner.visit(parsed.value)
        return unknown if scanner.examples.empty?
        frames = scanner.frames(RubyVM::InstructionSequence.compile(source))
        claims = scanner.examples.each_with_index.map do |block,i|
          location = scanner.extract(block,frames).last.fetch("location")
          claim(i,block,frames.fetch(location).first)
        end
        text = GenAudit.base("GenArgumentPreservation") + "\nopen ArgumentPreservation\n" + claims.join("\n")
        proof = GenAudit.verify(dir,"argument_preservation.lean",text)
        return proof.merge("scope"=>"integer_argument_translation","examples"=>claims.size,
                           "sha256_source"=>Digest::SHA256.hexdigest(source),"whole_program"=>"unknown")
      end
      unknown
    rescue SyntaxError, ArgumentError, EncodingError, SystemCallError
      unknown
    end
  end
end
