# frozen_string_literal: true

module RailsFormal
  # Serialize Prism expressions independently of the ISeq and its local slots.
  class GenEvalHandlerSource
    BINARY = {:+ => "add", :- => "sub", :* => "mul", :/ => "floorDiv", :% => "floorMod",
              div: "floorDiv", modulo: "floorMod",
              :& => "bitAnd", :| => "bitOr", :^ => "bitXor"}.freeze
    UNARY = {succ:"successor",next:"nextInt",pred:"predecessor",:+@ => "positive",
             abs:"absolute",magnitude:"magnitude",
             :-@ => "negate",:~ => "complement"}.freeze

    def self.read(method,id,text)
      return unless method
      catch(:unsupported_source) { new.read(method,id,text) }
    end

    def read(method,id,text)
      @locals = method.locals
      @budget = 256
      body = method.body
      body = single(body) if Prism::StatementsNode === body
      check(Prism::BeginNode === body && !body.else_clause)
      call = single(body.statements)
      check(Prism::CallNode === call && call.node_id == id && call.name == :eval &&
        !call.receiver && !call.block && call.arguments&.arguments&.one?)
      literal = call.arguments.arguments.first
      check(Prism::StringNode === literal && literal.unescaped.b == text.b)
      rescue_arm = body.rescue_clause
      if rescue_arm
        check(!rescue_arm.reference && !rescue_arm.subsequent && rescue_arm.exceptions.one?)
        klass = rescue_arm.exceptions.first
        check(Prism::ConstantReadNode === klass && klass.name == :ZeroDivisionError)
      end
      required = method.parameters&.requireds || []
      check(required.all? { |param| Prism::RequiredParameterNode === param })
      [@locals.size,arm(rescue_arm),arm(body.ensure_clause),@locals,required.map(&:name)]
    end

    private

    def check(value)
      throw :unsupported_source,nil unless value
    end

    def single(node)
      check(Prism::StatementsNode === node && node.body.one?)
      node.body.first
    end

    def arm(clause)
      return "none" unless clause
      check(clause.statements && !clause.statements.body.empty?)
      "(some [#{clause.statements.body.map { |n| expression(n) }.join(',')}])"
    end

    def index(node)
      i = @locals.index(node.name)
      check(node.depth.zero? && i)
      i
    end

    def expression(node)
      check((@budget -= 1) >= 0)
      case node
      when Prism::IntegerNode
        check(node.value.bit_length <= 1024)
        "(.literal (#{node.value}))"
      when Prism::ParenthesesNode then expression(single(node.body))
      when Prism::LocalVariableReadNode then "(.read #{index(node)})"
      when Prism::LocalVariableWriteNode then "(.store #{index(node)} #{expression(node.value)})"
      when Prism::LocalVariableOperatorWriteNode
        i = index(node)
        op = BINARY[node.binary_operator]
        check(op)
        "(.store #{i} (.binary .#{op} (.read #{i}) #{expression(node.value)}))"
      when Prism::CallNode
        check(node.receiver && !node.safe_navigation? && !node.block)
        if !node.arguments && (op = UNARY[node.name])
          "(.unary .#{op} #{expression(node.receiver)})"
        else
          op = BINARY[node.name]
          check(op && node.arguments&.arguments&.one?)
          "(.binary .#{op} #{expression(node.receiver)} #{expression(node.arguments.arguments.first)})"
        end
      else check(false)
      end
    end
  end
end
