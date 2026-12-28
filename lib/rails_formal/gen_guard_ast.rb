# frozen_string_literal: true

module RailsFormal
  # Serialize the accepted Prism subtree independently of path enumeration
  # and the direct Lean expression printer. Only generated identifiers,
  # closed constructors, decimal integers and byte lists enter Lean.
  class GenGuardAst
    MODEL = <<~LEAN
      inductive RubyTest where
        | truth (b : Bool)
        | both (l r : RubyTest)
        | either (l r : RubyTest)
        | neg (p : RubyTest)
        | lt (l r : Int)
        | le (l r : Int)
        | gt (l r : Int)
        | ge (l r : Int)
        | eq (l r : Int)
        | ne (l r : Int)
        | range (x : Int) (lo hi : Option Int) (exclusive : Bool)

      def RubyTest.run : RubyTest -> Bool
        | .truth b => b
        | .both a b => a.run && b.run
        | .either a b => a.run || b.run
        | .neg p => !p.run
        | .lt x y => decide (x < y)
        | .le x y => decide (x <= y)
        | .gt x y => decide (x > y)
        | .ge x y => decide (x >= y)
        | .eq x y => decide (x = y)
        | .ne x y => !(decide (x = y))
        | .range x lo hi excl =>
          (match lo with | none => true | some a => decide (a <= x)) &&
          (match hi with | none => true | some b => if excl then decide (x < b) else decide (x <= b))

      inductive RubyText where
        | bytes (xs : List UInt8)
        | decimal (n : Int)
        | append (l r : RubyText)
        | branch (p : RubyTest) (yes no : RubyText)

      def RubyText.run : RubyText -> List UInt8
        | .bytes xs => xs
        | .decimal n => (toString n).toUTF8.data.toList
        | .append l r => l.run ++ r.run
        | .branch p yes no => if p.run then yes.run else no.run

    LEAN

    OPS = { :< => "lt", :<= => "le", :> => "gt", :>= => "ge", :== => "eq", :!= => "ne" }.freeze

    def initialize(inputs)
      @inputs = inputs
      @bindings = {}
    end

    attr_reader :tree

    def theorem(method,call,params,target)
      method.body.body.each do |stmt|
        break if stmt.equal?(call)
        case stmt
        when Prism::LocalVariableWriteNode
          @bindings[stmt.name] = text(stmt.value)
        when Prism::IfNode
          yes = one(stmt.statements)
          no = one(stmt.subsequent.statements)
          reject unless yes.name == no.name
          @bindings[yes.name] = branch(test(stmt.predicate),text(yes.value),text(no.value))
        else reject
        end
      end
      @tree = text(call.arguments.arguments.fetch(0))
      MODEL + "theorem astTranslation #{params} : RubyText.run #{tree} = #{target} := by\n" \
        "  simp [RubyText.run, RubyTest.run] <;> (repeat' first | rfl | split | omega)\n"
    end

    private

    def reject
      throw :unsupported,nil
    end

    def one(node)
      reject unless Prism::StatementsNode === node && node.body.length == 1
      node.body.fetch(0)
    end

    def variable(node,kind)
      reject unless Prism::LocalVariableReadNode === node && node.depth.zero?
      type,id = @inputs.fetch(node.name.to_s) { reject }
      reject unless kind == type
      id
    end

    def int(node)
      return int(one(node.body)) if Prism::ParenthesesNode === node
      if Prism::CallNode === node
        if %i[succ next pred].include?(node.name) && !node.safe_navigation? && !node.arguments && !node.block
          return "(#{int(node.receiver)} #{node.name == :pred ? '-' : '+'} (1 : Int))"
        end
        if %i[+@ -@].include?(node.name) && !node.safe_navigation? && !node.arguments && !node.block
          term = int(node.receiver)
          return node.name == :-@ ? "(-#{term})" : term
        end
        if node.name == :~ && !node.safe_navigation? && !node.arguments && !node.block
          return "(-#{int(node.receiver)} - (1 : Int))"
        end
        if %i[abs magnitude].include?(node.name) && !node.safe_navigation? && !node.arguments && !node.block
          return "(Int.ofNat (Int.natAbs #{int(node.receiver)}))"
        end
        reject unless [:+,:-,:*,:/,:%].include?(node.name) && node.arguments&.arguments&.one?
        reject if node.safe_navigation? || node.block
        if [:/,:%].include?(node.name)
          rhs = node.arguments.arguments.first
          reject unless Prism::IntegerNode === rhs && !rhs.value.zero? && rhs.value.bit_length <= 1024
          x = int(node.receiver)
          x = "(-#{x})" if rhs.value.negative?
          term = "(#{x} #{node.name} (#{rhs.value.abs} : Int))"
          return node.name == :% && rhs.value.negative? ? "(-#{term})" : term
        end
        return "(#{int(node.receiver)} #{node.name} #{int(node.arguments.arguments.first)})"
      end
      Prism::IntegerNode === node ? "(#{node.value} : Int)" : variable(node,:int)
    end

    def bound(node)
      node ? "(some #{int(node)})" : "none"
    end

    def match_test(node,x)
      return "(.eq #{x} #{int(node)})" if Prism::IntegerNode === node
      reject unless Prism::RangeNode === node
      "(.range #{x} #{bound(node.left)} #{bound(node.right)} #{node.exclude_end?})"
    end

    def test(node)
      case node
      when Prism::ParenthesesNode then test(one(node.body))
      when Prism::LocalVariableReadNode then "(.truth #{variable(node,:bool)})"
      when Prism::AndNode then "(.both #{test(node.left)} #{test(node.right)})"
      when Prism::OrNode then "(.either #{test(node.left)} #{test(node.right)})"
      when Prism::CallNode
        return "(.neg #{test(node.receiver)})" if node.name == :!
        arg = node.arguments.arguments.fetch(0)
        recv = node.receiver
        if %i[cover? include? member?].include?(node.name)
          recv = one(recv.body) if Prism::ParenthesesNode === recv
          return match_test(recv,int(arg))
        end
        "(.#{OPS.fetch(node.name)} #{int(recv)} #{int(arg)})"
      else reject
      end
    end

    def branch(cond,yes,no)
      reject if cond.bytesize + yes.bytesize + no.bytesize > 262144
      "(.branch #{cond} #{yes} #{no})"
    end

    def append(left,right)
      reject if left.bytesize + right.bytesize > 262144
      "(.append #{left} #{right})"
    end

    def text(node)
      case node
      when Prism::LocalVariableReadNode then @bindings.fetch(node.name)
      when Prism::StringNode then "(.bytes [#{node.unescaped.unpack('C*').join(',')}])"
      when Prism::IntegerNode then "(.decimal (#{node.value} : Int))"
      when Prism::ParenthesesNode, Prism::EmbeddedStatementsNode
        text(one(Prism::ParenthesesNode === node ? node.body : node.statements))
      when Prism::InterpolatedStringNode
        node.parts.reduce("(.bytes [])") { |acc,item| append(acc,text(item)) }
      when Prism::CallNode
        reject unless node.name == :+
        append(text(node.receiver),text(node.arguments.arguments.fetch(0)))
      when Prism::IfNode, Prism::UnlessNode
        yes = text(one(node.statements))
        alt = Prism::IfNode === node ? node.subsequent : node.else_clause
        no = text(Prism::ElseNode === alt ? one(alt.statements) : alt)
        cond = test(node.predicate)
        Prism::IfNode === node ? branch(cond,yes,no) : branch(cond,no,yes)
      when Prism::CaseNode
        rest = text(one(node.else_clause.statements))
        node.conditions.reverse_each do |arm|
          tests = arm.conditions.map { |item| node.predicate ? match_test(item,int(node.predicate)) : test(item) }
          cond = tests.reduce { |a,b| "(.either #{a} #{b})" }
          rest = branch(cond,text(one(arm.statements)),rest)
        end
        rest
      else reject
      end
    end
  end
end
