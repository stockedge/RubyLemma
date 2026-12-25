# frozen_string_literal: true
module RailsFormal
  module GenArray
    module_function
    RANGE = (-2147483648..2147483647)

    def operand(node,slots)
      case node
      when Prism::IntegerNode then ["lit",node.value]
      when Prism::LocalVariableReadNode
        i = slots[[node.name,node.depth]]
        ["bound",i] if i && i.positive?
      end
    end

    def parts(node,slots)
      case node
      when Prism::LocalVariableReadNode
        [["input"]] if slots[[node.name,node.depth]] == 0
      when Prism::ParenthesesNode
        parts(node.body.body.first,slots) if Prism::StatementsNode === node.body && node.body.body.one?
      when Prism::ArrayNode
        node.elements.flat_map do |element|
          if Prism::SplatNode === element
            parts(element.expression,slots) || (return)
          elsif Prism::NilNode === element
            [["nil"]]
          else
            [operand(element,slots) || (return)]
          end
        end
      when Prism::CallNode
        return unless node.name == :+ && !node.block && !node.safe_navigation? && node.arguments&.arguments&.one?
        a = parts(node.receiver,slots)
        b = parts(node.arguments.arguments.first,slots)
        a + b if a && b
      end
    end

    def source(node,slots)

      return unless Prism::CallNode === node && !node.block && !node.safe_navigation?
      read = node.receiver
      return unless Prism::CallNode === read && read.name == :[] && !read.block &&
        !read.safe_navigation? && read.arguments&.arguments&.one?
      items = parts(read.receiver,slots)
      return unless items && items.size <= 64 && items.include?(["input"])
      index = operand(read.arguments.arguments.first,slots)
      return unless index && (index.first == "bound" || RANGE.cover?(index.last))
      return ["array",index,"missing",nil,items] if node.name == :nil? && !node.arguments
      return unless [:==,:!=].include?(node.name) && node.arguments&.arguments&.one?
      rhs = node.arguments.arguments.first
      expected = Prism::NilNode === rhs ? ["nil"] : operand(rhs,slots)
      ["array",index,node.name == :== ? "equal" : "different",expected,items] if expected
    end

    def decode_operand(ins,size)
      if ins.first == :getlocal_WC_0
        return unless ins.size == 2 && ins.last.between?(3,size+1)
        ["bound",size+2-ins.last]
      else
        return unless ins == [:putobject_INT2FIX_0_] || ins == [:putobject_INT2FIX_1_] ||
          (ins.size == 2 && ins.first == :putobject && Integer === ins.last)
        value = GenBranch.normalize([ins]).first
        ["lit",value] if Integer === value
      end
    end

    def send_op?(ins,op,name,arity)
      ins.size == 2 && ins.first == op && ins[1][:mid] == name && ins[1][:orig_argc] == arity
    end

    # Only a fresh container may be the target of a destructive YARV append.
    def build_ops(ops,size)
      stack = []
      ops.each do |ins|
        op,n = ins
        if ins == [:getlocal_WC_0,size+2]
          stack << [:borrowed,[["input"]]]
        elsif op == :duparray
          return unless ins.size == 2 && Array === n && n.size <= 64 && n.all? { |x| x.nil? || Integer === x }
          stack << [:fresh,n.map { |x| x.nil? ? ["nil"] : ["lit",x] }]
        elsif op == :newarray || op == :pushtoarray
          return unless ins.size == 2 && Integer === n && n.between?(0,stack.size)
          values = stack.pop(n)
          return unless values.all? { |tag,_| tag == :scalar }
          base = op == :newarray ? [:fresh,[]] : stack.pop
          return unless base && base.first == :fresh
          stack << [:fresh,base.last + values.map(&:last)]
        elsif ins == [:splatarray,true]
          return unless stack.last && stack.last.first != :scalar
          stack.last[0] = :fresh
        elsif ins == [:concattoarray] || ins == [:opt_plus,{mid: :+,flag: 16,orig_argc: 1}]
          a,b = stack.pop(2)
          return unless a && b && a.first != :scalar && b.first != :scalar
          return if op == :concattoarray && a.first != :fresh
          stack << [:fresh,a.last + b.last]
        else
          value = ins == [:putnil] ? ["nil"] : decode_operand(ins,size)
          return unless value
          stack << [:scalar,value]
        end
      end
      return unless stack.one? && stack.first.first != :scalar
      items = stack.first.last
      items if items.size <= 64 && items.include?(["input"])
    end

    def decode(seq)

      return unless seq[12].empty?
      ops = seq[13].reject { |v| Integer === v || (Symbol === v && v.to_s.start_with?("RUBY_EVENT_")) }
      size = seq[10].size
      return unless ops.pop == [:leave] && ops.all?(Array)
      at = ops.index { |ins| ins.first == :opt_aref }
      return unless at && at >= 2
      items = build_ops(ops.shift(at-1),size)
      return unless items && [3,4].include?(ops.size) && send_op?(ops[1],:opt_aref,:[],1)
      index = decode_operand(ops.first,size)
      return unless index
      return [index,"missing",nil,items] if ops.size == 3 && send_op?(ops.last,:opt_nil_p,:nil?,0)
      return unless ops.size == 4 && [:==,:!=].include?(GenBranch.comparison_method(ops.last))
      expected = ops[2] == [:putnil] ? ["nil"] : decode_operand(ops[2],size)
      [index,ops.last.first == :opt_eq ? "equal" : "different",expected,items] if expected
    rescue KeyError,ArgumentError
      nil
    end

    def scalar(value)
      case value.first
      when "lit" then "(#{Integer(value.last)} : Int)"
      when "bound" then "x#{Integer(value.last)}"
      else raise ArgumentError
      end
    end

    def render(parts,code)
      index,test,rhs,items = parts
      terms = items.map do |item|
        next ".input" if item == ["input"]
        item == ["nil"] ? ".item none" : ".item (some #{scalar(item)})"
      end
      built = "[#{terms.join(", ")}]"
      field = scalar(index)
      if test == "missing"
        tail = code ? ".nilCheck" : ".missing"
      elsif %w[equal different].include?(test)
        op = test == "equal" ? "eq" : "ne"
        if rhs == ["nil"]
          tail = code ? ".putNil, .#{op}" : ".#{test} none"
        else
          tail = code ? ".push #{scalar(rhs)}, .#{op}" : ".#{test} (some #{scalar(rhs)})"
        end
      else
        raise ArgumentError
      end
      code ? "[.build #{built}, .push #{field}, .aref, #{tail}]" : "GenArray.Source.mk #{built} #{field} (#{tail})"
    end
  end
end
