# frozen_string_literal: true
require_relative "gen_bytecode"
require_relative "gen_joint"
require_relative "gen_range"

module RailsFormal
  module GenBranch
    module_function
    SOURCE = {:< => "lt", :<= => "le", :> => "gt", :>= => "ge", :== => "eq", :!= => "ne"}.freeze
    YARV = {opt_lt: :<, opt_le: :<=, opt_gt: :>, opt_ge: :>=, opt_eq: :==, opt_neq: :!=}.freeze

    def logical_not?(ins)
      ins == [:opt_not,{mid: :!,flag: 16,orig_argc: 0}]
    end

    def comparison_method(ins)
      return unless Array === ins && (name = YARV[ins.first])
      if name == :!=
        return unless ins.drop(1) == [:==,:!=].map { |mid| {mid: mid,flag: 16,orig_argc: 1} }
      else
        return unless ins.size == 2 && Hash === ins[1] && ins[1][:mid] == name && ins[1][:orig_argc] == 1
      end
      name
    end

    def source(node, name, &arithmetic)
      if Prism::ParenthesesNode === node && Prism::StatementsNode === node.body && node.body.body.one?
        return source(node.body.body.first,name,&arithmetic)
      end
      if Prism::CallNode === node && node.name == :! && !node.arguments && !node.block && !node.safe_navigation?
        operand = node.receiver
        loop do
          if Prism::ParenthesesNode === operand && operand.body&.body&.one?
            operand = operand.body.body.first
          elsif Prism::CallNode === operand && operand.name == :! && !operand.arguments && !operand.block && !operand.safe_navigation?
            operand = operand.receiver
          else
            break
          end
        end
        if Prism::AndNode === operand || Prism::OrNode === operand
          return condition(node,name,["boolean",true],["boolean",false],&arithmetic)
        end
        inner = source(node.receiver,name,&arithmetic)
        return inner && ["not",inner]
      end
      return ["boolean",true] if Prism::TrueNode === node
      return ["boolean",false] if Prism::FalseNode === node
      return ["symbol", node.unescaped.bytes] if Prism::SymbolNode === node && node.unescaped.ascii_only?
      return case_source(node,name,&arithmetic) if Prism::CaseNode === node
      inverted = Prism::UnlessNode === node
      unless Prism::IfNode === node || inverted
        expr = arithmetic.call(node, name)
        return ["value",expr] if expr
        return condition(node,name,["boolean",true],["boolean",false],&arithmetic)
      end
      return unless node.statements&.body&.one?
      yes = source(node.statements.body.first,name,&arithmetic)
      alt = inverted ? node.else_clause : node.subsequent
      if Prism::ElseNode === alt
        return unless alt.statements&.body&.one?
        alt = alt.statements.body.first
      end
      no = source(alt,name,&arithmetic)
      yes, no = no, yes if inverted
      condition(node.predicate, name, yes, no, &arithmetic)
    end

    def case_source(node, name, &arithmetic)
      subject = arithmetic.call(node.predicate,name)
      return unless subject && node.else_clause&.statements&.body&.one?
      tail = source(node.else_clause.statements.body.first,name,&arithmetic)
      seen = {}
      node.conditions.reverse_each do |clause|
        return unless tail && clause.statements&.body&.one?
        value = source(clause.statements.body.first,name,&arithmetic)
        return unless value
        clause.conditions.reverse_each do |item|
          if Prism::RangeNode === item
            lo = arithmetic.call(item.left,name) if item.left
            hi = arithmetic.call(item.right,name) if item.right
            return unless (lo || !item.left) && (hi || !item.right) && (lo || hi)
            tail = ["interval",lo,hi,item.exclude_end?,subject,value,tail]
            next
          end
          return unless Prism::IntegerNode === item && !seen[item.value]
          seen[item.value] = true
          tail = ["ite","eq",subject,["lit",item.value],value,tail]
        end
      end
      tail
    end

    # Validate both the integer dispatch table and the ordered === fallback.
    def case_code(body, at, budget)
      return unless at >= 2 && body[at-1] == [:dup]
      subject = normalize(body.take(at-1))
      _, keys, fallback = body[at]
      return unless Array === keys && keys.size.even? && !keys.empty?
      pairs = keys.each_slice(2).to_a
      return unless pairs.map(&:first).uniq.length == pairs.size
      start = at + 1 + pairs.size*4
      return unless body[start] == fallback
      pairs.each_with_index do |(key,label),i|
        lit,copy,call,jump = body[at+1+i*4,4]
        return unless Integer === key && normalize([lit]) == [key] && copy == [:topn,1] &&
                      Array === call && call.first == :opt_send_without_block &&
                      call[1][:mid] == :=== && call[1][:orig_argc] == 1 && jump == [:branchif,label]
      end
      blocks = {}
      ([fallback]+pairs.map(&:last)).uniq.each do |label|
        pos = body.index(label)
        return unless Symbol === label && pos && pos >= start && body.count(label) == 1 && body[pos+1] == [:pop]
        last = (pos+2...body.size).find { |j| body[j] == [:leave] }
        return unless last
        blocks[label] = decode(body[(pos+2)..last],budget)
        return unless blocks[label]
      end
      pairs.reverse_each.reduce(blocks.fetch(fallback)) do |tail,(key,label)|
        ["branch",subject+[key],"eq",blocks.fetch(label),tail]
      end
    end

    def condition(test, name, yes, no, &arithmetic)
      return unless yes && no
      if Prism::AndNode === test || Prism::OrNode === test
        tail = condition(test.right, name, yes, no, &arithmetic)
        return unless tail
        return condition(test.left,name,tail,no,&arithmetic) if Prism::AndNode === test
        return condition(test.left,name,yes,tail,&arithmetic)
      end
      if Prism::ParenthesesNode === test && Prism::StatementsNode === test.body && test.body.body.one?
        return condition(test.body.body.first,name,yes,no,&arithmetic)
      end
      return unless Prism::CallNode === test && !test.block && !test.safe_navigation?
      if test.name == :! && !test.arguments
        return condition(test.receiver,name,no,yes,&arithmetic)
      end
      if test.name == :include? && Prism::ArrayNode === test.receiver && test.arguments&.arguments&.one?
        return if yes.first == "ite" # avoid duplicating a nested decision tree
        items = test.receiver.elements
        return unless items.size.between?(1,64) && items.all?(Prism::IntegerNode)
        needle = arithmetic.call(test.arguments.arguments.first,name)
        return unless needle
        return items.reverse_each.reduce(no) { |tail,item| ["ite","eq",needle,["lit",item.value],yes,tail] }
      end
      return GenRange.source(test,name,yes,no,&arithmetic) if GenRange::METHODS.include?(test.name)
      a = arithmetic.call(test.receiver,name)
      return unless a
      args = test.arguments&.arguments || []
      if %i[odd? even?].include?(test.name) && args.empty?
        ["ite","eq",["rem",a,["lit",2]],["lit",test.name == :odd? ? 1 : 0],yes,no]
      elsif SOURCE.key?(test.name) && args.one? && (b = arithmetic.call(args.first,name))
        ["ite",SOURCE.fetch(test.name),a,b,yes,no]
      end
    end

    def bytecode(seq)
      return unless seq[12].empty?
      body = seq[13].reject { |v| Integer === v || (Symbol === v && v.to_s.start_with?("RUBY_EVENT_")) }
      arity = seq[10].size
      body = body.map do |inst|
        next inst unless Array === inst && inst.first == :getlocal_WC_0
        index = arity + 2 - inst.fetch(1)
        return unless index.between?(0,arity-1)
        index.zero? ? [:getlocal_WC_0,3] : [:bound,index]
      end
      decode(expand_integer_ops(body))
    rescue ArgumentError, KeyError
      nil
    end

    # Macro expansion on the original instruction stream. A shift count
    # must be an adjacent literal, never a value from an incoming branch.
    def expand_integer_ops(code,events:nil)
      code.each_with_index.each_with_object([]) do |(ins,i),out|
        op,info = ins if Array === ins
        raise ArgumentError if op == :minimum || op == :maximum
        if op == :opt_newarray_send
          count,mode = ins.drop(1)
          raise ArgumentError unless ins.size == 3 && Integer === count && count.between?(1,64) &&
            Integer === mode && [1,2].include?(mode)
          events << [out.size,count-1,[:extrema,count,mode]] if events
          (count-1).times { out << [mode == 1 ? :maximum : :minimum] }
        elsif op == :opt_succ || (op == :opt_send_without_block && Hash === info && info[:mid] == :next)
          mid = op == :opt_succ ? :succ : :next
          raise ArgumentError unless ins == [op,{mid:mid,flag:16,orig_argc:0}]
          events << [out.size,2,[mid]] if events
          out << [:putobject_INT2FIX_1_] << [:opt_plus,{mid: :+,flag:16,orig_argc:1}]
        elsif op == :opt_ltlt || (op == :opt_send_without_block && Hash === info && info[:mid] == :>>)
          mid = op == :opt_ltlt ? :<< : :>>
          raise ArgumentError unless ins == [op,{mid:mid,flag:16,orig_argc:1}] && i.positive?
          literal = code[i-1]
          count = case literal
                  when [:putobject_INT2FIX_0_] then 0
                  when [:putobject_INT2FIX_1_] then 1
                  else
                    raise ArgumentError unless Array === literal && literal.size == 2 &&
                      literal.first == :putobject && Integer === literal.last
                    literal.last
                  end
          raise ArgumentError unless count.abs <= 4096
          out.pop
          events << [out.size,2,[:shift,mid == :>>,count]] if events
          out << [:putobject,1 << count.abs]
          divide = (mid == :>>) != count.negative?
          out << [divide ? :opt_div : :opt_mult,{mid:divide ? :/ : :*,flag:16,orig_argc:1}]
        else
          out << ins
        end
      end
    end

    def normalize(ops)
      ops.map do |inst|
        raise ArgumentError unless Array === inst
        op, data = inst
        case op
        when :opt_send_without_block
          raise ArgumentError unless data[:orig_argc] == 0
          {:-@ => "negate", :abs => "magnitude"}.fetch(data[:mid])
        when :minimum,:maximum
          raise ArgumentError unless inst.size == 1
          op.to_s
        when :opt_div
          raise ArgumentError unless data[:orig_argc] == 1 && data[:mid] == :/
          "divide"
        when :opt_mod
          raise ArgumentError unless data[:orig_argc] == 1 && data[:mid] == :%
          "modulo"
        when :bound then ["bound", Integer(data)]
        when :getlocal_WC_0
          raise ArgumentError unless inst == [:getlocal_WC_0,3]
          "arg"
        when :putobject_INT2FIX_0_, :putobject_INT2FIX_1_, :putobject
          raise ArgumentError if op == :putobject && !data.is_a?(Integer)
          GenBytecode.normalize([inst]).first
        else
          spec = GenBytecode::OPS.fetch(op)
          raise ArgumentError unless data[:mid] == spec.last && data[:orig_argc] == 1
          GenBytecode.normalize([inst]).first
        end
      end
    end

    # A taken short-circuit edge keeps its Boolean on the stack. A surrounding
    # expression may test that same value again before reaching leave.
    def retained_boolean(body,dest,value,budget)
      loop do
        if logical_not?(body[dest+1])
          dest += 1
          value = !value
          next
        end
        return ["bool",value] if body[dest+1] == [:leave]
        return unless body[dest+1] == [:dup] && body[dest+3] == [:pop]
        branch = body[dest+2]
        return unless Array === branch && %i[branchif branchunless].include?(branch.first)
        return decode(body.drop(dest+4),budget,boolean_path:true) unless (branch.first == :branchif) == value
        label = branch[1]
        target = body.index(label)
        return unless Symbol === label && target && target > dest+3 && body.count(label) == 1
        dest = target
      end
    end

    # Follow forward control flow. Both short-circuit branches can target the
    # same return block. Bound the expanded tree, including shared tails.
    def decode(body, budget = [256], boolean_path:false)
      return if (budget[0] -= 1).negative?
      index = body.index { |v| Array === v && %i[branchunless branchif leave opt_case_dispatch].include?(v.first) }
      return unless index
      return case_code(body,index,budget) if body[index].first == :opt_case_dispatch
      return GenRange.case_code(body,budget) if index >= 2 && body[index-2] == [:topn,1]
      if body[index] == [:leave]
        ops = body.take(index).grep(Array)
        if boolean_path && ops.last&.first == :opt_not
          positive = true
          while logical_not?(ops.last)
            ops.pop
            positive = !positive
          end
          return unless comparison_method(ops.last)
          return comparison_code(ops.pop,ops,["bool",positive],["bool",!positive])
        end
        if ops.last&.first == :opt_not
          return unless logical_not?(ops.pop) && !ops.empty?
          inner = decode(ops + [[:leave]],budget)
          return inner && ["not",inner]
        end
        return ["bool",true] if ops == [[:putobject,true]]
        return ["bool",false] if ops == [[:putobject,false]]
        if ops.one? && ops.first.first == :putobject && Symbol === ops.first.last && ops.first.last.to_s.ascii_only?
          return ["symbol",ops.first.last.to_s.bytes]
        end
        if !ops.empty? && (ops.last.first == :opt_duparray_send || YARV.key?(ops.last.first) || (ops.last.first == :opt_send_without_block && Hash === ops.last[1] && (%i[odd? even?] + GenRange::METHODS).include?(ops.last[1][:mid])))
          return comparison_code(ops.last,ops.take(ops.size-1),["bool",true],["bool",false])
        end
        return ["ret",normalize(ops)]
      end
      return if index < 2
      cmp = body[index-1]
      return unless Array === cmp
      label = body[index][1]
      dest = body.index(label)
      return unless Symbol === label && dest && dest > index && body.count(label) == 1
      if cmp == [:dup]
        return unless index >= 3 && body[index+1] == [:pop] && dest > index+2
        operands = body.take(index-1).grep(Array)
        invert = false
        while logical_not?(operands.last)
          operands.pop
          invert = !invert
        end
        comparison = operands.pop
        return unless Array === comparison && YARV.key?(comparison.first)
        rhs = decode(body.drop(index+2),budget,boolean_path:true)
        return unless rhs
        taken = body[index].first == :branchif
        result = retained_boolean(body,dest,taken,budget)
        return unless result
        yes,no = taken ? [result,rhs] : [rhs,result]
        yes,no = no,yes if invert
        return comparison_code(comparison,operands,yes,no)
      end
      code = body.take(index-1).grep(Array)
      yes = decode(body.drop(index+1), budget)
      no = decode(body.drop(dest+1), budget)
      yes, no = no, yes if body[index][0] == :branchif
      return unless yes && no
      while cmp.first == :opt_not
        return unless logical_not?(cmp) && !code.empty?
        cmp = code.pop
        yes,no = no,yes
      end
      comparison_code(cmp,code,yes,no)
    end

    def comparison_code(cmp,code,yes,no)
      if cmp.first == :opt_duparray_send
        return if yes.first == "branch"
        items = cmp[1]
        return unless cmp.size == 4 && cmp[2] == :include? && cmp[3].eql?(1) &&
          Array === items && items.size.between?(1,64) && items.all?(Integer)
        stack = normalize(code)
        return if stack.empty?
        return items.reverse_each.reduce(no) { |tail,item| ["branch",stack+[item],"eq",yes,tail] }
      end
      if cmp.first == :opt_send_without_block
        return unless Hash === cmp[1]
        op = cmp[1][:mid]
        return GenRange.decode(cmp,code,yes,no) if GenRange::METHODS.include?(op)
        stack = normalize(code)
        if [:odd?, :even?].include?(op) && cmp[1][:orig_argc] == 0
          ["branch",stack + [2,"modulo",op == :odd? ? 1 : 0],"eq",yes,no]
        end
      elsif comparison_method(cmp)
        ["branch",normalize(code),SOURCE.fetch(YARV.fetch(cmp.first)),yes,no]
      end
    end

    def comparison(name)
      raise ArgumentError, "unknown comparison" unless SOURCE.value?(name)
      ".#{name}"
    end

    def render_source(tree)
      return GenRange.render(tree,false) if tree.first == "interval"
      kind,op,a,b,yes,no = tree
      return "(.logicalNot #{render_source(op)})" if kind == "not"
      return "(.symbol #{op.map { |v| Integer(v) }})" if kind == "symbol"
      return "(.boolean #{op == true})" if kind == "boolean"
      return "(.value #{GenJoint.expression(op)})" if kind == "value"
      "(.ite #{comparison(op)} #{GenJoint.expression(a)} #{GenJoint.expression(b)} " \
        "#{render_source(yes)} #{render_source(no)})"
    end

    def render_code(tree)
      return GenRange.render(tree,true) if tree.first == "interval"
      kind,ops,cmp,yes,no = tree
      return "(.optNot #{render_code(ops)})" if kind == "not"
      return "(.retSymbol #{ops.map { |v| Integer(v) }})" if kind == "symbol"
      return "(.retBool #{ops == true})" if kind == "bool"
      return "(.ret #{GenJoint.instructions(ops)})" if kind == "ret"
      "(.branchUnless #{GenJoint.instructions(ops)} #{comparison(cmp)} #{render_code(yes)} #{render_code(no)})"
    end
  end
end
