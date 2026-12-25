# frozen_string_literal: true
module RailsFormal
  module GenText
    module_function
    FIELDS = {length:"length",size:"size",bytesize:"bytes",empty?:"empty"}.freeze
    SENDS = {opt_length: :length,opt_size: :size,opt_empty_p: :empty?,opt_send_without_block: :bytesize}.freeze

    def scope(tree)
      return "utf8_string_value" if tree[1] == "value"
      %w[length size empty].include?(tree[1]) ? "string_or_array_cardinality" : "utf8_string_metrics"
    end

    def literal(str)
      return unless String === str && (str.ascii_only? || (str.encoding == Encoding::UTF_8 && str.valid_encoding?))
      [str.length,str.bytesize]
    end

    def source_literal(node)
      kind = "plain"
      if Prism::CallNode === node
        return if node.block || node.safe_navigation? || node.arguments
        kind = {freeze:"freeze", :-@ =>"dedup"}[node.name]
        node = node.receiver
      end
      return unless kind && Prism::StringNode === node && literal(node.unescaped)
      [kind,node.unescaped]
    end

    def instruction_literal(ins)
      return unless Array === ins && literal(ins[1])
      case ins.first
      when :putobject,:putstring,:putchilledstring
        ["plain",ins[1]] if ins.size == 2
      when :opt_str_freeze,:opt_str_uminus
        freeze = ins.first == :opt_str_freeze
        mid = freeze ? :freeze : :-@
        return unless ins.size == 3 && ins.last == {mid:mid,flag:16,orig_argc:0}
        [freeze ? "freeze" : "dedup",ins[1]]
      end
    end

    def value_test(item,reversed,op)
      return unless item && item.last.bytesize <= 1024 && %i[== !=].include?(op)
      ["value",item.first,item.last.bytes,reversed,op == :!=]
    end

    def pieces(n,slots)
      case n
      when Prism::LocalVariableReadNode
        ["input"] if slots[[n.name,n.depth]] == 0
      when Prism::StringNode
        item = literal(n.unescaped)
        [item] if item
      when Prism::ParenthesesNode, Prism::EmbeddedStatementsNode
        body = Prism::ParenthesesNode === n ? n.body : n.statements
        pieces(body.body.first,slots) if Prism::StatementsNode === body && body.body.one?
      when Prism::InterpolatedStringNode
        n.parts.flat_map { |part| pieces(part,slots) || (return) }
      when Prism::CallNode
        return [literal(item.last)] if (item = source_literal(n))
        return unless n.name == :+ && !n.block && !n.safe_navigation? && n.arguments&.arguments&.one?
        a = pieces(n.receiver,slots)
        b = pieces(n.arguments.arguments.first,slots)
        a + b if a && b
      end
    end

    def source(node,slots)

      return unless Prism::CallNode === node && !node.safe_navigation? && !node.block
      if %i[== !=].include?(node.name) && node.arguments&.arguments&.one?
        left,right = node.receiver,node.arguments.arguments.first
        reversed = Prism::LocalVariableReadNode === right
        input,constant = reversed ? [right,left] : [left,right]
        if Prism::LocalVariableReadNode === input && slots[[input.name,input.depth]] == 0
          test = value_test(source_literal(constant),reversed,node.name)
          return ["text",*test] if test
        end
      end
      empty = node.name == :empty?
      getter = empty ? node : node.receiver
      return unless Prism::CallNode === getter && !getter.arguments && !getter.block && !getter.safe_navigation?
      parts = pieces(getter.receiver,slots)
      return unless parts && parts.include?("input") && parts.size <= 64
      prefix = parts == ["input"] ? ["text"] : ["text","build",parts]
      return prefix + ["empty"] if empty
      return unless FIELDS.key?(getter.name) && getter.name != :empty? &&
        GenBranch::SOURCE.key?(node.name) && node.arguments&.arguments&.one?
      arg = node.arguments.arguments.first
      limit = case arg
              when Prism::IntegerNode then ["lit",arg.value]
              when Prism::LocalVariableReadNode
                i = slots[[arg.name,arg.depth]]
                ["bound",i] if i && i.positive?
              end
      prefix + [FIELDS.fetch(getter.name),GenBranch::SOURCE.fetch(node.name),limit] if limit
    end

    def decode(seq)
      return unless seq[12].empty?
      code = seq[13].reject { |v| Integer === v || (Symbol === v && v.to_s.start_with?("RUBY_EVENT_")) }
      size = seq[10].size
      return unless code.pop == [:leave]
      if code.size == 3 && code.all?(Array) && %i[opt_eq opt_neq].include?(code.last.first)
        reversed = code[1] == [:getlocal_WC_0,size+2]
        input,constant = reversed ? [code[1],code[0]] : code.first(2)
        if input == [:getlocal_WC_0,size+2]
          return if code.last.first == :opt_eq && code.last != [:opt_eq,{mid: :==,flag:16,orig_argc:1}]
          return value_test(instruction_literal(constant),reversed,GenBranch.comparison_method(code.last))
        end
      end
      stack = []
      until code.empty? || (Array === code.first && SENDS.key?(code.first.first))
        ins = code.shift
        return unless Array === ins
        case ins.first
        when :getlocal_WC_0
          return unless ins == [:getlocal_WC_0,size+2]
          stack << ["input"]
        when :putobject,:putstring,:putchilledstring,:opt_str_freeze,:opt_str_uminus
          return unless (item = instruction_literal(ins))
          stack << [literal(item.last)]
        when :dup
          return if stack.empty?
          return unless code.shift == [:objtostring,{mid: :to_s,flag: 20,orig_argc: 0}] &&
            code.shift == [:anytostring]
        when :concatstrings,:opt_plus
          count = ins.first == :opt_plus ? 2 : ins[1]
          return unless Integer === count && count.between?(1,stack.size)
          return unless ins == [:concatstrings,count] || ins == [:opt_plus,{mid: :+,flag: 16,orig_argc: 1}]
          stack << stack.pop(count).flatten(1)
        else
          return
        end
      end
      return unless stack.one? && stack.first.include?("input")
      prefix = stack.first == ["input"] ? [] : ["build",stack.first]
      call = code.shift
      return unless Array === call && call.size == 2
      name = SENDS.fetch(call.first)
      return unless call[1][:mid] == name && call[1][:orig_argc] == 0
      return code.empty? ? prefix + ["empty"] : nil if name == :empty?
      return unless code.size == 2 && code.all?(Array)
      arg,cmp = code
      return unless (op = GenBranch.comparison_method(cmp))
      if arg.first == :getlocal_WC_0
        return unless arg.size == 2 && arg.last.between?(3,size+1)
        limit = ["bound",size+2-arg.last]
      else
        value = GenBranch.normalize([arg]).first
        return unless Integer === value
        limit = ["lit",value]
      end
      prefix + [FIELDS.fetch(name),GenBranch::SOURCE.fetch(op),limit]
    rescue KeyError,ArgumentError
      nil
    end

    def render(parts,code)
      if parts.first == "value"
        _,kind,bytes,rev,neg = parts
        raise ArgumentError unless %w[plain freeze dedup].include?(kind) && [true,false].include?(rev) &&
          [true,false].include?(neg) && bytes.all? { |n| Integer === n && n.between?(0,255) }
        return "(GenText.ValueTest.mk #{bytes} .#{kind} #{rev} #{neg})" unless code
        lit = ".literal .#{kind} #{bytes}"
        return "[#{rev ? "#{lit}, .input" : ".input, #{lit}"}, .compare #{neg}]"
      end
      if parts.first == "build"
        terms = parts[1].map { |p| p == "input" ? "none" : "some (GenText.Metrics.mk #{Integer(p[0])} #{Integer(p[1])})" }
        tail = render(parts.drop(2),code)
        return code ? "(.build [#{terms.join(", ")}] :: #{tail})" : "(.build [#{terms.join(", ")}] (#{tail}))"
      end
      field,cmp,limit = parts
      return code ? "[.readText, .empty]" : ".empty" if field == "empty"
      raise ArgumentError unless FIELDS.value?(field) && GenBranch::SOURCE.value?(cmp)
      n = limit.first == "lit" ? "(#{Integer(limit.last)} : Int)" : "x#{Integer(limit.last)}"
      code ? "[.readText, .#{field}, .push #{n}, .test .#{cmp}]" : ".compare .#{field} .#{cmp} #{n}"
    end
  end
end
