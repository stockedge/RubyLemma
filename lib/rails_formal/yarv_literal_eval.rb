# frozen_string_literal: true
require_relative "gen_text"

module RailsFormal
  # A literal eval may update existing caller slots. Never run the string.
  module YarvLiteralEval
    module_function

    Site = Struct.new(:bytes,:arity,:flag,:saved,:script,:expression)

    def parent_scripts(scope,parents)
      parents.each_with_object({}) do |name,scripts|
        value = scope.fetch(name)[2]
        scripts[name] = value if String === value
      end
    end

    STRING_PLUS = [:opt_plus,{mid: :+,flag: 16,orig_argc: 1}].freeze
    Script = Struct.new(:text,:ids,:ops,:lean,:tree)

    # Preserve the tree, including right-associated additions. Never invoke
    # an application method while resolving a possible script.
    def script_plan(node,scripts={})
      item = GenText.source_literal(node)
      if Prism::LocalVariableReadNode === node && [0,1].include?(node.depth) && String === scripts[node.name]
        item = [:local,node.name,node.depth,scripts.fetch(node.name)]
      end
      if item
        text = item.last
        return Script.new(text,[node.node_id],[item],text.bytes.inspect,"(.bytes #{text.bytes.inspect})")
      end
      case node
      when Prism::ParenthesesNode
        body = node.body
        script_plan(body.body.first,scripts) if Prism::StatementsNode === body && body.body.one?
      when Prism::CallNode
        return unless node.name == :+ && !node.block && !node.safe_navigation? && node.arguments&.arguments&.one?
        left = script_plan(node.receiver,scripts) or return
        right = script_plan(node.arguments.arguments.first,scripts) or return
        Script.new(left.text + right.text,left.ids + right.ids + [node.node_id],
                   left.ops + right.ops + [STRING_PLUS],"(#{left.lean} ++ #{right.lean})",
                   "(.plus #{left.tree} #{right.tree})")
      end
    end

    def script_assignment(node,scripts={})
      script_plan(node.value,scripts) if Prism::LocalVariableWriteNode === node && node.depth.zero?
    end

    def script_operand(ins,locals,parents,scripts,offset=0)
      return STRING_PLUS if ins.eql?(STRING_PLUS)
      literal = GenText.instruction_literal(ins)
      return literal if literal
      raise ArgumentError unless Array === ins && ins.size == 2 && Integer === ins.last
      case ins.first
      when :getlocal_WC_0 then table,depth,slot = locals,0,ins.last-offset
      when :getlocal_WC_1 then table,depth,slot = parents,1,ins.last
      else raise ArgumentError
      end
      raise ArgumentError unless slot.between?(3,table.size+2)
      name = table.fetch(table.size+2-slot)
      [:local,name,depth,scripts.fetch(name)]
    end

    def script_store(plan,code,pc,slot,locals,parents,scripts)
      raise ArgumentError unless pc
      instructions = code.slice(pc,plan.ops.size)
      actual = instructions.map { |ins| script_operand(ins,locals,parents,scripts) }
      raise ArgumentError unless actual.eql?(plan.ops)
      instructions << [:setlocal_WC_0,slot]
    end

    def binding_flag(node)
      return unless Prism::CallNode === node && node.name == :binding &&
        !node.receiver && !node.block && !node.arguments
      node.opening_loc ? 20 : 28
    end

    def capture?(node)
      Prism::LocalVariableWriteNode === node && node.depth.zero? && binding_flag(node.value)
    end

    def alias_source(node,known,allow_parent:false)
      return unless Prism::LocalVariableWriteNode === node && node.depth.zero?
      value = node.value
      return unless Prism::LocalVariableReadNode === value && known.key?(value.name)
      value.name if value.depth.zero? || (allow_parent && value.depth == 1)
    end

    # Keep arithmetic in the emitted program. Consume only verified Binding
    # instructions, at their original positions between straight-line stores.
    def captures(prefix,locals,raw,aliases:{},names:{},slots:{},stores:[],scripts:{},script_ops:{},parents:[])
      ops = raw.dup
      cursor = 0
      assigned = {}
      prefix.each do |node|
        raise ArgumentError unless Prism::LocalVariableWriteNode === node ||
          Prism::LocalVariableOperatorWriteNode === node
        source = alias_source(node,names,allow_parent:true)
        raise ArgumentError if names.key?(node.name) || scripts.key?(node.name)
        plan = script_assignment(node,scripts)
        unless source || capture?(node) || plan
          stop = (cursor...ops.size).find do |i|
            Array === ops[i] && %i[setlocal_WC_0 setlocal_WC_1].include?(ops[i].first)
          end
          raise ArgumentError unless stop && ops[stop].first == :"setlocal_WC_#{node.depth}"
          cursor = stop + 1
          assigned[node.name] = true
          stores << node
          next
        end
        raise ArgumentError if assigned[node.name]
        index = locals.index(node.name) or raise ArgumentError
        slot = locals.size+2-index
        flag = binding_flag(node.value)
        pos = (cursor...ops.size).find { |i| Array === ops[i] && ops[i] != [:nop] }
        if plan
          expected = script_store(plan,ops,pos,slot,locals,parents,scripts)
        elsif source
          src = names.fetch(source)
          flag = slots.fetch(src)
          depth = src > locals.size+2 ? 1 : 0
          raise ArgumentError unless node.value.depth == depth
          expected = [[:"getlocal_WC_#{depth}",src-depth*locals.size],[:setlocal_WC_0,slot]]
        else
          expected = [[:putself],[:opt_send_without_block,{mid: :binding,flag: flag,orig_argc: 0}],[:setlocal_WC_0,slot]]
        end
        actual = pos && ops.slice!(pos,expected.size)
        raise ArgumentError unless actual.eql?(expected)
        cursor = pos
        if plan
          scripts[node.name] = plan.text
          script_ops[node.name] = actual.take(plan.ops.size).map { |ins| script_operand(ins,locals,parents,scripts) }
          next
        end
        aliases[node.name] = source if source
        names[node.name] = slot
        slots[slot] = flag
      end
      [names,slots,ops]
    end

    def literal(node,sites=nil,scripts={})
      return unless Prism::CallNode === node && node.name == :eval
      args = node.arguments&.arguments
      raise ArgumentError unless !node.receiver && !node.block && args && args.size.between?(1,2)
      arg = args.first
      if Prism::LocalVariableReadNode === arg && [0,1].include?(arg.depth)
        script = arg.name
        text = scripts.fetch(script)
        raise ArgumentError unless String === text
      elsif (plan = script_plan(arg,scripts))
        text = plan.text
      else
        raise ArgumentError
      end
      if args.size == 2
        frame = args.last
        if Prism::LocalVariableReadNode === frame && [0,1].include?(frame.depth)
          saved = frame.name
        else
          flag = binding_flag(frame) or raise ArgumentError
        end
      end
      sites << Site.new(text.bytes,args.size,flag,saved,script,plan) if sites
      text
    end

    def integer_expression?(node,available)
      case node
      when Prism::IntegerNode then true
      when Prism::LocalVariableReadNode then available[node.name] == node.depth
      when Prism::ParenthesesNode
        node.body&.body&.one? && integer_expression?(node.body.body.first,available)
      when Prism::CallNode
        !node.block && !node.safe_navigation? && %i[+ - * / %].include?(node.name) &&
          node.arguments&.arguments&.one? && integer_expression?(node.receiver,available) &&
          integer_expression?(node.arguments.arguments.first,available)
      else false
      end
    end

    Program = Struct.new(:writes,:result)

    def statements(text,parents,private_names=[])
      raise ArgumentError unless text.ascii_only? && !text.include?("\0")
      tree = Prism.parse(text,scopes:[parents,private_names])
      nodes = tree.value.statements.body
      raise ArgumentError unless tree.success? && !nodes.empty?
      nodes
    end

    # Declaration discovery allocates slots only. A declaration in another
    # arm is not evidence that its assignment ran.
    def targets(text,parents)
      statements(text,parents).select do |s|
        Prism::LocalVariableWriteNode === s || Prism::LocalVariableOperatorWriteNode === s
      end
    end

    def parse(text,parents,private_names=[])
      nodes = statements(text,parents,private_names)
      available = parents.to_h { |name| [name,1] }
      private_names.each { |name| available[name] = 0 }
      nodes.each_with_index do |stmt,i|
        if i == nodes.size-1 && integer_expression?(stmt,available)
          return Program.new(nodes.take(i),stmt)
        end
        unless Prism::LocalVariableWriteNode === stmt
          raise ArgumentError unless Prism::LocalVariableOperatorWriteNode === stmt &&
            %i[+ - * / %].include?(stmt.binary_operator) && available.key?(stmt.name)
        end
        raise ArgumentError unless stmt.depth == available.fetch(stmt.name,0) &&
          integer_expression?(stmt.value,available)
        available[stmt.name] = stmt.depth
      end
      Program.new(nodes,nil)
    end

    def arm_literal(node,sites=nil,scripts={})
      literal(Prism::LocalVariableWriteNode === node ? node.value : node,sites,scripts)
    end

    # Compile in isolation and relocate the fragment's own local table
    # to the captured frame. The call leaves its final value on the stack.
    def fragment(text,parents,temps,saved,block_locals=[])
      # A binding captured outside the block cannot see the block's own locals.
      visible = saved && saved > block_locals.size+2 ? [] : block_locals
      shared = saved ? temps.filter_map { |owner,name| name if owner == saved } : []
      private_names = parse(text,parents,visible+shared).writes.select { |s| s.depth.zero? }.map(&:name).uniq
      # Without declarations CRuby parses a read-only local as a method send.
      # Strip only the exact prologue, never the caller's actual values.
      declared = parents + visible + shared
      raise ArgumentError unless declared.all? { |n| /\A[a-z_][a-zA-Z_0-9]*\z/.match?(n.to_s) }
      prelude = declared.map { |n| "#{n}=nil;" }.join
      seq = RubyVM::InstructionSequence.compile("#{prelude}\n#{text}","(eval)","(eval)",1,
        peephole_optimization:false,specialized_instruction:true).to_a
      names = seq.fetch(10)
      ops = seq.fetch(13).grep(Array)
      raise ArgumentError unless names == (declared | private_names) && seq.fetch(12).empty? && ops.pop == [:leave]
      expected = declared.each_index.flat_map { |i| [[:putnil],[:setlocal_WC_0,names.size+2-i]] }
      raise ArgumentError unless ops.shift(expected.size) == expected
      ops.map do |ins|
        op,slot = ins
        next ins unless %i[getlocal_WC_0 setlocal_WC_0].include?(op)
        raise ArgumentError unless ins.size == 2 && slot.between?(3,names.size+2)
        idx = names.size+2-slot
        if idx < parents.size
          [op == :getlocal_WC_0 ? :getlocal_WC_1 : :setlocal_WC_1,parents.size+2-idx]
        elsif idx < parents.size + visible.size
          [op,block_locals.size+temps.size+2-(idx-parents.size)]
        else
          temp = temps.index([saved,names.fetch(idx)]) or raise ArgumentError
          [op,temps.size+2-temp]
        end
      end
    rescue SyntaxError
      raise ArgumentError
    end

    def expand(raw,parents,sites,temps,slots={},block_locals:nil,owners:{},scripts:{})
      inner = block_locals&.size
      script_names = scripts.to_h do |slot,text|
        table = slot > inner+2 ? parents : block_locals
        index = table.size+2-slot+(table.equal?(parents) ? inner : 0)
        [table.fetch(index),text]
      end
      result = []
      raw.each do |ins|
        if Array === ins && ins.first == :opt_send_without_block && Hash === ins[1] && ins[1][:mid] == :eval
          arity = ins[1][:orig_argc]
          raise ArgumentError unless Integer === arity && [1,2].include?(arity) &&
            ins.eql?([:opt_send_without_block,{mid: :eval,flag: 20,orig_argc: arity}])
          flag = saved = nil
          if arity == 2
            call = result.pop
            if Array === call && call.first == :getlocal_WC_0
              saved = call.last - temps.size
              raise ArgumentError if inner && saved > inner+2
              flag = slots.fetch(saved)
            elsif inner && Array === call && call.first == :getlocal_WC_1
              raise ArgumentError unless call.size == 2 && Integer === call.last && call.last.between?(3,parents.size+2)
              saved = inner + call.last
              flag = slots.fetch(saved)
            else
              flag = [20,28].find { |f| call.eql?([:opt_send_without_block,{mid: :binding,flag: f,orig_argc: 0}]) }
              raise ArgumentError unless flag && result.pop == [:putself]
            end
          end
          arg = result.pop
          raise ArgumentError unless Array === arg
          script = sequence = nil
          if arg.first == :getlocal_WC_0
            raise ArgumentError unless arg.size == 2 && Integer === arg.last
            script = arg.last - temps.size
            raise ArgumentError unless inner && script.between?(3,inner+2)
            text = scripts.fetch(script)
          elsif inner && arg.first == :getlocal_WC_1
            raise ArgumentError unless arg.size == 2 && Integer === arg.last && arg.last.between?(3,parents.size+2)
            script = inner + arg.last
            text = scripts.fetch(script)
          else
            # Decode exactly one postfix string expression from the argument stack.
            pending = 1
            parts = []
            sequence = []
            while pending > 0
              if arg.eql?(STRING_PLUS)
                sequence << STRING_PLUS
                pending += 1
              else
                item = script_operand(arg,block_locals || [],parents,script_names,temps.size)
                parts << item.last
                sequence << item
                pending -= 1
              end
              arg = result.pop if pending > 0
            end
            text = parts.reverse.join
          end
          raise ArgumentError unless result.pop == [:putself]
          sites << Site.new(text.bytes,arity,flag,saved,script,sequence&.reverse)
          result.concat(fragment(text,parents,temps,owners.fetch(saved,saved),block_locals || []))
        elsif Array === ins && %i[getlocal_WC_0 setlocal_WC_0].include?(ins.first)
          raise ArgumentError unless ins.size == 2 && Integer === ins.last && ins.last >= 3
          raise ArgumentError if ins.first == :setlocal_WC_0 && slots.key?(ins.last)
          result << [ins.first,ins.last+temps.size]
        else
          result << ins
        end
      end
      result.grep(Array).each do |op|
        case op.first
        when :getlocal_WC_0,:setlocal_WC_0
          raise ArgumentError if slots.key?(op.last - temps.size) || scripts.key?(op.last - temps.size)
        when :getlocal_WC_1,:setlocal_WC_1
          raise ArgumentError if inner && (!op.last.is_a?(Integer) || slots.key?(inner + op.last) || scripts.key?(inner + op.last))
        end
      end
      result
    end
  end
end
