# frozen_string_literal: true
require_relative "gen_thread_handlers"
module RailsFormal
  # Candidate only: constant resolution, scheduling granularity and Ruby method
  # dispatch are not established by a syntax tree.
  class GenThreadSource
    include GenThreadHandlers
    def initialize
      @conditional_totals = []
      @groups = {}
      @memory, @locks, @handles, @delta = {}, [], {}, Hash.new(0)
    end

    def call?(node,name)
      Prism::CallNode === node && node.name == name && !node.safe_navigation? && !node.arguments
    end

    def constructor?(node,klass)
      call?(node,:new) && Prism::ConstantReadNode === node.receiver && node.receiver.name == klass
    end

    def local(node,depth)
      throw :unsupported unless Prism::LocalVariableReadNode === node && node.depth == depth
      node.name.to_s
    end

    def free_slot(saved)
      used = saved.values.map(&:last)
      (0..255).find { |slot| !used.include?(slot) } || throw(:unsupported)
    end

    def in_slot(steps,slot)
      steps.each { |cmd| cmd << slot } unless slot.zero?
      steps
    end

    def handle_slot(node,depth,saved)
      id = [node.name.to_s,depth-node.depth]
      previous = saved[id]
      throw :unsupported unless id.last.positive? && (!previous || previous.first == :poll)
      slot = previous ? previous.last : free_slot(saved)
      saved[id] = [:poll,slot]
      slot
    end

    # A saved read belongs to the lexical block declaring the temporary.
    def assignment(node,depth,saved)
      throw :unsupported if @map_name && node.name == @map_name && node.depth == depth - 1
      key = node.name.to_s
      rhs = node.value
      if Prism::LocalVariableReadNode === rhs
        if rhs.depth == depth && (target = @handles.keys.index(rhs.name.to_s))
          return [["save_handle",target,handle_slot(node,depth,saved)]]
        end
        kind,source_slot = saved[[rhs.name.to_s,depth-rhs.depth]]
        if kind == :poll
          return [["copy_handle",source_slot,handle_slot(node,depth,saved)]]
        end
      end
      if Prism::CallNode === rhs && rhs.name == :join
        blocking = call?(rhs,:join) || (rhs.arguments && Prism::NilNode === argument(rhs,:join))
        throw :unsupported if rhs.block || rhs.safe_navigation?
        target = blocking ? @handles.keys.index(local(rhs.receiver,depth)) : timed_target(rhs,depth)
        throw :unsupported unless target
        slot = handle_slot(node,depth,saved)
        code = [["save_poll",target,slot]]
        code.unshift(["join",target]) if blocking
        return code
      end
      if node.depth.zero?
        source = local(rhs,depth)
        throw :unsupported unless @memory.key?(source) && !saved.key?([key,depth])
        slot = free_slot(saved)
        saved[[key,depth]] = [source,slot]
        return in_slot([["read",source]],slot)
      end
      throw :unsupported unless node.depth == depth && @memory.key?(key)
      steps = []
      if Prism::CallNode === rhs && [:+,:-].include?(rhs.name)
        literal = argument(rhs,rhs.name)
        throw :unsupported unless Prism::IntegerNode === literal
        amount = rhs.name == :+ ? literal.value : -literal.value
        steps << ["inc",amount]
        @delta[key] += amount
        rhs = rhs.receiver
      end
      throw :unsupported unless Prism::LocalVariableReadNode === rhs
      if rhs.depth == depth
        throw :unsupported unless local(rhs,depth) == key
        slot = free_slot(saved)
        steps.unshift(["read",key])
      else
        source,slot = saved.delete([rhs.name.to_s,depth-rhs.depth])
        throw :unsupported unless source == key
      end
      in_slot(steps << ["write",key],slot)
    end

    def worker(block,depth,saved={})
      throw :unsupported unless Prism::BlockNode === block && !block.parameters &&
        depth <= 32
      steps = if Prism::BeginNode === block.body
                protected_steps(block.body,depth,saved,0)
              else
                statements(block.body,depth,saved,0)
              end
      saved.delete_if { |(_,owner),(kind,_)| owner == depth && kind == :poll }
      throw :unsupported if saved.keys.any? { |_,owner| owner == depth } || steps.empty?
      steps
    end

    def timed_target(call,depth)
      timeout = argument(call,:join)
      target = @handles.keys.index(local(call.receiver,depth))
      throw :unsupported unless target && finite_timeout?(timeout)
      target
    end

    def indexed_branch(node, depth, saved, nesting)
      predicate = node.predicate
      if Prism::CallNode === predicate &&
          %i[== != < <= > >=].include?(predicate.name) &&
          Prism::LocalVariableReadNode === predicate.receiver &&
          predicate.receiver.depth == depth &&
          @memory.key?(predicate.receiver.name.to_s) &&
          (rhs = argument(predicate, predicate.name)) &&
          Prism::IntegerNode === rhs
        return conditional_arms(
          node, depth, saved, nesting,
          ["branch_memory", predicate.receiver.name.to_s, predicate.name.to_s, rhs.value]
        )
      end
      unless @map_name && Prism::CallNode === predicate &&
          %i[== != < <= > >= even? odd? zero?].include?(predicate.name)
        return join_branch(node, depth, saved, nesting)
      end

      throw :unsupported if predicate.block || predicate.safe_navigation?

      unary = %i[even? odd? zero?].include?(predicate.name)
      arguments = predicate.arguments&.arguments || []
      throw :unsupported unless unary ? arguments.empty? : arguments.length == 1

      value = update_amount(predicate.receiver, depth)
      unless unary
        other = update_amount(arguments.first, depth)
        value = value.public_send(predicate.name, other)
      else
        value = value.public_send(predicate.name)
      end

      alt = Prism::IfNode === node ? node.subsequent : node.else_clause
      throw :unsupported if alt && !(Prism::ElseNode === alt)

      chosen = value ? node.statements : alt&.statements
      chosen = alt&.statements if Prism::UnlessNode === node && value
      chosen = node.statements if Prism::UnlessNode === node && !value
      chosen ? statements(chosen, depth, saved, nesting + 1) : []
    end

    def join_branch(node,depth,saved,nesting)
      call = node.predicate
      if Prism::LocalVariableReadNode === call
        kind,slot = saved[[call.name.to_s,depth-call.depth]]
        throw :unsupported unless kind == :poll
        branch = ["branch_saved",slot]
      else
        branch = ["join_branch",timed_target(call,depth)]
      end
      conditional_arms(node, depth, saved, nesting, branch)
    end

    def conditional_arms(node, depth, saved, nesting, branch)
      alt = Prism::IfNode === node ? node.subsequent : node.else_clause
      throw :unsupported if alt && !(Prism::ElseNode === alt)
      arms = [node.statements,alt&.statements]
      arms.reverse! if Prism::UnlessNode === node
      before = @delta
      results = arms.map do |arm|
        @delta = before.dup
        locals = saved.dup
        code = arm ? statements(arm,depth,locals,nesting+1) : []
        [code,locals,@delta]
      end
      (yes,left,a),(no,right,b) = results
      throw :unsupported unless left == right
      saved.replace(left)
      @conditional_totals |= @memory.keys.select { |key| a[key] != b[key] }
      [[*branch,yes.length+1],*yes,["skip",no.length],*no]
    end

    def finite_timeout?(timeout)
      (Prism::IntegerNode === timeout || Prism::FloatNode === timeout) &&
        timeout.value.abs <= 2_147_483_647
    end

    def update_amount(node, depth, fuel=16)
      throw :unsupported if fuel <= 0

      case node
      when Prism::IntegerNode
        value = node.value
      when Prism::LocalVariableReadNode
        throw :unsupported unless @map_name && node.name == @map_name && node.depth == depth - 1
        @map_used = true
        value = @map_index
      when Prism::ParenthesesNode
        throw :unsupported unless node.body.is_a?(Prism::StatementsNode) && node.body.body.length == 1
        value = update_amount(node.body.body.first, depth, fuel - 1)
      when Prism::CallNode
        throw :unsupported unless [:+, :-, :*].include?(node.name) &&
          node.arguments&.arguments&.length == 1 && node.block.nil? &&
          !node.safe_navigation?
        left = update_amount(node.receiver, depth, fuel - 1)
        right = update_amount(node.arguments.arguments.first, depth, fuel - 1)
        value = case node.name
                when :+ then left + right
                when :- then left - right
                when :* then left * right
                end
      else
        throw :unsupported
      end

      throw :unsupported if value.bit_length > 256
      value
    end

    def shared_update(n, depth, saved)
      key = n.name.to_s
      throw :unsupported unless n.depth == depth && @memory.key?(key) &&
        [:+, :-].include?(n.binary_operator)

      amount = Prism::IntegerNode === n.value ? n.value.value : update_amount(n.value, depth)
      amount = -amount if n.binary_operator == :-
      @delta[key] += amount
      in_slot([["read", key], ["inc", amount], ["write", key]], free_slot(saved))
    end

    def statements(body,depth,saved,nesting)
      throw :unsupported unless Prism::StatementsNode === body && nesting <= 32
      body.body.flat_map do |n|
        if Prism::CallNode === n && %i[raise fail].include?(n.name) && !n.receiver && !n.block
          @raises = true
          [["raise",raised_class(n)]]
        elsif Prism::BeginNode === n
          protected_steps(n,depth,saved,nesting)
        elsif Prism::IfNode === n || Prism::UnlessNode === n
          indexed_branch(n,depth,saved,nesting)
        elsif Prism::LocalVariableWriteNode === n
          assignment(n,depth,saved)
        elsif Prism::LocalVariableOperatorWriteNode === n
          shared_update(n,depth,saved)
        elsif call?(n,:synchronize)
          lock = local(n.receiver,depth)
          throw :unsupported unless @locks.include?(lock)
          inner = synchronized_region(lock) { worker(n.block,depth+1,saved) }
          [["lock",lock],*inner,["unlock",lock]]
        elsif Prism::CallNode === n && n.name == :join && n.arguments
          timeout = argument(n,:join)
          target = @handles.keys.index(local(n.receiver,depth))
          throw :unsupported unless target
          if Prism::NilNode === timeout
            [["join",target]]
          else
            # Time abstraction: only ignored results, no conversion hooks or overflow.
            throw :unsupported unless finite_timeout?(timeout)
            [["join_poll",target]]
          end
        elsif Prism::CallNode === n && %i[join value].include?(n.name) && !n.arguments && !n.block &&
            Prism::LocalVariableReadNode === n.receiver && n.receiver.depth < depth
          kind,slot = saved[[n.receiver.name.to_s,depth-n.receiver.depth]]
          throw :unsupported unless kind == :poll
          code = [["join_saved",slot]]
          code.unshift(["branch_saved",slot,1]) if n.safe_navigation?
          code
        elsif (call?(n,:join) || call?(n,:value)) && !n.block
          target = @handles.keys.index(local(n.receiver,depth))
          throw :unsupported unless target
          [["join",target]]
        elsif call?(n,:pass) && !n.block && Prism::ConstantReadNode === n.receiver && n.receiver.name == :Thread
          # All interleavings are already explored. pass does not force a switch.
          []
        elsif (call?(n,:lock) || call?(n,:unlock)) && !n.block
          lock = local(n.receiver,depth)
          throw :unsupported unless @locks.include?(lock)
          [[n.name.to_s,lock]]
        else
          throw :unsupported
        end
      end
    end

    def argument(node,name)
      throw :unsupported unless Prism::CallNode === node && node.name == name &&
        !node.safe_navigation? && !node.block && node.arguments&.arguments&.one?
      node.arguments.arguments.first
    end

    def mapped_workers(key, node)
      call = node.receiver
      throw :unsupported unless call?(call, :times) &&
        !call.block &&
        Prism::IntegerNode === call.receiver &&
        (1..8).cover?(call.receiver.value) &&
        @handles.size + call.receiver.value <= 8

      block = node.block
      throw :unsupported unless Prism::BlockNode === block &&
        Prism::StatementsNode === block.body &&
        block.body.body.one?

      params = block.parameters
      if params
        throw :unsupported unless Prism::BlockParametersNode === params &&
          params.locals.empty?
        throw :unsupported unless params.parameters && params.parameters.requireds.one? && Prism::RequiredParameterNode === params.parameters.requireds.first &&
          params.parameters.compact_child_nodes == params.parameters.requireds
        @map_name = params.parameters.requireds.first.name.to_sym
      end

      spawn = block.body.body.first
      throw :unsupported unless constructor?(spawn, :Thread)

      @groups[key] = Array.new(call.receiver.value) do |index|
        @map_index = index
        @map_used = false
        name = "#{key}[#{index}]"
        @handles[name] = worker(spawn.block, 2)
        throw :unsupported if @map_name && !@map_used
        name
      end
    ensure
      @map_name = nil
      @map_index = nil
      @map_used = nil
    end

    def joined_array(node)
      receiver = node.receiver
      handles = if Prism::LocalVariableReadNode === receiver
        @groups.fetch(local(receiver, 0)) { throw :unsupported }
      else
        throw :unsupported unless Prism::ArrayNode === receiver && receiver.elements.any?
        receiver.elements.map { |element| local(element, 0) }
      end

      block_argument = node.block
      if Prism::BlockArgumentNode === block_argument
        expression = block_argument.expression
        throw :unsupported unless Prism::SymbolNode === expression &&
          !expression.unescaped.nil? && %i[join value].include?(expression.unescaped.to_sym)
      elsif Prism::BlockNode === block_argument
        parameters = block_argument.parameters
        throw :unsupported unless Prism::BlockParametersNode === parameters &&
          parameters.locals.empty? && parameters.parameters &&
          parameters.parameters.requireds.one? &&
          parameters.parameters.compact_child_nodes == parameters.parameters.requireds
        parameter = parameters.parameters.requireds.first
        throw :unsupported unless Prism::RequiredParameterNode === parameter

        body = block_argument.body
        throw :unsupported unless Prism::StatementsNode === body && body.body.one?
        statement = body.body.first
        throw :unsupported unless %i[join value].any? { |name| call?(statement, name) } &&
          !statement.block && local(statement.receiver, 0) == parameter.name.to_s
      else
        throw :unsupported
      end

      handles
    end

    def extract(body,example: false)
      return unless Prism::StatementsNode === body
      catch(:unsupported) do
        joined = []
        expected = {}
        body.body.each_with_index do |n,i|
          if Prism::LocalVariableWriteNode === n && n.depth.zero? && joined.empty?
            key,v = n.name.to_s,n.value
            return if @memory.key?(key) || @locks.include?(key) || @handles.key?(key) || @groups.key?(key)
            if constructor?(v,:Thread)
              @handles[key] = worker(v.block,1)
            elsif call?(v,:map) then
              mapped_workers(key,v)
            elsif !@handles.empty?
              return
            elsif Prism::IntegerNode === v
              @memory[key] = v.value
            elsif constructor?(v,:Mutex) && !v.block
              @locks << key
            else
              return
            end
          elsif (call?(n,:join) || call?(n,:value)) && !n.block
            joined << local(n.receiver,0)
          elsif call?(n,:each) then
            joined.concat(joined_array(n))
          elsif example && Prism::CallNode === n && i == body.body.size-1
            matcher = argument(n,:to)
            value = argument(matcher,:eq)
            key = local(argument(n.receiver,:expect),0)
            return if matcher.receiver || n.receiver.receiver || !@memory.key?(key) || !(Prism::IntegerNode === value)
            expected[key] = value.value
          elsif i != body.body.size-1 || !@memory.key?(local(n,0))
            return
          end
        end
        return unless @handles.size >= 2 && joined.sort == @handles.keys.sort
        return unless (@conditional_totals - expected.keys).empty?
        if @raises
          return unless GenThreadFault.supported?(@handles.values)
          return {"threads"=>@handles.values,"memory"=>@memory,"final"=>{"memory"=>expected}}
        end
        final = @memory.to_h { |k,v| [k,v+@delta[k]] }
        return {"threads"=>@handles.values,"memory"=>@memory,"final"=>{"memory"=>final.merge(expected)}}
      end
      nil
    end
  end
end
