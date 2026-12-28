# frozen_string_literal: true
require_relative "gen_thread_fault"

module RailsFormal
  # Split guarded waits into normal and exceptional continuations.
  # Keep every read, write and lock boundary visible to the scheduler.
  module GenThreadHandlers
    CATCHABLE = GenThreadFault::CLASSES.merge("StandardError"=>StandardError, "Exception"=>Exception).freeze

    def raised_class(node,current=nil)
      args = node.arguments&.arguments || []
      return current || "RuntimeError" if args.empty?
      name = "RuntimeError"
      if Prism::ConstantReadNode === args.first
        name = args.first.name.to_s
        args = args.drop(1)
      end
      throw :unsupported unless GenThreadFault::CLASSES.key?(name) &&
        (args.empty? || (args.one? && Prism::StringNode === args.first))
      name
    end

    # Re-entering a Ruby Mutex raises ThreadError instead of waiting.
    def synchronized_region(key)
      @synchronized ||= []
      throw :unsupported if @synchronized.include?(key)
      @synchronized << key
      begin
        yield
      ensure
        @synchronized.pop
      end
    end

    def guarded_wait(call,depth)
      throw :unsupported if call.block || call.safe_navigation?
      target = @handles.keys.index(local(call.receiver,depth))
      throw :unsupported unless target
      timed = false
      if call.arguments
        timeout = argument(call,:join)
        unless Prism::NilNode === timeout
          throw :unsupported unless finite_timeout?(timeout)
          timed = true
        end
      end
      ["guarded_join",target,timed,{}]
    end

    def rescue_handlers(node)
      handlers = []
      clause = node.rescue_clause
      while clause
        throw :unsupported if clause.reference
        classes = clause.exceptions.map do |type|
          throw :unsupported unless Prism::ConstantReadNode === type
          CATCHABLE.fetch(type.name.to_s) { throw :unsupported }
        end
        handlers << [classes.empty? ? [StandardError] : classes,clause.statements]
        clause = clause.subsequent
      end
      handlers
    end

    def matching_handler(handlers,name)
      handlers.find { |types,_| types.any? { |type| GenThreadFault::CLASSES.fetch(name) <= type } }
    end

    # Operands refer to earlier workers. A saved handle may alias any of them.
    # Guarded waits already encode escaping exceptions as explicit raises.
    def possible_worker_faults
      @handles.values.each_with_object([]) do |ops,known|
        faults = ops.flat_map do |op,key|
          case op
          when "raise" then [key]
          when "join_saved" then known.flatten
          when "join",*GenThreadFault::TIMED then known.fetch(key)
          else []
          end
        end
        known << faults.uniq
      end
    end

    def protected_steps(node,depth,saved,nesting)
      code = []
      lower_begin(node,depth,saved,nesting,nil,code,possible_worker_faults) do |pending|
        emit_fault(code,pending)
      end
      code
    end

    def lower_begin(node,depth,saved,nesting,current,code,faults)
      throw :unsupported if nesting > 32
      handlers = rescue_handlers(node)
      stage = lambda do |body,current,&continuation|
        lower_stage(body,depth,saved,nesting,current,code,faults,&continuation)
      end
      cleanup = lambda do |pending|
        stage.call(node.ensure_clause&.statements,pending || current) do |replacement|
          yield(replacement || pending)
        end
      end
      stage.call(node.statements,current) do |fault|
        if fault
          handler = matching_handler(handlers,fault)
          if handler
            stage.call(handler.last,fault,&cleanup)
          else
            cleanup.call(fault)
          end
        else
          stage.call(node.else_clause&.statements,current,&cleanup)
        end
      end
    end

    # Only a failure in the body selects a rescue. Handler and else failures
    # continue directly to cleanup; a failure there replaces the pending one.
    def lower_stage(body,depth,saved,nesting,current,code,faults)
      throw :unsupported if nesting > 32 || depth > 32
      routes = Hash.new { |h,k| h[k] = [] }
      fault = nil
      reachable = true
      children = Prism::BeginNode === body ? [body] : (body&.body || [])
      children.each do |child|
        if Prism::CallNode === child && %i[join value].include?(child.name)
          wait = guarded_wait(child,depth)
          faults.fetch(wait[1]).each { |name| routes[name] << code.length }
          code << wait
        elsif Prism::BeginNode === child || call?(child,:synchronize)
          # A nested success rejoins this sequence. Exceptional exits jump
          # straight to this stage's handler, after releasing any owned lock.
          reachable = false
          finish = lambda do |pending|
            if pending
              routes[pending] << code.length
              code << ["skip",0]
            else
              reachable = true
            end
          end
          if Prism::BeginNode === child
            lower_begin(child,depth,saved,nesting+1,current,code,faults,&finish)
          else
            key = local(child.receiver,depth)
            block = child.block
            throw :unsupported unless @locks.include?(key) && Prism::BlockNode === block && !block.parameters
            code << ["lock",key]
            synchronized_region(key) do
              lower_stage(block.body,depth+1,saved,nesting+1,current,code,faults) do |pending|
                code << ["unlock",key]
                finish.call(pending)
              end
            end
          end
          break unless reachable
        else
          fault = lower_leaf(child,depth,saved,current,code)
          break if fault
        end
      end
      yield fault if reachable
      return if routes.empty?

      exits = []
      original = @delta
      routes.each do |name,positions|
        # Do not recursively expand alternatives beyond the witness instruction budget.
        throw :unsupported if code.length >= 1024
        exits << code.length
        code << ["skip",0]
        positions.each do |pc|
          offset = code.length-pc-1
          if code[pc].first == "skip"
            code[pc][1] = offset
          else
            code[pc][3][name] = offset
          end
        end
        @delta = original.dup
        yield name
        original = @delta unless reachable
        reachable = true
      end
      @delta = original
      exits.each { |pc| code[pc][1] = code.length-pc-1 }
    end

    def emit_fault(code,pending)
      return unless pending
      @raises = true
      code << ["raise",pending]
    end

    def lower_leaf(node,depth,saved,current,code)
      case node
      when Prism::LocalVariableOperatorWriteNode
        code.concat(shared_update(node,depth,saved))
      when Prism::CallNode
        if %i[raise fail].include?(node.name) && !node.receiver && !node.block
          return raised_class(node,current)
        elsif !(call?(node,:pass) && !node.block && Prism::ConstantReadNode === node.receiver && node.receiver.name == :Thread)
          throw :unsupported
        end
      else
        throw :unsupported
      end
      nil
    end
  end
end
