# frozen_string_literal: true

module RailsFormal
  module YarvConstructorFlow
    FLOW = File.read(File.join(__dir__,"yarv_constructor_flow.lean"),encoding:"UTF-8")
    CMP = {opt_lt: :<,opt_le: :<=,opt_gt: :>,opt_ge: :>=,opt_eq: :==,opt_neq: :!=}.freeze
    Route = Struct.new(:trace,:guards,:fields,:divisors,:ops)

    def conditional?(node)
      Prism::IfNode === node || Prism::UnlessNode === node
    end

    def prepare_flow(statements,seq)
      @routes = []
      @guard_offsets = {}
      @selection = source_routes(statements,[],[])
      @field_names = @routes.flat_map { |r| r.fields.keys }.uniq
      @flow = decode_flow(seq)
      @routes.each { |r| r.ops = project(r.trace) }
    end

    def source_routes(statements,trace,guards)
      raise ArgumentError if trace.size > 4 || @routes.size >= 16
      statements.each_with_index do |stmt,i|
        unless conditional?(stmt)
          apply_write(stmt)
          next
        end
        other = Prism::IfNode === stmt ? stmt.subsequent : stmt.else_clause
        yes = stmt.statements&.body || []
        no = Prism::IfNode === other ? [other] : (other&.statements&.body || [])
        yes,no = no,yes if Prism::UnlessNode === stmt
        return guard_paths(stmt.predicate,trace,guards) do |take,path,conditions|
          source_routes((take ? yes : no)+statements.drop(i+1),path,conditions)
        end
      end
      @routes << Route.new(trace,guards,@fields,@divisors.dup)
      @routes.size-1
    end

    def guard_paths(test,trace,guards,depth=0,&continuation)
      raise ArgumentError if trace.size >= 4 || depth > 48
      case test
      when Prism::ParenthesesNode
        raise ArgumentError unless Prism::StatementsNode === test.body && test.body.body.one?
        return guard_paths(test.body.body.first,trace,guards,depth+1,&continuation)
      when Prism::AndNode,Prism::OrNode
        return guard_paths(test.left,trace,guards,depth+1) do |value,path,conditions|
          if value == (Prism::AndNode === test)
            guard_paths(test.right,path,conditions,depth+1,&continuation)
          else
            continuation.call(value,path,conditions)
          end
        end
      end
      raise ArgumentError unless Prism::CallNode === test && !test.block && !test.safe_navigation?
      if test.name == :! && !test.arguments
        return guard_paths(test.receiver,trace,guards,depth+1) { |v,p,g| continuation.call(!v,p,g) }
      end
      raise ArgumentError unless CMP.value?(test.name) && test.arguments&.arguments&.one?
      a,b = field_expression(test.receiver),field_expression(test.arguments.arguments.first)
      kind = CMP.key(test.name).to_s.delete_prefix("opt_")
      term = "(InitCmp.test .#{kind} (FieldExpr.value args #{a.term}) (FieldExpr.value args #{b.term}))"
      offset = @guard_offsets[test.node_id] = test.location.start_offset
      fields,locals,divisors = @fields,@locals,@divisors
      paths = [true,false].map do |take|
        @fields,@locals,@divisors = fields.dup,locals.dup,divisors.dup
        guard = {"left"=>a.description,"op"=>test.name.to_s,"right"=>b.description,"take"=>take,"offset"=>offset}
        continuation.call(take,trace+[take],guards+[guard])
      end
      [term,divisors,*paths]
    end

    def decode_flow(seq)
      labels,ops = {},[]
      seq[13].each do |op|
        labels[op] = ops.size if Symbol === op && op.to_s.start_with?("label_")
        ops << op if Array === op
      end
      ids = seq[4].fetch(:node_ids)
      raise ArgumentError if ops.size > 256 || ids.size != ops.size
      positions,items = {},[]
      pc = 0
      while pc < ops.size
        positions[pc] = items.size
        op,*args = ops.fetch(pc)
        if CMP.key?(op)
          mids = op == :opt_neq ? [:==,:!=] : [CMP.fetch(op)]
          raise ArgumentError unless args == mids.map { |mid| {mid:mid,flag:16,orig_argc:1} }
          offset = @guard_offsets.fetch(ids.fetch(pc))
          cmp = op.to_s.delete_prefix("opt_")
          branch,target,*extra = ops.fetch(pc+1)
          if [:branchif,:branchunless].include?(branch) && !labels.value?(pc+1)
            raise ArgumentError unless extra.empty?
            pc += 1
            items << [:branch,labels.fetch(target),cmp,branch == :branchif,offset]
          else
            items << [:test,nil,cmp,nil,offset]
          end
        elsif [:branchif,:branchunless].include?(op)
          raise ArgumentError unless args.one?
          items << [:take,labels.fetch(args.first),nil,op == :branchif]
        elsif op == :pop || op == :opt_not
          raise ArgumentError unless args == (op == :pop ? [] : [{mid: :!,flag:16,orig_argc:0}])
          items << [op == :pop ? :pop : :neg]
        elsif op == :jump
          raise ArgumentError unless args.one?
          items << [:jump,labels.fetch(args.first)]
        else
          items << init_instruction(ops[pc])
        end
        pc += 1
      end
      items.each_with_index do |item,index|
        next unless Array === item && item[1]
        item[1] = positions.fetch(item[1])
        raise ArgumentError unless item[1] > index
      end
      items
    end

    def project(trace)
      result,stack = [],[]
      pc = used = 0
      loop do
        item = @flow.fetch(pc)
        pc += 1
        if String === item
          if stack.empty?
            result << item
            break if item == ".leave"
          else
            raise ArgumentError unless item == ".dup"
            stack << stack.last
          end
          next
        end
        kind,target,_,polarity = item
        case kind
        when :jump then pc = target
        when :test,:branch
          raise ArgumentError unless stack.empty?
          result << ".dropPair"
          value = trace.fetch(used)
          used += 1
          if kind == :test
            stack << value
          elsif value == polarity
            pc = target
          end
        when :pop,:neg,:take
          raise ArgumentError if stack.empty?
          value = stack.pop
          stack << !value if kind == :neg
          pc = target if kind == :take && value == polarity
        else raise ArgumentError
        end
      end
      raise ArgumentError unless used == trace.size
      result
    end

    def route_term(tree,checked=0)
      if Integer === tree
        path = @routes.fetch(tree)
        code = @init.equal?(path.ops) ? "initCode" : "[#{path.ops.join(',')}]"
        visited = path.guards.map { |g| "(#{g.fetch('offset')},#{g.fetch('take')})" }
        divisors = path.divisors
        result = "some (.ok ([#{visited.join(',')}],#{code}))"
      else
        term,divisors,yes,no = tree
        result = "(if #{term} then #{route_term(yes,divisors.size)} else #{route_term(no,divisors.size)})"
      end
      divisors.drop(checked).reverse_each.reduce(result) do |tail,d|
        "(if FieldExpr.value args #{d.term} = 0 then some (.error \"ZeroDivisionError\") else #{tail})"
      end
    end

    def flow_proof
      code = @flow.map do |item|
        next ".emit (#{item})" if String === item
        kind,target,cmp,polarity,offset = item
        case kind
        when :jump then ".jump #{target}"
        when :branch then ".branch .#{cmp} #{polarity} #{target} #{offset}"
        when :test then ".test .#{cmp} #{offset}"
        when :take then ".take #{polarity} #{target}"
        when :pop,:neg then ".#{kind}"
        end
      end
      FLOW + "\n" + <<~LEAN
        def flowCode : List InitFlow := [#{code.join(',')}]
        def initOutcome (args : Nat → Int) := route #{@captures.size} args flowCode flowCode.length 0 [] [] []
        def visitedInit (args : Nat → Int) := (initOutcome args).bind Except.toOption
        def selectedInit (args : Nat → Int) := (visitedInit args).map (fun p => (p.1.map Prod.snd,p.2))
        theorem constructorRoute (args : Nat → Int) :
            initOutcome args = #{route_term(@selection)} := by rfl
      LEAN
    end

    def flow_predicates
      self.class::METHODS.filter_map do |name,mid|
        next unless @methods.key?(name)
        variants,proof = [],+""
        @routes.each_with_index do |path,i|
          @fields,@init,@divisors = path.fields,path.ops,path.divisors
          info,body = predicate(name,mid,*@methods.fetch(name))
          variants << info.merge("trace"=>path.trace,"guards"=>path.guards)
          proof << "\nnamespace Path#{i}\n#{body}\n#{flow_proof}\nend Path#{i}\n"
        end
        [mid,[{"matcher"=>@name,"paths"=>variants},proof]]
      end.to_h
    end
  end
end
