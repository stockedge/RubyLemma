# frozen_string_literal: true

module RailsFormal
  module GenNestedMatcher
    # Expand only pure source operands. Bytecode keeps its original pow operation.
    class PowerExpansion < Prism::MutationCompiler
      def visit_call_node(node)
        call = super
        return call unless call.name == :**
        raise ArgumentError unless call.receiver && !call.safe_navigation? && !call.block &&
          call.arguments&.arguments&.one?
        exponent = call.arguments.arguments.first
        raise ArgumentError unless Prism::IntegerNode === exponent && exponent.value.between?(0,128)
        base = call.receiver
        budget = 1024 / [exponent.value,1].max
        pending = [base]
        until pending.empty?
          budget -= 1
          raise ArgumentError if budget.negative?
          case part = pending.pop
          when Prism::IntegerNode, Prism::LocalVariableReadNode
            next
          when Prism::ParenthesesNode
            raise ArgumentError unless Prism::StatementsNode === part.body && part.body.body.one?
            pending << part.body.body.first
          when Prism::CallNode
            raise ArgumentError unless [:+,:-,:*].include?(part.name) && part.receiver &&
              !part.block && !part.safe_navigation? && part.arguments&.arguments&.one?
            pending.push(part.receiver,part.arguments.arguments.first)
          else
            raise ArgumentError
          end
        end
        return exponent.copy(value:1) if exponent.value.zero?
        args = call.arguments.copy(arguments:[base])
        (exponent.value-1).times.reduce(base) { |lhs,_| call.copy(receiver:lhs,name: :*,arguments:args) }
      end
    end

    class PowerPredicate
      include GenNestedMatcher
      include GenNestedLoop

      def build(node,call,seq,captures)
        args = captures.each_index.map { |i| GenSatisfy::LocalTerm.new([{"op"=>"capture","index"=>i+1},:int]) }
        inner = seq[10].size
        @width = inner + captures.size
        ops = matcher_ops(seq,inner,captures.size)
        writes = call.block.body.body[0...-1]
        dynamic = ops.each_index.any? { |i| computed_power?(ops,i) }
        if dynamic
          rendered = guarded_source(node,call,seq,captures,args)
        else
          expanded = PowerExpansion.new.visit(node)
          predicate = GenAutoMatcher.decode(expanded,node.arguments.arguments.first.unescaped,args,seq[4][:code_location])
          rendered = GenPredicateBridge.render(predicate,:bool,[256],captures.size)
          raise ArgumentError unless rendered
        end
        multi = writes.take_while { |w| Prism::MultiWriteNode === w }
        rest = writes.drop(multi.size)
        raise ArgumentError unless rest.all? { |w| Prism::LocalVariableWriteNode === w || Prism::LocalVariableOperatorWriteNode === w }
        stores = ops.each_index.select { |i| Array === ops[i] && ops[i].first == :setlocal_WC_0 }
        split = multi.empty? ? -1 : stores.fetch(-1-rest.size)
        frame = seq.dup
        frame[13] = ops.shift(split+1)
        assignments = GenNestedAssign.decode(frame,@width)
        updates = power_updates(ops.shift((stores.last || -1)-split))
        raise ArgumentError unless updates.size == rest.size
        ops.each_with_index do |op,i|
          next unless op == POWER_CALL
          next if dynamic && computed_power?(ops,i)
          check_power_literal(ops,i)
        end
        tree = power_leaves(terminal_tree(ops,@width))
        vars = ["x"] + captures.each_index.map { |i| "x#{i+1}" }
        locals = ["some (.atom x)"] + ["none"]*(inner-1) + vars.drop(1).map { |v| "some (.atom #{v})" }
        prefix = "NestedAssign.powerMatch [#{locals.join(', ')}] [#{assignments.join(', ')}] [#{updates.join(', ')}]"
        joins = []
        steps = ["unfold nestedModel"]
        expression = emit_tail(tree,[prefix],joins,steps,{})
        if dynamic
          raise ArgumentError unless tree.is_a?(Hash) && tree[:gate] == @gate && joins.size == @guards.size
          steps = guarded_steps(tree,prefix)
        end
        model = %w[Matcher Power PowerPredicate].map do |name|
          File.read(File.expand_path("../../Rails/GenNested#{name}.lean.inc",__dir__),encoding:"UTF-8")
        end.join("\n")
        GenAudit.base("GenNestedAssign") + model + <<~LEAN

          #{gate_source(joins)}
          def nestedModel (#{vars.join(' ')} : Int) : Option Bool :=
            #{expression}

          set_option maxRecDepth 4096 in
          theorem nestedMatcherTranslation (#{vars.join(' ')} : Int) :
              nestedModel #{vars.join(' ')} = some #{rendered} := by
            #{steps.join("\n  ")}
        LEAN
      end

      private

      def computed_power?(ops,i)
        i.positive? && ops[i] == POWER_CALL && Array === ops[i-1] &&
          %i[getlocal_WC_0 opt_plus opt_minus opt_mult].include?(ops[i-1].first)
      end

      # These values only suggest a simplification. guarded_steps proves the
      # value of the entire exponent under the active short-circuit conditions.
      def fixed_exponent(node)
        case node
        when Prism::ParenthesesNode
          fixed_exponent(node.body.body.first)
        when Prism::IntegerNode
          node.value
        when Prism::LocalVariableReadNode
          @fixed[node.name]
        when Prism::CallNode
          left = fixed_exponent(node.receiver)
          right = fixed_exponent(node.arguments.arguments.first)
          return unless left && right
          case node.name
          when :+ then left + right
          when :- then left - right
          when :* then left * right
          end
        end
      end

      def guarded_source(node,call,seq,captures,args)
        body = call.block.body
        root = body.body.last
        @gate = case root
        when Prism::AndNode then "And"
        when Prism::OrNode then "Or"
        else raise ArgumentError
        end
        @guards = []
        guard = root.left
        while guard.class == root.class
          @guards.unshift(guard.right)
          guard = guard.left
        end
        @guards.unshift(guard)
        raise ArgumentError if @guards.size > 7
        @fixed = {}
        # Specialize only after proving the equality on the active path below.
        if @gate == "And"
          @guards.each do |part|
            next unless Prism::CallNode === part && part.name == :== && part.arguments&.arguments&.one?
            variable,literal = part.receiver,part.arguments.arguments.first
            variable,literal = literal,variable if Prism::IntegerNode === variable
            next unless Prism::LocalVariableReadNode === variable && Prism::IntegerNode === literal &&
              literal.value.between?(0,128)
            @fixed[variable.name] = literal.value
          end
        end
        # Prefix expressions run before the dynamic exponent's guard. Expand
        # only literal powers there, retaining the original bytecode for Lean.
        expansion = PowerExpansion.new
        writes = body.body[0...-1].map { |stmt| expansion.visit(stmt) }
        @guards.map! { |part| path_render(node,call,body,writes+[expansion.visit(part)],args,seq[4][:code_location]) }
        @env = captures.map(&:to_s).zip(args).to_h.merge(seq[10].first.to_s=>:actual)
        @arity = args.size
        unless writes.empty?
          read = Prism.parse("local = 0; local").value.statements.body.last
          initial = @env.dup
          seq[10].each do |name|
            probe = body.copy(body:writes+[read.copy(name:name)])
            term = GenSatisfy.send(:statements_term,probe,initial)
            raise ArgumentError unless term && term.last == :int
            @env[name.to_s] = GenSatisfy::LocalTerm.new(term)
          end
        end
        @exponents = {}
        @budget = 256
        comparison = root.right
        raise ArgumentError unless Prism::CallNode === comparison && comparison.receiver &&
          !comparison.block && !comparison.safe_navigation? && comparison.arguments&.arguments&.one?
        left = guarded_integer(comparison.receiver)
        right = guarded_integer(comparison.arguments.arguments.first)
        op = { :< => "<", :<= => "<=", :> => ">", :>= => ">=", :== => "=" }.fetch(comparison.name)
        raise ArgumentError if @exponents.empty?
        @guards.reverse.reduce("(decide (#{left} #{op} #{right}))") do |tail,condition|
          "(#{condition} #{@gate == 'And' ? '&&' : '||'} #{tail})"
        end
      end

      def guarded_integer(node)
        raise ArgumentError if (@budget -= 1) < 0
        if Prism::ParenthesesNode === node
          raise ArgumentError unless Prism::StatementsNode === node.body && node.body.body.one?
          return guarded_integer(node.body.body.first)
        end
        unless Prism::CallNode === node
          raise ArgumentError unless Prism::IntegerNode === node || Prism::LocalVariableReadNode === node
          term = GenSatisfy.send(:decode_expression,node,@env)
          raise ArgumentError unless term&.last == :int
          return GenPredicateBridge.render(term.first,:int,[256],@arity) || raise(ArgumentError)
        end
        raise ArgumentError unless node.receiver && !node.block && !node.safe_navigation? && node.arguments&.arguments&.one?
        lhs = guarded_integer(node.receiver)
        arg = node.arguments.arguments.first
        rhs = guarded_integer(arg)
        if node.name == :**
          unless Prism::IntegerNode === arg
            fixed = fixed_exponent(arg)
            raise ArgumentError if fixed && !fixed.between?(0,128)
            @exponents[rhs] = fixed
            return "(1 : Int)" if Prism::IntegerNode === node.receiver && node.receiver.value == 1
            if fixed
              raise ArgumentError if lhs.bytesize * fixed > 65_536
              return "(1 : Int)" if fixed.zero?
              return "(" + Array.new(fixed,lhs).join(" * ") + ")"
            end
          else
            raise ArgumentError unless arg.value.between?(0,128)
          end
          return "(#{lhs} ^ #{rhs}.toNat)"
        end
        raise ArgumentError unless [:+,:-,:*].include?(node.name)
        "(#{lhs} #{node.name} #{rhs})"
      end

      def guarded_steps(tree,prefix)
        gate = "nested#{@gate}"
        active = @gate == "And"
        proof = ["unfold nestedModel"]
        hypotheses = []
        @guards.each_with_index do |guard,i|
          raise ArgumentError unless Hash === tree && tree[:gate] == @gate && Array === tree[:left]
          left = emit_tail(tree.fetch(:left),[prefix],[],[],{})
          proof << "have lhs#{i} : #{left} = some #{guard} := by rfl"
          proof << "try rw [lhs#{i}]"
          proof << "by_cases h#{i} : #{guard} = #{active}"
          proof << "case neg =>"
          proof << "  have stop : #{guard} = #{!active} := by cases hg : #{guard} <;> simp_all <;> omega"
          proof << "  simp only [#{(hypotheses+["stop"]).join(", ")}]; simp [#{gate}]"
          hypotheses << "h#{i}"
          tree = tree.fetch(:right)
        end
        @exponents.each_with_index do |(exp,fixed),i|
          property = fixed ? "#{exp} = #{fixed}" : "Not (#{exp} < 0)"
          tactic = "omega"
          unless fixed
            tactic = "first | omega | (apply Int.not_lt.mpr; " \
              "first | (apply Int.mul_nonneg <;> omega) | (apply Int.mul_nonneg_of_nonpos_of_nonpos <;> omega))"
          end
          proof << "have valid#{i} : #{property} := by simp at #{hypotheses.join(' ')}; #{tactic}"
        end
        simp = [gate,*hypotheses,"Int.one_pow","Int.pow_succ","NestedAssign.powerMatch","NestedAssign.run","NestedAssign.powerUpdates",
                "NestedAssign.powerRun","NestedAssign.powerValue_eq_pow","NestedAssign.testRun"]
        simp.concat(@exponents.size.times.map { |i| "valid#{i}" })
        # A cast to Nat can simplify subtraction before the equality for the
        # whole expression fires. Rewrite the fixed inputs themselves as well.
        @fixed.each_with_index do |(name,value),i|
          binding = @env.fetch(name.to_s)
          variable = binding == :actual ? "x" : GenPredicateBridge.render(binding.decoded.first,:int,[256],@arity)
          raise ArgumentError unless variable
          proof << "have fixed#{i} : #{variable} = #{value} := by simp at #{hypotheses.join(' ')}; omega"
          simp << "fixed#{i}"
        end
        proof << "simp only [#{hypotheses.join(", ")}]"
        proof << "simp [#{simp.join(', ')}]"
        proof
      end

      def test_op(ins,width)
        ins == POWER_CALL ? ".pow" : super
      end

      # Split each postfix comparison into its two complete integer programs.
      def power_leaves(tree)
        if Hash === tree
          return tree.to_h { |key,value| [key,key == :gate ? value : power_leaves(value)] }
        end
        comparison = tree.pop
        raise ArgumentError unless %w[.lt .le .gt .ge .eq].include?(comparison)
        stack = []
        tree.each do |instruction|
          if instruction.start_with?(".read ",".lit ")
            stack << [instruction]
          else
            raise ArgumentError unless stack.size >= 2 && %w[.add .sub .mul .pow].include?(instruction)
            right = stack.pop
            stack.last.concat(right) << instruction
          end
        end
        raise ArgumentError unless stack.size == 2
        ["([#{stack.first.join(', ')}], [#{stack.last.join(', ')}], #{comparison})"]
      end
    end
  end
end
