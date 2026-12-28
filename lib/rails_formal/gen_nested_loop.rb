# frozen_string_literal: true

module RailsFormal
  module GenNestedLoop
    private

    def loop_node?(stmt)
      Prism::WhileNode === stmt || Prism::UntilNode === stmt
    end

    POWER_CALL = [:opt_send_without_block,{mid: :**,flag: 16,orig_argc: 1}.freeze].freeze

    def check_power_literal(ops,index)
      raise ArgumentError unless index.positive?
      prev = ops.fetch(index-1)
      return if prev == [:putobject_INT2FIX_0_] || prev == [:putobject_INT2FIX_1_]
      raise ArgumentError unless Array === prev && prev.size == 2 && prev.first == :putobject &&
        Integer === prev.last && prev.last.between?(0,128)
    end

    # Only integer stack operations are admitted, with a literal exponent.
    def power_updates(body)
      changes = []
      instructions = []
      body.each_with_index do |op,index|
        raise ArgumentError unless Array === op
        if op == POWER_CALL
          check_power_literal(body,index)
          instructions << ".pow"
        elsif op.first == :setlocal_WC_0
          raise ArgumentError if instructions.empty?
          changes << "(#{@width+2-op.last}, [#{instructions.join(', ')}])"
          instructions = []
        else
          raise ArgumentError unless %i[getlocal_WC_0 putobject putobject_INT2FIX_0_ putobject_INT2FIX_1_ opt_plus opt_minus opt_mult].include?(op.first)
          instructions << test_op(op,@width)
        end
      end
      raise ArgumentError unless instructions.empty?
      body.clear
      changes
    end

    def loop_term(node,env)
      return GenSatisfy.send(:decode_expression,node,env) unless @power_loop
      [power_expression(node,env),:int]
    end

    def power_expression(node,env)
      if Prism::ParenthesesNode === node
        raise ArgumentError unless node.body&.body&.one?
        return power_expression(node.body.body.first,env)
      end
      unless Prism::CallNode === node
        term = GenSatisfy.send(:decode_expression,node,env)
        raise ArgumentError unless term&.last == :int
        return term.first
      end
      raise ArgumentError unless node.receiver && !node.block && !node.safe_navigation? &&
        node.arguments&.arguments&.one?
      left = power_expression(node.receiver,env)
      right = node.arguments.arguments.first
      if node.name == :**
        raise ArgumentError unless Prism::IntegerNode === right && right.value.between?(0,128)
        return GenSatisfy.send(:constant,1) if right.value.zero?
        result = left
        (right.value-1).times do
          result = GenSatisfy.send(:binary,"mul",result,left)
          raise ArgumentError unless GenSatisfy.send(:bounded_term?,result)
        end
        return result
      end
      op = {:+ => "add", :- => "sub", :* => "mul"}.fetch(node.name)
      GenSatisfy.send(:binary,op,left,power_expression(right,env))
    end

    def counted_loop(pc,path,rest,updates)
      stmt = rest.first
      raise ArgumentError unless stmt.statements && !rest.one?
      writes = stmt.statements.body
      post_test = stmt.begin_modifier?
      if post_test
        block = writes.first
        raise ArgumentError unless writes.one? && Prism::BeginNode === block && block.statements &&
          !block.rescue_clause && !block.else_clause && !block.ensure_clause
        writes = block.statements.body
      end

      # CRuby enters the body directly for begin ... end while/until.
      # The second jump still points at the condition in both layouts.
      entry = pc+4
      jump = @ops.fetch(pc+3)
      raise ArgumentError unless Array === jump && jump.first == :jump &&
        @ops[pc+1,2] == [[:putnil],[:pop]]
      guard = target(pc+3,jump)
      raise ArgumentError unless @ops[pc] == (post_test ? [:jump,@ops[entry]] : jump)
      raise ArgumentError unless Symbol === @ops[entry] && entry+1 < guard
      back = (guard+1...@ops.size).find do |i|
        Array === @ops[i] && [:branchif,:branchunless].include?(@ops[i].first)
      end
      inverted = Prism::UntilNode === stmt
      raise ArgumentError unless back && @ops[back] == [inverted ? :branchunless : :branchif,@ops[entry]] &&
        @ops[back+1,2] == [[:putnil],[:pop]]
      tests = @ops[(guard+1)...back].map { |op| test_op(op,@width) }
      body = @ops[(entry+1)...guard]
      slots = body.filter_map { |op| @width+2-op.last if Array === op && op.first == :setlocal_WC_0 }
      raise ArgumentError unless writes.all? { |w| Prism::LocalVariableWriteNode === w || Prism::LocalVariableOperatorWriteNode === w }
      @power_loop = body.include?(POWER_CALL)
      if @power_loop
        raise ArgumentError unless @invariant_steps == :polynomial && !post_test && writes.size == 2 &&
          rest.size == 2 && @branches.zero? && dynamic_guard?(path,stmt.predicate)
      end
      changes = @power_loop ? power_updates(body) : integer_updates(body,@width)
      raise ArgumentError unless !changes.empty? && body.empty? && slots == writes.map { |w| @seq[10].index(w.name) }
      (pc..back+2).each { |i| @seen[i] = true }
      if !post_test && writes.size == 2 && rest.size == 2 && @branches.zero? && dynamic_guard?(path,stmt.predicate)
        return accumulator(path,updates,stmt,writes,slots,changes,tests,back+3,rest.last)
      end
      if !post_test && writes.one? && dynamic_guard?(path,stmt.predicate) && rest.size == 2 && @branches.zero? &&
          Prism::LocalVariableOperatorWriteNode === writes.first &&
          Prism::IntegerNode === writes.first.value && writes.first.value.value == 1 &&
          [:+,:-].include?(writes.first.binary_operator)
        return unit_counter(path,updates,stmt,writes.first,slots.first,changes,tests,back+3,rest.last)
      end
      enter_body = post_test
      loop do
        break if !enter_body && loop_guard(path,updates,stmt.predicate,tests) == inverted
        enter_body = false
        raise ArgumentError if updates.size + changes.size > 32
        writes.each_with_index do |write,i|
          path = path + [write]
          updates = updates + [changes.fetch(i)]
          claim(path,updates,slots.fetch(i))
        end
      end
      walk(back+3,path,rest.drop(1),updates)
    end

    def dynamic_guard?(path,guard)
      body = @call.block.body.copy(body:path+[guard])
      term = GenSatisfy.send(:statements_term,body,@bindings)
      return false unless term && term.last == :bool
      static_guard(term.first)
      false
    rescue ArgumentError
      true
    end

    # A fresh symbolic integer represents the current counter on every iteration.
    def unit_counter(path,updates,stmt,write,slot,changes,tests,pc,final)
      env = @bindings.dup
      @seq[10].drop(1).each do |name|
        probe = @call.block.body.copy(body:path+[@read.copy(name:name)])
        term = GenSatisfy.send(:statements_term,probe,@bindings)
        env[name.to_s] = GenSatisfy::LocalTerm.new(term) if term && term.last == :int
      end
      start_term = env.fetch(write.name.to_s)
      raise ArgumentError unless GenSatisfy::LocalTerm === start_term
      start = GenPredicateBridge.render(start_term.decoded.first,:int,[256],@args.size)
      index = @args.size+1
      counter = {"op"=>"capture","index"=>index}
      env[write.name.to_s] = GenSatisfy::LocalTerm.new([counter,:int])
      guard = GenSatisfy.send(:decode_expression,stmt.predicate,env)
      result = GenSatisfy.send(:decode_expression,final,env)
      raise ArgumentError unless start && guard&.last == :bool && result&.last == :bool
      up = write.binary_operator == :+
      inverted = Prism::UntilNode === stmt
      op = guard.first
      raise ArgumentError unless op["op"] == (inverted ? "le" : "lt")
      left,right = op.fetch("args")
      left,right = right,left if up == inverted
      raise ArgumentError unless left == counter
      bound = GenPredicateBridge.render(right,:int,[256],@args.size)
      rendered = GenPredicateBridge.render(result.first,:bool,[256],index)
      raise ArgumentError unless bound && rendered
      stop = "(#{up ? 'max' : 'min'} #{start} #{bound})"
      rendered = rendered.gsub(/\bx#{index}\b/,stop)
      suffix = @ops.drop(pc).map { |op| test_op(op,@width) }
      (pc...@ops.size).each { |i| @seen[i] = true }
      state = "(NestedAssign.integerState #{@initial} [#{updates.join(', ')}])"
      locals = "(#{state}.getD []).set #{slot} (some (.atom i))"
      check = "NestedAssign.testRun (#{locals}) [#{tests.join(', ')}] []"
      check = "Option.map Bool.not (#{check})" if inverted
      guard_proof = "rfl"
      if inverted
        comparison = up ? "#{bound} <= i" : "i <= #{bound}"
        guard_proof = "change Option.map Bool.not (some (decide (#{comparison}))) = _; " \
                      "apply congrArg some; apply Bool.eq_iff_iff.mpr; simp <;> omega"
      end
      distance = up ? "#{bound} - #{start}" : "#{start} - #{bound}"
      names = @vars.join(" ")
      binder = "(#{names} : Int)"
      @claims << File.read(File.expand_path("../../Rails/GenNestedCounter.lean.inc",__dir__),encoding:"UTF-8")
      @claims << <<~LEAN
        def counterKeep #{binder} (i : Int) := #{check}
        def counterStep #{binder} (i : Int) :=
          NestedAssign.counterRead #{slot} (NestedAssign.updateInts [#{changes.join(', ')}] (#{locals}))
        def counterResult #{binder} :=
          (NestedAssign.counterRead #{slot} #{state}).bind fun initial =>
            NestedAssign.countRun (counterKeep #{names}) (counterStep #{names}) (#{distance}).toNat initial
        set_option maxRecDepth 4096 in
        theorem nestedCounterExit #{binder} : counterResult #{names} = some #{stop} := by
          have init : NestedAssign.counterRead #{slot} #{state} = some #{start} := by rfl
          unfold counterResult
          rw [init]
          apply NestedAssign.count#{up ? "Up" : "Down"}
          · intro i
            #{guard_proof}
          · intro i; rfl
          · omega
      LEAN
      @steps << "rw [nestedCounterExit]"
      @steps << "exact rfl"
      ["(counterResult #{names}).bind (fun i => NestedAssign.testRun (#{locals}) [#{suffix.join(', ')}] [])",rendered]
    end

    def invariant_delta(write,env,base)
      raise ArgumentError unless @invariant_steps || Prism::IntegerNode === write.value
      term = loop_term(write.value,env)
      raise ArgumentError unless term&.last == :int
      # The two loop variables occupy synthetic captures beyond the original arity.
      value = GenPredicateBridge.render(term.first,:int,[256],base)
      raise ArgumentError unless value
      write.binary_operator == :+ ? value : "-(#{value})"
    end

    Primitive = Struct.new(:scale,:body,:delta)
    # Products of sums can expand exponentially even for a small input tree.
    MAX_POLYNOMIAL_BYTES = 65_536

    # Ascending powers of the pre-step cursor. A missing term differs from
    # an arbitrary expression whose value might be zero at runtime.
    def polynomial(node,cursor,base,shift)
      return [shift,"1",nil] if node == cursor
      constant = GenPredicateBridge.render(node,:int,[256],base)
      return [constant,nil,nil] if constant
      op = node.fetch("op")
      raise ArgumentError unless %w[add sub mul].include?(op)
      left,right = node.fetch("args").map { |arg| polynomial(arg,cursor,base,shift) }
      if op != "mul"
        return Array.new([left.size,right.size].max) do |i|
          a,b = left[i],right[i]
          next unless a || b
          "(#{a || 0} #{op == 'add' ? '+' : '-'} #{b || 0})"
        end
      end
      degree = left.rindex(&:itself) + right.rindex(&:itself)
      raise ArgumentError if degree > 2 && @invariant_steps != :polynomial
      expanded = 0
      Array.new([degree+1,3].max) do |degree|
        terms = (0..degree).filter_map do |i|
          a,b = left[i],right[degree-i]
          next unless a && b
          expanded += a.bytesize + b.bytesize + 10
          raise ArgumentError if expanded > MAX_POLYNOMIAL_BYTES
          "(#{a} * #{b})"
        end
        terms.reduce { |sum,term| "(#{sum} + #{term})" }
      end
    end

    # Invert the forward/backward difference on each monomial separately.
    # The leading term of (z + move)^k - z^k is k * move * z^(k-1).
    def discrete_primitive(coefficients,move)
      terms = []
      scale = 1
      coefficients.each_with_index do |coefficient,degree|
        next unless coefficient
        residual = Array.new(degree+1,0)
        residual[degree] = 1
        (degree+1).downto(1) do |power|
          factor = Rational(residual[power-1],power*move)
          next if factor.zero?
          terms << [factor,coefficient,power]
          scale = scale.lcm(factor.denominator)
          choose = 1
          power.times do |j|
            residual[j] -= factor * choose * move**(power-j)
            choose = choose * (power-j) / (j+1)
          end
        end
      end
      expanded = 0
      body = terms.map do |factor,coefficient,power|
        term = "((#{(factor * scale).to_i}) * (#{coefficient}) * (z ^ #{power}))"
        expanded += term.bytesize + 3
        raise ArgumentError if expanded > MAX_POLYNOMIAL_BYTES
        term
      end.join(" + ")
      [scale,"(fun (z : Int) => (#{body}))"]
    end

    # Two evaluations only propose coefficients. The generated step equality
    # must hold for every cursor and accumulator, including unobserved values.
    def polynomial_step(change,env,base,k,next_i,symbol,move)
      term = loop_term(change.value,env)
      raise ArgumentError unless term&.last == :int
      expression = GenPredicateBridge.render(term.first,:int,[256],base+2)
      cursor = /\bx#{base+1+k}\b/
      raise ArgumentError unless expression && !expression.match?(/\bx#{base+2-k}\b/)
      return unless expression.match?(cursor)
      operand = expression.gsub(cursor,k.zero? ? next_i : "i")
      delta = change.binary_operator == :+ ? operand : "(-#{operand})"
      bias = delta.gsub(/\bi\b/,"(0 : Int)")
      slope = "(#{delta.gsub(/\bi\b/,'(1 : Int)')} - #{bias})"
      proof = "change some (#{next_i}, a #{change.binary_operator} #{operand}) = _; " \
              "apply congrArg some; apply Prod.ext <;> dsimp <;> grind"
      if [:quadratic,:polynomial].include?(@invariant_steps)
        terms = polynomial(term.first,symbol,base,k.zero? ? "(#{move})" : nil)
        if terms.size > 3
          signed = terms.map { |v| v && change.binary_operator == :- ? "(-#{v})" : v }
          scale,primitive = discrete_primitive(signed,move)
          return [Primitive.new(scale,primitive,delta),proof]
        end
        if terms[2]
          coefficients = terms.reverse.map do |value|
            value ||= "0"
            change.binary_operator == :+ ? "(#{value})" : "(-#{value})"
          end
          return [coefficients,proof]
        end
      end
      [[slope,bias],proof]
    end

    def accumulator(path,updates,stmt,writes,slots,changes,tests,pc,final)
      raise ArgumentError unless writes.size == 2 && slots.size == 2 && changes.size == 2 &&
        writes.all? { |w| Prism::LocalVariableOperatorWriteNode === w &&
          [:+,:-].include?(w.binary_operator) }
      env = @bindings.dup
      @seq[10].drop(1).each do |name|
        probe = @call.block.body.copy(body:path+[@read.copy(name:name)])
        term = GenSatisfy.send(:statements_term,probe,@bindings)
        env[name.to_s] = GenSatisfy::LocalTerm.new(term) if term && term.last == :int
      end
      raise ArgumentError unless slots.uniq.size == 2 && slots.all? { |slot| slot > 0 }
      base = @args.size
      symbols = writes.each_index.map { |k| {"op"=>"capture","index"=>base+k+1} }
      starts = writes.each_with_index.map do |w,k|
        term = env.fetch(w.name.to_s)
        raise ArgumentError unless GenSatisfy::LocalTerm === term
        env[w.name.to_s] = GenSatisfy::LocalTerm.new([symbols[k],:int])
        GenPredicateBridge.render(term.decoded.first,:int,[256],base)
      end
      guard = GenSatisfy.send(:decode_expression,stmt.predicate,env)
      result = GenSatisfy.send(:decode_expression,final,env)
      inverted = Prism::UntilNode === stmt
      raise ArgumentError unless starts.all? && result&.last == :bool && guard&.last == :bool &&
        guard.first["op"] == (inverted ? "le" : "lt")
      operands = guard.first.fetch("args")
      k = symbols.index { |sym| operands.include?(sym) }
      raise ArgumentError unless k && Prism::IntegerNode === writes[k].value && writes[k].value.value == 1
      up = writes[k].binary_operator == :+
      left,right = operands
      left,right = right,left if up == inverted
      raise ArgumentError unless left == symbols[k]
      bound = GenPredicateBridge.render(right,:int,[256],base)
      rendered = GenPredicateBridge.render(result.first,:bool,[256],base+2)
      raise ArgumentError unless bound && rendered
      cursor,acc = slots.values_at(k,1-k)
      start,initial = starts.values_at(k,1-k)
      move = up ? 1 : -1
      change = writes[1-k]
      sequences = [:series,:quadratic,:polynomial].include?(@invariant_steps)
      series = sequences && Prism::LocalVariableReadNode === change.value &&
        change.value.name == writes[k].name
      dist = up ? "#{bound} - i" : "i - #{bound}"
      distance = up ? "(#{bound} - #{start})" : "(#{start} - #{bound})"
      fuel = "#{distance}.toNat"
      stop = "(#{start} + (#{fuel} : Int) * (#{move}))"
      next_i = up ? "(i + 1)" : "(i - 1)"
      coefficients,step = polynomial_step(change,env,base,k,next_i,symbols[k],move) if sequences && !series
      if series
        # If the cursor store comes first, the sum starts at the next value.
        offset = k.zero? ? move : 0
        sign = change.binary_operator == :+ ? 1 : -1
        n = "(#{fuel} : Int)"
        total = "(#{initial} + (#{sign}) * (#{n} * (#{start} + (#{offset})) + ((#{n} * #{n} - #{n}) / 2) * (#{move})))"
        theorem = "seriesExit"
        parameters = "(#{offset}) (#{sign})"
        operand = k.zero? ? next_i : "i"
        step = "change some (#{next_i}, a #{change.binary_operator} #{operand}) = _; simp <;> omega"
      elsif Primitive === coefficients
        scale,primitive,delta = coefficients.to_a
        theorem = "polynomialExit"
        parameters = "#{scale} (fun i => #{delta}) #{primitive} (by decide) (by intro x; dsimp; grind)"
        total = "(#{initial} + (#{primitive} #{stop} - #{primitive} #{start}) / #{scale})"
      elsif coefficients&.size == 3
        theorem = "quadraticExit"
        parameters = coefficients.join(" ")
        total = "(#{initial} + NestedAssign.sixSum (#{fuel} : Int) #{start} (#{move}) #{parameters} / 6)"
      elsif coefficients
        slope,bias = coefficients
        n = "(#{fuel} : Int)"
        sum = "(#{n} * #{start} + ((#{n} * #{n} - #{n}) / 2) * (#{move}))"
        total = "(#{initial} + (#{slope} * #{sum} + #{n} * #{bias}))"
        theorem = "affineSeriesExit"
        parameters = "(#{slope}) (#{bias})"
      else
        add = invariant_delta(change,env,base)
        total = "(#{initial} + (#{fuel} : Int) * (#{add}))"
        theorem = "pairExit"
        parameters = "(#{add})"
        step = "rfl"
      end
      rendered = rendered.gsub(/\bx#{base+1+k}\b/,stop).gsub(/\bx#{base+2-k}\b/,total)
      suffix = @ops.drop(pc).map { |op| test_op(op,@width) }
      (pc...@ops.size).each { |i| @seen[i] = true }
      state = "(NestedAssign.integerState #{@initial} [#{updates.join(', ')}])"
      locals = "((#{state}.getD []).set #{cursor} (some (.atom i))).set #{acc} (some (.atom a))"
      check = "NestedAssign.testRun (#{locals}) [#{tests.join(', ')}] []"
      comparison = up ? "i < #{bound}" : "#{bound} < i"
      expected = "some (decide (#{comparison}))"
      if inverted
        check = "Option.map Bool.not (#{check})"
        comparison = up ? "#{bound} <= i" : "i <= #{bound}"
        expected = "Option.map Bool.not (some (decide (#{comparison})))"
      end
      names = @vars.join(" ")
      binder = "(#{names} : Int)"
      fragments = %w[Counter Pair]
      fragments << "Power" if @power_loop
      fragments << "Series" if series || coefficients
      fragments << "Polynomial" if theorem == "polynomialExit"
      fragments << "Quadratic" if theorem == "quadraticExit"
      fragments.each do |fragment|
        @claims << File.read(File.expand_path("../../Rails/GenNested#{fragment}.lean.inc",__dir__),encoding:"UTF-8")
      end
      @claims << <<~LEAN
        def pairKeep #{binder} (i a : Int) := #{check}
        def pairStep #{binder} (i a : Int) : Option (Prod Int Int) := do
          let next := NestedAssign.#{@power_loop ? "powerUpdates" : "updateInts"} [#{changes.join(', ')}] (#{locals})
          let j <- NestedAssign.counterRead #{cursor} next
          let b <- NestedAssign.counterRead #{acc} next
          return (j,b)
        def pairResult #{binder} : Option (Prod Int Int) := do
          let i <- NestedAssign.counterRead #{cursor} #{state}
          let a <- NestedAssign.counterRead #{acc} #{state}
          NestedAssign.pairRun (pairKeep #{names}) (pairStep #{names}) #{fuel} i a
        set_option maxRecDepth 4096 in
        theorem nestedPairExit #{binder} : pairResult #{names} = some (#{stop},#{total}) := by
          change NestedAssign.pairRun (pairKeep #{names}) (pairStep #{names}) #{fuel} #{start} #{initial} = _
          apply NestedAssign.#{theorem} _ _ (fun i => #{dist}) (#{move}) #{parameters}
          · intro i a
            change #{expected} = some (decide (0 < #{dist}))
            apply congrArg some
            apply Bool.eq_iff_iff.mpr
            simp <;> omega
          · intro i a; #{step}
          · intro i; omega
          · rfl
      LEAN
      @steps << "rw [nestedPairExit]"
      if Prism::IntegerNode === writes[1-k].value
        @steps << "exact rfl"
      else
        # Separate zero trips before multiplying by an input-dependent step.
        # This exposes polynomial branches to the universal law proof.
        @steps << "change some #{rendered} = _"
        cast = "(#{fuel} : Int)"
        active = rendered.gsub(cast,distance)
        product_rule = ""
        if !series && !coefficients && change.binary_operator == :-
          reverse = up ? "(#{start} - #{bound})" : "(#{bound} - #{start})"
          product = "#{distance} * (#{add})"
          positive = "#{reverse} * #{add.delete_prefix('-')}"
          active = active.gsub(product,positive)
          @steps << "have hp : #{product} = #{positive} := by rw [Int.mul_neg, ← Int.neg_mul, Int.neg_sub]"
          product_rule = "hp, "
        end
        idle = rendered.gsub(cast,"(0 : Int)")
        rendered = "((decide (0 < #{distance}) && #{active}) || (decide (Not (0 < #{distance})) && #{idle}))"
        @steps << "by_cases hd : 0 < #{distance}"
        @steps << "· have h : #{cast} = #{distance} := by omega\n    simp only [h, #{product_rule}hd, not_true_eq_false, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]"
        @steps << "· have h : #{cast} = 0 := by omega\n    simp only [h, hd, not_false_eq_true, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or]"
      end
      exit_slots = locals.gsub(/\.atom i\b/,".atom p.1").gsub(/\.atom a\b/,".atom p.2")
      ["(pairResult #{names}).bind (fun p => NestedAssign.testRun (#{exit_slots}) [#{suffix.join(', ')}] [])",rendered]
    end

    def loop_guard(path,updates,guard,tests)
      raise ArgumentError if @claims.size >= 128
      body = @call.block.body.copy(body:path+[guard])
      term = GenSatisfy.send(:statements_term,body,@bindings)
      raise ArgumentError unless term && term.last == :bool
      value = static_guard(term.first)
      source = GenPredicateBridge.render(term.first,:bool,[256],@args.size)
      raise ArgumentError unless source
      @claims << <<~LEAN
        set_option maxRecDepth 4096 in
        theorem nestedLoopGuard#{@claims.size} (#{@vars.join(' ')} : Int) :
          And (#{source} = #{value})
            (NestedAssign.matcherInts #{@initial} [#{updates.join(', ')}] [#{tests.join(', ')}] = some #{value}) := by
          constructor <;> rfl
      LEAN
      value
    end

    # This evaluation only selects an unrolling. Lean checks every selected edge.
    def static_integer(term)
      value = case term.fetch("op")
              when "const" then term.fetch("value")
              when "add","sub","mul"
                left,right = term.fetch("args").map { |child| static_integer(child) }
                case term["op"]
                when "add" then left + right
                when "sub" then left - right
                when "mul" then left * right
                end
              else raise ArgumentError
              end
      raise ArgumentError unless Integer === value && value.abs.bit_length <= 256
      value
    end

    def static_guard(term)
      raise ArgumentError unless %w[lt le eq].include?(term["op"])
      left,right = term.fetch("args").map { |child| static_integer(child) }
      case term["op"]
      when "lt" then left < right
      when "le" then left <= right
      when "eq" then left == right
      end
    end
  end
end
