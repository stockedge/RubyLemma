# frozen_string_literal: true
module RailsFormal
  module GenLoop
    INVERSE = {"lt"=>"ge","le"=>"gt","gt"=>"le","ge"=>"lt"}.freeze

    def loop_translation(node,seq,names)
      statements = node.body.body
      loop_node = statements[-2]
      inverted = Prism::UntilNode === loop_node
      return unless (inverted || Prism::WhileNode === loop_node) && !loop_node.begin_modifier? && loop_node.statements
      setup = local_assignments(statements[0...-2],names)
      return unless setup && names == node.locals
      test = loop_node.predicate
      return unless Prism::CallNode === test && !test.block && !test.safe_navigation? &&
        test.arguments&.arguments&.one? && %i[< <= > >=].include?(test.name)
      lhs = expression(test.receiver,names)
      rhs = expression(test.arguments.arguments.first,names)
      return unless lhs && rhs && %w[var bound].include?(lhs.first) && %w[var bound lit].include?(rhs.first)
      counter = lhs[1] || 0
      bound = rhs.first == "lit" ? nil : (rhs[1] || 0)
      body = local_assignments(loop_node.statements.body,names)
      return unless body && !body.empty? && body.size <= 128 && names == node.locals
      slot,delta = body.last
      comparison = GenBranch::SOURCE.fetch(test.name)
      comparison = INVERSE.fetch(comparison) if inverted
      ascending = %w[lt le].include?(comparison)
      return unless slot == counter && bound != counter && delta.first == (ascending ? "add" : "sub") &&
        delta[1] == lhs && (delta[2].first != "lit" || delta[2][1].positive?)
      return if body[0...-1].any? { |key,_| Array === key || key == counter || key == bound }
      value = expression(statements.last,names)
      return unless value
      ops = local_instructions(seq)
      return unless ops.pop == [:leave]
      jump = ops.index { |v| Array === v && v.first == :jump }
      return unless jump && ops[jump].size == 2 && ops[jump+1,3] == [[:putnil],[:pop],ops[jump]]
      head = ops[jump+4]
      check = ops[jump][1]
      return unless [head,check].all? { |v| Symbol === v && ops.count(v) == 1 } && head != check
      at = ops.index(check)
      back = ops[at+4]
      return unless at > jump+5 && [[:branchif,head],[:branchunless,head]].include?(back) &&
        ops[at+5,2] == [[:putnil],[:pop]]
      cmp = ops[at+3]
      return unless Array === cmp && cmp.size == 2 && GenBranch::YARV.key?(cmp.first) &&
        cmp[1][:mid] == GenBranch::YARV[cmp.first] && cmp[1][:orig_argc] == 1
      parts = [ops.take(jump),[ops[at+1]],[ops[at+2]],ops[jump+5...at],ops.drop(at+7)]
      decoded = parts.map { |part| local_ops(part,seq) }
      return unless decoded.all?
      [0,3].each { |i| decoded[i] << ["push",0] }
      observed = GenBranch::SOURCE.fetch(cmp[1][:mid])
      observed = INVERSE.fetch(observed) if back.first == :branchunless
      decoded.insert(2,observed)
      [["loop",setup,lhs,comparison,rhs,body,value],decoded]
    end

    def self.proof(i,tree,ops)
      _,setup,a,cmp,b,body,value = tree
      raise ArgumentError unless %w[lt le gt ge].include?(cmp) && GenBranch::SOURCE.value?(ops[2])
      src = [[setup,["lit",0]],[[],a],[[],b],[body,["lit",0]],[[],value]].map do |assignments,result|
        GenLocals.program(["locals",assignments,result])
      end
      src.insert(2,".#{cmp}")
      target = ops.each_with_index.map { |part,j| j == 2 ? ".#{part}" : "[#{GenLocals.instructions(part).join(', ')}]" }
      x,y = [a,b].map { |arg| "(GenLocals.eval s #{GenLocals.expr(arg)})" }
      x,y = y,x if %w[lt le].include?(cmp)
      extra = %w[ge le].include?(cmp) ? 1 : 0
      stride = body.last.last.fetch(2)
      progress = <<~PROOF
        def inv#{i} (s : GenLocals.Env) : Prop := GenLoop.guard source#{i} s = true -> 0 < GenLocals.eval s #{GenLocals.expr(stride)}
        theorem decreases#{i} : GenLoop.Progress source#{i} rank#{i} inv#{i} := by
          constructor
          case start =>
            intro s
            simp [inv#{i}, source#{i}, GenLoop.guard, GenLocals.Cmp.test, GenLocals.denote, GenLocals.eval, GenLocals.Bin.apply,
              GenLocals.put] <;> omega
          case step =>
            intro s valid h
            simp [inv#{i}, rank#{i}, source#{i}, GenLoop.guard, GenLocals.Cmp.test, GenLocals.denote,
              GenLocals.eval, GenLocals.Bin.apply, GenLocals.put] at * <;> omega
      PROOF
      <<~LEAN
        def source#{i} : GenLoop.Loop GenLocals.Program := ⟨#{src.join(", ")}⟩
        def bytecode#{i} : GenLoop.Loop (List GenLocals.Op) := ⟨#{target.join(", ")}⟩
        def rank#{i} (s : GenLocals.Env) : Nat := (#{x} - #{y} + #{extra}).toNat
        #{progress}
        theorem translation#{i} (s : GenLocals.Env) :
            ∃ fuel result, GenLoop.source source#{i} fuel (GenLocals.denote source#{i}.setup s).1 = some result ∧
              GenLoop.executes bytecode#{i} fuel s = some result := by
          have h : bytecode#{i} = GenLoop.lowerLoop source#{i} := by rfl
          rw [h]
          exact GenLoop.totalInvariant source#{i} rank#{i} inv#{i} decreases#{i} s
      LEAN
    end
  end
end
