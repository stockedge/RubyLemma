# frozen_string_literal: true

require_relative "gen_trim_prefix"

module RailsFormal
  class GenTrimBranch < GenTrimPrefix
    def prefix_execution(...)
      @conditions = []
      super
    end

    private

    def number(node)
      return case_value(node) if node.is_a?(Prism::CaseNode)
      inverted = node.is_a?(Prism::UnlessNode)
      return super unless inverted || node.is_a?(Prism::IfNode)

      tick
      cond = condition(node.predicate)
      @conditions << cond unless @conditions.include?(cond)
      yes = number(single(node.statements))
      following = inverted ? node.else_clause : node.subsequent
      no = case following
           when Prism::IfNode then number(following)
           when Prism::ElseNode then number(single(following.statements))
           else reject
           end
      yes, no = no, yes if inverted
      "(if #{cond} then #{yes} else #{no})"
    end

    def case_value(node)
      reject unless node.else_clause
      clauses = case_clauses(node)
      fallback = number(single(node.else_clause.statements))
      clauses.reverse_each.reduce(fallback) do |no, (cond, statements)|
        "(if #{cond} then #{number(single(statements))} else #{no})"
      end
    end

    def case_clauses(node)
      reject unless node.predicate.nil? && node.conditions.length.between?(1, 6)

      tick
      node.conditions.map do |clause|
        reject unless clause.is_a?(Prism::WhenNode)
        reject unless clause.conditions && !clause.conditions.empty?

        predicates = clause.conditions.map do |term|
          cond = condition(term)
          @conditions << cond unless @conditions.include?(cond)
          cond
        end

        [fold("Or", predicates), clause.statements]
      end
    end

    def state_proof(proof)
      ops, slots = program
      reject unless ops

      after = slots.dup
      @updated.each do |name, term|
        i = sequence[10].index(name)
        reject unless i
        after[sequence[10].length + 2 - i] = ".num (#{term})"
      end

      params = @inputs.values.map do |type, id|
        "(#{id} : #{type == :int ? 'Int' : 'Bool'})"
      end.join(" ")

      prefix = File.read(File.join(__dir__, "trim_prefix.lean"), encoding: "UTF-8")
      branch = File.read(File.join(__dir__, "trim_branch.lean"), encoding: "UTF-8")
      args = @inputs.values.map(&:last).join(" ")
      cases = @conditions.each_with_index.map { |cond, i| "by_cases hc#{i} : #{cond} <;> " }.join
      cases << @inputs.values.filter_map { |type, id| "cases #{id} <;> " if type == :bool }.join
      state = <<~LEAN
        #{prefix}
        #{branch}
        def trimPrefixLocals #{params} : Option (List TrimVM.V) :=
          TrimVM.branchLocals #{ops.length} trimOps [#{slots.join(",")}] []
        theorem trimPrefixState #{params} : trimPrefixLocals #{args} = some [#{after.join(",")}] := by
          unfold trimPrefixLocals
          #{cases}simp [*, trimOps, TrimVM.branchLocals, TrimVM.noStore, List.drop, List.set]
          <;> (repeat' first | split | decide | omega | contradiction | rfl)
        theorem trimDecodedPrefix #{params} :
            (TrimDecode.decode #{sequence[10].length} rawTrim).bind (fun ops => TrimVM.branchLocals #{ops.length} ops [#{slots.join(",")}] []) =
            trimPrefixLocals #{args} :=
          congrArg (fun decoded : Option (List TrimVM.Op) => decoded.bind (fun ops => TrimVM.branchLocals #{ops.length} ops [#{slots.join(",")}] [])) trimDecodeExact
      LEAN
      proof.insert(proof.index("def trimOutcome "), state)
    end

    def execute_proof(...)
      super.gsub("unfold trimOutcome", "unfold trimOutcome\n    try rw [trimPrefixState]")
    end
  end
end
