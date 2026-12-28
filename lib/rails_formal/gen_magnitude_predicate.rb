# frozen_string_literal: true

require_relative 'gen_predicate_bridge'

module RailsFormal
  module GenMagnitudePredicate
    module_function

    def render(node, arity, budget)
      return nil unless budget.is_a?(Array) && budget.length == 1 &&
                        budget[0].is_a?(Integer) && budget[0] > 0
      return nil unless arity.is_a?(Integer) && arity >= 1
      return nil unless node.is_a?(Array)

      budget[0] -= 1
      return nil if budget[0] < 0

      case node[0]
      when "var"
        return nil unless node.length == 1
        "x"
      when "bound"
        return nil unless node.length == 2 &&
                          node[1].is_a?(Integer) &&
                          node[1] >= 1 && node[1] < arity
        "x#{node[1]}"
      when "lit"
        return nil unless node.length == 2 && node[1].is_a?(Integer)
        "(#{node[1]} : Int)"
      when "neg"
        return nil unless node.length == 2
        arg = render(node[1], arity, budget)
        return nil unless arg
        "(-(#{arg}))"
      when "magnitude"
        return nil unless node.length == 2
        arg = render(node[1], arity, budget)
        return nil unless arg
        "(Int.ofNat (Int.natAbs (#{arg})))"
      when "add", "sub", "mul"
        return nil unless node.length == 3
        left = render(node[1], arity, budget)
        return nil unless left
        right = render(node[2], arity, budget)
        return nil unless right
        "(#{left} #{ { "add" => "+", "sub" => "-", "mul" => "*" }.fetch(node[0]) } #{right})"
      else
        nil
      end
    end

    def theorem(entry, tree)
      return nil unless GenPredicateBridge.valid_matcher_entry?(entry) &&
                        GenPredicateBridge::MATCHER_BODIES.key?(entry["method"]) &&
                        entry["arity"].is_a?(Integer) &&
                        (1..33).cover?(entry["arity"])

      index = entry["proof_index"]
      arity = entry["arity"]
      return nil unless index.is_a?(Integer) && index >= 0
      return nil unless tree.is_a?(Array) && tree.length == 6 &&
                        tree[0] == "ite" &&
                        %w[lt le ge gt eq].include?(tree[1]) &&
                        tree[4] == ["boolean", true] &&
                        tree[5] == ["boolean", false]

      budget = [256]
      left = render(tree[2], arity, budget)
      return nil unless left
      right = render(tree[3], arity, budget)
      return nil unless right
      return nil unless tree.flatten.include?("magnitude")

      op = { "lt" => "<", "le" => "≤", "ge" => "≥", "gt" => ">", "eq" => "=" }.fetch(tree[1])
      predicate = "(decide (#{left} #{op} #{right}))"
      params = ["(x : Int)"] + (1...arity).map { |i| "(x#{i} : Int)" }
      args = (1...arity).map { |i| " x#{i}" }.join
      bytecode = "(bytecode#{index}#{args})"

      statement = <<~LEAN
        theorem magnitudePredicate#{index} #{params.join(" ")} :
            GenBranch.execute x #{bytecode} = some (.inr (.inl #{predicate})) := by
          rw [translation#{index}]
          have collapse (b : Bool) : (if b = true then (Sum.inr (Sum.inl true) : Sum Int (Sum Bool (List Nat))) else Sum.inr (Sum.inl false)) = Sum.inr (Sum.inl b) := by cases b <;> rfl
          simp [source#{index}, GenBranch.denote, GenBranch.test, GenRuby.compile] <;>
            first | exact collapse _ | split <;> simp_all
      LEAN
      [predicate, statement]
    end

    def audit(chunk, lines, dir)
      results = []

      eligible = chunk.filter_map do |entry, tree, _|
        next unless entry["status"] == "proved"
        next unless entry["kind"] == "matcher_block"
        next unless entry["scope"] == "integer_block_body"
        next unless %w[matches? does_not_match?].include?(entry["method"])

        predicate, statement = theorem(entry, tree)
        [entry, entry["proof_index"], predicate, statement] if statement
      end

      eligible.each do |entry, proof_index, predicate, statement|
        proof = GenAudit.verify(
          dir,
          "magnitude_#{proof_index}.lean",
          lines.join("\n") + "\n" + statement + "\n"
        )

        entry["magnitude_check"] = proof["status"]
        entry["magnitude_predicate"] = predicate if proof["status"] == "proved"
        entry["magnitude_certificate"] = proof["file"] if proof["status"] == "proved"
        results << proof
      end

      results
    end
  end
end
