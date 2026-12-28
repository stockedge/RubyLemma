# frozen_string_literal: true

require_relative 'gen_predicate_bridge'
require_relative 'gen_quadratic_witness'

module RailsFormal
  module GenDecisionPredicate
    module_function

    def render(node, arity, budget, type = :bool)
      return nil unless budget.is_a?(Array) && budget.length == 1 &&
                        budget[0].is_a?(Integer) && budget[0] >= 0
      return nil unless arity.is_a?(Integer) && arity >= 1
      return nil unless [:bool, :int].include?(type)
      return nil unless node.is_a?(Array) && !node.empty?

      budget[0] -= 1
      return nil if budget[0] < 0

      case node[0]
      when "var"
        return nil unless type == :int && node.length == 1
        "x"
      when "bound"
        return nil unless type == :int && node.length == 2 &&
                          node[1].is_a?(Integer) &&
                          node[1] >= 1 && node[1] < arity
        "x#{node[1]}"
      when "lit"
        return nil unless type == :int && node.length == 2 &&
                          node[1].is_a?(Integer)
        "(#{node[1]} : Int)"
      when "boolean"
        return nil unless type == :bool && node.length == 2 &&
                          (node[1] == true || node[1] == false)
        node[1] ? "true" : "false"
      when "not"
        return nil unless type == :bool && node.length == 2
        arg = render(node[1], arity, budget, :bool)
        return nil unless arg
        "(!#{arg})"
      when "neg", "magnitude"
        return nil unless type == :int && node.length == 2
        arg = render(node[1], arity, budget, :int)
        return nil unless arg
        node[0] == "neg" ? "(-(#{arg}))" : "(Int.ofNat (Int.natAbs (#{arg})))"
      when "add", "sub", "mul", "rem", "quot"
        return nil unless type == :int && node.length == 3
        left = render(node[1], arity, budget, :int)
        return nil unless left
        right = render(node[2], arity, budget, :int)
        return nil unless right
        if node[0] == "rem" || node[0] == "quot"
          return nil unless node[2].is_a?(Array) &&
                            node[2].length == 2 &&
                            node[2][0] == "lit" &&
                            node[2][1].is_a?(Integer) &&
                            node[2][1] > 0
          operator = node[0] == "rem" ? "%" : "/"
        else
          operator = { "add" => "+", "sub" => "-", "mul" => "*" }.fetch(node[0])
        end
        "(#{left} #{operator} #{right})"
      when "minimum", "maximum", "bitAnd", "bitOr"
        return nil unless type == :int && node.length == 3
        left = render(node[1], arity, budget, :int)
        return nil unless left
        right = render(node[2], arity, budget, :int)
        return nil unless right
        case node[0]
        when "minimum"
          "(min #{left} #{right})"
        when "maximum"
          "(max #{left} #{right})"
        when "bitAnd"
          "(GenRuby.intAnd #{left} #{right})"
        else
          "(GenRuby.intOr #{left} #{right})"
        end
      when "interval"
        return nil unless type == :bool && node.length == 7
        lo_node = node[1]
        hi_node = node[2]
        exclusive = node[3]
        return nil unless (lo_node.nil? || lo_node.is_a?(Array)) &&
                          (hi_node.nil? || hi_node.is_a?(Array)) &&
                          !(lo_node.nil? && hi_node.nil?) &&
                          (exclusive == true || exclusive == false)

        lo = lo_node.nil? ? "none" : render(lo_node, arity, budget, :int)
        return nil if lo_node && !lo
        hi = hi_node.nil? ? "none" : render(hi_node, arity, budget, :int)
        return nil if hi_node && !hi

        lo = "(some #{lo})" if lo_node
        hi = "(some #{hi})" if hi_node
        value = render(node[4], arity, budget, :int)
        return nil unless value
        yes = render(node[5], arity, budget, :bool)
        return nil unless yes
        no = render(node[6], arity, budget, :bool)
        return nil unless no

        "(if GenBranch.covers #{lo} #{hi} #{exclusive} #{value} = true then #{yes} else #{no})"
      when "ite"
        return nil unless type == :bool && node.length == 6
        op = node[1]
        return nil unless ["lt", "le", "ge", "gt", "eq", "ne"].include?(op)
        left = render(node[2], arity, budget, :int)
        return nil unless left
        right = render(node[3], arity, budget, :int)
        return nil unless right
        yes = render(node[4], arity, budget, :bool)
        return nil unless yes
        no = render(node[5], arity, budget, :bool)
        return nil unless no

        comparison = case op
                     when "lt" then "#{left} < #{right}"
                     when "le" then "#{left} ≤ #{right}"
                     when "ge" then "#{left} ≥ #{right}"
                     when "gt" then "#{left} > #{right}"
                     when "eq", "ne" then "#{left} = #{right}"
                     end
        condition = "(decide (#{comparison}))"
        condition = "(!#{condition})" if op == "ne"
        "(if #{condition} = true then #{yes} else #{no})"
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
      predicate = render(tree, arity, [256])
      return nil unless predicate

      params = ["(x : Int)"] + (1...arity).map { |i| "(x#{i} : Int)" }
      args = (1...arity).map { |i| " x#{i}" }.join
      bytecode = "(bytecode#{index}#{args})"

      statement = <<~LEAN
        theorem decisionPredicate#{index} #{params.join(" ")} :
            GenBranch.execute x #{bytecode} = some (.inr (.inl #{predicate})) := by
          rw [translation#{index}]
          have branch (b : Bool) (l r : Sum Int (Sum Bool (List Nat))) (y n : Bool) (hl : l = .inr (.inl y)) (hr : r = .inr (.inl n)) : (if b then l else r) = .inr (.inl (if b then y else n)) := by cases b <;> simp_all
          have neg (l : Sum Int (Sum Bool (List Nat))) (y : Bool) (hl : l = .inr (.inl y)) : GenBranch.rubyNot l = .inr (.inl (!y)) := by rw [hl]; rfl
          apply congrArg some
          simp only [source#{index}, GenBranch.denote, GenBranch.test, GenRuby.compile]
          <;> (repeat' first | rfl | apply branch | apply neg)
      LEAN
      [predicate, statement]
    end

    def pair_statement(pos, neg)
      i, j = [pos, neg].map { |e| e.fetch("proof_index") }
      args = (1...pos.fetch("arity")).map { |k| " x#{k}" }.join
      <<~LEAN
        theorem matcherComplement#{i} (x#{args} : Int) :
            GenBranch.execute x (bytecode#{j}#{args}) =
            Option.map GenBranch.rubyNot (GenBranch.execute x (bytecode#{i}#{args})) := by
          rw [decisionPredicate#{j}, decisionPredicate#{i}]
          simp [GenBranch.rubyNot] <;> apply Bool.eq_iff_iff.mpr <;> simp [GenBranch.covers] <;>
            first | omega | grind (splits := 16)
      LEAN
    end

    def witness_inputs(arity, *trees)
      return [] unless arity.is_a?(Integer) && (1..33).cover?(arity)

      literals = []
      visit = lambda do |tree|
        return unless tree.is_a?(Array) && !tree.empty?

        if tree[0] == "lit" && tree.length == 2 && tree[1].is_a?(Integer)
          literals << tree[1]
        end
        tree.each { |child| visit.call(child) if child.is_a?(Array) }
      end
      trees.each { |tree| visit.call(tree) }

      values = [0, 1, -1]
      literals.each do |n|
        values.concat([n, n - 1, n + 1])
      end
      values = values.uniq

      vectors = {}
      values.each do |value|
        vectors[Array.new(arity, value)] = true
        arity.times do |i|
          vectors[Array.new(arity, 0).tap { |v| v[i] = value }] = true
          return vectors.keys.first(256) if vectors.size >= 256
        end
      end
      vectors.keys
    end

    def observed_inputs(observations, pos, neg)
      [pos, neg].flat_map do |entry|
        index = entry.fetch("proof_index")
        observations.fetch(index, []).filter_map do |event|
          next unless event["instance_check"] == "proved"
          next unless event["proof_index"] == index && event["method"] == entry["method"]
          inputs = event["inputs"]
          next unless inputs.is_a?(Array) && inputs.length == entry["arity"]
          next unless inputs.all? { |value| value.is_a?(Integer) && value.bit_length <= 256 }
          inputs.dup
        end
      end.uniq
    end

    # The search output is only a hint. Recheck the concrete executions in Lean.
    def counterexample(dir, prefix, pos, neg, trees, observations)
      arity = pos.fetch("arity")
      observed = observed_inputs(observations, pos, neg)
      boundaries = GenAffineWitness.boundaries(arity, *trees)
      intersections = GenAffineWitness.intersections(arity, *trees)
      quadratic = GenQuadraticWitness.candidates(arity, trees, observed + intersections + boundaries)
      inputs = (observed | quadratic | intersections | boundaries | witness_inputs(arity, *trees)).first(256)
      indices = [pos, neg].map { |e| e.fetch("proof_index") }
      args = (1...arity).map { |k| " (vs[#{k}]?.getD 0)" }.join
      runs = indices.map { |i| "GenBranch.execute (vs[0]?.getD 0) (bytecode#{i}#{args})" }
      search = <<~LEAN
        #eval ((#{inputs.inspect} : List (List Int)).zipIdx.findSome? fun (vs,i) =>
          match #{runs.join(", ")} with
          | some (.inr (.inl a)), some (.inr (.inl b)) =>
            if a == b then some (2*i + (if a then 1 else 0)) else none
          | _, _ => none)
      LEAN
      out, _, status, timeout = Gen05.run_lean(prefix + search)
      return unless status&.success? && !timeout
      hit = out.lines.last.to_s.strip.match(/\Asome (\d+)\z/)
      return unless hit
      index, bit = hit[1].to_i.divmod(2)
      row = inputs[index]
      return unless row
      value = bit == 1
      actual, *captures = row.map { |n| "(#{n} : Int)" }
      args = captures.map { |v| " #{v}" }.join
      goals = indices.map do |i|
        "GenBranch.execute #{actual} (bytecode#{i}#{args}) = some (.inr (.inl #{value}))"
      end
      statement = <<~LEAN
        theorem matcherCounterexample#{indices.first} :
            #{goals.join(" ∧\n    ")} := by decide
      LEAN
      proof = GenAudit.verify(dir, "counterexample_#{indices.first}.lean", prefix + statement)
      if proof["status"] == "proved"
        witness = {"inputs" => row, "result" => value, "certificate" => proof.fetch("file")}
        [pos, neg].each { |entry| entry["complement_counterexample"] = witness }
      end
      proof
    end

    def audit_pairs(scan, chunk, lines, dir, observations = {})
      results = []
      eligible = chunk.filter_map do |entry, tree, _|
        next unless entry["status"] == "proved" && entry["decision_check"] == "proved"
        next unless entry["kind"] == "matcher_block"
        next unless entry["scope"] == "integer_block_body"
        next unless %w[matches? does_not_match?].include?(entry["method"])

        proof_index = entry["proof_index"]
        next unless proof_index.is_a?(Integer) && proof_index >= 0

        matcher = scan.matcher_nodes[proof_index]
        next unless matcher && entry["parameters"].is_a?(Array) && entry["parameters"].size == entry["arity"]

        [entry, matcher, tree]
      end

      pairs = eligible.group_by do |entry, matcher, _|
        [matcher.object_id, entry["name"], entry["arity"], entry["parameters"].drop(1)]
      end

      return results if pairs.empty?

      prefix = lines.join("\n") + "\n"

      pairs.each_value do |members|
        positive = members.select { |entry, _, _, _| entry["method"] == "matches?" }
        negative = members.select { |entry, _, _, _| entry["method"] == "does_not_match?" }
        next unless positive.length == 1 && negative.length == 1

        pos_entry, _, pos_tree = positive.first
        neg_entry, _, neg_tree = negative.first
        _, pos_statement = theorem(pos_entry, pos_tree)
        _, neg_statement = theorem(neg_entry, neg_tree)
        next unless pos_statement && neg_statement

        index = [pos_entry["proof_index"], neg_entry["proof_index"]].min
        combined = [
          pos_statement,
          neg_statement,
          pair_statement(pos_entry, neg_entry)
        ].join("\n")

        proof = GenAudit.verify(
          dir,
          "pair_#{index}.lean",
          prefix + combined + "\n"
        )

        [pos_entry, neg_entry].each do |entry|
          entry["complement_check"] = proof["status"]
          if proof["status"] == "proved"
            entry["complement_certificate"] = proof["file"]
          end
        end

        results << proof
        if proof["status"] == "unknown"
          evidence = counterexample(dir, prefix, pos_entry, neg_entry, [pos_tree, neg_tree], observations)
          results << evidence if evidence
        end
      end

      results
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

      return results if eligible.empty?

      prefix = lines.join("\n") + "\n"
      eligible.each_slice(16) do |slice|
        first_index = slice.first[1]
        combined = slice.map { |_, _, _, statement| statement }.join("\n")
        proof = GenAudit.verify(
          dir,
          "decision_#{first_index}.lean",
          prefix + combined + "\n"
        )

        slice.each do |entry, _, predicate, _|
          entry["decision_check"] = proof["status"]
          if proof["status"] == "proved"
            entry["decision_predicate"] = predicate
            entry["decision_certificate"] = proof["file"]
          end
        end
        results << proof
      end

      results
    end
  end
end
