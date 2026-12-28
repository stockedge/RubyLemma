module RailsFormal
  module GenPredicateBridge
    module_function

    MATCHER_BODIES = {"matches?" => :match, "does_not_match?" => :match_when_negated}.freeze

    def audit(scan, checks, lines, dir, index)
      grouped = checks.filter_map do |event, _|
        i = event["proof_index"]
        next unless i.is_a?(Integer)

        entry = scan.proofs.fetch(i).first
        next unless entry["scope"] == "integer_block_body"
        body = MATCHER_BODIES[entry["method"]]
        next unless body && event["method"] == entry["method"] && event["instance_check"] == "proved"

        captures = event["inputs"].drop(1)
        node = scan.matcher_nodes[i]
        predicate = GenAutoMatcher.decode(node, entry["name"], captures, entry["location"], body: body)
        statement = predicate && theorem(entry, predicate, captures)
        [event, i, captures, predicate, statement] if statement
      end.group_by { |_, i, captures, _, _| [i, captures] }

      results = []
      grouped.each_with_index do |(_, rows), batch|
        statements = [rows.first.last]
        proof = GenAudit.verify(
          dir,
          "predicate#{index}_#{batch}.lean",
          (lines + statements).join("\n") + "\n"
        )

        rows.each do |event, _, _, predicate, _|
          event["predicate_check"] = proof["status"]
          event["predicate_certificate"] = proof["file"]
          event["predicate"] = predicate
        end
        results << proof
      end

      results
    end

    def audit_static(scan, chunk, observations, lines, dir, index)
      eligible = chunk.filter_map do |entry, tree, _|
        i = entry["proof_index"]
        next unless i.is_a?(Integer)
        next if observations[i] && !observations[i].empty?
        next unless entry["kind"] == "matcher_block"
        next unless entry["scope"] == "integer_block_body"
        next unless entry["status"] == "proved"
        body = MATCHER_BODIES[entry["method"]]
        next unless body
        next unless entry["arity"].is_a?(Integer) && (1..33).cover?(entry["arity"])
        next unless scan.matcher_nodes[i]
        next unless %w[ite not boolean interval].include?(tree.first)

        captures = (1...entry["arity"]).map do |j|
          GenSatisfy::LocalTerm.new([{"op" => "capture", "index" => j}, :int])
        end
        predicate = GenAutoMatcher.decode(
          scan.matcher_nodes[i], entry["name"], captures, entry["location"], body: body
        )
        statement = if predicate
          entry["arity"] == 1 ? theorem(entry, predicate, []) : universal_theorem(entry, predicate)
        end
        [entry, i, predicate, statement] if statement
      end

      results = []
      eligible.each do |entry, i, predicate, statement|
        proof = GenAudit.verify(
          dir,
          "staticPredicate#{index}_#{i}.lean",
          (lines + [statement]).join("\n") + "\n"
        )

        entry["static_predicate_check"] = proof["status"]
        entry["static_predicate_certificate"] = proof["file"]
        entry["static_predicate"] = predicate
        results << proof
      end

      results
    end

    def audit_universal(scan, checks, lines, dir, index)
      eligible = checks.filter_map do |event, _|
        i = event["proof_index"]
        next unless i.is_a?(Integer)

        entry = scan.proofs.fetch(i).first
        next unless entry["scope"] == "integer_block_body"
        body = MATCHER_BODIES[entry["method"]]
        next unless body && event["method"] == entry["method"] && event["instance_check"] == "proved"
        next unless entry["arity"].is_a?(Integer) && (2..33).cover?(entry["arity"])

        captures = (1...entry["arity"]).map do |j|
          GenSatisfy::LocalTerm.new([{"op" => "capture", "index" => j}, :int])
        end
        node = scan.matcher_nodes[i]
        predicate = GenAutoMatcher.decode(node, entry["name"], captures, entry["location"], body: body)
        statement = predicate && universal_theorem(entry, predicate)
        [event, i, predicate, statement] if statement
      end

      results = []
      grouped = eligible.group_by { |_, i, _, _| i }

      grouped.each do |i, rows|
        statement = rows.first.last
        proof = GenAudit.verify(
          dir,
          "universal#{index}_#{i}.lean",
          (lines + [statement]).join("\n") + "\n"
        )

        rows.each do |event, _, predicate, _|
          event["universal_check"] = proof["status"]
          event["universal_certificate"] = proof["file"]
          event["universal_predicate"] = predicate
        end
        results << proof
      end

      results
    end

    def theorem(entry, predicate, captures)
      return nil unless valid_matcher_entry?(entry) &&
                        captures.is_a?(Array) &&
                        captures.all? { |value| value.is_a?(Integer) } &&
                        entry["arity"] == captures.length + 1

      rendered = render(predicate, :bool, [256])
      return nil unless rendered

      params = captures.map { |value| "(#{value} : Int)" }
      args = params.empty? ? "" : " " + params.join(" ")
      proof_body(entry["proof_index"], "(bytecode#{entry["proof_index"]}#{args})", rendered)
    end

    def universal_theorem(entry, predicate)
      return nil unless valid_matcher_entry?(entry) &&
                        MATCHER_BODIES.key?(entry["method"]) &&
                        entry["arity"].is_a?(Integer) &&
                        (2..33).cover?(entry["arity"])

      index = entry["proof_index"]
      arity = entry["arity"]
      rendered = render(predicate, :bool, [256], arity - 1)
      return nil unless rendered

      params = ["(x : Int)"] + (1...arity).map { |i| "(x#{i} : Int)" }
      args = (1...arity).map { |i| " x#{i}" }.join
      proof_body(index, "(bytecode#{index}#{args})", rendered, params.join(" "), "predicateUniversal")
    end

    def proof_body(index, bytecode, rendered, params = "(x : Int)", name = "predicateBridge")
      [
        "theorem #{name}#{index} #{params} :",
        "    GenBranch.execute x #{bytecode} = some (.inr (.inl #{rendered})) := by",
        "  rw [translation#{index}]",
        "  have collapse (b : Bool) : (if b = true then (Sum.inr (Sum.inl true) : Sum Int (Sum Bool (List Nat))) else Sum.inr (Sum.inl false)) = Sum.inr (Sum.inl b) := by cases b <;> rfl",
        "  simp [source#{index}, GenBranch.denote, GenBranch.test, GenRuby.compile] <;> exact collapse _"
      ].join("\n")
    end

    def valid_matcher_entry?(entry)
      entry.is_a?(Hash) &&
        entry["kind"] == "matcher_block" &&
        entry["scope"] == "integer_block_body" &&
        entry["proof_index"].is_a?(Integer) &&
        entry["proof_index"] >= 0
    end

    def render(node, type, budget, count = 0)
      return nil unless budget.is_a?(Array) && budget.length == 1 &&
                        budget[0].is_a?(Integer) && budget[0] > 0

      budget[0] -= 1
      return nil unless node.is_a?(Hash)

      keys = node.keys
      return nil unless keys.all? { |key| key.is_a?(String) }

      if keys.sort == %w[index op] &&
         node["op"] == "capture" &&
         node["index"].is_a?(Integer) &&
         node["index"] >= 1 &&
         node["index"] <= count &&
         type == :int
        return "x#{node["index"]}"
      end

      if keys.sort == %w[name op] &&
         node["op"] == "var" &&
         node["name"] == "y" &&
         type == :int
        return "x"
      end

      if type == :bool && keys.sort == %w[op value] && node["op"] == "const"
        return "true" if node["value"].equal?(true)
        return "false" if node["value"].equal?(false)
        return nil
      end

      if keys.sort == %w[op value] &&
         node["op"] == "const" &&
         node["value"].is_a?(Integer) &&
         type == :int
        return "(#{node["value"]} : Int)"
      end

      return nil unless keys.sort == %w[args op]
      args = node["args"]
      return nil unless args.is_a?(Array)

      case node["op"]
      when "add", "sub", "mul"
        return nil unless type == :int && args.length == 2

        left = render(args[0], :int, budget, count)
        right = render(args[1], :int, budget, count)
        return nil unless left && right

        operator = { "add" => "+", "sub" => "-", "mul" => "*" }.fetch(node["op"])
        "(#{left} #{operator} #{right})"
      when "le", "lt", "eq"
        return nil unless type == :bool && args.length == 2

        left = render(args[0], :int, budget, count)
        right = render(args[1], :int, budget, count)
        return nil unless left && right

        operator = { "le" => "≤", "lt" => "<", "eq" => "=" }.fetch(node["op"])
        "(decide (#{left} #{operator} #{right}))"
      when "and", "or"
        return nil unless type == :bool && args.length == 2

        left = render(args[0], :bool, budget, count)
        right = render(args[1], :bool, budget, count)
        return nil unless left && right

        operator = node["op"] == "and" ? "&&" : "||"
        "(#{left} #{operator} #{right})"
      when "not"
        return nil unless type == :bool && args.length == 1

        value = render(args[0], :bool, budget, count)
        value && "(!#{value})"
      else
        nil
      end
    end
  end
end
