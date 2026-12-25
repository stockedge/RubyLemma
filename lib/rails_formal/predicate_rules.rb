# frozen_string_literal: true

require "digest"
require "json"
require_relative "rspec_expectation_extractor"

module RailsFormal
  module PredicateRules
    module_function

    def type(value)
      case value
      when true, false then "boolean"
      when Integer then "integer"
      when String then "string"
      end
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && input.map { |value| type(value) } == artifact.fetch("argument_types")
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "target" => target, "domain" => domain, "candidates" => [],
                 "training_examples_checked" => [], "normative_approved" => false }
      return result.merge("status" => "missing_example") if rows.empty?

      types = Array(rows.first["input"]).map { |value| type(value) }
      result["argument_types"] = types
      valid = types.any? && !types.include?(nil) && rows.all? do |row|
        applicable?(result, row["input"]) && type(row["output"]) == "boolean" && row["polarity"] == "to"
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      groups = rows.group_by { |row| row["input"] }
      conflict = groups.values.find { |group| group.map { |row| row["output"] }.uniq.size > 1 }
      return result.merge("status" => "contradictory_expectations", "contradiction_subset" => conflict) if conflict
      return result.merge("status" => "insufficient_evidence") if rows.map { |row| row["output"] }.uniq.size == 1

      unique = groups.values.map(&:first)
      trees = []
      options = single_tests(unique, types)
      if options.empty?
        options = [false, true].repeated_permutation(2).map do |reverse, upper|
          fit(unique, types, reverse, upper)
        end
        scope = "greedy_gini_argument_order_and_gap_endpoints"
      else
        scope = "single_tests_with_gap_endpoints"
      end
      options = complete_unobserved_boolean_branches(options, unique, types)
      options.each do |tree|
        next if trees.any? { |other| !difference(tree, other, types) }

        trees << tree
      end
      candidates = trees.map do |tree|
        raise "inconsistent predicate" unless rows.all? { |row| evaluate(tree, row["input"]) == row["output"] }

        { "candidate_id" => Digest::SHA256.hexdigest(JSON.generate([target, types, tree])),
          "tree" => tree, "postcondition_expr" => expression(tree),
          "evidence_ids" => rows.map { |r| r["evidence_id"] }.uniq, "normative_approved" => false }
      end
      result.merge("status" => "candidates_generated", "candidates" => candidates,
                   "search_scope" => scope,
                   "ambiguity" => ambiguity(candidates, types),
                   "surviving_candidate_ids" => candidates.map { |candidate| candidate["candidate_id"] })
    end

    # Report a typed tree disagreement only after Lean checks the witness.
    # The tree partitioner is exact for the supported boolean, integer, and
    # string tests. A no-witness result is promoted only after Lean proves
    # equivalence over the complete Boolean/integer input domain.
    def ambiguity(candidates, types, repo_root: File.expand_path("../..", __dir__))
      key = Digest::SHA256.hexdigest(JSON.generate([types, candidates]))
      @ambiguity_cache ||= {}
      cached = @ambiguity_cache[key]
      return JSON.parse(JSON.generate(cached)) if cached

      result = compute_ambiguity(candidates, types, repo_root: repo_root)
      @ambiguity_cache[key] = result
      JSON.parse(JSON.generate(result))
    rescue TypeError, JSON::GeneratorError, JSON::ParserError
      compute_ambiguity(candidates, types, repo_root: repo_root)
    end

    def compute_ambiguity(candidates, types, repo_root: File.expand_path("../..", __dir__))
      rows = Array(candidates)
      return { "status" => "no_candidates", "scope" => "generated_candidate_set" } if rows.empty?
      return { "status" => "single_candidate", "scope" => "generated_candidate_set" } if rows.length == 1
      return { "status" => "unknown", "scope" => "generated_candidate_set",
               "reason" => "unsupported_argument_types" } unless Array(types).any? &&
                                                                  Array(types).all? { |type| %w[boolean integer string].include?(type) }

      pair = nil
      witness = nil
      rows.each_index do |left|
        ((left + 1)...rows.length).each do |right|
          witness = difference(rows[left].fetch("tree"), rows[right].fetch("tree"), types)
          if witness
            pair = [left, right]
            break
          end
        end
        break if witness
      end
      return equivalent_candidate_ambiguity(rows, types, repo_root) unless witness

      pair_rows = pair.map { |index| rows.fetch(index) }
      source = lean_source("status" => "candidates_generated", "argument_types" => types, "candidates" => pair_rows,
                           "training_examples_checked" => [])
      stdout, stderr, process, timed_out = RSpecExpectationExtractor.capture_runtime(
        {}, "lake", "env", "lean", "--stdin", stdin_data: source, chdir: repo_root
      )
      return { "status" => "unknown", "scope" => "generated_candidate_set",
               "reason" => "lean_witness_check_timed_out", "timed_out" => true,
               "witness_input" => witness,
               "lean_verification" => { "status" => "unknown", "timed_out" => true,
                                        "command" => "lake env lean --stdin",
                                        "source_sha256" => Digest::SHA256.hexdigest(source),
                                        "lean_source" => source, "stdout" => stdout, "stderr" => stderr } } if timed_out
      theorem_reported = stdout.include?("'candidates_differ' does not depend on any axioms") ||
                         stdout.match?(/'candidates_differ' depends on axioms: \[[^\]]*\]/)
      allowed = stdout[/'candidates_differ' depends on axioms: \[([^\]]*)\]/, 1].to_s
                     .split(", ").reject(&:empty?) - %w[propext Classical.choice Quot.sound]
      checked = process.success? && theorem_reported && allowed.empty?
      { "status" => checked ? "ambiguous" : "unknown", "scope" => "generated_candidate_set",
        "reason" => checked ? nil : "lean_witness_check_failed", "witness_input" => witness,
        "candidate_ids" => rows.map { |candidate| candidate.fetch("candidate_id") },
        "candidate_outputs" => rows.to_h do |candidate|
          [candidate.fetch("candidate_id"), evaluate(candidate.fetch("tree"), witness)]
        end,
        "decision_method" => "typed_tree_partition", "decision_scope" => "supported_argument_types",
        "lean_verification" => { "status" => checked ? "lean_checked" : "lean_check_failed",
                                 "command" => "lake env lean --stdin",
                                 "source_sha256" => Digest::SHA256.hexdigest(source),
                                 "lean_source" => source,
                                 "theorem_names" => ["candidates_differ"], "forbidden_axioms" => allowed,
                                 "stdout" => stdout, "stderr" => stderr,
                                 "exit_code" => process.exitstatus } }
    rescue KeyError, TypeError, NoMethodError, SystemCallError, ArgumentError => error
      { "status" => "unknown", "scope" => "generated_candidate_set",
        "reason" => "ambiguity_verification_failed", "error_class" => error.class.name }
    end

    def equivalent_candidate_ambiguity(candidates, types, repo_root)
      return { "status" => "unknown", "scope" => "generated_candidate_set",
               "reason" => "equivalence_proof_unsupported_types" } unless types.all? { |type| %w[boolean integer string].include?(type) }

      source, theorem_names = equivalence_lean_source(candidates, types)
      stdout, stderr, process, timed_out = RSpecExpectationExtractor.capture_runtime(
        {}, "lake", "env", "lean", "--stdin", stdin_data: source, chdir: repo_root
      )
      proof = { "status" => "unknown", "command" => "lake env lean --stdin",
                "source_sha256" => Digest::SHA256.hexdigest(source), "lean_source" => source,
                "theorem_names" => theorem_names, "stdout" => stdout, "stderr" => stderr,
                "exit_code" => timed_out ? nil : process.exitstatus, "timed_out" => timed_out }
      return { "status" => "unknown", "scope" => "generated_candidate_set",
               "reason" => timed_out ? "lean_equivalence_check_timed_out" : "lean_equivalence_check_failed",
               "lean_verification" => proof } if timed_out || !process.success?

      reports = theorem_names.to_h do |theorem|
        qualified = "Rails.GeneratedPredicateEquivalence.#{theorem}"
        match = stdout.match(/'#{Regexp.escape(qualified)}' depends on axioms: \[([^\]]*)\]/)
        axioms = if match
                   match[1].split(", ").reject(&:empty?)
                 elsif stdout.include?("'#{qualified}' does not depend on any axioms")
                   []
                 end
        [theorem, axioms]
      end
      forbidden = reports.values.compact.flatten.uniq - %w[propext Classical.choice Quot.sound]
      checked = reports.values.none?(&:nil?) && forbidden.empty?
      proof.merge!("status" => checked ? "lean_checked" : "lean_check_failed",
                   "axiom_dependencies" => reports, "forbidden_axioms" => forbidden)
      { "status" => checked ? "no_critical_point_disagreement" : "unknown",
        "scope" => "generated_candidate_set", "decision_method" => "typed_tree_equivalence",
        "decision_scope" => "all_supported_inputs", "decision_complete" => checked,
        "global_equivalence_proved" => checked, "argument_types" => types,
        "candidate_ids" => candidates.map { |candidate| candidate.fetch("candidate_id") },
        "candidate_trees" => candidates.map do |candidate|
          { "candidate_id" => candidate.fetch("candidate_id"), "tree" => candidate.fetch("tree") }
        end,
        "total_candidate_pairs" => (candidates.length * (candidates.length - 1)) / 2,
        "lean_verification" => proof }
    end

    def equivalence_lean_source(candidates, types)
      lean_types = { "boolean" => "Bool", "integer" => "Int", "string" => "String" }
      parameters = types.each_with_index.map { |type, index| "(x#{index + 1} : #{lean_types.fetch(type)})" }
      arguments = types.each_index.map { |index| "x#{index + 1}" }
      lines = ["import Lean.Elab.Tactic.Omega", "set_option autoImplicit false", "",
               "namespace Rails.GeneratedPredicateEquivalence", ""]
      candidates.each_with_index do |candidate, index|
        lines << "def candidate_#{index} #{parameters.join(' ')} : Bool := #{expression(candidate.fetch('tree'))}"
      end
      theorem_names = []
      (1...candidates.length).each do |right|
        theorem = "pair_0_#{right}_equivalent"
        theorem_names << theorem
        quantified = "∀ #{parameters.join(' ')}"
        args = arguments.join(" ")
        lines << "theorem #{theorem} : #{quantified}, candidate_0 #{args} = candidate_#{right} #{args} := by"
        lines << "  intro #{arguments.join(' ')}"
        boolean_args = types.each_index.select { |index| types[index] == "boolean" }
        string_tests = candidates.flat_map { |candidate| string_tree_tests(candidate.fetch("tree"), types) }.uniq
        tactics = boolean_args.map { |index| "cases x#{index + 1}" }
        string_tests.each_with_index do |(index, literal), test_index|
          tactics << "by_cases h_string_#{test_index} : x#{index + 1} = #{literal(literal)}"
        end
        simplify = "simp_all [candidate_0, candidate_#{right}]"
        tactics << simplify
        tactics << "omega"
        lines << "  #{tactics.join(' <;> ')}"
        lines << "#print axioms #{theorem}"
      end
      lines.concat(["", "end Rails.GeneratedPredicateEquivalence", ""])
      [lines.join("\n"), theorem_names]
    end

    def string_tree_tests(tree, types)
      return [] unless tree.is_a?(Hash)

      index = tree.fetch("index")
      tests = if types[index] == "string" && tree["cut"].is_a?(String)
                [[index, tree.fetch("cut")]]
              else
                []
              end
      tests + string_tree_tests(tree.fetch("yes"), types) + string_tree_tests(tree.fetch("no"), types)
    end

    def impurity(rows)
      positives = rows.count { |r| r["output"] }
      Rational(positives * (rows.length - positives), rows.length)
    end

    def splits_for(rows, types, upper)
      splits = types.each_index.flat_map do |i|
        values = rows.map { |r| r["input"][i] }.uniq
        next [] if values.size < 2
        next [[i, nil]] if types[i] == "boolean"

        next values.sort.map { |label| [i, label] } if types[i] == "string"

        values.sort.each_cons(2).map { |a, b| [i, upper ? b - 1 : a] }
      end
      integers = types.each_index.select { |i| types[i] == "integer" }
      integers.permutation(2) do |left, right|
        cut = { "argument" => right }
        results = rows.map { |row| test(row["input"], left, cut) }
        splits << [left, cut] if results.any? && !results.all?
      end
      splits
    end

    def single_tests(rows, types)
      splits = splits_for(rows, types, false) | splits_for(rows, types, true)
      splits.filter_map do |index, cut|
        yes = test(rows.first["input"], index, cut) ? rows.first["output"] : !rows.first["output"]
        next unless rows.all? { |row| (test(row["input"], index, cut) == yes) == row["output"] }

        { "index" => index, "cut" => cut, "yes" => yes, "no" => !yes }
      end
    end

    # A Boolean input seen with only one value leaves behavior on the other
    # branch unconstrained. Keep both constant completions as explicit
    # hypotheses so runtime holdout evidence can distinguish them.
    def complete_unobserved_boolean_branches(trees, rows, types)
      types.each_index.reduce(trees) do |hypotheses, index|
        next hypotheses unless types[index] == "boolean"

        observed = rows.map { |row| row.fetch("input").fetch(index) }.uniq
        next hypotheses unless observed.length == 1

        known = observed.first
        hypotheses.flat_map do |tree|
          [false, true].map do |unobserved_output|
            known ? { "index" => index, "cut" => nil, "yes" => tree, "no" => unobserved_output } :
              { "index" => index, "cut" => nil, "yes" => unobserved_output, "no" => tree }
          end
        end
      end
    end

    def fit(rows, types, reverse, upper)
      return rows.first["output"] if rows.all? { |row| row["output"] == rows.first["output"] }

      splits = splits_for(rows, types, upper)
      splits.reverse! if reverse
      i, cut = splits.min_by do |index, threshold|
        rows.partition { |row| test(row["input"], index, threshold) }.sum { |group| impurity(group) }
      end
      yes, no = rows.partition { |row| test(row["input"], i, cut) }
      { "index" => i, "cut" => cut, "yes" => fit(yes, types, reverse, upper), "no" => fit(no, types, reverse, upper) }
    end

    def test(input, index, cut)
      value = input.fetch(index)
      return value <= input.fetch(cut.fetch("argument")) if cut.is_a?(Hash)
      return value if cut.nil?

      cut.is_a?(String) ? value == cut : value <= cut
    end

    def evaluate(tree, input)
      while tree.is_a?(Hash)
        tree = tree.fetch(test(input, tree["index"], tree["cut"]) ? "yes" : "no")
      end
      tree
    end

    def literal(value)
      return "(#{value})" unless value.is_a?(String)

      '"' + value.gsub(/[\x00-\x1f"\\]/) { |char| format('\\u%04x', char.ord) } + '"'
    end

    def expression(tree)
      return tree.to_s unless tree.is_a?(Hash)

      condition = "x#{tree['index'] + 1}"
      cut = tree["cut"]
      case cut
      when Hash then condition += " <= x#{cut.fetch('argument') + 1}"
      when String then condition += " == " + literal(cut)
      when Integer then condition += " <= " + literal(cut)
      end
      "(if #{condition} then #{expression(tree['yes'])} else #{expression(tree['no'])})"
    end

    def fresh_label(labels)
      label = ""
      label += "_" while labels.include?(label)
      label
    end

    # Only categorical domains need enumeration. Integer paths use difference constraints.
    def representatives(types, trees)
      cuts = types.map { [] }
      until trees.empty?
        node = trees.pop
        next unless node.is_a?(Hash)

        cuts[node["index"]] << node["cut"] if node["cut"].is_a?(String)
        trees.push(node["yes"], node["no"])
      end
      types.map.with_index do |type, i|
        values = cuts[i].uniq
        case type
        when "boolean" then [false, true]
        when "string" then values + [fresh_label(values)]
        when "integer" then []
        end
      end
    end

    # Edge (u, v, w) means x[v] <= x[u] + w. The last vertex is the
    # reference for constants. A negative cycle makes a path infeasible.
    def integer_witness(size, edges)
      values = Array.new(size + 1, 0)
      (size + 1).times do
        changed = false
        edges.each do |u, v, weight|
          limit = values[u] + weight
          next if values[v] <= limit

          values[v] = limit
          changed = true
        end
        return values.take(size).map { |v| v - values.last } unless changed
      end
      nil
    end

    def difference(a, b, types, domains = nil, edges = [])
      domains ||= representatives(types, [a, b])
      unless a.is_a?(Hash)
        return difference(b, a, types, domains, edges) if b.is_a?(Hash)
        return if a == b

        values = integer_witness(types.size, edges)
        return unless values

        return types.each_index.map { |i| types[i] == "integer" ? values[i] : domains[i].first }
      end

      index = a.fetch("index")
      cut = a["cut"]
      if types[index] == "integer"
        right, offset = cut.is_a?(Hash) ? [cut.fetch("argument"), 0] : [types.size, cut]
        yes = edges + [[right, index, offset]]
        no = edges + [[index, right, -offset - 1]]
        return difference(a.fetch("yes"), b, types, domains, yes) ||
               difference(a.fetch("no"), b, types, domains, no)
      end

      groups = domains[index].partition { |value| cut.nil? ? value : value == cut }
      %w[yes no].zip(groups).each do |branch, values|
        next if values.empty?

        narrowed = domains.dup
        narrowed[index] = values
        found = difference(a.fetch(branch), b, types, narrowed, edges)
        return found if found
      end
      nil
    end

    def replay_inputs(artifact, random, trials)
      types = artifact.fetch("argument_types")
      rows = artifact.fetch("training_examples_checked")
      labels = types.map.with_index do |type, i|
        next unless type == "string"

        values = rows.map { |row| row["input"][i] }.uniq
        values + [fresh_label(values)]
      end
      probes = rows.flat_map do |row|
        input = row.fetch("input")
        input.each_index.flat_map do |i|
          values = case types[i]
                   when "boolean" then [!input[i]]
                   when "string" then labels[i]
                   when "integer"
                     input.grep(Integer).uniq.flat_map { |bound| [bound - 1, bound, bound + 1] }.uniq
                   end
          values.map { |value| input.dup.tap { |point| point[i] = value } }
        end
      end
      probes + Array.new(trials) do
        types.map.with_index do |type, i|
          case type
          when "boolean" then random.rand(2).zero?
          when "integer" then random.rand(-1000..1000)
          when "string" then labels[i].sample(random: random)
          end
        end
      end
    end

    def evaluators(artifact)
      return [] unless artifact && artifact["status"] == "candidates_generated"

      artifact.fetch("candidates").map do |row|
        { "id" => row["candidate_id"], "evidence_ids" => row["evidence_ids"],
          "eval" => ->(input) { evaluate(row.fetch("tree"), input) } }
      end
    end

    def distinguish(artifact)
      candidates = evaluators(artifact)
      result = { "schema_version" => 1, "kind" => "rails_formal_distinguishing_input",
                 "surviving_candidate_ids" => candidates.map { |c| c["id"] } }
      return result.merge("status" => "no_candidates_to_distinguish") if candidates.size < 2

      a, b = artifact.fetch("candidates")
      input = difference(a["tree"], b["tree"], artifact["argument_types"])
      result.merge("status" => "distinguishing_input_found", "distinguishing_input" => input,
                   "candidate_a_id" => a["candidate_id"], "candidate_b_id" => b["candidate_id"],
                   "output_a" => evaluate(a["tree"], input), "output_b" => evaluate(b["tree"], input))
    end

    def lean_source(artifact)
      lean_types = { "integer" => "Int", "boolean" => "Bool", "string" => "String" }
      params = artifact.fetch("argument_types").map.with_index do |type, i|
        "(x#{i + 1} : #{lean_types.fetch(type)})"
      end
      source = []
      artifact.fetch("candidates").each_with_index do |candidate, i|
        source << "def candidate_#{i} #{params.join(' ')} : Bool := #{expression(candidate.fetch('tree'))}"
        artifact.fetch("training_examples_checked").each_with_index do |row, j|
          args = row["input"].map { |value| literal(value) }.join(" ")
          name = "candidate_#{i}_row_#{j}"
          source << "theorem #{name} : candidate_#{i} #{args} = #{row['output']} := by decide"
          source << "#print axioms #{name}"
        end
      end
      if artifact["candidates"].size > 1
        args = distinguish(artifact).fetch("distinguishing_input").map { |v| literal(v) }.join(" ")
        source << "theorem candidates_differ : candidate_0 #{args} ≠ candidate_1 #{args} := by decide"
        source << "#print axioms candidates_differ"
      end
      source.join("\n") + "\n"
    end
  end
end
