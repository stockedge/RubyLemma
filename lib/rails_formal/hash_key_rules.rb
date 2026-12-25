# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module HashKeyRules
    module_function

    def key?(value)
      value.is_a?(String) || (value.is_a?(Hash) && value["type"] == "symbol" && value["name"].is_a?(String))
    end

    def tagged_hash?(value)
      value.is_a?(Hash) && value["type"] == "hash" && value["entries"].is_a?(Array) &&
        value["entries"].all? { |entry| entry.is_a?(Hash) && key?(entry["key"]) }
    end

    def pair?(value)
      value.is_a?(Hash) && key?(value["key"]) && value.key?("value")
    end

    def keys_from(members)
      members.is_a?(Array) && !members.empty? && members.all? { |member| key?(member) } ? members : nil
    end

    def pairs_from(members)
      return unless members.is_a?(Array) && !members.empty?
      return unless members.all? { |member| tagged_hash?(member) && member["entries"].size == 1 && pair?(member["entries"].first) }

      members.map { |member| member["entries"].first }
    end

    def blank_constraint
      { "keys" => [], "pairs" => [], "values" => [],
        "excluded_keys" => [], "excluded_pairs" => [], "excluded_values" => [] }
    end

    def constraint(name, polarity, expected_members, expected_value)
      members = expected_members
      members = [expected_value] if members.nil? && !expected_value.nil?
      negated = polarity == "not_to" || name == "refute_includes"
      if negated
        if name == "have_key" && key?(expected_value)
          return blank_constraint.merge("excluded_keys" => [expected_value])
        end
        if name == "have_value" && expected_value.is_a?(Integer)
          return blank_constraint.merge("excluded_values" => [expected_value])
        end
        return unless %w[include refute_includes].include?(name)

        if (keys = keys_from(members))
          return blank_constraint.merge("excluded_keys" => keys)
        elsif (pairs = pairs_from(members))
          return blank_constraint.merge("excluded_pairs" => pairs)
        end
        return
      end
      return unless polarity == "to"
      if name == "have_key" && key?(expected_value)
        return blank_constraint.merge("keys" => [expected_value])
      end
      if name == "have_value" && expected_value.is_a?(Integer)
        return blank_constraint.merge("values" => [expected_value])
      end
      return unless %w[include assert_includes].include?(name)

      if (keys = keys_from(members))
        blank_constraint.merge("keys" => keys)
      elsif (pairs = pairs_from(members))
        blank_constraint.merge("pairs" => pairs)
      end
    end

    def has_key?(observed, key)
      tagged_hash?(observed) && observed["entries"].any? { |entry| entry["key"] == key }
    end

    def has_pair?(observed, pair)
      tagged_hash?(observed) && observed["entries"].any? { |entry| entry["key"] == pair["key"] && entry["value"] == pair["value"] }
    end

    def has_value?(observed, value)
      tagged_hash?(observed) && observed["entries"].any? { |entry| entry["value"] == value }
    end

    def accepts?(keys, pairs, observed, values = [], excluded_keys = [], excluded_pairs = [], excluded_values = [])
      tagged_hash?(observed) &&
        Array(keys).all? { |key| has_key?(observed, key) } &&
        Array(pairs).all? { |pair| has_pair?(observed, pair) } &&
        Array(values).all? { |value| has_value?(observed, value) } &&
        Array(excluded_keys).none? { |key| has_key?(observed, key) } &&
        Array(excluded_pairs).none? { |pair| has_pair?(observed, pair) } &&
        Array(excluded_values).none? { |value| has_value?(observed, value) }
    end

    def accepts_row?(row, observed)
      accepts?(row["keys"], row["pairs"], observed, row["values"],
               row["excluded_keys"], row["excluded_pairs"], row["excluded_values"])
    end

    def integer_pairs?(pairs, observed)
      Array(pairs).all? { |pair| pair["value"].is_a?(Integer) } &&
        tagged_hash?(observed) && Array(pairs).all? { |pair| has_pair?(observed, pair) && pair["value"].is_a?(Integer) }
    end

    def integer_excluded_pairs?(pairs)
      Array(pairs).all? { |pair| pair["value"].is_a?(Integer) }
    end

    def tagged_hash(entries)
      { "type" => "hash", "entries" => entries }
    end

    def extra_key(keys)
      used = keys.map { |key| key.is_a?(Hash) ? key["name"] : key }
      name = "extra"
      name = "#{name}_" while used.include?(name)
      { "type" => "symbol", "name" => name }
    end

    def minimal_hash(keys, pairs, observed, values = [], excluded_keys = [], excluded_values = [])
      entries = []
      Array(pairs).each { |pair| entries << { "key" => pair["key"], "value" => pair["value"] } }
      Array(keys).each do |key|
        next if entries.any? { |entry| entry["key"] == key }

        found = tagged_hash?(observed) ? observed["entries"].find { |entry| entry["key"] == key } : nil
        entries << { "key" => key, "value" => found ? found["value"] : 0 }
      end
      Array(values).each do |value|
        next if entries.any? { |entry| entry["value"] == value }

        found = tagged_hash?(observed) ? observed["entries"].find { |entry| entry["value"] == value } : nil
        if found && entries.none? { |entry| entry["key"] == found["key"] }
          entries << found
        else
          entries << { "key" => extra_key(entries.map { |entry| entry["key"] }), "value" => value }
        end
      end
      entries.reject! { |entry| Array(excluded_keys).include?(entry["key"]) || Array(excluded_values).include?(entry["value"]) }
      tagged_hash(entries)
    end

    def witnesses(row)
      keys = Array(row["keys"])
      pairs = Array(row["pairs"])
      values = Array(row["values"])
      observed = row["observed"]
      first = accepts_row?(row, observed) ? observed : minimal_hash(keys, pairs, observed, values, row["excluded_keys"], row["excluded_values"])
      second = minimal_hash(keys, pairs, observed, values, row["excluded_keys"], row["excluded_values"])
      if second == first
        used = keys + pairs.map { |pair| pair["key"] } + Array(row["excluded_keys"]) + second["entries"].map { |entry| entry["key"] }
        extra = extra_key(used)
        extra_value = Array(row["excluded_values"]).include?(0) ? 1 : 0
        second = tagged_hash(second["entries"] + [{ "key" => extra, "value" => extra_value }])
      end
      [first, second]
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_inputs_only" }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        keys = Array(row["keys"])
        pairs = Array(row["pairs"])
        values = Array(row["values"])
        excluded_keys = Array(row["excluded_keys"])
        excluded_pairs = Array(row["excluded_pairs"])
        excluded_values = Array(row["excluded_values"])
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          (keys.any? || pairs.any? || values.any? || excluded_keys.any? || excluded_pairs.any? || excluded_values.any?) &&
          keys.all? { |key| key?(key) } && excluded_keys.all? { |key| key?(key) } &&
          pairs.all? { |pair| pair?(pair) } && excluded_pairs.all? { |pair| pair?(pair) } &&
          values.all?(Integer) && excluded_values.all?(Integer) && tagged_hash?(row["observed"]) && row["polarity"] == "to" &&
          accepts_row?(row, row["observed"]) &&
          (pairs.empty? || integer_pairs?(pairs, row["observed"])) &&
          integer_excluded_pairs?(excluded_pairs)
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1

        keys = group.flat_map { |row| Array(row["keys"]) }.uniq
        pairs = group.flat_map { |row| Array(row["pairs"]) }.uniq
        values = group.flat_map { |row| Array(row["values"]) }.uniq
        excluded_keys = group.flat_map { |row| Array(row["excluded_keys"]) }.uniq
        excluded_pairs = group.flat_map { |row| Array(row["excluded_pairs"]) }.uniq
        excluded_values = group.flat_map { |row| Array(row["excluded_values"]) }.uniq
        merged = { "keys" => keys, "pairs" => pairs, "values" => values, "excluded_keys" => excluded_keys,
                   "excluded_pairs" => excluded_pairs, "excluded_values" => excluded_values, "observed" => observed.first }
        if (keys & excluded_keys).any? || (values & excluded_values).any?
          return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group)
        end
        return result.merge("status" => "unsupported_input") unless accepts_row?(merged, observed.first)

        merged.merge("input" => input)
      end
      left, right = constraints.map { |row| witnesses(row) }.transpose
      candidates = [left, right].map do |outputs|
        id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
        { "candidate_id" => id, "outputs" => outputs, "evidence_ids" => rows.map { |row| row["evidence_id"] },
          "normative_approved" => false }
      end
      result.merge("status" => "candidates_generated", "constraints" => constraints, "candidates" => candidates,
                   "surviving_candidate_ids" => candidates.map { |c| c["candidate_id"] })
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && artifact.fetch("constraints").any? { |row| row["input"] == input }
    end

    def evaluators(artifact)
      return [] unless artifact && artifact["status"] == "candidates_generated"

      inputs = artifact.fetch("constraints").map { |row| row["input"] }
      artifact.fetch("candidates").map do |candidate|
        table = inputs.zip(candidate.fetch("outputs")).to_h
        { "id" => candidate["candidate_id"], "evidence_ids" => candidate["evidence_ids"], "eval" => ->(input) { table.fetch(input) } }
      end
    end

    def distinguish(artifact)
      a, b = evaluators(artifact)
      return { "status" => "no_candidates_to_distinguish" } unless b

      row = artifact.fetch("constraints").find { |item| witnesses(item).uniq.size > 1 }
      input = row.fetch("input")
      { "status" => "distinguishing_input_found", "distinguishing_input" => input,
        "candidate_a_id" => a["id"], "candidate_b_id" => b["id"],
        "output_a" => a["eval"].call(input), "output_b" => b["eval"].call(input) }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def holds?(constraint_row, observed)
      accepts_row?(constraint_row, observed)
    end

    def lean_key(value)
      if value.is_a?(Hash)
        "HashKey.symbol #{value['name'].inspect}"
      else
        "HashKey.string #{value.inspect}"
      end
    end

    def lean_keys(keys)
      "[#{Array(keys).map { |key| lean_key(key) }.join(', ')}]"
    end

    def observed_keys(observed)
      tagged_hash?(observed) ? observed["entries"].map { |entry| entry["key"] } : []
    end

    def observed_pairs(observed)
      return [] unless tagged_hash?(observed)

      observed["entries"].select { |entry| entry["value"].is_a?(Integer) }
    end

    def lean_pairs(pairs)
      items = Array(pairs).map { |pair| "(#{lean_key(pair['key'])}, #{pair['value']})" }
      "[#{items.join(', ')}]"
    end

    def lean_ints(values)
      "[#{Array(values).join(', ')}]"
    end

    def observed_values(observed)
      return [] unless tagged_hash?(observed)

      observed["entries"].map { |entry| entry["value"] }.select { |value| value.is_a?(Integer) }
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      needs_keys = constraints.any? { |row| Array(row["keys"]).any? || Array(row["excluded_keys"]).any? }
      needs_pairs = constraints.any? { |row| Array(row["pairs"]).any? || Array(row["excluded_pairs"]).any? }
      needs_values = constraints.any? { |row| Array(row["values"]).any? || Array(row["excluded_values"]).any? }
      constraints.reverse_each do |row|
        tests = names.zip(row["input"]).map { |name, value| "(#{name} == (#{value}))" }
        checks = []
        checks << "containsKeys #{lean_keys(row['keys'])} keys" unless Array(row["keys"]).empty?
        checks << "containsPairs #{lean_pairs(row['pairs'])} pairs" unless Array(row["pairs"]).empty?
        checks << "containsValues #{lean_ints(row['values'])} values" unless Array(row["values"]).empty?
        checks << "excludesKeys #{lean_keys(row['excluded_keys'])} keys" unless Array(row["excluded_keys"]).empty?
        checks << "excludesPairs #{lean_pairs(row['excluded_pairs'])} pairs" unless Array(row["excluded_pairs"]).empty?
        checks << "excludesValues #{lean_ints(row['excluded_values'])} values" unless Array(row["excluded_values"]).empty?
        body = "if #{tests.join(' && ')} then #{checks.join(' && ')} else #{body}"
      end
      lines = [
        "inductive HashKey where",
        "  | symbol (name : String)",
        "  | string (name : String)",
        "  deriving DecidableEq, BEq, Repr",
        "def memKey (x : HashKey) : List HashKey → Bool",
        "  | [] => false",
        "  | y :: ys => x == y || memKey x ys",
        "def containsKeys (need observed : List HashKey) : Bool :=",
        "  need.all (fun x => memKey x observed)",
        "def excludesKeys (need observed : List HashKey) : Bool :=",
        "  need.all (fun x => !(memKey x observed))",
        "def memPair (x : HashKey × Int) : List (HashKey × Int) → Bool",
        "  | [] => false",
        "  | y :: ys => x == y || memPair x ys",
        "def containsPairs (need observed : List (HashKey × Int)) : Bool :=",
        "  need.all (fun x => memPair x observed)",
        "def excludesPairs (need observed : List (HashKey × Int)) : Bool :=",
        "  need.all (fun x => !(memPair x observed))",
        "def memValue (x : Int) : List Int → Bool",
        "  | [] => false",
        "  | y :: ys => x == y || memValue x ys",
        "def containsValues (need observed : List Int) : Bool :=",
        "  need.all (fun x => memValue x observed)",
        "def excludesValues (need observed : List Int) : Bool :=",
        "  need.all (fun x => !(memValue x observed))",
        "def accepts_output #{params} (#{needs_keys ? 'keys' : '_keys'} : List HashKey) (#{needs_pairs ? 'pairs' : '_pairs'} : List (HashKey × Int)) (#{needs_values ? 'values' : '_values'} : List Int) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        unless Array(row["keys"]).empty?
          lines << "theorem constraint_keys_#{index} : containsKeys #{lean_keys(row['keys'])} #{lean_keys(observed_keys(row['observed']))} = true := by decide"
          missing = observed_keys(row["observed"]).reject { |key| row["keys"].include?(key) }
          lines << "theorem missing_key_#{index} : containsKeys #{lean_keys(row['keys'])} #{lean_keys(missing)} = false := by decide"
          string_key = row["keys"].find { |key| key.is_a?(Hash) }
          if string_key
            lines << "theorem string_key_#{index} : containsKeys [HashKey.string #{string_key['name'].inspect}] #{lean_keys(observed_keys(row['observed']))} = false := by decide"
          end
          lines << "#print axioms constraint_keys_#{index}"
        end
        unless Array(row["pairs"]).empty?
          lines << "theorem constraint_pairs_#{index} : containsPairs #{lean_pairs(row['pairs'])} #{lean_pairs(observed_pairs(row['observed']))} = true := by decide"
          wrong = row["pairs"].map { |pair| { "key" => pair["key"], "value" => pair["value"] + 1 } }
          lines << "theorem wrong_pair_#{index} : containsPairs #{lean_pairs(wrong)} #{lean_pairs(observed_pairs(row['observed']))} = false := by decide"
          lines << "#print axioms constraint_pairs_#{index}"
        end
        unless Array(row["values"]).empty?
          lines << "theorem constraint_values_#{index} : containsValues #{lean_ints(row['values'])} #{lean_ints(observed_values(row['observed']))} = true := by decide"
          missing = observed_values(row["observed"]).reject { |value| row["values"].include?(value) }
          lines << "theorem missing_value_#{index} : containsValues #{lean_ints(row['values'])} #{lean_ints(missing)} = false := by decide"
          lines << "#print axioms constraint_values_#{index}"
        end
        unless Array(row["excluded_keys"]).empty?
          lines << "theorem constraint_excluded_keys_#{index} : excludesKeys #{lean_keys(row['excluded_keys'])} #{lean_keys(observed_keys(row['observed']))} = true := by decide"
          lines << "theorem present_excluded_key_#{index} : excludesKeys #{lean_keys(row['excluded_keys'])} #{lean_keys(row['excluded_keys'])} = false := by decide"
          string_key = row["excluded_keys"].find { |key| key.is_a?(String) }
          if string_key
            lines << "theorem excluded_string_key_#{index} : excludesKeys [HashKey.string #{string_key.inspect}] #{lean_keys(observed_keys(row['observed']))} = true := by decide"
          end
          lines << "#print axioms constraint_excluded_keys_#{index}"
        end
        unless Array(row["excluded_pairs"]).empty?
          lines << "theorem constraint_excluded_pairs_#{index} : excludesPairs #{lean_pairs(row['excluded_pairs'])} #{lean_pairs(observed_pairs(row['observed']))} = true := by decide"
          lines << "theorem present_excluded_pair_#{index} : excludesPairs #{lean_pairs(row['excluded_pairs'])} #{lean_pairs(row['excluded_pairs'])} = false := by decide"
          lines << "#print axioms constraint_excluded_pairs_#{index}"
        end
        unless Array(row["excluded_values"]).empty?
          lines << "theorem constraint_excluded_values_#{index} : excludesValues #{lean_ints(row['excluded_values'])} #{lean_ints(observed_values(row['observed']))} = true := by decide"
          lines << "theorem present_excluded_value_#{index} : excludesValues #{lean_ints(row['excluded_values'])} #{lean_ints(row['excluded_values'])} = false := by decide"
          lines << "#print axioms constraint_excluded_values_#{index}"
        end
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          unless Array(row["keys"]).empty?
            lines << "theorem hash_keys_#{i}_#{k} : containsKeys #{lean_keys(row['keys'])} #{lean_keys(observed_keys(outputs[k]))} = true := by decide"
            lines << "#print axioms hash_keys_#{i}_#{k}"
          end
          unless Array(row["pairs"]).empty?
            lines << "theorem hash_pairs_#{i}_#{k} : containsPairs #{lean_pairs(row['pairs'])} #{lean_pairs(observed_pairs(outputs[k]))} = true := by decide"
            lines << "#print axioms hash_pairs_#{i}_#{k}"
          end
          unless Array(row["values"]).empty?
            lines << "theorem hash_values_#{i}_#{k} : containsValues #{lean_ints(row['values'])} #{lean_ints(observed_values(outputs[k]))} = true := by decide"
            lines << "#print axioms hash_values_#{i}_#{k}"
          end
          unless Array(row["excluded_keys"]).empty?
            lines << "theorem hash_excluded_keys_#{i}_#{k} : excludesKeys #{lean_keys(row['excluded_keys'])} #{lean_keys(observed_keys(outputs[k]))} = true := by decide"
            lines << "#print axioms hash_excluded_keys_#{i}_#{k}"
          end
          unless Array(row["excluded_pairs"]).empty?
            lines << "theorem hash_excluded_pairs_#{i}_#{k} : excludesPairs #{lean_pairs(row['excluded_pairs'])} #{lean_pairs(observed_pairs(outputs[k]))} = true := by decide"
            lines << "#print axioms hash_excluded_pairs_#{i}_#{k}"
          end
          unless Array(row["excluded_values"]).empty?
            lines << "theorem hash_excluded_values_#{i}_#{k} : excludesValues #{lean_ints(row['excluded_values'])} #{lean_ints(observed_values(outputs[k]))} = true := by decide"
            lines << "#print axioms hash_excluded_values_#{i}_#{k}"
          end
        end
      end
      if artifact["candidates"].size > 1
        found = distinguish(artifact)
        lines << "theorem candidates_differ : #{JSON.generate(found['output_a']).inspect} ≠ #{JSON.generate(found['output_b']).inspect} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
