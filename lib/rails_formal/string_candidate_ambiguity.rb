# frozen_string_literal: true

require "digest"
require "json"
require_relative "rspec_expectation_extractor"

module RailsFormal
  module StringCandidateAmbiguity
    module_function

    LEAN_ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    UNARY_STRING_PREDICATE_OPS = %w[
      startsWith endsWith contains notStartsWith notEndsWith excludes eqConst
    ].freeze
    LEGACY_STRING_PREDICATE_OPS = %w[
      startsWith endsWith contains notStartsWith notEndsWith excludes
    ].freeze
    LENGTH_PREDICATE_OPS = %w[minLength maxLength lengthBetween].freeze
    PREDICATE_DESCRIPTOR_KEYS = %w[
      string_predicate predicate_descriptor string_pred predicate
    ].freeze
    ENUM_DESCRIPTOR_KEYS = (PREDICATE_DESCRIPTOR_KEYS + %w[
      enum_member enum_predicate membership_predicate
    ]).freeze
    MAX_LENGTH_WITNESS = 4096

    # This witness is intentionally scoped to the recorded input rows. Agreement
    # on those rows says nothing about string inputs that were never observed.
    def for_recorded_inputs(constraints, candidates)
      rows = Array(candidates)
      if rows.length < 2 || rows.none? { |candidate| exposes_predicate_descriptor?(candidate) }
        return recorded_inputs_result(constraints, rows)
      end

      base = begin
        recorded_inputs_result(constraints, rows)
      rescue KeyError, TypeError, NoMethodError
        { "status" => "unknown", "scope" => "recorded_inputs_only",
          "reason" => "recorded_inputs_unavailable" }
      end
      all_check = check_all_strings_lean(rows)
      all_check.merge("all_strings_check" => all_check, "recorded_inputs_ambiguity" => base)
    end

    def recorded_inputs_result(constraints, candidates)
      return { "status" => "unknown", "scope" => "recorded_inputs_only" } if candidates.empty?
      return { "status" => "single_candidate", "scope" => "recorded_inputs_only" } if candidates.one?

      index = constraints.each_index.find do |row_index|
        candidates.map { |candidate| candidate.fetch("outputs").fetch(row_index) }.uniq.length > 1
      end
      return { "status" => "unknown", "scope" => "recorded_inputs_only",
               "reason" => "candidates_agree_on_recorded_inputs" } unless index

      {
        "status" => "ambiguous",
        "scope" => candidates.all? { |candidate| candidate["output_mode"] == "constant_output" } ?
          "all_inputs_for_constant_output_candidates" : "recorded_inputs_only",
        "witness_input" => constraints.fetch(index).fetch("input"),
        "candidate_outputs" => candidates.to_h do |candidate|
          [candidate.fetch("candidate_id"), candidate.fetch("outputs").fetch(index)]
        end
      }
    end
    private_class_method :recorded_inputs_result

    # Decides ambiguity/equivalence of candidates that expose supported
    # `StringPred` descriptors over all Lean `String` values. Distinguishing
    # witnesses and recognized equivalences are certified by the Lean kernel.
    def check_all_strings_lean(candidates, repo_root: File.expand_path("../..", __dir__))
      return unknown_all_strings("candidates_must_be_array") unless candidates.is_a?(Array)
      return unknown_all_strings("requires_at_least_two_candidates") if candidates.length < 2

      parsed = candidates.each_with_index.map do |candidate, index|
        return unknown_all_strings("candidate_shape_unsupported") unless candidate.is_a?(Hash)

        raw = extract_predicate_descriptor(candidate)
        return unknown_all_strings("predicate_descriptor_missing") if raw.nil?

        descriptor = normalize_descriptor(raw)
        return unknown_all_strings("unsupported_predicate_descriptor") unless descriptor

        candidate_id = candidate["candidate_id"]
        candidate_id = "candidate_#{index}" unless candidate_id.is_a?(String) && !candidate_id.empty?
        { "candidate_id" => candidate_id, "descriptor" => descriptor }
      end
      return unknown_all_strings("duplicate_candidate_ids") if parsed.map { |row| row["candidate_id"] }.uniq.length != parsed.length

      all_legacy = parsed.all? { |row| legacy_string_predicate_descriptor?(row.fetch("descriptor")) }
      equivalence_pairs = []
      (0...parsed.length).each do |left_index|
        ((left_index + 1)...parsed.length).each do |right_index|
          left = parsed[left_index]
          right = parsed[right_index]
          left_descriptor = left.fetch("descriptor")
          right_descriptor = right.fetch("descriptor")
          witness = distinguishing_witness(left_descriptor, right_descriptor)
          if witness
            proof = if all_legacy
                      verify_distinguishing_witness(
                        left_descriptor, right_descriptor, witness, repo_root: repo_root
                      )
                    else
                      verify_distinguishing_witness_new(
                        left_descriptor, right_descriptor, witness, repo_root: repo_root
                      )
                    end
            unless proof["status"] == "lean_checked"
              return unknown_all_strings("lean_witness_proof_failed",
                                         "witness_input" => witness,
                                         "proof" => proof)
            end

            candidate_outputs = parsed.to_h do |row|
              [row.fetch("candidate_id"), evaluate_string_predicate(row.fetch("descriptor"), witness)]
            end
            return {
              "status" => "ambiguous",
              "scope" => "all_strings_lean_checked",
              "witness_input" => witness,
              "candidate_outputs" => candidate_outputs,
              "proof" => proof,
              "compared_candidate_ids" => [left["candidate_id"], right["candidate_id"]]
            }
          end

          term = if all_legacy
                   equivalence_proof_term(left_descriptor, right_descriptor)
                 else
                   new_equivalence_proof_term(left_descriptor, right_descriptor)
                 end
          unless term
            return unknown_all_strings(
              "no_distinguishing_witness_and_equivalence_unproved",
              "compared_candidate_ids" => [left["candidate_id"], right["candidate_id"]]
            )
          end
          equivalence_pairs << {
            "left" => left_descriptor,
            "right" => right_descriptor,
            "term" => term
          }
        end
      end

      proof = verify_equivalence_proofs(equivalence_pairs, repo_root: repo_root, new_style: !all_legacy)
      unless proof["status"] == "lean_checked"
        return unknown_all_strings("lean_equivalence_proof_failed", "proof" => proof)
      end

      {
        "status" => "equivalent",
        "scope" => "all_strings_lean_checked",
        "proof" => proof
      }
    end

    def unknown_all_strings(reason, extra = {})
      { "status" => "unknown", "scope" => "unsupported_or_unproved", "reason" => reason }.merge(extra)
    end
    private_class_method :unknown_all_strings

    def exposes_predicate_descriptor?(candidate)
      candidate.is_a?(Hash) && PREDICATE_DESCRIPTOR_KEYS.any? { |key| candidate.key?(key) }
    end
    private_class_method :exposes_predicate_descriptor?

    def extract_predicate_descriptor(candidate)
      PREDICATE_DESCRIPTOR_KEYS.each do |key|
        return candidate[key] if candidate.key?(key)
      end
      nil
    end
    private_class_method :extract_predicate_descriptor

    def normalize_descriptor(raw, depth = 0)
      return nil if depth > 32

      if raw.is_a?(String)
        parsed = parse_descriptor_text(raw)
        return nil unless parsed

        return normalize_descriptor(parsed, depth + 1)
      end
      if raw.is_a?(Array)
        return nil if raw.empty?

        op = raw.first
        op = op.to_s if op.is_a?(String) || op.is_a?(Symbol)
        if op == "and"
          return nil unless raw.length == 3

          left = normalize_descriptor(raw[1], depth + 1)
          right = normalize_descriptor(raw[2], depth + 1)
          return nil unless left && right

          return { "op" => "and", "left" => left, "right" => right }
        end
        if op == "or"
          return nil unless raw.length == 3

          left = normalize_descriptor(raw[1], depth + 1)
          right = normalize_descriptor(raw[2], depth + 1)
          return nil unless left && right

          return { "op" => "or", "left" => left, "right" => right }
        end
        if op == "not"
          return nil unless raw.length == 2

          arg = normalize_descriptor(raw[1], depth + 1)
          return nil unless arg

          return { "op" => "not", "arg" => arg }
        end
        if %w[minLength maxLength].include?(op)
          return nil unless raw.length == 2
          value = raw[1]
          return nil unless non_negative_integer?(value)

          return { "op" => op, "value" => value }
        end
        if op == "lengthBetween"
          return nil unless raw.length == 3
          min = raw[1]
          max = raw[2]
          return nil unless non_negative_integer?(min) && non_negative_integer?(max) && min <= max

          return { "op" => "and",
                   "left" => { "op" => "minLength", "value" => min },
                   "right" => { "op" => "maxLength", "value" => max } }
        end
        if %w[const constBool].include?(op)
          return nil unless raw.length == 2
          value = raw[1]
          return nil unless value == true || value == false

          return { "op" => "const", "value" => value }
        end
        if op == "constFalse"
          return nil unless raw.length == 1

          return { "op" => "const", "value" => false }
        end
        if op == "constTrue"
          return nil unless raw.length == 1

          return { "op" => "const", "value" => true }
        end
        if UNARY_STRING_PREDICATE_OPS.include?(op)
          return nil unless raw.length == 2

          arg = safe_lean_string(raw[1])
          return nil unless arg

          return { "op" => op, "arg" => arg }
        end
        return nil
      end
      return nil unless raw.is_a?(Hash)

      op = hfetch(raw, "op", "kind", "type", "name")
      op = op.to_s if op.is_a?(String) || op.is_a?(Symbol)
      return nil unless op.is_a?(String)

      if op == "and"
        children = hfetch(raw, "args", "operands", "children")
        if children.is_a?(Array) && children.length == 2
          left_raw, right_raw = children
        else
          left_raw = hfetch(raw, "left", "lhs", "a")
          right_raw = hfetch(raw, "right", "rhs", "b")
        end
        left = normalize_descriptor(left_raw, depth + 1)
        right = normalize_descriptor(right_raw, depth + 1)
        return nil unless left && right

        return { "op" => "and", "left" => left, "right" => right }
      end
      if op == "or"
        children = hfetch(raw, "args", "operands", "children")
        if children.is_a?(Array) && children.length == 2
          left_raw, right_raw = children
        else
          left_raw = hfetch(raw, "left", "lhs", "a")
          right_raw = hfetch(raw, "right", "rhs", "b")
        end
        left = normalize_descriptor(left_raw, depth + 1)
        right = normalize_descriptor(right_raw, depth + 1)
        return nil unless left && right

        return { "op" => "or", "left" => left, "right" => right }
      end
      if op == "not"
        arg_raw = hfetch(raw, "arg", "value", "operand", "child", "predicate", "expr")
        arg = normalize_descriptor(arg_raw, depth + 1)
        return nil unless arg

        return { "op" => "not", "arg" => arg }
      end
      if %w[minLength maxLength].include?(op)
        value = hfetch(raw, "value", "arg", "length", "n")
        return nil unless non_negative_integer?(value)

        return { "op" => op, "value" => value }
      end
      if op == "lengthBetween"
        min = hfetch(raw, "min", "lower", "minLength")
        max = hfetch(raw, "max", "upper", "maxLength")
        return nil unless non_negative_integer?(min) && non_negative_integer?(max) && min <= max

        return { "op" => "and",
                 "left" => { "op" => "minLength", "value" => min },
                 "right" => { "op" => "maxLength", "value" => max } }
      end
      if %w[const constBool].include?(op)
        value = hfetch(raw, "value", "arg", "const")
        return nil unless value == true || value == false

        return { "op" => "const", "value" => value }
      end
      if op == "constFalse"
        return { "op" => "const", "value" => false }
      end
      if op == "constTrue"
        return { "op" => "const", "value" => true }
      end
      return nil unless UNARY_STRING_PREDICATE_OPS.include?(op)

      arg_raw = hfetch(raw, "arg", "value", "prefix", "suffix", "substr", "sub",
                       "needle", "literal", "const", "string")
      if arg_raw.nil?
        candidate_keys = raw.keys.reject { |key| %w[op kind type name].include?(key.to_s) }
        arg_raw = raw[candidate_keys.first] if candidate_keys.one?
      end
      arg = safe_lean_string(arg_raw)
      return nil unless arg

      { "op" => op, "arg" => arg }
    end
    private_class_method :normalize_descriptor

    def hfetch(hash, *keys)
      keys.each do |key|
        return hash[key] if hash.key?(key)

        symbol = key.to_sym
        return hash[symbol] if hash.key?(symbol)
      end
      nil
    end
    private_class_method :hfetch

    def parse_descriptor_text(text)
      source = text.to_s
      position = 0
      parse_ws = lambda do
        position += 1 while position < source.length && source[position].match?(/\s/)
      end
      parse_expression = lambda do
        parse_ws.call
        start = position
        position += 1 while position < source.length && source[position].match?(/[A-Za-z0-9_]/)
        op = source[start...position]
        return nil if op.empty?

        parse_ws.call
        return nil unless source[position] == "("

        position += 1
        parse_ws.call
        if op == "and"
          left = parse_expression.call
          return nil unless left

          parse_ws.call
          return nil unless source[position] == ","

          position += 1
          right = parse_expression.call
          return nil unless right

          parse_ws.call
          return nil unless source[position] == ")"

          position += 1
          return { "op" => "and", "left" => left, "right" => right }
        elsif op == "or"
          left = parse_expression.call
          return nil unless left

          parse_ws.call
          return nil unless source[position] == ","

          position += 1
          right = parse_expression.call
          return nil unless right

          parse_ws.call
          return nil unless source[position] == ")"

          position += 1
          return { "op" => "or", "left" => left, "right" => right }
        elsif op == "not"
          arg = parse_expression.call
          return nil unless arg

          parse_ws.call
          return nil unless source[position] == ")"

          position += 1
          return { "op" => "not", "arg" => arg }
        elsif %w[minLength maxLength].include?(op)
          number_start = position
          position += 1 while position < source.length && source[position].match?(/[0-9]/)
          return nil if number_start == position

          value = source[number_start...position].to_i
          parse_ws.call
          return nil unless source[position] == ")"

          position += 1
          return { "op" => op, "value" => value }
        elsif op == "lengthBetween"
          number_start = position
          position += 1 while position < source.length && source[position].match?(/[0-9]/)
          return nil if number_start == position

          min = source[number_start...position].to_i
          parse_ws.call
          return nil unless source[position] == ","

          position += 1
          parse_ws.call
          number_start = position
          position += 1 while position < source.length && source[position].match?(/[0-9]/)
          return nil if number_start == position

          max = source[number_start...position].to_i
          parse_ws.call
          return nil unless source[position] == ")" && min <= max

          position += 1
          return normalize_descriptor({ "op" => "lengthBetween", "min" => min, "max" => max }, 0)
        elsif UNARY_STRING_PREDICATE_OPS.include?(op)
          return nil unless source[position] == '"'

          quote_start = position
          position += 1
          escaped = false
          while position < source.length
            char = source[position]
            if escaped
              escaped = false
            elsif char == "\\"
              escaped = true
            elsif char == '"'
              position += 1
              break
            end
            position += 1
          end
          quoted = source[quote_start...position]
          return nil unless quoted.end_with?('"') && quoted.length >= 2

          arg = begin
            JSON.parse(quoted)
          rescue JSON::ParserError
            nil
          end
          return nil unless arg.is_a?(String)

          parse_ws.call
          return nil unless source[position] == ")"

          position += 1
          return { "op" => op, "arg" => arg }
        else
          return nil
        end
      end
      result = parse_expression.call
      return nil unless result

      parse_ws.call
      position == source.length ? result : nil
    rescue StandardError
      nil
    end
    private_class_method :parse_descriptor_text

    def non_negative_integer?(value)
      value.is_a?(Integer) && value >= 0
    end
    private_class_method :non_negative_integer?

    def safe_lean_string(value)
      return nil unless value.is_a?(String)

      string = if value.encoding == Encoding::UTF_8
                 value.dup
               else
                 begin
                   value.encode(Encoding::UTF_8)
                 rescue EncodingError
                   return nil
                 end
               end
      return nil unless string.valid_encoding?
      return nil if string.match?(/\p{Cc}/)

      string
    end
    private_class_method :safe_lean_string

    def lean_string_literal(value)
      string = safe_lean_string(value)
      raise ArgumentError, "unsafe Lean string literal" unless string

      escaped = string.gsub(/["\\]/) { |char| "\\#{char}" }
      "\"#{escaped}\""
    end
    private_class_method :lean_string_literal

    def lean_predicate(descriptor)
      op = descriptor.fetch("op")
      if op == "and"
        "(StringPred.and #{lean_predicate(descriptor.fetch('left'))} #{lean_predicate(descriptor.fetch('right'))})"
      else
        "(StringPred.#{op} #{lean_string_literal(descriptor.fetch('arg'))})"
      end
    end
    private_class_method :lean_predicate

    def evaluate_string_predicate(descriptor, value)
      op = descriptor.fetch("op")
      arg = descriptor["arg"]
      case op
      when "startsWith" then value.start_with?(arg)
      when "endsWith" then value.end_with?(arg)
      when "contains" then value.include?(arg)
      when "notStartsWith" then !value.start_with?(arg)
      when "notEndsWith" then !value.end_with?(arg)
      when "excludes" then !value.include?(arg)
      when "eqConst" then value == arg
      when "minLength" then value.length >= descriptor.fetch("value")
      when "maxLength" then value.length <= descriptor.fetch("value")
      when "lengthBetween"
        value.length >= descriptor.fetch("min") && value.length <= descriptor.fetch("max")
      when "const" then descriptor.fetch("value")
      when "and"
        evaluate_string_predicate(descriptor.fetch("left"), value) &&
          evaluate_string_predicate(descriptor.fetch("right"), value)
      when "or"
        evaluate_string_predicate(descriptor.fetch("left"), value) ||
          evaluate_string_predicate(descriptor.fetch("right"), value)
      when "not"
        !evaluate_string_predicate(descriptor.fetch("arg"), value)
      else
        raise ArgumentError, "unsupported string predicate #{op}"
      end
    end
    private_class_method :evaluate_string_predicate

    def distinguishing_witness(left, right)
      witness_strings(left, right).find do |value|
        evaluate_string_predicate(left, value) != evaluate_string_predicate(right, value)
      end
    end
    private_class_method :distinguishing_witness

    def witness_strings(left, right)
      literals = (literal_strings(left) + literal_strings(right)).uniq
      candidates = ["", "a", "b", "x"]
      literals.each do |literal|
        candidates << literal
        candidates << "#{literal}x"
        candidates << "x#{literal}"
        candidates << literal[0...-1]
        candidates << literal[1..]
      end
      literals.product(literals).each do |left_literal, right_literal|
        candidates << left_literal + right_literal
        candidates << right_literal + left_literal
        candidates << "x#{left_literal}x"
        candidates << "x#{right_literal}x"
      end
      bounds = (length_bounds(left, []) + length_bounds(right, [])).uniq
      lengths = bounds.flat_map { |bound| [bound - 1, bound, bound + 1] }.select { |n| n >= 0 && n <= MAX_LENGTH_WITNESS }.uniq.sort
      lengths.each do |length|
        candidates << ("a" * length)
        candidates << ("x" * length)
      end
      candidates.compact.uniq
    end
    private_class_method :witness_strings

    def literal_strings(descriptor)
      case descriptor["op"]
      when "and", "or"
        literal_strings(descriptor.fetch("left")) + literal_strings(descriptor.fetch("right"))
      when "not"
        literal_strings(descriptor.fetch("arg"))
      else
        descriptor.key?("arg") ? [descriptor.fetch("arg")] : []
      end
    end
    private_class_method :literal_strings

    def length_bounds(descriptor, bounds)
      case descriptor["op"]
      when "and", "or"
        length_bounds(descriptor.fetch("left"), bounds)
        length_bounds(descriptor.fetch("right"), bounds)
      when "not"
        length_bounds(descriptor.fetch("arg"), bounds)
      when "minLength", "maxLength"
        bounds << descriptor.fetch("value")
      end
      bounds
    end
    private_class_method :length_bounds

    def equivalence_proof_term(left, right)
      return "rfl" if left == right

      direct = direct_equivalence_proof_term(left, right)
      return direct if direct

      reverse = direct_equivalence_proof_term(right, left)
      return "(#{reverse}).symm" if reverse

      nil
    end
    private_class_method :equivalence_proof_term

    def direct_equivalence_proof_term(left, right)
      if left["op"] == "and" && left["left"] == left["right"] && right == left["left"]
        return "and_self_equiv #{lean_predicate(left.fetch('left'))} s"
      end
      if left["op"] == "and" && right["op"] == "and" &&
         left["left"] == right["right"] && left["right"] == right["left"]
        return "and_comm_equiv #{lean_predicate(left.fetch('left'))} #{lean_predicate(left.fetch('right'))} s"
      end

      if left["op"] == "startsWith" && right["op"] == "and"
        strong = left
        weak = nil
        position = nil
        if right["left"] == strong && right["right"]["op"] == "startsWith"
          weak = right["right"]
          position = :left
        elsif right["right"] == strong && right["left"]["op"] == "startsWith"
          weak = right["left"]
          position = :right
        end
        if weak && strong["arg"].start_with?(weak["arg"])
          strong_literal = lean_string_literal(strong.fetch("arg"))
          weak_literal = lean_string_literal(weak.fetch("arg"))
          hypothesis = "(by rw [String.startsWith_string_iff]; decide)"
          if position == :left
            return "(and_startsWith_equiv_of_prefix #{strong_literal} #{weak_literal} #{hypothesis} s).symm"
          end

          return "Eq.trans (and_startsWith_equiv_of_prefix #{strong_literal} #{weak_literal} #{hypothesis} s).symm " \
                 "(and_comm_equiv #{lean_predicate(weak)} #{lean_predicate(strong)} s).symm"
        end
      end

      if left["op"] == "endsWith" && right["op"] == "and"
        strong = left
        weak = nil
        position = nil
        if right["left"] == strong && right["right"]["op"] == "endsWith"
          weak = right["right"]
          position = :left
        elsif right["right"] == strong && right["left"]["op"] == "endsWith"
          weak = right["left"]
          position = :right
        end
        if weak && strong["arg"].end_with?(weak["arg"])
          strong_literal = lean_string_literal(strong.fetch("arg"))
          weak_literal = lean_string_literal(weak.fetch("arg"))
          hypothesis = "(by rw [endsWith_toList_iff]; decide)"
          if position == :left
            return "(and_endsWith_equiv_of_suffix #{strong_literal} #{weak_literal} #{hypothesis} s).symm"
          end

          return "Eq.trans (and_endsWith_equiv_of_suffix #{strong_literal} #{weak_literal} #{hypothesis} s).symm " \
                 "(and_comm_equiv #{lean_predicate(weak)} #{lean_predicate(strong)} s).symm"
        end
      end

      nil
    end
    private_class_method :direct_equivalence_proof_term

    def legacy_string_predicate_descriptor?(descriptor)
      return false unless descriptor.is_a?(Hash)

      op = descriptor["op"]
      if op == "and"
        return legacy_string_predicate_descriptor?(descriptor["left"]) &&
               legacy_string_predicate_descriptor?(descriptor["right"])
      end
      LEGACY_STRING_PREDICATE_OPS.include?(op)
    end
    private_class_method :legacy_string_predicate_descriptor?

    def lean_prop_expr(descriptor, var = "s")
      op = descriptor.fetch("op")
      case op
      when "and"
        "(#{lean_prop_expr(descriptor.fetch('left'), var)} ∧ " \
          "#{lean_prop_expr(descriptor.fetch('right'), var)})"
      when "or"
        "(#{lean_prop_expr(descriptor.fetch('left'), var)} ∨ " \
          "#{lean_prop_expr(descriptor.fetch('right'), var)})"
      when "not"
        "(¬ #{lean_prop_expr(descriptor.fetch('arg'), var)})"
      when "startsWith"
        "(#{var}.startsWith #{lean_string_literal(descriptor.fetch('arg'))} = true)"
      when "endsWith"
        "(#{var}.endsWith #{lean_string_literal(descriptor.fetch('arg'))} = true)"
      when "contains"
        "(#{var}.contains #{lean_string_literal(descriptor.fetch('arg'))} = true)"
      when "notStartsWith"
        "(#{var}.startsWith #{lean_string_literal(descriptor.fetch('arg'))} = false)"
      when "notEndsWith"
        "(#{var}.endsWith #{lean_string_literal(descriptor.fetch('arg'))} = false)"
      when "excludes"
        "(#{var}.contains #{lean_string_literal(descriptor.fetch('arg'))} = false)"
      when "eqConst"
        "(#{var} = #{lean_string_literal(descriptor.fetch('arg'))})"
      when "minLength"
        "(#{descriptor.fetch('value')} ≤ #{var}.length)"
      when "maxLength"
        "(#{var}.length ≤ #{descriptor.fetch('value')})"
      when "const"
        descriptor.fetch("value") ? "True" : "False"
      else
        raise ArgumentError, "unsupported Lean string predicate #{op}"
      end
    end
    private_class_method :lean_prop_expr

    def atom_occurrences(descriptor, path = [], out = [])
      case descriptor.fetch("op")
      when "and", "or"
        atom_occurrences(descriptor.fetch("left"), path + [1], out)
        atom_occurrences(descriptor.fetch("right"), path + [2], out)
      when "not"
        atom_occurrences(descriptor.fetch("arg"), path + [1], out)
      else
        out << { "atom" => descriptor, "path" => path }
      end
      out
    end
    private_class_method :atom_occurrences

    def fact_ref(hvar, path)
      return hvar if path.empty?

      hvar + path.map { |step| ".#{step}" }.join
    end
    private_class_method :fact_ref

    def contradiction_proof_term(descriptor, hvar)
      occurrences = atom_occurrences(descriptor)
      const_false = occurrences.find do |occ|
        occ["atom"]["op"] == "const" && occ["atom"]["value"] == false
      end
      return fact_ref(hvar, const_false["path"]) if const_false

      min_occ = occurrences.select { |occ| occ["atom"]["op"] == "minLength" }
      max_occ = occurrences.select { |occ| occ["atom"]["op"] == "maxLength" }
      string_occ = occurrences.select do |occ|
        %w[startsWith endsWith contains].include?(occ["atom"]["op"])
      end
      eq_const_occ = occurrences.select do |occ|
        occ["atom"]["op"] == "eqConst"
      end
      string_occ.each do |socc|
        atom = socc["atom"]
        arg_lit = lean_string_literal(atom.fetch("arg"))
        arg_length = atom.fetch("arg").length
        max_occ.each do |mocc|
          k = mocc["atom"].fetch("value")
          next unless k < arg_length

          lemma = case atom.fetch("op")
                  when "startsWith" then "startsWith_and_len_le_false"
                  when "endsWith" then "endsWith_and_len_le_false"
                  else "contains_and_len_le_false"
                  end
          sfact = fact_ref(hvar, socc["path"])
          mfact = fact_ref(hvar, mocc["path"])
          return "(#{lemma} #{arg_lit} #{k} (by decide) s (#{sfact}) (#{mfact}))"
        end
      end
      eq_const_occ.each do |eocc|
        constant = eocc["atom"].fetch("arg")
        constant_lit = lean_string_literal(constant)
        efact = fact_ref(hvar, eocc["path"])
        string_occ.each do |socc|
          atom = socc["atom"]
          arg = atom.fetch("arg")
          arg_lit = lean_string_literal(arg)
          sfact = fact_ref(hvar, socc["path"])
          if atom["op"] == "startsWith" && !constant.start_with?(arg)
            hypothesis = "(by rw [String.startsWith_string_eq_false_iff]; decide)"
            return "(eqConst_and_startsWith_false_of_mismatch #{constant_lit} #{arg_lit} " \
                   "#{hypothesis} s ⟨#{efact}, #{sfact}⟩)"
          elsif atom["op"] == "endsWith" && !constant.end_with?(arg)
            hypothesis = "(by rw [endsWith_eq_false_iff]; decide)"
            return "(eqConst_and_endsWith_false_of_mismatch #{constant_lit} #{arg_lit} " \
                   "#{hypothesis} s ⟨#{efact}, #{sfact}⟩)"
          end
        end
        max_occ.each do |mocc|
          k = mocc["atom"].fetch("value")
          next unless k < constant.length

          mfact = fact_ref(hvar, mocc["path"])
          return "(eqConst_and_maxLength_false #{constant_lit} #{k} (by decide) s " \
                 "⟨#{efact}, #{mfact}⟩)"
        end
      end
      min_occ.each do |minocc|
        lower = minocc["atom"].fetch("value")
        max_occ.each do |maxocc|
          upper = maxocc["atom"].fetch("value")
          next unless upper < lower

          lfact = fact_ref(hvar, minocc["path"])
          ufact = fact_ref(hvar, maxocc["path"])
          return "(Nat.not_le_of_lt (by decide : #{upper} < #{lower}) " \
                 "(Nat.le_trans (#{lfact}) (#{ufact})))"
        end
      end
      nil
    end
    private_class_method :contradiction_proof_term

    def atom_implies_term(source_atom, source_fact, target_atom, var)
      return source_fact if source_atom == target_atom

      case target_atom["op"]
      when "const"
        return "trivial" if target_atom["value"] == true
      when "startsWith"
        if source_atom["op"] == "eqConst"
          constant = source_atom.fetch("arg")
          prefix = target_atom.fetch("arg")
          if constant.start_with?(prefix)
            constant_lit = lean_string_literal(constant)
            prefix_lit = lean_string_literal(prefix)
            hypothesis = "(by rw [String.startsWith_string_iff]; decide)"
            return "(startsWith_subsumes_prefix #{constant_lit} #{prefix_lit} " \
                   "#{hypothesis} #{var} " \
                   "(eqConst_implies_startsWith_self #{constant_lit} #{var} (#{source_fact})))"
          end
        end
      when "endsWith"
        if source_atom["op"] == "eqConst"
          constant = source_atom.fetch("arg")
          suffix = target_atom.fetch("arg")
          if constant.end_with?(suffix)
            constant_lit = lean_string_literal(constant)
            suffix_lit = lean_string_literal(suffix)
            hypothesis = "(by rw [endsWith_toList_iff]; decide)"
            return "(endsWith_subsumes_suffix #{constant_lit} #{suffix_lit} " \
                   "#{hypothesis} #{var} " \
                   "(eqConst_implies_endsWith_self #{constant_lit} #{var} (#{source_fact})))"
          end
        end
      when "minLength"
        k = target_atom.fetch("value")
        return "(Nat.zero_le #{var}.length)" if k.zero?

        if source_atom["op"] == "eqConst"
          constant = source_atom.fetch("arg")
          if k <= constant.length
            constant_lit = lean_string_literal(constant)
            return "((eqConst_implies_length_eq #{constant_lit} #{var} (#{source_fact})).symm ▸ " \
                   "(by decide : #{k} ≤ (#{constant_lit}).length))"
          end
        end
        if source_atom["op"] == "minLength" && k <= source_atom.fetch("value")
          source_value = source_atom.fetch("value")
          return "(len_ge_subsumes #{k} #{source_value} (by decide) #{var} (#{source_fact}))"
        end
        if %w[startsWith endsWith contains].include?(source_atom["op"])
          arg = source_atom.fetch("arg")
          if k <= arg.length
            lemma = case source_atom["op"]
                    when "startsWith" then "startsWith_implies_length_ge"
                    when "endsWith" then "endsWith_implies_length_ge"
                    else "contains_implies_length_ge"
                    end
            arg_lit = lean_string_literal(arg)
            return "(Nat.le_trans (by decide : #{k} ≤ (#{arg_lit}).length) " \
                   "(#{lemma} #{var} #{arg_lit} (#{source_fact})))"
          end
        end
      when "maxLength"
        k = target_atom.fetch("value")
        if source_atom["op"] == "eqConst"
          constant = source_atom.fetch("arg")
          if constant.length <= k
            constant_lit = lean_string_literal(constant)
            return "((eqConst_implies_length_eq #{constant_lit} #{var} (#{source_fact})).symm ▸ " \
                   "(by decide : (#{constant_lit}).length ≤ #{k}))"
          end
        end
        if source_atom["op"] == "maxLength" && source_atom.fetch("value") <= k
          source_value = source_atom.fetch("value")
          return "(len_le_subsumes #{source_value} #{k} (by decide) #{var} (#{source_fact}))"
        end
      end
      nil
    end
    private_class_method :atom_implies_term

    def build_conjunction_from_source(source_occurrences, target_descriptor, hvar, var)
      if target_descriptor.fetch("op") == "and"
        left_term = build_conjunction_from_source(
          source_occurrences, target_descriptor.fetch("left"), hvar, var
        )
        right_term = build_conjunction_from_source(
          source_occurrences, target_descriptor.fetch("right"), hvar, var
        )
        return nil unless left_term && right_term

        return "⟨#{left_term}, #{right_term}⟩"
      end
      source_occurrences.each do |occ|
        term = atom_implies_term(
          occ["atom"], fact_ref(hvar, occ["path"]), target_descriptor, var
        )
        return term if term
      end
      nil
    end
    private_class_method :build_conjunction_from_source

    def implication_term(source_descriptor, target_descriptor, var)
      contradiction = contradiction_proof_term(source_descriptor, "h")
      return "fun h => False.elim (#{contradiction})" if contradiction

      source_occurrences = atom_occurrences(source_descriptor)
      body = build_conjunction_from_source(source_occurrences, target_descriptor, "h", var)
      return nil unless body

      "fun h => #{body}"
    end
    private_class_method :implication_term

    def new_equivalence_proof_term(left, right)
      return "Iff.rfl" if left == right

      direct = direct_propositional_equivalence_proof_term(left, right)
      return direct if direct

      reverse = direct_propositional_equivalence_proof_term(right, left)
      return "(#{reverse}).symm" if reverse

      if descriptor_contains_or_not?(left) || descriptor_contains_or_not?(right)
        return nil
      end

      left_to_right = implication_term(left, right, "s")
      right_to_left = implication_term(right, left, "s")
      return nil unless left_to_right && right_to_left

      "⟨#{left_to_right}, #{right_to_left}⟩"
    end
    private_class_method :new_equivalence_proof_term

    def descriptor_contains_or_not?(descriptor)
      return false unless descriptor.is_a?(Hash)

      case descriptor["op"]
      when "or", "not"
        true
      when "and"
        descriptor_contains_or_not?(descriptor["left"]) ||
          descriptor_contains_or_not?(descriptor["right"])
      else
        false
      end
    end
    private_class_method :descriptor_contains_or_not?

    def direct_or_binary_equivalence_proof_term(left, right)
      l = left.fetch("left")
      r = left.fetch("right")

      if l["op"] == "startsWith" && r["op"] == "startsWith" && l["arg"] != r["arg"]
        if r["arg"].start_with?(l["arg"]) && right == l
          return "or_startsWith_equiv_of_prefix #{lean_string_literal(l.fetch('arg'))} " \
                 "#{lean_string_literal(r.fetch('arg'))} " \
                 "(by rw [String.startsWith_string_iff]; decide) s"
        elsif l["arg"].start_with?(r["arg"]) && right == r
          return "(or_comm_equiv #{lean_prop_expr(l)} #{lean_prop_expr(r)}).trans " \
                 "(or_startsWith_equiv_of_prefix #{lean_string_literal(r.fetch('arg'))} " \
                 "#{lean_string_literal(l.fetch('arg'))} " \
                 "(by rw [String.startsWith_string_iff]; decide) s)"
        end
      end

      if l["op"] == "endsWith" && r["op"] == "endsWith" && l["arg"] != r["arg"]
        if r["arg"].end_with?(l["arg"]) && right == l
          return "or_endsWith_equiv_of_suffix #{lean_string_literal(l.fetch('arg'))} " \
                 "#{lean_string_literal(r.fetch('arg'))} " \
                 "(by rw [endsWith_toList_iff]; decide) s"
        elsif l["arg"].end_with?(r["arg"]) && right == r
          return "(or_comm_equiv #{lean_prop_expr(l)} #{lean_prop_expr(r)}).trans " \
                 "(or_endsWith_equiv_of_suffix #{lean_string_literal(r.fetch('arg'))} " \
                 "#{lean_string_literal(l.fetch('arg'))} " \
                 "(by rw [endsWith_toList_iff]; decide) s)"
        end
      end

      [["startsWith", "or_startsWith_contains_equiv"],
       ["endsWith", "or_endsWith_contains_equiv"]].each do |atom_op, theorem|
        if l["op"] == atom_op && r["op"] == "contains" && l["arg"] == r["arg"] && right == r
          return "#{theorem} #{lean_string_literal(r.fetch('arg'))} s"
        elsif l["op"] == "contains" && r["op"] == atom_op && l["arg"] == r["arg"] && right == l
          return "(or_comm_equiv #{lean_prop_expr(l)} #{lean_prop_expr(r)}).trans " \
                 "(#{theorem} #{lean_string_literal(l.fetch('arg'))} s)"
        end
      end

      nil
    end
    private_class_method :direct_or_binary_equivalence_proof_term

    def direct_propositional_equivalence_proof_term(left, right)
      if left["op"] == "and" && right == left["left"]
        inner = left["right"]
        if inner.is_a?(Hash) && inner["op"] == "or" && inner["left"] == left["left"]
          return "and_absorption_or #{lean_prop_expr(left.fetch('left'))} " \
                 "#{lean_prop_expr(inner.fetch('right'))}"
        end
        if inner.is_a?(Hash) && inner["op"] == "startsWith" &&
           left["left"]["op"] == "eqConst" && left["left"]["arg"].start_with?(inner["arg"])
          constant_lit = lean_string_literal(left["left"].fetch("arg"))
          prefix_lit = lean_string_literal(inner.fetch("arg"))
          return "eqConst_and_startsWith_equiv_of_prefix #{constant_lit} #{prefix_lit} " \
                 "(by rw [String.startsWith_string_iff]; decide) s"
        end
        if inner.is_a?(Hash) && inner["op"] == "endsWith" &&
           left["left"]["op"] == "eqConst" && left["left"]["arg"].end_with?(inner["arg"])
          constant_lit = lean_string_literal(left["left"].fetch("arg"))
          suffix_lit = lean_string_literal(inner.fetch("arg"))
          return "eqConst_and_endsWith_equiv_of_suffix #{constant_lit} #{suffix_lit} " \
                 "(by rw [endsWith_toList_iff]; decide) s"
        end
        if inner.is_a?(Hash) && inner["op"] == "minLength" &&
           left["left"]["op"] == "eqConst" &&
           inner.fetch("value") <= left["left"]["arg"].length
          constant_lit = lean_string_literal(left["left"].fetch("arg"))
          k = inner.fetch("value")
          return "eqConst_and_minLength_equiv #{constant_lit} #{k} (by decide) s"
        end
      end

      if left["op"] == "or" && right == left["left"]
        inner = left["right"]
        if inner.is_a?(Hash) && inner["op"] == "and" && inner["left"] == left["left"]
          return "or_absorption_and #{lean_prop_expr(left.fetch('left'))} " \
                 "#{lean_prop_expr(inner.fetch('right'))}"
        end
      end

      if left["op"] == "or" && right["op"] == "or" &&
         left["left"] == right["right"] && left["right"] == right["left"]
        return "or_comm_equiv #{lean_prop_expr(left.fetch('left'))} " \
               "#{lean_prop_expr(left.fetch('right'))}"
      end

      if left["op"] == "or" && left["left"] == left["right"] && right == left["left"]
        return "or_self_equiv #{lean_prop_expr(left.fetch('left'))}"
      end

      if left["op"] == "or"
        direct = direct_or_binary_equivalence_proof_term(left, right)
        return direct if direct
      end

      if left["op"] == "not" && left["arg"].is_a?(Hash) && left["arg"]["op"] == "not" &&
         right == left["arg"]["arg"]
        return "not_not_equiv #{lean_prop_expr(right)}"
      end

      if left["op"] == "not" && left["arg"].is_a?(Hash)
        inner = left["arg"]
        if inner["op"] == "and" && right["op"] == "or"
          a = inner.fetch("left")
          b = inner.fetch("right")
          not_a = { "op" => "not", "arg" => a }
          not_b = { "op" => "not", "arg" => b }
          if right["left"] == not_a && right["right"] == not_b
            return "de_morgan_and_equiv #{lean_prop_expr(a)} #{lean_prop_expr(b)}"
          elsif right["left"] == not_b && right["right"] == not_a
            return "(de_morgan_and_equiv #{lean_prop_expr(a)} #{lean_prop_expr(b)}).trans " \
                   "(or_comm_equiv #{lean_prop_expr(not_a)} #{lean_prop_expr(not_b)})"
          end
        elsif inner["op"] == "or" && right["op"] == "and"
          a = inner.fetch("left")
          b = inner.fetch("right")
          not_a = { "op" => "not", "arg" => a }
          not_b = { "op" => "not", "arg" => b }
          if right["left"] == not_a && right["right"] == not_b
            return "de_morgan_or_equiv #{lean_prop_expr(a)} #{lean_prop_expr(b)}"
          elsif right["left"] == not_b && right["right"] == not_a
            return "(de_morgan_or_equiv #{lean_prop_expr(a)} #{lean_prop_expr(b)}).trans " \
                   "⟨fun h => And.intro h.2 h.1, fun h => And.intro h.2 h.1⟩"
          end
        end
      end

      nil
    end
    private_class_method :direct_propositional_equivalence_proof_term

    def verify_distinguishing_witness_new(left, right, witness, repo_root:)
      source, theorem_names = distinguishing_lean_source_new(left, right, witness)
      verify_lean_source(source, theorem_names, repo_root: repo_root)
    end
    private_class_method :verify_distinguishing_witness_new

    def distinguishing_lean_source_new(left, right, witness)
      lines = [
        "import Rails.StringAmbiguity",
        "import Rails.CollectionAmbiguity",
        "",
        "open Rails.StringAmbiguity",
        "open Rails.CollectionAmbiguity",
        "",
        "def p1 : String → Prop := fun s => #{lean_prop_expr(left, 's')}",
        "def p2 : String → Prop := fun s => #{lean_prop_expr(right, 's')}",
        "",
        "theorem string_candidates_distinguished :",
        "    ¬ (∀ s : String, p1 s ↔ p2 s) := by",
        "  intro h",
        "  have hw := h #{lean_string_literal(witness)}"
      ]
      fact_lines, fact_names = lean_prop_atom_facts(left, right, witness)
      lines.concat(fact_lines)
      lines << "  simp [#{(%w[p1 p2] + fact_names).join(', ')}] at hw"
      lines << ""
      lines << "#print axioms string_candidates_distinguished"
      [lines.join("\n") + "\n", ["string_candidates_distinguished"]]
    end
    private_class_method :distinguishing_lean_source_new

    def lean_prop_atom_facts(left, right, witness)
      atoms = (atom_occurrences(left) + atom_occurrences(right)).map { |occ| occ["atom"] }
      atoms = atoms.reject { |atom| atom["op"] == "const" }
      lines = []
      names = []
      seen = {}
      witness_literal = lean_string_literal(witness)
      atoms.each do |atom|
        op = atom.fetch("op")
        case op
        when "startsWith", "notStartsWith", "endsWith", "notEndsWith", "contains", "excludes"
          base = case op
                 when "startsWith", "notStartsWith" then "startsWith"
                 when "endsWith", "notEndsWith" then "endsWith"
                 else "contains"
                 end
          arg = atom.fetch("arg")
          key = [base, arg]
          next if seen[key]

          seen[key] = true
          name = "h#{lines.length}"
          names << name
          arg_literal = lean_string_literal(arg)
          result = case base
                   when "startsWith" then witness.start_with?(arg)
                   when "endsWith" then witness.end_with?(arg)
                   else witness.include?(arg)
                   end
          lemma = case base
                  when "startsWith"
                    result ? "String.startsWith_string_iff" : "String.startsWith_string_eq_false_iff"
                  when "endsWith"
                    result ? "endsWith_toList_iff" : "endsWith_eq_false_iff"
                  when "contains"
                    result ? "String.contains_string_iff" : "String.contains_string_eq_false_iff"
                  end
          lines << "  have #{name} : #{witness_literal}.#{base} #{arg_literal} = #{result} := by"
          lines << "    rw [#{lemma}]"
          lines << "    decide"
        when "eqConst"
          arg = atom.fetch("arg")
          key = [op, arg]
          next if seen[key]

          seen[key] = true
          name = "h#{lines.length}"
          names << name
          arg_literal = lean_string_literal(arg)
          if witness == arg
            lines << "  have #{name} : (#{witness_literal} = #{arg_literal}) := by decide"
          else
            lines << "  have #{name} : ¬ (#{witness_literal} = #{arg_literal}) := by decide"
          end
        when "minLength"
          value = atom.fetch("value")
          key = [op, value]
          next if seen[key]

          seen[key] = true
          name = "h#{lines.length}"
          names << name
          prop = "(#{value} ≤ (#{witness_literal}).length)"
          if witness.length >= value
            lines << "  have #{name} : #{prop} := by decide"
          else
            lines << "  have #{name} : ¬ #{prop} := by decide"
          end
        when "maxLength"
          value = atom.fetch("value")
          key = [op, value]
          next if seen[key]

          seen[key] = true
          name = "h#{lines.length}"
          names << name
          prop = "((#{witness_literal}).length ≤ #{value})"
          if witness.length <= value
            lines << "  have #{name} : #{prop} := by decide"
          else
            lines << "  have #{name} : ¬ #{prop} := by decide"
          end
        end
      end
      [lines, names]
    end
    private_class_method :lean_prop_atom_facts

    def verify_distinguishing_witness(left, right, witness, repo_root:)
      source, theorem_names = distinguishing_lean_source(left, right, witness)
      verify_lean_source(source, theorem_names, repo_root: repo_root)
    end
    private_class_method :verify_distinguishing_witness

    def distinguishing_lean_source(left, right, witness)
      lines = [
        "import Rails.StringAmbiguity",
        "",
        "open Rails.StringAmbiguity",
        "",
        "def p1 : StringPred := #{lean_predicate(left)}",
        "def p2 : StringPred := #{lean_predicate(right)}",
        "",
        "theorem string_candidates_distinguished :",
        "    ¬ (∀ s : String, evalStringPred p1 s = evalStringPred p2 s) := by",
        "  apply distinguishing_witness_refutes_equiv p1 p2 #{lean_string_literal(witness)}"
      ]
      fact_lines, fact_names = lean_atom_facts(left, right, witness)
      lines.concat(fact_lines)
      lines << "  simp [#{(%w[p1 p2 evalStringPred] + fact_names).join(', ')}]"
      lines << ""
      lines << "#print axioms string_candidates_distinguished"
      [lines.join("\n") + "\n", ["string_candidates_distinguished"]]
    end
    private_class_method :distinguishing_lean_source

    def base_atoms(descriptor, atoms)
      if descriptor["op"] == "and"
        base_atoms(descriptor.fetch("left"), atoms)
        base_atoms(descriptor.fetch("right"), atoms)
      else
        op = descriptor.fetch("op")
        base = case op
               when "startsWith", "notStartsWith" then "startsWith"
               when "endsWith", "notEndsWith" then "endsWith"
               when "contains", "excludes" then "contains"
               when "eqConst" then "eqConst"
               else
                 raise ArgumentError, "unsupported string predicate #{op}"
               end
        atoms << [base, descriptor.fetch("arg")]
      end
      atoms
    end
    private_class_method :base_atoms

    def lean_atom_facts(left, right, witness)
      atoms = (base_atoms(left, []) + base_atoms(right, [])).uniq
      lines = []
      names = []
      atoms.each_with_index do |(op, arg), index|
        name = "h#{index}"
        names << name
        witness_literal = lean_string_literal(witness)
        arg_literal = lean_string_literal(arg)
        if op == "eqConst"
          result = witness == arg
          lines << "  have #{name} : (#{witness_literal} == #{arg_literal}) = #{result} := by"
          lines << "    decide"
          next
        end

        result = case op
                 when "startsWith" then witness.start_with?(arg)
                 when "endsWith" then witness.end_with?(arg)
                 when "contains" then witness.include?(arg)
                 end
        method_name = op
        lemma = case op
                when "startsWith"
                  result ? "String.startsWith_string_iff" : "String.startsWith_string_eq_false_iff"
                when "endsWith"
                  result ? "endsWith_toList_iff" : "endsWith_eq_false_iff"
                when "contains"
                  result ? "String.contains_string_iff" : "String.contains_string_eq_false_iff"
                end
        lines << "  have #{name} : #{witness_literal}.#{method_name} #{arg_literal} = #{result} := by"
        lines << "    rw [#{lemma}]"
        lines << "    decide"
      end
      [lines, names]
    end
    private_class_method :lean_atom_facts

    def verify_equivalence_proofs(pairs, repo_root:, new_style: false)
      return verify_new_equivalence_proofs(pairs, repo_root: repo_root) if new_style

      theorem_names = []
      if pairs.length == 1
        pair = pairs.first
        source = [
          "import Rails.StringAmbiguity",
          "import Rails.CollectionAmbiguity",
          "",
          "open Rails.StringAmbiguity",
          "",
          "def p1 : StringPred := #{lean_predicate(pair.fetch('left'))}",
          "def p2 : StringPred := #{lean_predicate(pair.fetch('right'))}",
          "",
          "theorem string_candidates_equivalent :",
          "    ∀ s : String, evalStringPred p1 s = evalStringPred p2 s := by",
          "  intro s",
          "  exact #{pair.fetch('term')}",
          "",
          "#print axioms string_candidates_equivalent"
        ].join("\n") + "\n"
        theorem_names << "string_candidates_equivalent"
      else
        lines = ["import Rails.StringAmbiguity", "", "open Rails.StringAmbiguity", ""]
        pairs.each_with_index do |pair, index|
          name = "string_candidates_equivalent_#{index}"
          theorem_names << name
          lines << "theorem #{name} :"
          lines << "    ∀ s : String, evalStringPred #{lean_predicate(pair.fetch('left'))} s = " \
                   "evalStringPred #{lean_predicate(pair.fetch('right'))} s := by"
          lines << "  intro s"
          lines << "  exact #{pair.fetch('term')}"
          lines << "#print axioms #{name}"
          lines << ""
        end
        source = lines.join("\n") + "\n"
      end
      verify_lean_source(source, theorem_names, repo_root: repo_root)
    end
    private_class_method :verify_equivalence_proofs

    def verify_new_equivalence_proofs(pairs, repo_root:)
      theorem_names = []
      if pairs.length == 1
        pair = pairs.first
        theorem = "string_candidates_equivalent"
        theorem_names << theorem
        source = [
          "import Rails.StringAmbiguity",
          "import Rails.CollectionAmbiguity",
          "",
          "open Rails.StringAmbiguity",
          "open Rails.CollectionAmbiguity",
          "",
          "theorem #{theorem} :",
          "    ∀ s : String, #{lean_prop_expr(pair.fetch('left'), 's')} ↔ " \
            "#{lean_prop_expr(pair.fetch('right'), 's')} := by",
          "  intro s",
          "  exact #{pair.fetch('term')}",
          "",
          "#print axioms #{theorem}"
        ].join("\n") + "\n"
      else
        lines = [
          "import Rails.StringAmbiguity",
          "import Rails.CollectionAmbiguity",
          "",
          "open Rails.StringAmbiguity",
          "open Rails.CollectionAmbiguity",
          ""
        ]
        pairs.each_with_index do |pair, index|
          name = "string_candidates_equivalent_#{index}"
          theorem_names << name
          lines << "theorem #{name} :"
          lines << "    ∀ s : String, #{lean_prop_expr(pair.fetch('left'), 's')} ↔ " \
                   "#{lean_prop_expr(pair.fetch('right'), 's')} := by"
          lines << "  intro s"
          lines << "  exact #{pair.fetch('term')}"
          lines << "#print axioms #{name}"
          lines << ""
        end
        source = lines.join("\n") + "\n"
      end
      verify_lean_source(source, theorem_names, repo_root: repo_root)
    end
    private_class_method :verify_new_equivalence_proofs

    def unknown_enum(reason, extra = {})
      { "status" => "unknown", "scope" => "unsupported_or_unproved", "reason" => reason }.merge(extra)
    end
    private_class_method :unknown_enum

    def extract_enum_descriptor(candidate)
      ENUM_DESCRIPTOR_KEYS.each do |key|
        return candidate[key] if candidate.key?(key)
      end
      nil
    end
    private_class_method :extract_enum_descriptor

    def normalize_enum_values(raw)
      if raw.is_a?(Hash)
        op = hfetch(raw, "op", "kind", "type", "name")
        op = op.to_s if op.is_a?(String) || op.is_a?(Symbol)
        return nil unless op == "enumMember" || op == "enum_member"

        values = hfetch(raw, "values")
      elsif raw.is_a?(Array)
        return nil unless raw.length == 2

        op = raw.first
        op = op.to_s if op.is_a?(String) || op.is_a?(Symbol)
        return nil unless op == "enumMember" || op == "enum_member"

        values = raw[1]
      else
        return nil
      end
      return nil unless values.is_a?(Array) && !values.empty?

      entries = []
      types = []
      values.each do |value|
        case value
        when Integer
          entries << { "type" => :integer, "original" => value,
                       "literal" => "(#{value} : Int)", "sort_key" => [0, value] }
          types << :integer
        when String
          safe = safe_lean_string(value)
          return nil unless safe

          entries << { "type" => :string, "original" => value,
                       "literal" => lean_string_literal(safe), "sort_key" => [1, safe] }
          types << :string
        when Symbol
          safe = safe_lean_string(value.to_s)
          return nil unless safe

          entries << { "type" => :symbol, "original" => value,
                       "literal" => lean_string_literal("sym:#{safe}"), "sort_key" => [2, safe] }
          types << :symbol
        else
          return nil
        end
      end
      return nil unless types.uniq.length == 1

      entries
    end
    private_class_method :normalize_enum_values

    def enum_entry_key(entry)
      [entry.fetch("type"), entry.fetch("literal")]
    end
    private_class_method :enum_entry_key

    def enum_distinguishing_witness(left_entries, right_entries)
      left_keys = left_entries.map { |entry| enum_entry_key(entry) }
      right_keys = right_entries.map { |entry| enum_entry_key(entry) }
      left_only = left_entries.reject { |entry| right_keys.include?(enum_entry_key(entry)) }
      right_only = right_entries.reject { |entry| left_keys.include?(enum_entry_key(entry)) }
      candidates = left_only + right_only
      return nil if candidates.empty?

      candidates.min_by { |entry| entry.fetch("sort_key") }
    end
    private_class_method :enum_distinguishing_witness

    def enum_type_info(entries)
      type = entries.first.fetch("type")
      [type, type == :integer ? "Int" : "String"]
    end
    private_class_method :enum_type_info

    def enum_lean_literals(entries)
      entries.map { |entry| entry.fetch("literal") }.join(", ")
    end
    private_class_method :enum_lean_literals

    def verify_enum_distinguishing_witness(left_entries, right_entries, witness, repo_root:)
      source, theorem_names = enum_distinguishing_lean_source(left_entries, right_entries, witness)
      verify_lean_source(source, theorem_names, repo_root: repo_root)
    end
    private_class_method :verify_enum_distinguishing_witness

    def enum_distinguishing_lean_source(left_entries, right_entries, witness)
      _type, lean_type = enum_type_info(left_entries)
      witness_literal = witness.fetch("literal")
      in_left = left_entries.any? { |entry| enum_entry_key(entry) == enum_entry_key(witness) }
      in_right = right_entries.any? { |entry| enum_entry_key(entry) == enum_entry_key(witness) }
      lines = [
        "import Rails.CollectionAmbiguity",
        "",
        "open Rails.CollectionAmbiguity",
        "",
        "def enumValues0 : List #{lean_type} := [#{enum_lean_literals(left_entries)}]",
        "def enumValues1 : List #{lean_type} := [#{enum_lean_literals(right_entries)}]",
        "",
        "theorem enum_candidates_distinguished :",
        "    ¬ (∀ x : #{lean_type}, x ∈ enumValues0 ↔ x ∈ enumValues1) := by",
        "  apply mem_not_equiv_of_witness enumValues0 enumValues1 #{witness_literal}",
        "  intro heq"
      ]
      if in_left && !in_right
        lines << "  have hleft : #{witness_literal} ∈ enumValues0 := by decide"
        lines << "  have hright : ¬ (#{witness_literal} ∈ enumValues1) := by decide"
        lines << "  exact hright ((Iff.of_eq heq).mp hleft)"
      else
        lines << "  have hleft : ¬ (#{witness_literal} ∈ enumValues0) := by decide"
        lines << "  have hright : #{witness_literal} ∈ enumValues1 := by decide"
        lines << "  exact hleft ((Iff.of_eq heq).mpr hright)"
      end
      lines << ""
      lines << "#print axioms enum_candidates_distinguished"
      [lines.join("\n") + "\n", ["enum_candidates_distinguished"]]
    end
    private_class_method :enum_distinguishing_lean_source

    def verify_enum_equivalence_proofs(pairs, repo_root:)
      theorem_names = []
      if pairs.length == 1
        pair = pairs.first
        unknown = unknown_enum("mixed_enum_types")
        left_type, _ = enum_type_info(pair.fetch("left"))
        right_type, _ = enum_type_info(pair.fetch("right"))
        return unknown unless left_type == right_type

        _type, lean_type = enum_type_info(pair.fetch("left"))
        theorem = "enum_candidates_equivalent"
        theorem_names << theorem
        source = [
          "import Rails.CollectionAmbiguity",
          "",
          "open Rails.CollectionAmbiguity",
          "",
          "def enumValues0 : List #{lean_type} := [#{enum_lean_literals(pair.fetch('left'))}]",
          "def enumValues1 : List #{lean_type} := [#{enum_lean_literals(pair.fetch('right'))}]",
          "",
          "theorem #{theorem} :",
          "    ∀ x : #{lean_type}, x ∈ enumValues0 ↔ x ∈ enumValues1 := by",
          "  apply (mem_equiv_iff_subset enumValues0 enumValues1).mpr",
          "  constructor",
          "  · intro x hx",
          "    simpa [enumValues0, enumValues1, List.mem_cons, or_comm] using hx",
          "  · intro x hx",
          "    simpa [enumValues0, enumValues1, List.mem_cons, or_comm] using hx",
          "",
          "#print axioms #{theorem}"
        ].join("\n") + "\n"
      else
        lines = ["import Rails.CollectionAmbiguity", "", "open Rails.CollectionAmbiguity", ""]
        pairs.each_with_index do |pair, index|
          unknown = unknown_enum("mixed_enum_types")
          left_type, _ = enum_type_info(pair.fetch("left"))
          right_type, _ = enum_type_info(pair.fetch("right"))
          return unknown unless left_type == right_type

          _type, lean_type = enum_type_info(pair.fetch("left"))
          name = "enum_candidates_equivalent_#{index}"
          theorem_names << name
          lines << "def enumValues0_#{index} : List #{lean_type} := " \
                   "[#{enum_lean_literals(pair.fetch('left'))}]"
          lines << "def enumValues1_#{index} : List #{lean_type} := " \
                   "[#{enum_lean_literals(pair.fetch('right'))}]"
          lines << "theorem #{name} :"
          lines << "    ∀ x : #{lean_type}, x ∈ enumValues0_#{index} ↔ x ∈ enumValues1_#{index} := by"
          lines << "  apply (mem_equiv_iff_subset enumValues0_#{index} enumValues1_#{index}).mpr"
          lines << "  constructor"
          lines << "  · intro x hx"
          lines << "    simpa [enumValues0_#{index}, enumValues1_#{index}, List.mem_cons, or_comm] using hx"
          lines << "  · intro x hx"
          lines << "    simpa [enumValues0_#{index}, enumValues1_#{index}, List.mem_cons, or_comm] using hx"
          lines << "#print axioms #{name}"
          lines << ""
        end
        source = lines.join("\n") + "\n"
      end
      verify_lean_source(source, theorem_names, repo_root: repo_root)
    end
    private_class_method :verify_enum_equivalence_proofs

    def check_enum_members_lean(candidates, repo_root: File.expand_path("../..", __dir__))
      return unknown_enum("candidates_must_be_array") unless candidates.is_a?(Array)
      return unknown_enum("requires_at_least_two_candidates") if candidates.length < 2

      parsed = candidates.each_with_index.map do |candidate, index|
        return unknown_enum("candidate_shape_unsupported") unless candidate.is_a?(Hash)

        raw = extract_enum_descriptor(candidate)
        return unknown_enum("enum_descriptor_missing") if raw.nil?

        values = normalize_enum_values(raw)
        return unknown_enum("unsupported_enum_descriptor") if values.nil?

        candidate_id = candidate["candidate_id"]
        candidate_id = "candidate_#{index}" unless candidate_id.is_a?(String) && !candidate_id.empty?
        { "candidate_id" => candidate_id, "values" => values }
      end
      return unknown_enum("duplicate_candidate_ids") if parsed.map { |row| row["candidate_id"] }.uniq.length != parsed.length
      return unknown_enum("mixed_enum_types") if parsed.map { |row| row["values"].first["type"] }.uniq.length != 1

      equivalence_pairs = []
      (0...parsed.length).each do |left_index|
        ((left_index + 1)...parsed.length).each do |right_index|
          left = parsed[left_index]
          right = parsed[right_index]
          left_entries = left.fetch("values")
          right_entries = right.fetch("values")
          witness = enum_distinguishing_witness(left_entries, right_entries)
          if witness
            proof = verify_enum_distinguishing_witness(left_entries, right_entries, witness, repo_root: repo_root)
            unless proof["status"] == "lean_checked"
              return unknown_enum("lean_witness_proof_failed",
                                  "witness_input" => witness.fetch("original"), "proof" => proof)
            end

            candidate_outputs = parsed.to_h do |row|
              present = row.fetch("values").any? do |entry|
                enum_entry_key(entry) == enum_entry_key(witness)
              end
              [row.fetch("candidate_id"), present]
            end
            return {
              "status" => "ambiguous",
              "scope" => "all_values_lean_checked",
              "witness_input" => witness.fetch("original"),
              "candidate_outputs" => candidate_outputs,
              "proof" => proof,
              "compared_candidate_ids" => [left["candidate_id"], right["candidate_id"]]
            }
          end
          equivalence_pairs << {
            "left" => left_entries,
            "right" => right_entries
          }
        end
      end

      proof = verify_enum_equivalence_proofs(equivalence_pairs, repo_root: repo_root)
      unless proof["status"] == "lean_checked"
        return proof["status"] == "unknown" ? proof : unknown_enum("lean_equivalence_proof_failed", "proof" => proof)
      end
      {
        "status" => "equivalent",
        "scope" => "all_values_lean_checked",
        "proof" => proof
      }
    end

    def verify_lean_source(source, theorem_names, repo_root:)
      version_output, _version_error, version_status, version_timed_out =
        RSpecExpectationExtractor.capture_runtime({}, "lake", "env", "lean", "--version", chdir: repo_root)
      if version_timed_out
        return { "status" => "unknown", "reason" => "lean_version_check_timed_out",
                 "timed_out" => true, "command" => "lake env lean --version",
                 "theorem_names" => theorem_names }
      end
      unless version_status.success?
        return { "status" => "unknown", "reason" => "project_lean_toolchain_unavailable",
                 "exit_code" => version_status.exitstatus, "theorem_names" => theorem_names }
      end

      # lake env alone can load stale objects or fail on a fresh checkout.
      targets = %w[Rails.StringAmbiguity Rails.CollectionAmbiguity].select do |name|
        source.each_line.any? { |line| line.strip == "import #{name}" }
      end
      unless targets.empty?
        command = ["lake", "build", *targets]
        out, err, build, timeout = RSpecExpectationExtractor.capture_runtime({}, *command, chdir: repo_root)
        if timeout || !build.success?
          return { "status" => "unknown", "command" => command.join(" "),
                   "reason" => timeout ? "lean_dependency_build_timed_out" : "lean_dependency_build_failed",
                   "timed_out" => timeout, "exit_code" => build&.exitstatus, "theorem_names" => theorem_names,
                   "lean_version" => version_output.strip, "source_sha256" => Digest::SHA256.hexdigest(source),
                   "stdout" => out, "stderr" => err }
        end
      end

      stdout, stderr, process_status, timed_out = RSpecExpectationExtractor.capture_runtime(
        {}, "lake", "env", "lean", "--stdin", stdin_data: source, chdir: repo_root
      )
      if timed_out
        return { "status" => "unknown", "reason" => "string_ambiguity_lean_check_timed_out",
                 "timed_out" => true, "command" => "lake env lean --stdin",
                 "lean_version" => version_output.strip,
                 "source_sha256" => Digest::SHA256.hexdigest(source),
                 "lean_source" => source, "theorem_names" => theorem_names,
                 "stdout" => stdout, "stderr" => stderr }
      end

      reports = theorem_names.to_h do |theorem|
        escaped = Regexp.escape(theorem)
        if stdout.match?(/'#{escaped}' does not depend on any axioms/)
          [theorem, []]
        else
          match = stdout.match(/'#{escaped}' depends on axioms: \[([^\]]*)\]/)
          [theorem, match && match[1].split(", ").reject(&:empty?)]
        end
      end
      missing = reports.select { |_theorem, axioms| axioms.nil? }.keys
      forbidden = reports.values.compact.flatten.uniq - LEAN_ALLOWED_AXIOMS
      status = if process_status.success? && missing.empty? && forbidden.empty?
                 "lean_checked"
               else
                 "lean_check_failed"
               end
      {
        "status" => status,
        "command" => "lake env lean --stdin",
        "lean_version" => version_output.strip,
        "exit_code" => process_status.exitstatus,
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "lean_source" => source,
        "theorem_names" => theorem_names,
        "axiom_dependencies" => reports,
        "missing_theorem_reports" => missing,
        "forbidden_axioms" => forbidden,
        "stdout" => stdout,
        "stderr" => stderr
      }
    rescue SystemCallError => error
      { "status" => "unknown", "reason" => "lean_runner_unavailable",
        "error_class" => error.class.name, "theorem_names" => theorem_names }
    end
    private_class_method :verify_lean_source
  end
end
