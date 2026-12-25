# frozen_string_literal: true

require "digest"
require "json"
require "time"
require_relative "rspec_expectation_extractor"
require_relative "integer_polynomial"
require_relative "integer_parity"
require_relative "integer_bounds"
require_relative "predicate_rules"
require_relative "class_check_rules"
require_relative "respond_to_rules"
require_relative "prefix_rules"
require_relative "exclude_prefix_rules"
require_relative "substring_rules"
require_relative "exclude_substring_rules"
require_relative "lookup_rules"
require_relative "string_candidate_ambiguity"

module RailsFormal
  # Work 2 (#198 W-RF01.2 / #200 W-RF03.1): Multi-Candidate Generalization Generator,
  # Normalizer, Anti-Triviality Rejection Filter, and Minimal Conflict Extractor.
  #
  # Strictly distinguishes `human_authored`, `deterministic_synthesis`, and
  # `real_ai_generated` candidates, prevents example-group leakage, hides
  # implementation/eval data in test-only prompts, and rejects empty preconditions,
  # known-example enumerations, tautologies, test-ID references, and self-claimed
  # normative approvals or proofs.
  module SpecCandidateGenerator
    SCHEMA_VERSION = 1
    KIND = "rails_formal_spec_candidate_set"

    ALLOWED_SOURCE_KINDS = %w[
      human_authored
      deterministic_synthesis
      real_ai_generated
    ].freeze

    PROMPT_INSTRUCTION_TEMPLATE = <<~TEXT.freeze
      与えられた期待条件を説明する、簡潔で相互に異なる一般則を提案してください。
      テストに書かれた事実、推測、未規定の入力を分けてください。
      観測された入力値だけを列挙した式や、例外を増やして既存例に合わせた式を避けてください。
      丸め、境界、既定値、順序の解釈が複数あれば残し、候補ごとに反証可能な予測を出してください。
      許可された型付き構文で回答し、規範承認や証明成功を自己申告しないでください。
    TEXT

    module_function

    def split_by_example_group(expectations, holdout_ratio: 0.25, salt: "work2-group-split-v1")
      rows = Array(expectations)
      unless holdout_ratio.is_a?(Numeric) && !holdout_ratio.is_a?(Complex) && holdout_ratio.finite? &&
             holdout_ratio.positive? && holdout_ratio < 1
        return { "status" => "unknown", "reason" => "holdout_ratio_must_be_finite_and_between_zero_and_one",
                 "salt" => salt, "train_example_ids" => [], "eval_example_ids" => [],
                 "train_expectations" => [], "eval_expectations" => [] }
      end
      unless salt.is_a?(String) && !salt.empty?
        return { "status" => "unknown", "reason" => "holdout_salt_must_be_nonempty_string",
                 "salt" => salt, "train_example_ids" => [], "eval_example_ids" => [],
                 "train_expectations" => [], "eval_expectations" => [] }
      end
      if rows.empty?
        return { "status" => "unknown", "reason" => "expectations_missing_for_group_split",
                 "salt" => salt, "train_example_ids" => [], "eval_example_ids" => [],
                 "train_expectations" => [], "eval_expectations" => [] }
      end

      invalid_group_rows = rows.each_index.select do |index|
        row = rows[index]
        !row.is_a?(Hash) || !row["example_id"].is_a?(String) || row["example_id"].empty?
      end
      unless invalid_group_rows.empty?
        return {
          "status" => "unknown",
          "reason" => "example_group_identity_missing_or_invalid",
          "invalid_row_indexes" => invalid_group_rows,
          "salt" => salt,
          "train_example_ids" => [],
          "eval_example_ids" => [],
          "train_expectations" => [],
          "eval_expectations" => []
        }
      end
      expectation_ids = rows.map { |row| row["expectation_id"] }
      unless expectation_ids.all? { |id| id.is_a?(String) && !id.empty? } && expectation_ids.uniq.length == expectation_ids.length
        return { "status" => "unknown", "reason" => "expectation_identity_missing_or_duplicated",
                 "salt" => salt, "train_example_ids" => [], "eval_example_ids" => [],
                 "train_expectations" => [], "eval_expectations" => [] }
      end

      grouped = rows.group_by { |e| e.fetch("example_id") }
      ranked_keys = begin
        grouped.keys.map do |key|
          semantic_group = grouped.fetch(key).map do |expectation|
            expectation.slice("operation", "matcher", "expected_value", "polarity", "example_description",
                              "runtime_match_status")
          end.sort_by { |expectation| JSON.generate(canonical_split_value(expectation)) }
          [Digest::SHA256.hexdigest("#{salt}:#{JSON.generate(canonical_split_value(semantic_group))}"), key]
        end.sort.map(&:last)
      rescue ArgumentError, JSON::GeneratorError
        return { "status" => "unknown", "reason" => "example_group_semantics_not_canonicalizable",
                 "salt" => salt, "train_example_ids" => [], "eval_example_ids" => [],
                 "train_expectations" => [], "eval_expectations" => [] }
      end
      if ranked_keys.length < 2
        return { "status" => "unknown", "reason" => "independent_holdout_requires_multiple_example_groups",
                 "salt" => salt, "train_example_ids" => [], "eval_example_ids" => [],
                 "train_expectations" => [], "eval_expectations" => [] }
      end

      eval_count = [(ranked_keys.length * holdout_ratio).round, 1].max
      eval_count = [eval_count, ranked_keys.length - 1].min
      eval_keys = ranked_keys.first(eval_count)
      train_keys = ranked_keys.drop(eval_count)

      {
        "status" => "partitioned",
        "salt" => salt,
        "train_example_ids" => train_keys.sort,
        "eval_example_ids" => eval_keys.sort,
        "train_expectations" => train_keys.flat_map { |k| grouped[k] },
        "eval_expectations" => eval_keys.flat_map { |k| grouped[k] }
      }
    end

    def canonical_split_value(value)
      case value
      when Hash
        normalized = value.each_with_object({}) do |(key, child), result|
          normalized_key = key.to_s
          raise ArgumentError, "colliding normalized split keys" if result.key?(normalized_key)

          result[normalized_key] = canonical_split_value(child)
        end
        normalized.sort.to_h
      when Array
        value.map { |child| canonical_split_value(child) }
      else
        value
      end
    end
    private_class_method :canonical_split_value

    # Builds a strict test-only prompt payload with zero access to implementation
    # source, post-fix code, held-out eval tests, or past adjudications.
    def build_test_only_prompt_payload(expectations:, target:, condition: "test_only_no_impl")
      sanitized_facts = Array(expectations).map do |e|
        {
          "expectation_id" => e["expectation_id"],
          "operation" => e["operation"],
          "matcher" => e["matcher"],
          "expected_value" => e["expected_value"],
          "input_types_and_units" => e["input_types_and_units"]
        }
      end
      body = {
        "condition" => condition,
        "instruction" => PROMPT_INSTRUCTION_TEMPLATE.strip,
        "target" => target,
        "expectations" => sanitized_facts
      }
      body.merge("input_digest" => Digest::SHA256.hexdigest(JSON.generate(body)))
    end

    def canonicalize_expr(expr)
      s = expr.to_s.strip.gsub(/\s+/, " ")
      s.gsub(/\(\s+/, "(").gsub(/\s+\)/, ")")
    end

    def enum_descriptor_raw?(raw)
      op = case raw
           when Hash
             raw["op"] || raw[:op] || raw["kind"] || raw[:kind] ||
               raw["type"] || raw[:type] || raw["name"] || raw[:name]
           when Array
             raw.first
           end
      op = op.to_s if op.is_a?(String) || op.is_a?(Symbol)
      op == "enumMember" || op == "enum_member"
    end
    private_class_method :enum_descriptor_raw?

    def descriptor_candidate_kind(candidates)
      return nil unless candidates.is_a?(Array)

      predicate_keys = StringCandidateAmbiguity::PREDICATE_DESCRIPTOR_KEYS
      enum_keys = %w[enum_member enum_predicate membership_predicate]
      enum_present = candidates.any? do |candidate|
        next false unless candidate.is_a?(Hash)
        next true if enum_keys.any? { |key| candidate.key?(key) }

        predicate_keys.any? { |key| candidate.key?(key) && enum_descriptor_raw?(candidate[key]) }
      end
      return :enum if enum_present

      string_present = candidates.any? do |candidate|
        candidate.is_a?(Hash) && predicate_keys.any? { |key| candidate.key?(key) }
      end
      string_present ? :string : nil
    end
    private_class_method :descriptor_candidate_kind

    # Dispatches descriptor-based candidate sets to the Lean-kernel-checked
    # universal enum/string ambiguity checkers; unsupported or malformed
    # descriptor sets stay strictly fail-closed `unknown`.
    def check_candidate_set_ambiguity(candidates, repo_root: File.expand_path("../..", __dir__))
      rows = Array(candidates)
      kind = descriptor_candidate_kind(rows)
      return StringCandidateAmbiguity.check_enum_members_lean(rows, repo_root: repo_root) if kind == :enum
      return StringCandidateAmbiguity.check_all_strings_lean(rows, repo_root: repo_root) if kind == :string

      {
        "status" => "unknown",
        "scope" => "unsupported_or_unproved",
        "reason" => "unsupported_candidate_descriptors"
      }
    end

    def validate_and_filter_candidate(raw_candidate, known_inputs: [])
      unless raw_candidate.is_a?(Hash)
        return {
          "accepted" => false,
          "rejection_reasons" => ["candidate_must_be_object"],
          "canonical_expr" => "",
          "candidate" => {}
        }
      end

      c = raw_candidate.transform_keys(&:to_s)
      reasons = []

      reasons << "invalid_source_kind" unless ALLOWED_SOURCE_KINDS.include?(c["source_kind"].to_s)

      pre = canonicalize_expr(c["precondition"])
      expr = canonicalize_expr(c["postcondition_expr"])

      reasons << "empty_precondition" if pre.empty? || pre == "false" || pre == "0 == 1"
      reasons << "tautology_any_output" if expr.empty? || expr == "true" || expr == "any" || expr == "result == result"
      reasons << "references_test_id" if expr.match?(/\b(example_id|expectation_id|test_id|ex\d+)\b/i) || pre.match?(/\b(example_id|expectation_id|test_id)\b/i)
      reasons << "self_claimed_approval_or_proof" if c["normative_approved"] == true || c["proof_claimed"] == true

      # Detect explicit enumeration of known example inputs (e.g. `[0, 50000, 100000].include?(x)`)
      if expr.match?(/\[[^\]]+\]\.include\?\(/) ||
         (!known_inputs.empty? && expr.scan(/-?\d+/).map(&:to_i).uniq.length >= [known_inputs.length, 3].min && expr.include?("||"))
        reasons << "enumerated_known_examples_only"
      end

      {
        "accepted" => reasons.empty?,
        "rejection_reasons" => reasons,
        "canonical_expr" => expr,
        "candidate" => c.merge("canonical_expr" => expr)
      }
    end

    def find_contradictions(expectations)
      by_target_and_args = Hash.new { |h, k| h[k] = [] }
      Array(expectations).each do |e|
        next unless contradiction_evidence?(e)

        operation = e.fetch("operation", {})
        next unless operation.is_a?(Hash) && operation["args"].is_a?(Array)

        args = operation["args"]
        target = [operation["receiver"], operation["method"], operation["target"]]
        by_target_and_args[JSON.generate([target, args])] << e
      end

      conflicts = []
      by_target_and_args.each do |target_args_json, list|
        # Evaluate required boolean/equality outcomes on identical inputs
        equality_matchers = %w[eq be eql equal assert_equal assert_eq refute_equal]
        must_eq = list.select do |e|
          e.dig("matcher", "polarity") == "to" && equality_matchers.include?(e.dig("matcher", "name"))
        end
        must_neq = list.select do |e|
          e.dig("matcher", "polarity") == "not_to" && equality_matchers.include?(e.dig("matcher", "name"))
        end

        vals = must_eq.map { |e| e["expected_value"] }.uniq
        if vals.length > 1
          pair = [must_eq.find { |e| e["expected_value"] == vals[0] }, must_eq.find { |e| e["expected_value"] == vals[1] }]
          conflicts << {
            "args" => JSON.parse(target_args_json).last,
            "reason" => "conflicting_positive_equality_expectations",
            "expectation_ids" => pair.map { |p| p["expectation_id"] }
          }
        end

        must_eq.each do |pos|
          contra = must_neq.find { |neg| neg["expected_value"] == pos["expected_value"] }
          next unless contra

          conflicts << {
            "args" => JSON.parse(target_args_json).last,
            "reason" => "positive_and_negative_equality_contradiction",
            "expectation_ids" => [pos["expectation_id"], contra["expectation_id"]]
          }
        end

        include_rows = list.select do |expectation|
          matcher = expectation["matcher"]
          next false unless matcher.is_a?(Hash) && %w[include assert_includes refute_includes].include?(matcher["name"]) &&
                            %w[to not_to].include?(matcher["polarity"])

          members = expectation["expected_members"]
          members = expectation["expected_value"].is_a?(Array) ? expectation["expected_value"] : [expectation["expected_value"]] unless members.is_a?(Array)
          !members.empty? && members.all? { |member| member.is_a?(Integer) }
        end
        positive_include = include_rows.select { |expectation| expectation.dig("matcher", "polarity") == "to" }
        negative_include = include_rows.select { |expectation| expectation.dig("matcher", "polarity") == "not_to" }
        include_members = lambda do |expectation|
          members = expectation["expected_members"]
          members.is_a?(Array) ? members : (expectation["expected_value"].is_a?(Array) ? expectation["expected_value"] : [expectation["expected_value"]])
        end
        positive_members = positive_include.flat_map(&include_members).uniq
        negative_members = negative_include.flat_map(&include_members).uniq
        (positive_members & negative_members).each do |member|
          positive = positive_include.find { |expectation| include_members.call(expectation).include?(member) }
          negative = negative_include.find { |expectation| include_members.call(expectation).include?(member) }
          conflicts << {
            "args" => JSON.parse(target_args_json).last,
            "reason" => "positive_and_negative_include_contradiction",
            "member" => member,
            "expectation_ids" => [positive["expectation_id"], negative["expectation_id"]]
          }
        end
      end
      conflicts
    end

    def integer_candidate(candidate, parameter: nil)
      parameter ||= /\A([a-zA-Z_]\w*)\.is_a\?\(Integer\)\z/.match(candidate["precondition"].to_s)&.[](1)
      return unless parameter&.match?(/\A[a-zA-Z_]\w*\z/)
      return unless candidate["precondition"] == "#{parameter}.is_a?(Integer)"

      escaped_parameter = Regexp.escape(parameter)
      expression = candidate["postcondition_expr"].to_s
      constant = /\A(?:#{escaped_parameter}\.is_a\?\(Integer\) && )?(true|false)\z/.match(expression)
      interval = /\A(-?\d+) <= #{escaped_parameter} && #{escaped_parameter} <= (-?\d+)(?: && \(#{escaped_parameter} % ([1-9]\d*) == (0|[1-9]\d*)\))?\z/.match(expression)
      lower = /\A#{escaped_parameter} >= (-?\d+)\z/.match(expression)
      upper = /\A#{escaped_parameter} <= (-?\d+)\z/.match(expression)
      congruence = /\A#{escaped_parameter} % ([1-9]\d*) == (0|[1-9]\d*)\z/.match(expression)
      search_domain = candidate["candidate_search_domain"]
      if constant
        value = constant[1] == "true"
        predicate = ->(input) { input.is_a?(Integer) && value }
        min, max = nil, nil
      elsif interval
        lo, hi = interval[1].to_i, interval[2].to_i
        return if lo > hi

        step = (interval[3] || "1").to_i
        remainder = (interval[4] || "0").to_i
        return if remainder >= step

        predicate = ->(value) { value.is_a?(Integer) && value.between?(lo, hi) && value % step == remainder }
        min, max = lo, hi
      elsif lower
        bound = lower[1].to_i
        predicate = ->(value) { value.is_a?(Integer) && value >= bound }
        min, max = bound, bound
      elsif upper
        bound = upper[1].to_i
        predicate = ->(value) { value.is_a?(Integer) && value <= bound }
        min, max = bound, bound
      elsif congruence
        modulus, remainder = congruence.captures.map(&:to_i)
        return if remainder >= modulus

        predicate = ->(value) { value.is_a?(Integer) && value % modulus == remainder }
        min, max = remainder, remainder
      else
        return
      end

      if search_domain.is_a?(Hash) && search_domain["min"].is_a?(Integer) && search_domain["max"].is_a?(Integer) &&
         search_domain["min"] <= search_domain["max"]
        min, max = search_domain.values_at("min", "max")
      end

      { "id" => candidate.fetch("candidate_id"), "parameter" => parameter, "min" => min, "max" => max,
        "candidate_search_domain" => search_domain,
        "evidence_ids" => candidate.fetch("evidence_ids"), "eval" => predicate }
    end

    def amount_candidate(candidate)
      integer_candidate(candidate, parameter: "amount_yen")
    end

    def finite_rational(value)
      return Rational(value, 1) if value.is_a?(Integer)
      return value.to_r if value.is_a?(Float) && value.finite?

      nil
    rescue FloatDomainError
      nil
    end

    def rational_pair(value)
      rational = finite_rational(value)
      rational && [rational.numerator, rational.denominator]
    end

    def rational_range_accepts?(range, value)
      actual = finite_rational(value)
      return false unless actual

      lower = Rational(*range.fetch("lower"))
      upper = Rational(*range.fetch("upper"))
      lower_ok = range.fetch("exclusive") ? actual > lower : actual >= lower
      upper_ok = range.fetch("exclusive") ? actual < upper : actual <= upper
      lower_ok && upper_ok
    end

    def evaluate_return_predicate(interpretation, observed, expectation = {})
      case interpretation
      when "non_nil_predicate" then !observed.nil?
      when "truthy_predicate" then !(observed.nil? || observed == false)
      when "falsey_predicate" then observed.nil? || observed == false
      when "empty_predicate" then
        if observed.is_a?(Hash) && observed["type"] == "hash" && observed["entries"].is_a?(Array)
          observed["entries"].empty?
        elsif observed.is_a?(Hash) && (observed.key?("exception") || observed.key?("unsupported_type"))
          nil
        elsif observed.respond_to?(:empty?)
          observed.empty?
        end
      when "respond_to_predicate"
        expected = expectation["respond_to"] || expectation["expected_value"]
        method = expected.is_a?(Hash) && expected["type"] == "symbol" ? expected["name"] : expected
        method.is_a?(String) ? RailsFormal::RespondToRules.accepts?(observed, method) : nil
      when "exist_predicate", "frozen_predicate"
        field = interpretation == "exist_predicate" ? "observed_exist" : "observed_frozen"
        values = Array(expectation["runtime_evidence"]).map { |event| event[field] }.uniq
        values.one? && [true, false].include?(values.first) ? values.first : nil
      end
    rescue StandardError
      nil
    end

    def return_predicate_assertion?(interpretation, name, polarity, observed, expectation = {})
      value = evaluate_return_predicate(interpretation, observed, expectation)
      expected = case interpretation
                 when "non_nil_predicate"
                   return unless (name == "be_nil" && polarity == "not_to") ||
                                 (%w[refute_nil wont_be_nil].include?(name) && polarity == "to")
                   true
                 when "truthy_predicate"
                   return unless (name == "be_truthy" && polarity == "to") ||
                                 (%w[be_falsey be_falsy].include?(name) && polarity == "not_to")
                   true
                 when "falsey_predicate"
                   return unless %w[be_falsey be_falsy].include?(name) && polarity == "to"
                   true
                 when "empty_predicate"
                   return unless %w[be_empty assert_empty must_be_empty].include?(name) && polarity == "to"
                   true
                 when "respond_to_predicate"
                   valid = (%w[respond_to assert_respond_to must_respond_to].include?(name) && polarity == "to") ||
                           (%w[respond_to refute_respond_to wont_respond_to].include?(name) && polarity == "not_to")
                   return unless valid
                   true
                 when "exist_predicate"
                   return unless (name == "exist" && polarity == "to") ||
                                 (%w[path_wont_exist refute_path_exists].include?(name) && polarity == "to")
                   true
                 when "frozen_predicate"
                   return unless name == "be_frozen" && polarity == "to"
                   true
                 else
                   return
                 end
      return if value.nil?

      value == expected
    end

    def class_predicate_value(interpretation, expectation)
      events = Array(expectation["runtime_evidence"])
      return nil if events.empty?

      expected = expectation["expected_value"]
      expected = expected["name"] if expected.is_a?(Hash) && expected["type"] == "symbol"
      return nil unless expected.is_a?(String) && !expected.empty?

      case interpretation
      when "instance_of_predicate"
        classes = events.map { |event| event["observed_class"] }.uniq
        classes.length == 1 ? classes.first == expected : nil
      when "kind_of_predicate"
        ancestors = events.map { |event| event["observed_ancestors"] }.uniq
        ancestors.length == 1 && ancestors.first.is_a?(Array) ? ancestors.first.include?(expected) : nil
      end
    end

    def class_predicate_assertion?(interpretation, name, polarity, expected, expectation)
      instance = interpretation == "instance_of_predicate"
      accepted_names = instance ? RailsFormal::ClassCheckRules::INSTANCE_MATCHERS : RailsFormal::ClassCheckRules::KIND_MATCHERS
      return unless polarity == "to" && accepted_names.include?(name)

      class_name = expected.is_a?(String) ? expected : nil
      class_name ||= expected["name"] if expected.is_a?(Hash) && expected["type"] == "symbol"
      observed = class_predicate_value(interpretation, expectation)
      observed == true && class_name.is_a?(String)
    end

    def normalized_target_identity(target)
      return unless target.is_a?(Hash)

      target_class = target["class"] || target[:class]
      target_method = target["method"] || target[:method]
      return unless [target_class, target_method].all? do |name|
        (name.is_a?(String) || name.is_a?(Symbol)) && !name.to_s.strip.empty?
      end

      [target_class.to_s, target_method.to_s]
    end

    # A be_between expectation constrains a numeric return value. It is a
    # predicate over that return value, not a Boolean rule over method inputs.
    # Keep this candidate family separate from integer input/Boolean synthesis.
    def synthesize_rational_range_candidate(expectations:, target:, source_kind: "deterministic_synthesis")
      active = Array(expectations).select { |expectation| candidate_eligible_expectation?(expectation) }
      return unless active.any? { |expectation| expectation.dig("matcher", "name") == "be_between" }

      target_identity = normalized_target_identity(target)
      return {
        "schema_version" => SCHEMA_VERSION, "kind" => KIND, "status" => "unsupported_expectations",
        "candidate_family" => "rational_range_predicate", "candidates" => [],
        "reason" => "target_identity_invalid"
      } unless target_identity
      target_class, target_method = target_identity

      ranges = active.map do |expectation|
        matcher = expectation["matcher"] || {}
        bounds = expectation["expected_value"]
        next unless matcher["name"] == "be_between" && %w[to not_to].include?(matcher["polarity"])
        next unless bounds.is_a?(Hash) && [true, false].include?(bounds["exclusive"])
        next unless expectation["execution_status"] == "passed"
        next unless expectation.key?("observed_value")

        lower = rational_pair(bounds["min"])
        upper = rational_pair(bounds["max"])
        observed = rational_pair(expectation["observed_value"])
        next unless lower && upper && observed

        range = { "lower" => lower, "upper" => upper, "exclusive" => bounds["exclusive"] == true }
        matches = rational_range_accepts?(range, expectation["observed_value"])
        expected = matcher["polarity"] == "to"
        next unless matches == expected

        { "range" => range, "input" => observed, "output" => expected,
          "observed_return_value" => expectation.fetch("observed_value"),
          "evidence_id" => expectation["expectation_id"] }
      end
      return if ranges.any?(&:nil?) || ranges.empty?

      distinct_ranges = ranges.map { |row| row.fetch("range") }.uniq
      unless distinct_ranges.one?
        return {
          "schema_version" => SCHEMA_VERSION, "kind" => KIND, "status" => "unsupported_expectations",
          "candidate_family" => "rational_range_predicate", "candidates" => [],
          "reason" => "multiple_numeric_return_ranges"
        }
      end
      range = distinct_ranges.first
      conflicting_observations = ranges.group_by { |row| row.fetch("input") }.select do |_input, rows|
        rows.map { |row| row.fetch("output") }.uniq.length > 1
      end
      unless conflicting_observations.empty?
        return {
          "schema_version" => SCHEMA_VERSION, "kind" => KIND, "status" => "contradictory_expectations",
          "candidate_family" => "rational_range_predicate", "candidates" => [],
          "contradiction_subset" => conflicting_observations.values.flatten.map { |row| row.fetch("evidence_id") }
        }
      end
      candidate = {
        "candidate_id" => "cand_rational_return_range",
        "source_kind" => source_kind,
        "candidate_kind" => "rational_range_predicate",
        "types" => { "result" => "rational", "return" => "boolean" },
        "precondition" => "result is a finite real number",
        "postcondition_expr" => "rational_range(result)",
        "range" => range,
        "operation" => "#{target_class}.#{target_method}",
        "evidence_ids" => ranges.map { |row| row.fetch("evidence_id") },
        "normative_approved" => false,
        "underspecified_regions" => ["behavior outside the observed return-value range contract"]
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "status" => "candidates_generated",
        "candidate_family" => "rational_range_predicate",
        "candidates" => [candidate],
        "training_examples_checked" => ranges.map do |row|
          { "input" => row.fetch("input"), "output" => row.fetch("output"),
            "observed_return_value" => row.fetch("observed_return_value"),
            "evidence_id" => row.fetch("evidence_id") }
        end
      }
    end

    def rational_range_lean_body(range, parameter: "result")
      return unless range.is_a?(Hash) && range["lower"].is_a?(Array) && range["upper"].is_a?(Array)
      return unless range["lower"].length == 2 && range["upper"].length == 2
      return unless [range["lower"], range["upper"]].all? do |numerator, denominator|
        numerator.is_a?(Integer) && denominator.is_a?(Integer) && denominator.positive?
      end
      return unless [true, false].include?(range["exclusive"])

      lower = "Rat.divInt #{range['lower'][0]} #{range['lower'][1]}"
      upper = "Rat.divInt #{range['upper'][0]} #{range['upper'][1]}"
      lower_operator = range["exclusive"] ? ">" : "≥"
      upper_operator = range["exclusive"] ? "<" : "≤"
      "decide (#{parameter} #{lower_operator} #{lower} ∧ #{parameter} #{upper_operator} #{upper})"
    end

    # Returns literal threshold points for the exact integer predicates this
    # module can execute. Unsupported expressions produce no guessed points.
    def integer_candidate_critical_values(candidate, min:, max:)
      parameter = lean_integer_candidate_parameter(candidate)
      return [] unless parameter

      escaped = Regexp.escape(parameter)
      expression = candidate.fetch("postcondition_expr", "")
      constant = /\A(?:#{escaped}\.is_a\?\(Integer\) && )?(true|false)\z/.match(expression)
      interval = /\A(-?\d+) <= #{escaped} && #{escaped} <= (-?\d+)(?: && \(#{escaped} % ([1-9]\d*) == (0|[1-9]\d*)\))?\z/.match(expression)
      lower = /\A#{escaped} >= (-?\d+)\z/.match(expression)
      upper = /\A#{escaped} <= (-?\d+)\z/.match(expression)
      congruence = /\A#{escaped} % ([1-9]\d*) == (0|[1-9]\d*)\z/.match(expression)
      return [min, max].uniq.sort if constant
      return [] unless interval || lower || upper || congruence

      points = [min, min + 1, max - 1, max]
      points.concat(if interval
        lo, hi = interval[1].to_i, interval[2].to_i
        [lo - 1, lo, lo + 1, hi - 1, hi, hi + 1]
      elsif lower
        value = lower[1].to_i
        [value - 1, value, value + 1]
      elsif upper
        value = upper[1].to_i
        [value - 1, value, value + 1]
      elsif congruence
        modulus, remainder = congruence.captures.map(&:to_i)
        return [] if remainder >= modulus

        [min, max].flat_map do |edge|
          first = first_congruence_value(edge, nil, modulus, remainder)
          (-2..2).map { |offset| first + (offset * modulus) }
        end
      else
        []
      end)

      if interval && interval[3]
        step = interval[3].to_i
        remainder = interval[4].to_i
        return [] if remainder >= step

        [min, max, interval[1].to_i, interval[2].to_i].each do |edge|
          first = first_congruence_value(edge, nil, step, remainder)
          (-2..2).each { |offset| points << first + (offset * step) }
        end
      end
      points.select { |value| value.between?(min, max) }.uniq.sort
    end

    # Exact semilinear representation of the supported integer predicate
    # grammar: an interval (possibly unbounded) intersected with one residue
    # class. This enables all-integer ambiguity decisions without sampling.
    def integer_candidate_semilinear(candidate)
      parameter = lean_integer_candidate_parameter(candidate)
      return unless parameter

      expression = candidate.fetch("postcondition_expr", "")
      escaped = Regexp.escape(parameter)
      constant = /\A(?:#{escaped}\.is_a\?\(Integer\) && )?(true|false)\z/.match(expression)
      interval = /\A(-?\d+) <= #{escaped} && #{escaped} <= (-?\d+)(?: && \(#{escaped} % ([1-9]\d*) == (0|[1-9]\d*)\))?\z/.match(expression)
      lower = /\A#{escaped} >= (-?\d+)\z/.match(expression)
      upper = /\A#{escaped} <= (-?\d+)\z/.match(expression)
      congruence = /\A#{escaped} % ([1-9]\d*) == (0|[1-9]\d*)\z/.match(expression)
      if constant
        constant[1] == "true" ? { "min" => nil, "max" => nil, "modulus" => 1, "remainder" => 0 } :
          { "min" => nil, "max" => nil, "modulus" => 1, "remainder" => 0, "empty" => true }
      elsif interval
        lo, hi = interval[1].to_i, interval[2].to_i
        return if lo > hi

        modulus = interval[3] ? interval[3].to_i : 1
        remainder = interval[4] ? interval[4].to_i : 0
        return if remainder >= modulus

        { "min" => lo, "max" => hi, "modulus" => modulus, "remainder" => remainder }
      elsif lower
        { "min" => lower[1].to_i, "max" => nil, "modulus" => 1, "remainder" => 0 }
      elsif upper
        { "min" => nil, "max" => upper[1].to_i, "modulus" => 1, "remainder" => 0 }
      elsif congruence
        modulus, remainder = congruence.captures.map(&:to_i)
        return if remainder >= modulus

        { "min" => nil, "max" => nil, "modulus" => modulus, "remainder" => remainder }
      end
    end

    def first_congruence_value(min, max, modulus, remainder)
      value = if min
                min + ((remainder - min) % modulus)
              elsif max
                max - ((max - remainder) % modulus)
              else
                remainder
              end
      return if max && value > max

      value
    end

    def congruence_difference_witness(left, right, min, max)
      first = first_congruence_value(min, max, left.fetch("modulus"), left.fetch("remainder"))
      return unless first
      return first unless (first - right.fetch("remainder")) % right.fetch("modulus") == 0

      previous_value = first - left.fetch("modulus")
      if (!min || previous_value >= min) &&
         (previous_value - right.fetch("remainder")) % right.fetch("modulus") != 0
        return previous_value
      end

      next_value = first + left.fetch("modulus")
      next_value if (!max || next_value <= max) && (next_value - right.fetch("remainder")) % right.fetch("modulus") != 0
    end

    def range_difference_witness(left, right)
      left_min, left_max = left.values_at("min", "max")
      right_min, right_max = right.values_at("min", "max")
      if right_min && (left_min.nil? || left_min < right_min)
        max = left_max ? [left_max, right_min - 1].min : right_min - 1
        witness = first_congruence_value(left_min, max, left.fetch("modulus"), left.fetch("remainder"))
        return witness if witness
      end
      if right_max && (left_max.nil? || left_max > right_max)
        min = left_min ? [left_min, right_max + 1].max : right_max + 1
        witness = first_congruence_value(min, left_max, left.fetch("modulus"), left.fetch("remainder"))
        return witness if witness
      end

      overlap_min = if left_min && right_min then [left_min, right_min].max else left_min || right_min end
      overlap_max = if left_max && right_max then [left_max, right_max].min else left_max || right_max end
      return if overlap_min && overlap_max && overlap_min > overlap_max

      congruence_difference_witness(left, right, overlap_min, overlap_max)
    end

    def integer_predicate_difference_witness(left, right)
      return if left["empty"] && right["empty"]
      return first_congruence_value(right["min"], right["max"], right.fetch("modulus"), right.fetch("remainder")) if left["empty"]
      return first_congruence_value(left["min"], left["max"], left.fetch("modulus"), left.fetch("remainder")) if right["empty"]

      range_difference_witness(left, right) || range_difference_witness(right, left)
    end

    def lean_integer_candidate_parameter(candidate)
      /\A([a-zA-Z_]\w*)\.is_a\?\(Integer\)\z/.match(candidate.fetch("precondition", ""))&.[](1)
    end

    def lean_integer_candidate_body(candidate, parameter: nil)
      return unless candidate.is_a?(Hash)
      parameter ||= lean_integer_candidate_parameter(candidate)
      return unless parameter&.match?(/\A[a-zA-Z_]\w*\z/)
      return unless candidate["precondition"] == "#{parameter}.is_a?(Integer)"

      escaped = Regexp.escape(parameter)
      expression = candidate["postcondition_expr"].to_s
      constant = /\A(?:#{escaped}\.is_a\?\(Integer\) && )?(true|false)\z/.match(expression)
      interval = /\A(-?\d+) <= #{escaped} && #{escaped} <= (-?\d+)(?: && \(#{escaped} % ([1-9]\d*) == (0|[1-9]\d*)\))?\z/.match(expression)
      lower = /\A#{escaped} >= (-?\d+)\z/.match(expression)
      upper = /\A#{escaped} <= (-?\d+)\z/.match(expression)
      congruence = /\A#{escaped} % ([1-9]\d*) == (0|[1-9]\d*)\z/.match(expression)
      lean_int = ->(value) { value.negative? ? "(-#{value.abs} : Int)" : "(#{value} : Int)" }

      if constant
        constant[1] == "true" ? "decide True" : "decide False"
      elsif interval
        lo, hi = interval[1].to_i, interval[2].to_i
        return if lo > hi
        return if interval[3] && interval[4].to_i >= interval[3].to_i

        conditions = ["#{lean_int.call(lo)} ≤ #{parameter}", "#{parameter} ≤ #{lean_int.call(hi)}"]
        conditions << "#{parameter} % #{interval[3]} = #{interval[4]}" if interval[3]
        "decide (#{conditions.join(' ∧ ')})"
      elsif lower
        "decide (#{parameter} ≥ #{lean_int.call(lower[1].to_i)})"
      elsif upper
        "decide (#{parameter} ≤ #{lean_int.call(upper[1].to_i)})"
      elsif congruence
        modulus, remainder = congruence.captures.map(&:to_i)
        return if remainder >= modulus

        "decide (#{parameter} % #{modulus} = #{remainder})"
      end
    end

    def ambiguity_lean_source(candidates, witness: nil, pair: nil)
      rows = Array(candidates)
      parameter = "x"
      propositions = rows.map do |candidate|
        body = lean_integer_candidate_body(candidate, parameter: lean_integer_candidate_parameter(candidate))
        next unless body

        proposition = if body == "decide True"
                        "True"
                      elsif body == "decide False"
                        "False"
                      else
                        body.sub(/\Adecide \(/, "").sub(/\)\z/, "")
                      end
        proposition.gsub(lean_integer_candidate_parameter(candidate), parameter)
      end
      return if propositions.any?(&:nil?)

      lines = ["import Lean.Elab.Tactic.Omega", "set_option autoImplicit false", "", "namespace Rails.GeneratedIntegerAmbiguity", ""]
      propositions.each_with_index { |prop, index| lines << "def candidate_#{index} (x : Int) : Prop := #{prop}" }
      theorem_names = []
      pairs = if pair
                [pair]
              else
                (1...rows.length).map { |right| [0, right] }
              end
      pairs.each do |left, right|
        name = witness ? "pair_#{left}_#{right}_disagrees" : "pair_#{left}_#{right}_equivalent"
        theorem_names << name
        if witness
          value = witness.negative? ? "(-#{witness.abs} : Int)" : "(#{witness} : Int)"
          lines << "theorem #{name} : (candidate_#{left} #{value} ∧ ¬ candidate_#{right} #{value}) ∨ (¬ candidate_#{left} #{value} ∧ candidate_#{right} #{value}) := by"
          lines << "  by_cases h : candidate_#{left} #{value} <;> by_cases k : candidate_#{right} #{value} <;> simp_all [candidate_#{left}, candidate_#{right}]"
        else
          lines << "theorem #{name} : ∀ x : Int, candidate_#{left} x ↔ candidate_#{right} x := by"
          lines << "  intro x"
          lines << "  change (#{propositions[left]}) ↔ (#{propositions[right]})"
          lines << "  omega"
        end
        lines << "#print axioms #{name}"
      end
      lines.concat(["", "end Rails.GeneratedIntegerAmbiguity", ""])
      [lines.join("\n"), theorem_names]
    end

    def verify_candidate_ambiguity_lean(candidates, witness: nil, pair: nil, repo_root: File.expand_path("../..", __dir__))
      generated = ambiguity_lean_source(candidates, witness: witness, pair: pair)
      return { "status" => "unknown", "reason" => "unsupported_candidate_semantics" } unless generated

      source, theorem_names = generated
      version_output, _version_error, version_status, version_timed_out =
        RSpecExpectationExtractor.capture_runtime({}, "lake", "env", "lean", "--version", chdir: repo_root)
      return { "status" => "unknown", "reason" => "lean_version_check_timed_out", "timed_out" => true } if version_timed_out
      return { "status" => "unknown", "reason" => "project_lean_toolchain_unavailable" } unless version_status.success?

      stdout, stderr, process_status, timed_out = RSpecExpectationExtractor.capture_runtime(
        {}, "lake", "env", "lean", "--stdin", stdin_data: source, chdir: repo_root
      )
      return { "status" => "unknown", "reason" => "lean_ambiguity_check_timed_out", "timed_out" => true,
               "scope" => witness ? "integer_disagreement_witness" : "all_integer_candidate_equivalence",
               "command" => "lake env lean --stdin", "lean_version" => version_output.strip,
               "source_sha256" => Digest::SHA256.hexdigest(source), "lean_source" => source,
               "theorem_names" => theorem_names, "stdout" => stdout, "stderr" => stderr } if timed_out
      reports = theorem_names.to_h do |theorem|
        full_name = "Rails.GeneratedIntegerAmbiguity.#{theorem}"
        match = stdout.match(/'#{Regexp.escape(full_name)}' depends on axioms: \[([^\]]*)\]/)
        [theorem, match ? match[1].split(", ").reject(&:empty?) : (stdout.include?("'#{full_name}' does not depend on any axioms") ? [] : nil)]
      end
      forbidden = reports.values.compact.flatten.uniq - %w[propext Classical.choice Quot.sound]
      { "status" => process_status.success? && reports.values.none?(&:nil?) && forbidden.empty? ? "lean_checked" : "lean_check_failed",
        "scope" => witness ? "integer_disagreement_witness" : "all_integer_candidate_equivalence",
        "command" => "lake env lean --stdin", "lean_version" => version_output.strip,
        "exit_code" => process_status.exitstatus, "source_sha256" => Digest::SHA256.hexdigest(source),
        "lean_source" => source, "theorem_names" => theorem_names, "axiom_dependencies" => reports,
        "forbidden_axioms" => forbidden, "stdout" => stdout, "stderr" => stderr }
    rescue SystemCallError => error
      { "status" => "unknown", "reason" => "lean_runner_unavailable", "error_class" => error.class.name }
    end

    # Proves only that generated candidates agree with every recorded training
    # observation. It does not prove that a candidate generalizes to unobserved
    # inputs or matches a normative business rule.
    def candidate_consistency_lean_source(candidate_set)
      candidates = Array(candidate_set["candidates"])
      examples = Array(candidate_set["training_examples_checked"])
      return if candidates.empty? || examples.empty?
      if candidate_set["candidate_family"] == "integer_collection_return"
        return unless valid_integer_collection_return_holdout_set?(candidate_set, candidates)
        return unless examples.all? do |example|
          example.is_a?(Hash) && example["input"].is_a?(Array) && example["input"].all? { |value| LookupRules.serializable?(value) } &&
            example["output"].is_a?(Array) && example["output"].all? { |value| value.is_a?(Integer) } &&
            example["members"].is_a?(Array) && example["members"].any? && example["members"].all? { |value| value.is_a?(Integer) } &&
            %w[to not_to].include?(example["polarity"]) && example["evidence_id"].is_a?(String) && !example["evidence_id"].empty?
        end
        lines = ["set_option autoImplicit false", ""]
        theorem_names = []
        candidates.each_with_index do |candidate, candidate_index|
          function_name = "candidate_#{candidate_index}"
          singleton_input = candidate["candidate_kind"] == "integer_collection_singleton_input"
          range_from_zero = candidate["candidate_kind"] == "integer_collection_range_from_zero"
          range_by_step = candidate["candidate_kind"] == "integer_collection_range_by_step"
          affine_map = candidate["candidate_kind"] == "integer_collection_affine_map"
          if singleton_input
            parameter = "input_#{candidate_index}"
            lines << "def #{function_name} (#{parameter} : Int) : List Int := [#{parameter}]"
          elsif range_from_zero
            parameter = "input_#{candidate_index}"
            lines << "def #{function_name} (#{parameter} : Int) : List Int := " \
                     "if #{parameter} < 0 then [] else (List.range (#{parameter}.toNat + 1)).map Int.ofNat"
          elsif range_by_step
            parameter = "input_#{candidate_index}"
            step = candidate.fetch("step")
            lines << "def #{function_name} (#{parameter} : Int) : List Int := " \
                     "if #{parameter} < 0 then [] else (List.range (#{parameter}.toNat / #{step} + 1)).map (fun index => Int.ofNat (index * #{step}))"
          elsif affine_map
            parameter = "input_#{candidate_index}"
            expressions = candidate.fetch("affine_offsets").map do |slope, offset|
              "(#{slope} * #{parameter} + #{offset})"
            end
            lines << "def #{function_name} (#{parameter} : Int) : List Int := [#{expressions.join(", ")}]"
          else
            output = candidate.fetch("outputs").first
            lines << "def #{function_name} : List Int := [#{output.join(", ")}]"
          end
          examples.each_with_index do |example, example_index|
            observed = example.fetch("output")
            expected_output = "[#{observed.join(", ")}]"
            output_theorem = "#{function_name}_matches_training_#{example_index}"
            candidate_value = function_name
            if singleton_input || range_from_zero || range_by_step || affine_map
              input = example.fetch("input").first
              lean_input = input.negative? ? "(-#{input.abs} : Int)" : "(#{input} : Int)"
              lines << "theorem #{output_theorem} : #{function_name} #{lean_input} = #{expected_output} := by decide"
              candidate_value = "(#{function_name} #{lean_input})"
            else
              lines << "theorem #{output_theorem} : #{function_name} = #{expected_output} := by decide"
            end
            lines << "#print axioms #{output_theorem}"
            theorem_names << output_theorem
            members = example.fetch("members")
            member_list = "[#{members.join(", ")}]"
            predicate = example.fetch("polarity") == "to" ? "#{candidate_value}.contains member" : "!(#{candidate_value}.contains member)"
            matcher_theorem = "#{function_name}_satisfies_matcher_#{example_index}"
            lines << "theorem #{matcher_theorem} : (#{member_list} : List Int).all (fun member => #{predicate}) = true := by decide"
            lines << "#print axioms #{matcher_theorem}"
            theorem_names << matcher_theorem
          end
        end
        return [lines.join("\n") + "\n", theorem_names]
      end
      if candidate_set["candidate_family"] == "rational_range_predicate"
        return unless examples.all? do |example|
          pair = example.is_a?(Hash) && example["input"]
          pair.is_a?(Array) && pair.length == 2 && pair.all? { |part| part.is_a?(Integer) } &&
            pair[1].positive? && [true, false].include?(example["output"]) &&
            example["evidence_id"].is_a?(String) && !example["evidence_id"].empty?
        end

        lines = ["set_option autoImplicit false", ""]
        theorem_names = []
        candidates.each_with_index do |candidate, candidate_index|
          range = candidate["range"]
          body = rational_range_lean_body(range)
          return unless body

          function_name = "candidate_#{candidate_index}"
          lines << "def #{function_name} (result : Rat) : Bool := #{body}"
          examples.each_with_index do |example, example_index|
            theorem = "#{function_name}_matches_training_#{example_index}"
            expected = example.fetch("output") ? "true" : "false"
            numerator, denominator = example.fetch("input")
            lines << "theorem #{theorem} : #{function_name} (Rat.divInt #{numerator} #{denominator}) = #{expected} := by decide"
            lines << "#print axioms #{theorem}"
            theorem_names << theorem
          end
        end
        return [lines.join("\n") + "\n", theorem_names]
      end

      return unless examples.all? do |example|
        example.is_a?(Hash) && example["input"].is_a?(Integer) && [true, false].include?(example["output"]) &&
          example["evidence_id"].is_a?(String) && !example["evidence_id"].empty?
      end

      lines = ["set_option autoImplicit false", ""]
      theorem_names = []
      candidates.each_with_index do |candidate, candidate_index|
        parameter = lean_integer_candidate_parameter(candidate)
        body = lean_integer_candidate_body(candidate)
        return unless body && parameter

        function_name = "candidate_#{candidate_index}"
        lines << "def #{function_name} (#{parameter} : Int) : Bool := #{body}"
        examples.each_with_index do |example, example_index|
          theorem = "#{function_name}_matches_training_#{example_index}"
          expected = example.fetch("output") ? "true" : "false"
          value = example.fetch("input")
          lean_value = value.negative? ? "(-#{value.abs} : Int)" : "(#{value} : Int)"
          lines << "theorem #{theorem} : #{function_name} #{lean_value} = #{expected} := by decide"
          lines << "#print axioms #{theorem}"
          theorem_names << theorem
        end
      end
      [lines.join("\n") + "\n", theorem_names]
    end

    # Compares each generated hypothesis with runtime-confirmed examples that
    # were excluded from synthesis. A holdout match is finite evidence only;
    # it never changes normative approval or upgrades the candidate to a proof.
    def evaluate_candidate_holdout(candidate_set, expectations:)
      candidates = Array(candidate_set.is_a?(Hash) && candidate_set["candidates"])
      rows = Array(expectations)
      unless candidates.any? && rows.any?
        return { "status" => "unknown", "reason" => "candidate_or_holdout_examples_missing",
                 "candidate_results" => [], "normative_approved" => false }
      end
      if candidate_set["candidate_family"] == "integer_bounds" && !valid_integer_bounds_holdout_set?(candidate_set, candidates)
        return { "status" => "unknown", "reason" => "integer_bounds_candidate_shape_invalid",
                 "candidate_results" => [], "normative_approved" => false }
      end
      if candidate_set["candidate_family"] == "integer_collection_return" && !valid_integer_collection_return_holdout_set?(candidate_set, candidates)
        return { "status" => "unknown", "reason" => "integer_collection_candidate_shape_invalid",
                 "candidate_results" => [], "normative_approved" => false }
      end

      candidate_ids = candidates.map { |candidate| candidate.is_a?(Hash) ? candidate["candidate_id"] : nil }
      if candidate_ids.any? { |id| !id.is_a?(String) || id.empty? } || candidate_ids.uniq.length != candidate_ids.length
        return { "status" => "unknown", "reason" => "candidate_ids_missing_or_duplicated",
                 "candidate_results" => [], "normative_approved" => false }
      end

      holdout_ids = rows.map { |expectation| expectation.is_a?(Hash) ? expectation["expectation_id"] : nil }
      if holdout_ids.any? { |id| !id.is_a?(String) || id.empty? } || holdout_ids.uniq.length != holdout_ids.length
        return { "status" => "unknown", "reason" => "holdout_expectation_ids_missing_or_duplicated",
                 "candidate_results" => [], "normative_approved" => false }
      end
      training_ids = Array(candidate_set["training_examples_checked"]).filter_map do |example|
        example["evidence_id"] if example.is_a?(Hash)
      end
      training_ids.concat(candidates.flat_map { |candidate| Array(candidate["evidence_ids"]) })
      overlap = holdout_ids & training_ids
      unless overlap.empty?
        return { "status" => "unknown", "reason" => "holdout_overlaps_training_evidence",
                 "overlapping_expectation_ids" => overlap.sort, "candidate_results" => [],
                 "normative_approved" => false }
      end
      training_groups = Array(candidate_set["training_example_group_ids"])
      if candidate_set["training_example_groups_complete"] == false
        return { "status" => "unknown", "reason" => "training_example_group_ids_missing",
                 "candidate_results" => [], "normative_approved" => false }
      end
      holdout_group_ids = rows.map do |expectation|
        expectation.is_a?(Hash) ? expectation["example_id"] : nil
      end
      if training_groups.any? && holdout_group_ids.any? { |id| !id.is_a?(String) || id.empty? }
        return { "status" => "unknown", "reason" => "holdout_example_group_ids_missing",
                 "candidate_results" => [], "normative_approved" => false }
      end
      holdout_groups = holdout_group_ids.compact.uniq
      group_overlap = training_groups & holdout_groups
      unless group_overlap.empty?
        return { "status" => "unknown", "reason" => "holdout_overlaps_training_example_group",
                 "overlapping_example_ids" => group_overlap.sort, "candidate_results" => [],
                 "normative_approved" => false }
      end

      declared_target = candidate_set["target"]
      if declared_target.is_a?(Hash)
        target_identity = normalized_target_identity(declared_target)
        return { "status" => "unknown", "reason" => "candidate_target_identity_invalid",
                 "candidate_results" => [], "normative_approved" => false } unless target_identity

        target_class, target_method = target_identity
        foreign = rows.select do |expectation|
          operation = expectation.is_a?(Hash) ? expectation["operation"] : nil
          operation.is_a?(Hash) &&
            ((operation["receiver"] && operation["receiver"] != target_class) ||
             (operation["method"] && operation["method"] != target_method))
        end
        unless foreign.empty?
          return { "status" => "unknown", "reason" => "holdout_target_mismatch",
                   "expectation_ids" => foreign.map { |expectation| expectation["expectation_id"] }.sort,
                   "candidate_results" => [], "normative_approved" => false }
        end
      end

      candidate_results = candidates.map do |candidate|
        predictions = rows.map do |expectation|
          next { "expectation_id" => expectation["expectation_id"], "status" => "unknown" } unless
            candidate_eligible_expectation?(expectation)

          matcher = expectation["matcher"] || {}
          polarity = matcher["polarity"].to_s
          name = matcher["name"].to_s
          family = candidate_set["candidate_family"]
          rational_range = family == "rational_range_predicate"
          predicate = family == "predicate"
          return_predicate = family == "return_predicate"
          class_predicate = family == "class_predicate"
          polynomial = family == "integer_polynomial"
          affine_bounds = family == "affine_bounds"
          integer_bounds = family == "integer_bounds"
          integer_collection_return = family == "integer_collection_return"
          string_family = {
            "prefix" => RailsFormal::PrefixRules,
            "exclude_prefix" => RailsFormal::ExcludePrefixRules,
            "substring" => RailsFormal::SubstringRules,
            "exclude_substring" => RailsFormal::ExcludeSubstringRules
          }[candidate_set["candidate_family"]]
          allowed_matchers = %w[eq be eql equal assert_equal assert_eq refute_equal]
          allowed_matchers.concat(%w[start_with end_with include assert_includes refute_includes]) if string_family
          allowed_matchers << "be_between" if rational_range
          allowed_matchers.concat(%w[be be_even be_odd be_positive be_negative be_zero be_between be_within]) if integer_bounds
          allowed_matchers.concat(%w[include a_collection_including assert_includes refute_includes]) if integer_collection_return
          allowed_matchers.concat(%w[be_truthy be_falsey be_falsy be_nil refute_nil wont_be_nil wont_be
                                     be_empty assert_empty must_be_empty respond_to assert_respond_to
                                     must_respond_to refute_respond_to wont_respond_to exist be_frozen]) if return_predicate
          allowed_matchers.concat(RailsFormal::ClassCheckRules::INSTANCE_MATCHERS +
                                  RailsFormal::ClassCheckRules::KIND_MATCHERS) if class_predicate
          comparison_operator = matcher["operator"]
          comparison_matcher = %w[== != < <= > >=].include?(comparison_operator) &&
                               (%w[be > be >= be < be <=].include?(name) ||
                                (integer_bounds && %w[be_positive be_negative be_zero be_between be_within].include?(name)))
          allowed_matchers << name if %w[be > be >= be < be <= > >= < <=].include?(name) &&
                                         %w[== != < <= > >=].include?(comparison_operator)
          unless %w[to not_to].include?(polarity) && allowed_matchers.include?(name)
            next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                   "reason" => "unsupported_holdout_matcher" }
          end

          args = expectation.dig("operation", "args")
          observed = expectation["observed_value"]
          predicted = if polynomial
                        terms = candidate_set["terms"]
                        coefficients = candidate["coefficients"]
                        args.is_a?(Array) && args.length == candidate_set["arity"] && args.all?(Integer) &&
                          terms.is_a?(Array) && coefficients.is_a?(Array) && terms.length == coefficients.length &&
                          IntegerPolynomial.dot(coefficients, IntegerPolynomial.features(terms, args))
                      elsif affine_bounds
                        coefficients = candidate["coefficients"]
                        args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer) &&
                          coefficients.is_a?(Array) && coefficients.length == 2 && coefficients.all?(Integer) &&
                          coefficients[0] * args.first + coefficients[1]
                      elsif integer_bounds
                        intervals = Array(candidate_set["intervals"])
                        index = intervals.index { |interval| interval["input"] == args }
                        index && Array(candidate["outputs"])[index]
                      elsif integer_collection_return
                        if candidate["candidate_kind"] == "integer_collection_singleton_input"
                          args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer) ? [args.first] : nil
                        elsif candidate["candidate_kind"] == "integer_collection_range_from_zero"
                          if args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer)
                            args.first.negative? ? [] : (0..args.first).to_a
                          end
                        elsif candidate["candidate_kind"] == "integer_collection_range_by_step"
                          step = candidate["step"]
                          if args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer) && step.is_a?(Integer) && step.positive?
                            args.first.negative? ? [] : (0..args.first).step(step).to_a
                          end
                        elsif candidate["candidate_kind"] == "integer_collection_affine_map"
                          offsets = candidate["affine_offsets"]
                          if args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer) &&
                             offsets.is_a?(Array) && offsets.any? && offsets.all? { |pair| pair.is_a?(Array) && pair.length == 2 && pair.all?(Integer) }
                            offsets.map { |slope, offset| slope * args.first + offset }
                          end
                        else
                          candidate.dig("outputs", 0)
                        end
                      elsif candidate_set["candidate_family"] == "rational_range_predicate"
                        range = candidate["range"]
                        args.is_a?(Array) && args.empty? && range &&
                          rational_range_accepts?(range, observed)
                      elsif predicate && candidate["tree"]
                        if args.is_a?(Array) && RailsFormal::PredicateRules.applicable?(candidate_set, args)
                          RailsFormal::PredicateRules.evaluate(candidate.fetch("tree"), args)
                        end
                      elsif return_predicate
                        evaluate_return_predicate(candidate_set["output_interpretation"], observed, expectation)
                      elsif class_predicate
                        class_predicate_value(candidate_set["output_interpretation"], expectation)
                      elsif string_family
                        string_candidate_holdout_output(candidate_set, candidate, args)
                      else
                        rule = integer_candidate(candidate)
                        args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer) && rule &&
                          rule.fetch("eval").call(args.first)
                      end
          valid_prediction = if integer_collection_return
                               predicted.is_a?(Array) && predicted.all? { |value| value.is_a?(Integer) }
                             elsif string_family
                               predicted.is_a?(String)
                             elsif polynomial || affine_bounds || integer_bounds
                               predicted.is_a?(Integer)
                             else
                               [true, false].include?(predicted)
                             end
          unless valid_prediction
            next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                   "reason" => "unsupported_holdout_input" }
          end

          if string_family
            matched = string_candidate_holdout_match?(string_family, candidate_set["candidate_family"],
                                                      expectation, predicted)
            next { "expectation_id" => expectation["expectation_id"], "input" => args,
                   "predicted" => predicted, "observed_expected" => observed,
                   "status" => matched ? "matched" : "counterexample" }
          end

          if integer_collection_return
            runtime_evidence = Array(expectation["runtime_evidence"])
            operation = expectation["operation"]
            evidence_valid = runtime_evidence.any? && observed.is_a?(Array) && observed.all?(Integer) &&
              runtime_evidence.all? do |event|
                sample = event.is_a?(Hash) ? event["sample"] : nil
                event.is_a?(Hash) && event["outcome"] == "passed" && event["target_serializable"] == true &&
                  event["observed_value"] == observed &&
                  (event["execution_id"] == expectation["expectation_id"] || event["expectation_id"] == expectation["expectation_id"]) &&
                  (sample.nil? || (sample.is_a?(Hash) && sample["args"] == operation&.dig("args")))
              end
            next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                   "reason" => "runtime_observation_evidence_mismatch" } unless evidence_valid

            members = expectation["expected_members"]
            members = expectation["expected_value"].is_a?(Array) ? expectation["expected_value"] : [expectation["expected_value"]] unless members.is_a?(Array)
            matcher_holds = if %w[include a_collection_including assert_includes refute_includes].include?(name)
                              members.all?(Integer) && members.any? && members.all? { |member| observed.include?(member) }
            else
                              false
            end
            matcher_holds = !matcher_holds if polarity == "not_to"
            next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                   "reason" => "runtime_observation_does_not_match_holdout_assertion" } unless matcher_holds

            next { "expectation_id" => expectation["expectation_id"], "input" => args,
                   "predicted" => predicted, "observed_expected" => observed,
                   "status" => predicted == observed ? "matched" : "counterexample" }
          end

          if integer_bounds
            runtime_evidence = Array(expectation["runtime_evidence"])
            operation = expectation["operation"]
            evidence_valid = runtime_evidence.any? && runtime_evidence.all? do |event|
              sample = event.is_a?(Hash) ? event["sample"] : nil
              event.is_a?(Hash) && event["outcome"] == "passed" && event["target_serializable"] == true &&
                event["observed_value"] == observed &&
                (event["execution_id"] == expectation["expectation_id"] ||
                 event["expectation_id"] == expectation["expectation_id"]) &&
                (sample.nil? || (sample.is_a?(Hash) && sample["args"] == operation&.dig("args")))
            end
            next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                   "reason" => "runtime_observation_evidence_mismatch" } unless evidence_valid

            matches = if name == "be_even" || name == "be_odd"
                        parity = expectation["parity"] || (name == "be_even" ? "even" : "odd")
                        RailsFormal::IntegerParity.accepts?(parity, predicted)
                      elsif comparison_matcher && expectation["expected_value"].is_a?(Integer)
                        result = predicted.public_send(comparison_operator, expectation["expected_value"])
                        polarity == "not_to" ? !result : result
                      else
                        nil
                      end
            next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                   "reason" => "unsupported_bounds_holdout_matcher" } unless [true, false].include?(matches)

            observed_valid = if name == "be_even" || name == "be_odd"
                               RailsFormal::IntegerParity.accepts?(expectation["parity"] || (name == "be_even" ? "even" : "odd"), observed)
                             elsif comparison_matcher && expectation["expected_value"].is_a?(Integer)
                               result = observed.is_a?(Integer) && observed.public_send(comparison_operator, expectation["expected_value"])
                               polarity == "not_to" ? !result : result
                             else
                               false
                             end
            next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                   "reason" => "runtime_observation_does_not_match_holdout_assertion" } unless observed_valid

            next { "expectation_id" => expectation["expectation_id"], "input" => args,
                   "predicted" => predicted, "observed_expected" => observed,
                   "status" => matches ? "matched" : "counterexample" }
          end

          expected = if return_predicate
                       true
                     elsif class_predicate
                       true
                     elsif rational_range && name == "be_between"
                       polarity == "to"
                     elsif comparison_matcher &&
                           (predicted.is_a?(Integer) || expectation["expected_value"].is_a?(Integer))
                       expectation["expected_value"]
                     else
                       expectation["expected_value"]
                     end
          expected = !expected if !rational_range && !return_predicate && !comparison_matcher &&
                                  polarity == "not_to" && [true, false].include?(expected)
          unless expected.is_a?(Integer) || [true, false].include?(expected)
            next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                   "reason" => "unsupported_holdout_expected_value" }
          end
          if return_predicate
            assertion_matches = return_predicate_assertion?(candidate_set["output_interpretation"], name, polarity,
                                                            observed, expectation)
            unless assertion_matches == true
              next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                     "reason" => "runtime_observation_does_not_match_holdout_assertion" }
            end
            { "expectation_id" => expectation["expectation_id"], "input" => args,
              "predicted" => predicted, "observed_expected" => true,
              "status" => predicted == true ? "matched" : "counterexample" }
          elsif class_predicate
            assertion_matches = class_predicate_assertion?(candidate_set["output_interpretation"], name, polarity,
                                                            expectation["expected_value"], expectation)
            unless assertion_matches == true
              next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                     "reason" => "runtime_observation_does_not_match_holdout_assertion" }
            end
            { "expectation_id" => expectation["expectation_id"], "input" => args,
              "predicted" => predicted, "observed_expected" => true,
              "status" => predicted == true ? "matched" : "counterexample" }
          elsif comparison_matcher
            observed_matches = observed.is_a?(Integer) && expected.is_a?(Integer) &&
                               observed.public_send(comparison_operator, expected)
            observed_matches = !observed_matches if polarity == "not_to"
            unless observed_matches
              next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                     "reason" => "runtime_observation_does_not_match_holdout_assertion" }
            end
            { "expectation_id" => expectation["expectation_id"], "input" => args,
              "predicted" => predicted, "observed_expected" => observed,
              "status" => predicted == observed ? "matched" : "counterexample" }
          elsif predicate && name == "be_between"
            next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                   "reason" => "unsupported_holdout_matcher" }
          elsif rational_range && name == "be_between"
            observed_range = expectation["expected_value"]
            lower = observed_range.is_a?(Hash) ? rational_pair(observed_range["min"]) : nil
            upper = observed_range.is_a?(Hash) ? rational_pair(observed_range["max"]) : nil
            range_observation = lower && upper && [true, false].include?(observed_range["exclusive"]) &&
                                rational_range_accepts?({ "lower" => lower, "upper" => upper,
                                                          "exclusive" => observed_range["exclusive"] }, observed)
            matcher_passed = polarity == "to" ? range_observation : !range_observation
            unless [true, false].include?(range_observation) && matcher_passed
              next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                     "reason" => "runtime_observation_does_not_match_holdout_assertion" }
            end
          elsif expectation["observed_value"] != expected
            next { "expectation_id" => expectation["expectation_id"], "status" => "unknown",
                   "reason" => "runtime_observation_does_not_match_holdout_assertion" }
          end

          { "expectation_id" => expectation["expectation_id"], "input" => args,
            "predicted" => predicted, "observed_expected" => expected,
            "status" => predicted == expected ? "matched" : "counterexample" }
        end
        statuses = predictions.map { |row| row.fetch("status") }
        { "candidate_id" => candidate["candidate_id"], "status" => statuses.include?("unknown") ? "unknown" :
          statuses.include?("counterexample") ? "counterexample" : "matched_on_holdout",
          "predictions" => predictions }
      end

      status = if candidate_results.any? { |result| result["status"] == "unknown" }
                 "unknown"
               elsif candidate_results.all? { |result| result["status"] == "matched_on_holdout" }
                 "matched_on_holdout"
               else
                 "holdout_discriminated_candidates"
               end
      { "status" => status, "scope" => "finite_holdout_examples_only",
        "candidate_results" => candidate_results, "normative_approved" => false }
    end

    def valid_integer_bounds_holdout_set?(candidate_set, candidates)
      intervals = candidate_set["intervals"]
      return false unless intervals.is_a?(Array) && intervals.any?
      return false unless intervals.all? do |interval|
        interval.is_a?(Hash) && interval["input"].is_a?(Array) && interval["input"].any? &&
          interval["input"].all?(Integer) && (interval["lower"].nil? || interval["lower"].is_a?(Integer)) &&
          (interval["upper"].nil? || interval["upper"].is_a?(Integer)) && interval["excluded"].is_a?(Array) &&
          interval["excluded"].all?(Integer)
      end
      inputs = intervals.map { |interval| interval["input"] }
      return false unless inputs.uniq.length == inputs.length

      training_rows = candidate_set["training_examples_checked"]
      return false unless training_rows.is_a?(Array) && training_rows.any?

      regenerated = IntegerBounds.synthesize(training_rows, "bounds", candidate_set["target"])
      return false unless regenerated["status"] == "candidates_generated" && regenerated["intervals"] == intervals
      generated_by_id = regenerated.fetch("candidates").to_h { |candidate| [candidate.fetch("candidate_id"), candidate] }

      candidates.all? do |candidate|
        outputs = candidate["outputs"]
        outputs.is_a?(Array) && outputs.length == intervals.length && outputs.each_with_index.all? do |output, index|
          output.is_a?(Integer) && IntegerBounds.accepts?(intervals[index], output)
        end && candidate["candidate_id"] == Digest::SHA256.hexdigest(
          JSON.generate([candidate_set["target"], "bounds", intervals, outputs])
        ) && generated_by_id[candidate["candidate_id"]] == candidate
      end
    rescue TypeError
      false
    end

    def valid_integer_collection_return_holdout_set?(candidate_set, candidates)
      examples = candidate_set["training_examples_checked"]
      target = normalized_target_identity(candidate_set["target"])
      return false unless target && examples.is_a?(Array) && !examples.empty? && candidates.any?
      return false unless candidate_set["kind"] == KIND && %w[candidates_generated holdout_inconclusive].include?(candidate_set["status"]) &&
                          candidate_set["candidate_family"] == "integer_collection_return" &&
                          candidate_set["normative_approved"] == false
      return valid_integer_collection_hypothesis_set?(candidate_set, candidates, target, examples) if candidates.length > 1

      candidate = candidates.first
      singleton_input = candidate.is_a?(Hash) && candidate["candidate_kind"] == "integer_collection_singleton_input"
      range_from_zero = candidate.is_a?(Hash) && candidate["candidate_kind"] == "integer_collection_range_from_zero"
      range_by_step = candidate.is_a?(Hash) && candidate["candidate_kind"] == "integer_collection_range_by_step"
      affine_map = candidate.is_a?(Hash) && candidate["candidate_kind"] == "integer_collection_affine_map"
      dynamic_input = singleton_input || range_from_zero || range_by_step || affine_map
      expected_scope = if singleton_input then "singleton_input" elsif range_from_zero then "range_from_zero" elsif range_by_step then "integer_range_by_step" elsif affine_map then "integer_affine_array_function" else "constant_output_only" end
      outputs = candidate.is_a?(Hash) && candidate["outputs"]
      output = outputs.is_a?(Array) && !dynamic_input ? outputs.first : nil
      candidate_id = if singleton_input
                       "cand_integer_collection_singleton_input_#{Digest::SHA256.hexdigest(JSON.generate([target, "singleton_input"]))[0, 12]}"
                     elsif range_from_zero
                       "cand_integer_collection_range_from_zero_#{Digest::SHA256.hexdigest(JSON.generate([target, "range_from_zero"]))[0, 12]}"
                     elsif range_by_step && candidate["step"].is_a?(Integer) && candidate["step"].positive?
                       "cand_integer_collection_range_by_step_#{Digest::SHA256.hexdigest(JSON.generate([target, candidate["step"]]))[0, 12]}"
                     elsif affine_map && candidate["affine_offsets"].is_a?(Array)
                       "cand_integer_collection_affine_#{Digest::SHA256.hexdigest(JSON.generate([target, candidate["affine_offsets"]]))[0, 12]}"
                     else
                       "cand_integer_collection_constant_#{Digest::SHA256.hexdigest(JSON.generate([target, output]))[0, 12]}"
                     end
      expected_groups = examples.filter_map { |example| example["example_id"] if example.is_a?(Hash) }.uniq.sort
      groups_complete = examples.all? { |example| example.is_a?(Hash) && example["example_id"].is_a?(String) && !example["example_id"].empty? }
      provenance = candidate_set["provenance"]
      candidate_ids = candidates.map { |item| item.is_a?(Hash) ? item["candidate_id"] : nil }
      return false unless candidate_set["training_example_group_ids"] == expected_groups &&
                          candidate_set["training_example_groups_complete"] == groups_complete &&
                          candidate_ids.all? { |id| id.is_a?(String) && !id.empty? } && candidate_ids.uniq.length == candidate_ids.length &&
                          candidate_set["surviving_candidate_ids"] == candidate_ids &&
                          provenance.is_a?(Hash) && provenance["output_digest"] == Digest::SHA256.hexdigest(JSON.generate(candidates)) &&
                          provenance.dig("settings", "candidate_count") == candidates.length
      expected_kind = if singleton_input then "integer_collection_singleton_input" elsif range_from_zero then "integer_collection_range_from_zero" elsif range_by_step then "integer_collection_range_by_step" elsif affine_map then "integer_collection_affine_map" else "constant_integer_collection_return" end
      expected_mode = if singleton_input then "singleton_integer_input" elsif range_from_zero then "integer_range_from_zero" elsif range_by_step then "integer_range_by_step" elsif affine_map then "integer_affine_array" else "constant_integer_array" end
      expected_types = dynamic_input ? { "argument" => "integer", "return" => "integer_array" } : { "return" => "integer_array" }
      return false unless candidate_set["scope"] == expected_scope && candidate.is_a?(Hash) && candidate["candidate_kind"] == expected_kind &&
                          candidate["source_kind"].to_s.then { |kind| ALLOWED_SOURCE_KINDS.include?(kind) } &&
                          candidate["types"] == expected_types &&
                          candidate["scope"] == expected_scope && candidate["normative_approved"] == false &&
                          candidate["output_mode"] == expected_mode && (!range_by_step || (candidate["step"].is_a?(Integer) && candidate["step"].positive?)) &&
                          (!affine_map || (candidate["affine_offsets"].is_a?(Array) && candidate["affine_offsets"].any? && candidate["affine_offsets"].all? { |pair| pair.is_a?(Array) && pair.length == 2 && pair.all?(Integer) })) &&
                          outputs.is_a?(Array) && !outputs.empty? && outputs.all? { |row| row.is_a?(Array) && row.all?(Integer) } &&
                          (dynamic_input ? outputs == examples.map { |example| example["output"] }.uniq : outputs == [output]) &&
                          candidate["candidate_id"] == candidate_id &&
                          candidate["operation"] == target.join(".") && candidate["evidence_ids"] == examples.map { |example| example["evidence_id"] }

      examples.all? do |example|
        input = example.is_a?(Hash) && example["input"].is_a?(Array) && example["input"].length == 1 ? example["input"].first : nil
        expected_output = if singleton_input && input.is_a?(Integer)
                            [input]
                          elsif range_from_zero && input.is_a?(Integer)
                            input.negative? ? [] : (0..input).to_a
                          elsif range_by_step && input.is_a?(Integer) && candidate["step"].is_a?(Integer) && candidate["step"].positive?
                            input.negative? ? [] : (0..input).step(candidate["step"]).to_a
                          elsif affine_map && input.is_a?(Integer) && candidate["affine_offsets"].is_a?(Array)
                            candidate["affine_offsets"].map { |slope, offset| slope * input + offset }
                          else
                            output
                          end
        example.is_a?(Hash) && example["input"].is_a?(Array) && example["input"].all? { |value| LookupRules.serializable?(value) } &&
          (dynamic_input ? example["input"].length == 1 && example["input"].first.is_a?(Integer) && example["output"] == expected_output : example["output"] == output) &&
          example["members"].is_a?(Array) && example["members"].any? && example["members"].all?(Integer) &&
          %w[to not_to].include?(example["polarity"]) && example["evidence_id"].is_a?(String) && !example["evidence_id"].empty? &&
          (example["polarity"] == "to" ? example["members"].all? { |member| expected_output.include?(member) } : example["members"].none? { |member| expected_output.include?(member) })
      end
    rescue TypeError
      false
    end

    def valid_integer_collection_hypothesis_set?(candidate_set, candidates, target, examples)
      return false unless candidates.length == 2 && candidate_set["scope"] == "integer_array_function_templates"
      kinds = candidates.map { |candidate| candidate.is_a?(Hash) ? candidate["candidate_kind"] : nil }
      return false unless kinds.include?("constant_integer_collection_return") &&
                          (kinds.include?("integer_collection_range_from_zero") || kinds.include?("integer_collection_singleton_input") ||
                           kinds.include?("integer_collection_range_by_step"))
      return false unless candidate_set.dig("ambiguity", "status") == "multiple_candidates"

      rows = examples
      return false unless rows.all? do |example|
        input = example.is_a?(Hash) && example["input"]
        output = example.is_a?(Hash) && example["output"]
        input.is_a?(Array) && input.length == 1 && input.first.is_a?(Integer) && output.is_a?(Array) &&
          output.all?(Integer)
      end
      constant_output = rows.first.fetch("output")
      return false unless rows.all? { |example| example["output"] == constant_output }
      dynamic_kind = kinds.find { |kind| kind != "constant_integer_collection_return" }
      dynamic_candidate = candidates.find { |candidate| candidate["candidate_kind"] == dynamic_kind }
      step = dynamic_candidate && dynamic_candidate["step"]
      return false if dynamic_kind == "integer_collection_range_by_step" && !(step.is_a?(Integer) && step > 1)
      return false unless rows.all? do |example|
        input = example.fetch("input").first
        expected = case dynamic_kind
                   when "integer_collection_range_from_zero" then input.negative? ? [] : (0..input).to_a
                   when "integer_collection_range_by_step" then input.negative? ? [] : (0..input).step(step).to_a
                   else [input]
                   end
        example.fetch("output") == expected
      end

      expected_groups = rows.map { |example| example["example_id"] }.uniq.sort
      groups_complete = rows.all? { |example| example["example_id"].is_a?(String) && !example["example_id"].empty? }
      candidate_ids = candidates.map { |candidate| candidate["candidate_id"] }
      provenance = candidate_set["provenance"]
      return false unless candidate_set["training_example_group_ids"] == expected_groups &&
                          candidate_set["training_example_groups_complete"] == groups_complete &&
                          candidate_set["surviving_candidate_ids"] == candidate_ids &&
                          provenance.is_a?(Hash) && provenance["output_digest"] == Digest::SHA256.hexdigest(JSON.generate(candidates)) &&
                          provenance.dig("settings", "candidate_count") == candidates.length

      candidates.all? do |candidate|
        kind = candidate["candidate_kind"]
        dynamic = kind != "constant_integer_collection_return"
        candidate_step = candidate["step"]
        scope = kind == "integer_collection_range_from_zero" ? "range_from_zero" : (kind == "integer_collection_range_by_step" ? "integer_range_by_step" : (kind == "integer_collection_singleton_input" ? "singleton_input" : "constant_output_only"))
        mode = kind == "integer_collection_range_from_zero" ? "integer_range_from_zero" : (kind == "integer_collection_range_by_step" ? "integer_range_by_step" : (kind == "integer_collection_singleton_input" ? "singleton_integer_input" : "constant_integer_array"))
        types = dynamic ? { "argument" => "integer", "return" => "integer_array" } : { "return" => "integer_array" }
        outputs = dynamic ? rows.map { |example| example["output"] }.uniq : [constant_output]
        id_suffix = kind == "integer_collection_range_from_zero" ? "range_from_zero" : (kind == "integer_collection_range_by_step" ? candidate_step : (kind == "integer_collection_singleton_input" ? "singleton_input" : constant_output))
        prefix = kind == "integer_collection_range_from_zero" ? "cand_integer_collection_range_from_zero" :
          (kind == "integer_collection_range_by_step" ? "cand_integer_collection_range_by_step" : (kind == "integer_collection_singleton_input" ? "cand_integer_collection_singleton_input" : "cand_integer_collection_constant"))
        expected_id = "#{prefix}_#{Digest::SHA256.hexdigest(JSON.generate([target, id_suffix]))[0, 12]}"
        candidate["candidate_id"] == expected_id && candidate["source_kind"].to_s.then { |kind| ALLOWED_SOURCE_KINDS.include?(kind) } &&
          candidate["scope"] == scope && candidate["output_mode"] == mode && candidate["types"] == types &&
          (kind != "integer_collection_range_by_step" || (candidate_step.is_a?(Integer) && candidate_step > 1)) &&
          candidate["operation"] == target.join(".") && candidate["outputs"] == outputs &&
          candidate["evidence_ids"] == rows.map { |example| example["evidence_id"] } && candidate["normative_approved"] == false
      end && rows.all? do |example|
        example["members"].is_a?(Array) && example["members"].any? && example["members"].all?(Integer) &&
          %w[to not_to].include?(example["polarity"]) && example["evidence_id"].is_a?(String) && !example["evidence_id"].empty? &&
          (example["polarity"] == "to" ? example["members"].all? { |member| example["output"].include?(member) } :
                                           example["members"].none? { |member| example["output"].include?(member) })
      end
    rescue TypeError
      false
    end

    def prove_candidate_training_consistency(candidate_set, repo_root: File.expand_path("../..", __dir__))
      generated = candidate_consistency_lean_source(candidate_set)
      unless generated
        return { "status" => "unknown", "reason" => "candidate set lacks supported candidate semantics or complete training evidence" }
      end

      source, theorem_names = generated
      version_output, version_error, version_status, version_timed_out =
        RSpecExpectationExtractor.capture_runtime({}, "lake", "env", "lean", "--version", chdir: repo_root)
      if version_timed_out
        return { "status" => "unknown", "reason" => "lean_version_check_timed_out", "timed_out" => true,
                 "stderr" => version_error }
      end
      unless version_status.success?
        return {
          "status" => "unknown", "reason" => "project_lean_toolchain_unavailable",
          "exit_code" => version_status.exitstatus, "stderr" => version_error
        }
      end

      stdout, stderr, process_status, timed_out = RSpecExpectationExtractor.capture_runtime(
        {}, "lake", "env", "lean", "--stdin", stdin_data: source, chdir: repo_root
      )
      if timed_out
        return { "status" => "unknown", "reason" => "candidate_consistency_check_timed_out", "timed_out" => true,
                 "scope" => "training_example_consistency_only", "command" => "lake env lean --stdin",
                 "lean_version" => version_output.strip, "source_sha256" => Digest::SHA256.hexdigest(source),
                 "lean_source" => source, "theorem_names" => theorem_names, "stdout" => stdout, "stderr" => stderr }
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
      forbidden_axioms = reports.flat_map { |_theorem, axioms| Array(axioms) }.uniq - %w[propext Classical.choice Quot.sound]
      status = if process_status.success? && missing.empty? && forbidden_axioms.empty?
                 "lean_checked"
               elsif process_status.success?
                 "unknown"
               else
                 "lean_check_failed"
               end
      {
        "status" => status,
        "scope" => "training_example_consistency_only",
        "command" => "lake env lean --stdin",
        "lean_version" => version_output.strip,
        "exit_code" => process_status.exitstatus,
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "lean_source" => source,
        "theorem_names" => theorem_names,
        "axiom_dependencies" => reports,
        "missing_theorem_reports" => missing,
        "forbidden_axioms" => forbidden_axioms,
        "stdout" => stdout,
        "stderr" => stderr
      }
    rescue SystemCallError => error
      { "status" => "unknown", "reason" => "lean_runner_unavailable", "error_class" => error.class.name }
    end

    def supported_integer_boolean_expectation?(expectation)
      args = expectation.dig("operation", "args")
      return false unless args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer)
      return false unless [true, false].include?(expectation["expected_value"])

      matcher = expectation["matcher"] || {}
      return false unless %w[to not_to].include?(matcher["polarity"].to_s)
      return false unless %w[eq be eql equal assert_equal assert_eq refute_equal].include?(matcher["name"].to_s)

      metadata = expectation["input_types_and_units"]
      return true if metadata.nil? || metadata.empty?
      return false unless metadata.is_a?(Hash) && metadata.length == 1

      details = metadata.values.first
      details.is_a?(Hash) && (details["type"] || details[:type]).to_s == "integer"
    end

    def string_candidate_holdout_output(candidate_set, candidate, args)
      return unless args.is_a?(Array)

      return candidate.fetch("outputs").first if candidate["output_mode"] == "constant_output"

      row_index = Array(candidate_set["constraints"]).index { |row| row["input"] == args }
      row_index && candidate.fetch("outputs")[row_index]
    end

    def string_candidate_holdout_match?(family, domain, expectation, predicted)
      case domain
      when "prefix"
        family.accepts?(expectation["prefix_affix"], expectation["prefix_needle"], predicted)
      when "exclude_prefix"
        family.accepts?(expectation["exclude_prefix_affix"], expectation["exclude_prefix_needle"], predicted)
      when "substring"
        family.accepts?(expectation["substring_needle"], predicted)
      when "exclude_substring"
        family.accepts?(expectation["exclude_substring_needle"], predicted)
      else
        false
      end
    end

    def candidate_eligible_expectation?(expectation)
      return false unless expectation.is_a?(Hash) && expectation["extraction_status"] == "extracted"
      return false if expectation["hypothesis_only"]
      return false unless expectation["execution_status"] == "passed"
      return false unless expectation["runtime_match_status"] == "matched"

      true
    end

    def contradiction_evidence?(expectation)
      return false unless expectation.is_a?(Hash) && expectation["extraction_status"] == "extracted"
      return false if expectation["hypothesis_only"]
      return false unless %w[passed failed].include?(expectation["execution_status"])
      return false unless expectation["runtime_match_status"] == "matched"

      true
    end

    def dropped_expectation_reason(expectation)
      return expectation["unsupported_reason"] if expectation["unsupported_reason"]
      return expectation["hypothesis_only_reason"] || "hypothesis_only" if expectation["hypothesis_only"]

      execution_status = expectation["execution_status"]
      return "runtime_execution_missing" unless expectation.key?("execution_status")
      return "runtime_execution_#{execution_status}" if execution_status != "passed"

      runtime_status = expectation["runtime_match_status"]
      return "runtime_match_missing" unless expectation.key?("runtime_match_status")
      return "runtime_match_#{runtime_status}" if runtime_status != "matched"

      expectation["extraction_status"] || "missing_extraction_status"
    end

    def dropped_expectation_rows(expectations)
      Array(expectations).map do |expectation|
        { "expectation_id" => expectation.is_a?(Hash) ? expectation["expectation_id"] : nil,
          "reason" => expectation.is_a?(Hash) ? dropped_expectation_reason(expectation) : "invalid_expectation_shape" }
      end
    end

    def inferred_integer_parameter(expectations, args)
      return nil unless args.length == 1
      return nil unless args.first.is_a?(Integer)

      names = Array(expectations).filter_map do |expectation|
        metadata = expectation["input_types_and_units"]
        next unless metadata.is_a?(Hash)

        integer_names = metadata.filter_map do |name, details|
          detail = details.is_a?(Hash) ? details.transform_keys(&:to_s) : {}
          name.to_s if detail["type"] == "integer"
        end
        integer_names.first if integer_names.length == 1
      end.uniq
      return "amount_yen" if names.empty?

      names.length == 1 ? names.first : nil
    end

    def synthesize_candidates(expectations:, target:, source_kind: "deterministic_synthesis",
                              model: "deterministic-interval-synthesizer-v1", attempt: 1,
                              holdout_expectations: nil)
      candidate_set = synthesize_candidates_core(
        expectations: expectations, target: target, source_kind: source_kind, model: model, attempt: attempt
      )
      candidate_set["ambiguity"] ||= candidate_set_ambiguity(candidate_set["candidates"])
      return candidate_set unless holdout_expectations
      apply_finite_holdout(candidate_set, expectations: holdout_expectations, target: target)
    end

    def apply_finite_holdout(candidate_set, expectations:, target:, candidate_family: nil)
      candidate_set["target"] = target
      candidate_set["candidate_family"] = candidate_family if candidate_family
      unless candidate_set.key?("training_example_group_ids")
        checked_examples = Array(candidate_set["training_examples_checked"])
        candidate_set["training_example_group_ids"] = checked_examples.filter_map do |example|
          example["example_id"] if example.is_a?(Hash)
        end.uniq.sort
        candidate_set["training_example_groups_complete"] = checked_examples.any? && checked_examples.all? do |example|
          example.is_a?(Hash) && example["example_id"].is_a?(String) && !example["example_id"].empty?
        end
      end
      evaluation = evaluate_candidate_holdout(candidate_set, expectations: expectations)
      original_candidates = Array(candidate_set["candidates"])
      if original_candidates.empty?
        candidate_set["candidates_before_holdout"] = []
        candidate_set["surviving_candidate_ids"] = []
        candidate_set["holdout_rejected_candidate_ids"] = []
        candidate_set["holdout_rejected_candidates"] = []
        candidate_set["holdout_inconclusive_candidate_ids"] = []
        candidate_set["holdout_evaluation"] = evaluation
        candidate_set["status"] = if candidate_set["status"] == "no_candidates_found"
                                     "no_candidates_found"
                                   else
                                     "holdout_inconclusive"
                                   end
        candidate_set["normative_approved"] = false
        return candidate_set
      end
      unless original_candidates.all? do |candidate|
        candidate.is_a?(Hash) && candidate["candidate_id"].is_a?(String) && !candidate["candidate_id"].empty?
      end
        candidate_set["status"] = "unknown"
        candidate_set["candidates_before_holdout"] = []
        candidate_set["surviving_candidate_ids"] = []
        candidate_set["holdout_rejected_candidate_ids"] = []
        candidate_set["holdout_rejected_candidates"] = []
        candidate_set["holdout_inconclusive_candidate_ids"] = []
        candidate_set["holdout_evaluation"] = evaluation
        candidate_set["normative_approved"] = false
        return candidate_set
      end

      unless valid_holdout_evaluation_shape?(evaluation, original_candidates, expectations)
        candidate_set["status"] = "unknown"
        candidate_set["candidates_before_holdout"] = original_candidates.map { |candidate| candidate["candidate_id"] }
        candidate_set["surviving_candidate_ids"] = original_candidates.map { |candidate| candidate["candidate_id"] }
        candidate_set["holdout_rejected_candidate_ids"] = []
        candidate_set["holdout_rejected_candidates"] = []
        candidate_set["holdout_inconclusive_candidate_ids"] = original_candidates.map { |candidate| candidate["candidate_id"] }
        candidate_set["holdout_evaluation"] = {
          "status" => "unknown", "reason" => "holdout_evaluation_shape_invalid",
          "candidate_results" => [], "normative_approved" => false
        }
        candidate_set["normative_approved"] = false
        return candidate_set
      end

      results = Array(evaluation["candidate_results"]).to_h { |row| [row["candidate_id"], row["status"]] }
      conclusively_rejected = original_candidates.select { |candidate| results[candidate["candidate_id"]] == "counterexample" }
      surviving = original_candidates - conclusively_rejected
      unknown_candidates = surviving.select do |candidate|
        status = results[candidate["candidate_id"]]
        status.nil? || status == "unknown"
      end
      candidate_set["candidates_before_holdout"] = original_candidates.map { |candidate| candidate["candidate_id"] }
      candidate_set["candidates"] = surviving
      candidate_set["surviving_candidate_ids"] = surviving.map { |candidate| candidate["candidate_id"] }
      candidate_set["ambiguity"] = if surviving == original_candidates && candidate_set["ambiguity"].is_a?(Hash)
                                      candidate_set["ambiguity"]
                                    elsif candidate_set["domain"] == "predicate" && candidate_set["argument_types"].is_a?(Array)
                                      RailsFormal::PredicateRules.ambiguity(
                                        surviving, candidate_set.fetch("argument_types")
                                      )
        elsif candidate_set["candidate_family"] == "integer_collection_return"
          { "status" => surviving.empty? ? "no_candidates" : (surviving.length == 1 ? "single_candidate" : "multiple_candidates"),
            "scope" => "integer_collection_function_templates" }
        elsif %w[prefix exclude_prefix substring exclude_substring].include?(candidate_set["domain"])
                                      StringCandidateAmbiguity.for_recorded_inputs(candidate_set.fetch("constraints"), surviving)
                                    else
                                      candidate_set_ambiguity(surviving)
                                    end
      if candidate_set["candidate_family"] == "integer_collection_return"
        surviving_scopes = surviving.filter_map { |candidate| candidate["scope"] if candidate.is_a?(Hash) }.uniq
        candidate_set["scope"] = surviving_scopes.one? ? surviving_scopes.first : "integer_array_function_templates"
      end
      candidate_set["holdout_rejected_candidate_ids"] = conclusively_rejected.map { |candidate| candidate["candidate_id"] }
      candidate_set["holdout_rejected_candidates"] = conclusively_rejected.map do |candidate|
        { "candidate_id" => candidate["candidate_id"], "reason" => "holdout_counterexample" }
      end
      candidate_set["holdout_inconclusive_candidate_ids"] = unknown_candidates.map { |candidate| candidate["candidate_id"] }.uniq
      candidate_set["holdout_evaluation"] = evaluation
      if surviving.empty?
        candidate_set["status"] = "no_candidates_survived_holdout"
      elsif unknown_candidates.any?
        candidate_set["status"] = "holdout_inconclusive"
      end
      if candidate_set.dig("provenance", "output_digest")
        candidate_set["provenance"]["output_digest"] = Digest::SHA256.hexdigest(JSON.generate(surviving))
      end
      if candidate_set.dig("provenance", "settings").is_a?(Hash) &&
         candidate_set["provenance"]["settings"].key?("candidate_count")
        candidate_set["provenance"]["settings"]["candidate_count"] = surviving.length
      end
      candidate_set
    end

    def valid_holdout_evaluation_shape?(evaluation, candidates, expectations)
      return false unless evaluation.is_a?(Hash) && evaluation["normative_approved"] == false

      candidate_ids = candidates.map { |candidate| candidate["candidate_id"] }
      expectation_ids = Array(expectations).map { |expectation| expectation.is_a?(Hash) ? expectation["expectation_id"] : nil }
      results = evaluation["candidate_results"]
      return false unless results.is_a?(Array)
      if results.empty?
        return evaluation["status"] == "unknown" && evaluation["reason"].is_a?(String) && !evaluation["reason"].empty?
      end
      return false unless evaluation["scope"] == "finite_holdout_examples_only"
      return false unless results.length == candidate_ids.length

      result_ids = results.map { |result| result.is_a?(Hash) ? result["candidate_id"] : nil }
      return false unless result_ids.uniq.length == result_ids.length && result_ids.sort == candidate_ids.sort

      valid_results = results.all? do |result|
        next false unless %w[matched_on_holdout counterexample unknown].include?(result["status"])

        predictions = result["predictions"]
        next false unless predictions.is_a?(Array) && predictions.length == expectation_ids.length
        next false unless predictions.all? do |prediction|
          prediction.is_a?(Hash) && %w[matched counterexample unknown].include?(prediction["status"])
        end

        prediction_ids = predictions.map { |prediction| prediction.is_a?(Hash) ? prediction["expectation_id"] : nil }
        next false unless prediction_ids.uniq.length == prediction_ids.length && prediction_ids.sort == expectation_ids.sort

        expected_status = if predictions.any? { |prediction| prediction["status"] == "unknown" }
                            "unknown"
                          elsif predictions.any? { |prediction| prediction["status"] == "counterexample" }
                            "counterexample"
                          elsif predictions.all? { |prediction| prediction["status"] == "matched" }
                            "matched_on_holdout"
                          end
        result["status"] == expected_status
      end
      return false unless valid_results

      expected_status = if results.any? { |result| result["status"] == "unknown" }
                          "unknown"
                        elsif results.all? { |result| result["status"] == "matched_on_holdout" }
                          "matched_on_holdout"
                        else
                          "holdout_discriminated_candidates"
                        end
      evaluation["status"] == expected_status
    end
    private_class_method :valid_holdout_evaluation_shape?

    # Compare every candidate with one anchor. If any two candidates disagree,
    # at least one differs from the anchor; if all match it, equivalence is
    # transitive across the whole candidate set.
    def candidate_set_ambiguity(candidates)
      rows = Array(candidates)
      return { "status" => "no_candidates", "scope" => "generated_candidate_set" } if rows.empty?
      return { "status" => "single_candidate", "scope" => "generated_candidate_set" } if rows.length == 1

      pair_count = (rows.length * (rows.length - 1)) / 2
      evaluators = rows.filter_map do |candidate|
        parsed = integer_candidate(candidate)
        [candidate.fetch("candidate_id"), parsed.fetch("eval")] if parsed
      end
      return { "status" => "unknown", "scope" => "generated_candidate_set", "reason" => "unsupported_candidate_semantics" } unless evaluators.length == rows.length

      predicates = rows.map { |candidate| integer_candidate_semilinear(candidate) }
      return { "status" => "unknown", "scope" => "generated_candidate_set", "reason" => "unsupported_candidate_semantics" } if predicates.any?(&:nil?)

      witness = nil
      pair = nil
      evaluated_comparisons = 0
      (1...rows.length).each do |right_index|
        evaluated_comparisons += 1
        witness = integer_predicate_difference_witness(predicates[0], predicates[right_index])
        pair = [0, right_index] if witness
        break if witness
      end
      if witness
        proof = verify_candidate_ambiguity_lean(rows, witness: witness, pair: pair)
        { "status" => proof["status"] == "lean_checked" ? "ambiguous" : "unknown",
          "scope" => "generated_candidate_set", "witness_input" => witness,
          "candidate_outputs" => evaluators.to_h { |id, evaluator| [id, evaluator.call(witness)] },
          "decision_method" => "exact_integer_interval_congruence", "decision_scope" => "all_integers",
          "evaluated_anchor_comparisons" => evaluated_comparisons, "total_candidate_pairs" => pair_count,
          "lean_verification" => proof }
      else
        proof = verify_candidate_ambiguity_lean(rows)
        { "status" => proof["status"] == "lean_checked" ? "no_critical_point_disagreement" : "unknown",
          "scope" => "generated_candidate_set",
          "decision_method" => "exact_integer_interval_congruence",
          "decision_scope" => "all_integers", "decision_complete" => true,
          "evaluated_anchor_comparisons" => evaluated_comparisons, "total_candidate_pairs" => pair_count,
          "global_equivalence_proved" => proof["status"] == "lean_checked",
          "lean_verification" => proof }
      end
    rescue StandardError => error
      { "status" => "unknown", "scope" => "generated_candidate_set", "reason" => error.class.name }
    end

    def synthesize_candidates_core(expectations:, target:, source_kind: "deterministic_synthesis",
                                   model: "deterministic-interval-synthesizer-v1", attempt: 1)
      active = Array(expectations).select { |expectation| candidate_eligible_expectation?(expectation) }
      dropped = Array(expectations) - active
      payload = build_test_only_prompt_payload(expectations: active, target: target)

      if active.empty?
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "generated_at" => Time.now.utc.iso8601,
          "status" => "unsupported_expectations",
          "candidates" => [],
          "rejected_candidates" => [],
          "dropped_expectations" => dropped_expectation_rows(dropped),
          "provenance" => {
            "source_kind" => source_kind,
            "model" => model,
            "input_digest" => payload["input_digest"],
            "attempt" => attempt,
            "cost_usd" => 0.0
          }
        }
      end

      target_identity = normalized_target_identity(target)
      unless target_identity
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "generated_at" => Time.now.utc.iso8601,
          "status" => "unsupported_expectations",
          "candidates" => [],
          "rejected_candidates" => [],
          "dropped_expectations" => dropped_expectation_rows(dropped) + active.map do |expectation|
            { "expectation_id" => expectation["expectation_id"], "reason" => "target_identity_invalid" }
          end,
          "reason" => "target_identity_invalid",
          "provenance" => {
            "source_kind" => source_kind, "model" => model,
            "input_digest" => payload["input_digest"], "attempt" => attempt, "cost_usd" => 0.0
          }
        }
      end
      target_class, target_method = target_identity
      foreign_targets = active.select do |expectation|
        operation = expectation["operation"]
        next false unless operation.is_a?(Hash)

        receiver = operation["receiver"]
        method = operation["method"]
        method_mismatch = method && method != target_method
        receiver_mismatch = receiver && receiver.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/) && receiver != target_class
        method_mismatch || receiver_mismatch
      end
      unless foreign_targets.empty?
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "generated_at" => Time.now.utc.iso8601,
          "status" => "unsupported_expectations",
          "candidates" => [],
          "rejected_candidates" => [],
          "dropped_expectations" => dropped_expectation_rows(dropped) + foreign_targets.map do |expectation|
            { "expectation_id" => expectation["expectation_id"], "reason" => "expectation_target_mismatch" }
          end,
          "provenance" => {
            "source_kind" => source_kind,
            "model" => model,
            "input_digest" => payload["input_digest"],
            "attempt" => attempt,
            "cost_usd" => 0.0
          }
        }
      end

      conflicts = find_contradictions(active)
      unless conflicts.empty?
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "generated_at" => Time.now.utc.iso8601,
          "status" => "contradictory_expectations",
          "contradiction_subset" => conflicts,
          "candidates" => [],
          "rejected_candidates" => [],
          "dropped_expectations" => dropped.map { |expectation| { "expectation_id" => expectation["expectation_id"], "reason" => dropped_expectation_reason(expectation) } },
          "provenance" => {
            "source_kind" => source_kind,
            "model" => model,
            "input_digest" => payload["input_digest"],
            "attempt" => attempt,
            "cost_usd" => 0.0
          }
        }
      end

      rational_range_candidates = synthesize_rational_range_candidate(expectations: active, target: target,
                                                                        source_kind: source_kind)
      if rational_range_candidates
        rational_range_candidates["dropped_expectations"] = dropped_expectation_rows(dropped)
        return rational_range_candidates
      end

      if active.any? { |expectation| %w[include assert_includes refute_includes].include?(expectation.dig("matcher", "name")) }
        collection_result = synthesize_integer_collection_return_candidate(
          expectations: active, target: target, source_kind: source_kind, model: model,
          attempt: attempt, input_digest: payload["input_digest"], dropped: dropped
        )
        return collection_result if collection_result
      end

      unsupported_examples = active.reject { |expectation| supported_integer_boolean_expectation?(expectation) }
      unless unsupported_examples.empty?
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "generated_at" => Time.now.utc.iso8601,
          "status" => "unsupported_expectations",
          "candidates" => [],
          "rejected_candidates" => [],
          "dropped_expectations" => dropped.map { |expectation| { "expectation_id" => expectation["expectation_id"], "reason" => dropped_expectation_reason(expectation) } } +
            unsupported_examples.map { |e| { "expectation_id" => e["expectation_id"], "reason" => "unsupported_integer_boolean_input_shape" } },
          "provenance" => {
            "source_kind" => source_kind,
            "model" => model,
            "input_digest" => payload["input_digest"],
            "attempt" => attempt,
            "cost_usd" => 0.0
          }
        }
      end

      # Derive semantically distinct integer-predicate candidates consistent with all active expectations
      pos_ints = []
      neg_ints = []
      active.each do |e|
        args = e.dig("operation", "args")
        next unless args.is_a?(Array) && args.length == 1 && args[0].is_a?(Integer)

        pol = e.dig("matcher", "polarity")
        val = e["expected_value"]
        if (pol == "to" && val == true) || (pol == "not_to" && val == false)
          pos_ints << args[0]
        elsif (pol == "to" && val == false) || (pol == "not_to" && val == true)
          neg_ints << args[0]
        end
      end

      raw_proposals = []
      evidence_ids = active.map { |e| e["expectation_id"] }
      op_name = "#{target_class}.#{target_method}"
      sample_args = active.filter_map { |expectation| expectation.dig("operation", "args") }.find { |args| args.is_a?(Array) }
      parameter_name = inferred_integer_parameter(active, sample_args || [])
      unless parameter_name
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "generated_at" => Time.now.utc.iso8601,
          "status" => "unsupported_expectations",
          "candidates" => [],
          "rejected_candidates" => [],
          "dropped_expectations" => active.map { |e| { "expectation_id" => e["expectation_id"], "reason" => "ambiguous_integer_parameter_metadata" } },
          "provenance" => {
            "source_kind" => source_kind,
            "model" => model,
            "input_digest" => payload["input_digest"],
            "attempt" => attempt,
            "cost_usd" => 0.0
          }
        }
      end
      parameter_metadata = active.filter_map do |expectation|
        details = expectation.dig("input_types_and_units", parameter_name)
        details.transform_keys(&:to_s) if details.is_a?(Hash)
      end.first || {}
      parameter_description = parameter_metadata["unit"] ? "#{parameter_name} is Integer in #{parameter_metadata['unit']}" : "#{parameter_name} is Integer"

      if !pos_ints.empty?
        lo = pos_ints.min
        hi = pos_ints.max

        # The nearest negative example gives the broadest one-sided threshold
        # that still excludes every observed negative value on that side.
        lower_negatives = neg_ints.select { |value| value < lo }
        lower_bound = lower_negatives.empty? ? lo : lower_negatives.max + 1
        raw_proposals << {
          "candidate_id" => "cand_lower_bound_#{lower_bound}",
          "source_kind" => source_kind,
          "types" => { parameter_name => "integer", "return" => "boolean" },
          "operation" => op_name,
          "precondition" => "#{parameter_name}.is_a?(Integer)",
          "postcondition_expr" => "#{parameter_name} >= #{lower_bound}",
          "exceptions" => [],
          "state_transitions" => [],
          "invariants" => ["pure_deterministic_predicate", "lower_bound_#{lower_bound}"],
          "observed_target" => "return_value",
          "evidence_ids" => evidence_ids,
          "assumptions" => [parameter_description],
          "underspecified_regions" => ["integer values below #{lower_bound}"],
          "falsifiable_prediction" => { "input" => lower_bound - 1, "predicted_output" => false },
          "normative_approved" => false
        }

        upper_negatives = neg_ints.select { |value| value > hi }
        upper_bound = upper_negatives.empty? ? hi : upper_negatives.min - 1
        raw_proposals << {
          "candidate_id" => "cand_upper_bound_#{upper_bound}",
          "source_kind" => source_kind,
          "types" => { parameter_name => "integer", "return" => "boolean" },
          "operation" => op_name,
          "precondition" => "#{parameter_name}.is_a?(Integer)",
          "postcondition_expr" => "#{parameter_name} <= #{upper_bound}",
          "exceptions" => [],
          "state_transitions" => [],
          "invariants" => ["pure_deterministic_predicate", "upper_bound_#{upper_bound}"],
          "observed_target" => "return_value",
          "evidence_ids" => evidence_ids,
          "assumptions" => [parameter_description],
          "underspecified_regions" => ["integer values above #{upper_bound}"],
          "falsifiable_prediction" => { "input" => upper_bound + 1, "predicted_output" => false },
          "normative_approved" => false
        }

        # 1. Closed integer interval [lo, hi]
        raw_proposals << {
          "candidate_id" => "cand_closed_interval",
          "source_kind" => source_kind,
          "types" => { parameter_name => "integer", "return" => "boolean" },
          "operation" => op_name,
          "precondition" => "#{parameter_name}.is_a?(Integer)",
          "postcondition_expr" => "#{lo} <= #{parameter_name} && #{parameter_name} <= #{hi}",
          "exceptions" => [],
          "state_transitions" => [],
          "invariants" => ["pure_deterministic_predicate"],
          "observed_target" => "return_value",
          "evidence_ids" => evidence_ids,
          "assumptions" => [parameter_description],
          "underspecified_regions" => ["non-integer or nil inputs", "step granularity between observed positive points"],
          "falsifiable_prediction" => { "input" => lo + 1, "predicted_output" => true },
          "normative_approved" => false
        }

        # 2. Granularity-constrained interval if all positive examples share a non-trivial gcd (e.g., 1000 JPY units)
        nonzero_pos = pos_ints.reject(&:zero?)
        if !nonzero_pos.empty?
          g = nonzero_pos.reduce { |a, b| a.gcd(b) }
          [1_000, g].uniq.select { |step| step > 1 && pos_ints.all? { |x| (x % step).zero? } }.first(2).each_with_index do |step, idx|
            raw_proposals << {
              "candidate_id" => "cand_interval_step_#{step}_#{idx + 1}",
              "source_kind" => source_kind,
              "types" => { parameter_name => "integer", "return" => "boolean" },
              "operation" => op_name,
              "precondition" => "#{parameter_name}.is_a?(Integer)",
              "postcondition_expr" => "#{lo} <= #{parameter_name} && #{parameter_name} <= #{hi} && (#{parameter_name} % #{step} == 0)",
              "exceptions" => [],
              "state_transitions" => [],
              "invariants" => ["pure_deterministic_predicate", "step_multiple_of_#{step}"],
              "observed_target" => "return_value",
              "evidence_ids" => evidence_ids,
              "assumptions" => [parameter_description],
              "underspecified_regions" => ["#{parameter_name} values not divisible by #{step} inside [#{lo}, #{hi}]"],
              "falsifiable_prediction" => { "input" => lo + 1, "predicted_output" => false },
              "normative_approved" => false
            }
          end
        end
      end

      if neg_ints.empty?
        raw_proposals << {
          "candidate_id" => "cand_always_true", "source_kind" => source_kind,
          "types" => { parameter_name => "integer", "return" => "boolean" },
          "operation" => op_name, "precondition" => "#{parameter_name}.is_a?(Integer)",
          "postcondition_expr" => "#{parameter_name}.is_a?(Integer) && true", "exceptions" => [], "state_transitions" => [],
          "invariants" => ["pure_deterministic_predicate", "constant_true"],
          "observed_target" => "return_value", "evidence_ids" => evidence_ids,
          "assumptions" => [parameter_description], "underspecified_regions" => ["unobserved integer inputs"],
          "falsifiable_prediction" => { "input" => (pos_ints.max || 0) + 1, "predicted_output" => true },
          "normative_approved" => false
        }
      end
      if pos_ints.empty?
        raw_proposals << {
          "candidate_id" => "cand_always_false", "source_kind" => source_kind,
          "types" => { parameter_name => "integer", "return" => "boolean" },
          "operation" => op_name, "precondition" => "#{parameter_name}.is_a?(Integer)",
          "postcondition_expr" => "#{parameter_name}.is_a?(Integer) && false", "exceptions" => [], "state_transitions" => [],
          "invariants" => ["pure_deterministic_predicate", "constant_false"],
          "observed_target" => "return_value", "evidence_ids" => evidence_ids,
          "assumptions" => [parameter_description], "underspecified_regions" => ["unobserved integer inputs"],
          "falsifiable_prediction" => { "input" => (neg_ints.first || 0) + 1, "predicted_output" => false },
          "normative_approved" => false
        }
      end

      # Parity is a separate generalization family: interval and step proposals
      # cannot represent an unbounded odd/even partition. Require both classes
      # in the independent observations so a single observed class cannot
      # silently establish a global rule.
      if !pos_ints.empty? && !neg_ints.empty?
        positive_remainders = pos_ints.map { |value| value % 2 }.uniq
        negative_remainders = neg_ints.map { |value| value % 2 }.uniq
        if positive_remainders.one? && negative_remainders.one? && positive_remainders != negative_remainders
          remainder = positive_remainders.first
          parity_name = remainder.zero? ? "even" : "odd"
          raw_proposals << {
            "candidate_id" => "cand_#{parity_name}",
            "source_kind" => source_kind,
            "types" => { parameter_name => "integer", "return" => "boolean" },
            "operation" => op_name,
            "precondition" => "#{parameter_name}.is_a?(Integer)",
            "postcondition_expr" => "#{parameter_name} % 2 == #{remainder}",
            "exceptions" => [],
            "state_transitions" => [],
            "invariants" => ["pure_deterministic_predicate", "#{parity_name}_integer_partition"],
            "observed_target" => "return_value",
            "evidence_ids" => evidence_ids,
            "assumptions" => [parameter_description],
            "underspecified_regions" => ["non-integer and nil inputs"],
            "falsifiable_prediction" => {
              "input" => pos_ints.first + 1,
              "predicted_output" => ((pos_ints.first + 1) % 2) == remainder
            },
            "normative_approved" => false
          }
        end
      end

      observed_values = (pos_ints + neg_ints).uniq
      unless observed_values.empty?
        search_domain = { "min" => observed_values.min - 1, "max" => observed_values.max + 1 }
        raw_proposals.each { |proposal| proposal["candidate_search_domain"] = search_domain }
      end

      accepted = []
      rejected = []
      seen_exprs = {}

      raw_proposals.each do |prop|
        chk = validate_and_filter_candidate(prop, known_inputs: (pos_ints + neg_ints).uniq)
        predicate = integer_candidate(prop, parameter: parameter_name).fetch("eval")
        if !pos_ints.all?(&predicate) || neg_ints.any?(&predicate)
          chk["accepted"] = false
          chk["rejection_reasons"] << "contradicts_training_example"
        end
        if !chk["accepted"]
          rejected << chk
        elsif !seen_exprs[chk["canonical_expr"]]
          seen_exprs[chk["canonical_expr"]] = true
          accepted << chk["candidate"]
        end
      end

      # Publish every distinct candidate emitted by the supported grammar. A
      # fixed output cap can silently drop the parity or step alternative and
      # make the reported ambiguity incomplete.
      published_candidates = accepted
      output_digest = Digest::SHA256.hexdigest(JSON.generate(published_candidates))
      training_examples_checked = active.filter_map do |expectation|
        args = expectation.dig("operation", "args")
        next unless args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer)

        polarity = expectation.dig("matcher", "polarity")
        expected = expectation["expected_value"]
        output = (polarity == "to" && expected == true) || (polarity == "not_to" && expected == false)
        { "input" => args.first, "output" => output, "evidence_id" => expectation["expectation_id"],
          "example_id" => expectation["example_id"] }
      end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "generated_at" => Time.now.utc.iso8601,
        "status" => accepted.empty? ? "no_candidates_found" : "candidates_generated",
        "candidates" => published_candidates,
        "ambiguity" => candidate_set_ambiguity(published_candidates),
        "training_example_group_ids" => active.filter_map { |expectation| expectation["example_id"] }.uniq.sort,
        "training_example_groups_complete" => active.all? do |expectation|
          expectation["example_id"].is_a?(String) && !expectation["example_id"].empty?
        end,
        "training_examples_checked" => training_examples_checked,
        "rejected_candidates" => rejected,
        "dropped_expectations" => dropped.map { |expectation| { "expectation_id" => expectation["expectation_id"], "reason" => dropped_expectation_reason(expectation) } },
        "provenance" => {
          "source_kind" => source_kind,
          "model" => model,
          "input_digest" => payload["input_digest"],
          "output_digest" => output_digest,
          "settings" => {
            "candidate_count" => published_candidates.length,
            "enumeration_scope" => "supported_integer_interval_congruence_grammar"
          },
          "cost_usd" => 0.0,
          "attempt" => attempt
        }
      }
    end

    def synthesize_integer_collection_return_candidate(expectations:, target:, source_kind:, model:, attempt:,
                                                       input_digest:, dropped: [])
      rows = Array(expectations)
      return unless rows.any? && rows.all? do |expectation|
        matcher = expectation["matcher"]
        members = expectation["expected_members"]
        members = expectation["expected_value"].is_a?(Array) ? expectation["expected_value"] : [expectation["expected_value"]] unless members.is_a?(Array)
        events = expectation["runtime_evidence"]
        args = expectation.dig("operation", "args")
        matcher.is_a?(Hash) && %w[include assert_includes refute_includes].include?(matcher["name"]) &&
          %w[to not_to].include?(matcher["polarity"]) &&
          members.any? && members.all? { |member| member.is_a?(Integer) } &&
          expectation["observed_value"].is_a?(Array) && expectation["observed_value"].all? { |value| value.is_a?(Integer) } &&
          args.is_a?(Array) && args.all? { |value| LookupRules.serializable?(value) } && events.is_a?(Array) && events.any? &&
          events.all? do |event|
            sample = event.is_a?(Hash) ? event["sample"] : nil
            event.is_a?(Hash) && event["outcome"] == "passed" && event["target_serializable"] == true &&
              event["observed_value"] == expectation["observed_value"] &&
              (event["execution_id"] == expectation["expectation_id"] || event["expectation_id"] == expectation["expectation_id"]) &&
              (sample.nil? || (sample.is_a?(Hash) && sample["args"] == args))
          end
      end

      target_identity = normalized_target_identity(target)
      return unless target_identity

      outputs = rows.map { |expectation| expectation["observed_value"] }.uniq
      training_rows = rows.map do |expectation|
        members = expectation["expected_members"]
        members = expectation["expected_value"].is_a?(Array) ? expectation["expected_value"] : [expectation["expected_value"]] unless members.is_a?(Array)
        polarity = expectation.dig("matcher", "polarity")
        output = expectation["observed_value"]
        satisfies = polarity == "to" ? members.all? { |member| output.include?(member) } : members.none? { |member| output.include?(member) }
        next unless satisfies

        { "input" => expectation.dig("operation", "args"), "output" => output,
          "members" => members, "polarity" => polarity,
          "evidence_id" => expectation["expectation_id"], "example_id" => expectation["example_id"] }
      end
      unless training_rows.all?
        return { "schema_version" => SCHEMA_VERSION, "kind" => KIND, "status" => "inconsistent_runtime_evidence",
                 "candidate_family" => "integer_collection_return", "candidates" => [],
                 "reason" => "observed_collection_does_not_satisfy_include_expectation",
                 "dropped_expectations" => dropped_expectation_rows(dropped) }
      end
      singleton_input = rows.all? do |expectation|
        args = expectation.dig("operation", "args")
        args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer) &&
          expectation["observed_value"] == [args.first]
      end
      range_from_zero = rows.all? do |expectation|
        args = expectation.dig("operation", "args")
        next false unless args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer)

        input = args.first
        expected_range = input.negative? ? [] : (0..input).to_a
        expectation["observed_value"] == expected_range
      end
      range_from_zero &&= rows.any? { |expectation| expectation.dig("operation", "args").first.positive? }
      step_candidates = rows.filter_map do |expectation|
        args = expectation.dig("operation", "args")
        output = expectation["observed_value"]
        next unless args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer) && args.first >= 0 &&
                    output.is_a?(Array) && output.length >= 2 && output.first == 0

        differences = output.each_cons(2).map { |left, right| right - left }
        differences.first if differences.all? { |difference| difference == differences.first && difference.positive? }
      end.uniq
      integer_range_step = step_candidates.one? && step_candidates.first > 1 ? step_candidates.first : nil
      integer_range_step_valid = integer_range_step && rows.all? do |expectation|
        args = expectation.dig("operation", "args")
        next false unless args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer)

        input = args.first
        expected = input.negative? ? [] : (0..input).step(integer_range_step).to_a
        expectation["observed_value"] == expected
      end
      affine_offsets = nil
      if !singleton_input && !range_from_zero && !integer_range_step_valid && rows.length >= 2
        arguments = rows.map { |expectation| expectation.dig("operation", "args") }
        arrays = rows.map { |expectation| expectation["observed_value"] }
        if arguments.all? { |args| args.is_a?(Array) && args.length == 1 && args.first.is_a?(Integer) } &&
           arrays.all? { |output| output.is_a?(Array) && output.any? && output.all?(Integer) } &&
           arrays.map(&:length).uniq.one? && arguments.map(&:first).uniq.length >= 2
          x1, x2 = arguments.map(&:first).uniq.first(2)
          affine_offsets = arrays.first.each_index.map do |index|
            y1 = rows.find { |expectation| expectation.dig("operation", "args").first == x1 }.fetch("observed_value")[index]
            y2 = rows.find { |expectation| expectation.dig("operation", "args").first == x2 }.fetch("observed_value")[index]
            delta_x = x2 - x1
            delta_y = y2 - y1
            next unless (delta_y % delta_x).zero?

            slope = delta_y / delta_x
            [slope, y1 - slope * x1]
          end
          affine_offsets = nil if affine_offsets.any?(&:nil?) || affine_offsets.all? { |slope, _offset| slope.zero? } ||
            !rows.all? do |expectation|
              input = expectation.dig("operation", "args").first
              expectation.fetch("observed_value") == affine_offsets.map { |slope, offset| slope * input + offset }
            end
        end
      end
      unless outputs.one? && !singleton_input && !range_from_zero && !integer_range_step_valid
        if affine_offsets
          candidate_id = "cand_integer_collection_affine_#{Digest::SHA256.hexdigest(JSON.generate([target_identity, affine_offsets]))[0, 12]}"
          candidate = {
            "candidate_id" => candidate_id, "candidate_kind" => "integer_collection_affine_map",
            "source_kind" => source_kind, "types" => { "argument" => "integer", "return" => "integer_array" },
            "operation" => target_identity.join("."), "output_mode" => "integer_affine_array", "affine_offsets" => affine_offsets,
            "outputs" => outputs, "evidence_ids" => rows.map { |expectation| expectation["expectation_id"] },
            "normative_approved" => false, "assumptions" => ["each output position is an integer affine function of the first integer argument"],
            "scope" => "integer_affine_array_function"
          }
          return {
            "schema_version" => SCHEMA_VERSION, "kind" => KIND, "generated_at" => Time.now.utc.iso8601,
            "status" => "candidates_generated", "candidate_family" => "integer_collection_return",
            "scope" => "integer_affine_array_function", "target" => { "class" => target_identity[0], "method" => target_identity[1] },
            "candidates" => [candidate], "surviving_candidate_ids" => [candidate_id], "normative_approved" => false,
            "ambiguity" => { "status" => "single_candidate", "scope" => "integer_affine_array_templates" },
            "training_examples_checked" => training_rows,
            "training_example_group_ids" => rows.filter_map { |expectation| expectation["example_id"] }.uniq.sort,
            "training_example_groups_complete" => rows.all? { |expectation| expectation["example_id"].is_a?(String) && !expectation["example_id"].empty? },
            "dropped_expectations" => dropped_expectation_rows(dropped), "rejected_candidates" => [],
            "provenance" => { "source_kind" => source_kind, "model" => model, "input_digest" => input_digest,
                              "output_digest" => Digest::SHA256.hexdigest(JSON.generate([candidate])),
                              "settings" => { "candidate_count" => 1, "enumeration_scope" => "integer_affine_array_templates" },
                              "attempt" => attempt, "cost_usd" => 0.0 }
          }
        end
        if integer_range_step_valid
          candidate_id = "cand_integer_collection_range_by_step_#{Digest::SHA256.hexdigest(JSON.generate([target_identity, integer_range_step]))[0, 12]}"
          candidate = {
            "candidate_id" => candidate_id, "candidate_kind" => "integer_collection_range_by_step",
            "source_kind" => source_kind, "types" => { "argument" => "integer", "return" => "integer_array" },
            "operation" => target_identity.join("."), "output_mode" => "integer_range_by_step", "step" => integer_range_step,
            "outputs" => outputs, "evidence_ids" => rows.map { |expectation| expectation["expectation_id"] },
            "normative_approved" => false,
            "assumptions" => ["return value is the nonnegative integer multiples of the inferred positive step through the first argument; negative input returns an empty array"],
            "scope" => "integer_range_by_step"
          }
          candidates = [candidate]
          if outputs.one?
            constant_output = outputs.first
            candidates << {
              "candidate_id" => "cand_integer_collection_constant_#{Digest::SHA256.hexdigest(JSON.generate([target_identity, constant_output]))[0, 12]}",
              "candidate_kind" => "constant_integer_collection_return", "source_kind" => source_kind,
              "types" => { "return" => "integer_array" }, "operation" => target_identity.join("."),
              "output_mode" => "constant_integer_array", "outputs" => [constant_output],
              "evidence_ids" => rows.map { |expectation| expectation["expectation_id"] },
              "normative_approved" => false, "assumptions" => ["return value is a constant integer array"],
              "scope" => "constant_output_only"
            }
          end
          candidate_set_scope = candidates.length > 1 ? "integer_array_function_templates" : "integer_range_by_step"
          return {
            "schema_version" => SCHEMA_VERSION, "kind" => KIND, "generated_at" => Time.now.utc.iso8601,
            "status" => "candidates_generated", "candidate_family" => "integer_collection_return",
            "scope" => candidate_set_scope, "target" => { "class" => target_identity[0], "method" => target_identity[1] },
            "candidates" => candidates, "surviving_candidate_ids" => candidates.map { |item| item["candidate_id"] },
            "normative_approved" => false,
            "ambiguity" => { "status" => candidates.length > 1 ? "multiple_candidates" : "single_candidate",
                             "scope" => "integer_collection_function_templates" },
            "training_examples_checked" => training_rows,
            "training_example_group_ids" => rows.filter_map { |expectation| expectation["example_id"] }.uniq.sort,
            "training_example_groups_complete" => rows.all? { |expectation| expectation["example_id"].is_a?(String) && !expectation["example_id"].empty? },
            "dropped_expectations" => dropped_expectation_rows(dropped), "rejected_candidates" => [],
            "provenance" => { "source_kind" => source_kind, "model" => model, "input_digest" => input_digest,
                              "output_digest" => Digest::SHA256.hexdigest(JSON.generate(candidates)),
                              "settings" => { "candidate_count" => candidates.length, "enumeration_scope" => "integer_collection_function_templates" },
                              "attempt" => attempt, "cost_usd" => 0.0 }
          }
        elsif range_from_zero
          candidate_id = "cand_integer_collection_range_from_zero_#{Digest::SHA256.hexdigest(JSON.generate([target_identity, "range_from_zero"]))[0, 12]}"
          candidate = {
            "candidate_id" => candidate_id, "candidate_kind" => "integer_collection_range_from_zero",
            "source_kind" => source_kind, "types" => { "argument" => "integer", "return" => "integer_array" },
            "operation" => target_identity.join("."), "output_mode" => "integer_range_from_zero",
            "outputs" => outputs, "evidence_ids" => rows.map { |expectation| expectation["expectation_id"] },
            "normative_approved" => false, "assumptions" => ["return value is the integer range from zero through the first argument; negative input returns an empty array"],
            "scope" => "range_from_zero"
          }
          candidates = [candidate]
          if outputs.one?
            constant_output = outputs.first
            candidates << {
              "candidate_id" => "cand_integer_collection_constant_#{Digest::SHA256.hexdigest(JSON.generate([target_identity, constant_output]))[0, 12]}",
              "candidate_kind" => "constant_integer_collection_return", "source_kind" => source_kind,
              "types" => { "return" => "integer_array" }, "operation" => target_identity.join("."),
              "output_mode" => "constant_integer_array", "outputs" => [constant_output],
              "evidence_ids" => rows.map { |expectation| expectation["expectation_id"] },
              "normative_approved" => false, "assumptions" => ["return value is a constant integer array"],
              "scope" => "constant_output_only"
            }
          end
          candidate_set_scope = candidates.length > 1 ? "integer_array_function_templates" : "range_from_zero"
          return {
            "schema_version" => SCHEMA_VERSION, "kind" => KIND, "generated_at" => Time.now.utc.iso8601,
            "status" => "candidates_generated", "candidate_family" => "integer_collection_return",
            "scope" => candidate_set_scope, "target" => { "class" => target_identity[0], "method" => target_identity[1] },
            "candidates" => candidates, "surviving_candidate_ids" => candidates.map { |item| item["candidate_id"] },
            "normative_approved" => false,
            "ambiguity" => { "status" => candidates.length > 1 ? "multiple_candidates" : "single_candidate",
                             "scope" => "integer_collection_function_templates" },
            "training_examples_checked" => training_rows,
            "training_example_group_ids" => rows.filter_map { |expectation| expectation["example_id"] }.uniq.sort,
            "training_example_groups_complete" => rows.all? { |expectation| expectation["example_id"].is_a?(String) && !expectation["example_id"].empty? },
            "dropped_expectations" => dropped_expectation_rows(dropped), "rejected_candidates" => [],
            "provenance" => { "source_kind" => source_kind, "model" => model, "input_digest" => input_digest,
                              "output_digest" => Digest::SHA256.hexdigest(JSON.generate(candidates)),
                              "settings" => { "candidate_count" => candidates.length, "enumeration_scope" => "integer_collection_function_templates" },
                              "attempt" => attempt, "cost_usd" => 0.0 }
          }
        elsif singleton_input
          candidate_id = "cand_integer_collection_singleton_input_#{Digest::SHA256.hexdigest(JSON.generate([target_identity, "singleton_input"]))[0, 12]}"
          candidate = {
            "candidate_id" => candidate_id, "candidate_kind" => "integer_collection_singleton_input",
            "source_kind" => source_kind, "types" => { "argument" => "integer", "return" => "integer_array" },
            "operation" => target_identity.join("."), "output_mode" => "singleton_integer_input",
            "outputs" => outputs, "evidence_ids" => rows.map { |expectation| expectation["expectation_id"] },
            "normative_approved" => false, "assumptions" => ["return value is the singleton array containing the first integer argument"],
            "scope" => "singleton_input"
          }
          candidates = [candidate]
          if outputs.one?
            constant_output = outputs.first
            candidates << {
              "candidate_id" => "cand_integer_collection_constant_#{Digest::SHA256.hexdigest(JSON.generate([target_identity, constant_output]))[0, 12]}",
              "candidate_kind" => "constant_integer_collection_return", "source_kind" => source_kind,
              "types" => { "return" => "integer_array" }, "operation" => target_identity.join("."),
              "output_mode" => "constant_integer_array", "outputs" => [constant_output],
              "evidence_ids" => rows.map { |expectation| expectation["expectation_id"] },
              "normative_approved" => false, "assumptions" => ["return value is a constant integer array"],
              "scope" => "constant_output_only"
            }
          end
          candidate_set_scope = candidates.length > 1 ? "integer_array_function_templates" : "singleton_input"
          return {
            "schema_version" => SCHEMA_VERSION, "kind" => KIND, "generated_at" => Time.now.utc.iso8601,
            "status" => "candidates_generated", "candidate_family" => "integer_collection_return",
            "scope" => candidate_set_scope, "target" => { "class" => target_identity[0], "method" => target_identity[1] },
            "candidates" => candidates, "surviving_candidate_ids" => candidates.map { |item| item["candidate_id"] },
            "normative_approved" => false,
            "ambiguity" => { "status" => candidates.length > 1 ? "multiple_candidates" : "single_candidate",
                             "scope" => "integer_collection_function_templates" },
            "training_examples_checked" => training_rows,
            "training_example_group_ids" => rows.filter_map { |expectation| expectation["example_id"] }.uniq.sort,
            "training_example_groups_complete" => rows.all? { |expectation| expectation["example_id"].is_a?(String) && !expectation["example_id"].empty? },
            "dropped_expectations" => dropped_expectation_rows(dropped), "rejected_candidates" => [],
            "provenance" => { "source_kind" => source_kind, "model" => model, "input_digest" => input_digest,
                              "output_digest" => Digest::SHA256.hexdigest(JSON.generate(candidates)),
                              "settings" => { "candidate_count" => candidates.length, "enumeration_scope" => "integer_collection_function_templates" },
                              "attempt" => attempt, "cost_usd" => 0.0 }
          }
        end
        return { "schema_version" => SCHEMA_VERSION, "kind" => KIND, "status" => "unsupported_expectations",
                 "candidate_family" => "integer_collection_return", "candidates" => [],
                 "reason" => "non_constant_collection_outputs_outside_supported_family",
                 "training_examples_checked" => training_rows,
                 "dropped_expectations" => dropped_expectation_rows(dropped),
                 "provenance" => { "source_kind" => source_kind, "model" => model,
                                   "input_digest" => input_digest, "attempt" => attempt, "cost_usd" => 0.0 } }
      end

      output = outputs.first
      candidate_id = "cand_integer_collection_constant_#{Digest::SHA256.hexdigest(JSON.generate([target_identity, output]))[0, 12]}"
      candidate = {
        "candidate_id" => candidate_id, "candidate_kind" => "constant_integer_collection_return",
        "source_kind" => source_kind, "types" => { "return" => "integer_array" },
        "operation" => target_identity.join("."), "output_mode" => "constant_integer_array",
        "outputs" => [output], "evidence_ids" => rows.map { |expectation| expectation["expectation_id"] },
        "normative_approved" => false, "assumptions" => ["return value is a constant integer array"],
        "scope" => "constant_output_only"
      }
      candidates = [candidate]
      {
        "schema_version" => SCHEMA_VERSION, "kind" => KIND, "generated_at" => Time.now.utc.iso8601,
        "status" => "candidates_generated", "candidate_family" => "integer_collection_return",
        "scope" => "constant_output_only", "target" => { "class" => target_identity[0], "method" => target_identity[1] },
        "candidates" => candidates, "surviving_candidate_ids" => candidates.map { |item| item["candidate_id"] },
        "normative_approved" => false,
        "ambiguity" => { "status" => "single_candidate", "scope" => "constant_output_hypotheses_only" },
        "training_examples_checked" => training_rows,
        "training_example_group_ids" => rows.filter_map { |expectation| expectation["example_id"] }.uniq.sort,
        "training_example_groups_complete" => rows.all? { |expectation| expectation["example_id"].is_a?(String) && !expectation["example_id"].empty? },
        "dropped_expectations" => dropped_expectation_rows(dropped),
        "rejected_candidates" => [],
        "provenance" => { "source_kind" => source_kind, "model" => model, "input_digest" => input_digest,
                          "output_digest" => Digest::SHA256.hexdigest(JSON.generate(candidates)),
                          "settings" => { "candidate_count" => 1, "enumeration_scope" => "observed_constant_integer_arrays_only" },
                          "attempt" => attempt, "cost_usd" => 0.0 }
      }
    end
  end
end
