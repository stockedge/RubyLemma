# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # C5/W176: certified ambiguity detection for four supported candidate
  # families. Every equivalent/ambiguous verdict is cross-checked both by
  # executing the candidate semantics in CRuby and by checking a generated
  # Lean certificate (extending Rails/CapAmbiguityDetect.lean) through
  # GenAudit.verify. Unsupported/non-linear/opaque predicates fail closed as
  # "unknown"; unbounded candidate-space completeness and arbitrary-predicate
  # ambiguity decidability are always reported as "unknown".
  module CapAmbiguityDetect
    ALWAYS_UNKNOWN = {
      "unbounded_candidate_space_completeness" => "unknown",
      "arbitrary_predicate_ambiguity_decidability" => "unknown"
    }.freeze

    SUPPORTED_KINDS = %w[
      discount_rounding
      multivar_linear
      piecewise_threshold
      boolean_cnf
    ].freeze

    DISCOUNT_DEFAULT_POINTS = [
      [1000, 10], [2000, 20], [5000, 50], [1000, 0]
    ].freeze
    DISCOUNT_CANONICAL_WITNESS = [101, 10].freeze

    LINEAR_PROBES = [[0, 0], [1, 0], [0, 1]].freeze
    LINEAR_SAMPLES = [[0, 0], [1, 0], [0, 1], [-2, 3], [4, -5], [7, 0], [0, 9]].freeze

    ASSIGNMENTS = [
      { "x" => false, "y" => false, "z" => false },
      { "x" => false, "y" => false, "z" => true },
      { "x" => false, "y" => true,  "z" => false },
      { "x" => false, "y" => true,  "z" => true },
      { "x" => true,  "y" => false, "z" => false },
      { "x" => true,  "y" => false, "z" => true },
      { "x" => true,  "y" => true,  "z" => false },
      { "x" => true,  "y" => true,  "z" => true }
    ].freeze

    # Internal fail-closed exception carrying a machine-readable reason.
    class UnsupportedPredicate < StandardError
      attr_reader :reason

      def initialize(reason)
        @reason = reason
        super(reason)
      end
    end

    module_function

    # Public entry point. Accepts a spec Hash (or JSON text / JSON file path)
    # and an optional output directory for generated Lean certificates.
    def analyze(spec, output_dir = nil, repo_root: nil, **options)
      output_dir ||= options[:output_dir]
      dir = output_dir || Dir.mktmpdir("cap_ambiguity_detect_")
      FileUtils.mkdir_p(dir)
      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return unknown_document("spec_must_be_a_json_object", dir)
      end

      pair_specs, extraction_error = extract_pair_specs(document)
      return unknown_document(extraction_error, dir) if extraction_error

      results = pair_specs.each_with_index.map do |pair_spec, index|
        analyze_pair(document, pair_spec, index, dir, repo_root)
      end

      status = if results.empty? || results.any? { |row| row["status"] == "unknown" }
                 "unknown"
               elsif results.all? { |row| row["status"] == "equivalent" }
                 "equivalent"
               else
                 "ambiguous"
               end

      {
        "status" => status,
        "scope" => "certified_supported_candidate_pairs",
        "output_dir" => File.expand_path(dir),
        "runtime" => runtime_info,
        "pair_count" => results.length,
        "proved_pair_count" => results.count do |row|
          %w[equivalent ambiguous].include?(row["status"])
        end,
        "pairs" => results
      }.merge(ALWAYS_UNKNOWN)
    rescue UnsupportedPredicate => error
      unknown_document(error.reason, output_dir)
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      unknown_document("#{error.class}: #{error.message}", output_dir)
    rescue StandardError => error
      # Fail closed even on unexpected malformed input; never claim a proof.
      unknown_document("internal_failure: #{error.class}: #{error.message}", output_dir)
    end

    # Convenience aliases used by callers/tests.
    def detect(spec, output_dir = nil, repo_root: nil, **options)
      analyze(spec, output_dir, repo_root: repo_root, **options)
    end

    def check_pair(left, right, kind:, output_dir: nil, repo_root: nil, **options)
      spec = { "kind" => kind, "left" => left, "right" => right }
      options.each { |key, value| spec[key.to_s] = value }
      analyze(spec, output_dir, repo_root: repo_root)
    end

    def check_candidates(candidates, kind: nil, output_dir: nil, repo_root: nil, **options)
      spec = { "candidates" => candidates }
      spec["kind"] = kind if kind
      options.each { |key, value| spec[key.to_s] = value }
      analyze(spec, output_dir, repo_root: repo_root)
    end

    def unknown_document(reason, output_dir = nil)
      {
        "status" => "unknown",
        "scope" => "certified_supported_candidate_pairs",
        "reason" => reason,
        "runtime" => runtime_info,
        "pair_count" => 0,
        "proved_pair_count" => 0,
        "pairs" => []
      }.merge(output_dir ? { "output_dir" => File.expand_path(output_dir) } : {}).merge(ALWAYS_UNKNOWN)
    end

    def runtime_info
      {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "cruby_3_4_13" => cruby_3_4_13?
      }
    end

    def cruby_3_4_13?
      RUBY_ENGINE == "ruby" && RUBY_VERSION == "3.4.13"
    end

    # Verifies a generated (or supplied) certificate through GenAudit.verify
    # after rejecting prohibited proof escapes and missing expected theorems.
    def verify_certificate(dir, filename, source, expected_theorems: nil)
      FileUtils.mkdir_p(dir)
      unless source.is_a?(String) && !source.empty?
        return {
          "file" => filename, "status" => "unknown",
          "reason" => "empty_certificate_source"
        }
      end
      if prohibited_certificate_source?(source)
        return {
          "file" => filename, "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "forbidden_proof_token"
        }
      end
      if expected_theorems
        missing = Array(expected_theorems).reject do |name|
          source.match?(/^\s*theorem\s+#{Regexp.escape(name)}\b/)
        end
        unless missing.empty?
          return {
            "file" => filename, "status" => "unknown",
            "sha256" => Digest::SHA256.hexdigest(source),
            "reason" => "missing_expected_theorem",
            "missing_theorems" => missing
          }
        end
      end

      result = GenAudit.verify(dir, filename, source)
      result = result.merge("theorem_names" => Array(expected_theorems)) if expected_theorems
      result
    rescue StandardError => error
      {
        "file" => filename, "status" => "unknown",
        "reason" => "certificate_verification_failed: #{error.class}: #{error.message}"
      }
    end

    def prohibited_certificate_source?(source)
      source.match?(/\bsorry\b/) ||
        source.match?(/\badmit\b/) ||
        source.match?(/\bnative_decide\b/) ||
        source.match?(/^\s*axiom\b/)
    end

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      text = if File.file?(spec)
               File.read(spec, encoding: "UTF-8")
             else
               spec
             end
      JSON.parse(text)
    end

    def extract_pair_specs(document)
      raw_pairs =
        if document["pairs"].is_a?(Array) || document[:pairs].is_a?(Array)
          Array(fetch_any(document, "pairs")).map { |pair| pair }
        elsif fetch_any(document, "candidates").is_a?(Array)
          candidates = fetch_any(document, "candidates")
          return [nil, "requires_at_least_two_candidates"] if candidates.length < 2

          if candidates.length == 2
            [{ "left" => candidates[0], "right" => candidates[1] }]
          else
            candidates.combination(2).map do |left, right|
              { "left" => left, "right" => right }
            end
          end
        elsif key_present?(document, "left") && key_present?(document, "right")
          [document]
        else
          return [nil, "missing_candidate_pair"]
        end

      return [nil, "empty_pair_list"] if raw_pairs.empty?

      pair_specs = raw_pairs.map do |raw_pair|
        case raw_pair
        when Array
          return [nil, "pair_must_have_two_candidates"] unless raw_pair.length == 2

          { "left" => raw_pair[0], "right" => raw_pair[1] }
        when Hash
          pair = raw_pair.dup
          if !key_present?(pair, "left") && fetch_any(pair, "candidates").is_a?(Array)
            candidates = fetch_any(pair, "candidates")
            return [nil, "pair_must_have_two_candidates"] unless candidates.length == 2

            pair["left"] = candidates[0]
            pair["right"] = candidates[1]
          end
          pair
        else
          return [nil, "pair_shape_unsupported"]
        end
      end

      pair_specs.each do |pair|
        next if key_present?(pair, "left") && key_present?(pair, "right")

        return [nil, "pair_missing_left_or_right_candidate"]
      end
      [pair_specs, nil]
    end

    def analyze_pair(document, pair_spec, index, dir, repo_root)
      left_raw = fetch_any(pair_spec, "left")
      right_raw = fetch_any(pair_spec, "right")
      context = merged_context(document, pair_spec)
      kind = resolve_kind(context, left_raw, right_raw)
      unless SUPPORTED_KINDS.include?(kind)
        return unknown_pair(index, kind, left_raw, right_raw, "unsupported_predicate_kind")
      end
      left_declared = normalize_kind(left_candidate_kind(left_raw))
      right_declared = normalize_kind(left_candidate_kind(right_raw))
      if [left_declared, right_declared].compact.any? { |declared| declared != kind }
        return unknown_pair(index, kind, left_raw, right_raw, "candidate_kind_mismatch")
      end

      left = normalize_candidate(left_raw, kind)
      right = normalize_candidate(right_raw, kind)
      left["candidate_id"] = candidate_id(left_raw, "left") unless left["candidate_id"]
      right["candidate_id"] = candidate_id(right_raw, "right") unless right["candidate_id"]

      unless cruby_3_4_13?
        return unknown_pair(
          index, kind, left, right, "cruby_3_4_13_required",
          "ruby_execution" => {
            "status" => "unknown", "reason" => "cruby_3_4_13_required",
            **runtime_info
          }
        )
      end

      case kind
      when "discount_rounding"
        analyze_discount_pair(left, right, context, index, dir, repo_root)
      when "multivar_linear"
        analyze_linear_pair(left, right, context, index, dir, repo_root)
      when "piecewise_threshold"
        analyze_piecewise_pair(left, right, context, index, dir, repo_root)
      when "boolean_cnf"
        analyze_cnf_pair(left, right, context, index, dir, repo_root)
      else
        unknown_pair(index, kind, left, right, "unsupported_predicate_kind")
      end
    rescue UnsupportedPredicate => error
      unknown_pair(index, kind, left_raw, right_raw, error.reason)
    rescue StandardError => error
      unknown_pair(index, kind, left_raw, right_raw,
                   "pair_analysis_failed: #{error.class}: #{error.message}")
    end

    def merged_context(document, pair_spec)
      merged = {}
      document.each { |key, value| merged[key.to_s] = value }
      pair_spec.each do |key, value|
        key_name = key.to_s
        next if %w[left right candidates].include?(key_name)

        merged[key_name] = value
      end
      merged
    end

    def resolve_kind(context, left_raw, right_raw)
      raw_kind = fetch_any(context, "kind", "type", "family")
      raw_kind ||= left_candidate_kind(left_raw) || left_candidate_kind(right_raw)
      if raw_kind.nil?
        raw_kind = infer_kind(left_raw) || infer_kind(right_raw)
      end
      normalize_kind(raw_kind)
    end

    def left_candidate_kind(candidate)
      return nil unless candidate.is_a?(Hash)

      fetch_any(candidate, "kind", "type", "family")
    end

    def infer_kind(candidate)
      return "discount_rounding" if candidate.is_a?(String) && discount_variant_token(candidate)
      return nil unless candidate.is_a?(Hash)

      return "discount_rounding" if fetch_any(candidate, "variant", "rounding") ||
                                   discount_variant_token(fetch_any(candidate, "formula", "expression"))
      return "boolean_cnf" if key_present?(candidate, "clauses") || key_present?(candidate, "cnf")
      return "piecewise_threshold" if key_present?(candidate, "threshold") ||
                                     key_present?(candidate, "then_value") ||
                                     key_present?(candidate, "then") || key_present?(candidate, "else")
      if key_present?(candidate, "coefficients") || key_present?(candidate, "coeffs") ||
         (key_present?(candidate, "a") && key_present?(candidate, "b") && key_present?(candidate, "c"))
        return "multivar_linear"
      end
      if key_present?(candidate, "t") && key_present?(candidate, "a") && key_present?(candidate, "b")
        return "piecewise_threshold"
      end

      nil
    end

    def normalize_kind(raw_kind)
      return nil if raw_kind.nil?

      token = raw_kind.to_s.strip.downcase.gsub(/[\s-]+/, "_")
      case token
      when "discount_rounding", "discount", "discount_rounding_pair", "discount_rounding_ambiguity"
        "discount_rounding"
      when "multivar_linear", "multivariable_linear", "linear2", "linear_2", "linear_affine"
        "multivar_linear"
      when "piecewise_threshold", "piecewise", "piecewise_linear", "threshold_piecewise"
        "piecewise_threshold"
      when "boolean_cnf", "cnf", "boolean_cnf_pair", "boolean_formula_cnf"
        "boolean_cnf"
      else
        token
      end
    end

    def candidate_id(raw, fallback)
      if raw.is_a?(Hash)
        explicit = fetch_any(raw, "candidate_id", "id", "name")
        return explicit.to_s if explicit && !explicit.to_s.empty?
      end
      fallback
    end

    def normalize_candidate(raw, kind)
      # Strings/arrays are accepted only for unambiguous shorthand shapes.
      raw = { "variant" => raw } if kind == "discount_rounding" && raw.is_a?(String)
      raw = { "coefficients" => raw } if kind == "multivar_linear" && raw.is_a?(Array) && raw.length == 3
      if kind == "piecewise_threshold" && raw.is_a?(Array) && raw.length == 3
        raw = { "t" => raw[0], "a" => raw[1], "b" => raw[2] }
      end
      raw = { "clauses" => raw } if kind == "boolean_cnf" && raw.is_a?(Array) && raw.first.is_a?(Array)
      raw = { "formula" => raw } if kind == "boolean_cnf" && raw.is_a?(String)

      raise UnsupportedPredicate, "candidate_shape_unsupported" unless raw.is_a?(Hash)

      reject_opaque_keys!(raw)
      case kind
      when "discount_rounding"
        normalize_discount(raw)
      when "multivar_linear"
        normalize_linear(raw)
      when "piecewise_threshold"
        normalize_piecewise(raw)
      when "boolean_cnf"
        normalize_cnf(raw)
      else
        raise UnsupportedPredicate, "unsupported_predicate_kind"
      end
    end

    def reject_opaque_keys!(raw)
      forbidden = %w[
        proc lambda block callable opaque arbitrary predicate predicate_fn
        predicate_descriptor callback filter hook ruby_proc javascript eval unknown
      ].freeze
      keys = raw.keys.map { |key| key.to_s.downcase }
      if keys.any? { |key| forbidden.include?(key) }
        raise UnsupportedPredicate, "unsupported_non_linear_or_opaque_predicate"
      end
    end

    # --- discount_rounding ------------------------------------------------

    def normalize_discount(raw)
      value = fetch_any(raw, "variant", "spec", "rounding", "formula", "expression", "name")
      if value.nil? && fetched_op(raw)
        value = fetched_op(raw)
      end
      if value.is_a?(Hash)
        value = fetch_any(value, "variant", "name", "op", "formula")
      end
      variant = discount_variant_token(value)
      unless %w[A B].include?(variant)
        raise UnsupportedPredicate, "unsupported_non_linear_or_opaque_predicate"
      end

      {
        "kind" => "discount_rounding",
        "variant" => variant,
        "candidate_id" => candidate_id(raw, nil)
      }
    end

    def fetched_op(raw)
      fetch_any(raw, "op")
    end

    def discount_variant_token(value)
      return nil if value.nil?

      token = value.to_s.strip.downcase.gsub(/\s+/, "")
      return "A" if %w[
        a discounta discount_a discount_rounding_a
      ].include?(token)
      return "A" if [
        "final", "final_rounded_down", "round_down_final", "round_down_after_discount",
        "price_times_complement", "price_times_100_minus_rate_over_100",
        "p*(100-r)/100", "(p*(100-r))/100",
        "price*(100-rate)/100", "(price*(100-rate))/100"
      ].map { |text| text.downcase.gsub(/\s+/, "") }.include?(token)

      return "B" if %w[
        b discountb discount_b discount_rounding_b
      ].include?(token)
      return "B" if [
        "discount", "discount_rounded_down", "round_down_discount", "round_down_discount_amount",
        "price_minus_discount", "p-p*r/100", "p-(p*r/100)",
        "price-price*rate/100", "price-(price*rate/100)"
      ].map { |text| text.downcase.gsub(/\s+/, "") }.include?(token)

      nil
    end

    def discount_expr(variant, price, rate)
      sym = variant == "A" ? "discountA" : "discountB"
      "#{sym} #{price} #{rate}"
    end

    def eval_discount(variant, price, rate)
      case variant
      when "A"
        price * (100 - rate) / 100
      when "B"
        price - price * rate / 100
      else
        raise UnsupportedPredicate, "unsupported_discount_variant"
      end
    end

    def normalize_discount_input(raw)
      if raw.is_a?(Hash)
        price = fetch_any(raw, "p", "price", "x")
        rate = fetch_any(raw, "r", "rate", "y")
      elsif raw.is_a?(Array) && raw.length == 2
        price, rate = raw
      else
        raise UnsupportedPredicate, "unsupported_discount_input_shape"
      end
      unless price.is_a?(Integer) && rate.is_a?(Integer)
        raise UnsupportedPredicate, "discount_inputs_must_be_integers"
      end

      [price, rate]
    end

    def normalize_discount_inputs(value, default)
      return default if value.nil?

      items = value.is_a?(Array) ? value : [value]
      items = [items] if items.length == 2 && items.all? { |item| item.is_a?(Integer) }
      items.map { |item| normalize_discount_input(item) }
    end

    def discount_restricted_equivalence_domain?(domain)
      if domain.is_a?(String)
        token = domain.strip.downcase.gsub(/[\s-]+/, "_")
        return token == "multiples_of_100" || token == "price_multiples_of_100"
      end
      return false unless domain.is_a?(Hash)

      multiple = fetch_any(domain, "price_multiple_of", "price_multiples_of", "multiple_of",
                           "price_divisible_by", "multiple")
      return false unless multiple == 100

      rate_min = fetch_any(domain, "rate_min", "min_rate")
      rate_max = fetch_any(domain, "rate_max", "max_rate")
      return false if rate_min && rate_min < 0
      return false if rate_max && rate_max > 100

      price_min = fetch_any(domain, "price_min", "min_price")
      return false if price_min && price_min < 0

      true
    end

    def analyze_discount_pair(left, right, context, index, dir, repo_root)
      lv = left.fetch("variant")
      rv = right.fetch("variant")
      raw_points = option_value(context, "agreement_inputs", "test_inputs", "inputs", "probe_inputs", "examples")
      points = normalize_discount_inputs(raw_points, DISCOUNT_DEFAULT_POINTS)

      agreement_checks = []
      points.each do |price, rate|
        left_output = eval_discount(lv, price, rate)
        right_output = eval_discount(rv, price, rate)
        unless left_output == right_output
          return unknown_pair(
            index, "discount_rounding", left, right, "agreement_input_inconsistent",
            "agreement_checks" => [{
              "input" => [price, rate],
              "left_output" => left_output, "right_output" => right_output, "agreed" => false
            }]
          )
        end
        agreement_checks << {
          "input" => [price, rate],
          "left_output" => left_output,
          "right_output" => right_output,
          "agreed" => true
        }
      end

      domain = option_value(context, "domain")
      relation = if lv == rv
                   :same_variant
                 elsif discount_restricted_equivalence_domain?(domain)
                   :multiples_of_100
                 else
                   :distinct_variants
                 end

      witness_info = nil
      equivalence_proof = nil
      execution_checks = []
      theorems = []
      theorem_names = []

      if relation == :distinct_variants
        hint = option_value(context, "witness", "witness_input")
        candidate_inputs = []
        candidate_inputs << normalize_discount_input(hint) if hint
        candidate_inputs << DISCOUNT_CANONICAL_WITNESS
        witness = candidate_inputs.find do |price, rate|
          eval_discount(lv, price, rate) != eval_discount(rv, price, rate)
        end
        if witness.nil?
          (1..200).each do |price|
            (0..100).each do |rate|
              next unless eval_discount(lv, price, rate) != eval_discount(rv, price, rate)

              witness = [price, rate]
              break
            end
            break if witness
          end
        end
        unless witness
          return unknown_pair(index, "discount_rounding", left, right,
                              "no_distinguishing_witness_found")
        end

        price, rate = witness
        left_output = eval_discount(lv, price, rate)
        right_output = eval_discount(rv, price, rate)
        unless left_output != right_output
          return unknown_pair(index, "discount_rounding", left, right,
                              "ruby_witness_did_not_distinguish")
        end
        witness_info = {
          "input" => [price, rate],
          "left_output" => left_output,
          "right_output" => right_output,
          "different" => true
        }
        execution_checks << witness_info
        theorem_name = "cap_pair_#{index}_distinguishes"
        theorem_names << theorem_name
        theorems << [
          "theorem #{theorem_name} :",
          "    Not (#{discount_expr(lv, price, rate)} = #{discount_expr(rv, price, rate)}) := by",
          "  decide"
        ].join("\n")
      else
        extra_points = [[100, 0], [100, 100], [0, 10], [2000, 20]]
        sample_points = (points + extra_points).uniq
        sample_points.each do |price, rate|
          left_output = eval_discount(lv, price, rate)
          right_output = eval_discount(rv, price, rate)
          unless left_output == right_output
            return unknown_pair(index, "discount_rounding", left, right,
                                "ruby_equivalence_check_failed",
                                "equivalence_check" => {
                                  "input" => [price, rate],
                                  "left_output" => left_output,
                                  "right_output" => right_output
                                })
          end
          execution_checks << {
            "input" => [price, rate],
            "left_output" => left_output,
            "right_output" => right_output,
            "agreed" => true
          }
        end

        theorem_name = "cap_pair_#{index}_equivalent"
        theorem_names << theorem_name
        if relation == :same_variant
          symbol = lv == "A" ? "discountA" : "discountB"
          equivalence_proof = [
            "theorem #{theorem_name} (p r : Int) :",
            "    #{symbol} p r = #{symbol} p r := by",
            "  rfl"
          ].join("\n")
        else
          equivalence_proof = [
            "theorem #{theorem_name} (k r : Int) (hk : k >= 0) (hr0 : 0 <= r) (hr1 : r <= 100) :",
            "    discountA (100 * k) r = discountB (100 * k) r := by",
            "  exact discount_rounding_agree_on_multiples_of_100 k r hk hr0 hr1"
          ].join("\n")
        end
        theorems << equivalence_proof
      end

      agreement_checks.each_with_index do |check, check_index|
        price, rate = check.fetch("input")
        theorem_name = "cap_pair_#{index}_agree_#{check_index}"
        theorem_names << theorem_name
        check["lean_theorem"] = theorem_name
        theorems << [
          "theorem #{theorem_name} :",
          "    #{discount_expr(lv, price, rate)} = #{discount_expr(rv, price, rate)} := by",
          "  decide"
        ].join("\n")
      end

      proof = generate_and_verify(index, dir, repo_root, theorems, theorem_names)
      unless proof["status"] == "proved"
        return unknown_pair(index, "discount_rounding", left, right,
                            "lean_certificate_not_proved",
                            "agreement_checks" => agreement_checks,
                            "certificate" => proof)
      end

      status = relation == :distinct_variants ? "ambiguous" : "equivalent"
      pair_result(
        index, status, "discount_rounding", left, right,
        "domain" => domain,
        "witness" => witness_info,
        "agreement_checks" => agreement_checks,
        "ruby_execution" => {
          "status" => "verified",
          "engine" => RUBY_ENGINE,
          "ruby_version" => RUBY_VERSION,
          "runtime" => runtime_info,
          "agreement_checks" => agreement_checks,
          "equivalence_checks" => execution_checks,
          "witness" => witness_info
        },
        "certificate" => proof
      )
    end

    # --- multivar_linear --------------------------------------------------

    def normalize_linear(raw)
      expression = fetch_any(raw, "expression", "formula")
      if expression && !expression.is_a?(Hash) && !expression.is_a?(Array)
        coefficients = parse_linear_expression(expression.to_s)
      elsif expression.is_a?(Hash) || expression.is_a?(Array)
        raise UnsupportedPredicate, "unsupported_non_linear_or_opaque_predicate"
      else
        coefficients = extract_linear_coefficients(raw)
      end
      a, b, c = coefficients
      unless [a, b, c].all? { |value| value.is_a?(Integer) }
        raise UnsupportedPredicate, "linear_coefficients_must_be_integers"
      end

      {
        "kind" => "multivar_linear",
        "a" => a, "b" => b, "c" => c,
        "candidate_id" => candidate_id(raw, nil)
      }
    end

    def extract_linear_coefficients(raw)
      op = fetch_any(raw, "op", "operator")
      if op && !%w[linear linear2 affine add mul].include?(op.to_s.downcase)
        raise UnsupportedPredicate, "unsupported_non_linear_or_opaque_predicate"
      end
      if key_present?(raw, "x2") || key_present?(raw, "y2") || key_present?(raw, "xy") ||
         key_present?(raw, "product") || key_present?(raw, "modulo") || key_present?(raw, "pow")
        raise UnsupportedPredicate, "unsupported_non_linear_or_opaque_predicate"
      end

      coeffs = fetch_any(raw, "coefficients", "coeffs", "params", "parameters")
      if coeffs.is_a?(Hash)
        a = fetch_any(coeffs, "a", "coef_a", "x")
        b = fetch_any(coeffs, "b", "coef_b", "y")
        c = fetch_any(coeffs, "c", "coef_c", "const", "constant")
      elsif coeffs.is_a?(Array) && coeffs.length == 3
        a, b, c = coeffs
      else
        a = fetch_any(raw, "a", "coef_a", "coefficient_a", "x_coefficient")
        b = fetch_any(raw, "b", "coef_b", "coefficient_b", "y_coefficient")
        c = fetch_any(raw, "c", "coef_c", "coefficient_c", "constant")
      end
      [a, b, c]
    end

    def parse_linear_expression(text)
      compact = text.downcase.gsub(/\s+/, "")
      match = /\A([+-]?\d+)\*?x([+-]\d+)\*?y([+-]\d+)?\z/.match(compact)
      unless match
        raise UnsupportedPredicate, "unsupported_non_linear_or_opaque_predicate"
      end

      [match[1].to_i, match[2].to_i, (match[3] || "0").to_i]
    end

    def linear_expr(candidate, x, y)
      "linear2 #{lean_int(candidate.fetch('a'))} #{lean_int(candidate.fetch('b'))} " \
        "#{lean_int(candidate.fetch('c'))} #{lean_int(x)} #{lean_int(y)}"
    end

    def lean_int(value)
      value.negative? ? "(#{value})" : value.to_s
    end

    def eval_linear(candidate, x, y)
      candidate.fetch("a") * x + candidate.fetch("b") * y + candidate.fetch("c")
    end

    def normalize_linear_input(raw)
      if raw.is_a?(Hash)
        x = fetch_any(raw, "x", "first")
        y = fetch_any(raw, "y", "second")
      elsif raw.is_a?(Array) && raw.length == 2
        x, y = raw
      else
        raise UnsupportedPredicate, "unsupported_linear_input_shape"
      end
      unless x.is_a?(Integer) && y.is_a?(Integer)
        raise UnsupportedPredicate, "linear_inputs_must_be_integers"
      end

      [x, y]
    end

    def analyze_linear_pair(left, right, context, index, dir, repo_root)
      equivalent = left["a"] == right["a"] &&
                   left["b"] == right["b"] &&
                   left["c"] == right["c"]

      witness_info = nil
      execution_checks = []
      theorems = []
      theorem_names = []

      if equivalent
        requested = option_value(context, "agreement_inputs", "test_inputs", "inputs", "probe_inputs")
        extra = if requested.nil?
                  []
                else
                  items = requested.is_a?(Array) ? requested : [requested]
                  items = [items] if items.length == 2 && items.all? { |item| item.is_a?(Integer) }
                  items.map { |item| normalize_linear_input(item) }
                end
        (LINEAR_SAMPLES + extra).uniq.each do |x, y|
          lo = eval_linear(left, x, y)
          ro = eval_linear(right, x, y)
          unless lo == ro
            return unknown_pair(index, "multivar_linear", left, right,
                                "ruby_equivalence_check_failed",
                                "equivalence_check" => {
                                  "input" => [x, y], "left_output" => lo, "right_output" => ro
                                })
          end
          execution_checks << {
            "input" => [x, y], "left_output" => lo, "right_output" => ro, "agreed" => true
          }
        end

        theorem_name = "cap_pair_#{index}_equivalent"
        theorem_names << theorem_name
        theorems << [
          "theorem #{theorem_name} :",
          "    (forall p : Prod Int Int,",
          "      linear2 #{lean_int(left.fetch('a'))} #{lean_int(left.fetch('b'))} #{lean_int(left.fetch('c'))} p.1 p.2 =",
          "        linear2 #{lean_int(right.fetch('a'))} #{lean_int(right.fetch('b'))} #{lean_int(right.fetch('c'))} p.1 p.2) := by",
          "  apply (multivar_linear_witness_sound " \
          "#{lean_int(left.fetch('a'))} #{lean_int(left.fetch('b'))} #{lean_int(left.fetch('c'))} " \
          "#{lean_int(right.fetch('a'))} #{lean_int(right.fetch('b'))} #{lean_int(right.fetch('c'))}).mpr",
          "  exact And.intro rfl (And.intro rfl rfl)"
        ].join("\n")
        status = "equivalent"
      else
        witness = LINEAR_PROBES.find do |x, y|
          eval_linear(left, x, y) != eval_linear(right, x, y)
        end
        unless witness
          return unknown_pair(index, "multivar_linear", left, right,
                              "linear_probe_completeness_failed")
        end

        x, y = witness
        lo = eval_linear(left, x, y)
        ro = eval_linear(right, x, y)
        unless lo != ro
          return unknown_pair(index, "multivar_linear", left, right,
                              "ruby_witness_did_not_distinguish")
        end
        witness_info = {
          "input" => [x, y],
          "left_output" => lo,
          "right_output" => ro,
          "different" => true
        }
        execution_checks << witness_info
        theorem_name = "cap_pair_#{index}_distinguishes"
        theorem_names << theorem_name
        theorems << [
          "theorem #{theorem_name} :",
          "    Not (#{linear_expr(left, x, y)} = #{linear_expr(right, x, y)}) := by",
          "  decide"
        ].join("\n")
        status = "ambiguous"
      end

      proof = generate_and_verify(index, dir, repo_root, theorems, theorem_names)
      unless proof["status"] == "proved"
        return unknown_pair(index, "multivar_linear", left, right,
                            "lean_certificate_not_proved",
                            "certificate" => proof)
      end

      pair_result(
        index, status, "multivar_linear", left, right,
        "witness" => witness_info,
        "ruby_execution" => {
          "status" => "verified",
          "engine" => RUBY_ENGINE,
          "ruby_version" => RUBY_VERSION,
          "runtime" => runtime_info,
          "checks" => execution_checks,
          "witness" => witness_info
        },
        "certificate" => proof
      )
    end

    # --- piecewise_threshold ---------------------------------------------

    def normalize_piecewise(raw)
      expression = fetch_any(raw, "expression", "formula")
      if expression.is_a?(String)
        threshold, then_value, else_value = parse_piecewise_expression(expression)
      elsif expression && !expression.is_a?(String)
        raise UnsupportedPredicate, "unsupported_non_linear_or_opaque_predicate"
      else
        threshold = fetch_any(raw, "t", "threshold", "bound", "cutoff", "limit")
        then_value = fetch_any(raw, "a", "then", "then_value", "true_value",
                               "value_if_le", "le_value", "low")
        else_value = fetch_any(raw, "b", "else", "else_value", "false_value",
                               "value_if_gt", "gt_value", "high")
      end
      unless [threshold, then_value, else_value].all? { |value| value.is_a?(Integer) }
        raise UnsupportedPredicate, "piecewise_values_must_be_integers"
      end

      {
        "kind" => "piecewise_threshold",
        "t" => threshold, "a" => then_value, "b" => else_value,
        "candidate_id" => candidate_id(raw, nil)
      }
    end

    def parse_piecewise_expression(text)
      compact = text.strip
      patterns = [
        /\Aif\s+x\s*<=\s*(-?\d+)\s+then\s+(-?\d+)\s+else\s+(-?\d+)\z/i,
        /\Aif\s+x\s*<=\s*\(?\s*(-?\d+)\s*\)?\s+then\s+\(?\s*(-?\d+)\s*\)?\s+else\s+\(?\s*(-?\d+)\s*\)?\z/i,
        /\Ax\s*<=\s*(-?\d+)\s*\?\s*(-?\d+)\s*:\s*(-?\d+)\z/i
      ]
      patterns.each do |pattern|
        match = pattern.match(compact)
        return [match[1].to_i, match[2].to_i, match[3].to_i] if match
      end
      raise UnsupportedPredicate, "unsupported_non_linear_or_opaque_predicate"
    end

    def eval_piecewise(candidate, x)
      x <= candidate.fetch("t") ? candidate.fetch("a") : candidate.fetch("b")
    end

    def piecewise_expr(candidate, x)
      "piecewise #{lean_int(candidate.fetch('t'))} #{lean_int(candidate.fetch('a'))} " \
        "#{lean_int(candidate.fetch('b'))} #{lean_int(x)}"
    end

    def normalize_piecewise_input(raw)
      if raw.is_a?(Hash)
        value = fetch_any(raw, "x", "input")
      elsif raw.is_a?(Array) && raw.length == 1
        value = raw[0]
      else
        value = raw
      end
      unless value.is_a?(Integer)
        raise UnsupportedPredicate, "piecewise_input_must_be_integer"
      end
      value
    end

    def normalize_piecewise_inputs(value, default)
      return default if value.nil?

      items = value.is_a?(Array) ? value : [value]
      items.map { |item| normalize_piecewise_input(item) }
    end

    def analyze_piecewise_pair(left, right, context, index, dir, repo_root)
      t1, a1, b1 = left.values_at("t", "a", "b")
      t2, a2, b2 = right.values_at("t", "a", "b")
      branch_same_threshold = t1 == t2 && a1 == a2 && b1 == b2
      branch_constant = a1 == b1 && a1 == a2 && a1 == b2
      equivalent = branch_same_threshold || branch_constant

      witness_info = nil
      execution_checks = []
      theorems = []
      theorem_names = []

      if equivalent
        requested = option_value(context, "agreement_inputs", "test_inputs", "inputs", "probe_inputs")
        extra = requested.nil? ? [] : normalize_piecewise_inputs(requested, [])
        critical = [t1 - 1, t1, t1 + 1, t2 - 1, t2, t2 + 1, 0, 1, -1]
        (critical + extra).uniq.each do |x|
          lo = eval_piecewise(left, x)
          ro = eval_piecewise(right, x)
          unless lo == ro
            return unknown_pair(index, "piecewise_threshold", left, right,
                                "ruby_equivalence_check_failed",
                                "equivalence_check" => {
                                  "input" => x, "left_output" => lo, "right_output" => ro
                                })
          end
          execution_checks << {
            "input" => x, "left_output" => lo, "right_output" => ro, "agreed" => true
          }
        end

        theorem_name = "cap_pair_#{index}_equivalent"
        theorem_names << theorem_name
        branch_proof = if branch_same_threshold
                         ["  left", "  exact And.intro rfl (And.intro rfl rfl)"]
                       else
                         ["  right", "  exact And.intro rfl (And.intro rfl rfl)"]
                       end
        theorems << ([
          "theorem #{theorem_name} :",
          "    (forall x : Int,",
          "      piecewise #{lean_int(t1)} #{lean_int(a1)} #{lean_int(b1)} x =",
          "        piecewise #{lean_int(t2)} #{lean_int(a2)} #{lean_int(b2)} x) := by",
          "  apply (piecewise_equiv_iff_pointwise_all_int " \
          "#{lean_int(t1)} #{lean_int(a1)} #{lean_int(b1)} " \
          "#{lean_int(t2)} #{lean_int(a2)} #{lean_int(b2)}).mpr"
        ] + branch_proof).join("\n")
        status = "equivalent"
      else
        candidates = [t1, t1 + 1, t2, t2 + 1, t1 - 1, t2 - 1,
                      t1 + 2, t2 + 2, t1 - 2, t2 - 2].uniq
        witness = candidates.find { |x| eval_piecewise(left, x) != eval_piecewise(right, x) }
        unless witness
          return unknown_pair(index, "piecewise_threshold", left, right,
                              "piecewise_critical_witness_not_found")
        end

        lo = eval_piecewise(left, witness)
        ro = eval_piecewise(right, witness)
        unless lo != ro
          return unknown_pair(index, "piecewise_threshold", left, right,
                              "ruby_witness_did_not_distinguish")
        end
        witness_info = {
          "input" => witness,
          "left_output" => lo,
          "right_output" => ro,
          "different" => true
        }
        execution_checks << witness_info
        theorem_name = "cap_pair_#{index}_distinguishes"
        theorem_names << theorem_name
        theorems << [
          "theorem #{theorem_name} :",
          "    Not (#{piecewise_expr(left, witness)} = #{piecewise_expr(right, witness)}) := by",
          "  unfold piecewise",
          "  decide"
        ].join("\n")
        status = "ambiguous"
      end

      proof = generate_and_verify(index, dir, repo_root, theorems, theorem_names)
      unless proof["status"] == "proved"
        return unknown_pair(index, "piecewise_threshold", left, right,
                            "lean_certificate_not_proved",
                            "certificate" => proof)
      end

      pair_result(
        index, status, "piecewise_threshold", left, right,
        "witness" => witness_info,
        "ruby_execution" => {
          "status" => "verified",
          "engine" => RUBY_ENGINE,
          "ruby_version" => RUBY_VERSION,
          "runtime" => runtime_info,
          "checks" => execution_checks,
          "witness" => witness_info
        },
        "certificate" => proof
      )
    end

    # --- boolean_cnf ------------------------------------------------------

    def normalize_cnf(raw)
      clauses_raw = fetch_any(raw, "clauses", "cnf", "formula", "expression")
      raise UnsupportedPredicate, "cnf_missing_clauses" if clauses_raw.nil?

      if clauses_raw.is_a?(Hash)
        clause_value = fetch_any(clauses_raw, "clauses", "cnf", "formula")
        raise UnsupportedPredicate, "cnf_missing_clauses" if clause_value.nil?

        clauses_raw = clause_value
      end
      clauses =
        if clauses_raw.is_a?(String)
          parse_cnf_string(clauses_raw)
        elsif clauses_raw.is_a?(Array)
          clauses_raw.map { |clause| normalize_clause(clause) }
        else
          raise UnsupportedPredicate, "unsupported_non_linear_or_opaque_predicate"
        end
      variables = fetch_any(raw, "variables", "vars")
      if variables.is_a?(Array)
        variables.each do |variable|
          normalized = normalize_cnf_variable(variable.to_s)
          raise UnsupportedPredicate, "unsupported_cnf_variable" unless normalized
        end
      end

      {
        "kind" => "boolean_cnf",
        "clauses" => clauses,
        "candidate_id" => candidate_id(raw, nil)
      }
    end

    def parse_cnf_string(text)
      stripped = text.strip
      raise UnsupportedPredicate, "empty_cnf_formula" if stripped.empty?

      stripped = strip_outer_parens(stripped)
      clause_texts = stripped.split(/\s*(?:&&|∧|\band\b)\s*/i)
      clause_texts.map do |clause_text|
        clause = strip_outer_parens(clause_text.strip)
        literals = clause.split(/\s*(?:\|\||∨|\bor\b|\|)\s*/i)
        raise UnsupportedPredicate, "empty_cnf_clause" if literals.empty?

        literals.map { |literal| normalize_cnf_literal(literal) }
      end
    end

    def strip_outer_parens(text)
      stripped = text.strip
      return stripped unless stripped.start_with?("(") && stripped.end_with?(")")

      depth = 0
      stripped.each_char.with_index do |char, index|
        depth += 1 if char == "("
        depth -= 1 if char == ")"
        return stripped if depth.zero? && index < stripped.length - 1
      end
      depth.zero? ? stripped[1..-2].strip : stripped
    end

    def normalize_clause(raw)
      case raw
      when String
        text = strip_outer_parens(raw.strip)
        literals = text.split(/\s*(?:\|\||∨|\bor\b|\|)\s*/i)
        literals.map { |literal| normalize_cnf_literal(literal) }
      when Array
        raw.map { |literal| normalize_cnf_literal(literal) }
      else
        raise UnsupportedPredicate, "unsupported_cnf_clause_shape"
      end
    end

    def normalize_cnf_literal(raw)
      if raw.is_a?(String)
        token = raw.strip.downcase
        negated = false
        if token.start_with?("not ")
          negated = true
          token = token.sub(/\Anot\s+/, "").strip
        elsif token.start_with?("~", "!", "¬", "-")
          negated = true
          token = token[1..].strip
        end
        variable = normalize_cnf_variable(token)
        raise UnsupportedPredicate, "unsupported_cnf_variable" unless variable

        [variable, negated]
      elsif raw.is_a?(Hash)
        variable_raw = fetch_any(raw, "var", "variable", "name", "v")
        variable = normalize_cnf_variable(variable_raw.to_s)
        raise UnsupportedPredicate, "unsupported_cnf_variable" unless variable

        negated_raw = fetch_any(raw, "negated", "neg", "negative")
        if negated_raw.nil?
          sign = fetch_any(raw, "sign", "polarity", "op")
          negated = %w[neg negative not negated].include?(sign.to_s.downcase)
        else
          negated = negated_raw == true
        end
        [variable, negated]
      elsif raw.is_a?(Array) && raw.length == 2
        if raw[0].to_s.downcase == "not"
          variable = normalize_cnf_variable(raw[1].to_s)
          raise UnsupportedPredicate, "unsupported_cnf_variable" unless variable

          [variable, true]
        else
          variable = normalize_cnf_variable(raw[0].to_s)
          raise UnsupportedPredicate, "unsupported_cnf_variable" unless variable

          [variable, raw[1] == true]
        end
      else
        raise UnsupportedPredicate, "unsupported_cnf_literal_shape"
      end
    end

    def normalize_cnf_variable(text)
      case text.strip.downcase
      when "x", "vx" then "x"
      when "y", "vy" then "y"
      when "z", "vz" then "z"
      else nil
      end
    end

    def eval_literal(literal, assignment)
      variable, negated = literal
      value = assignment.fetch(variable)
      negated ? !value : value
    end

    def eval_cnf(clauses, assignment)
      clauses.all? do |clause|
        clause.any? { |literal| eval_literal(literal, assignment) == true }
      end
    end

    def lean_assignment_var(variable)
      case variable
      when "x" then "Var.vx"
      when "y" then "Var.vy"
      else "Var.vz"
      end
    end

    def lean_cnf(clauses)
      rendered_clauses = clauses.map do |clause|
        rendered_literals = clause.map do |variable, negated|
          constructor = negated ? "Literal.neg" : "Literal.pos"
          "#{constructor} #{lean_assignment_var(variable)}"
        end
        "Clause.mk [#{rendered_literals.join(', ')}]"
      end
      "CNF.mk [#{rendered_clauses.join(', ')}]"
    end

    def assignment_to_json(assignment)
      assignment.dup
    end

    def lean_assignment(assignment)
      "Assignment.mk #{assignment.fetch('x')} #{assignment.fetch('y')} #{assignment.fetch('z')}"
    end

    def analyze_cnf_pair(left, right, context, index, dir, repo_root)
      evaluations = ASSIGNMENTS.map do |assignment|
        lo = eval_cnf(left.fetch("clauses"), assignment)
        ro = eval_cnf(right.fetch("clauses"), assignment)
        {
          "assignment" => assignment_to_json(assignment),
          "left_output" => lo,
          "right_output" => ro,
          "agreed" => lo == ro
        }
      end
      mismatch = evaluations.find { |row| !row["agreed"] }
      equivalent = mismatch.nil?

      left_def = "def cap_pair_#{index}_left : CNF := #{lean_cnf(left.fetch('clauses'))}"
      right_def = "def cap_pair_#{index}_right : CNF := #{lean_cnf(right.fetch('clauses'))}"
      theorems = [left_def, right_def]
      theorem_names = []

      if equivalent
        theorem_name = "cap_pair_#{index}_equivalent"
        theorem_names << theorem_name
        theorems << [
          "theorem #{theorem_name} :",
          "    (forall a : Assignment,",
          "      evalCNF cap_pair_#{index}_left a = evalCNF cap_pair_#{index}_right a) := by",
          "  apply (boolean_cnf_ambiguity_decidable cap_pair_#{index}_left cap_pair_#{index}_right).mpr",
          "  decide"
        ].join("\n")
        status = "equivalent"
        witness_info = nil
      else
        witness = mismatch.fetch("assignment")
        lo = mismatch.fetch("left_output")
        ro = mismatch.fetch("right_output")
        unless lo != ro
          return unknown_pair(index, "boolean_cnf", left, right,
                              "ruby_witness_did_not_distinguish")
        end
        witness_name = "cap_pair_#{index}_witness"
        theorem_name = "cap_pair_#{index}_distinguishes"
        theorem_names << theorem_name
        theorems << "def #{witness_name} : Assignment := #{lean_assignment(witness)}"
        theorems << [
          "theorem #{theorem_name} :",
          "    Not (evalCNF cap_pair_#{index}_left #{witness_name} =",
          "      evalCNF cap_pair_#{index}_right #{witness_name}) := by",
          "  decide"
        ].join("\n")
        status = "ambiguous"
        witness_info = {
          "assignment" => assignment_to_json(witness),
          "left_output" => lo,
          "right_output" => ro,
          "different" => true
        }
      end

      proof = generate_and_verify(index, dir, repo_root, theorems, theorem_names)
      unless proof["status"] == "proved"
        return unknown_pair(index, "boolean_cnf", left, right,
                            "lean_certificate_not_proved",
                            "certificate" => proof)
      end

      pair_result(
        index, status, "boolean_cnf", left, right,
        "witness" => witness_info,
        "ruby_execution" => {
          "status" => "verified",
          "engine" => RUBY_ENGINE,
          "ruby_version" => RUBY_VERSION,
          "runtime" => runtime_info,
          "checked_assignments" => evaluations.length,
          "checks" => evaluations,
          "witness" => witness_info
        },
        "certificate" => proof
      )
    end

    # --- certificate generation / pair result helpers --------------------

    def generate_and_verify(index, dir, _repo_root, theorems, theorem_names)
      filename = "pair_#{index}_certificate.lean"
      base = GenAudit.base("CapAmbiguityDetect").rstrip
      lines = [base, "", "namespace CapAmbiguityDetect", ""]
      theorems.each do |theorem|
        lines << theorem
        lines << ""
      end
      theorem_names.each do |name|
        lines << "#print axioms #{name}"
      end
      lines << ""
      lines << "end CapAmbiguityDetect"
      source = "#{lines.join("\n")}\n"
      verify_certificate(dir, filename, source, expected_theorems: theorem_names)
        .merge("output_dir" => File.expand_path(dir))
    end

    def pair_result(index, status, kind, left, right, extra = {})
      {
        "pair_index" => index,
        "status" => status,
        "kind" => kind,
        "left" => left,
        "right" => right,
        "scope" => "cruby_3_4_13_and_lean_certificate"
      }.merge(extra).merge(ALWAYS_UNKNOWN)
    end

    def unknown_pair(index, kind, left, right, reason, extra = {})
      {
        "pair_index" => index,
        "status" => "unknown",
        "kind" => kind,
        "left" => left,
        "right" => right,
        "reason" => reason,
        "scope" => "failed_closed_unknown",
        "ruby_execution" => { "status" => "unknown", "reason" => reason },
        "certificate" => { "status" => "unknown", "reason" => reason }
      }.merge(extra).merge(ALWAYS_UNKNOWN)
    end

    def option_value(context, *keys)
      keys.each do |key|
        return context[key] if context.key?(key)
        symbol = key.to_sym
        return context[symbol] if context.key?(symbol)
      end
      nil
    end

    def fetch_any(hash, *keys)
      return nil unless hash.is_a?(Hash)

      keys.each do |key|
        return hash[key] if hash.key?(key)
        symbol = key.to_sym
        return hash[symbol] if hash.key?(symbol)
      end
      nil
    end

    def key_present?(hash, key)
      return false unless hash.is_a?(Hash)

      hash.key?(key) || hash.key?(key.to_sym)
    end
  end
end
