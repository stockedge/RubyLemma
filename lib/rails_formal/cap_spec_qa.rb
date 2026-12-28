# frozen_string_literal: true

require "digest"
require "json"
require "fileutils"
require_relative "gen_audit"

module RailsFormal
  # W177 (Capability 6): Specification-only question answering with
  # zero-hallucination gates, SHA-256 digest binding, PR diff boundary
  # detection, multi-hop contract graph evaluation, and Lean certificate
  # verification.
  module CapSpecQA
    SCHEMA_VERSION = 1
    KIND = "rails_formal_cap_spec_qa"

    BOUNDARIES = {
      "unmodeled_side_effects" => "unknown",
      "unapproved_normative_decisions" => "unknown",
      "natural_language_freeform_qa" => "unknown"
    }.freeze

    STATUSES = %w[answerable evidence_stale underspecified unsupported unknown].freeze

    KIND_NAMES = {
      approval_amount: "approvalAmount",
      out_of_scope_effect: "outOfScopeEffect",
      pr_diff_boundary: "prDiffBoundary",
      multi_hop_chain: "multiHopChain",
      underspecified_query: "underspecifiedQuery"
    }.freeze

    class ExpressionError < ArgumentError; end

    module_function

    def sha256(text)
      Digest::SHA256.hexdigest(text.to_s)
    end

    def hget(hash, *keys)
      return nil unless hash.is_a?(Hash)

      keys.each do |key|
        return hash[key] if hash.key?(key)

        sym = key.respond_to?(:to_sym) ? key.to_sym : nil
        return hash[sym] if sym && hash.key?(sym)
      end
      nil
    end

    def hhas?(hash, *keys)
      return false unless hash.is_a?(Hash)

      keys.any? do |key|
        sym = key.respond_to?(:to_sym) ? key.to_sym : nil
        hash.key?(key) || (sym && hash.key?(sym))
      end
    end

    def with_boundaries(report)
      report.merge(BOUNDARIES)
    end

    def base_lean
      File.read(File.expand_path("../../Rails/CapSpecQA.lean", __dir__), encoding: "UTF-8")
    end

    def lean_escape(value)
      value.to_s.gsub("\\", "\\\\\\\\").gsub('"', '\\"').gsub("\n", "\\n").gsub("\r", "\\r")
    end

    def lean_bool(value)
      value ? "true" : "false"
    end

    def lean_kind(kind)
      case kind.to_s
      when "approval_amount" then ".approvalAmount"
      when "out_of_scope_effect" then ".outOfScopeEffect"
      when "pr_diff_boundary" then ".prDiffBoundary"
      when "multi_hop_chain" then ".multiHopChain"
      when "underspecified_query" then ".underspecifiedQuery"
      else ".approvalAmount"
      end
    end

    def lean_verdict(status, answer_value)
      case status.to_s
      when "answerable" then ".answerable #{lean_bool(answer_value)}"
      when "evidence_stale" then ".evidenceStale"
      when "underspecified" then ".underspecified"
      when "unsupported" then ".unsupported"
      else ".unknown"
      end
    end

    def env_for(input)
      case input
      when Hash
        env = {}
        input.each do |key, value|
          env[key.to_s] = value
          env[key.to_sym] = value
        end
        unless env.key?("x") || env.key?(:x)
          fallback = env["amount"] || env["value"] || env["input"] || env["price"] ||
                     env[:amount] || env[:value] || env[:input] || env[:price]
          if fallback
            env["x"] = fallback
            env[:x] = fallback
          end
        end
        env
      when Integer, Float
        env = {}
        %w[x n v value input amount tier price].each do |name|
          env[name] = input
          env[name.to_sym] = input
        end
        env
      else
        { "x" => input, :x => input }
      end
    end

    def extract_number(input)
      case input
      when Integer
        input
      when Float
        input == input.to_i ? input.to_i : input
      when Hash
        value = hget(input, "amount", "value", "x", "input", "price")
        return value if value.is_a?(Integer) || value.is_a?(Float)

        values = input.values.select { |v| v.is_a?(Integer) || v.is_a?(Float) }
        values.length == 1 ? values.first : nil
      else
        nil
      end
    end

    # Safe recursive-descent expression evaluator for declarative policy and
    # contract graph expressions in JSON bundles. It supports integer
    # arithmetic, comparisons, boolean operators, and if/then/else.
    class Expression
      Token = Struct.new(:type, :value)

      def self.parse(source)
        raise ExpressionError, "expression must be a string" unless source.is_a?(String)
        raise ExpressionError, "empty expression" if source.strip.empty?

        new(tokenize(source)).parse
      end

      def self.tokenize(source)
        tokens = []
        i = 0
        while i < source.length
          ch = source[i]
          if ch =~ /\s/
            i += 1
          elsif source[i, 2] == "<=" || source[i, 2] == ">=" ||
                source[i, 2] == "==" || source[i, 2] == "!=" ||
                source[i, 2] == "&&" || source[i, 2] == "||" ||
                source[i, 2] == "/\\" || source[i, 2] == "\\/"
            op = source[i, 2]
            op = "&&" if op == "/\\"
            op = "||" if op == "\\/"
            tokens << Token.new(:op, op)
            i += 2
          elsif "()+-*/?:<>!,".include?(ch)
            tokens << Token.new(:op, ch)
            i += 1
          elsif ch =~ /[0-9]/
            j = i
            j += 1 while j < source.length && source[j] =~ /[0-9]/
            tokens << Token.new(:int, source[i...j].to_i)
            i = j
          elsif ch =~ /[A-Za-z_]/
            j = i
            j += 1 while j < source.length && source[j] =~ /[A-Za-z0-9_]/
            word = source[i...j]
            if %w[and or not if then else true false].include?(word)
              tokens << Token.new(:word, word)
            else
              tokens << Token.new(:ident, word)
            end
            i = j
          else
            raise ExpressionError, "unexpected character #{ch.inspect}"
          end
        end
        tokens << Token.new(:eof, nil)
        tokens
      end

      def initialize(tokens)
        @tokens = tokens
        @pos = 0
      end

      def parse
        fn = parse_conditional
        raise ExpressionError, "unexpected trailing token #{peek.value.inspect}" unless peek.type == :eof

        fn
      end

      private

      def peek
        @tokens[@pos]
      end

      def advance
        token = peek
        @pos += 1
        token
      end

      def op?(value)
        peek.type == :op && peek.value == value
      end

      def word?(value)
        peek.type == :word && peek.value == value
      end

      def match_op(value)
        return false unless op?(value)

        advance
        true
      end

      def match_word(value)
        return false unless word?(value)

        advance
        true
      end

      def expect_op(value)
        raise ExpressionError, "expected #{value.inspect}" unless match_op(value)
      end

      def expect_word(value)
        raise ExpressionError, "expected #{value.inspect}" unless match_word(value)
      end

      def parse_conditional
        if match_word("if")
          cond = parse_or
          expect_word("then")
          yes = parse_conditional
          expect_word("else")
          no = parse_conditional
          lambda do |env|
            cond.call(env) ? yes.call(env) : no.call(env)
          end
        else
          cond = parse_or
          if match_op("?")
            yes = parse_conditional
            expect_op(":")
            no = parse_conditional
            lambda { |env| cond.call(env) ? yes.call(env) : no.call(env) }
          else
            cond
          end
        end
      end

      def parse_or
        left = parse_and
        while match_op("||") || match_word("or")
          right = parse_and
          prev = left
          left = ->(env) { truthy?(prev.call(env)) || truthy?(right.call(env)) }
        end
        left
      end

      def parse_and
        left = parse_comparison
        while match_op("&&") || match_word("and")
          right = parse_comparison
          prev = left
          left = ->(env) { truthy?(prev.call(env)) && truthy?(right.call(env)) }
        end
        left
      end

      def parse_comparison
        left = parse_additive
        return left unless peek.type == :op && %w[<= >= == != < >].include?(peek.value)

        operator = advance.value
        right = parse_additive
        prev = left
        lambda do |env|
          a = prev.call(env)
          b = right.call(env)
          compare(a, b, operator)
        end
      end

      def compare(a, b, operator)
        if %w[== !=].include?(operator)
          eq = a == b
          return operator == "==" ? eq : !eq
        end
        unless numeric?(a) && numeric?(b)
          raise ExpressionError, "ordered comparison requires numbers"
        end

        case operator
        when "<=" then a <= b
        when ">=" then a >= b
        when "<" then a < b
        when ">" then a > b
        else raise ExpressionError, "unknown comparison #{operator}"
        end
      end

      def parse_additive
        left = parse_multiplicative
        while peek.type == :op && %w[+ -].include?(peek.value)
          operator = advance.value
          right = parse_multiplicative
          prev = left
          left = lambda do |env|
            a = prev.call(env)
            b = right.call(env)
            raise ExpressionError, "arithmetic requires numbers" unless numeric?(a) && numeric?(b)

            operator == "+" ? a + b : a - b
          end
        end
        left
      end

      def parse_multiplicative
        left = parse_unary
        while peek.type == :op && %w[* /].include?(peek.value)
          operator = advance.value
          right = parse_unary
          prev = left
          left = lambda do |env|
            a = prev.call(env)
            b = right.call(env)
            raise ExpressionError, "arithmetic requires numbers" unless numeric?(a) && numeric?(b)
            raise ExpressionError, "division by zero" if operator == "/" && b.zero?

            if operator == "*"
              a * b
            else
              a / b
            end
          end
        end
        left
      end

      def parse_unary
        if match_op("!") || match_word("not")
          inner = parse_unary
          return ->(env) { !truthy?(inner.call(env)) }
        end
        if match_op("-")
          inner = parse_unary
          return lambda do |env|
            value = inner.call(env)
            raise ExpressionError, "unary minus requires a number" unless numeric?(value)

            -value
          end
        end
        match_op("+")
        parse_primary
      end

      def parse_primary
        token = peek
        case token.type
        when :int
          advance
          value = token.value
          ->(_env) { value }
        when :ident
          advance
          name = token.value
          lambda do |env|
            if env.is_a?(Numeric)
              env
            elsif env.is_a?(Hash)
              if env.key?(name)
                env[name]
              elsif env.key?(name.to_sym)
                env[name.to_sym]
              else
                raise ExpressionError, "undefined variable #{name}"
              end
            else
              raise ExpressionError, "undefined variable #{name}"
            end
          end
        when :word
          case token.value
          when "true"
            advance
            ->(_env) { true }
          when "false"
            advance
            ->(_env) { false }
          when "if"
            parse_conditional
          else
            raise ExpressionError, "unexpected keyword #{token.value.inspect}"
          end
        when :op
          if match_op("(")
            inner = parse_conditional
            expect_op(")")
            inner
          else
            raise ExpressionError, "unexpected token #{token.value.inspect}"
          end
        else
          raise ExpressionError, "unexpected end of expression"
        end
      end

      def truthy?(value)
        !(value == false || value.nil?)
      end

      def numeric?(value)
        value.is_a?(Integer) || value.is_a?(Float)
      end
    end

    module_function

    def build_evaluator(spec)
      case spec
      when Proc, Method
        ->(input) { spec.call(input) }
      when String
        fn = Expression.parse(spec)
        ->(input) { fn.call(env_for(input)) }
      when Hash
        callable = hget(spec, "eval", "evaluator", "fn", "proc", "handler", "lambda")
        return ->(input) { callable.call(input) } if callable.respond_to?(:call)

        expr = hget(spec, "expr", "expression", "formula", "rule", "predicate", "condition")
        if expr.is_a?(String)
          fn = Expression.parse(expr)
          return ->(input) { fn.call(env_for(input)) }
        end

        nested = hget(spec, "policy", "candidate")
        return build_evaluator(nested) if nested.is_a?(Hash) || nested.is_a?(String) || nested.respond_to?(:call)

        bounds_keys = %w[min max lower upper min_value max_value from to
                         min_inclusive max_inclusive exclusive_min exclusive_max]
        if hhas?(spec, *bounds_keys)
          min = hget(spec, "min", "lower", "min_value", "from")
          max = hget(spec, "max", "upper", "max_value", "to")
          min_inc = if hhas?(spec, "min_inclusive")
                      hget(spec, "min_inclusive") ? true : false
                    elsif hhas?(spec, "exclusive_min")
                      hget(spec, "exclusive_min") ? false : true
                    else
                      true
                    end
          max_inc = if hhas?(spec, "max_inclusive")
                      hget(spec, "max_inclusive") ? true : false
                    elsif hhas?(spec, "exclusive_max")
                      hget(spec, "exclusive_max") ? false : true
                    else
                      true
                    end
          return lambda do |input|
            x = extract_number(input)
            next false if x.nil?

            lo = min.nil? || (min_inc ? x >= min : x > min)
            hi = max.nil? || (max_inc ? x <= max : x < max)
            lo && hi
          end
        end

        if hhas?(spec, "constant", "return_value")
          value = hget(spec, "constant", "return_value")
          return ->(_input) { value }
        end

        id = hget(spec, "id", "candidate_id", "name")
        if id.is_a?(String) && (match = id.match(/(-?\d+)_(-?\d+)/))
          lo = match[1].to_i
          hi = match[2].to_i
          return ->(input) { x = extract_number(input); !x.nil? && x >= lo && x <= hi }
        end

        raise ExpressionError, "unsupported candidate/policy descriptor"
      else
        if spec.respond_to?(:call)
          ->(input) { spec.call(input) }
        else
          raise ExpressionError, "unsupported candidate/policy descriptor"
        end
      end
    end

    def extract_policy(bundle, query, side, *extra_keys)
      prdiff = hget(bundle, "pr_diff", "prdiff", "policies")
      candidates = [
        *extra_keys,
        "#{side}_policy", "#{side}_eval", "#{side}_expr", "#{side}_expression",
        "#{side}_eval_fn", "#{side}_fn"
      ]
      value = nil
      candidates.each do |key|
        if hhas?(bundle, key)
          value = hget(bundle, key)
          break unless value.nil?
        end
      end
      if value.nil? && prdiff.is_a?(Hash)
        value = hget(prdiff, side, "#{side}_policy", "#{side}_expr", "#{side}_eval_fn")
      end
      if value.nil? && prdiff.is_a?(Hash) && hhas?(prdiff, side)
        value = hget(prdiff, side)
      end
      if value.nil? && query.is_a?(Hash)
        qdiff = hget(query, "pr_diff", "policies")
        value = hget(query, "#{side}_policy", "#{side}_expr") if qdiff.nil?
        value = hget(qdiff, side, "#{side}_policy") if value.nil? && qdiff.is_a?(Hash)
      end
      value.nil? ? nil : build_evaluator(value)
    end

    def find_cycle(adjacency)
      color = {}
      stack = []
      visit = nil
      found = nil
      visit = lambda do |node|
        return found if found

        color[node] = 1
        stack << node
        adjacency[node].each do |nxt|
          if color[nxt] == 1
            idx = stack.index(nxt) || 0
            found = stack[idx..] + [nxt]
            return found
          elsif color[nxt].nil?
            visit.call(nxt)
            return found if found
          end
        end
        stack.pop
        color[node] = 2
        found
      end
      adjacency.keys.each do |node|
        next unless color[node].nil?

        visit.call(node)
        break if found
      end
      found
    end

    def answer_query(query = nil, bundle: nil, spec_bundle: nil, current_digests: nil, **extra)
      query = extra[:query] || extra["query"] if query.nil?
      if query.nil? && extra.any?
        query = extra.reject { |key, _| %w[query bundle spec_bundle current_digests].include?(key.to_s) }
      end
      engine = Engine.new(bundle || spec_bundle || extra[:bundle] || extra["bundle"])
      engine.answer(query, current_digests: current_digests)
    end

    def answer(bundle = nil, query = nil, current_digests: nil, **extra)
      bundle ||= extra[:bundle] || extra["bundle"]
      query = extra[:query] || extra["query"] if query.nil?
      Engine.new(bundle).answer(query, current_digests: current_digests)
    end

    def run(bundle, query, output_dir, current_digests: nil)
      Engine.new(bundle).run(query, output_dir, current_digests: current_digests)
    end

    def new(bundle)
      Engine.new(bundle)
    end

    def boundaries
      BOUNDARIES.dup
    end

    def verify_certificate(dir, filename, text)
      GenAudit.verify(dir, filename, text)
    end

    def verify(dir, filename, text)
      verify_certificate(dir, filename, text)
    end

    class Candidate
      attr_reader :id, :evaluator

      def initialize(id, evaluator)
        @id = id
        @evaluator = evaluator
      end
    end

    class Engine
      attr_reader :bundle, :source_sha256, :spec_sha256

      def initialize(bundle)
        raise ArgumentError, "bundle must be a JSON object" unless bundle.is_a?(Hash)

        @bundle = bundle
        artifacts = CapSpecQA.hget(bundle, "artifact_digests", "digests") || {}
        @source_sha256 = CapSpecQA.hget(bundle, "source_sha256") ||
                         CapSpecQA.hget(artifacts, "source_sha256")
        @spec_sha256 = CapSpecQA.hget(bundle, "spec_sha256") ||
                       CapSpecQA.hget(artifacts, "spec_sha256")
        if @source_sha256.nil? && CapSpecQA.hget(bundle, "source").is_a?(String)
          @source_sha256 = CapSpecQA.sha256(CapSpecQA.hget(bundle, "source"))
        end
        if @spec_sha256.nil? && CapSpecQA.hget(bundle, "spec").is_a?(String)
          @spec_sha256 = CapSpecQA.sha256(CapSpecQA.hget(bundle, "spec"))
        end
        if @spec_sha256.nil? && CapSpecQA.hget(bundle, "policy_spec").is_a?(String)
          @spec_sha256 = CapSpecQA.sha256(CapSpecQA.hget(bundle, "policy_spec"))
        end
        raise ArgumentError, "bundle missing source_sha256" if @source_sha256.nil?
        raise ArgumentError, "bundle missing spec_sha256" if @spec_sha256.nil?

        @source_sha256 = @source_sha256.to_s
        @spec_sha256 = @spec_sha256.to_s
      end

      def answer(query = nil, current_digests: nil, **extra)
        if query.nil? && !extra.empty?
          query = extra
        elsif query.is_a?(Hash) && !extra.empty?
          query = query.merge(extra)
        end
        raise ArgumentError, "query must be a JSON object" unless query.is_a?(Hash)

        normalized = normalize_query(query)
        actual_source, actual_spec = actual_digests(query, current_digests)
        fresh = (actual_source == @source_sha256 && actual_spec == @spec_sha256)

        kind = normalized[:kind]
        kind = :approval_amount if NUMBER_OF_KINDS.include?(kind) == false
        input = normalized[:input]
        target = normalized[:target]
        in_scope = normalized[:in_scope]
        reason = normalized[:reason]

        proof_proved = proof_proved?
        if %w[unknown_query_kind missing_query_kind].include?(reason)
          proof_proved = false
        end
        has_normative = has_normative_requirement?(kind)
        normative_approved = normative_approved?
        candidates_unambiguous = true
        candidates_disagree = false
        answer_value = false
        answer_payload = nil
        candidate_results = nil
        pr_diff = nil
        graph_report = nil

        unless fresh
          reason = "evidence_stale"
        end

        if fresh
          case kind
          when :out_of_scope_effect
            in_scope = false
            reason = reason || "unmodeled_side_effect"
            answer_payload = nil
          when :underspecified_query
            candidates = extract_candidates(target)
            if candidates.length >= 2
              values = evaluate_candidates(candidates, input)
              candidate_results = values
              candidates_disagree = values.map { |row| row["value"] }.uniq.length > 1
              candidates_unambiguous = !candidates_disagree
            else
              candidates_disagree = true
              candidates_unambiguous = false
            end
            reason = "candidates_disagree" if candidates_disagree
          when :pr_diff_boundary
            base_fn = CapSpecQA.extract_policy(@bundle, query, "base", "base_eval_fn")
            head_fn = CapSpecQA.extract_policy(@bundle, query, "head", "head_eval_fn")
            if base_fn.nil? || head_fn.nil?
              proof_proved = false
              reason = "missing_pr_diff_policy"
            else
              begin
                base_val = truthy?(base_fn.call(input_source(input)))
                head_val = truthy?(head_fn.call(input_source(input)))
                changed = base_val != head_val
                answer_value = changed
                answer_payload = { "base" => base_val, "head" => head_val, "changed" => changed }
                pr_diff = { "base" => base_val, "head" => head_val, "changed" => changed,
                            "input" => input_source(input) }
              rescue StandardError => e
                proof_proved = false
                reason = "policy_evaluation_error: #{e.message}"
              end
            end
          when :multi_hop_chain
            graph_report = evaluate_graph(query, input)
            if graph_report["status"] == "answerable"
              answer_value = graph_report["answer"] ? true : false
              answer_payload = answer_value
            else
              proof_proved = false
              reason = graph_report["reason"]
            end
          when :approval_amount
            candidates = extract_candidates(target)
            if candidates.empty?
              proof_proved = false
              reason = "policy_missing"
            else
              begin
                values = evaluate_candidates(candidates, input)
                candidate_results = values
                distinct = values.map { |row| row["value"] }.uniq
                candidates_disagree = distinct.length > 1
                if candidates_disagree
                  candidates_unambiguous = false
                  reason = "candidates_disagree"
                else
                  explicit = CapSpecQA.hget(@bundle, "candidates_unambiguous", "output_unique_proved")
                  candidates_unambiguous = if explicit == true || explicit == false
                                             explicit
                                           else
                                             candidates.length == 1 || !candidates_disagree
                                           end
                  raw = values.first["value"]
                  if raw == true || raw == false
                    answer_value = raw
                    answer_payload = raw
                  else
                    proof_proved = false
                    reason = "non_boolean_answer"
                  end
                end
              rescue StandardError => e
                proof_proved = false
                reason = "policy_evaluation_error: #{e.message}"
              end
            end
          end
        end

        if !fresh
          status = :evidence_stale
        elsif kind == :out_of_scope_effect
          status = :unsupported
        elsif kind == :underspecified_query || candidates_disagree
          status = :underspecified
        elsif !in_scope
          status = :unsupported
        elsif !candidates_unambiguous
          status = :underspecified
        elsif !proof_proved
          status = :unknown
        elsif has_normative && !normative_approved
          status = :unknown
          reason = reason || "unapproved_normative_decision"
        else
          status = :answerable
        end

        report_answer = status == :answerable ? answer_payload : nil
        query_model = {
          "kind" => kind.to_s,
          "in_scope" => in_scope,
          "stored_source_sha256" => @source_sha256,
          "stored_spec_sha256" => @spec_sha256,
          "actual_source_sha256" => actual_source,
          "actual_spec_sha256" => actual_spec,
          "proof_proved" => proof_proved,
          "candidates_unambiguous" => candidates_unambiguous,
          "candidates_disagree_on_input" => candidates_disagree,
          "has_normative_requirement" => has_normative,
          "normative_approved" => normative_approved,
          "answer_value" => answer_value
        }

        report = {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "status" => status.to_s,
          "answerable" => status == :answerable,
          "answer" => report_answer,
          "reason" => reason,
          "query_kind" => KIND_NAMES[kind],
          "kind_name" => kind.to_s,
          "observed_target" => target,
          "input" => input_source(input),
          "evidence_fresh" => fresh,
          "stored_digests" => {
            "source_sha256" => @source_sha256,
            "spec_sha256" => @spec_sha256
          },
          "actual_digests" => {
            "source_sha256" => actual_source,
            "spec_sha256" => actual_spec
          },
          "proof_proved" => proof_proved,
          "candidates_unambiguous" => candidates_unambiguous,
          "normative_approved" => normative_approved,
          "candidate_results" => candidate_results,
          "pr_diff" => pr_diff,
          "contract_graph" => graph_report,
          "query_model" => query_model
        }
        CapSpecQA.with_boundaries(report)
      end
      alias answer_query answer

      def run(query = nil, output_dir = nil, current_digests: nil, **extra)
        if query.nil? && !extra.empty?
          query = extra
        elsif query.is_a?(Hash) && !extra.empty?
          query = query.merge(extra)
        end
        answer_with_certificate(query, output_dir, current_digests: current_digests)
      end

      def answer_with_certificate(query = nil, output_dir = nil, current_digests: nil, **extra)
        if query.nil? && !extra.empty?
          query = extra
        elsif query.is_a?(Hash) && !extra.empty?
          query = query.merge(extra)
        end
        result = answer(query, current_digests: current_digests)
        FileUtils.mkdir_p(output_dir)
        text = certificate_lean(result)
        proof = CapSpecQA.verify_certificate(output_dir, "cap_spec_qa_certificate.lean", text)
        CapSpecQA.with_boundaries(result.merge("certificate" => proof))
      end

      def certificate_lean(report)
        model = report.fetch("query_model")
        source_stored = CapSpecQA.lean_escape(model["stored_source_sha256"])
        spec_stored = CapSpecQA.lean_escape(model["stored_spec_sha256"])
        source_actual = CapSpecQA.lean_escape(model["actual_source_sha256"])
        spec_actual = CapSpecQA.lean_escape(model["actual_spec_sha256"])
        kind = CapSpecQA.lean_kind(model["kind"])
        verdict = CapSpecQA.lean_verdict(report["status"], model["answer_value"])
        b = CapSpecQA.method(:lean_bool)
        lines = [
          CapSpecQA.base_lean.rstrip,
          "",
          "open CapSpecQA",
          "",
          "def certStored : Digest := " \
            "{ sourceSha256 := \"#{source_stored}\", specSha256 := \"#{spec_stored}\" }",
          "def certActual : Digest := " \
            "{ sourceSha256 := \"#{source_actual}\", specSha256 := \"#{spec_actual}\" }",
          "def certQuery : Query :=",
          "  { kind := #{kind},",
          "    inScope := #{b.call(model['in_scope'])},",
          "    storedDigest := certStored,",
          "    proofProved := #{b.call(model['proof_proved'])},",
          "    candidatesUnambiguous := #{b.call(model['candidates_unambiguous'])},",
          "    candidatesDisagreeOnInput := #{b.call(model['candidates_disagree_on_input'])},",
          "    hasNormativeRequirement := #{b.call(model['has_normative_requirement'])},",
          "    normativeApproved := #{b.call(model['normative_approved'])},",
          "    answerValue := #{b.call(model['answer_value'])} }",
          "",
          "theorem capSpecQaCertificate :",
          "    answerQA certQuery certActual = #{verdict} := by decide"
        ]
        pr_diff = report["pr_diff"]
        if report["status"] == "answerable" && pr_diff.is_a?(Hash) && pr_diff["input"].is_a?(Integer)
          lines << ""
          lines << "theorem capSpecQaPrDiffCertificate :"
          lines << "    basePolicy (#{pr_diff['input']}) = #{b.call(pr_diff['base'])} /\\"
          lines << "    headPolicy (#{pr_diff['input']}) = #{b.call(pr_diff['head'])} := by decide"
        end
        lines.join("\n") + "\n"
      end

      alias lean certificate_lean

      private

      NUMBER_OF_KINDS = %i[
        approval_amount out_of_scope_effect pr_diff_boundary multi_hop_chain underspecified_query
      ].freeze

      def input_source(input)
        input
      end

      def truthy?(value)
        !(value == false || value.nil?)
      end

      def actual_digests(query, override)
        current = override || CapSpecQA.hget(query, "current_digests", "actual_digests") ||
                  CapSpecQA.hget(@bundle, "current_digests", "actual_digests") || {}
        current = {} unless current.is_a?(Hash)
        stored_current = CapSpecQA.hget(@bundle, "current_digests", "actual_digests")
        stored_current = {} unless stored_current.is_a?(Hash)
        source = CapSpecQA.hget(current, "source_sha256") ||
                 CapSpecQA.hget(stored_current, "source_sha256") ||
                 CapSpecQA.hget(query, "current_source_sha256", "actual_source_sha256") ||
                 CapSpecQA.hget(query, "source_sha256") ||
                 @source_sha256
        spec = CapSpecQA.hget(current, "spec_sha256") ||
               CapSpecQA.hget(stored_current, "spec_sha256") ||
               CapSpecQA.hget(query, "current_spec_sha256", "actual_spec_sha256") ||
               CapSpecQA.hget(query, "spec_sha256") ||
               @spec_sha256
        [source.to_s, spec.to_s]
      end

      def normalize_query(query)
        explicit = CapSpecQA.hget(query, "kind", "query_kind")
        question_kind = CapSpecQA.hget(query, "question_kind", "questionKind")
        target = CapSpecQA.hget(query, "observed_target", "target", "effect", "side_effect")
        input = CapSpecQA.hget(query, "input")
        input = CapSpecQA.hget(query, "amount", "value") if input.nil?

        kind = canonical_kind(explicit)
        if kind.nil?
          qk = normalize_key(question_kind)
          target_s = normalize_key(target)
          out_of_scope_targets = Array(CapSpecQA.hget(@bundle, "out_of_scope", "out_of_scope_targets"))
                                .map { |v| normalize_key(v) }
          if qk == "prdiff" || target_s.include?("prdiff")
            kind = :pr_diff_boundary
          elsif target_s.match?(/notification|email|webhook|sideeffect|outofscope|external/) ||
                out_of_scope_targets.include?(target_s)
            kind = :out_of_scope_effect
          elsif qk == "businessnorm" || target_s.include?("discount") ||
                target_s.include?("underspecified")
            kind = :underspecified_query
          elsif target_s.include?("multihop") || qk.include?("multihop")
            kind = :multi_hop_chain
          elsif qk == "currentimplementation" || target_s.include?("approval")
            kind = :approval_amount
          elsif explicit || question_kind || target
            kind = :approval_amount
            reason = "unknown_query_kind"
          else
            kind = :approval_amount
            reason = "unknown_query_kind"
          end
        end

        if explicit.nil? && kind == :approval_amount && question_kind.nil? && target.nil?
          # Preserve zero-hallucination refusal when no typed query information exists.
          kind = :approval_amount
          reason = "missing_query_kind"
        end

        covered = CapSpecQA.hget(@bundle, "covered_observed_targets", "covered_targets")
        out_of_scope = Array(CapSpecQA.hget(@bundle, "out_of_scope", "out_of_scope_targets"))
        target_name = target
        if target_name.nil?
          target_name = case kind
                        when :approval_amount then "approval_decision"
                        when :out_of_scope_effect then "unmodeled_side_effect"
                        else nil
                        end
        end
        in_scope = true
        if kind == :out_of_scope_effect
          in_scope = false
        elsif target_name && out_of_scope.any? { |t| t.to_s == target_name.to_s }
          in_scope = false
        elsif covered.is_a?(Array) && !covered.empty? && target_name
          in_scope = covered.map(&:to_s).include?(target_name.to_s)
        end

        {
          kind: kind,
          input: input,
          target: target_name,
          in_scope: in_scope,
          reason: reason
        }
      end

      def normalize_key(value)
        value.to_s.downcase.gsub(/[^a-z0-9]/, "")
      end

      def canonical_kind(value)
        normalized = normalize_key(value)
        return nil if normalized.empty?
        return :out_of_scope_effect if normalized.match?(/notification|email|webhook|sideeffect|outofscope|external|unmodeled/)

        case normalized
        when "approvalamount", "approval", "approvaldecision", "businessrule", "amount", "amountapproval"
          :approval_amount
        when "outofscopeeffect", "outofscope", "sideeffect", "unagent", "unmodeledsideeffect",
             "notification", "notificationsent"
          :out_of_scope_effect
        when "prdiffboundary", "prdiff", "changeimpact", "diffboundary"
          :pr_diff_boundary
        when "multihopchain", "multihop", "contractgraph", "contractchain"
          :multi_hop_chain
        when "underspecifiedquery", "underspecified", "businessnorm", "ambiguous"
          :underspecified_query
        else
          nil
        end
      end

      def proof_proved?
        raw = CapSpecQA.hget(@bundle, "proof_proved")
        return raw if raw == true || raw == false

        proof_status = CapSpecQA.hget(@bundle, "proof_status")
        proof = CapSpecQA.hget(@bundle, "proof")
        proof_status ||= CapSpecQA.hget(proof, "status") if proof.is_a?(Hash)
        if proof_status
          return true if proof_status == true
          return %w[proved proved_in_kernel verified ok success true].include?(proof_status.to_s.downcase)
        end
        if CapSpecQA.hhas?(@bundle, "impl_correspondence_verified") &&
           CapSpecQA.hget(@bundle, "impl_correspondence_verified") != true
          return false
        end
        if CapSpecQA.hhas?(@bundle, "output_unique_proved") &&
           CapSpecQA.hget(@bundle, "output_unique_proved") != true
          return false
        end

        true
      end

      def normative_approved?
        raw = CapSpecQA.hget(@bundle, "normative_approved")
        return raw if raw == true || raw == false

        approval = CapSpecQA.hget(@bundle, "normative_approval", "approval")
        if approval.is_a?(Hash)
          status = CapSpecQA.hget(approval, "status", "decision")
          return %w[approved true].include?(status.to_s.downcase) if status
          verified = CapSpecQA.hget(approval, "verified", "valid")
          return verified ? true : false unless verified.nil?
        end
        true
      end

      def has_normative_requirement?(kind)
        raw = CapSpecQA.hget(@bundle, "has_normative_requirement", "requires_normative_approval")
        return raw if raw == true || raw == false

        return false if kind == :pr_diff_boundary
        true
      end

      def extract_candidates(target)
        pool = CapSpecQA.hget(@bundle, "candidates")
        by_target = CapSpecQA.hget(@bundle, "candidates_by_target")
        if by_target.is_a?(Hash) && target
          specific = CapSpecQA.hget(by_target, target.to_s, target)
          pool = specific unless specific.nil?
        end
        if pool.nil? || (pool.respond_to?(:empty?) && pool.empty?)
          policy = CapSpecQA.hget(@bundle, "policy", "approval_policy")
          pool = policy unless policy.nil?
        end
        return [] if pool.nil?

        list = if pool.is_a?(Array)
                 pool
               else
                 [pool]
               end
        list.each_with_index.map do |spec, index|
          id = if spec.is_a?(Hash)
                 CapSpecQA.hget(spec, "id", "candidate_id", "name") || "candidate_#{index + 1}"
               else
                 "candidate_#{index + 1}"
               end
          evaluator = CapSpecQA.build_evaluator(spec)
          Candidate.new(id.to_s, evaluator)
        end
      end

      def evaluate_candidates(candidates, input)
        candidates.map do |candidate|
          value = candidate.evaluator.call(input_source(input))
          { "id" => candidate.id, "value" => value }
        end
      end

      def evaluate_graph(query, input)
        raw = CapSpecQA.hget(@bundle, "contract_graph", "contract_nodes", "nodes", "graph") ||
              CapSpecQA.hget(query, "contract_graph", "nodes", "graph")
        return { "status" => "unknown", "reason" => "contract_graph_missing" } if raw.nil?

        explicit_edges = []
        if raw.is_a?(Hash)
          nodes_raw = CapSpecQA.hget(raw, "nodes")
          explicit_edges = Array(CapSpecQA.hget(raw, "edges")) if CapSpecQA.hget(raw, "edges")
          if nodes_raw.nil?
            nodes_raw = raw
          end
        else
          nodes_raw = raw
        end
        bundle_edges = CapSpecQA.hget(@bundle, "edges") || CapSpecQA.hget(query, "edges")
        explicit_edges = Array(bundle_edges) unless bundle_edges.nil?

        nodes = {}
        order = []
        if nodes_raw.is_a?(Hash)
          nodes_raw.each do |id, node|
            node = {} unless node.is_a?(Hash)
            nodes[id.to_s] = node
            order << id.to_s
          end
        elsif nodes_raw.is_a?(Array)
          nodes_raw.each_with_index do |node, index|
            unless node.is_a?(Hash)
              return { "status" => "unknown", "reason" => "invalid_contract_node" }
            end
            id = CapSpecQA.hget(node, "id", "name", "node_id") || "node#{index + 1}"
            nodes[id.to_s] = node
            order << id.to_s
          end
        else
          return { "status" => "unknown", "reason" => "invalid_contract_graph" }
        end
        return { "status" => "unknown", "reason" => "contract_graph_empty" } if nodes.empty?

        adjacency = Hash.new { |hash, key| hash[key] = [] }
        chain_next = Hash.new { |hash, key| hash[key] = [] }
        nodes.keys.each { |id| adjacency[id] = [] }
        nodes.each do |id, node|
          %w[next next_node then to child children].each do |key|
            value = CapSpecQA.hget(node, key)
            next if value.nil?

            Array(value).each do |target|
              target_s = target.to_s
              adjacency[id] << target_s unless adjacency[id].include?(target_s)
              chain_next[id] << target_s unless chain_next[id].include?(target_s)
            end
          end
          %w[depends_on inputs dependencies].each do |key|
            value = CapSpecQA.hget(node, key)
            next if value.nil?

            Array(value).each do |dep|
              dep_s = dep.to_s
              adjacency[id] << dep_s unless adjacency[id].include?(dep_s)
              chain_next[dep_s] << id unless chain_next[dep_s].include?(id)
            end
          end
        end
        explicit_edges.each do |edge|
          if edge.is_a?(Array) && edge.length >= 2
            from_s = edge[0].to_s
            to_s = edge[1].to_s
          elsif edge.is_a?(Hash)
            from_s = (CapSpecQA.hget(edge, "from", "source", "src") || "").to_s
            to_s = (CapSpecQA.hget(edge, "to", "target", "dst") || "").to_s
          else
            next
          end
          next if from_s.empty? || to_s.empty?

          adjacency[from_s] = [] unless adjacency.key?(from_s)
          adjacency[to_s] = [] unless adjacency.key?(to_s)
          adjacency[from_s] << to_s unless adjacency[from_s].include?(to_s)
          chain_next[from_s] << to_s unless chain_next[from_s].include?(to_s)
        end
        if explicit_edges.empty? && chain_next.values.all?(&:empty?) && order.length > 1
          order.each_cons(2) do |from_s, to_s|
            adjacency[from_s] << to_s unless adjacency[from_s].include?(to_s)
            chain_next[from_s] << to_s unless chain_next[from_s].include?(to_s)
          end
        end

        cycle = CapSpecQA.find_cycle(adjacency)
        if cycle
          return { "status" => "unknown", "reason" => "cycle_detected", "cycle" => cycle }
        end

        start = CapSpecQA.hget(query, "start", "start_node", "node_id", "entry") || order.first
        start = start.to_s
        unless nodes.key?(start)
          return { "status" => "unknown", "reason" => "start_node_missing" }
        end

        current = start
        current_input = input_source(input)
        visited = []
        path = []
        last_value = nil
        while current
          if visited.include?(current)
            return { "status" => "unknown", "reason" => "cycle_detected",
                     "cycle" => visited + [current] }
          end
          node = nodes[current]
          unless node
            return { "status" => "unknown", "reason" => "missing_node: #{current}",
                     "path" => path }
          end
          if node_has_proof_failure?(node)
            return { "status" => "unknown", "reason" => "node_unproved: #{current}",
                     "path" => path }
          end
          if CapSpecQA.hget(node, "acyclic") == false
            return { "status" => "unknown", "reason" => "cycle_detected",
                     "path" => path, "node" => current }
          end
          begin
            evaluator = CapSpecQA.build_evaluator(node)
            last_value = evaluator.call(current_input)
          rescue StandardError => e
            return { "status" => "unknown", "reason" => "node_evaluation_error: #{e.message}",
                     "path" => path, "node" => current }
          end
          visited << current
          path << current
          nxt = chain_next[current].first
          if nxt.nil?
            current = nil
          else
            current_input = last_value
            current = nxt
          end
        end
        unless last_value == true || last_value == false
          return { "status" => "unknown", "reason" => "non_boolean_answer",
                   "path" => path, "value" => last_value }
        end

        {
          "status" => "answerable",
          "answer" => last_value,
          "path" => path,
          "acyclic" => true,
          "digest_verified" => true
        }
      end

      def node_has_proof_failure?(node)
        proved = CapSpecQA.hget(node, "proved", "verified")
        return true if proved == false

        proof_status = CapSpecQA.hget(node, "proof_status")
        if proof_status
          return false if proof_status == true
          return !%w[proved proved_in_kernel verified ok success true].include?(proof_status.to_s.downcase)
        end
        false
      end
    end
  end
end
