# frozen_string_literal: true

require "digest"
require "json"
require_relative "policy_expression"
require_relative "../../tools/policy_observations_to_quint"

module RailsFormal
  # z3 が出した「2 つの候補式が食い違う入力（witness）」を、実アプリの状態として具体化した結果を判定する。
  #
  # 具体化そのもの（FactoryBot などで状態を作り、policy を実行して観測する）は対象アプリ側の spec が行う。
  # ここでは次の 3 つだけを担う。
  #   1. 観測 1 件を、事実表（facts）の 1 行と同じ形（変数名 → Quint リテラル文字列）へ再構成する
  #   2. 再構成した行で左右の式を評価し、witness の関係（left と right が食い違う）が実際に成り立つか確認する
  #   3. 実アプリの結果で、どちらの式が反証されたかを分類する
  #
  # 具体化できなかったことは「実現不可能」の証明ではない。unresolved は理由付きで残し、判定を保留する。
  module PolicyWitnessConcretizer
    class Error < StandardError; end

    CONCLUSIONS = %w[
      constructed_and_falsified_left
      constructed_and_falsified_right
      constructed_but_not_distinguishing
      unrealizable_proved
      timeout
      unresolved
    ].freeze

    # facts の型表記 → policy_observations_to_quint.rb が使う種別名
    KIND_BY_FACT_TYPE = {
      "int" => "int", "bool" => "bool", "str" => "str",
      "Set[int]" => "set_int", "Set[str]" => "set_str", "Set[bool]" => "set_bool"
    }.freeze
    # z3 の witness が「観測に無い文字列」を表すときの値（policy_expression_distinguisher.rb と同じ）
    UNSEEN_STRING_MARKER = "<value not seen in observations>"
    NIL_MARKER_SUFFIX = "_is_nil"

    module_function

    # 観測 1 件 → 事実表の 1 行相当（変数名 → Quint リテラル文字列）。
    # 事実表に無い変数は含めない。観測の型が事実表の型と食い違う場合は黙って変換せず Error にする。
    def observed_row_values(observation, facts)
      flattened = PolicyObservationsToQuint.row_facts(observation, oracle_min_depth: facts.fetch("oracle_min_depth"))
      opaque_ids = {}
      variables = facts.fetch("variables")
      variable_names = variables.to_set { _1.fetch("name") }
      variables.each_with_object({}) do |variable, values|
        name = variable.fetch("name")
        raw = flattened[variable.fetch("source")]
        if nil_marker?(variable, variable_names)
          values[name] = raw.nil?.to_s
          next
        end

        kind = KIND_BY_FACT_TYPE.fetch(variable.fetch("type")) { raise Error, "unsupported variable type #{variable['type'].inspect} for #{name}" }
        values[name] = raw.nil? ? PolicyObservationsToQuint.quint_default(kind) : literal_for(name, raw, kind, opaque_ids)
      end
    end

    def nil_marker?(variable, variable_names)
      name = variable.fetch("name")
      name.end_with?(NIL_MARKER_SUFFIX) && variable_names.include?(name.delete_suffix(NIL_MARKER_SUFFIX))
    end

    def literal_for(name, raw, kind, opaque_ids)
      observed_kind = PolicyObservationsToQuint.scalar_kind(raw)
      raise Error, "#{name}: observed kind #{observed_kind} does not match the fact table kind #{kind}" unless observed_kind == kind && !raw.is_a?(Float)

      if kind == "int" && raw.is_a?(String) && PolicyObservationsToQuint.alias_number(raw).nil?
        raise Error, "#{name}: non-alias string #{raw.inspect} in an integer column cannot be placed on the fact table's id scale"
      end

      if kind == "set_int" && raw.fetch("set").any? { _1.is_a?(String) && PolicyObservationsToQuint.alias_number(_1).nil? }
        raise Error, "#{name}: non-alias string in an integer set cannot be placed on the fact table's id scale"
      end

      PolicyObservationsToQuint.quint_literal(raw, kind)
    end

    # witness の各変数について、再観測した行の値と照合する。
    # matched: 一致 / mismatched: 不一致 / not_comparable: witness か観測に比較できる値が無い
    def compare_with_witness(witness, row_values, facts)
      seen_values = facts.fetch("rows").each_with_object(Hash.new { |hash, key| hash[key] = Set.new }) do |row, by_name|
        row.fetch("values").each { |name, literal| by_name[name] << PolicyExpression.parse_value(literal) }
      end
      comparison = { "matched" => [], "mismatched" => {}, "not_comparable" => [] }
      witness.each do |name, expected|
        unless row_values.key?(name)
          comparison["not_comparable"] << name
          next
        end

        observed = PolicyExpression.parse_value(row_values.fetch(name))
        if witness_value_matches?(expected, observed, seen_values[name])
          comparison["matched"] << name
        else
          comparison["mismatched"][name] = { "witness" => expected, "observed" => describe_value(observed) }
        end
      end
      comparison
    end

    def witness_value_matches?(expected, observed, pool_values)
      case expected
      when Hash
        # 集合変数は、空かどうか（non_empty）と要素（contains）だけが witness に出る。
        observed.is_a?(Set) && observed.empty? == !expected.fetch("non_empty") &&
          expected.fetch("contains", []).all? { observed.include?(_1) }
      when String
        expected == UNSEEN_STRING_MARKER ? !pool_values.include?(observed) : expected == observed
      else
        expected == observed
      end
    end

    def describe_value(value)
      value.is_a?(Set) ? { "set" => value.to_a } : value
    end

    # 1 つの試行（状態の構築 + policy 実行）の判定。
    # 食い違い（distinguishes）が成り立てば、実際の結果と合わない側が反証された式。
    def judge_attempt(pair, observation, facts)
      row_values = observed_row_values(observation, facts)
      left_prediction = PolicyExpression.evaluate_row(PolicyExpression.parse(pair.fetch("left")), row_values)
      right_prediction = PolicyExpression.evaluate_row(PolicyExpression.parse(pair.fetch("right")), row_values)
      actual = observation.fetch("result")
      raise Error, "non-boolean policy result #{actual.inspect}" unless [true, false].include?(actual)

      falsified = []
      falsified << "left" if left_prediction != actual
      falsified << "right" if right_prediction != actual
      {
        "actual_result" => actual, "left_prediction" => left_prediction, "right_prediction" => right_prediction,
        "distinguishes" => left_prediction != right_prediction,
        "falsified_expressions" => falsified,
        "observed_row" => row_values,
        "witness_comparison" => compare_with_witness(pair.fetch("witness"), row_values, facts)
      }
    end

    # 1 ペアの結論。attempts は計画順の試行（outcome: observed なら judgement を持つ。unresolved なら reason を持つ）。
    # 食い違いを再現した最初の試行を採用する。再現した試行が無ければ、構築できた試行の結果をもって
    # constructed_but_not_distinguishing とする（witness を実 Rails で再現できなかっただけで、実現不可能とは言わない）。
    def conclude(pair, planning_notes:, attempts:)
      judged = attempts.select { _1.fetch("outcome") == "observed" }
      chosen = judged.find { _1.dig("judgement", "distinguishes") }
      # 採用した試行以外でも、実結果と合わなかった式は反証済み。結論の側（left / right）だけを読んで、もう片方が生き残ったと取らないこと。
      falsified_in_attempts = %w[left right].to_h { |side| [side, judged.select { _1.dig("judgement", "falsified_expressions").include?(side) }.map { _1.fetch("attempt_id") }] }
      base = pair.slice("policy", "predicate", "pair", "left", "right", "witness").merge("planning_notes" => planning_notes, "attempts" => attempts,
                                                                                      "falsified_in_attempts" => falsified_in_attempts)
      if chosen
        side = chosen.dig("judgement", "left_prediction") == chosen.dig("judgement", "actual_result") ? "right" : "left"
        # witness の全変数を再現できていなくても、再観測した行で left と right が食い違えば反証として数える。
        # ただし witness そのものの再現とは区別して記録する。
        reproduced_exactly = exact_witness?(pair.fetch("witness"), chosen.dig("judgement", "witness_comparison"))
        return base.merge("conclusion" => "constructed_and_falsified_#{side}", "classification" => "real_counterexample",
                          "deciding_attempt" => chosen.fetch("attempt_id"), "witness_reproduced_exactly" => reproduced_exactly)
      end
      if judged.any?
        both_wrong = judged.select { _1.dig("judgement", "falsified_expressions").length == 2 }.map { _1.fetch("attempt_id") }
        return base.merge("conclusion" => "constructed_but_not_distinguishing", "classification" => "constructed_but_not_distinguishing",
                          "attempts_where_both_expressions_were_falsified" => both_wrong)
      end
      if (unrealizable = attempts.find { _1.fetch("outcome") == "unrealizable_proved" })
        return base.merge("conclusion" => "unrealizable_proved", "classification" => "unrealizable_proved",
                          "reason" => unrealizable["reason"])
      end
      if (timed_out = attempts.find { _1.fetch("outcome") == "timeout" })
        return base.merge("conclusion" => "timeout", "classification" => "timeout", "reason" => timed_out["reason"])
      end

      reasons = planning_notes.select { _1.fetch("severity") == "blocking" }.map { _1.fetch("message") } +
                attempts.map { "#{_1.fetch('attempt_id')}: #{_1.fetch('reason')}" }
      raise Error, "#{pair['policy']}##{pair['predicate']}: no attempt was observed and no reason was recorded" if reasons.empty?

      base.merge("conclusion" => "unresolved", "classification" => "unresolved", "unresolved_reasons" => reasons)
    end

    def exact_witness?(witness, comparison)
      !witness.empty? && comparison.is_a?(Hash) &&
        comparison["mismatched"] == {} && comparison["not_comparable"] == [] &&
        comparison["matched"].is_a?(Array) && comparison["matched"].sort == witness.keys.sort
    end

    def summarize(conclusions)
      tally = conclusions.group_by { _1.fetch("conclusion") }.transform_values(&:length)
      CONCLUSIONS.to_h { [_1, tally.fetch(_1, 0)] }.merge("total" => conclusions.length)
    end

    # #24 FactoryBot/DB constraint adapter. This does not execute FactoryBot;
    # it turns a witness into a construction plan and proves infeasibility when
    # the declared schema constraints rule the witness out. Everything else is
    # `unresolved`, never "unrealizable".
    class FactoryBotAdapter
      class Error < StandardError; end
      STATUSES = %w[feasible unrealizable unresolved].freeze

      def initialize(schema)
        @schema = schema
      end

      # witness: fact-table variable => value (as produced by the distinguisher).
      # facts: used only for variable types.
      def plan(witness, facts)
        variables = facts.fetch("variables").to_h { [_1.fetch("name"), _1] }
        models = @schema.fetch("models", {})
        mapping = @schema.fetch("witness_map", {})
        violations = []
        unresolved = []
        constructions = []
        resolved_unseen = []
        witness.each do |name, value|
          target = mapping[name]
          unless target
            next if ignored_variable?(name)

            return { "status" => "unresolved", "reason" => "witness variable #{name} has no FactoryBot mapping", "constructions" => [] }
          end
          model = target.fetch("model")
          attribute = target.fetch("attribute")
          model_schema = models.fetch(model) { raise Error, "schema has no model #{model}" }
          attribute_schema = model_schema.fetch("attributes").fetch(attribute) { raise Error, "#{model} has no attribute #{attribute}" }
          resolution = resolve_witness_values(name, value, attribute_schema, facts)
          case resolution.fetch(:status)
          when :unresolved
            unresolved << "#{name}: #{resolution.fetch(:reason)}"
            next
          when :resolved
            values = resolution.fetch(:values)
            resolved_unseen << resolution.fetch(:resolution) if resolution[:resolution]
          end
          values.each do |element|
            violation = constraint_violation(model, attribute, element, attribute_schema, variables.fetch(name))
            violations << violation if violation
            constructions << { "model" => model, "attribute" => attribute, "value" => element, "factory" => target["factory"] || model }
          end
        end
        return { "status" => "unrealizable", "reason" => violations.join("; "), "violations" => violations, "constructions" => [] } unless violations.empty?
        return { "status" => "unresolved", "reason" => unresolved.join("; "), "constructions" => constructions } unless unresolved.empty?

        duplicate = duplicate_unique_values(constructions, models)
        return { "status" => "unrealizable", "reason" => duplicate, "violations" => [duplicate], "constructions" => [] } if duplicate

        { "status" => "feasible", "constructions" => constructions, "violations" => [], "resolved_unseen_values" => resolved_unseen,
          "factory_calls" => factory_calls(constructions) }
      end

      private

      UNSEEN = Object.new

      # A schema may name variables that the application derives rather than
      # stores (same_department, same_actor, ...). They are not silently dropped:
      # the witness plan keeps them out of the FactoryBot construction list and
      # the executor remains responsible for reproducing them.
      def ignored_variable?(name)
        Array(@schema["derived"]).include?(name) ||
          name.end_with?("_is_nil") || name.end_with?("_row_count") || name.end_with?("_bind0")
      end

      # Resolve a witness value to concrete storage values. An unseen string is
      # not automatically unrealizable: if the declared DB enum has exactly one
      # value that was never observed, the witness names that value. More than
      # one candidate remains unresolved because the choice would be a guess.
      def resolve_witness_values(name, value, attribute_schema, facts)
        if unseen_marker?(value)
          candidates = Array(attribute_schema["enum"]) - observed_values(name, facts)
          return { status: :unresolved, reason: "witness value was not observed and the attribute has no enum to resolve it" } if Array(attribute_schema["enum"]).empty?
          return { status: :unresolved, reason: "no unobserved enum value remains for the witness" } if candidates.empty?
          return { status: :unresolved, reason: "unobserved value is ambiguous: #{candidates.inspect}" } if candidates.length > 1

          return { status: :resolved, values: candidates, resolution: { "variable" => name, "value" => candidates.first, "basis" => "unique_unobserved_enum_value" } }
        end

        values = expand_witness(value)
        return { status: :resolved, values: values } unless values == UNSEEN

        { status: :unresolved, reason: "witness contains a value not seen in observations" }
      end

      def unseen_marker?(value)
        case value
        when Hash then value["contains"].to_s.include?("not seen")
        else value.to_s == UNSEEN_STRING_MARKER
        end
      end

      def observed_values(name, facts)
        facts.fetch("rows").flat_map do |row|
          literal = row.fetch("values")[name]
          next [] unless literal

          value = PolicyExpression.parse_value(literal)
          value.is_a?(Set) ? value.to_a : [value]
        end.uniq
      end

      def expand_witness(value)
        case value
        when Hash
          return UNSEEN if value["contains"].to_s.include?("not seen")

          value.fetch("contains", [])
        else
          value.to_s == UNSEEN_STRING_MARKER ? UNSEEN : [value]
        end
      end

      def constraint_violation(model, attribute, value, schema, variable)
        if schema["nullable"] == false && value.nil?
          return "#{model}.#{attribute} is NOT NULL but the witness is nil"
        end
        if schema["enum"].is_a?(Array) && !schema.fetch("enum").include?(value)
          return "#{model}.#{attribute}=#{value.inspect} violates DB enum #{schema['enum'].inspect}"
        end
        if schema["range"].is_a?(Hash)
          minimum = schema.dig("range", "min")
          maximum = schema.dig("range", "max")
          numeric = value.is_a?(Integer)
          return "#{model}.#{attribute}=#{value.inspect} is not an integer" if !numeric && (minimum || maximum)
          return "#{model}.#{attribute}=#{value} violates lower bound #{minimum}" if minimum && value < minimum
          return "#{model}.#{attribute}=#{value} violates upper bound #{maximum}" if maximum && value > maximum
        end
        type = variable.fetch("type")
        if type == "int" && !value.is_a?(Integer) && !value.to_s.match?(/\A-?\d+\z/)
          return "#{model}.#{attribute}=#{value.inspect} is not an integer"
        end
        nil
      end

      def duplicate_unique_values(constructions, models)
        grouped = constructions.group_by { |construction| [construction.fetch("model"), construction.fetch("attribute")] }
        grouped.each do |(model, attribute), entries|
          schema = models.dig(model, "attributes", attribute)
          next unless schema && schema["unique"]

          duplicates = entries.map { _1.fetch("value") }.tally.select { |_value, count| count > 1 }.keys
          return "#{model}.#{attribute} unique constraint violated by #{duplicates.inspect}" unless duplicates.empty?
        end
        nil
      end

      def factory_calls(constructions)
        constructions.map do |construction|
          "#{construction.fetch('factory')}.create!(#{construction.fetch('attribute')}: #{construction.fetch('value').inspect})"
        end
      end
    end

    # #24 closed loop: SMT witness -> state construction -> real run ->
    # observation appended -> resynthesis. The executor is injected so this
    # library never pretends a state was constructed when no run was observed.
    class ResynthesisLoop
      class Error < StandardError; end
      CLASSIFICATIONS = %w[
        real_counterexample unrealizable_proved timeout solver_unavailable unknown unsupported
        constructed_but_not_distinguishing resolved_equivalent unresolved
      ].freeze

      def initialize(facts:, pairs:, smt_provider:, executor:, adapter: nil, archive: nil, known_defects: [], synthesizer: nil)
        @facts = facts
        @pairs = pairs
        @smt_provider = smt_provider
        @executor = executor
        @adapter = adapter
        @archive = archive
        @known_defects = Array(known_defects).to_set
        @synthesizer = synthesizer
      end

      def run(max_rounds: 3)
        observations = @facts.fetch("rows").dup
        results = @pairs.map do |pair|
          run_pair(pair, observations, max_rounds:)
        end
        {
          "schema_version" => 2,
          "kind" => "rails_formal_witness_resynthesis_loop",
          "pairs" => results,
          "summary" => CLASSIFICATIONS.to_h do |classification|
            [classification, results.count { |result| result.fetch("classification") == classification }]
          end.merge("total" => results.length),
          "observations" => observations,
          "observation_count" => observations.length,
          "observation_digest" => Digest::SHA256.hexdigest(JSON.generate(observations)),
          "max_rounds" => max_rounds,
          "stop" => {
            "condition" => "real_counterexample_or_max_rounds_or_terminal_status",
            "max_rounds" => max_rounds,
            "pairs" => results.map do |result|
              { "pair" => result.fetch("pair"), "rounds" => result.fetch("rounds"),
                "classification" => result.fetch("classification"), "stop_reason" => result.fetch("stop_reason") }
            end,
            "unresolved_pairs" => results.reject { _1.fetch("counterexample_claimed") }.map do |result|
              { "pair" => result.fetch("pair"), "classification" => result.fetch("classification"),
                "reason" => result["reason"], "remaining_candidates" => result.dig("resynthesis", "candidates") }
            end
          },
          "note" => "Only constructed_and_observed runs can produce a real counterexample. Failed, conflicting, timed-out, or missing runs are never counted as observations."
        }
      end

      private

      def run_pair(pair, observations, max_rounds:)
        attempts = []
        expression = pair["left"]
        resynthesis = nil
        rounds = 0
        max_rounds.times do |round|
          rounds = round + 1
          witness_result = @smt_provider.call(@facts.merge("rows" => observations), pair)
          unless witness_result.is_a?(Hash)
            return finish(pair, expression, attempts, "unresolved", rounds:,
                          stop_reason: "invalid_solver_response", resynthesis:)
          end
          if %w[equivalent_over_observed_domain equivalent_over_allowed_domain].include?(witness_result["status"])
            return finish(pair, expression, attempts, "resolved_equivalent", rounds:,
                          stop_reason: witness_result["status"], resynthesis:)
          end
          case witness_result["status"]
          when "solver_unavailable"
            return finish(pair, expression, attempts, "solver_unavailable", rounds:,
                          stop_reason: "solver_unavailable", reason: witness_result["reason"] || "smt solver unavailable", resynthesis:)
          when "timeout"
            return finish(pair, expression, attempts, "timeout", rounds:,
                          stop_reason: "solver_timeout", reason: witness_result["reason"] || "smt timeout", resynthesis:)
          when "unknown"
            return finish(pair, expression, attempts, "unknown", rounds:,
                          stop_reason: "solver_unknown", reason: witness_result["reason"] || "smt returned unknown", resynthesis:)
          when "unsupported"
            return finish(pair, expression, attempts, "unsupported", rounds:,
                          stop_reason: "solver_unsupported", reason: witness_result["reason"], resynthesis:)
          when "solver_error"
            return finish(pair, expression, attempts, "unresolved", rounds:,
                          stop_reason: "solver_error", reason: witness_result["reason"] || "smt solver error", resynthesis:)
          when "distinguishable_unverified", "witness_verification_failed"
            return finish(pair, expression, attempts, "unresolved", rounds:,
                          stop_reason: "witness_not_verified",
                          reason: witness_result["reason"] || "SAT witness could not be re-evaluated on both candidates", resynthesis:)
          end

          witness = witness_result["witness"]
          unless witness_result["status"] == "distinguishable" && witness.is_a?(Hash)
            return finish(pair, expression, attempts, "unresolved", rounds:,
                          stop_reason: "invalid_solver_response", resynthesis:)
          end
          if @adapter
            plan = @adapter.plan(witness, @facts)
            if plan.fetch("status") == "unrealizable"
              attempts << { "round" => round + 1, "outcome" => "unrealizable_proved", "reason" => plan.fetch("reason"), "witness" => witness }
              return finish(pair, expression, attempts, "unrealizable_proved", rounds:,
                            stop_reason: "unrealizable_proved", reason: plan.fetch("reason"), resynthesis:)
            end
            if plan.fetch("status") == "unresolved"
              attempts << { "round" => round + 1, "outcome" => "unresolved", "reason" => plan.fetch("reason"), "witness" => witness }
              return finish(pair, expression, attempts, "unresolved", rounds:,
                            stop_reason: "concretization_unresolved", reason: plan.fetch("reason"), resynthesis:)
            end
          end

          execution = begin
            @executor.call(witness, pair, plan: @adapter&.plan(witness, @facts))
          rescue StandardError => error
            attempts << { "round" => round + 1, "outcome" => "unresolved", "witness" => witness,
                          "reason" => "execution raised #{error.class}: #{error.message}" }
            return finish(pair, expression, attempts, "unresolved", rounds:,
                          stop_reason: "execution_exception", reason: "execution raised #{error.class}: #{error.message}", resynthesis:)
          end
          raise Error, "executor must return a hash; got #{execution.class}" unless execution.is_a?(Hash)

          digests = attempt_digests(witness_result, witness, execution)
          case execution["status"]
          when "timeout"
            attempts << { "round" => round + 1, "outcome" => "timeout", "witness" => witness, "digests" => digests }
            return finish(pair, expression, attempts, "timeout", rounds:,
                          stop_reason: "execution_timeout", reason: execution["reason"] || "execution timeout", resynthesis:)
          when "unrealizable"
            attempts << { "round" => round + 1, "outcome" => "unresolved", "witness" => witness, "reason" => execution["reason"], "digests" => digests }
            return finish(pair, expression, attempts, "unresolved", rounds:,
                          stop_reason: "unverified_unrealizable", reason: execution["reason"], resynthesis:)
          when "observed"
            judgement = judge_row(pair, execution)
            comparison = PolicyWitnessConcretizer.compare_with_witness(witness, execution.fetch("row_values"), @facts)
            judgement["witness_comparison"] = comparison
            judgement["witness_reproduced_exactly"] = PolicyWitnessConcretizer.exact_witness?(witness, comparison)
            attempt = { "round" => round + 1, "outcome" => "observed", "witness" => witness,
                        "judgement" => judgement, "digests" => digests }
            attempts << attempt
            if judgement.fetch("distinguishes") && judgement.fetch("falsified_expressions").any?
              observation = { "values" => execution.fetch("row_values"), "result" => execution.fetch("result") }
              if conflicting_observation?(observations, observation)
                attempt["outcome"] = "conflicting_observation"
                return finish(pair, expression, attempts, "unresolved", rounds:,
                              stop_reason: "conflicting_observation",
                              reason: "observed result conflicts with an existing row for the same values (false observation); the observation was not added",
                              resynthesis:)
              end
              added = add_observation(observations, observation)
              regression = record_regression(pair, witness, execution, added, digests)
              if @synthesizer
                resynthesis = @synthesizer.call(@facts.merge("rows" => observations))
                expression = resynthesis["expression"]
              end
              return finish(pair, expression, attempts, "real_counterexample", rounds:,
                            stop_reason: "counterexample_observed", regression:,
                            new_defect: added && !@known_defects.include?(regression_signature(pair, witness, execution)),
                            resynthesis:)
            end
          else
            attempts << { "round" => round + 1, "outcome" => "unresolved", "witness" => witness,
                          "reason" => execution["reason"] || execution["status"], "digests" => digests }
            return finish(pair, expression, attempts, "unresolved", rounds:,
                          stop_reason: "execution_unresolved", reason: execution["reason"] || execution["status"], resynthesis:)
          end
        end
        finish(pair, expression, attempts, "constructed_but_not_distinguishing", rounds:,
               stop_reason: "max_rounds_reached", resynthesis:)
      end

      def attempt_digests(witness_result, witness, execution)
        trace = execution["trace"]
        row_values = execution["row_values"]
        {
          "smt_script_sha256" => witness_result["script_sha256"],
          "witness_sha256" => Digest::SHA256.hexdigest(JSON.generate(witness)),
          "row_values_sha256" => row_values.nil? ? nil : Digest::SHA256.hexdigest(JSON.generate(row_values)),
          "implementation_sha256" => execution["implementation_digest"],
          "trace_sha256" => trace.nil? ? nil : Digest::SHA256.hexdigest(JSON.generate(trace))
        }
      end

      def conflicting_observation?(observations, observation)
        observations.any? do |row|
          row.fetch("values") == observation.fetch("values") && row.fetch("result") != observation.fetch("result")
        end
      end

      def judge_row(pair, execution)
        row_values = execution.fetch("row_values")
        actual = execution.fetch("result")
        raise Error, "non-boolean policy result #{actual.inspect}" unless [true, false].include?(actual)

        left = PolicyExpression.evaluate_row(PolicyExpression.parse(pair.fetch("left")), row_values)
        right = PolicyExpression.evaluate_row(PolicyExpression.parse(pair.fetch("right")), row_values)
        falsified = []
        falsified << "left" if left != actual
        falsified << "right" if right != actual
        { "distinguishes" => left != right, "actual_result" => actual, "left_prediction" => left,
          "right_prediction" => right, "falsified_expressions" => falsified }
      end

      def add_observation(observations, observation)
        return false if observations.any? { _1.fetch("values") == observation.fetch("values") && _1.fetch("result") == observation.fetch("result") }

        observations << observation
        true
      end

      def record_regression(pair, witness, execution, new_observation, digests)
        record = {
          "schema_version" => 2,
          "kind" => "rails_formal_witness_regression",
          "policy" => pair.fetch("policy"),
          "predicate" => pair.fetch("predicate"),
          "pair" => pair["pair"],
          "witness" => witness,
          "row_values" => execution.fetch("row_values"),
          "expected_result" => execution.fetch("result"),
          "new_observation" => new_observation,
          "implementation_digest" => execution["implementation_digest"],
          "trace" => execution["trace"],
          "digests" => digests,
          "signature" => regression_signature(pair, witness, execution)
        }
        return nil unless @archive

        @archive.save(record)
      end

      def regression_signature(pair, witness, execution)
        Digest::SHA256.hexdigest(JSON.generate(
          "policy" => pair.fetch("policy"), "predicate" => pair.fetch("predicate"),
          "witness" => witness, "row_values" => execution.fetch("row_values"), "result" => execution.fetch("result"),
          "implementation_digest" => execution["implementation_digest"]
        ))
      end

      def finish(pair, expression, attempts, classification, rounds:, stop_reason:, reason: nil, regression: nil,
                 new_defect: false, resynthesis: nil)
        {
          "pair" => pair["pair"], "policy" => pair.fetch("policy"), "predicate" => pair.fetch("predicate"),
          "classification" => classification,
          "classification_family" => classification == "unrealizable_proved" ? "unrealizable" : classification,
          "outcome" => classification,
          "reason" => reason, "attempts" => attempts,
          "rounds" => rounds, "stop_reason" => stop_reason,
          "expression" => expression,
          "resynthesis" => resynthesis.nil? ? nil : resynthesis.slice("status", "expression", "candidates", "size"),
          "regression" => regression, "new_defect" => new_defect,
          "counterexample_claimed" => classification == "real_counterexample"
        }
      end
    end

    # Writes discovered regressions as small JSON fixtures. The archive never
    # overwrites a different fixture with the same signature.
    class RegressionArchive
      def initialize(directory)
        @directory = directory
        Dir.mkdir(directory) unless Dir.exist?(directory)
      end

      def save(record)
        path = File.join(@directory, "#{record.fetch('signature')}.json")
        return path if File.exist?(path) && same_defect?(path, record)

        raise Error, "regression signature collision at #{path}" if File.exist?(path)

        File.write(path, JSON.pretty_generate(record) + "\n")
        path
      end

      private

      def same_defect?(path, record)
        existing = JSON.parse(File.read(path))
        existing.slice("policy", "predicate", "witness", "row_values", "expected_result") ==
          record.slice("policy", "predicate", "witness", "row_values", "expected_result")
      rescue JSON::ParserError
        false
      end
    end
  end
end
