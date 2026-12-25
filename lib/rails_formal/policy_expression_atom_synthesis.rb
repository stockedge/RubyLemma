# frozen_string_literal: true

require_relative "policy_expression_atom_proposer"
require_relative "policy_expression_synthesizer"
require_relative "policy_feature_tier"
require_relative "policy_expression_evaluation"

module RailsFormal
  # PolicyExpressionSynthesizer に、外から検証済みの原子命題を足して合成する。合成器本体は変更しない。
  # synthesize_by_tier と同じ方針（識別子定数なし → あり、階層 domain_state から順に）で探し、追加の原子は次の条件でだけ使う。
  #   - 原子の階層（PolicyExpressionAtomProposer.atom_tier）が、そのパスの許す最高階層以下
  #   - 識別子の定数比較を含まない（PolicyExpressionAtomProposer が採用時に棄却済み）
  # 追加の原子は式の大きさを実際のノード数で数える。変数 1 個に見せかけて小さく数えると、LLM 原子が有利になる偏りが出る。
  #
  # 依存している合成器の公開関数: restrict_to_tier / build_atom_classes / truth_vector / search / constant_result と Equivalence。
  # これらの形が変わったら、このラッパーのテスト（原子 0 個のとき synthesize_by_tier と同じ式を返す）が落ちる。
  module PolicyExpressionAtomSynthesis
    PE = PolicyExpression
    Synthesizer = PolicyExpressionSynthesizer
    Proposer = PolicyExpressionAtomProposer
    Tier = PolicyFeatureTier

    module_function

    # @param extra_atoms [Array<PolicyExpression node>] 検証済みの原子命題
    # gate_on_sql_existence_mirrors: true のとき、観測の上で「SQL が行を返したか」と区別できない追加の原子は、名前の階層に関わらず execution_trace として扱う。
    def synthesize_by_tier(facts, extra_atoms, **options)
      last = nil
      [false, true].each do |allow_id_literals|
        Tier::TIERS.each do |tier|
          last = synthesize(facts, extra_atoms, max_tier: tier, allow_id_literals:, **options)
          next unless %w[synthesized constant_result].include?(last.fetch("status"))

          expression = last["expression"]
          return last.merge("max_tier_allowed" => tier.to_s, "id_literals_allowed" => allow_id_literals,
                            "highest_tier_used" => (expression ? Tier.highest_tier(expression) : :domain_state).to_s,
                            "strict_highest_tier_used" => (expression ? strict_highest_tier(expression) : :domain_state).to_s,
                            "extra_atoms_used" => expression ? extra_atoms_used(expression, extra_atoms) : [],
                            "sql_existence_mirrors_in_expression" => expression ? existence_mirrors_in(facts, expression) : [],
                            "expression_mirrors_sql_existence" => expression ? expression_mirrors_sql_existence?(facts, expression) : false)
        end
      end
      last.merge("max_tier_allowed" => Tier::TIERS.last.to_s, "id_literals_allowed" => true)
    end

    def synthesize(facts, extra_atoms, max_tier:, allow_id_literals:, max_size: Synthesizer::DEFAULT_MAX_EXPRESSION_SIZE, max_classes: Synthesizer::DEFAULT_MAX_CLASSES,
                   gate_on_sql_existence_mirrors: true)
      all_variables_facts = facts
      facts = Synthesizer.restrict_to_tier(facts, max_tier)
      rows = facts.fetch("rows")
      return { "status" => "contradictory_observations" } unless facts.fetch("insufficient_observation_groups", []).empty?
      raise ArgumentError, "facts have no rows" if rows.empty?

      environments = rows.map { |row| row.fetch("values").transform_values { PE.parse_value(_1) } }
      target = rows.each_with_index.sum { |row, index| row.fetch("result") ? 1 << index : 0 }
      all_rows = (1 << rows.length) - 1
      return Synthesizer.constant_result(target == all_rows) if target.zero? || target == all_rows

      machine_classes = Synthesizer.build_atom_classes(facts, environments, allow_id_literals, max_tier)
      usable = usable_extra_atoms(extra_atoms, max_tier, all_variables_facts, environments, gate_on_sql_existence_mirrors)
      atom_classes = merge_extra_atoms(machine_classes, usable, environments)
      result = Synthesizer.search(atom_classes, target, all_rows, rows.length, max_size, max_classes)
      result.merge(
        "grammar" => Synthesizer::GRAMMAR,
        "budget" => {
          "max_expression_size" => max_size, "max_equivalence_classes" => max_classes,
          "observed_rows" => rows.length, "atom_classes_computed" => atom_classes.length,
          "truncated" => !%w[synthesized constant_result].include?(result.fetch("status"))
        },
        "semantic_cost" => Synthesizer::SEMANTIC_COST,
        "candidate_semantic_cost" => result["expression"] ? Synthesizer.semantic_cost(PE.parse(result["expression"])) : nil,
        "minimality" => Synthesizer.minimality_report(result, max_size:, max_classes:),
        "extra_atoms_considered" => extra_atoms.map { PE.to_quint(_1) },
        "extra_atoms_usable" => usable.map { PE.to_quint(_1) }
      )
    end

    # 同じ真偽ベクトルの既存クラスがあれば、より小さいときだけ代表を入れ替え、そうでなければ別名として足す（式は変わらない）。
    # 新しいベクトルなら独立したクラスとして足す。原子の追加が合成を実際に変えうるのは、この新しいクラスだけ。
    def merge_extra_atoms(machine_classes, extra_atoms, environments)
      classes = machine_classes.to_h { [_1.vector, _1] }
      extra_atoms.each do |atom|
        vector = Synthesizer.truth_vector(atom, environments) or raise ArgumentError, "extra atom is not evaluable on the observations: #{PE.to_quint(atom)}"
        existing = classes[vector]
        size = PE.node_count(atom)
        classes[vector] =
          if existing.nil? then Synthesizer::Equivalence.new(vector, atom, size, [])
          elsif size < existing.size then Synthesizer::Equivalence.new(vector, atom, size, [existing.representative] + existing.alternatives)
          else Synthesizer::Equivalence.new(vector, existing.representative, existing.size, (existing.alternatives + [atom]).uniq { PE.to_quint(_1) })
          end
      end
      classes.values
    end

    # 存在確認の真偽列は、階層で絞る前の全変数から作る（絞った後の事実表には SQL 由来の変数が残っていない）。
    def usable_extra_atoms(extra_atoms, max_tier, facts, environments, gate_on_sql_existence_mirrors)
      existence_vectors = gate_on_sql_existence_mirrors ? Proposer.sql_existence_vectors(facts, environments) : Set.new
      extra_atoms.select do |atom|
        vector = Synthesizer.truth_vector(atom, environments) or raise ArgumentError, "extra atom is not evaluable on the observations: #{PE.to_quint(atom)}"
        Tier.rank(Proposer.atom_tier_on_observations(atom, vector, existence_vectors)) <= Tier.rank(max_tier)
      end
    end

    # 最終式の原子のうち、観測の上で行の存在確認と区別できないもの（機械合成の原子も含む。診断用で、探索の制約には使わない）。
    def existence_mirrors_in(facts, expression_source)
      environments = facts.fetch("rows").map { |row| row.fetch("values").transform_values { PE.parse_value(_1) } }
      existence_vectors = Proposer.sql_existence_vectors(facts, environments)
      PE.atoms(PE.parse(expression_source)).select { Proposer.sql_existence_mirror?(_1, Synthesizer.truth_vector(_1, environments), existence_vectors) }.map { PE.to_quint(_1) }
    end

    # 式全体が（原子の組み合わせとして）観測上は存在確認と同じ真偽列か。診断用。
    def expression_mirrors_sql_existence?(facts, expression_source)
      environments = facts.fetch("rows").map { |row| row.fetch("values").transform_values { PE.parse_value(_1) } }
      node = PE.parse(expression_source)
      Proposer.sql_existence_mirror?(node, Synthesizer.truth_vector(node, environments), Proposer.sql_existence_vectors(facts, environments))
    end

    # 実行の痕跡の判定を PolicyFeatureTier.highest_tier より厳しくした版（Proposer.atom_tier）。
    def strict_highest_tier(expression_source)
      PE.atoms(PE.parse(expression_source)).map { Proposer.atom_tier(_1) }.max_by { Tier.rank(_1) } || :domain_state
    end

    def extra_atoms_used(expression_source, extra_atoms)
      used = PE.atoms(PE.parse(expression_source)).map { PE.to_quint(_1) }
      extra_atoms.map { PE.to_quint(_1) }.select { used.include?(_1) }
    end

    # #28 Independent comparison of pure machine synthesis, LLM-only atoms,
    # and mixed synthesis. A holdout is independent only when a pre-generation
    # split manifest, disjoint rows/groups, and a separated label-access record
    # verify. Missing evidence, duplicate data, or a self-reported intervention
    # is never promoted to a comparison win.
    def compare_with_holdout(facts, extra_atoms, holdout: nil, intervention_support: nil,
                             split_manifest: nil, exploration: nil, intervention_data: nil,
                             access: nil, seed: nil, provenance: nil, llm_provenance: nil,
                             budget: nil, entity_fields: [], trace_fields: [], root: nil)
      pure = synthesize_by_tier(facts, [])
      mixed = synthesize_by_tier(facts, extra_atoms)
      llm_only_expression = disjunction_of(extra_atoms)
      holdout_rows = holdout ? PolicyExpressionEvaluation.rows(holdout) : []
      metrics = {
        "pure_machine" => expression_metrics(pure["expression"], facts, holdout_rows),
        "llm_only" => expression_metrics(llm_only_expression, facts, holdout_rows),
        "mixed" => expression_metrics(mixed["expression"], facts, holdout_rows)
      }
      split = PolicyExpressionEvaluation.verify_split(
        training: facts, holdout: holdout || { "rows" => [] }, exploration: exploration,
        intervention: intervention_data, manifest: split_manifest, entity_fields: entity_fields,
        trace_fields: trace_fields, access: access
      )
      support = PolicyExpressionEvaluation.verify_intervention_records(intervention_support, root: root)
      intervention = intervention_report(mixed["expression"], extra_atoms, support)
      method_provenance = normalize_method_provenance(provenance, llm_provenance, seed: seed, budget: budget)
      status = comparison_status(split, metrics, method_provenance)
      {
        "status" => status,
        "independent" => split.fetch("independent"),
        "split" => split,
        "holdout_rows" => holdout_rows.length,
        "train_rows" => facts.fetch("rows").length,
        "expressions" => {
          "pure_machine" => pure["expression"],
          "llm_only" => llm_only_expression ? PE.to_quint(llm_only_expression) : nil,
          "mixed" => mixed["expression"]
        },
        "metrics" => metrics,
        "intervention" => intervention,
        "extra_atoms_used" => mixed["extra_atoms_used"],
        "method_provenance" => method_provenance,
        "budget" => method_provenance.dig("llm", "budget"),
        "superiority_claimed" => %w[mixed_better_on_holdout mixed_better_than_llm_only].include?(status),
        "promotion" => {
          "allowed" => false,
          "reason" => "atom proposals remain unreviewed candidates; a comparison report is not an approval"
        },
        "note" => "Holdout labels are read only after synthesis for evaluation; the split manifest is verified before any metric is accepted."
      }
    end

    def normalize_method_provenance(provenance, llm_provenance, seed:, budget:)
      base = provenance.is_a?(Hash) ? provenance.dup : {}
      llm = llm_provenance.is_a?(Hash) ? llm_provenance.dup : (base["llm"].is_a?(Hash) ? base["llm"].dup : {})
      llm["model"] ||= base["model"]
      llm["seed"] = seed unless seed.nil?
      llm["budget"] = budget unless budget.nil?
      base["llm"] = llm
      base
    end

    def comparison_status(split, metrics, method_provenance)
      return "unverified_leaked_split" if split.fetch("status") == "leaked"
      return "unverified_incomplete_split" unless split.fetch("independent")

      llm = method_provenance["llm"].is_a?(Hash) ? method_provenance["llm"] : {}
      missing = %w[model seed budget].select { |key| llm[key].nil? || llm[key].to_s.strip.empty? }
      return "unverified_missing_provenance" unless missing.empty?

      statuses = metrics.transform_values { |metric| metric.fetch("status") }
      return "unverified_missing_llm_only_expression" if metrics.dig("llm_only", "status") == "no_expression"
      return "unverified_holdout_coverage" if statuses.values.any? { |status| status.to_s.start_with?("evaluated_unverified") || status == "not_evaluable" }
      return "unverified_holdout_coverage" if statuses.values.any? { |status| status == "partially_evaluable" }
      return "evaluated_synthetic_llm_no_superiority_claim" if llm["synthetic"] == true

      pure_holdout = metrics.dig("pure_machine", "holdout_accuracy")
      mixed_holdout = metrics.dig("mixed", "holdout_accuracy")
      llm_holdout = metrics.dig("llm_only", "holdout_accuracy")
      if mixed_holdout && pure_holdout && mixed_holdout > pure_holdout
        "mixed_better_on_holdout"
      elsif mixed_holdout && pure_holdout && mixed_holdout < pure_holdout
        "pure_machine_better_on_holdout"
      elsif mixed_holdout && llm_holdout && mixed_holdout > llm_holdout
        "mixed_better_than_llm_only"
      else
        "no_holdout_difference"
      end
    end

    def disjunction_of(atoms)
      return nil if atoms.empty?

      atoms.reduce { |left, right| PE::Or.new(left, right) }
    end

    def expression_metrics(source, facts, holdout_rows)
      return { "train_accuracy" => 0.0, "holdout_accuracy" => nil, "status" => "no_expression",
               "holdout_correct" => 0, "unscored_rows" => holdout_rows.length,
               "holdout_coverage" => holdout_rows.empty? ? "no_rows" : "unscored" } if source.nil?

      node = source.is_a?(String) ? PE.parse(source) : source
      train = evaluate_rows(node, facts.fetch("rows"))
      holdout = evaluate_rows(node, holdout_rows)
      coverage = coverage_status(holdout)
      status = if train.fetch("unscored").positive? || holdout.fetch("unscored").positive?
        "partially_evaluable"
      elsif coverage == "single_class"
        "evaluated_unverified_single_class"
      else
        "evaluated"
      end
      {
        "train_accuracy" => accuracy_from(train),
        "holdout_accuracy" => holdout_rows.empty? ? nil : accuracy_from(holdout),
        "holdout_correct" => holdout.fetch("correct"),
        "holdout_rows" => holdout_rows.length,
        "unscored_rows" => holdout.fetch("unscored"),
        "holdout_coverage" => coverage,
        "status" => status
      }
    rescue PE::UnsupportedSyntax, PolicyExpression::EvaluationError => error
      { "train_accuracy" => 0.0, "holdout_accuracy" => nil, "status" => "not_evaluable",
        "reason" => error.message, "holdout_correct" => 0, "unscored_rows" => holdout_rows.length,
        "holdout_coverage" => "not_evaluable" }
    end

    def evaluate_rows(node, rows)
      correct = 0
      unscored = 0
      labels = Set.new
      rows.each do |row|
        labels << row.fetch("result")
        value = PE.evaluate_row(node, row.fetch("values"))
        correct += 1 if value == row.fetch("result")
      rescue PE::EvaluationError
        unscored += 1
      end
      { "correct" => correct, "unscored" => unscored, "total" => rows.length, "labels" => labels }
    end

    def accuracy_from(result)
      total = result.fetch("total", result.fetch("correct") + result.fetch("unscored"))
      total.zero? ? 0.0 : result.fetch("correct").to_f / total
    end

    def coverage_status(result)
      return "no_rows" if result.fetch("labels").empty?
      return "single_class" if result.fetch("labels").length == 1

      "both_classes"
    end

    def accuracy(node, rows)
      evaluate_rows(node, rows).fetch("correct").to_f / [rows.length, 1].max
    end

    # Intervention support is per atom source, not per final expression. An
    # expression is supported only when every extra atom it uses has verified
    # execution evidence and no used atom is reported as a proxy/non-causal
    # condition. A bare `status: supported` stays self_reported_supported.
    def intervention_report(expression, extra_atoms, support)
      return { "status" => "not_observed" } if support.nil? || support["status"] == "not_observed"
      return { "status" => "no_expression" } if expression.nil?

      used = extra_atoms_used(expression, extra_atoms)
      records = used.to_h do |atom|
        [atom, support.dig("atoms", atom) || { "verified_status" => "not_observed" }]
      end
      status = if records.empty?
        "not_applicable_no_extra_atoms"
      elsif records.values.any? { _1["verified_status"] == "proxy" }
        "proxy_atom_used"
      elsif records.values.any? { _1["verified_status"] == "refuted" }
        "refuted"
      elsif records.values.all? { _1["verified_status"] == "supported" }
        "supported"
      elsif records.values.any? { _1["verified_status"] == "self_reported_supported" }
        "self_reported_supported"
      else
        "unverified"
      end
      { "status" => status, "atoms" => records, "evidence_issues" => support["issues"] }
    end
  end
end
