# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "rspec_expectation_extractor"
require_relative "active_record_rule_replay"
require_relative "approval_cli"
require_relative "integer_polynomial"
require_relative "predicate_rules"
require_relative "integer_bounds"
require_relative "integer_parity"
require_relative "include_rules"
require_relative "prefix_rules"
require_relative "exclude_prefix_rules"
require_relative "hash_key_rules"
require_relative "substring_rules"
require_relative "exclude_substring_rules"
require_relative "include_odd_rules"
require_relative "include_even_rules"
require_relative "include_odd_even_rules"
require_relative "include_positive_negative_rules"
require_relative "include_false_nil_rules"
require_relative "include_false_nil_literals_rules"
require_relative "include_true_nil_rules"
require_relative "include_true_nil_literals_rules"
require_relative "include_true_false_rules"
require_relative "include_true_falsey_rules"
require_relative "include_nil_truthy_rules"
require_relative "include_false_truthy_rules"
require_relative "include_truthy_falsey_rules"
require_relative "include_be_nil_truthy_rules"
require_relative "include_literal_nil_rules"
require_relative "include_literal_falsey_rules"
require_relative "include_literal_nil_literals_rules"
require_relative "include_literal_false_literals_rules"
require_relative "include_literal_true_literals_rules"
require_relative "include_literal_string_rules"
require_relative "include_literal_strings_rules"
require_relative "include_literal_int_string_rules"
require_relative "include_literal_symbol_rules"
require_relative "include_literal_symbols_rules"
require_relative "include_literal_int_symbol_rules"
require_relative "include_literal_str_symbol_rules"
require_relative "include_literal_true_string_rules"
require_relative "include_literal_false_string_rules"
require_relative "include_literal_nil_string_rules"
require_relative "include_literal_true_symbol_rules"
require_relative "include_literal_false_symbol_rules"
require_relative "include_literal_nil_symbol_rules"
require_relative "include_literal_true_rules"
require_relative "include_literal_false_rules"
require_relative "include_nil_literal_rules"
require_relative "include_odd_zero_rules"
require_relative "include_positive_zero_rules"
require_relative "include_negative_zero_rules"
require_relative "include_positive_negative_zero_rules"
require_relative "include_odd_even_zero_rules"
require_relative "include_odd_positive_zero_rules"
require_relative "include_odd_negative_zero_rules"
require_relative "include_even_positive_zero_rules"
require_relative "include_even_negative_zero_rules"
require_relative "include_odd_even_positive_rules"
require_relative "include_odd_even_negative_rules"
require_relative "include_odd_positive_negative_rules"
require_relative "include_even_positive_negative_rules"
require_relative "contain_odd_even_rules"
require_relative "contain_odd_positive_rules"
require_relative "contain_odd_odd_rules"
require_relative "contain_even_even_rules"
require_relative "contain_positive_negative_rules"
require_relative "contain_positive_positive_rules"
require_relative "contain_negative_negative_rules"
require_relative "contain_zero_zero_rules"
require_relative "contain_positive_zero_rules"
require_relative "contain_negative_zero_rules"
require_relative "contain_odd_zero_rules"
require_relative "contain_even_zero_rules"
require_relative "contain_literal_even_rules"
require_relative "contain_literal_zero_rules"
require_relative "contain_literal_odd_rules"
require_relative "contain_literal_positive_rules"
require_relative "contain_literal_negative_rules"
require_relative "contain_literal_nil_rules"
require_relative "contain_nil_be_nil_rules"
require_relative "contain_be_nil_be_nil_rules"
require_relative "contain_literal_falsey_rules"
require_relative "contain_false_falsey_rules"
require_relative "contain_false_nil_rules"
require_relative "contain_true_nil_rules"
require_relative "contain_true_falsey_rules"
require_relative "contain_true_truthy_rules"
require_relative "contain_nil_truthy_rules"
require_relative "contain_false_truthy_rules"
require_relative "contain_truthy_falsey_rules"
require_relative "contain_truthy_truthy_rules"
require_relative "contain_be_nil_truthy_rules"
require_relative "contain_nil_falsey_rules"
require_relative "contain_be_nil_falsey_rules"
require_relative "contain_falsey_falsey_rules"
require_relative "contain_literal_truthy_rules"
require_relative "nil_rules"
require_relative "non_nil_rules"
require_relative "truthy_rules"
require_relative "empty_rules"
require_relative "frozen_rules"
require_relative "exist_rules"
require_relative "class_check_rules"
require_relative "cover_rules"
require_relative "respond_to_rules"
require_relative "have_attributes_rules"
require_relative "falsey_rules"
require_relative "include_positive_rules"
require_relative "include_negative_rules"
require_relative "include_zero_rules"
require_relative "all_odd_rules"
require_relative "all_even_rules"
require_relative "all_positive_rules"
require_relative "all_negative_rules"
require_relative "all_zero_rules"
require_relative "exclude_negative_rules"
require_relative "exclude_positive_rules"
require_relative "exclude_even_rules"
require_relative "exclude_zero_rules"
require_relative "exclude_odd_rules"
require_relative "exclude_odd_even_rules"
require_relative "exclude_positive_negative_rules"
require_relative "exclude_even_zero_rules"
require_relative "exclude_odd_zero_rules"
require_relative "exclude_positive_zero_rules"
require_relative "exclude_negative_zero_rules"
require_relative "exclude_odd_positive_rules"
require_relative "exclude_odd_negative_rules"
require_relative "exclude_even_positive_rules"
require_relative "exclude_even_negative_rules"
require_relative "exclude_rules"
require_relative "affine_bounds"
require_relative "lookup_rules"
require_relative "collection_rules"
require_relative "transition_rules"

module RailsFormal
  module AppRuleRecovery
    FAMILIES = IntegerPolynomial::DOMAINS.to_h { |domain| [domain, IntegerPolynomial] }
                                       .merge("predicate" => PredicateRules, "bounds" => IntegerBounds,
                                              "affine_bounds" => AffineBounds, "lookup" => LookupRules,
                                              "collection" => CollectionRules, "transition" => TransitionRules,
                                              "non_nil" => NonNilRules,
                                              "truthy" => TruthyRules,
                                              "empty" => EmptyRules,
                                              "frozen" => FrozenRules,
                                              "exist" => ExistRules,
                                              "instance_of" => InstanceOfRules,
                                              "kind_of" => KindOfRules,
                                              "cover" => CoverRules,
                                              "respond_to" => RespondToRules,
                                              "have_attributes" => HaveAttributesRules,
                                              "parity" => IntegerParity, "include" => IncludeRules,
                                              "prefix" => PrefixRules, "exclude_prefix" => ExcludePrefixRules,
                                              "hash_keys" => HashKeyRules,
                                              "substring" => SubstringRules,
                                              "exclude_substring" => ExcludeSubstringRules,
                                              "include_odd" => IncludeOddRules,
                                              "include_even" => IncludeEvenRules,
                                              "include_odd_even" => IncludeOddEvenRules,
                                              "include_positive_negative" => IncludePositiveNegativeRules,
                                              "include_false_nil" => IncludeFalseNilRules,
                                              "include_false_nil_literals" => IncludeFalseNilLiteralsRules,
                                              "include_true_nil" => IncludeTrueNilRules,
                                              "include_true_nil_literals" => IncludeTrueNilLiteralsRules,
                                              "include_true_false" => IncludeTrueFalseRules,
                                              "include_true_falsey" => IncludeTrueFalseyRules,
                                              "include_nil_truthy" => IncludeNilTruthyRules,
                                              "include_false_truthy" => IncludeFalseTruthyRules,
                                              "include_truthy_falsey" => IncludeTruthyFalseyRules,
                                              "include_be_nil_truthy" => IncludeBeNilTruthyRules,
                                              "include_literal_nil" => IncludeLiteralNilRules,
                                              "include_literal_falsey" => IncludeLiteralFalseyRules,
                                              "include_literal_nil_literals" => IncludeLiteralNilLiteralsRules,
                                              "include_literal_false_literals" => IncludeLiteralFalseLiteralsRules,
                                              "include_literal_true_literals" => IncludeLiteralTrueLiteralsRules,
                                              "include_literal_string" => IncludeLiteralStringRules,
                                              "include_literal_strings" => IncludeLiteralStringsRules,
                                              "include_literal_int_string" => IncludeLiteralIntStringRules,
                                              "include_literal_symbol" => IncludeLiteralSymbolRules,
                                              "include_literal_symbols" => IncludeLiteralSymbolsRules,
                                              "include_literal_int_symbol" => IncludeLiteralIntSymbolRules,
                                              "include_literal_str_symbol" => IncludeLiteralStrSymbolRules,
                                              "include_literal_true_string" => IncludeLiteralTrueStringRules,
                                              "include_literal_false_string" => IncludeLiteralFalseStringRules,
                                              "include_literal_nil_string" => IncludeLiteralNilStringRules,
                                              "include_literal_true_symbol" => IncludeLiteralTrueSymbolRules,
                                              "include_literal_false_symbol" => IncludeLiteralFalseSymbolRules,
                                              "include_literal_nil_symbol" => IncludeLiteralNilSymbolRules,
                                              "include_literal_true" => IncludeLiteralTrueRules,
                                              "include_literal_false" => IncludeLiteralFalseRules,
                                              "include_nil_literal" => IncludeNilLiteralRules,
                                              "include_odd_zero" => IncludeOddZeroRules,
                                              "include_positive_zero" => IncludePositiveZeroRules,
                                              "include_negative_zero" => IncludeNegativeZeroRules,
                                              "include_positive_negative_zero" => IncludePositiveNegativeZeroRules,
                                              "include_odd_even_zero" => IncludeOddEvenZeroRules,
                                              "include_odd_positive_zero" => IncludeOddPositiveZeroRules,
                                              "include_odd_negative_zero" => IncludeOddNegativeZeroRules,
                                              "include_even_positive_zero" => IncludeEvenPositiveZeroRules,
                                              "include_even_negative_zero" => IncludeEvenNegativeZeroRules,
                                              "include_odd_even_positive" => IncludeOddEvenPositiveRules,
                                              "include_odd_even_negative" => IncludeOddEvenNegativeRules,
                                              "include_odd_positive_negative" => IncludeOddPositiveNegativeRules,
                                              "include_even_positive_negative" => IncludeEvenPositiveNegativeRules,
                                              "contain_odd_even" => ContainOddEvenRules,
                                              "contain_odd_positive" => ContainOddPositiveRules,
                                              "contain_odd_odd" => ContainOddOddRules,
                                              "contain_even_even" => ContainEvenEvenRules,
                                              "contain_positive_negative" => ContainPositiveNegativeRules,
                                              "contain_positive_positive" => ContainPositivePositiveRules,
                                              "contain_negative_negative" => ContainNegativeNegativeRules,
                                              "contain_zero_zero" => ContainZeroZeroRules,
                                              "contain_positive_zero" => ContainPositiveZeroRules,
                                              "contain_negative_zero" => ContainNegativeZeroRules,
                                              "contain_odd_zero" => ContainOddZeroRules,
                                              "contain_even_zero" => ContainEvenZeroRules,
                                              "contain_literal_even" => ContainLiteralEvenRules,
                                              "contain_literal_zero" => ContainLiteralZeroRules,
                                              "contain_literal_odd" => ContainLiteralOddRules,
                                              "contain_literal_positive" => ContainLiteralPositiveRules,
                                              "contain_literal_negative" => ContainLiteralNegativeRules,
                                              "contain_literal_nil" => ContainLiteralNilRules,
                                              "contain_nil_be_nil" => ContainNilBeNilRules,
                                              "contain_be_nil_be_nil" => ContainBeNilBeNilRules,
                                              "contain_literal_falsey" => ContainLiteralFalseyRules,
                                              "contain_false_falsey" => ContainFalseFalseyRules,
                                              "contain_false_nil" => ContainFalseNilRules,
                                              "contain_true_nil" => ContainTrueNilRules,
                                              "contain_true_falsey" => ContainTrueFalseyRules,
                                              "contain_true_truthy" => ContainTrueTruthyRules,
                                              "contain_nil_truthy" => ContainNilTruthyRules,
                                              "contain_false_truthy" => ContainFalseTruthyRules,
                                              "contain_truthy_falsey" => ContainTruthyFalseyRules,
                                              "contain_truthy_truthy" => ContainTruthyTruthyRules,
                                              "contain_be_nil_truthy" => ContainBeNilTruthyRules,
                                              "contain_nil_falsey" => ContainNilFalseyRules,
                                              "contain_be_nil_falsey" => ContainBeNilFalseyRules,
                                              "contain_falsey_falsey" => ContainFalseyFalseyRules,
                                              "contain_literal_truthy" => ContainLiteralTruthyRules,
                                              "nil" => NilRules,
                                              "falsey" => FalseyRules,
                                              "include_positive" => IncludePositiveRules,
                                              "include_negative" => IncludeNegativeRules,
                                              "include_zero" => IncludeZeroRules,
                                              "all_odd" => AllOddRules,
                                              "all_even" => AllEvenRules,
                                              "all_positive" => AllPositiveRules,
                                              "all_negative" => AllNegativeRules,
                                              "all_zero" => AllZeroRules,
                                              "exclude_negative" => ExcludeNegativeRules,
                                              "exclude_positive" => ExcludePositiveRules,
                                              "exclude_even" => ExcludeEvenRules,
                                              "exclude_zero" => ExcludeZeroRules,
                                              "exclude_odd" => ExcludeOddRules,
                                              "exclude_odd_even" => ExcludeOddEvenRules,
                                              "exclude_positive_negative" => ExcludePositiveNegativeRules,
                                              "exclude_even_zero" => ExcludeEvenZeroRules,
                                              "exclude_odd_zero" => ExcludeOddZeroRules,
                                              "exclude_positive_zero" => ExcludePositiveZeroRules,
                                              "exclude_negative_zero" => ExcludeNegativeZeroRules,
                                              "exclude_odd_positive" => ExcludeOddPositiveRules,
                                              "exclude_odd_negative" => ExcludeOddNegativeRules,
                                              "exclude_even_positive" => ExcludeEvenPositiveRules,
                                              "exclude_even_negative" => ExcludeEvenNegativeRules,
                                              "exclude" => ExcludeRules).freeze
    TARGET = /\A[A-Z]\w*(?:::[A-Z]\w*)*\z/
    REPO_ROOT = File.expand_path("../..", __dir__)
    LEAN_ENV = {
      "LEAN_PATH" => [File.join(REPO_ROOT, "vendor/ruby-lean/ruby-lean/.lake/build/lib/lean"),
                      File.join(REPO_ROOT, ".lake/build/lib/lean")].join(File::PATH_SEPARATOR)
    }.freeze
    ALLOWED_LEAN_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    EXACT_OUTPUT_MATCHERS = %w[eq eql be equal == assert_equal refute_equal assert_eq assert refute assert_nil refute_nil assert_true].freeze

    module_function

    def check_lean_source(source)
      theorem_names = source.to_s.scan(/^\s*#print axioms ([A-Za-z_][A-Za-z0-9_']*)\s*$/).flatten.uniq
      base = { "source_sha256" => Digest::SHA256.hexdigest(source.to_s), "theorem_names" => theorem_names,
               "theorems" => [], "disallowed_axioms" => [] }
      return base.merge("status" => "unknown", "reason" => "generated Lean source has no #print axioms obligations") if theorem_names.empty?

      out, err, process, timed_out = RSpecExpectationExtractor.capture_runtime(
        LEAN_ENV, "lean", "--stdin", stdin_data: source.to_s, chdir: REPO_ROOT
      )
      if timed_out
        return base.merge("status" => "unknown", "reason" => "Lean verification timed out; proof status is unknown",
                          "stdout" => out, "stderr" => err)
      end
      theorem_rows = theorem_names.map do |name|
        qualified_name = /'(?:[A-Za-z_][A-Za-z0-9_']*\.)*#{Regexp.escape(name)}'/
        line = out.lines.find { |candidate| candidate.match?(qualified_name) }
        if line&.match?(/'(?:[A-Za-z_][A-Za-z0-9_']*\.)*#{Regexp.escape(name)}' does not depend on any axioms/)
          { "name" => name, "axioms" => [], "status" => "checked" }
        elsif (match = line&.match(/'(?:[A-Za-z_][A-Za-z0-9_']*\.)*#{Regexp.escape(name)}' depends on axioms:\s*\[([^\]]*)\]/))
          axioms = match[1].split(",").map(&:strip).reject(&:empty?).sort
          { "name" => name, "axioms" => axioms, "status" => "checked" }
        else
          { "name" => name, "axioms" => [], "status" => "unknown" }
        end
      end
      disallowed = theorem_rows.flat_map { |row| row.fetch("axioms") - ALLOWED_LEAN_AXIOMS }.uniq.sort
      status = if !process.success?
                 "lean_check_failed"
               elsif theorem_rows.any? { |row| row["status"] != "checked" }
                 "unknown"
               elsif disallowed.any?
                 "lean_check_failed"
               else
                 "lean_checked"
               end
      base.merge("status" => status, "exit_code" => process.exitstatus, "theorems" => theorem_rows,
                 "disallowed_axioms" => disallowed, "stdout" => out, "stderr" => err)
    rescue SystemCallError => error
      base.merge("status" => "unknown", "reason" => "Lean invocation failed: #{error.class}")
    end

    def recover(root)
      replay = replay_models(root)
      tests = test_files(root).map { |path| recover_test(root, path) }
      recovered = tests.flat_map { |row| row.fetch("targets") }
      joint = cross_file_targets(tests)
      standalone_model_replay = standalone_model_replay_verified?(replay)
      models_ok = model_replay_verified?(replay, standalone_model_replay: standalone_model_replay)
      tests_ok = tests.any? && tests.all? { |row| row["status"] == "inventoried" }
      recovered_ok = recovered.any? && (recovered + joint).all? { |row| row["status"] == "candidates_generated" && row["lean_status"] == "lean_checked" }
      tests_cover_targets = tests.all? { |row| Array(row["targets"]).any? }
      status = if models_ok && tests_ok && recovered_ok && tests_cover_targets
                 "recovered_hypotheses"
               else
                 "incomplete"
               end
      limitations = [
        "Recovered rules are hypotheses fitted to extracted tests and replayed model probes.",
        "Unsupported validators, matchers, and incomplete reports stay incomplete.",
        "Business-norm approval is never inferred from recovery."
      ]
      if standalone_model_replay
        limitations << "Recovery covers ActiveRecord model probes and extracted tests; Rails controllers, routes, jobs and application behavior remain unverified."
      end
      summary = capability_boundary_summary(replay, tests, joint)
      consistency = cross_layer_consistency(summary, replay, tests, joint)
      { "kind" => "ruby_lemma_app_rule_recovery", "root" => File.basename(root),
        "status" => status, "normative_approved" => false,
        "model_replay" => replay, "tests" => tests, "cross_file_targets" => joint,
        "capability_boundary_summary" => summary,
        "cross_layer_consistency" => consistency,
        "review_queue" => build_review_queue(summary, consistency, tests, joint, replay),
        "limitations" => limitations }
    end

    def capability_boundary_summary(replay, tests, joint)
      proved = []
      matched = []
      hypotheses = []
      unsupported = []
      unknown = []

      if replay.is_a?(Hash)
        model_rows = if replay["kind"] == "active_record_application_replay" || replay["models"].is_a?(Array)
                       Array(replay["models"])
                     elsif replay["model"]
                       [replay]
                     else
                       []
                     end
        model_rows.each do |row|
          next unless row.is_a?(Hash)

          id = row["model"].to_s
          next if id.empty?

          associations = Array(row["association_deletion_probes"]).select { |probe| probe.is_a?(Hash) }
          unsupported_model = row["status"] == "unsupported" ||
                              Array(row["unsupported"]).any? ||
                              associations.any? { |probe| probe["status"] == "unsupported" }
          failed_association = associations.any? { |probe| probe["status"] != "matched" && probe["status"] != "unsupported" }
          if unsupported_model
            unsupported << id
          elsif row["status"] == "matched_on_probes" && !failed_association
            matched << id
          else
            unknown << id
          end
        end
        replay_status = replay["status"].to_s
        if replay_status.include?("unsupported")
          unsupported << "model_replay"
        elsif replay_status != "matched_on_probes" && !replay_status.empty?
          unknown << "model_replay"
        end
      end

      Array(tests).each do |file|
        next unless file.is_a?(Hash)

        path = file["path"].to_s
        Array(file["targets"]).each_with_index do |target, index|
          next unless target.is_a?(Hash)

          id = recovery_target_id(path, target, index)
          category, status, lean_status = recovery_target_category(target)
          case category
          when :unsupported
            unsupported << id
          when :unknown
            unknown << id
          else
            proved << id if lean_status == "lean_checked"
            if status == "candidates_generated" && target["normative_approved"] == false
              hypotheses << id
            end
          end
        end
        file_status = file["status"].to_s
        if file_status.include?("unsupported")
          unsupported << path unless path.empty?
        elsif %w[unknown incomplete contradictory_expectations].include?(file_status)
          unknown << path unless path.empty?
        end
      end

      Array(joint).each_with_index do |target, index|
        next unless target.is_a?(Hash)

        id = if target["class"] && target["method"]
               "cross_file:#{target['class']}.#{target['method']}"
             else
               "cross_file:target[#{index}]"
             end
        category, status, lean_status = recovery_target_category(target)
        case category
        when :unsupported
          unsupported << id
        when :unknown
          unknown << id
        else
          proved << id if lean_status == "lean_checked"
          if status == "candidates_generated" && target["normative_approved"] == false
            hypotheses << id
          end
        end
      end

      result = {
        "schema_version" => 1,
        "normative_approved" => false,
        "proved_in_lean" => proved.uniq.sort,
        "matched_on_probes" => matched.uniq.sort,
        "unapproved_hypotheses" => hypotheses.uniq.sort,
        "unsupported" => unsupported.uniq.sort,
        "unknown" => unknown.uniq.sort,
        "unproved_boundaries" => [
          "arbitrary_rails_application_verification",
          "automatic_normative_business_rule_approval",
          "full_cruby_c_vm_semantics",
          "unmodeled_callbacks_and_external_side_effects"
        ]
      }
      result["coverage_counts"] = {
        "proved_in_lean_count" => result["proved_in_lean"].length,
        "matched_on_probes_count" => result["matched_on_probes"].length,
        "unapproved_hypotheses_count" => result["unapproved_hypotheses"].length,
        "unsupported_count" => result["unsupported"].length,
        "unknown_count" => result["unknown"].length
      }
      result
    end

    def recovery_model_rows(replay)
      return [] unless replay.is_a?(Hash)

      if replay["kind"] == "active_record_application_replay" || replay["models"].is_a?(Array)
        Array(replay["models"])
      elsif replay["model"]
        [replay]
      else
        []
      end
    end

    def recovery_joint_target_id(target, index)
      if target["class"] && target["method"]
        "cross_file:#{target['class']}.#{target['method']}"
      else
        "cross_file:target[#{index}]"
      end
    end

    def recovery_witness_input(target)
      return [false, nil] unless target.is_a?(Hash)

      containers = [target, target["ambiguity"], target["distinction"], target["candidate_ambiguity"],
                    target["distinguishing_witness"], target["candidate_set_ambiguity"]]
      containers.each do |container|
        next unless container.is_a?(Hash)

        %w[witness_input distinguishing_input].each do |key|
          return [true, container[key]] if container.key?(key) && !container[key].nil?
        end
      end
      [false, nil]
    end

    def cross_layer_consistency(summary, replay, tests, joint)
      summary ||= {}
      unsupported = Array(summary["unsupported"]).map(&:to_s).uniq.sort
      unknown = Array(summary["unknown"]).map(&:to_s).uniq.sort
      hypotheses = Array(summary["unapproved_hypotheses"]).map(&:to_s).uniq.sort
      proved = Array(summary["proved_in_lean"]).map(&:to_s).uniq.sort

      conflicts = []
      recovery_model_rows(replay).each do |row|
        next unless row.is_a?(Hash)

        model_id = row["model"].to_s
        if row["status"] == "counterexample" || row["matched"] == false
          conflicts << model_id unless model_id.empty?
        end
        Array(row["association_deletion_probes"]).each do |probe|
          next unless probe.is_a?(Hash)
          next unless probe["status"] == "counterexample" || probe["matched"] == false

          association = probe["association"].to_s
          id = model_id.empty? ? association : "#{model_id}##{association}"
          conflicts << id unless id.empty?
        end
      end
      if replay.is_a?(Hash) && replay["status"] == "counterexample"
        conflicts << "model_replay"
      end
      Array(tests).each do |file|
        next unless file.is_a?(Hash)

        path = file["path"].to_s
        Array(file["targets"]).each_with_index do |target, index|
          next unless target.is_a?(Hash)
          next unless target["status"] == "contradictory_expectations"

          conflicts << recovery_target_id(path, target, index)
        end
      end
      Array(joint).each_with_index do |target, index|
        next unless target.is_a?(Hash)
        next unless target["status"] == "contradictory_expectations"

        conflicts << recovery_joint_target_id(target, index)
      end

      conflict_ids = conflicts.uniq.sort
      consistent = proved - unsupported - unknown - hypotheses - conflict_ids
      hypothesis_review = hypotheses - unsupported - unknown - conflict_ids
      {
        "normative_approved" => false,
        "consistent_proved" => consistent.uniq.sort,
        "hypothesis_only_needs_review" => hypothesis_review.uniq.sort,
        "conflict_detected" => conflict_ids,
        "unsupported" => unsupported,
        "unknown" => unknown
      }
    end

    def build_review_queue(summary, consistency, tests, joint, replay = nil)
      consistency ||= {}
      metadata = {}
      recovery_model_rows(replay).each do |row|
        next unless row.is_a?(Hash)

        model_id = row["model"].to_s
        unless model_id.empty?
          metadata[model_id] = { "status" => row["status"].to_s, "target" => row }
        end
        Array(row["association_deletion_probes"]).each do |probe|
          next unless probe.is_a?(Hash)

          association = probe["association"].to_s
          next if association.empty?

          id = model_id.empty? ? association : "#{model_id}##{association}"
          metadata[id] = { "status" => probe["status"].to_s, "target" => probe }
        end
      end
      Array(tests).each do |file|
        next unless file.is_a?(Hash)

        path = file["path"].to_s
        unless path.empty?
          metadata[path] ||= { "status" => file["status"].to_s, "target" => file }
        end
        Array(file["targets"]).each_with_index do |target, index|
          next unless target.is_a?(Hash)

          id = recovery_target_id(path, target, index)
          metadata[id] = { "status" => target["status"].to_s, "target" => target }
        end
      end
      Array(joint).each_with_index do |target, index|
        next unless target.is_a?(Hash)

        id = recovery_joint_target_id(target, index)
        metadata[id] = { "status" => target["status"].to_s, "target" => target }
      end

      entries = []
      queue_bucket = lambda do |ids, default_status, reason|
        Array(ids).each do |raw_id|
          id = raw_id.to_s
          next if id.empty?

          meta = metadata[id] || {}
          status = meta["status"].to_s
          status = default_status if status.empty?
          entry = { "target_id" => id, "status" => status, "reason" => reason,
                    "normative_approved" => false }
          present, witness = recovery_witness_input(meta["target"])
          entry["witness_input"] = witness if present
          entries << entry
        end
      end
      queue_bucket.call(consistency["hypothesis_only_needs_review"], "unapproved_hypothesis", "normative_approval_required")
      queue_bucket.call(consistency["conflict_detected"], "counterexample", "conflict_detected")
      queue_bucket.call(consistency["unsupported"], "unsupported", "unsupported_boundary")
      queue_bucket.call(consistency["unknown"], "unknown", "ambiguity_or_unknown")
      entries.sort_by { |row| [row["target_id"].to_s, row["reason"].to_s, row["status"].to_s] }
    end

    def export_review_bundle(report)
      raise ArgumentError, "report must be a Hash" unless report.is_a?(Hash)

      summary = report["capability_boundary_summary"]
      summary = {} unless summary.is_a?(Hash)
      review_items = Array(report["review_queue"]).filter_map do |entry|
        next unless entry.is_a?(Hash)

        item = {
          "target_id" => entry["target_id"],
          "status" => entry["status"],
          "reason" => entry["reason"],
          "normative_approved" => false,
          "approval_cli_action" => "requires_explicit_human_ed25519_approval"
        }
        item["witness_input"] = entry["witness_input"] if entry.key?("witness_input")
        item
      end.sort_by { |row| [row["target_id"].to_s, row["reason"].to_s, row["status"].to_s] }
      {
        "schema_version" => 1,
        "kind" => "specyomi_human_review_bundle",
        "normative_approved" => false,
        "requires_human_signature" => true,
        "report_sha256" => Digest::SHA256.hexdigest(JSON.generate(report)),
        "coverage_counts" => summary["coverage_counts"],
        "unproved_boundaries" => Array(summary["unproved_boundaries"]),
        "review_items" => review_items
      }
    end

    def verify_signed_review_bundle(bundle, approval_record:, public_key:, now: Time.now.utc)
      reject = lambda do |reason|
        { "verified" => false, "normative_approved" => false, "reason" => reason }
      end
      return reject.call("review bundle must be an object") unless bundle.is_a?(Hash)
      unless bundle["kind"] == "specyomi_human_review_bundle" && bundle["schema_version"] == 1
        return reject.call("review bundle kind or schema_version is invalid")
      end

      report_sha256 = bundle["report_sha256"]
      unless report_sha256.is_a?(String) && report_sha256.match?(/\A[0-9a-f]{64}\z/)
        return reject.call("review bundle report_sha256 must be 64 lowercase hex characters")
      end
      review_items = bundle["review_items"]
      return reject.call("review bundle review_items must be an array") unless review_items.is_a?(Array)
      return reject.call("approval record must be an object") unless approval_record.is_a?(Hash)

      approver = approval_record["approver"].to_s.strip
      return reject.call("approval record has no approver") if approver.empty?
      if ApprovalCli::AUTO_APPROVERS.include?(approver.downcase)
        return reject.call("automated approver #{approver.inspect} cannot approve")
      end

      target_id = approval_record["approved_rule_id"]
      target_ids = review_items.filter_map { |item| item["target_id"] if item.is_a?(Hash) }
      if target_id.nil? || target_id.to_s.empty? || !target_ids.include?(target_id)
        return reject.call("approved_rule_id is missing from the review bundle")
      end

      subject_binding = approval_record["subject_binding"]
      unless subject_binding.is_a?(Hash) && subject_binding["report_sha256"] == report_sha256
        return reject.call("approval subject_binding report_sha256 does not match the review bundle")
      end

      verified = ApprovalCli.verify_record(
        approval_record,
        public_key: public_key,
        expected_binding: approval_record["subject_binding"],
        required_authority: ApprovalCli::REQUIRED_AUTHORITY,
        subject_scope: target_id,
        now: now
      )
      {
        "verified" => true,
        "normative_approved" => true,
        "approver" => verified["approver"],
        "approval_id" => verified["approval_id"],
        "target_id" => target_id,
        "report_sha256" => report_sha256
      }
    rescue StandardError => error
      { "verified" => false, "normative_approved" => false, "reason" => error.message }
    end

    def diff_review_bundles(previous_bundle, current_bundle)
      validate_bundle = lambda do |bundle, label|
        raise ArgumentError, "#{label} must be a Hash" unless bundle.is_a?(Hash)
        unless bundle["kind"] == "specyomi_human_review_bundle" && bundle["schema_version"] == 1
          raise ArgumentError, "#{label} kind or schema_version is invalid"
        end

        report_sha256 = bundle["report_sha256"]
        unless report_sha256.is_a?(String) && report_sha256.match?(/\A[0-9a-f]{64}\z/)
          raise ArgumentError, "#{label} report_sha256 must be 64 lowercase hex characters"
        end

        review_items = bundle["review_items"]
        unless review_items.is_a?(Array) && review_items.all? { |item| item.is_a?(Hash) }
          raise ArgumentError, "#{label} review_items must be an Array of Hashes"
        end
      end
      validate_bundle.call(previous_bundle, "previous_bundle")
      validate_bundle.call(current_bundle, "current_bundle")

      canonical = lambda do |value|
        case value
        when Hash
          value.keys.sort_by(&:to_s).to_h { |key| [key, canonical.call(value[key])] }
        when Array
          value.map { |entry| canonical.call(entry) }
        else
          value
        end
      end
      canonical_json = ->(value) { JSON.generate(canonical.call(value)) }
      key_for = ->(item) { [item["target_id"].to_s, item["reason"].to_s] }
      index_items = ->(bundle) { bundle["review_items"].to_h { |item| [key_for.call(item), item] } }

      previous_items = index_items.call(previous_bundle)
      current_items = index_items.call(current_bundle)
      added_items = (current_items.keys - previous_items.keys).sort.map { |key| current_items[key] }
      removed_items = (previous_items.keys - current_items.keys).sort.map { |key| previous_items[key] }
      changed_items = []
      unchanged_items = []
      (previous_items.keys & current_items.keys).sort.each do |key|
        previous_item = previous_items[key]
        current_item = current_items[key]
        if canonical_json.call(previous_item) == canonical_json.call(current_item)
          unchanged_items << current_item
        else
          changed_items << {
            "target_id" => key[0],
            "reason" => key[1],
            "previous" => previous_item,
            "current" => current_item
          }
        end
      end

      report_changed = previous_bundle["report_sha256"] != current_bundle["report_sha256"]
      prior_approvals_invalidated = report_changed || !added_items.empty? || !removed_items.empty? || !changed_items.empty?
      {
        "schema_version" => 1,
        "kind" => "specyomi_review_bundle_diff",
        "normative_approved" => false,
        "previous_report_sha256" => previous_bundle["report_sha256"],
        "current_report_sha256" => current_bundle["report_sha256"],
        "report_changed" => report_changed,
        "prior_approvals_invalidated" => prior_approvals_invalidated,
        "added_items" => added_items,
        "removed_items" => removed_items,
        "changed_items" => changed_items,
        "unchanged_items" => unchanged_items
      }
    end

    def audit_capability_maturity(report)
      raise ArgumentError, "report must be a Hash" unless report.is_a?(Hash)

      summary = report["capability_boundary_summary"]
      raise ArgumentError, "report capability_boundary_summary must be a Hash" unless summary.is_a?(Hash)

      proved_in_lean = Array(summary["proved_in_lean"]).map(&:to_s).uniq.sort
      matched_on_probes = Array(summary["matched_on_probes"]).map(&:to_s).uniq.sort
      unapproved_hypotheses = Array(summary["unapproved_hypotheses"]).map(&:to_s).uniq.sort
      unsupported = Array(summary["unsupported"]).map(&:to_s).uniq.sort
      unknown = Array(summary["unknown"]).map(&:to_s).uniq.sort
      unproved_boundaries = Array(summary["unproved_boundaries"]).map(&:to_s).uniq.sort
      {
        "schema_version" => 1,
        "kind" => "specyomi_capability_maturity_audit",
        "normative_approved" => false,
        "recovery_status" => report["status"].to_s,
        "proved_in_lean" => proved_in_lean,
        "matched_on_probes" => matched_on_probes,
        "unapproved_hypotheses" => unapproved_hypotheses,
        "unsupported" => unsupported,
        "unknown" => unknown,
        "has_unproved_or_unsupported" => !(unsupported.empty? && unknown.empty? && unapproved_hypotheses.empty?),
        "unproved_boundaries" => unproved_boundaries,
        "counts" => {
          "proved_in_lean_count" => proved_in_lean.length,
          "matched_on_probes_count" => matched_on_probes.length,
          "unapproved_hypotheses_count" => unapproved_hypotheses.length,
          "unsupported_count" => unsupported.length,
          "unknown_count" => unknown.length,
          "unproved_boundaries_count" => unproved_boundaries.length
        }
      }
    end

    def recovery_target_id(path, target, index)
      if target["class"] && target["method"]
        "#{path}##{target['class']}.#{target['method']}"
      elsif target["helper"]
        "#{path}##{target['helper']}"
      elsif target["expectation_id"]
        "#{path}##{target['expectation_id']}"
      else
        "#{path}#target[#{index}]"
      end
    end

    def recovery_target_category(target)
      status = target["status"].to_s
      lean_status = target["lean_status"].to_s
      category = if status.include?("unsupported")
                   :unsupported
                 elsif %w[unknown incomplete contradictory_expectations test_failed missing_example].include?(status) ||
                       %w[unknown lean_check_failed unchecked].include?(lean_status)
                   :unknown
                 else
                   :matched
                 end
      [category, status, lean_status]
    end

    def model_replay_verified?(replay, standalone_model_replay: false)
      app_replay_verified = replay.is_a?(Hash) && replay["status"] == "matched_on_probes" &&
                            replay["application_verification"] == "matched_on_probes"
      app_replay_verified || standalone_model_replay == true
    end

    def standalone_model_replay_verified?(replay)
      %w[active_record_environment active_record_models].include?(replay["boot_mode"]) &&
        Array(replay["models"]).any? &&
        Array(replay["models"]).all? do |model|
          model["status"] == "matched_on_probes" && Array(model["unsupported"]).empty? &&
            Array(model["runtime_observed_callbacks"]).empty? &&
            ActiveRecordRuleReplay.callback_probe_domains_exhaustive?(model)
        end && Array(replay["unmapped_tables"]).empty?
    end

    def cross_file_targets(tests)
      sources = tests.flat_map do |file|
        file.fetch("targets").filter_map do |target|
          next unless target["class"] && target["method"]

          [file.fetch("path"), target]
        end
      end
      groups = sources.group_by { |_path, t| [t["class"], t["method"]] }
      groups.filter_map do |(klass, method), entries|
        paths = entries.map(&:first).uniq
        next if paths.size < 2

        target = { "class" => klass, "method" => method, "normative_approved" => false }
        source_digests = entries.map do |path, _|
          file = tests.find { |row| row.fetch("path") == path }
          { "path" => path, "sha256" => file.fetch("source_digest") }
        end
        if entries.any? { |_, t| t["status"] != "candidates_generated" }
          next target.merge("status" => "incomplete", "source_paths" => paths,
                            "source_digests" => source_digests, "lean_status" => "unchecked")
        end
        rows = joint_rows(entries)
        excluded = joint_excluded_rows(entries)
        synthesize_target(target, rows).merge(
          "source_paths" => paths,
          "source_digests" => source_digests,
          "excluded_training_examples" => excluded,
          "excluded_training_examples_sha256" => Digest::SHA256.hexdigest(JSON.generate(excluded))
        )
      end
    end

    def joint_rows(entries)
      entries.flat_map do |path, t|
        t.fetch("training_examples").map.with_index do |row, i|
          id = JSON.generate([path, i, row.fetch("evidence_id")])
          row.merge("source_path" => path, "source_evidence_id" => row["evidence_id"], "evidence_id" => id)
        end
      end
    end

    def joint_excluded_rows(entries)
      entries.flat_map do |path, target|
        Array(target["excluded_training_examples"]).map.with_index do |row, index|
          id = JSON.generate([path, "excluded", index, row.fetch("evidence_id")])
          row.merge("source_path" => path, "source_evidence_id" => row["evidence_id"], "evidence_id" => id)
        end
      end
    end

    def replay_models(root)
      cli = File.expand_path("../../tools/replay_model_rules.rb", __dir__)
      out, err, status, timed_out = RSpecExpectationExtractor.capture_runtime(
        {}, RbConfig.ruby, cli, "--allow-execution", "--root", root, "--all-models", chdir: REPO_ROOT
      )
      return { "status" => "unknown", "reason" => "model replay timed out", "stdout" => out, "stderr" => err } if timed_out
      return { "status" => "unknown", "reason" => err, "exit_code" => status.exitstatus } if out.strip.empty?

      JSON.parse(out).merge("exit_code" => status.exitstatus)
    rescue JSON::ParserError
      { "status" => "unknown", "reason" => err, "exit_code" => status.exitstatus }
    end

    def test_files(root)
      Dir.glob(File.join(root, "{spec,test}", "**", "*_{spec,test}.rb")).sort
    end

    def recover_test(root, path)
      framework = path.end_with?("_spec.rb") ? "rspec" : "minitest"
      target_pairs = infer_targets("expectations" => static_expectations(path, framework))
      target_options = target_pairs.map { |klass, method| { "class" => klass, "method" => method } }
      extracted = if framework == "rspec"
                    RSpecExpectationExtractor.extract_extended_rspec(
                      spec_path: path, receiver_state: true, target_targets: target_options, repo_root: REPO_ROOT
                    )
                  else
                    RSpecExpectationExtractor.extract_minitest(
                      test_path: path, receiver_state: true, target_targets: target_options, repo_root: REPO_ROOT
                    )
                  end
      targets = target_pairs.map do |klass, method|
        recover_target(root, path, framework, klass, method, extracted: extracted)
      end
      targets.concat(recover_observations(extracted))
      targets.each { |target| target["source_digest"] = extracted["source_digest"] }
      expectations = Array(extracted["expectations"])
      failed = expectations.any? { |exp| %w[failed error].include?(exp["execution_status"]) }
      inventory_diagnostics = expectations.filter_map { |exp| inventory_diagnostic(exp) }
      runtime_passed = extracted.dig("runtime_probe", "passed") == true || extracted.dig("counts", "passed").to_i.positive?
      inventoried = !failed && runtime_passed && inventory_diagnostics.empty?
      { "path" => path.delete_prefix("#{root}/"), "framework" => framework,
        "status" => inventoried ? "inventoried" : "incomplete",
        "source_digest" => extracted["source_digest"],
        "counts" => extracted["counts"], "targets" => targets,
        "inventory_diagnostics" => inventory_diagnostics }
    rescue StandardError => e
      { "path" => path.delete_prefix("#{root}/"), "framework" => framework,
        "status" => "unknown", "exception" => e.class.name, "source_digest" => nil, "targets" => [] }
    end

    def inventory_diagnostic(expectation)
      extraction = expectation["extraction_status"]
      source_digest = expectation["source_digest"]
      trace_digest = expectation["runtime_trace_digest"]
      digests_valid = [source_digest, trace_digest].all? do |digest|
        digest.is_a?(String) && /\A[0-9a-f]{64}\z/.match?(digest)
      end
      runtime_confirmed = digests_valid && expectation["observation_status"] == "observed" &&
                          expectation["runtime_match_status"] == "matched" &&
                          Array(expectation["runtime_evidence"]).any? do |event|
                            event.is_a?(Hash) && event["expectation_id"] == expectation["expectation_id"] &&
                              event["source_digest"] == source_digest && event["trace_digest"] == trace_digest
                          end
      runtime_resolved = extraction == "unsupported_expected_expression" &&
                         expectation["execution_status"] == "passed" &&
                         expectation["runtime_expected_value_status"] == "observed" &&
                         runtime_confirmed
      return if extraction == "extracted" && expectation["execution_status"] == "passed" && runtime_confirmed
      return if runtime_resolved

      { "expectation_id" => expectation["expectation_id"],
        "extraction_status" => extraction || "missing",
        "execution_status" => expectation["execution_status"],
        "observation_status" => expectation["observation_status"],
        "runtime_match_status" => expectation["runtime_match_status"],
        "matcher" => expectation.dig("matcher", "name"),
        "reason" => expectation["unsupported_reason"] ||
                    "runtime evidence is missing or not bound to the extracted source and trace" }
    end

    def static_expectations(path, framework)
      source = File.binread(path).force_encoding("utf-8")
      parsed = Prism.parse(source)
      raise "Parse error in #{path}: #{parsed.errors.map(&:message).join('; ')}" unless parsed.errors.empty?

      digest = Digest::SHA256.hexdigest(source)
      visitor = if framework == "rspec"
                  RSpecExpectationExtractor::ExtendedRSpecVisitor.new(
                    path, digest, RSpecExpectationExtractor.current_revision(REPO_ROOT)
                  )
                else
                  RSpecExpectationExtractor::MinitestVisitor.new(
                    path, digest, RSpecExpectationExtractor.current_revision(REPO_ROOT), program: parsed.value
                  )
                end
      parsed.value.accept(visitor)
      visitor.resolve_shared_example_setup! if visitor.respond_to?(:resolve_shared_example_setup!)
      visitor.expectations
    end

    def infer_targets(extracted)
      Array(extracted["expectations"]).filter_map do |exp|
        operation = exp["block_target"] || exp["operation"] || {}
        receiver = operation["receiver"]
        method = operation["method"]
        if !(receiver.is_a?(String) && method.is_a?(String)) && operation["raw"].is_a?(String)
          receiver, method = operation["raw"].split("(", 2).first.to_s.split(".", 2)
        end
        next unless receiver.is_a?(String) && receiver.match?(TARGET) && method.is_a?(String) && method.match?(/\A\w+[?!]?\z/)

        [receiver, method]
      end.uniq
    end

    def recover_observations(extracted)
      failed = Array(extracted["expectations"]).any? { |exp| %w[failed error].include?(exp["execution_status"]) }
      rows = observation_rows(extracted)
      return [] if rows.empty? && !failed

      rows.group_by { |row| row["helper"] }.map do |helper, helper_rows|
        target = { "helper" => helper, "kind" => "observation" }
        next target.merge("status" => "test_failed", "training_examples" => []) if failed

        training = helper_rows.map { |row| row.reject { |key, _| key == "helper" } }
        domain = "lookup"
        family = FAMILIES[domain]
        next target.merge("status" => "unsupported_input", "domain" => domain, "training_examples" => training) unless family

        artifact = family.synthesize(training, domain, target)
        lean_status = "unchecked"
        if artifact["status"] == "candidates_generated"
          source = family.lean_source(artifact)
          lean_check = check_lean_source(source)
          lean_status = lean_check.fetch("status")
        end
        distinguished = family.respond_to?(:distinguish) ? family.distinguish(artifact) : nil
        target.merge("status" => artifact["status"], "domain" => domain, "training_examples" => training,
                     "surviving_candidate_ids" => artifact["surviving_candidate_ids"],
                     "normative_approved" => false, "lean_status" => lean_status,
                     "lean_check" => (lean_check if artifact["status"] == "candidates_generated"),
                     "distinction" => distinguished)
      end
    end

    def prefix_key(prefix)
      Digest::SHA256.hexdigest(JSON.generate(prefix))
    end

    def strict_output?(exp)
      name = exp.dig("matcher", "name")
      return false unless EXACT_OUTPUT_MATCHERS.include?(name)
      return false if name == "refute_nil"
      return true unless %w[assert refute assert_true].include?(name)

      Array(exp["runtime_evidence"]).all? do |event|
        event["target_serializable"] && [true, false].include?(event["observed_value"])
      end
    end

    def prefix_rows(extracted, klass, method)
      Array(extracted["expectations"]).filter_map do |exp|
        operation = exp["operation"] || {}
        next unless operation["receiver"] == klass && operation["method"] == method
        next unless exp["extraction_status"] == "extracted"
        next unless exp["execution_status"] == "passed" && Array(exp["stubs_and_mocks"]).empty?
        next if exp["hypothesis_only"]
        next unless strict_output?(exp) && exp.dig("matcher", "polarity") != "not_to"

        output = exp["observed_value"]
        next unless LookupRules.serializable?(output)

        prefix = Array(exp["scenario_prefix"]).map { |entry| entry["excerpt"] }
        prefix = Array(exp["setup"]).map { |entry| entry["excerpt"] }.compact if prefix.empty?
        { "input" => [prefix_key(prefix + [operation["raw"] || "#{klass}.#{method}"])], "output" => output,
          "operator" => "==", "polarity" => "to", "evidence_id" => exp["expectation_id"] }
      end
    end

    def observation_rows(extracted)
      Array(extracted["expectations"]).filter_map do |exp|
        static_value = exp["extraction_status"] == "extracted"
        runtime_value = exp["extraction_status"] == "unsupported_expected_expression" &&
                        exp["runtime_expected_value_status"] == "observed" &&
                        exp["runtime_match_status"] == "matched"
        next unless static_value || runtime_value
        next unless exp["execution_status"] == "passed" && Array(exp["stubs_and_mocks"]).empty?
        next if exp["hypothesis_only"]

        helper = observation_helper(exp)
        next unless helper
        next if exp["observation_kind"] == "script_exit_inference"

        expected = static_value ? exp["expected_value"] : exp["runtime_expected_value"]
        observed = exp["observed_value"]
        message_pattern = exp["expected_exception_message_pattern"] || exp["runtime_expected_exception_message_pattern"]
        output = if helper == "assert_raises" && message_pattern
                   { "exception_classes" => (expected.is_a?(Array) ? expected : [expected]),
                     "message_pattern" => message_pattern }
                 else
                   expected
                 end
        consistent = if helper == "assert_raises"
                       expected_classes = expected.is_a?(Array) ? expected : [expected]
                       expected_classes.any? && expected_classes.all? { |name| name.is_a?(String) && !name.empty? } &&
                         observed.is_a?(String) && !observed.empty?
                     else
                       expected == observed
                     end
        next unless LookupRules.serializable?(output) && consistent

        prefix = Array(exp["scenario_prefix"]).map { |entry| entry["excerpt"] }
        prefix = Array(exp["setup"]).map { |entry| entry["excerpt"] } if prefix.empty?
        invocation = exp["observed_invocation"]
        invocation_args = invocation.is_a?(Hash) ? invocation["args"] : nil
        input = if helper == "assert_raises" && invocation_args.is_a?(Array) &&
                   invocation_args.all? { |value| LookupRules.serializable?(value) } &&
                   invocation_args.to_json.bytesize <= 1024 # ponytail: Lean decide timeouts above ~1KB keys; hash keys if larger payloads must stay addressable
                  invocation_args
                else
                  [prefix_key(prefix + [exp.dig("operation", "raw") || helper])]
                end
        row = { "helper" => helper, "input" => input, "output" => output,
          "expectation_value_source" => static_value ? "static_extraction" : "runtime_assertion_argument",
          "operator" => "==", "polarity" => "to", "evidence_id" => exp["expectation_id"] }
        row["invocation_target"] = { "class" => invocation["class"], "method" => invocation["method"] } if invocation.is_a?(Hash)
        row
      end
    end

    def observation_helper(exp)
      operation = exp["operation"] || {}
      matcher = exp.dig("matcher", "name")
      return "expect_response" if matcher == "expect_response"
      return "status_check" if matcher == "unless_equal"
      return "unless_truthy" if matcher == "unless_truthy"
      return "assert_raises" if matcher == "assert_raises"
      return if operation["receiver"]

      raw = operation["raw"].to_s
      return raw if raw.match?(/\A[a-z_]\w*[?!]?\z/) && %w[eq eql be equal == assert_equal assert_eq assert_nil].include?(matcher)

      nil
    end

    def include_classified_row?(row)
      return false unless row.is_a?(Hash)

      row.keys.any? { |key| key.start_with?("include_") } || row.key?("members") || row["substring"] || row["exclude_substring"]
    end

    def dropped_passed_include_rows?(target_expectations, rows)
      row_ids = Array(rows).map { |row| row["evidence_id"] }
      Array(target_expectations).any? do |exp|
        matcher = exp["matcher"] || {}
        exp["execution_status"] == "passed" && %w[include assert_includes].include?(matcher["name"]) &&
          matcher["polarity"] == "to" && !row_ids.include?(exp["expectation_id"])
      end
    end

    def recover_target(root, path, framework, klass, method, extracted: nil)
      extracted ||= if framework == "rspec"
                    RSpecExpectationExtractor.extract_extended_rspec(
                      spec_path: path, receiver_state: true, target_class: klass, target_method: method, repo_root: REPO_ROOT
                    )
                  else
                    RSpecExpectationExtractor.extract_minitest(
                      test_path: path, receiver_state: true, target_class: klass, target_method: method, repo_root: REPO_ROOT
                    )
                  end
      target = { "class" => klass, "method" => method, "normative_approved" => false }
      target_expectations = Array(extracted["expectations"]).select do |exp|
        operation = exp.dig("block_target") || exp.dig("operation") || {}
        operation["receiver"] == klass && operation["method"] == method
      end
      failed = Array(extracted["expectations"]).any? do |exp|
        operation = exp["block_target"] || exp["operation"] || {}
        operation["receiver"] == klass && operation["method"] == method &&
          %w[failed error].include?(exp["execution_status"])
      end
      if failed
        failures = target_expectations.select { |exp| %w[failed error].include?(exp["execution_status"]) }.map do |exp|
          {
            "expectation_id" => exp["expectation_id"],
            "execution_status" => exp["execution_status"],
            "extraction_status" => exp["extraction_status"],
            "runtime_match_status" => exp["runtime_match_status"],
            "matcher" => exp["matcher"],
            "runtime_evidence" => Array(exp["runtime_evidence"])
          }
        end
        return target.merge("status" => "test_failed", "reason" => "target_expectation_failed",
                            "execution_failures" => failures, "extraction_counts" => extracted["counts"],
                            "runtime_probe" => extracted["runtime_probe"], "training_examples" => [])
      end

      rows = training_rows(extracted, klass, method)
      if dropped_passed_include_rows?(target_expectations, rows)
        return target.merge("status" => "missing_example", "reason" => "dropped_include_expectation",
                            "training_examples" => rows, "normative_approved" => false)
      end
      transitions = target_expectations.flat_map { |exp| Array(exp["runtime_evidence"]) }
                                       .select { |e| e.dig("sample", "transition") }
      if transitions.any? && (rows.size != transitions.size || !rows.all? { |row| row["receiver_state"] })
        return target.merge("status" => "unsupported_input", "reason" => "incomplete_transition", "training_examples" => [])
      end
      rows = prefix_rows(extracted, klass, method) if rows.empty?
      if rows.empty?
        diagnostics = target_expectations.map do |exp|
          {
            "expectation_id" => exp["expectation_id"],
            "extraction_status" => exp["extraction_status"],
            "execution_status" => exp["execution_status"],
            "runtime_match_status" => exp["runtime_match_status"],
            "matcher" => exp["matcher"],
            "runtime_evidence_count" => Array(exp["runtime_evidence"]).length,
            "unsupported_reason" => exp["unsupported_reason"]
          }
        end
        reason = if target_expectations.empty?
                   "no_expectation_for_target"
                 else
                   "no_supported_runtime_confirmed_expectation"
                 end
        return target.merge("status" => "missing_example", "reason" => reason,
                            "extraction_counts" => extracted["counts"],
                            "runtime_probe" => extracted["runtime_probe"],
                            "expectation_diagnostics" => diagnostics, "training_examples" => [])
      end

      synthesize_target(target, rows)
    end

    def normalize_rows(rows)
      return rows unless rows.any? { |row| row["constraint"] == "contain_exactly" }

      rows.map do |row|
        next row if row["constraint"] || row["operator"] != "=="

        row.merge("constraint" => "eq", "members" => row["output"])
      end
    end

    def synthesize_target(target, rows)
      rows = normalize_rows(rows)
      parity_rows = rows.select { |row| %w[odd even].include?(row["output"]) }
      pinned_rows = rows.select { |row| row["output"].is_a?(Integer) && row["operator"] == "==" }
      if parity_rows.any? && pinned_rows.any?
        if IntegerParity.pinned_conflict?(parity_rows, pinned_rows)
          return target.merge("status" => "contradictory_expectations", "training_examples" => rows,
                              "normative_approved" => false)
        end

        rows -= parity_rows
        parity_rows = []
      end
      prefix_rows = rows.select { |row| row["affix"] }
      pinned_strings = rows.select { |row| row["output"].is_a?(String) && row["operator"] == "==" && !row["affix"] }
      if prefix_rows.any? && pinned_strings.any?
        conflict = prefix_rows.any? do |prefix|
          pinned_strings.any? do |pinned|
            pinned["input"] == prefix["input"] && !PrefixRules.accepts?(prefix["affix"], prefix["needle"], pinned["output"])
          end
        end
        return target.merge("status" => "contradictory_expectations", "training_examples" => rows,
                            "normative_approved" => false) if conflict

        rows -= prefix_rows
      end
      substring_rows = rows.select { |row| row["substring"] }
      pinned_substr = rows.select { |row| row["output"].is_a?(String) && row["operator"] == "==" && !row["affix"] && !row["substring"] }
      if substring_rows.any? && pinned_substr.any?
        conflict = substring_rows.any? do |substr|
          pinned_substr.any? do |pinned|
            pinned["input"] == substr["input"] && !SubstringRules.accepts?(substr["needle"], pinned["output"])
          end
        end
        return target.merge("status" => "contradictory_expectations", "training_examples" => rows,
                            "normative_approved" => false) if conflict

        rows -= substring_rows
      end
      domain = if rows.any? { |row| row["receiver_state"] }
                 "transition"
               elsif rows.any? && rows.all? { |row| row["contain_odd_even"] }
                 "contain_odd_even"
               elsif rows.any? && rows.all? { |row| row["contain_odd_positive"] }
                 "contain_odd_positive"
               elsif rows.any? && rows.all? { |row| row["contain_odd_odd"] }
                 "contain_odd_odd"
               elsif rows.any? && rows.all? { |row| row["contain_even_even"] }
                 "contain_even_even"
               elsif rows.any? && rows.all? { |row| row["contain_positive_negative"] }
                 "contain_positive_negative"
               elsif rows.any? && rows.all? { |row| row["contain_positive_positive"] }
                 "contain_positive_positive"
               elsif rows.any? && rows.all? { |row| row["contain_negative_negative"] }
                 "contain_negative_negative"
               elsif rows.any? && rows.all? { |row| row["contain_zero_zero"] }
                 "contain_zero_zero"
               elsif rows.any? && rows.all? { |row| row["contain_positive_zero"] }
                 "contain_positive_zero"
               elsif rows.any? && rows.all? { |row| row["contain_negative_zero"] }
                 "contain_negative_zero"
               elsif rows.any? && rows.all? { |row| row["contain_odd_zero"] }
                 "contain_odd_zero"
               elsif rows.any? && rows.all? { |row| row["contain_even_zero"] }
                 "contain_even_zero"
               elsif rows.any? && rows.all? { |row| row["contain_literal_even"] }
                 "contain_literal_even"
               elsif rows.any? && rows.all? { |row| row["contain_literal_zero"] }
                 "contain_literal_zero"
               elsif rows.any? && rows.all? { |row| row["contain_literal_odd"] }
                 "contain_literal_odd"
               elsif rows.any? && rows.all? { |row| row["contain_literal_positive"] }
                 "contain_literal_positive"
               elsif rows.any? && rows.all? { |row| row["contain_literal_negative"] }
                 "contain_literal_negative"
               elsif rows.any? && rows.all? { |row| row["contain_literal_nil"] }
                 "contain_literal_nil"
               elsif rows.any? && rows.all? { |row| row["contain_nil_be_nil"] }
                 "contain_nil_be_nil"
               elsif rows.any? && rows.all? { |row| row["contain_be_nil_be_nil"] }
                 "contain_be_nil_be_nil"
               elsif rows.any? && rows.all? { |row| row["contain_literal_falsey"] }
                 "contain_literal_falsey"
               elsif rows.any? && rows.all? { |row| row["contain_false_falsey"] }
                 "contain_false_falsey"
               elsif rows.any? && rows.all? { |row| row["contain_false_nil"] }
                 "contain_false_nil"
               elsif rows.any? && rows.all? { |row| row["contain_true_nil"] }
                 "contain_true_nil"
               elsif rows.any? && rows.all? { |row| row["contain_true_falsey"] }
                 "contain_true_falsey"
               elsif rows.any? && rows.all? { |row| row["contain_true_truthy"] }
                 "contain_true_truthy"
               elsif rows.any? && rows.all? { |row| row["contain_nil_truthy"] }
                 "contain_nil_truthy"
               elsif rows.any? && rows.all? { |row| row["contain_false_truthy"] }
                 "contain_false_truthy"
               elsif rows.any? && rows.all? { |row| row["contain_truthy_falsey"] }
                 "contain_truthy_falsey"
               elsif rows.any? && rows.all? { |row| row["contain_truthy_truthy"] }
                 "contain_truthy_truthy"
               elsif rows.any? && rows.all? { |row| row["contain_be_nil_truthy"] }
                 "contain_be_nil_truthy"
               elsif rows.any? && rows.all? { |row| row["contain_nil_falsey"] }
                 "contain_nil_falsey"
               elsif rows.any? && rows.all? { |row| row["contain_be_nil_falsey"] }
                 "contain_be_nil_falsey"
               elsif rows.any? && rows.all? { |row| row["contain_falsey_falsey"] }
                 "contain_falsey_falsey"
               elsif rows.any? && rows.all? { |row| row["contain_literal_truthy"] }
                 "contain_literal_truthy"
               elsif rows.any? && rows.all? { |row| row["be_nil"] }
                 "nil"
               elsif rows.any? && rows.all? { |row| row["have_attributes"] }
                 "have_attributes"
               elsif rows.any? && rows.all? { |row| row["non_nil"] }
                 "non_nil"
               elsif rows.any? && rows.all? { |row| row["truthy"] }
                 "truthy"
               elsif rows.any? && rows.all? { |row| row["empty"] }
                 "empty"
               elsif rows.any? && rows.all? { |row| row["frozen"] }
                 "frozen"
               elsif rows.any? && rows.all? { |row| row["exist"] }
                 "exist"
               elsif rows.any? && rows.all? { |row| row["instance_of"] }
                 "instance_of"
               elsif rows.any? && rows.all? { |row| row["kind_of"] }
                 "kind_of"
               elsif rows.any? && rows.all? { |row| row["cover"] }
                 "cover"
               elsif rows.any? && rows.all? { |row| row["respond_to"] }
                 "respond_to"
               elsif rows.any? && rows.all? { |row| row["be_falsey"] }
                 "falsey"
               elsif rows.any? { |row| row["constraint"] == "contain_exactly" }
                 "collection"
               elsif rows.any? && rows.all? { |row| row["include_odd"] }
                 "include_odd"
               elsif rows.any? && rows.all? { |row| row["include_odd_even"] }
                 "include_odd_even"
               elsif rows.any? && rows.all? { |row| row["include_positive_negative"] }
                 "include_positive_negative"
               elsif rows.any? && rows.all? { |row| row["include_false_nil"] }
                 "include_false_nil"
               elsif rows.any? && rows.all? { |row| row["include_false_nil_literals"] }
                 "include_false_nil_literals"
               elsif rows.any? && rows.all? { |row| row["include_true_nil"] }
                 "include_true_nil"
               elsif rows.any? && rows.all? { |row| row["include_true_nil_literals"] }
                 "include_true_nil_literals"
               elsif rows.any? && rows.all? { |row| row["include_true_false"] }
                 "include_true_false"
               elsif rows.any? && rows.all? { |row| row["include_true_falsey"] }
                 "include_true_falsey"
               elsif rows.any? && rows.all? { |row| row["include_nil_truthy"] }
                 "include_nil_truthy"
               elsif rows.any? && rows.all? { |row| row["include_false_truthy"] }
                 "include_false_truthy"
               elsif rows.any? && rows.all? { |row| row["include_truthy_falsey"] }
                 "include_truthy_falsey"
               elsif rows.any? && rows.all? { |row| row["include_be_nil_truthy"] }
                 "include_be_nil_truthy"
               elsif rows.any? && rows.all? { |row| row["include_literal_nil"] }
                 "include_literal_nil"
               elsif rows.any? && rows.all? { |row| row["include_literal_falsey"] }
                 "include_literal_falsey"
               elsif rows.any? && rows.all? { |row| row["include_literal_nil_literals"] }
                 "include_literal_nil_literals"
               elsif rows.any? && rows.all? { |row| row["include_literal_false_literals"] }
                 "include_literal_false_literals"
               elsif rows.any? && rows.all? { |row| row["include_literal_true_literals"] }
                 "include_literal_true_literals"
               elsif rows.any? && rows.all? { |row| row["include_literal_string"] }
                 "include_literal_string"
               elsif rows.any? && rows.all? { |row| row["include_literal_strings"] }
                 "include_literal_strings"
               elsif rows.any? && rows.all? { |row| row["include_literal_int_string"] }
                 "include_literal_int_string"
               elsif rows.any? && rows.all? { |row| row["include_literal_symbol"] }
                 "include_literal_symbol"
               elsif rows.any? && rows.all? { |row| row["include_literal_symbols"] }
                 "include_literal_symbols"
               elsif rows.any? && rows.all? { |row| row["include_literal_int_symbol"] }
                 "include_literal_int_symbol"
               elsif rows.any? && rows.all? { |row| row["include_literal_str_symbol"] }
                 "include_literal_str_symbol"
               elsif rows.any? && rows.all? { |row| row["include_literal_true_string"] }
                 "include_literal_true_string"
               elsif rows.any? && rows.all? { |row| row["include_literal_false_string"] }
                 "include_literal_false_string"
               elsif rows.any? && rows.all? { |row| row["include_literal_nil_string"] }
                 "include_literal_nil_string"
               elsif rows.any? && rows.all? { |row| row["include_literal_true_symbol"] }
                 "include_literal_true_symbol"
               elsif rows.any? && rows.all? { |row| row["include_literal_false_symbol"] }
                 "include_literal_false_symbol"
               elsif rows.any? && rows.all? { |row| row["include_literal_nil_symbol"] }
                 "include_literal_nil_symbol"
               elsif rows.any? && rows.all? { |row| row["include_literal_true"] }
                 "include_literal_true"
               elsif rows.any? && rows.all? { |row| row["include_literal_false"] }
                 "include_literal_false"
               elsif rows.any? && rows.all? { |row| row["include_nil_literal"] }
                 "include_nil_literal"
               elsif rows.any? && rows.all? { |row| row["include_odd_zero"] }
                 "include_odd_zero"
               elsif rows.any? && rows.all? { |row| row["include_positive_zero"] }
                 "include_positive_zero"
               elsif rows.any? && rows.all? { |row| row["include_negative_zero"] }
                 "include_negative_zero"
               elsif rows.any? && rows.all? { |row| row["include_positive_negative_zero"] }
                 "include_positive_negative_zero"
               elsif rows.any? && rows.all? { |row| row["include_odd_even_zero"] }
                 "include_odd_even_zero"
               elsif rows.any? && rows.all? { |row| row["include_odd_positive_zero"] }
                 "include_odd_positive_zero"
               elsif rows.any? && rows.all? { |row| row["include_odd_negative_zero"] }
                 "include_odd_negative_zero"
               elsif rows.any? && rows.all? { |row| row["include_even_positive_zero"] }
                 "include_even_positive_zero"
               elsif rows.any? && rows.all? { |row| row["include_even_negative_zero"] }
                 "include_even_negative_zero"
               elsif rows.any? && rows.all? { |row| row["include_odd_even_positive"] }
                 "include_odd_even_positive"
               elsif rows.any? && rows.all? { |row| row["include_odd_even_negative"] }
                 "include_odd_even_negative"
               elsif rows.any? && rows.all? { |row| row["include_odd_positive_negative"] }
                 "include_odd_positive_negative"
               elsif rows.any? && rows.all? { |row| row["include_even_positive_negative"] }
                 "include_even_positive_negative"
               elsif rows.any? && rows.all? { |row| row["include_even"] }
                 "include_even"
               elsif rows.any? && rows.all? { |row| row["include_positive"] }
                 "include_positive"
               elsif rows.any? && rows.all? { |row| row["include_negative"] }
                 "include_negative"
               elsif rows.any? && rows.all? { |row| row["include_zero"] }
                 "include_zero"
               elsif rows.any? && rows.all? { |row| row["all_odd"] }
                 "all_odd"
               elsif rows.any? && rows.all? { |row| row["all_even"] }
                 "all_even"
               elsif rows.any? && rows.all? { |row| row["all_positive"] }
                 "all_positive"
               elsif rows.any? && rows.all? { |row| row["all_negative"] }
                 "all_negative"
               elsif rows.any? && rows.all? { |row| row["all_zero"] }
                 "all_zero"
               elsif rows.any? && rows.all? { |row| row["exclude_negative"] }
                 "exclude_negative"
               elsif rows.any? && rows.all? { |row| row["exclude_positive"] }
                 "exclude_positive"
               elsif rows.any? && rows.all? { |row| row["exclude_even"] }
                 "exclude_even"
               elsif rows.any? && rows.all? { |row| row["exclude_zero"] }
                 "exclude_zero"
               elsif rows.any? && rows.all? { |row| row["exclude_odd"] }
                 "exclude_odd"
               elsif rows.any? && rows.all? { |row| row["exclude_odd_even"] }
                 "exclude_odd_even"
               elsif rows.any? && rows.all? { |row| row["exclude_positive_negative"] }
                 "exclude_positive_negative"
               elsif rows.any? && rows.all? { |row| row["exclude_even_zero"] }
                 "exclude_even_zero"
               elsif rows.any? && rows.all? { |row| row["exclude_odd_zero"] }
                 "exclude_odd_zero"
               elsif rows.any? && rows.all? { |row| row["exclude_positive_zero"] }
                 "exclude_positive_zero"
               elsif rows.any? && rows.all? { |row| row["exclude_negative_zero"] }
                 "exclude_negative_zero"
               elsif rows.any? && rows.all? { |row| row["exclude_odd_positive"] }
                 "exclude_odd_positive"
               elsif rows.any? && rows.all? { |row| row["exclude_odd_negative"] }
                 "exclude_odd_negative"
               elsif rows.any? && rows.all? { |row| row["exclude_even_positive"] }
                 "exclude_even_positive"
               elsif rows.any? && rows.all? { |row| row["exclude_even_negative"] }
                 "exclude_even_negative"
               elsif rows.any? && rows.all? { |row| %w[odd even].include?(row["output"]) }
                 "parity"
               elsif rows.any? && rows.all? { |row| row["members"] && row["observed"].is_a?(Array) && !row["constraint"] }
                 "include"
               elsif rows.any? && rows.all? { |row| row["affix"] && !row["exclude_prefix"] }
                 "prefix"
               elsif rows.any? && rows.all? { |row| row["exclude_prefix"] }
                 "exclude_prefix"
               elsif rows.any? && rows.all? { |row| row.key?("keys") || row.key?("pairs") || row.key?("values") }
                 "hash_keys"
               elsif rows.any? && rows.all? { |row| row["substring"] }
                 "substring"
               elsif rows.any? && rows.all? { |row| row["exclude_substring"] }
                 "exclude_substring"
               elsif rows.any? && rows.all? { |row| row["excluded"] }
                 "exclude"
               elsif rows.all? { |row| Array(row["input"]).any?(String) && row["operator"] == "==" }
                 "lookup"
               else
                 choose_domain(rows)
               end
      if %w[lookup polynomial unsupported].include?(domain) && rows.any? { |row| include_classified_row?(row) }
        return target.merge("status" => "missing_example", "reason" => "uncombined_include_expectations",
                            "training_examples" => rows, "normative_approved" => false)
      end
      family = FAMILIES[domain]
      return target.merge("status" => "unsupported_input", "domain" => domain, "training_examples" => rows) unless family

      if domain == "bounds"
        bound_rows, excluded_rows = rows.partition do |row|
          %w[< <= > >= == !=].include?(row["operator"]) && row["output"].is_a?(Integer)
        end
        excluded_training_examples = excluded_rows.map do |row|
          row.merge("exclusion_reason" => "not_an_integer_comparison_observation")
        end
      else
        bound_rows = rows
        excluded_training_examples = []
      end
      artifact = family.synthesize(bound_rows, domain, target)
      output_interpretation = rows.any? { |row| row["output_interpretation"] == "stdout_stderr_side_effect" }
      if output_interpretation
        artifact["output_interpretation"] = "stdout_stderr_side_effect"
        artifact.fetch("candidates", []).each do |candidate|
          candidate["output_interpretation"] = "stdout_stderr_side_effect"
          candidate.fetch("table", []).each { |entry| entry["output_interpretation"] = "stdout_stderr_side_effect" }
        end
        artifact.fetch("table", []).each { |entry| entry["output_interpretation"] = "stdout_stderr_side_effect" }
      end
      if domain == "bounds"
        artifact = IntegerBounds.refine_with_parity(artifact, parity_rows)
      end
      lean_status = "unchecked"
      if artifact["status"] == "candidates_generated"
        source = family.lean_source(artifact)
        lean_check = check_lean_source(source)
        lean_status = lean_check.fetch("status")
      end
      if domain == "transition" && artifact["status"] == "candidates_generated"
        step_verification = TransitionRules.verify_recorded_steps(artifact)
        component_verification = TransitionRules.verify_component_evaluators(artifact)
        lean_status = "lean_checked" if lean_status == "lean_checked" && step_verification["status"] == "lean_checked"
        lean_status = "lean_check_failed" if lean_status == "lean_checked" && step_verification["status"] != "lean_checked"
        lean_status = "lean_check_failed" if lean_status == "lean_checked" && component_verification["status"] != "lean_checked"
      end
      distinguished = family.respond_to?(:distinguish) ? family.distinguish(artifact) : nil
      result = target.merge("status" => artifact["status"], "domain" => domain, "training_examples" => bound_rows,
                   "excluded_training_examples" => excluded_training_examples,
                   "excluded_training_examples_sha256" => Digest::SHA256.hexdigest(JSON.generate(excluded_training_examples)),
                   "candidate_set_sha256" => Digest::SHA256.hexdigest(JSON.generate(artifact)),
                   "surviving_candidate_ids" => artifact["surviving_candidate_ids"],
                   "normative_approved" => false, "lean_status" => lean_status,
                   "lean_check" => (lean_check if artifact["status"] == "candidates_generated"),
                   "distinction" => distinguished).merge(artifact.slice("contradiction_subset", "candidates", "state_fields", "components", "search_scope", "output_interpretation"))
      result["recorded_step_verification"] = step_verification if domain == "transition"
      result["component_evaluator_verification"] = component_verification if domain == "transition" && artifact["status"] == "candidates_generated"
      if artifact["status"] == "contradictory_expectations"
        result["conflict_proof"] = prove_conflict(artifact.fetch("contradiction_subset"))
      end
      result
    end

    def prove_conflict(rows)
      unsupported = { "status" => "unsupported" }
      return unsupported unless rows.size >= 2 && rows.map { |row| row["input"] }.uniq.one?
      return unsupported unless rows.all? { |row| row["polarity"] == "to" && !row["constraint"] }

      numeric = rows.all? { |row| row["output"].is_a?(Integer) && IntegerBounds::LEAN.key?(row["operator"]) }
      unless numeric
        return unsupported unless rows.all? { |row| row["operator"] == "==" && PredicateRules.type(row["output"]) }
      end
      hypotheses = rows.map.with_index do |row, i|
        operator = IntegerBounds::LEAN.fetch(row.fetch("operator"))
        value = numeric ? row.fetch("output") : JSON.generate(row.fetch("output"))
        "(h#{i} : value #{operator} #{PredicateRules.literal(value)})"
      end
      source = <<~LEAN
        theorem no_joint_output (value : #{numeric ? "Int" : "String"})
            #{hypotheses.join("\n    ")} : False := by
          #{numeric ? "omega" : "grind"}
        #print axioms no_joint_output
      LEAN
      stdout, stderr, status, timed_out = RSpecExpectationExtractor.capture_runtime(
        {}, "lean", "--stdin", stdin_data: source, chdir: REPO_ROOT
      )
      diagnostic = stdout + stderr
      return { "status" => "unknown", "reason" => "conflict proof timed out", "input" => rows.first["input"],
               "output_encoding" => numeric ? "Int" : "JSON scalar", "lean_source" => source,
               "lean_sha256" => Digest::SHA256.hexdigest(source), "diagnostic" => diagnostic,
               "evidence_ids" => rows.map { |row| row.fetch("evidence_id") }, "timed_out" => true } if timed_out
      audited = diagnostic.match?(/'no_joint_output' (?:depends on axioms:|does not depend on any axioms)/)
      axioms = diagnostic.scan(/depends on axioms:\s*\[([^\]]*)\]/).flatten.flat_map { |names| names.split(",").map(&:strip) }
      proved = status.success? && audited && (axioms - %w[propext Classical.choice Quot.sound]).empty?
      { "status" => proved ? "lean_refuted" : "unknown", "input" => rows.first["input"],
        "output_encoding" => numeric ? "Int" : "JSON scalar", "lean_source" => source,
        "lean_sha256" => Digest::SHA256.hexdigest(source), "diagnostic" => diagnostic,
        "evidence_ids" => rows.map { |row| row.fetch("evidence_id") }, "exit_code" => status.exitstatus }
    end

    def choose_domain(rows)
      return "bounds" if rows.any? { |row| row["operator"] && row["operator"] != "==" }
      predicate_inputs = rows.all? do |row|
        Array(row["input"]).all? { |value| value.is_a?(Integer) || value.is_a?(String) || [true, false].include?(value) }
      end
      return "predicate" if predicate_inputs && rows.all? { |row| [true, false].include?(row["output"]) }
      return "polynomial" if rows.all? { |row| row["output"].is_a?(Integer) && Array(row["input"]).all?(Integer) }
      return "lookup" if rows.all? { |row| LookupRules.serializable?(row["output"]) && Array(row["input"]).all? { |value| LookupRules.serializable?(value) } }

      "unsupported"
    end

    def equality_sample(event, polarity)
      sample = event.fetch("sample")
      expected = sample.fetch("expected")
      observed = event.fetch("observed_value")
      return unless event["target_serializable"] && LookupRules.serializable?(expected)
      return unless sample.fetch("args").all? { |value| LookupRules.serializable?(value) }

      operator = "=="
      if polarity == "not_to"
        return if observed.eql?(expected)
        if expected.is_a?(Integer) && observed.is_a?(Integer)
          operator = "!="
        elsif [true, false].include?(expected) && [true, false].include?(observed)
          expected = !expected
        else
          return
        end
      elsif !observed.eql?(expected)
        return
      end
      if (transition = sample["transition"])
        return unless operator == "==" && transition["before"] && transition["after"]

        output = { "return_value" => observed, "next_state" => transition["after"] }
        return { "input" => [transition["before"], *sample.fetch("args")], "output" => output,
                 "receiver_state" => true, "operator" => "==", "polarity" => "to",
                 "evidence_id" => event.fetch("execution_id") }
      end
      { "input" => sample.fetch("args"), "output" => expected, "observed" => observed,
        "operator" => operator, "polarity" => "to", "evidence_id" => event.fetch("execution_id") }
    end

    def literal_match_substring(pattern)
      return unless pattern.is_a?(String) && pattern.start_with?("/") && pattern.end_with?("/")

      needle = pattern[1...-1]
      return if needle.empty? || needle.match?(/[\\.^$|?*+(){}\[\]#\/]/)

      needle
    end

    def training_rows(extracted, klass, method)
      rows = Array(extracted["expectations"]).flat_map do |exp|
        output_block = %w[assert_output assert_silent].include?(exp.dig("matcher", "name"))
        operation = (output_block ? exp["block_target"] : nil) || exp["operation"] || {}
        next [] unless operation["receiver"] == klass && operation["method"] == method
        next [] unless %w[extracted unsupported_input unsupported_expected_expression].include?(exp["extraction_status"])
        next [] unless exp["execution_status"] == "passed" && Array(exp["stubs_and_mocks"]).empty?
        next [] if exp["hypothesis_only"]

        matcher = exp["matcher"] || {}
        events = Array(exp["runtime_evidence"])
        next [] if events.empty? || events.any? { |event| event["outcome"] != "passed" }

        if output_block
          input_samples = events.map { |event| event.dig("sample", "args") }
          next [] unless input_samples.all? { |input| input.is_a?(Array) && input.all? { |value| LookupRules.serializable?(value) } }
          outputs = events.map { |event| event["observed_value"] }
          next [] unless outputs.all? { |output| output.is_a?(Hash) && LookupRules.serializable?(output) && output.keys.sort == %w[stderr stdout] }

          next events.each_with_index.map do |event, index|
            { "input" => input_samples[index], "output" => event.fetch("observed_value"),
              "operator" => "==", "polarity" => "to", "output_interpretation" => "stdout_stderr_side_effect",
              "evidence_id" => event.fetch("execution_id") }
          end
        end

        if %w[assert_predicate refute_predicate].include?(matcher["name"])
          next [] unless operation["all_args_literal"] == true &&
                          events.all? { |event| event["target_serializable"] && [true, false].include?(event["observed_value"]) }

          next events.map do |event|
            { "input" => Array(operation["args"]), "output" => event.fetch("observed_value"),
              "observed" => event.fetch("observed_value"), "operator" => "==", "polarity" => "to",
              "evidence_id" => event.fetch("execution_id") }
          end
        end
        if %w[match assert_match refute_match].include?(matcher["name"])
          needle = literal_match_substring(exp["expected_value"])
          next [] unless needle && operation["all_args_literal"] == true &&
                          %w[to not_to].include?(matcher["polarity"]) &&
                          events.all? { |event| event["target_serializable"] && event["observed_value"].is_a?(String) }

          include_expected = matcher["polarity"] == "to"
          next [] unless events.all? do |event|
            includes = SubstringRules.accepts?(needle, event["observed_value"])
            include_expected ? includes : !includes
          end

          next events.map do |event|
            row = { "input" => Array(operation["args"]), "output" => event.fetch("observed_value"),
                    "observed" => event.fetch("observed_value"), "needle" => needle,
                    "polarity" => "to", "evidence_id" => event.fetch("execution_id") }
            row[include_expected ? "substring" : "exclude_substring"] = true
            row
          end
        end
        if %w[eq eql equal == assert_equal assert_eq refute_equal].include?(matcher["name"]) && events.all? { |event| event["sample"] }
          samples = events.map { |event| equality_sample(event, matcher["polarity"]) }
          next samples.all? ? samples : []
        end
        next [] unless exp["extraction_status"] == "extracted" || matcher["operator"]

        if (parity = FalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && FalseyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "be_falsey" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = HaveAttributesRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          attributes = HaveAttributesRules.attributes_from(exp["expected_value"])
          next [] unless attributes
          observed_attributes = exp["observed_attributes"] || events.filter_map { |event| event["observed_attributes"] }.first
          next [] unless events.all? { |event| HaveAttributesRules.accepts?(attributes, event["observed_attributes"] || observed_attributes) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          next [{ "input" => args, "output" => attributes, "parity" => parity, "have_attributes" => true,
                  "attributes" => attributes, "observed" => observed_attributes,
                  "observed_attributes" => observed_attributes, "polarity" => "to",
                  "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = NonNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && NonNilRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          next events.map do |event|
            { "input" => args, "output" => true, "parity" => parity, "non_nil" => true,
              "observed" => event["observed_value"], "polarity" => "not_to",
              "evidence_id" => event.fetch("execution_id") }
          end
        end
        if (parity = TruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && TruthyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          next events.map do |event|
            { "input" => args, "output" => true, "parity" => parity, "truthy" => true,
              "observed" => event["observed_value"], "polarity" => matcher["polarity"],
              "evidence_id" => event.fetch("execution_id") }
          end
        end
        if (parity = EmptyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && EmptyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => "empty", "parity" => parity, "empty" => true,
                  "observed" => observed.first, "polarity" => "to",
                  "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = FrozenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["observed_frozen"] == true }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          next [{ "input" => args, "output" => "frozen", "parity" => parity, "frozen" => true,
                  "observed" => events.first["observed_value"], "observed_frozen" => true, "polarity" => "to",
                  "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExistRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["observed_exist"] == true }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          next [{ "input" => args, "output" => "exist", "parity" => parity, "exist" => true,
                  "observed" => events.first["observed_value"], "observed_exist" => true, "polarity" => "to",
                  "evidence_id" => exp["expectation_id"] }]
        end
        if (class_name = InstanceOfRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["outcome"] == "passed" && event["observed_class"] == class_name }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          classes = events.map { |event| event["observed_class"] }.uniq
          next [] unless classes == [class_name]

          next [{ "input" => args, "output" => "instance_of", "class_name" => class_name, "instance_of" => class_name,
                  "observed_class" => classes.first, "observed_ancestors" => events.first["observed_ancestors"],
                  "observed" => events.first["observed_value"], "polarity" => "to",
                  "evidence_id" => exp["expectation_id"] }]
        end
        if (class_name = KindOfRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["outcome"] == "passed" && Array(event["observed_ancestors"]).include?(class_name) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          classes = events.map { |event| event["observed_class"] }.uniq
          ancestors = events.map { |event| Array(event["observed_ancestors"]) }
          next [] unless classes.size == 1 && ancestors.all? { |names| names.include?(class_name) }

          next [{ "input" => args, "output" => "kind_of", "class_name" => class_name, "kind_of" => class_name,
                  "observed_class" => classes.first, "observed_ancestors" => ancestors.first,
                  "observed" => events.first["observed_value"], "polarity" => "to",
                  "evidence_id" => exp["expectation_id"] }]
        end
        if (respond_method = RespondToRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && RespondToRules.accepts?(event["observed_value"], respond_method) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => respond_method, "method" => respond_method, "respond_to" => respond_method,
                  "observed" => observed.first, "polarity" => "to",
                  "evidence_id" => exp["expectation_id"] }]
        end
        if (covered = CoverRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && CoverRules.accepts?(event["observed_value"], covered) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => covered, "covered" => covered, "cover" => covered,
                  "observed" => observed.first, "polarity" => "to",
                  "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = NilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && NilRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "be_nil" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainOddEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainOddEvenRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_odd_even" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainOddPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainOddPositiveRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_odd_positive" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainOddOddRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainOddOddRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_odd_odd" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainEvenEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainEvenEvenRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_even_even" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainPositiveNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainPositiveNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_positive_negative" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainPositivePositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainPositivePositiveRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_positive_positive" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainNegativeNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainNegativeNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_negative_negative" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainZeroZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainZeroZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_zero_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainPositiveZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainPositiveZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_positive_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainNegativeZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_negative_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainOddZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainOddZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_odd_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainEvenZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainEvenZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_even_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainLiteralEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          literal = ContainLiteralEvenRules.literal_of(exp["expected_value"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainLiteralEvenRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_literal_even" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainLiteralZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          literal = ContainLiteralZeroRules.literal_of(exp["expected_value"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainLiteralZeroRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_literal_zero" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainLiteralOddRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          literal = ContainLiteralOddRules.literal_of(exp["expected_value"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainLiteralOddRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_literal_odd" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainLiteralPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          literal = ContainLiteralPositiveRules.literal_of(exp["expected_value"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainLiteralPositiveRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_literal_positive" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainLiteralNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          literal = ContainLiteralNegativeRules.literal_of(exp["expected_value"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainLiteralNegativeRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_literal_negative" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainLiteralNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          literal = ContainLiteralNilRules.literal_of(exp["expected_value"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainLiteralNilRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_literal_nil" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainNilBeNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainNilBeNilRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_nil_be_nil" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainBeNilBeNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainBeNilBeNilRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_be_nil_be_nil" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainLiteralFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          literal = ContainLiteralFalseyRules.literal_of(exp["expected_value"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainLiteralFalseyRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_literal_falsey" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainFalseFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainFalseFalseyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_false_falsey" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainFalseNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainFalseNilRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_false_nil" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainTrueNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainTrueNilRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_true_nil" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainTrueFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainTrueFalseyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_true_falsey" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainTrueTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainTrueTruthyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_true_truthy" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainNilTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainNilTruthyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_nil_truthy" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainFalseTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainFalseTruthyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_false_truthy" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainTruthyFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainTruthyFalseyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_truthy_falsey" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainTruthyTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainTruthyTruthyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_truthy_truthy" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainBeNilTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainBeNilTruthyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_be_nil_truthy" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainNilFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainNilFalseyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_nil_falsey" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainBeNilFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainBeNilFalseyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_be_nil_falsey" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainFalseyFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainFalseyFalseyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_falsey_falsey" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ContainLiteralTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          literal = ContainLiteralTruthyRules.literal_of(exp["expected_value"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ContainLiteralTruthyRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "contain_literal_truthy" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if %w[contain_exactly match_array].include?(matcher["name"])
          expected = exp["expected_value"]
          observed = exp["observed_value"]
          next [] unless matcher["polarity"] != "not_to"
          next [] unless CollectionRules.serializable_array?(expected) && CollectionRules.serializable_array?(observed)
          next [] unless CollectionRules.same_members?(observed, expected)

          literal = operation["all_args_literal"] && Array(operation["args"]).all? { |value| LookupRules.serializable?(value) }
          sampled = events.filter_map do |event|
            sample = event["sample"]
            next unless sample && Array(sample["args"]).all? { |value| LookupRules.serializable?(value) }

            sample["args"]
          end
          inputs = literal ? [operation["args"]] : sampled.uniq
          next [] if inputs.empty?

          next inputs.map do |input|
            { "input" => input, "output" => observed, "members" => expected,
              "constraint" => "contain_exactly", "operator" => "==", "polarity" => "to",
              "evidence_id" => exp["expectation_id"] }
          end
        end

        if (affix = PrefixRules.constraint(matcher["name"], matcher["polarity"]))
          needle = exp["expected_value"]
          next [] unless needle.is_a?(String) && exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && PrefixRules.accepts?(affix, needle, event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => observed.first, "affix" => affix, "needle" => needle,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (affix = ExcludePrefixRules.constraint(matcher["name"], matcher["polarity"]))
          needle = exp["expected_value"]
          next [] unless ExcludePrefixRules.literal_needle?(needle) && exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludePrefixRules.accepts?(affix, needle, event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => observed.first, "affix" => affix, "needle" => needle,
                  "exclude_prefix" => true, "observed" => observed.first, "polarity" => "to",
                  "evidence_id" => exp["expectation_id"] }]
        end
        if (needle = SubstringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value")))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && SubstringRules.accepts?(needle, event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => observed.first, "needle" => needle, "substring" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (needle = ExcludeSubstringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value")))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeSubstringRules.accepts?(needle, event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => observed.first, "needle" => needle, "exclude_substring" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        needle = IncludeLiteralStringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if needle.is_a?(String)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralStringRules.accepts?(event["observed_value"], needle) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => needle, "needle" => needle, "include_literal_string" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        needles = IncludeLiteralStringsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if needles.is_a?(Array)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralStringsRules.accepts?(event["observed_value"], needles) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => needles, "needles" => needles, "include_literal_strings" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        mixed = IncludeLiteralIntStringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if mixed.is_a?(Hash)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralIntStringRules.accepts?(event["observed_value"], mixed["literal"], mixed["needle"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => [mixed["literal"], mixed["needle"]], "literal" => mixed["literal"],
                  "needle" => mixed["needle"], "include_literal_int_string" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        symbol_needle = IncludeLiteralSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if IncludeLiteralSymbolRules.symbol?(symbol_needle)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralSymbolRules.accepts?(event["observed_value"], symbol_needle) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => symbol_needle, "needle" => symbol_needle, "include_literal_symbol" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        symbol_needles = IncludeLiteralSymbolsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if symbol_needles.is_a?(Array)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralSymbolsRules.accepts?(event["observed_value"], symbol_needles) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => symbol_needles, "needles" => symbol_needles, "include_literal_symbols" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        int_symbol = IncludeLiteralIntSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if int_symbol.is_a?(Hash)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralIntSymbolRules.accepts?(event["observed_value"], int_symbol["literal"], int_symbol["needle"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => [int_symbol["literal"], int_symbol["needle"]], "literal" => int_symbol["literal"],
                  "needle" => int_symbol["needle"], "include_literal_int_symbol" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        str_symbol = IncludeLiteralStrSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if str_symbol.is_a?(Hash)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralStrSymbolRules.accepts?(event["observed_value"], str_symbol["literal"], str_symbol["needle"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => [str_symbol["literal"], str_symbol["needle"]], "literal" => str_symbol["literal"],
                  "needle" => str_symbol["needle"], "include_literal_str_symbol" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        true_string = IncludeLiteralTrueStringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if true_string.is_a?(Hash)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralTrueStringRules.accepts?(event["observed_value"], true_string["literal"], true_string["needle"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => [true_string["literal"], true_string["needle"]], "literal" => true_string["literal"],
                  "needle" => true_string["needle"], "include_literal_true_string" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        false_string = IncludeLiteralFalseStringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if false_string.is_a?(Hash)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralFalseStringRules.accepts?(event["observed_value"], false_string["literal"], false_string["needle"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => [false_string["literal"], false_string["needle"]], "literal" => false_string["literal"],
                  "needle" => false_string["needle"], "include_literal_false_string" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        nil_string = IncludeLiteralNilStringRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if nil_string.is_a?(Hash)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralNilStringRules.accepts?(event["observed_value"], nil_string["literal"], nil_string["needle"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => [nil_string["literal"], nil_string["needle"]], "literal" => nil_string["literal"],
                  "needle" => nil_string["needle"], "include_literal_nil_string" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        true_symbol = IncludeLiteralTrueSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if true_symbol.is_a?(Hash)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralTrueSymbolRules.accepts?(event["observed_value"], true_symbol["literal"], true_symbol["needle"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => [true_symbol["literal"], true_symbol["needle"]], "literal" => true_symbol["literal"],
                  "needle" => true_symbol["needle"], "include_literal_true_symbol" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        false_symbol = IncludeLiteralFalseSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if false_symbol.is_a?(Hash)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralFalseSymbolRules.accepts?(event["observed_value"], false_symbol["literal"], false_symbol["needle"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => [false_symbol["literal"], false_symbol["needle"]], "literal" => false_symbol["literal"],
                  "needle" => false_symbol["needle"], "include_literal_false_symbol" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        nil_symbol = IncludeLiteralNilSymbolRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if nil_symbol.is_a?(Hash)
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralNilSymbolRules.accepts?(event["observed_value"], nil_symbol["literal"], nil_symbol["needle"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => [nil_symbol["literal"], nil_symbol["needle"]], "literal" => nil_symbol["literal"],
                  "needle" => nil_symbol["needle"], "include_literal_nil_symbol" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        true_needle = IncludeLiteralTrueRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if true_needle == true
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralTrueRules.accepts?(event["observed_value"], true_needle) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => true, "needle" => true, "include_literal_true" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        false_needle = IncludeLiteralFalseRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
        if false_needle == false
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralFalseRules.accepts?(event["observed_value"], false_needle) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => false, "needle" => false, "include_literal_false" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if IncludeNilLiteralRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"], events.dig(0, "observed_value"))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeNilLiteralRules.accepts?(event["observed_value"], nil) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => "include_nil_literal", "needle" => nil, "include_nil_literal" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeOddEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeOddEvenRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_odd_even" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludePositiveNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludePositiveNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_positive_negative" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeFalseNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeFalseNilRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_false_nil" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeLiteralNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          literal = IncludeLiteralNilRules.literal_of(exp["expected_members"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralNilRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_literal_nil" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeLiteralFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          literal = IncludeLiteralFalseyRules.literal_of(exp["expected_members"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralFalseyRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_literal_falsey" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeLiteralNilLiteralsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          literal = IncludeLiteralNilLiteralsRules.literal_of(exp["expected_members"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralNilLiteralsRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_literal_nil_literals" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeLiteralFalseLiteralsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          literal = IncludeLiteralFalseLiteralsRules.literal_of(exp["expected_members"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralFalseLiteralsRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_literal_false_literals" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeLiteralTrueLiteralsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          literal = IncludeLiteralTrueLiteralsRules.literal_of(exp["expected_members"])
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeLiteralTrueLiteralsRules.accepts?(event["observed_value"], literal) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_literal_true_literals" => true,
                  "literal" => literal, "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeFalseNilLiteralsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeFalseNilLiteralsRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_false_nil_literals" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeTrueNilRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeTrueNilRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_true_nil" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeTrueNilLiteralsRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeTrueNilLiteralsRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_true_nil_literals" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeTrueFalseRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeTrueFalseRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_true_false" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeTrueFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeTrueFalseyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_true_falsey" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeNilTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeNilTruthyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_nil_truthy" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeFalseTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeFalseTruthyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_false_truthy" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeTruthyFalseyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeTruthyFalseyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_truthy_falsey" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeBeNilTruthyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeBeNilTruthyRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_be_nil_truthy" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeOddZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeOddZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_odd_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludePositiveZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludePositiveZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_positive_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeNegativeZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_negative_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludePositiveNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludePositiveNegativeZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_positive_negative_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeOddEvenZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeOddEvenZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_odd_even_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeOddPositiveZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeOddPositiveZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_odd_positive_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeOddNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeOddNegativeZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_odd_negative_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeEvenPositiveZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeEvenPositiveZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_even_positive_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeEvenNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeEvenNegativeZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_even_negative_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeOddEvenPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeOddEvenPositiveRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_odd_even_positive" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeOddEvenNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeOddEvenNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_odd_even_negative" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeOddPositiveNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeOddPositiveNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_odd_positive_negative" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeEvenPositiveNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeEvenPositiveNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_even_positive_negative" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeOddRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeOddRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_odd" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeEvenRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_even" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludePositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludePositiveRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_positive" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_negative" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = IncludeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && IncludeZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "include_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = AllOddRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && AllOddRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "all_odd" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = AllEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && AllEvenRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "all_even" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = AllPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && AllPositiveRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "all_positive" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = AllNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && AllNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "all_negative" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = AllZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && AllZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "all_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_negative" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludePositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludePositiveRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_positive" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeEvenRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_even" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_zero" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludePositiveNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludePositiveNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_positive_negative" => true,
                  "observed" => observed.first, "polarity" => "not_to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeEvenZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeEvenZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_even_zero" => true,
                  "observed" => observed.first, "polarity" => "not_to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeOddZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeOddZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_odd_zero" => true,
                  "observed" => observed.first, "polarity" => "not_to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludePositiveZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludePositiveZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_positive_zero" => true,
                  "observed" => observed.first, "polarity" => "not_to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeNegativeZeroRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeNegativeZeroRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_negative_zero" => true,
                  "observed" => observed.first, "polarity" => "not_to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeOddPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeOddPositiveRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_odd_positive" => true,
                  "observed" => observed.first, "polarity" => "not_to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeOddNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeOddNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_odd_negative" => true,
                  "observed" => observed.first, "polarity" => "not_to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeEvenPositiveRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeEvenPositiveRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_even_positive" => true,
                  "observed" => observed.first, "polarity" => "not_to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeEvenNegativeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeEvenNegativeRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_even_negative" => true,
                  "observed" => observed.first, "polarity" => "not_to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeOddEvenRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"] || exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeOddEvenRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_odd_even" => true,
                  "observed" => observed.first, "polarity" => "not_to", "evidence_id" => exp["expectation_id"] }]
        end
        if (parity = ExcludeOddRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeOddRules.accepts?(event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => parity, "parity" => parity, "exclude_odd" => true,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (hash = HashKeyRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && HashKeyRules.accepts_row?(hash, event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => observed.first, "keys" => hash["keys"], "pairs" => hash["pairs"],
                  "values" => hash["values"], "excluded_keys" => hash["excluded_keys"],
                  "excluded_pairs" => hash["excluded_pairs"], "excluded_values" => hash["excluded_values"],
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (excluded = ExcludeRules.constraint(matcher["name"], matcher["polarity"], exp["expected_members"], exp["expected_value"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && ExcludeRules.accepts?(excluded, event["observed_value"]) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next [{ "input" => args, "output" => excluded, "excluded" => excluded,
                  "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if %w[include assert_includes].include?(matcher["name"]) && matcher["polarity"] == "to"
          members = IncludeRules.members_of(exp["expected_members"], exp["expected_value"])
          next [] unless members && exp["extraction_status"] == "extracted"

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all?(Integer)

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          if events.all? { |event| event["target_serializable"] && IncludeRules.accepts?(members, event["observed_value"]) }
            next [{ "input" => args, "output" => observed.first, "members" => members, "observed" => observed.first,
                    "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
          end
          if members.size == 1 && events.all? { |event| event["target_serializable"] && IncludeLiteralIntStringRules.extras_allowed_integer_member?(event["observed_value"], members.first) }
            next [{ "input" => args, "output" => members.first, "include_singleton_integer" => members.first,
                    "observed" => observed.first, "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
          end

          next []
        end
        if (parity = IntegerParity.constraint(matcher["name"], matcher["polarity"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && event["observed_value"].is_a?(Integer) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all? { |value| LookupRules.serializable?(value) }

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1 && IntegerParity.accepts?(parity, observed.first)

          next [{ "input" => args, "output" => parity, "observed" => observed.first,
                  "polarity" => "to", "evidence_id" => exp["expectation_id"] }]
        end
        if (constraints = IntegerBounds.predicate_constraints(matcher["name"], matcher["polarity"]) ||
                          IntegerBounds.between_constraints(exp["expected_value"], matcher["polarity"]) ||
                          IntegerBounds.within_constraints(matcher["name"], matcher["modifier"], exp["expected_value"], matcher["polarity"]))
          next [] unless exp["extraction_status"] == "extracted"
          next [] unless events.all? { |event| event["target_serializable"] && event["observed_value"].is_a?(Integer) }

          args = operation["all_args_literal"] ? Array(operation["args"]) : events.filter_map { |event| event.dig("sample", "args") }.uniq.first
          next [] unless args.is_a?(Array) && args.all? { |value| LookupRules.serializable?(value) }

          observed = events.map { |event| event["observed_value"] }.uniq
          next [] unless observed.size == 1

          next constraints.map do |operator, bound|
            { "input" => args, "output" => bound, "operator" => operator, "observed" => observed.first,
              "polarity" => "to", "evidence_id" => exp["expectation_id"] }
          end
        end
        if matcher["operator"]
          next events.filter_map do |event|
            sample = event["sample"]
            next unless sample && sample["expected"].is_a?(Integer) && event["observed_value"].is_a?(Integer)

            operator = sample["operator"] || matcher["operator"]
            next unless operator == matcher["operator"] && IntegerBounds::NEGATED.key?(operator)

            operator = IntegerBounds::NEGATED.fetch(operator) if matcher["polarity"] == "not_to"
            { "input" => sample["args"], "output" => sample["expected"], "operator" => operator, "observed" => event["observed_value"],
              "polarity" => "to", "evidence_id" => event["execution_id"] || exp["expectation_id"] }
          end
        end

        next [] unless strict_output?(exp)

        expected = exp["expected_value"]
        observed = exp["observed_value"]
        polarity = matcher["polarity"]
        expected = observed if polarity != "not_to" && LookupRules.serializable?(observed)
        next [] unless LookupRules.serializable?(expected)

        literal = operation["all_args_literal"] && Array(operation["args"]).all? { |value| LookupRules.serializable?(value) }
        sampled = events.filter_map do |event|
          sample = event["sample"]
          next unless sample && Array(sample["args"]).all? { |value| LookupRules.serializable?(value) }

          sample["args"]
        end
        inputs = literal ? [operation["args"]] : sampled.uniq
        next [] if inputs.empty?

        if [Integer, TrueClass, FalseClass].include?(expected.class)
          next [] if polarity == "not_to" && PredicateRules.type(expected) != PredicateRules.type(observed)

          output = polarity == "not_to" && [true, false].include?(expected) ? !expected : expected
          next [] if polarity == "not_to" && !([true, false].include?(expected) || expected.is_a?(Integer))

          inputs.map do |input|
            { "input" => input, "output" => output, "observed" => observed,
              "operator" => expected.is_a?(Integer) && polarity == "not_to" ? "!=" : "==",
              "polarity" => "to", "evidence_id" => exp["expectation_id"] }
          end
        else
          next [] unless polarity != "not_to" && observed == expected

          inputs.map do |input|
            { "input" => input, "output" => expected,
              "operator" => "==", "polarity" => "to", "evidence_id" => exp["expectation_id"] }
          end
        end
      end
      rows = IncludeLiteralStringsRules.combine_singleton_string_rows(rows)
      rows = IncludeLiteralSymbolsRules.combine_singleton_symbol_rows(rows)
      rows = IncludeLiteralIntStringRules.combine_singleton_int_string_rows(rows)
      rows = IncludeLiteralIntSymbolRules.combine_singleton_int_symbol_rows(rows)
      rows = IncludeLiteralStrSymbolRules.combine_singleton_str_symbol_rows(rows)
      rows = IncludeLiteralTrueStringRules.combine_singleton_true_string_rows(rows)
      rows = IncludeLiteralFalseStringRules.combine_singleton_false_string_rows(rows)
      rows = IncludeLiteralNilStringRules.combine_singleton_nil_string_rows(rows)
      rows = IncludeLiteralTrueSymbolRules.combine_singleton_true_symbol_rows(rows)
      rows = IncludeLiteralFalseSymbolRules.combine_singleton_false_symbol_rows(rows)
      rows = IncludeLiteralNilSymbolRules.combine_singleton_nil_symbol_rows(rows)
      rows = IncludeFalseNilLiteralsRules.combine_singleton_false_nil_rows(rows)
      rows = IncludeTrueFalseRules.combine_singleton_true_false_rows(rows)
      rows = IncludeTrueNilLiteralsRules.combine_singleton_true_nil_rows(rows)
      rows = IncludeLiteralTrueLiteralsRules.combine_singleton_int_true_rows(rows)
      rows = IncludeLiteralFalseLiteralsRules.combine_singleton_int_false_rows(rows)
      rows = IncludeLiteralNilLiteralsRules.combine_singleton_int_nil_rows(rows)
      IncludeLiteralIntStringRules.drop_uncombined_singleton_integers(rows, "include_singleton_integer")
    end
  end
end
