# frozen_string_literal: true

require_relative "workflow"

module RailsFormal
  module SpecReview
    module_function

    # Only locate names. A matching definition is a navigation hint, not
    # evidence of Ruby method dispatch or a verified implication.
    def definitions_for(expression, index)
      return [] unless expression.is_a?(String) && !expression.empty?

      parsed = Prism.parse(expression)
      return [] unless parsed.success? && parsed.value.statements.body.size == 1

      node = parsed.value.statements.body.first
      return [] unless node.is_a?(Prism::CallNode)

      index.fetch(node.name.to_s, [])
    end

    def expectations(rows)
      index = Hash.new { |hash, key| hash[key] = [] }
      rows.each do |row|
        next unless row["kind"] == "method_source" && row["class"] == "implementation_rule"

        index[row.dig("data", "name")] << row.fetch("source").slice("path", "line", "column", "sha256")
      end
      rows.filter_map do |row|
        next unless row["class"] == "test_expectation"

        data = row.fetch("data", {})
        actual = data["actual"]["source"] if data["actual"].is_a?(Hash)
        expected = data["expected"]["source"] if data["expected"].is_a?(Hash)
        row.slice("id", "kind", "source", "statement").merge(
          "actual" => actual, "expected" => expected,
          "semantic_status" => data.fetch("semantic_status", "unknown"),
          "possible_definitions" => definitions_for(actual, index)
        )
      end
    end

    # Hints for a reviewer, never an assertion that other risks are absent.
    RISK_TERMS = {
      "authorization" => %w[policy policies authorization authorize authorized unauthorized permission permissions role roles],
      "approval" => %w[approve approved approval reject rejected transition transitions],
      "isolation" => %w[tenant tenants isolation transaction transactions rollback],
      "synchronization" => %w[sync synchronization retry retries idempotency idempotent],
      "concurrency" => %w[concurrent concurrency race lock locking conflict conflicts deadlock],
      "computation" => %w[amount amounts balance balances calculate fee fees price prices total payment payments refund refunds],
      "dependency_boundary" => %w[webhook gateway http client adapter],
      "crud" => %w[create read update destroy delete database transaction transactions rollback constraint constraints]
    }.freeze

    # Japanese compounds need substring matching. Keep the exact matched
    # terms for review, including negated phrases such as 権限なし.
    JAPANESE_RISK_TERMS = {
      "authorization" => %w[認可 権限 アクセス制御],
      "approval" => %w[承認 却下 状態遷移],
      "isolation" => %w[テナント 分離 トランザクション ロールバック],
      "synchronization" => %w[同期 再試行 リトライ 冪等 べき等],
      "concurrency" => %w[競合 排他 同時更新 デッドロック],
      "computation" => %w[金額 残高 手数料 料金 支払 決済 返金],
      "dependency_boundary" => %w[外部連携 外部サービス 外部依存],
      "crud" => %w[データベース 整合性 トランザクション ロールバック 一意制約]
    }.freeze

    # Keep multiword Rails names within a single identifier. A lone
    # "key", "unique" or "object" is not a database or concurrency hint.
    RAILS_RISK_NAMES = {
      "approval" => %w[state_machine],
      "crud" => %w[foreign_key unique_index record_not_unique],
      "concurrency" => %w[stale_object_error]
    }.freeze

    def risk_hints(text)
      # Retain existing matches when splitting an acronym from the next word.
      split = text.gsub(/([a-z])([A-Z])/, '\1_\2')
      expanded = split.gsub(/([A-Z])([A-Z][a-z])/, '\1_\2')
      words = [split, expanded].join(" ").downcase.scan(/[a-z]+/)
      identifiers = expanded.downcase.scan(/[a-z_]+/).map { |name| "_#{name}_" }
      RISK_TERMS.each_with_object({}) do |(dimension, terms), hints|
        matches = terms & words
        RAILS_RISK_NAMES.fetch(dimension, []).each do |name|
          matches << name if identifiers.any? { |identifier| identifier.include?("_#{name}_") }
        end
        matches.concat(JAPANESE_RISK_TERMS.fetch(dimension).select { |term| text.include?(term) })
        hints[dimension] = matches unless matches.empty?
      end
    end

    def registry(rows, description)
      linked = Hash.new { |hash, id| hash[id] = [] }
      description.fetch("candidates").each do |candidate|
        candidate.fetch("evidence_ids").each { |id| linked[id] << candidate.fetch("id") }
      end
      properties = rows.map do |row|
        source = row.fetch("source")
        text = [source.fetch("path"), row["kind"], row["actual"], row["statement"]].join(" ")
        hints = risk_hints(text)
        risks = hints.transform_values { "high" }
        risks["crud"] = "low" if risks.empty?
        id = row.fetch("id")
        {
          "id" => id, "description" => row.fetch("statement"), "source" => source,
          "semantic_status" => row.fetch("semantic_status"), "scenario_ids" => linked[id],
          "candidate_status" => "descriptive_unapproved", "risk_terms" => hints,
          "risks" => risks, "risk_review" => "pending",
          "methods" => VerificationPortfolio::PLAN_METHODS.to_h { |method| [method, "not_run"] }
        }
      end
      {
        "schema_version" => 1, "kind" => "rails_formal_property_registry",
        "plan_input" => "extracted_test_expectations",
        "commit" => description.fetch("commit"), "evidence_sha256" => description.fetch("evidence_sha256"),
        "require_all_risk_dimensions" => true, "properties" => properties
      }
    end

    class UniqueKeys < Hash
      def []=(key, value)
        raise ArgumentError, "duplicate risk baseline key" if key?(key)

        super
      end
    end

    def load_baseline(path, digest)
      raise ArgumentError, "expected a risk baseline file" unless File.file?(path)

      bytes = File.binread(path)
      raise ArgumentError, "risk baseline digest mismatch" unless Digest::SHA256.hexdigest(bytes) == digest

      data = JSON.parse(bytes, object_class: UniqueKeys, allow_duplicate_key: false)
      unless data.is_a?(Hash) && data["schema_version"] == 1 && data["kind"] == "rails_formal_property_registry" &&
             data["properties"].is_a?(Array) && !data["properties"].empty?
        raise ArgumentError, "expected a nonempty risk baseline registry"
      end
      data
    end

    # Inventory entries outside the extractor's categories can still contain
    # executable Ruby (for example app/verified). Bind the bytes without loading them.
    def risk_inputs_sha256(root, inventory)
      extra = inventory.fetch("inventory").fetch("out_of_scope").filter_map do |entry|
        path = entry.fetch("path")
        next unless path.end_with?(".rb", ".rake", ".gemspec", ".ru") || File.basename(path) == "Rakefile"

        raise ArgumentError, "invalid risk input path" unless ReadOnlyInventory.relative_path?(path)

        file = File.join(root, path)
        unless File.file?(file) && !File.symlink?(file) && ReadOnlyInventory.path_inside_root?(file, root)
          raise ArgumentError, "unsafe risk input path"
        end
        [path, Digest::SHA256.file(file).hexdigest]
      end
      Digest::SHA256.hexdigest(JSON.generate([inventory.fetch("input_manifest_sha256"), extra.sort]))
    end

    # Import risk declarations only. Execution records, approvals and gap exceptions
    # in a reviewer-supplied file cannot flow into the new inspection.
    def apply_baseline(registry, baseline, digest)
      raise ArgumentError, "risk baseline commit changed" unless baseline.fetch("commit") == registry.fetch("commit")

      %w[evidence_sha256 risk_inputs_sha256].each do |key|
        unless registry.fetch(key) == baseline[key]
          raise ArgumentError, "risk baseline inputs changed or missing (#{key})"
        end
      end

      by_id = {}
      baseline.fetch("properties").each do |entry|
        raise ArgumentError, "expected a risk baseline property" unless entry.is_a?(Hash)
        id = entry.fetch("id")
        raise ArgumentError, "duplicate risk baseline property" if by_id.key?(id)

        by_id[id] = entry
      end
      registry.fetch("properties").each do |property|
        id = property.fetch("id")
        entry = by_id.delete(id) || raise(ArgumentError, "missing risk baseline property #{id}")
        unless entry["source"] == property.fetch("source") && entry["description"] == property.fetch("description")
          raise ArgumentError, "stale risk baseline source for #{id}"
        end
        risks = entry["risks"]
        unless risks.is_a?(Hash) && (risks.keys - VerificationPortfolio::RISK_DIMENSIONS).empty? &&
               (risks.values - VerificationPortfolio::RISK_LEVELS).empty?
          raise ArgumentError, "unknown risk dimension or level for #{id}"
        end
        property.fetch("risks").each do |dimension, minimum|
          levels = VerificationPortfolio::RISK_LEVELS
          unless risks.key?(dimension) && levels.index(risks[dimension]) >= levels.index(minimum)
            raise ArgumentError, "missing or lowered #{dimension} risk for #{id}"
          end
        end
        reason = entry["risk_reason"]
        assumptions = entry["risk_assumptions"]
        unless reason.is_a?(String) && !reason.strip.empty? && assumptions.is_a?(Array) &&
               assumptions.all? { |item| item.is_a?(String) && !item.strip.empty? }
          raise ArgumentError, "risk reason and assumptions required for #{id}"
        end
        property.merge!("risks" => risks, "risk_reason" => reason, "risk_assumptions" => assumptions)
      end
      raise ArgumentError, "unmatched risk baseline properties" unless by_id.empty?

      registry["risk_baseline_sha256"] = digest
    end

    def plan(runner, rows, description, inventory, baseline, digest, risk_baseline_path: nil)
      path = File.join(runner.workspace, "registry.json")
      document = registry(rows, description)
      document["risk_inputs_sha256"] = risk_inputs_sha256(runner.root, inventory)
      apply_baseline(document, baseline, digest) if baseline
      File.open(path, "wbx") { |file| file.write(JSON.pretty_generate(document)) }
      runner.run_stage("approval")
      stages = runner.manifest.fetch("stages")
      unless stages.dig("approval", "status") == "pending_approval"
        raise Workflow::ManifestError, "expected pending approval for static inspection"
      end
      risk_baseline = baseline ? { path: risk_baseline_path, digest: digest } : nil
      runner.run_stage("verification-plan", property_registry: path, risk_baseline: risk_baseline)
      expected = rows.empty? ? "blocked" : "complete"
      unless runner.manifest.dig("stages", "verification-plan", "status") == expected
        raise Workflow::ManifestError, "verification planning did not finish"
      end
      [runner.load_existing_manifest!, document]
    end

    # RF33.W3 / U1. Keep proposals outside the execution and closure methods.
    SUPPLEMENTS = {
      "abstract_interpretation" => [
        %w[computation crud synchronization],
        "Infer numeric or state bounds before enumerating paths.",
        "Check inferred bounds against boundary values from an independent ledger or database trace."
      ],
      "symbolic_execution" => [
        %w[authorization isolation approval synchronization concurrency],
        "Explore competing guards and state transitions.",
        "Replay a solver witness against Rails with independently chosen identities or event order."
      ],
      "fuzzing" => [
        %w[computation dependency_boundary concurrency crud],
        "Exercise boundary inputs, encodings and event sequences.",
        "Use a separately authored corpus and oracle. Retain a minimized input that kills a real mutant."
      ],
      "external_certificate" => [
        %w[theorem],
        "Check the proof obligation outside the producing engine.",
        "Compare the proposition and assumptions with the source rule and reject a changed conclusion."
      ]
    }.freeze

    def supplemental_review(risks, required)
      high = risks.select { |_, level| level == "high" }.keys
      triggers = high + (required & ["theorem"])
      recommendations = {}
      SUPPLEMENTS.each do |method, (conditions, reason, check)|
        matches = conditions & triggers
        next if matches.empty?

        recommendations[method] = { "triggers" => matches, "reason" => reason,
                                    "independent_check" => check, "execution" => "not_run" }
      end
      selection = if risks.empty?
                    "unknown"
                  elsif recommendations.empty?
                    "no_trigger"
                  else
                    "proposed"
                  end
      { "selection" => selection, "related_issues" => [176, 177, 180], "recommendations" => recommendations }
    end

    def review_expectations(rows, registry, planning)
      return [] if rows.empty?

      ids = rows.map { |row| row.fetch("id") }.sort
      properties, plans = [registry, planning.fetch("plan")].map do |document|
        entries = document.fetch("properties")
        index = entries.to_h { |entry| [entry.fetch("id"), entry] }
        unless index.size == entries.size && index.keys.sort == ids
          raise Workflow::ManifestError, "expected one registry and plan entry per expectation"
        end
        index
      end
      rows.map do |row|
        id = row.fetch("id")
        property = properties.fetch(id)
        plan = plans.fetch(id)
        risks = plan.fetch("risks")
        by_dimension = risks.to_h do |dimension, level|
          [dimension, VerificationPortfolio.required_methods(dimension => level)]
        end
        unconditional = VerificationPortfolio.required_methods({})
        reasons = plan.fetch("required_methods").to_h do |method|
          next [method, ["always_required"]] if unconditional.include?(method)

          dimensions = by_dimension.filter_map { |dimension, methods| dimension if methods.include?(method) }
          [method, dimensions]
        end
        verification = plan.slice("risks", "required_methods", "missing_or_incomplete",
                                  "missing_required_risk_dimensions", "out_of_scope", "rationale")
        verification.merge!(property.slice("scenario_ids", "risk_terms", "risk_review", "risk_reason", "risk_assumptions"))
        verification["method_reasons"] = reasons
        verification["supplemental_review"] = supplemental_review(risks, plan.fetch("required_methods"))
        row.merge("verification" => verification)
      end
    end

    def run(root, output, risk_baseline: nil, digest: nil)
      raise ArgumentError, "output directory must be new" if File.exist?(output) || File.symlink?(output)

      baseline = load_baseline(risk_baseline, digest) if risk_baseline
      runner = Workflow::Runner.new(root: root, workspace: output)
      target = runner.manifest.fetch("target")
      if target["git_repository"] && target["commit"].nil?
        raise ArgumentError, "Git checkout needs a resolved HEAD before inspection"
      end
      Dir.mkdir(runner.workspace, 0o700)
      code = runner.run_pipeline("descriptive")
      return [runner.summary, code] unless code.zero?

      manifest = runner.load_existing_manifest!
      read = lambda do |stage|
        path = manifest.fetch("stages").fetch(stage).fetch("artifact")
        JSON.parse(File.binread(File.join(runner.workspace, path)))
      end
      description = read.call("descriptive")
      rows = expectations(read.call("evidence").fetch("evidence"))
      inventory = read.call("inventory")
      manifest, document = plan(runner, rows, description, inventory, baseline, digest,
                                risk_baseline_path: risk_baseline)
      planning = read.call("verification-plan")
      status = rows.empty? ? "incomplete" : "pending_review"
      review = {
        "schema_version" => 1, "kind" => "static_spec_review", "status" => status,
        "target" => manifest.fetch("target"), "manifest_checksum" => manifest.fetch("manifest_checksum"),
        "execution" => "not_run", "normative_approved" => false,
        "definition_matching" => "method_name_only", "expectations" => review_expectations(rows, document, planning),
        "scenario_candidates" => description.fetch("candidates"), "unknowns" => description.fetch("unknowns"),
        "denominators" => inventory.fetch("denominators")
      }
      review["risk_baseline_sha256"] = digest if baseline
      file = File.join(runner.workspace, "review.json")
      File.open(file, "wbx") { |io| io.write(JSON.pretty_generate(review)) }
      summary = review.slice("status", "execution", "normative_approved", "manifest_checksum").merge(
        "verification_plan" => manifest.dig("stages", "verification-plan", "artifact"),
        "plan_status" => planning.dig("plan", "status") || planning.fetch("status"),
        "strict_exit_code" => planning.dig("plan", "ci", "strict_exit_code"),
        "review" => file, "review_sha256" => Digest::SHA256.file(file).hexdigest,
        "expectations" => rows.size, "scenario_candidates" => review["scenario_candidates"].size,
        "unknowns" => review["unknowns"].size
      )
      summary["risk_baseline_sha256"] = digest if baseline
      [summary, 1]
    end
  end
end
