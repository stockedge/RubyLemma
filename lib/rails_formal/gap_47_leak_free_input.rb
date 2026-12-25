# frozen_string_literal: true

require "digest"
require "json"
require "time"

module RailsFormal
  # Leak-free, symmetric input builder, deterministic holdout splitter, and
  # 7-class historical defect reclassifier for #47 (RF47.W2).
  #
  # By construction this module NEVER reads `changed_lines`, `fix_commit`,
  # `fix_summary`, or `ground_truth` when constructing inference inputs.
  module Gap47LeakFreeInput
    EXCLUDED_FUTURE_FIELDS = %w[
      changed_lines
      fix_commit
      fix_summary
      ground_truth
      defect_class
    ].freeze

    RECLASSIFICATION_LABELS = %w[
      actual_defect
      spec_change
      refactoring
      feature_addition
      performance_improvement
      non_reproducible
      pending_review
    ].freeze

    DEFAULT_WINDOW_STRATEGY = "head_lines_80"
    DEFAULT_HOLDOUT_SALT = "rails-formal-gap47-holdout-v1"

    module_function

    def build_symmetric_inputs(targets:, source_loader:, max_lines: 80)
      strategy = "head_lines_#{max_lines}"
      built = []

      Array(targets).each do |target|
        # Strip any forbidden label/future-diff fields before input construction.
        sanitized = {
          "target_id" => target.fetch("id"),
          "app_id" => target.fetch("app_id"),
          "file_path" => target.fetch("file_path"),
          "commit" => target.fetch("commit")
        }

        source = source_loader.call(sanitized)
        if source.nil?
          built << sanitized.merge(
            "status" => "source_unavailable",
            "snippet" => nil,
            "snippet_sha256" => nil,
            "window_strategy" => strategy
          )
          next
        end

        snippet = source.lines.first(max_lines).join
        built << sanitized.merge(
          "status" => "ok",
          "snippet" => snippet,
          "snippet_sha256" => Digest::SHA256.hexdigest(snippet),
          "source_sha256" => Digest::SHA256.hexdigest(source),
          "window_strategy" => strategy
        )
      end

      manifest = {
        "schema_version" => 1,
        "kind" => "rails_formal_gap_47_input_generation_manifest",
        "generated_at" => Time.now.utc.iso8601,
        "uses_future_changed_lines" => false,
        "uses_after_commit_or_patch" => false,
        "includes_ground_truth_or_commit_subject" => false,
        "excluded_fields" => EXCLUDED_FUTURE_FIELDS,
        "defect_window_strategy" => strategy,
        "control_window_strategy" => strategy,
        "target_count" => built.length,
        "inputs_sha256" => Digest::SHA256.hexdigest(JSON.generate(built.map { |b| [b["target_id"], b["snippet_sha256"]] }))
      }

      { "manifest" => manifest, "inputs" => built }
    end

    def normalize_split_target(target)
      raise ArgumentError, "split target must be a Hash" unless target.is_a?(Hash)

      id = (target["id"] || target["target_id"] || target[:id] || target[:target_id]).to_s
      raise ArgumentError, "split target is missing id" if id.strip.empty?

      app_id = (target["app_id"] || target[:app_id]).to_s
      app_id = id if app_id.strip.empty?
      file_path = (target["file_path"] || target[:file_path]).to_s
      raw_split = (target["split"] || target[:split]).to_s
      explicit_split = %w[development holdout].include?(raw_split) ? raw_split : nil
      {
        "id" => id,
        "app_id" => app_id,
        "file_path" => file_path,
        "explicit_split" => explicit_split
      }
    end

    # Derives a deterministic, app-level holdout split. Every target belonging
    # to the same app stays on one side, and conflicting development/holdout
    # labels for the same app are rejected instead of silently mixed.
    def split_holdout(targets, holdout_ratio: 0.25, salt: DEFAULT_HOLDOUT_SALT, app_splits: nil)
      raise ArgumentError, "holdout_ratio must be in (0, 1)" unless holdout_ratio.positive? && holdout_ratio < 1.0

      normalized = Array(targets).map { |t| normalize_split_target(t) }
      duplicate_ids = normalized.group_by { |t| t["id"] }.select { |_id, rows| rows.length > 1 }.keys
      raise ArgumentError, "duplicate target ids in holdout split input: #{duplicate_ids.join(', ')}" unless duplicate_ids.empty?

      provided_app_splits = {}
      if app_splits
        raise ArgumentError, "app_splits must be a Hash" unless app_splits.is_a?(Hash)

        app_splits.each do |app_id, split|
          value = split.to_s
          unless %w[development holdout].include?(value)
            raise ArgumentError, "app #{app_id}: invalid split #{split.inspect}"
          end
          provided_app_splits[app_id.to_s] = value
        end
      end

      by_app = normalized.group_by { |t| t["app_id"] }
      app_assignment = {}
      by_app.each do |app_id, rows|
        explicit = rows.map { |r| r["explicit_split"] }.compact.uniq
        if explicit.length > 1
          raise ArgumentError, "app #{app_id} spans development and holdout splits; mixed app split rejected"
        end
        assigned = explicit.first
        provided = provided_app_splits[app_id]
        if assigned && provided && assigned != provided
          raise ArgumentError, "app #{app_id}: target split #{assigned} conflicts with provided app split #{provided}"
        end
        app_assignment[app_id] = assigned || provided
      end

      unresolved = app_assignment.select { |_app_id, split| split.nil? }.keys
      if unresolved.length == app_assignment.length && !app_assignment.empty?
        holdout_app_count = (app_assignment.length * holdout_ratio).round
        ranked = app_assignment.keys.sort_by { |app_id| Digest::SHA256.hexdigest("#{salt}:#{app_id}") }
        holdout_apps = ranked.first(holdout_app_count).sort
        app_assignment.each_key do |app_id|
          app_assignment[app_id] = holdout_apps.include?(app_id) ? "holdout" : "development"
        end
        split_basis = "deterministic_app_id_hash"
      elsif unresolved.empty?
        split_basis = "declared_or_registry_app_split"
      else
        raise ArgumentError, "mixed resolved and unresolved app splits: #{unresolved.join(', ')}"
      end

      holdout_app_ids = app_assignment.select { |_app_id, split| split == "holdout" }.keys.sort
      train_dev_app_ids = app_assignment.select { |_app_id, split| split == "development" }.keys.sort
      if (holdout_app_ids & train_dev_app_ids).any?
        raise ArgumentError, "app-level holdout split overlap detected"
      end

      file_sides = Hash.new { |h, k| h[k] = {} }
      normalized.each do |t|
        side = app_assignment.fetch(t["app_id"]) == "holdout" ? :holdout : :train
        file_sides[[t["app_id"], t["file_path"]]][side] = true unless t["file_path"].empty?
      end
      mixed_files = file_sides.select { |_key, sides| sides[:holdout] && sides[:train] }.keys
      unless mixed_files.empty?
        raise ArgumentError, "same app/file appears in both development and holdout: #{mixed_files.map { |a, f| "#{a}:#{f}" }.join(', ')}"
      end

      holdout_ids = normalized.select { |t| app_assignment.fetch(t["app_id"]) == "holdout" }.map { |t| t["id"] }.sort
      train_dev_ids = normalized.select { |t| app_assignment.fetch(t["app_id"]) == "development" }.map { |t| t["id"] }.sort
      if (holdout_ids & train_dev_ids).any?
        raise ArgumentError, "target id overlap between development and holdout splits"
      end

      split_payload = {
        "holdout_app_ids" => holdout_app_ids,
        "train_dev_app_ids" => train_dev_app_ids,
        "holdout" => holdout_ids,
        "train_dev" => train_dev_ids
      }
      {
        "schema_version" => 1,
        "salt" => salt,
        "holdout_ratio" => holdout_ratio,
        "split_basis" => split_basis,
        "app_level_disjoint" => true,
        "total_targets" => normalized.length,
        "holdout_count" => holdout_ids.length,
        "train_dev_count" => train_dev_ids.length,
        "holdout_app_ids" => holdout_app_ids,
        "train_dev_app_ids" => train_dev_app_ids,
        "holdout_ids" => holdout_ids,
        "train_dev_ids" => train_dev_ids,
        "split_sha256" => Digest::SHA256.hexdigest(JSON.generate(split_payload))
      }
    end

    # Validates a saved/generated holdout split against its target list. Rejects
    # mixed apps (including one app appearing in both train_dev and holdout),
    # same app/file overlap, incomplete coverage, and target split conflicts.
    def validate_holdout_split!(targets, split)
      raise ArgumentError, "holdout split must be a Hash" unless split.is_a?(Hash)

      normalized = Array(targets).map { |t| normalize_split_target(t) }
      duplicate_ids = normalized.group_by { |t| t["id"] }.select { |_id, rows| rows.length > 1 }.keys
      raise ArgumentError, "duplicate target ids in holdout split validation: #{duplicate_ids.join(', ')}" unless duplicate_ids.empty?

      holdout_ids = Array(split["holdout_ids"]).map(&:to_s)
      train_dev_ids = Array(split["train_dev_ids"]).map(&:to_s)
      if holdout_ids.uniq.length != holdout_ids.length || train_dev_ids.uniq.length != train_dev_ids.length
        raise ArgumentError, "holdout split contains duplicate target ids within a side"
      end
      overlap_ids = holdout_ids & train_dev_ids
      raise ArgumentError, "holdout split target overlap: #{overlap_ids.join(', ')}" unless overlap_ids.empty?

      all_ids = normalized.map { |t| t["id"] }.sort
      union_ids = (holdout_ids | train_dev_ids).sort
      missing = all_ids - union_ids
      extra = union_ids - all_ids
      unless missing.empty? && extra.empty?
        raise ArgumentError, "holdout split target coverage mismatch (missing=#{missing.join(',')}, extra=#{extra.join(',')})"
      end

      by_id = normalized.to_h { |t| [t["id"], t] }
      holdout_set = holdout_ids.to_h { |id| [id, true] }

      holdout_apps = holdout_ids.map { |id| by_id.fetch(id)["app_id"] }.uniq.sort
      train_apps = train_dev_ids.map { |id| by_id.fetch(id)["app_id"] }.uniq.sort
      mixed_apps = holdout_apps & train_apps
      unless mixed_apps.empty?
        raise ArgumentError, "holdout split mixes app(s) across development and holdout: #{mixed_apps.join(', ')}"
      end

      file_holdout = holdout_ids.map { |id| [by_id.fetch(id)["app_id"], by_id.fetch(id)["file_path"]] }.reject { |_a, f| f.empty? }
      file_train = train_dev_ids.map { |id| [by_id.fetch(id)["app_id"], by_id.fetch(id)["file_path"]] }.reject { |_a, f| f.empty? }
      mixed_files = (file_holdout & file_train).uniq
      unless mixed_files.empty?
        raise ArgumentError, "same app/file appears in both development and holdout: #{mixed_files.map { |a, f| "#{a}:#{f}" }.join(', ')}"
      end

      normalized.each do |target|
        side = holdout_set[target["id"]] ? "holdout" : "train_dev"
        explicit = target["explicit_split"]
        next if explicit.nil?

        expected_side = explicit == "holdout" ? "holdout" : "train_dev"
        if side != expected_side
          raise ArgumentError, "target #{target['id']} labeled #{explicit} is placed in #{side}"
        end
      end

      if split["holdout_app_ids"].is_a?(Array) && Array(split["holdout_app_ids"]).map(&:to_s).uniq.sort != holdout_apps
        raise ArgumentError, "holdout split holdout_app_ids does not match target app assignment"
      end
      if split["train_dev_app_ids"].is_a?(Array) && Array(split["train_dev_app_ids"]).map(&:to_s).uniq.sort != train_apps
        raise ArgumentError, "holdout split train_dev_app_ids does not match target app assignment"
      end

      {
        "app_disjoint" => true,
        "file_disjoint" => true,
        "same_app_or_file_disjoint" => true,
        "target_coverage_complete" => true,
        "holdout_app_ids" => holdout_apps,
        "train_dev_app_ids" => train_apps,
        "holdout_count" => holdout_ids.length,
        "train_dev_count" => train_dev_ids.length
      }
    end

    # Classifies historical defect entries strictly into the 7 allowed categories.
    # Never inflates `actual_defect` without explicit verification evidence;
    # entries without verified reproduction/commit evidence remain `pending_review`.
    def reclassify_historical_defects(registry, evidence_by_id: {})
      entries = []
      counts = RECLASSIFICATION_LABELS.to_h { |k| [k, 0] }

      Array(registry["apps"]).each do |app|
        Array(app["historical_defects"]).each do |d|
          id = d.fetch("id")
          ev = evidence_by_id[id]
          label, rationale = classify_single_defect(d, ev)
          counts[label] += 1
          entries << {
            "target_id" => id,
            "app_id" => app["id"],
            "fix_commit" => d["fix_commit"],
            "file_path" => d["file_path"],
            "reclassification" => label,
            "rationale" => rationale
          }
        end
      end

      {
        "schema_version" => 1,
        "kind" => "rails_formal_gap_47_defect_reclassification",
        "total_historical_entries" => entries.length,
        "allowed_labels" => RECLASSIFICATION_LABELS,
        "counts" => counts,
        "entries" => entries
      }
    end

    def classify_single_defect(defect, ev)
      if ev.is_a?(Hash) && RECLASSIFICATION_LABELS.include?(ev["label"])
        return [ev["label"], ev["rationale"].to_s]
      end

      msg = defect["commit_message"].to_s.strip
      return ["pending_review", "no_verified_reproduction_or_commit_message"] if msg.empty?

      lower = msg.downcase
      if lower.include?("refactor") || lower.include?("rename") || lower.include?("cleanup")
        ["refactoring", "commit_message_indicates_refactoring"]
      elsif lower.include?("1 + n") || lower.include?("n+1") || lower.include?("perf") || lower.include?("performance")
        ["performance_improvement", "commit_message_indicates_performance"]
      elsif lower.start_with?("feat") || lower.include?("add ") || lower.include?("advisories")
        ["feature_addition", "commit_message_indicates_feature_addition"]
      else
        ["pending_review", "requires_independent_reproduction_before_confirming_actual_defect"]
      end
    end
  end
end
