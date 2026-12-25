# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/gap_47_leak_free_input"
require_relative "../lib/rails_formal/gap_47_independent_audit"

class Gap47LeakFreeInputTest < Minitest::Test
  def test_symmetric_input_passes_leakage_audit_and_strips_future_fields
    observed_keys = []
    targets = [
      {
        "id" => "app_defect_01",
        "app_id" => "app",
        "file_path" => "app/models/a.rb",
        "commit" => "abc123",
        "ground_truth" => "defect",
        "changed_lines" => [42, 43],
        "fix_commit" => "def456"
      },
      {
        "id" => "app_control_01",
        "app_id" => "app",
        "file_path" => "app/models/b.rb",
        "commit" => "abc123",
        "ground_truth" => "control",
        "changed_lines" => []
      }
    ]

    result = RailsFormal::Gap47LeakFreeInput.build_symmetric_inputs(
      targets: targets,
      max_lines: 40,
      source_loader: lambda { |sanitized|
        observed_keys << sanitized.keys.sort
        "class Sample\n  def f(x)\n    x + 1\n  end\nend\n"
      }
    )

    observed_keys.each do |keys|
      assert_equal %w[app_id commit file_path target_id], keys, "future-diff/label fields must never reach source_loader"
    end

    audit = RailsFormal::Gap47IndependentAudit.inspect_input_generation(input_manifest: result["manifest"])
    assert_equal "verified_no_leakage_in_inspected_evidence", audit["status"]
    assert_equal true, audit["safe_confirmed"]
    assert_equal false, audit["leakage_detected"]
    assert_equal true, audit["symmetric"]
  end

  def test_negative_contaminated_manifest_rejected_by_audit
    contaminated = {
      "uses_future_changed_lines" => true,
      "uses_after_commit_or_patch" => false,
      "includes_ground_truth_or_commit_subject" => false,
      "defect_window_strategy" => "changed_lines_pm10",
      "control_window_strategy" => "head_lines_80"
    }

    audit = RailsFormal::Gap47IndependentAudit.inspect_input_generation(input_manifest: contaminated)
    assert_equal "leakage_detected", audit["status"]
    assert_equal false, audit["safe_confirmed"]
    refute_empty audit["violations"]
    refute_empty audit["symmetry_mismatches"]
  end

  def test_holdout_split_is_deterministic_and_disjoint
    ids = (1..40).map { |i| { "id" => format("target_%02d", i) } }
    s1 = RailsFormal::Gap47LeakFreeInput.split_holdout(ids, holdout_ratio: 0.25)
    s2 = RailsFormal::Gap47LeakFreeInput.split_holdout(ids.reverse, holdout_ratio: 0.25)

    assert_equal s1["split_sha256"], s2["split_sha256"]
    assert_equal 10, s1["holdout_count"]
    assert_equal 30, s1["train_dev_count"]
    assert_empty(s1["holdout_ids"] & s1["train_dev_ids"])
    assert_equal true, s1["app_level_disjoint"]
  end

  def test_holdout_split_is_app_level_and_never_mixes_same_app_targets
    targets = [
      { "id" => "mastodon_d1", "app_id" => "mastodon", "file_path" => "app/models/a.rb", "split" => "development" },
      { "id" => "mastodon_c1", "app_id" => "mastodon", "file_path" => "app/models/b.rb", "split" => "development" },
      { "id" => "lobsters_d1", "app_id" => "lobsters", "file_path" => "app/models/c.rb", "split" => "development" },
      { "id" => "chatwoot_d1", "app_id" => "chatwoot", "file_path" => "app/models/d.rb", "split" => "holdout" },
      { "id" => "chatwoot_c1", "app_id" => "chatwoot", "file_path" => "app/models/e.rb", "split" => "holdout" },
      { "id" => "discourse_d1", "app_id" => "discourse", "file_path" => "app/models/f.rb", "split" => "holdout" }
    ]

    split = RailsFormal::Gap47LeakFreeInput.split_holdout(targets, holdout_ratio: 0.25)
    assert_equal %w[chatwoot discourse], split["holdout_app_ids"]
    assert_equal %w[lobsters mastodon], split["train_dev_app_ids"]
    assert_equal 3, split["holdout_count"]
    assert_equal 3, split["train_dev_count"]
    assert_equal %w[chatwoot_c1 chatwoot_d1 discourse_d1], split["holdout_ids"]
    assert_equal %w[lobsters_d1 mastodon_c1 mastodon_d1], split["train_dev_ids"]
    assert_empty(split["holdout_app_ids"] & split["train_dev_app_ids"])

    holdout_apps = split["holdout_ids"].map { |id| targets.find { |t| t["id"] == id }["app_id"] }.uniq
    train_apps = split["train_dev_ids"].map { |id| targets.find { |t| t["id"] == id }["app_id"] }.uniq
    assert_empty holdout_apps & train_apps
  end

  def test_holdout_split_rejects_mixed_app_labels_and_mixed_saved_split
    mixed_targets = [
      { "id" => "app_a_dev", "app_id" => "app_a", "file_path" => "app/models/a.rb", "split" => "development" },
      { "id" => "app_a_hold", "app_id" => "app_a", "file_path" => "app/models/b.rb", "split" => "holdout" }
    ]
    error = assert_raises(ArgumentError) do
      RailsFormal::Gap47LeakFreeInput.split_holdout(mixed_targets, holdout_ratio: 0.5)
    end
    assert_match(/spans development and holdout|mixed app split/, error.message)

    mixed_saved_split = {
      "holdout_ids" => ["app_a_hold"],
      "train_dev_ids" => ["app_a_dev"]
    }
    validation_error = assert_raises(ArgumentError) do
      RailsFormal::Gap47LeakFreeInput.validate_holdout_split!(mixed_targets, mixed_saved_split)
    end
    assert_match(/mixes app|development and holdout|labeled/, validation_error.message)

    # Even without explicit split labels in the targets, app-level validation
    # rejects a saved split that puts one app on both sides.
    unlabeled = mixed_targets.map { |t| t.reject { |key, _| key == "split" } }
    app_mix_error = assert_raises(ArgumentError) do
      RailsFormal::Gap47LeakFreeInput.validate_holdout_split!(unlabeled, mixed_saved_split)
    end
    assert_match(/mixes app/, app_mix_error.message)
  end

  def test_reclassification_never_inflates_actual_defect_without_evidence
    registry = {
      "apps" => [
        {
          "id" => "demo",
          "historical_defects" => [
            { "id" => "d1", "fix_commit" => "aaa", "file_path" => "a.rb", "commit_message" => "Fix bug" },
            { "id" => "d2", "fix_commit" => "bbb", "file_path" => "b.rb", "commit_message" => "Refactor helper" },
            { "id" => "d3", "fix_commit" => "ccc", "file_path" => "c.rb", "commit_message" => "Fix 1 + n query" }
          ]
        }
      ]
    }

    report = RailsFormal::Gap47LeakFreeInput.reclassify_historical_defects(registry)
    assert_equal 0, report.dig("counts", "actual_defect"), "unverified commit messages must stay pending_review"
    assert_equal 1, report.dig("counts", "pending_review")
    assert_equal 1, report.dig("counts", "refactoring")
    assert_equal 1, report.dig("counts", "performance_improvement")
  end
end
