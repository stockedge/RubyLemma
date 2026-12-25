# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/generic_semantic_analyzer"

class GenericSemanticAnalyzerTest < Minitest::Test
  A = RailsFormal::GenericSemanticAnalyzer
  ROOT = File.expand_path("..", __dir__)

  def test_unknown_ruby_rails_code_detects_all_seven_semantic_classes_and_clears_when_fixed
    buggy = <<~RUBY
      class UnknownService
        def fresh?(published_at)
          published_at <= 2.hours
        end

        def normalize
          params[:code].strip
        end

        def render_tpl(tpl, user_val)
          tpl.gsub("%{x}", CGI.escapeHTML(user_val))
        end

        def list_members
          Account.joins(:roles).where(active: true)
        end

        def apply_state(items)
          buf = items.select(&:valid?)
          buf = Wrapper.new(buf)
        end

        def update_item
          if invalid?
            render json: { error: "bad" }, status: :unprocessable_entity
          end
          persist_changes!
        end

        def bump(key, delta)
          Metric.upsert({ key: key, total: delta }, on_duplicate: Arel.sql("total = total + 1"))
        end
      end
    RUBY

    fixed = <<~RUBY
      class UnknownService
        def fresh?(published_at)
          published_at > 2.hours.ago
        end

        def normalize
          params[:code].to_s.strip
        end

        def render_tpl(tpl, user_val)
          tpl.gsub("%{x}") { CGI.escapeHTML(user_val) }
        end

        def list_members
          Account.joins(:roles).where(active: true).distinct
        end

        def apply_state(items)
          buf = items.select(&:valid?)
          @wrapped = Wrapper.new(buf)
        end

        def update_item
          if invalid?
            render json: { error: "bad" }, status: :unprocessable_entity and return
          end
          persist_changes!
        end

        def bump(key, delta)
          Metric.upsert({ key: key, total: delta }, on_duplicate: Arel.sql("total = total + excluded.total"))
        end
      end
    RUBY

    res_buggy = A.analyze_source(buggy)
    buggy_ids = res_buggy["findings"].map { |f| f["check_id"] }.uniq.sort
    expected_ids = %w[
      activerecord_joins_without_distinct
      dead_local_reassignment
      gsub_dynamic_replacement
      render_or_head_without_return
      time_compared_with_duration
      unsafe_params_nil_dereference
      upsert_constant_increment_with_amount_param
    ]
    assert_equal expected_ids, buggy_ids

    res_fixed = A.analyze_source(fixed)
    assert_equal 0, res_fixed["finding_count"], "fixed code must have zero findings, got: #{res_fixed['findings']}"
  end

  def test_real_oss_before_vs_after_files_show_semantic_delta
    pairs = [
      ["lobsters_defect_11", "story_before.rb", "story_after.rb", "time_compared_with_duration"],
      ["lobsters_defect_12", "keystore_before.rb", "keystore_after.rb", "upsert_constant_increment_with_amount_param"],
      ["lobsters_defect_15", "inbox_controller_before.rb", "inbox_controller_after.rb", "dead_local_reassignment"],
      ["lobsters_defect_19", "invitations_controller_before.rb", "invitations_controller_after.rb", "unsafe_params_nil_dereference"],
      ["rubygems_org_defect_07", "rubygem_transfer_before.rb", "rubygem_transfer_after.rb", "activerecord_joins_without_distinct"],
      ["chatwoot_defect_20", "portal_article_markdown_renderer_before.rb", "portal_article_markdown_renderer_after.rb", "gsub_dynamic_replacement"]
    ]

    pairs.each do |case_id, bf, af, expected_check|
      b_path = File.join(ROOT, "external_evaluations", "phase1_repro", case_id, "upstream", bf)
      a_path = File.join(ROOT, "external_evaluations", "phase1_repro", case_id, "upstream", af)

      b_count = A.analyze_file(b_path)["findings"].count { |f| f["check_id"] == expected_check }
      a_count = A.analyze_file(a_path)["findings"].count { |f| f["check_id"] == expected_check }

      assert b_count > a_count, "#{case_id}: expected #{expected_check} count to drop after fix (before=#{b_count}, after=#{a_count})"
    end
  end

  def test_unsupported_dynamic_constructs_are_explicitly_reported_never_ignored
    dynamic_code = <<~RUBY
      class MetaBox
        define_method(:dyn) { |x| send(x) }
        def run(str)
          eval(str)
        end
      end
    RUBY

    res = A.analyze_source(dynamic_code)
    assert_equal "analyzed_with_unsupported_constructs", res["status"]
    constructs = res["unsupported_constructs"].map { |u| u["construct"] }.sort
    assert_equal %w[define_method eval send], constructs
    refute_empty res.dig("capability_matrix", "supported_semantic_checks")
    refute_empty res.dig("capability_matrix", "explicitly_unsupported_constructs")
  end

  def test_counterexample_driven_fp_refinements_time_diff_and_guarded_params
    safe_code = <<~RUBY
      class GuardedController
        def edited?(last_edited_at, created_at)
          last_edited_at - created_at > 1.minute
        end

        def search
          return nil unless params[:email].present?
          params[:email].strip.downcase
        end

        def lookup
          if params[:name]
            params[:name].downcase
          end
        end
      end
    RUBY

    res = A.analyze_source(safe_code)
    assert_equal 0, res["finding_count"], "guarded params and Time-Time duration comparison must not trigger FPs: #{res['findings']}"
  end

  def test_global_state_mutation_without_ensure_detected_and_cleared_with_ensure
    buggy = <<~RUBY
      class AuditWorker
        def backfill(rec)
          AuditWorker.enabled = false
          rec.save!
          AuditWorker.enabled = true
        end
      end
    RUBY

    fixed = <<~RUBY
      class AuditWorker
        def backfill(rec)
          AuditWorker.enabled = false
          rec.save!
        ensure
          AuditWorker.enabled = true
        end
      end
    RUBY

    res_b = A.analyze_source(buggy)
    assert_equal ["global_state_mutation_without_ensure"], res_b["findings"].map { |f| f["check_id"] }
    res_f = A.analyze_source(fixed)
    assert_equal 0, res_f["finding_count"]
  end
end
