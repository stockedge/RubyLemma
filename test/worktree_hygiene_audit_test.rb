# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/worktree_hygiene_audit"

class WorktreeHygieneAuditTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/worktree_hygiene_audit.rb", __dir__)

  def git!(dir, *args)
    out, err, st = Open3.capture3("git", "-C", dir, *args)
    raise "git #{args.join(' ')} failed: #{out}\n#{err}" unless st.success?

    out
  end

  def test_classifies_primary_clean_dirty_unmerged_and_ghost_worktrees_non_destructively
    Dir.mktmpdir("w209_synthetic_") do |tmp|
      main_repo = File.join(tmp, "repo")
      FileUtils.mkdir_p(main_repo)
      git!(main_repo, "init", "-b", "main")
      git!(main_repo, "config", "user.email", "ci@example.com")
      git!(main_repo, "config", "user.name", "CI")
      File.write(File.join(main_repo, "README.md"), "hello\n", encoding: "UTF-8")
      git!(main_repo, "add", "README.md")
      git!(main_repo, "commit", "-m", "initial")

      clean_wt = File.join(tmp, "wt_clean")
      dirty_wt = File.join(tmp, "wt_dirty")
      ahead_wt = File.join(tmp, "wt_ahead")
      ghost_wt = File.join(tmp, "wt_ghost")

      git!(main_repo, "worktree", "add", "-b", "br-clean", clean_wt, "main")
      git!(main_repo, "worktree", "add", "-b", "br-dirty", dirty_wt, "main")
      git!(main_repo, "worktree", "add", "-b", "br-ahead", ahead_wt, "main")
      git!(main_repo, "worktree", "add", "-b", "br-ghost", ghost_wt, "main")

      # Dirty worktree: uncommitted file
      File.write(File.join(dirty_wt, "wip.txt"), "unfinished\n", encoding: "UTF-8")

      # Ahead worktree: unique commit not on main
      File.write(File.join(ahead_wt, "feature.txt"), "unique\n", encoding: "UTF-8")
      git!(ahead_wt, "add", "feature.txt")
      git!(ahead_wt, "commit", "-m", "unique commit")

      # Ghost worktree: directory removed without git worktree prune
      FileUtils.rm_rf(ghost_wt)

      report = RailsFormal::WorktreeHygieneAudit.audit(root: main_repo, base_ref: "main")
      assert_equal "audited", report["status"]
      assert_equal true, report["non_destructive"]
      assert_equal 0, report["destructive_actions_performed"]
      assert_equal true, report["user_paths_redacted"]
      assert_equal 5, report["total_worktrees"]

      by_label = report.fetch("worktrees").each_with_object({}) { |w, h| h[w["label"]] = w }
      assert_equal "primary_workspace", by_label.dig("repo", "classification")
      assert_equal false, by_label.dig("repo", "safe_to_remove")

      assert_equal "clean_merged_safe_to_remove", by_label.dig("wt_clean", "classification")
      assert_equal true, by_label.dig("wt_clean", "safe_to_remove")

      assert_equal "dirty_wip_preserve", by_label.dig("wt_dirty", "classification")
      assert_equal false, by_label.dig("wt_dirty", "safe_to_remove")
      assert_equal 1, by_label.dig("wt_dirty", "dirty_count")

      assert_equal "unmerged_ahead_preserve", by_label.dig("wt_ahead", "classification")
      assert_equal false, by_label.dig("wt_ahead", "safe_to_remove")
      assert_equal 1, by_label.dig("wt_ahead", "ahead_of_base")
      assert_equal 1, by_label.dig("wt_ahead", "missing_in_base_files")

      assert_equal "ghost_prunable", by_label.dig("wt_ghost", "classification")
      assert_equal true, by_label.dig("wt_ghost", "safe_to_remove")
      assert_equal false, by_label.dig("wt_ghost", "exists")

      # Confirm dirty and ahead worktrees were NOT touched/deleted
      assert File.file?(File.join(dirty_wt, "wip.txt"))
      assert File.file?(File.join(ahead_wt, "feature.txt"))

      # Verify lossless archive backup for both dirty and unmerged ahead worktrees
      archive_dir = File.join(tmp, "archive")
      dirty_meta = RailsFormal::WorktreeHygieneAudit.archive_worktree!(
        root: main_repo, worktree_path: dirty_wt, archive_dir: archive_dir, base_ref: "main"
      )
      assert_equal 1, dirty_meta["dirty_count"]
      assert_equal 1, dirty_meta.dig("artifacts", "copied_files_count")
      assert File.file?(File.join(archive_dir, "wt_dirty", "files", "wip.txt"))

      ahead_meta = RailsFormal::WorktreeHygieneAudit.archive_worktree!(
        root: main_repo, worktree_path: ahead_wt, archive_dir: archive_dir, base_ref: "main"
      )
      assert_equal 1, ahead_meta["ahead_of_base"]
      assert_equal 64, ahead_meta.dig("artifacts", "bundle_sha256").to_s.length
      assert File.file?(File.join(archive_dir, "wt_ahead", "branch.bundle"))

      br = RailsFormal::WorktreeHygieneAudit.audit_branches(root: main_repo, base_ref: "main", exclude_prefixes: [])
      assert_equal "audited", br["status"]
      assert_equal 1, br["active_count"]
      assert_equal 3, br["merged_stale_count"]
      assert_equal 1, br["unmerged_stale_count"]
    end
  end

  def test_live_repo_audit_and_cli_redact_user_home_paths
    home = Dir.home.to_s
    home_forward = home.tr("\\", "/")

    _out_bad, _err_bad, status_bad = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status_bad.exitstatus

    Dir.mktmpdir("w209_cli_") do |dir|
      md_path = File.join(dir, "inventory.md")
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, dir, "--markdown", md_path)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"

      summary = JSON.parse(out)
      assert_equal "audited", summary["status"]
      assert_equal true, summary["non_destructive"]
      assert_equal 0, summary["destructive_actions_performed"]
      assert_equal true, summary["user_paths_redacted"]
      assert summary["total_worktrees"] >= 1

      raw_json = File.read(File.join(dir, "worktree_hygiene_audit.json"), encoding: "UTF-8")
      raw_md = File.read(md_path, encoding: "UTF-8")
      unless home.empty?
        refute_includes raw_json, home
        refute_includes raw_json, home_forward
        refute_includes raw_md, home
        refute_includes raw_md, home_forward
      end
      assert_includes raw_md, "# Git Worktree Hygiene Inventory (W209)"
    end
  end
end
