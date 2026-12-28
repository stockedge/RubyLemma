# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"

module RailsFormal
  # W209 (A6): Non-destructive Git worktree hygiene inventory & safety auditor.
  #
  # Classifies every registered worktree into:
  #   - primary_workspace
  #   - ghost_prunable (directory missing on disk)
  #   - clean_merged_safe_to_remove (0 dirty files AND 0 commits ahead of base ref)
  #   - dirty_wip_preserve (uncommitted/untracked changes present -> NEVER auto-delete)
  #   - unmerged_ahead_preserve (unique commits ahead of base ref -> NEVER auto-delete)
  #
  # Always redacts local user home paths so zero local username / PII leaks into
  # JSON or Markdown reports.
  module WorktreeHygieneAudit
    module_function

    USER_PATH_PATTERNS = [
      %r{[A-Za-z]:[/\\]Users[/\\][^/\\\s]+},
      %r{/Users/[^/\s]+},
      %r{/home/[^/\s]+}
    ].freeze

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def redact_path(path)
      str = path.to_s.tr("\\", "/")
      USER_PATH_PATTERNS.each do |pat|
        str = str.gsub(pat, "<redacted-user>")
      end
      str
    end

    def parse_porcelain(text)
      entries = []
      current = {}
      text.to_s.each_line do |raw_line|
        line = raw_line.chomp
        if line.empty?
          unless current.empty?
            entries << current
            current = {}
          end
        elsif line.start_with?("worktree ")
          unless current.empty?
            entries << current
            current = {}
          end
          current["path"] = line.delete_prefix("worktree ").strip
        elsif line.start_with?("HEAD ")
          current["head"] = line.delete_prefix("HEAD ").strip
        elsif line.start_with?("branch ")
          current["branch"] = line.delete_prefix("branch ").strip
        elsif line == "detached"
          current["branch"] = "(detached)"
        elsif line == "bare"
          current["bare"] = true
        elsif line.start_with?("prunable")
          current["git_prunable"] = true
        end
      end
      entries << current unless current.empty?
      entries
    end

    def detect_base_ref(root)
      %w[main master HEAD].each do |candidate|
        _out, _err, st = Open3.capture3("git", "-C", root, "rev-parse", "--verify", "--quiet", candidate)
        return candidate if st.success?
      end
      "HEAD"
    end

    def inspect_worktree(root, base_ref, entry, is_primary:)
      path = entry.fetch("path")
      head = entry["head"].to_s
      branch = entry["branch"].to_s
      branch_short = branch.start_with?("refs/heads/") ? branch.delete_prefix("refs/heads/") : branch
      exists = File.directory?(path)

      unless exists
        return {
          "label" => File.basename(path),
          "redacted_path" => redact_path(path),
          "branch" => branch_short,
          "head_short" => head[0, 8],
          "exists" => false,
          "dirty_count" => 0,
          "ahead_of_base" => 0,
          "classification" => "ghost_prunable",
          "safe_to_remove" => true,
          "recommended_action" => "git worktree prune"
        }
      end

      status_out, _status_err, status_st = Open3.capture3("git", "-C", path, "status", "--porcelain")
      dirty_lines = status_st.success? ? status_out.lines.map(&:chomp).reject(&:empty?) : []
      dirty_count = dirty_lines.size

      ahead = 0
      if !head.empty?
        ahead_out, _ahead_err, ahead_st = Open3.capture3(
          "git", "-C", root, "rev-list", "--count", "#{base_ref}..#{head}"
        )
        ahead = ahead_out.strip.to_i if ahead_st.success?
      end

      missing_in_base = 0
      if !is_primary && ahead > 0 && !head.empty?
        mb_out, _mb_err, mb_st = Open3.capture3("git", "-C", root, "merge-base", base_ref, head)
        if mb_st.success?
          mb = mb_out.strip
          changed_out, _ce, cst = Open3.capture3("git", "-C", root, "diff", "--name-only", "#{mb}..#{head}")
          if cst.success?
            changed_files = changed_out.lines.map(&:strip).reject(&:empty?)
            missing_in_base = changed_files.count { |rel| !File.exist?(File.join(root, rel)) }
          end
        end
      end

      classification, safe, action =
        if is_primary
          ["primary_workspace", false, "keep (primary)"]
        elsif dirty_count > 0
          ["dirty_wip_preserve", false, "preserve (review uncommitted WIP before any cleanup)"]
        elsif ahead > 0
          ["unmerged_ahead_preserve", false, "preserve (review unmerged commits before any cleanup)"]
        else
          ["clean_merged_safe_to_remove", true, "safe to remove via git worktree remove"]
        end

      {
        "label" => File.basename(path),
        "redacted_path" => redact_path(path),
        "branch" => branch_short,
        "head_short" => head[0, 8],
        "exists" => true,
        "dirty_count" => dirty_count,
        "ahead_of_base" => ahead,
        "missing_in_base_files" => missing_in_base,
        "classification" => classification,
        "safe_to_remove" => safe,
        "recommended_action" => action
      }
    end

    def audit(root: repo_root, base_ref: nil, exclude_label_prefix: nil)
      abs_root = File.expand_path(root)
      resolved_base = base_ref || detect_base_ref(abs_root)
      porcelain, stderr, status = Open3.capture3("git", "-C", abs_root, "worktree", "list", "--porcelain")
      raise "git worktree list failed: #{stderr}" unless status.success?

      raw_entries = parse_porcelain(porcelain)
      norm_root = abs_root.tr("\\", "/").downcase

      inspected = raw_entries.filter_map.with_index do |entry, idx|
        norm_entry = File.expand_path(entry.fetch("path")).tr("\\", "/").downcase
        is_primary = (idx == 0) || (norm_entry == norm_root)
        label = File.basename(entry.fetch("path"))
        next if !is_primary && exclude_label_prefix && label.start_with?(exclude_label_prefix)

        inspect_worktree(abs_root, resolved_base, entry, is_primary: is_primary)
      end

      counts = Hash.new(0)
      inspected.each { |w| counts[w.fetch("classification")] += 1 }

      {
        "schema_version" => 1,
        "work_id" => "W209",
        "status" => "audited",
        "non_destructive" => true,
        "destructive_actions_performed" => 0,
        "user_paths_redacted" => true,
        "base_ref" => resolved_base,
        "total_worktrees" => inspected.size,
        "counts" => {
          "primary_workspace" => counts["primary_workspace"],
          "ghost_prunable" => counts["ghost_prunable"],
          "clean_merged_safe_to_remove" => counts["clean_merged_safe_to_remove"],
          "dirty_wip_preserve" => counts["dirty_wip_preserve"],
          "unmerged_ahead_preserve" => counts["unmerged_ahead_preserve"]
        },
        "worktrees" => inspected
      }
    end

    def render_markdown(report)
      counts = report.fetch("counts")
      lines = [
        "# Git Worktree Hygiene Inventory (W209)",
        "",
        "- **Mode**: Non-destructive audit (`destructive_actions_performed: 0`, `user_paths_redacted: true`)",
        "- **Base ref**: `#{report.fetch('base_ref')}`",
        "- **Total worktrees audited**: #{report.fetch('total_worktrees')}",
        "- **Summary**:",
        "  - `primary_workspace`: #{counts.fetch('primary_workspace')}",
        "  - `clean_merged_safe_to_remove`: #{counts.fetch('clean_merged_safe_to_remove')}",
        "  - `ghost_prunable`: #{counts.fetch('ghost_prunable')}",
        "  - `dirty_wip_preserve` (protected): #{counts.fetch('dirty_wip_preserve')}",
        "  - `unmerged_ahead_preserve` (protected): #{counts.fetch('unmerged_ahead_preserve')}",
        "",
        "| Label | Branch | HEAD | Dirty | Ahead | Missing in Base | Classification | Action |",
        "|---|---|---|---:|---:|---:|---|---|"
      ]

      report.fetch("worktrees").each do |wt|
        lines << "| `#{wt['label']}` | `#{wt['branch']}` | `#{wt['head_short']}` | #{wt['dirty_count']} | #{wt['ahead_of_base']} | #{wt['missing_in_base_files'] || 0} | `#{wt['classification']}` | #{wt['recommended_action']} |"
      end
      lines << ""
      lines.join("\n")
    end

    def archive_worktree!(root:, worktree_path:, archive_dir:, base_ref: nil)
      abs_root = File.expand_path(root)
      resolved_base = base_ref || detect_base_ref(abs_root)
      abs_wt = File.expand_path(worktree_path)
      label = File.basename(abs_wt)
      dest = File.join(archive_dir, label)
      FileUtils.mkdir_p(dest)

      head_out, _he, hst = Open3.capture3("git", "-C", abs_wt, "rev-parse", "HEAD")
      head = hst.success? ? head_out.strip : ""
      branch_out, _be, bst = Open3.capture3("git", "-C", abs_wt, "symbolic-ref", "--short", "HEAD")
      branch = bst.success? ? branch_out.strip : "(detached)"

      status_out, _se, sst = Open3.capture3("git", "-C", abs_wt, "status", "--porcelain")
      dirty_lines = sst.success? ? status_out.lines.map(&:chomp).reject(&:empty?) : []

      artifacts = {}
      if !dirty_lines.empty?
        File.binwrite(File.join(dest, "status.txt"), dirty_lines.join("\n") + "\n")
        diff_out, _de, _dst = Open3.capture3("git", "-C", abs_wt, "diff", "HEAD")
        diff_path = File.join(dest, "tracked.diff")
        File.binwrite(diff_path, diff_out)
        artifacts["tracked_diff_sha256"] = Digest::SHA256.hexdigest(diff_out)

        copied = []
        dirty_lines.each do |line|
          rel = line[3..].to_s.strip
          rel = rel.split(" -> ").last.to_s.delete_prefix("\"").delete_suffix("\"")
          next if rel.empty? || rel.start_with?(".lake/") || rel.start_with?(".wrangler/")

          src_file = File.join(abs_wt, rel)
          next unless File.exist?(src_file)

          dst_file = File.join(dest, "files", rel)
          FileUtils.mkdir_p(File.dirname(dst_file))
          if File.directory?(src_file)
            FileUtils.cp_r(src_file, dst_file)
          else
            FileUtils.cp(src_file, dst_file)
          end
          copied << rel
        end
        artifacts["copied_files_count"] = copied.size
      end

      ahead = 0
      unless head.empty?
        ahead_out, _ae, ast = Open3.capture3("git", "-C", abs_root, "rev-list", "--count", "#{resolved_base}..#{head}")
        ahead = ahead_out.strip.to_i if ast.success?
      end

      if ahead > 0 && !head.empty?
        bundle_path = File.join(dest, "branch.bundle")
        ref_spec = branch == "(detached)" ? "HEAD" : branch
        _bo, be, bst2 = Open3.capture3("git", "-C", abs_wt, "bundle", "create", bundle_path, "#{resolved_base}..#{ref_spec}")
        raise "git bundle create failed for #{label}: #{be}" unless bst2.success? && File.file?(bundle_path)

        artifacts["bundle_sha256"] = Digest::SHA256.file(bundle_path).hexdigest
      end

      meta = {
        "label" => label,
        "redacted_path" => redact_path(abs_wt),
        "branch" => branch,
        "head" => head,
        "dirty_count" => dirty_lines.size,
        "ahead_of_base" => ahead,
        "artifacts" => artifacts
      }
      File.binwrite(File.join(dest, "metadata.json"), JSON.pretty_generate(meta))
      meta
    end

    def audit_branches(root: repo_root, base_ref: nil, exclude_prefixes: %w[opt2/ feat/])
      abs_root = File.expand_path(root)
      resolved_base = base_ref || detect_base_ref(abs_root)
      out, err, st = Open3.capture3("git", "-C", abs_root, "for-each-ref", "--format=%(refname:short)|%(objectname:short)", "refs/heads/")
      raise "git for-each-ref failed: #{err}" unless st.success?

      merged_stale = []
      unmerged_stale = []
      active = []

      out.lines.map(&:strip).reject(&:empty?).each do |line|
        branch, sha = line.split("|", 2)
        if branch == resolved_base || exclude_prefixes.any? { |p| branch.start_with?(p) }
          active << { "branch" => branch, "head_short" => sha }
          next
        end
        ahead_out, _, ast = Open3.capture3("git", "-C", abs_root, "rev-list", "--count", "#{resolved_base}..#{branch}")
        ahead = ast.success? ? ahead_out.strip.to_i : 0
        entry = { "branch" => branch, "head_short" => sha, "ahead_of_base" => ahead }
        if ahead == 0
          merged_stale << entry
        else
          unmerged_stale << entry
        end
      end

      {
        "status" => "audited",
        "base_ref" => resolved_base,
        "active_count" => active.size,
        "merged_stale_count" => merged_stale.size,
        "unmerged_stale_count" => unmerged_stale.size,
        "active" => active,
        "merged_stale" => merged_stale,
        "unmerged_stale" => unmerged_stale
      }
    end

    def cli(argv)
      return 2 unless argv.length == 1 || (argv.length == 3 && argv[1] == "--markdown")

      output_dir = argv[0]
      md_path = argv.length == 3 ? argv[2] : nil
      FileUtils.mkdir_p(output_dir)

      report = audit
      File.binwrite(File.join(output_dir, "worktree_hygiene_audit.json"), JSON.pretty_generate(report))
      if md_path
        FileUtils.mkdir_p(File.dirname(md_path))
        File.binwrite(md_path, render_markdown(report))
      end

      puts JSON.generate({
        "status" => report["status"],
        "non_destructive" => report["non_destructive"],
        "destructive_actions_performed" => report["destructive_actions_performed"],
        "user_paths_redacted" => report["user_paths_redacted"],
        "total_worktrees" => report["total_worktrees"],
        "counts" => report["counts"]
      })
      0
    end
  end
end
