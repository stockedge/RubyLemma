# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "pathname"
require "prism"
require_relative "evidence"

module RailsFormal
  # #13 (13.R1-R5) Independent source-inventory, AST assertion-inventory,
  # git provenance, and source-fragment authenticity verifier.
  #
  # Never trusts the submitted Evidence IR bundle as its own denominator or
  # self-computed evidence IDs as proof of fragment authenticity.
  module EvidenceIndependentVerifier
    DYNAMIC_ASSERTION_METHODS = %w[send public_send __send__ eval instance_eval class_eval module_eval].freeze
    DYNAMIC_RUBY_METHODS = %w[
      eval instance_eval class_eval module_eval send public_send __send__
      define_method define_singleton_method method_missing const_get const_set
    ].freeze
    DYNAMIC_RSPEC_STRUCTURES = %w[
      shared_examples shared_examples_for shared_context it_behaves_like include_examples include_context
      let let! before after around subject prepend_before append_before prepend_after append_after
      allow receive receive_messages double instance_double spy allow_any_instance_of expect_any_instance_of
      have_received
    ].freeze
    SUPPORTED_RSPEC_MATCHERS = %w[eq be be_truthy be_falsey be_falsy include a_collection_including change raise_error].freeze
    UNRESOLVED_RUBY_CALL_ALLOWLIST = (
      %w[
        require require_relative validates validate enum scope attr_reader attr_writer attr_accessor
        create_table change_table drop_table rename_table add_index remove_index add_foreign_key
        remove_foreign_key add_reference remove_reference add_column remove_column change_column
        rename_column add_timestamps remove_timestamps enable_extension disable_extension
      ] + RailsFormal::CALLBACK_NAMES + RailsFormal::ASSOCIATION_NAMES +
        RailsFormal::ROUTE_VERBS + RailsFormal::ROUTE_GROUPS + RailsFormal::JOB_DSL_NAMES +
        RailsFormal::MIGRATION_COLUMN_TYPES + RailsFormal::MIGRATION_OPERATIONS + %w[draw index references]
    ).uniq.freeze
    SUPPORTED_MINITEST_METHODS = %w[
      assert assert_equal assert_not_equal refute refute_equal assert_includes
      refute_includes assert_nil refute_nil assert_empty refute_empty assert_raises
      assert_instance_of assert_kind_of assert_operator assert_predicate
      assert_eq assert_true
    ].freeze

    module_function

    def git_repo?(root)
      return false unless root && File.directory?(root)

      stdout, _stderr, status = Open3.capture3("git", "-C", root, "rev-parse", "--is-inside-work-tree")
      status.success? && stdout.strip == "true"
    rescue Errno::ENOENT
      false
    end

    def verify_git_commit(root:, commit:)
      commit_str = commit.to_s.strip
      in_git = git_repo?(root)
      if commit_str.empty?
        return { "status" => "invalid", "in_git_repo" => in_git, "reason" => "repository commit is empty" }
      end

      unless in_git
        if commit_str == "unknown"
          return { "status" => "unverified_non_git", "in_git_repo" => false,
                   "reason" => "root is not a git repository and commit is unknown" }
        end

        return { "status" => "invalid", "in_git_repo" => false,
                 "reason" => "repository commit #{commit_str.inspect} cannot be verified outside a git repository" }
      end

      if commit_str == "unknown"
        return { "status" => "invalid", "in_git_repo" => true,
                 "reason" => "repository commit is 'unknown' inside a git repository" }
      end

      stdout, _stderr, status = Open3.capture3("git", "-C", root, "cat-file", "-t", commit_str)
      if status.success? && stdout.strip == "commit"
        resolved, _err, rev_status = Open3.capture3("git", "-C", root, "rev-parse", "#{commit_str}^{commit}")
        { "status" => "valid", "in_git_repo" => true, "resolved_commit" => rev_status.success? ? resolved.strip : commit_str }
      else
        { "status" => "invalid", "in_git_repo" => true,
          "reason" => "repository commit #{commit_str.inspect} does not exist in git history" }
      end
    end

    def verify_git_blob(root:, commit:, path:, expected_sha256:)
      return { "status" => "skipped", "reason" => "not a git repo" } unless git_repo?(root)

      stdout, _stderr, status = Open3.capture3("git", "-C", root, "show", "#{commit}:#{path}", binmode: true)
      unless status.success?
        return { "status" => "missing_in_commit", "reason" => "#{path} does not exist at commit #{commit}" }
      end

      blob_sha256 = Digest::SHA256.hexdigest(stdout)
      if expected_sha256 && blob_sha256 != expected_sha256
        { "status" => "mismatch", "blob_sha256" => blob_sha256, "expected_sha256" => expected_sha256,
          "reason" => "source #{path} sha256 does not match git blob at commit #{commit}" }
      else
        { "status" => "valid", "blob_sha256" => blob_sha256 }
      end
    end

    # 13.R1: Generate an independent file denominator from Git tree or filesystem.
    def source_inventory(root:, commit: nil, scope: nil)
      expanded_root = File.expand_path(root)
      scope = stringify_hash(scope || {})
      includes = Array(scope["include"]).map(&:to_s)
      excludes = Array(scope["exclude"]).map(&:to_s)
      authorized = Array(scope["authorized_exclusions"]).map { |item| stringify_hash(item) }
      allowed_classes = Array(scope["source_classes"]).map(&:to_s)
      use_git = scope["use_git_tree"] == true || (!commit.to_s.strip.empty? && commit != "unknown" && scope["source"] == "git_tree")

      raw_entries =
        if use_git && git_repo?(expanded_root) && !commit.to_s.strip.empty? && commit != "unknown"
          git_tree_entries(expanded_root, commit)
        else
          filesystem_entries(expanded_root)
        end

      authorized_by_path = {}
      unauthorized_exclusions = []
      authorized.each do |entry|
        path = normalize_relative_path(entry["path"].to_s)
        if entry["reason"].to_s.strip.empty? || entry["approved_by"].to_s.strip.empty?
          unauthorized_exclusions << { "path" => path, "reason" => "authorized exclusion missing reason or approved_by" }
        else
          authorized_by_path[path] = entry
        end
      end

      files = []
      excluded_files = []
      raw_entries.each do |entry|
        rel = entry.fetch("path")
        source_class = classify_source_path(rel)
        next unless allowed_classes.empty? || allowed_classes.include?(source_class)
        next unless includes.empty? || matches_any_pattern?(rel, includes)

        if matches_any_pattern?(rel, excludes)
          if authorized_by_path.key?(rel)
            excluded_files << entry.merge("source_class" => source_class, "authorized" => true,
                                          "authorization" => authorized_by_path[rel])
          else
            excluded_files << entry.merge("source_class" => source_class, "authorized" => false)
            unauthorized_exclusions << { "path" => rel, "reason" => "excluded from scope without authorization record" }
          end
          next
        end
        files << entry.merge("source_class" => source_class)
      end

      {
        "schema_version" => 1,
        "kind" => "rails_formal_independent_source_inventory",
        "origin" => use_git ? "git_tree" : "filesystem",
        "commit" => commit,
        "scope" => scope,
        "files" => files.sort_by { |item| item.fetch("path") },
        "excluded_files" => excluded_files.sort_by { |item| item.fetch("path") },
        "unauthorized_exclusions" => unauthorized_exclusions
      }
    end

    # 13.R2: Independent Prism AST assertion inventory for RSpec and Minitest.
    def assertion_inventory(path, root: Dir.pwd, commit: "unknown")
      actual_path = File.expand_path(path, root)
      relative = relative_path_from(actual_path, root)
      source_class = classify_source_path(relative)
      unless File.file?(actual_path)
        return { "path" => relative, "source_class" => source_class, "status" => "missing_file",
                 "assertions" => [], "dynamic_constructs" => [], "unsupported_assertions" => [] }
      end

      source = File.binread(actual_path).force_encoding("UTF-8")
      parsed = Prism.parse(source, filepath: actual_path)
      unless parsed.success?
        return { "path" => relative, "source_class" => source_class, "status" => "parse_error",
                 "assertions" => [], "dynamic_constructs" => [],
                 "unsupported_assertions" => [{ "line" => 1, "column" => 0, "kind" => "parse_error",
                                                "reason" => "Prism syntax error" }] }
      end

      assertions = []
      dynamic_constructs = []

      case source_class
      when "rspec"
        collect_rspec_inventory(parsed.value, relative, commit, assertions, dynamic_constructs)
      when "minitest"
        collect_minitest_inventory(parsed.value, source, relative, commit, assertions, dynamic_constructs)
      end

      unsupported = assertions.select { |item| item.fetch("classification") == "unsupported" }
      {
        "path" => relative,
        "source_class" => source_class,
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "status" => dynamic_constructs.empty? && unsupported.empty? ? "complete_static_subset" : "has_unsupported_or_dynamic",
        "assertions" => assertions,
        "dynamic_constructs" => dynamic_constructs,
        "unsupported_assertions" => unsupported
      }
    end

    # Full 13.R1-R5 independent verification of an Evidence IR bundle.
    def verify_bundle(document, root: Dir.pwd, scope: nil, independent_inventory: nil,
                      verify_git: :auto, verify_git_blobs: false)
      expanded_root = File.expand_path(root)
      issues = []
      sources = Array(document["sources"])
      coverage = Array(document["coverage"])
      evidence = Array(document["evidence"])
      repository_commit = document.dig("repository", "commit").to_s.strip

      # 13.R1: Git commit verification
      commit_check = verify_git_commit(root: expanded_root, commit: repository_commit)
      if verify_git == true && commit_check["status"] != "valid"
        issues << (commit_check["reason"] || "git commit verification failed")
      elsif verify_git == :auto && commit_check["status"] == "invalid"
        issues << commit_check.fetch("reason")
      end

      # 13.R1: Canonical path, duplicate normalized path, and symlink escape checks
      normalized_seen = {}
      sources.each do |source|
        raw_path = source["path"].to_s
        norm_path = normalize_relative_path(raw_path)
        if raw_path != norm_path || raw_path.include?("\\")
          issues << "source #{raw_path} is not a canonical normalized relative path (expected #{norm_path})"
        end
        if normalized_seen.key?(norm_path)
          issues << "duplicate normalized source path #{norm_path}"
        end
        normalized_seen[norm_path] = source

        actual_path = File.expand_path(raw_path, expanded_root)
        if path_escapes_root?(actual_path, expanded_root)
          issues << "source #{raw_path} escapes repository root via path normalization or symlink"
        elsif File.symlink?(actual_path)
          real_target = File.realpath(actual_path)
          if path_escapes_root?(real_target, File.realpath(expanded_root))
            issues << "source #{raw_path} is a symlink escaping repository root"
          end
        end

        if verify_git_blobs && commit_check["status"] == "valid" && source["sha256"]
          blob_check = verify_git_blob(root: expanded_root, commit: repository_commit,
                                       path: norm_path, expected_sha256: source["sha256"])
          issues << blob_check.fetch("reason") unless blob_check["status"] == "valid"
        end
      end

      # 13.R1: Independent file inventory reconciliation
      inventory =
        if independent_inventory
          independent_inventory
        elsif scope
          source_inventory(root: expanded_root, commit: repository_commit, scope: scope)
        end

      missing_files = []
      unauthorized_exclusions = []
      file_classifications = {}

      if inventory
        inv_files = Array(inventory["files"])
        unauthorized_exclusions = Array(inventory["unauthorized_exclusions"])
        unauthorized_exclusions.each do |ex|
          issues << "unauthorized scope exclusion for #{ex['path']}: #{ex['reason']}"
        end

        coverage_by_norm = coverage.each_with_object({}) do |row, acc|
          acc[normalize_relative_path(row["source"].to_s)] = row
        end

        inv_files.each do |inv_file|
          path = normalize_relative_path(inv_file.fetch("path"))
          if !normalized_seen.key?(path) || !coverage_by_norm.key?(path)
            missing_files << path
            file_classifications[path] = "missing_from_bundle"
            issues << "independent inventory file #{path} is missing from submitted bundle"
          else
            row = coverage_by_norm.fetch(path)
            file_classifications[path] = row.fetch("disposition", row.fetch("status", "unknown"))
            if inv_file["sha256"] && normalized_seen[path]["sha256"] != inv_file["sha256"]
              issues << "source #{path} hash does not match independent inventory"
            end
          end
        end
      else
        coverage.each do |row|
          path = normalize_relative_path(row["source"].to_s)
          file_classifications[path] = row.fetch("disposition", row.fetch("status", "unknown"))
        end
      end

      # 13.R2 & 13.R3: Independent AST assertion inventory & fragment authenticity
      assertion_inventories = {}
      total_independent_assertions = 0
      total_missing_assertions = 0
      total_misattributed_assertions = 0
      total_unsupported_assertions = 0
      total_dynamic_constructs = 0
      total_fragment_mismatches = 0
      ruby_scan_findings = {}

      coverage_by_path = coverage.each_with_object({}) do |row, acc|
        acc[normalize_relative_path(row["source"].to_s)] = row
      end

      sources.each do |source|
        raw_path = source["path"].to_s
        actual_path = File.expand_path(raw_path, expanded_root)
        next unless File.file?(actual_path)

        source_class = source.fetch("source_class", classify_source_path(raw_path))
        if raw_path.end_with?(".rb") && !%w[rspec minitest].include?(source_class)
          scan = independent_ruby_scan(actual_path, raw_path)
          ruby_scan_findings[raw_path] = scan
          cov_row = coverage_by_path[normalize_relative_path(raw_path)]
          if cov_row && cov_row["status"] == "supported" && cov_row["disposition"] == "extracted"
            unless scan.fetch("parse_errors").empty?
              issues << "coverage #{raw_path} claims supported extraction despite Prism syntax errors"
            end
            unless scan.fetch("dynamic_constructs").empty?
              names = scan.fetch("dynamic_constructs").map { |item| item.fetch("construct") }.uniq
              issues << "coverage #{raw_path} claims supported extraction despite dynamic Ruby construct(s): #{names.join(', ')}"
            end
            unless scan.fetch("unresolved_calls").empty?
              names = scan.fetch("unresolved_calls").map { |item| item.fetch("construct") }.uniq
              issues << "coverage #{raw_path} claims supported extraction despite unresolved call(s): #{names.join(', ')}"
            end
          end
        end
        next unless %w[rspec minitest].include?(source_class)

        inv = assertion_inventory(raw_path, root: expanded_root, commit: repository_commit)
        assertion_inventories[raw_path] = inv
        inv_assertions = inv.fetch("assertions")
        inv_dynamic = inv.fetch("dynamic_constructs")
        total_independent_assertions += inv_assertions.length
        total_unsupported_assertions += inv.fetch("unsupported_assertions").length
        total_dynamic_constructs += inv_dynamic.length

        # Submitted assertion items for this path (exclude non-expectation RSpec action steps
        # like `rspec_approve` that do not carry a matcher).
        submitted_for_path = evidence.select do |item|
          item.dig("source", "path") == raw_path && item["class"] == "test_expectation"
        end
        submitted_assertions = submitted_for_path.select do |item|
          item.dig("data", "matcher").is_a?(String) || item["kind"].to_s.start_with?("minitest_")
        end

        inv_by_line = inv_assertions.group_by { |item| item.fetch("line") }
        matched_inventory_ids = {}

        submitted_assertions.each do |item|
          line = item.dig("source", "line")
          col = item.dig("source", "column")
          candidates = inv_by_line[line] || []
          matched = candidates.find { |cand| col.nil? || cand["column"] == col } || candidates.first

          unless matched
            total_misattributed_assertions += 1
            issues << "evidence #{item['id']} at #{raw_path}:#{line} does not match any independent AST assertion"
            next
          end

          if matched_inventory_ids.key?(matched.fetch("inventory_id")) &&
             item.dig("data", "mapping_cardinality") != "one_to_many"
            total_misattributed_assertions += 1
            issues << "duplicate evidence mapping for assertion #{matched['inventory_id']} at #{raw_path}:#{line}"
          end
          matched_inventory_ids[matched.fetch("inventory_id")] = item.fetch("id")

          # 13.R3: Verify source fragment / matcher / expected / actual authenticity
          frag_issues = verify_assertion_fragment(item, matched, raw_path)
          unless frag_issues.empty?
            total_fragment_mismatches += 1
            issues.concat(frag_issues)
          end
        end

        inv_assertions.each do |cand|
          next if matched_inventory_ids.key?(cand.fetch("inventory_id"))

          total_missing_assertions += 1
          issues << "independent AST assertion missing from evidence: #{raw_path}:#{cand['line']} (#{cand['matcher']}: #{cand['source_fragment']})"
        end

        # 13.R2: Dynamic or unsupported constructs cannot be concealed as complete/extracted
        cov_row = coverage_by_path[normalize_relative_path(raw_path)]
        if cov_row
          if inv.fetch("status") == "parse_error" && cov_row["status"] == "supported" && cov_row["disposition"] == "extracted"
            issues << "coverage #{raw_path} claims complete extraction despite Prism syntax errors"
          end
          if !inv_dynamic.empty? && cov_row["status"] == "supported" && cov_row["disposition"] == "extracted"
            issues << "coverage #{raw_path} claims complete extraction despite #{inv_dynamic.length} dynamic/unanalysable construct(s)"
          end
          if !inv.fetch("unsupported_assertions").empty? && cov_row["status"] == "supported" && cov_row["disposition"] == "extracted"
            issues << "coverage #{raw_path} claims complete extraction despite #{inv.fetch('unsupported_assertions').length} unsupported assertion(s)"
          end
        end
      end

      # 13.R3: Fragment authenticity for non-assertion evidence items as well
      evidence.each do |item|
        raw_path = item.dig("source", "path").to_s
        actual_path = File.expand_path(raw_path, expanded_root)
        next unless File.file?(actual_path)

        # Already checked assertion items above; check RSpec action items and other classes here
        next if item["class"] == "test_expectation" &&
                (item.dig("data", "matcher").is_a?(String) || item["kind"].to_s.start_with?("minitest_"))

        frag_issues = verify_non_assertion_fragment(item, actual_path, raw_path)
        unless frag_issues.empty?
          total_fragment_mismatches += 1
          issues.concat(frag_issues)
        end
      end

      runtime_observations = evidence.count { |item| item["class"] == "observation" }
      unscanned_files = coverage.count { |row| row["disposition"] == "not_scanned" }
      uninterpreted_constructs = coverage.sum { |row| row["uninterpreted_only_count"].to_i }
      unsupported_constructs = coverage.sum { |row| row["unsupported_construct_count"].to_i }

      completeness_status =
        if !issues.empty?
          "invalid"
        elsif !missing_files.empty? || total_missing_assertions.positive? || total_misattributed_assertions.positive?
          "incomplete"
        elsif total_dynamic_constructs.positive? || total_unsupported_assertions.positive? ||
              unscanned_files.positive? || uninterpreted_constructs.positive? || unsupported_constructs.positive?
          "partial"
        else
          "complete"
        end

      {
        "schema_version" => 1,
        "kind" => "rails_formal_independent_evidence_verification",
        "status" => issues.empty? ? "valid" : "invalid",
        "completeness_status" => completeness_status,
        "commit_verification" => commit_check,
        "issues" => issues.uniq,
        "denominators" => {
          "independent_file_denominator" => inventory ? inventory.fetch("files").length : sources.length,
          "submitted_file_count" => sources.length,
          "missing_files" => missing_files.length,
          "unscanned_files" => unscanned_files,
          "unauthorized_exclusions" => unauthorized_exclusions.length,
          "independent_assertion_denominator" => total_independent_assertions,
          "extracted_assertions" => evidence.count { |item| item["class"] == "test_expectation" && (item.dig("data", "matcher").is_a?(String) || item["kind"].to_s.start_with?("minitest_")) },
          "missing_assertions" => total_missing_assertions,
          "misattributed_assertions" => total_misattributed_assertions,
          "unsupported_assertions" => total_unsupported_assertions,
          "dynamic_unknown_assertions" => total_dynamic_constructs,
          "fragment_mismatches" => total_fragment_mismatches,
          "runtime_observations" => runtime_observations,
          "runtime_observation_present" => runtime_observations.positive?
        },
        "missing_files" => missing_files,
        "file_classifications" => file_classifications,
        "assertion_inventories" => assertion_inventories,
        "ruby_source_scans" => ruby_scan_findings
      }
    end

    # 13.R5: Formal coverage completeness check over static syntax scope.
    def verify_coverage_completeness(inventory, document, root: Dir.pwd)
      verification = verify_bundle(document, root: root, independent_inventory: inventory)
      inv_files = Array(inventory["files"]).map { |f| normalize_relative_path(f.fetch("path")) }
      covered_files = Array(document["coverage"]).map { |r| normalize_relative_path(r.fetch("source")) }
      untracked_files = inv_files - covered_files
      {
        "schema_version" => 1,
        "kind" => "rails_formal_coverage_completeness",
        "complete" => verification.fetch("status") == "valid" && untracked_files.empty? &&
                      verification.dig("denominators", "missing_assertions").zero? &&
                      verification.dig("denominators", "dynamic_unknown_assertions").zero?,
        "sound" => verification.fetch("status") == "valid",
        "completeness_status" => verification.fetch("completeness_status"),
        "untracked_files" => untracked_files,
        "issues" => verification.fetch("issues"),
        "denominators" => verification.fetch("denominators")
      }
    end

    # --- Internal helpers ---

    def git_tree_entries(root, commit)
      stdout, _stderr, status = Open3.capture3("git", "-C", root, "ls-tree", "-r", "-z", commit)
      return [] unless status.success?

      stdout.split("\0").filter_map do |line|
        meta, path = line.split("\t", 2)
        next unless meta && path

        _mode, type, blob_oid = meta.split(" ")
        next unless type == "blob"

        content, _err, show_status = Open3.capture3("git", "-C", root, "cat-file", "-p", blob_oid, binmode: true)
        {
          "path" => normalize_relative_path(path),
          "git_blob" => blob_oid,
          "sha256" => show_status.success? ? Digest::SHA256.hexdigest(content) : nil
        }
      end
    end

    # Independent recursive filesystem walk used for the 13.R1/W2 denominator.
    # This deliberately avoids Dir.glob and the extractor's path selection.
    def filesystem_entries(root)
      entries = []
      expanded_root = File.expand_path(root)
      walk = lambda do |directory, relative_prefix|
        Dir.children(directory).sort.each do |name|
          relative = relative_prefix.empty? ? name : "#{relative_prefix}/#{name}"
          full = File.join(directory, name)
          stat = File.lstat(full)
          next if stat.symlink?
          next if stat.directory? && (name == ".git" || path_escapes_root?(File.expand_path(full), expanded_root))

          if stat.directory?
            walk.call(full, relative)
          elsif stat.file?
            entries << {
              "path" => normalize_relative_path(relative),
              "sha256" => Digest::SHA256.file(full).hexdigest
            }
          end
        end
      end
      walk.call(expanded_root, "")
      entries
    end

    def independent_ruby_scan(actual_path, relative)
      source = File.binread(actual_path).force_encoding("UTF-8")
      parsed = Prism.parse(source, filepath: actual_path)
      unless parsed.success?
        return {
          "path" => relative,
          "parse_errors" => parsed.errors.map do |error|
            { "line" => error.location.start_line, "column" => error.location.start_column,
              "construct" => error.message }
          end,
          "dynamic_constructs" => [],
          "unresolved_calls" => []
        }
      end

      dynamic_constructs = []
      unresolved_calls = []
      visit = lambda do |node|
        if node.is_a?(Prism::CallNode) || node.is_a?(Prism::DefNode)
          name = node.name.to_s
          line = node.location.start_line
          column = node.location.start_column
          if DYNAMIC_RUBY_METHODS.include?(name)
            dynamic_constructs << { "line" => line, "column" => column, "construct" => name,
                                    "source_fragment" => node.slice }
          elsif node.is_a?(Prism::CallNode) && node.receiver.nil? &&
                !UNRESOLVED_RUBY_CALL_ALLOWLIST.include?(name)
            unresolved_calls << { "line" => line, "column" => column, "construct" => name,
                                  "source_fragment" => node.slice }
          end
        end
        node.child_nodes.compact.each { |child| visit.call(child) }
      end
      visit.call(parsed.value)
      {
        "path" => relative,
        "parse_errors" => [],
        "dynamic_constructs" => dynamic_constructs,
        "unresolved_calls" => unresolved_calls
      }
    rescue Encoding::InvalidByteSequenceError, Encoding::UndefinedConversionError, ArgumentError
      {
        "path" => relative,
        "parse_errors" => [{ "line" => 1, "column" => 0, "construct" => "non-UTF-8 Ruby source" }],
        "dynamic_constructs" => [],
        "unresolved_calls" => []
      }
    end

    def normalize_relative_path(path)
      cleaned = path.to_s.tr("\\", "/")
      cleaned = cleaned.sub(%r{\A\./+}, "")
      Pathname.new(cleaned).cleanpath.to_s
    end

    def path_escapes_root?(target_path, root_path)
      expanded_root = File.expand_path(root_path)
      expanded_target = File.expand_path(target_path)
      return false if expanded_target == expanded_root

      !expanded_target.start_with?("#{expanded_root}/") && !expanded_target.start_with?("#{expanded_root}\\")
    end

    def relative_path_from(actual_path, root)
      expanded_root = File.expand_path(root)
      expanded_path = File.expand_path(actual_path)
      prefix = "#{expanded_root}/"
      if expanded_path.start_with?(prefix)
        expanded_path.delete_prefix(prefix)
      else
        Pathname.new(expanded_path).relative_path_from(Pathname.new(expanded_root)).to_s
      end
    rescue ArgumentError
      actual_path
    end

    def classify_source_path(relative)
      case relative
      when %r{(^|/)(spec|test)/.*_spec\.rb\z}, /_spec\.rb\z/ then "rspec"
      when %r{(^|/)test/.*_test\.rb\z}, /_test\.rb\z/ then "minitest"
      when %r{(^|/)db/.*\.(sql|rb)\z} then "database"
      when /\.rbs\z/ then "rbs"
      when %r{(^|/)(?:spec/(?:rails_helper|spec_helper)\.rb|spec/support/.*\.rb|test/test_helper\.rb|test/support/.*\.rb)\z} then "configuration"
      when %r{(^|/)(Gemfile\.lock|gems\.locked)\z} then "configuration"
      when %r{(^|/)app/.*\.rb\z} then "implementation"
      when /\.md\z/ then "documentation"
      when /\.json\z/ then "observation"
      when %r{(^|/)config/.*\.rb\z} then "configuration"
      else "other"
      end
    end

    def matches_any_pattern?(path, patterns)
      patterns.any? do |pattern|
        path == pattern || File.fnmatch?(pattern, path, File::FNM_PATHNAME | File::FNM_EXTGLOB)
      end
    end

    def stringify_hash(hash)
      return {} unless hash.is_a?(Hash)

      hash.each_with_object({}) { |(k, v), acc| acc[k.to_s] = v }
    end

    def stable_assertion_id(commit, relative, line, column, ast_kind, fragment)
      Digest::SHA256.hexdigest("#{commit}|#{relative}|#{line}:#{column}|#{ast_kind}|#{fragment}")[0, 24]
    end

    def collect_rspec_inventory(root_node, relative, commit, assertions, dynamic_constructs)
      visit = lambda do |node|
        if node.is_a?(Prism::CallNode)
          name_str = node.name.to_s
          if DYNAMIC_RSPEC_STRUCTURES.include?(name_str)
            dynamic_constructs << {
              "inventory_id" => stable_assertion_id(commit, relative, node.location.start_line, node.location.start_column, "rspec_dynamic_structure", name_str),
              "line" => node.location.start_line,
              "column" => node.location.start_column,
              "kind" => "rspec_dynamic_structure",
              "construct" => name_str,
              "source_fragment" => node.slice
            }
          elsif DYNAMIC_ASSERTION_METHODS.include?(name_str) && node.slice.match?(/\bexpect\b|\bassert|\brefute/)
            dynamic_constructs << {
              "inventory_id" => stable_assertion_id(commit, relative, node.location.start_line, node.location.start_column, "dynamic_assertion_call", node.slice),
              "line" => node.location.start_line,
              "column" => node.location.start_column,
              "kind" => "dynamic_assertion_call",
              "construct" => name_str,
              "source_fragment" => node.slice
            }
          elsif %i[to not_to to_not].include?(node.name)
            expect_call = node.receiver
            if expect_call.is_a?(Prism::CallNode) && expect_call.name == :expect && expect_call.receiver.nil?
              matcher_node = node.arguments&.arguments&.first
              base_matcher = extract_rspec_base_matcher(matcher_node)
              actual_frag = expect_call.block ? expect_call.block.slice : expect_call.arguments&.arguments&.first&.slice
              expected_frag = extract_rspec_expected_fragment(matcher_node, base_matcher)
              classification = SUPPORTED_RSPEC_MATCHERS.include?(base_matcher) && base_matcher != "dynamic_matcher" ? "supported" : "unsupported"
              if base_matcher == "dynamic_matcher"
                dynamic_constructs << {
                  "inventory_id" => stable_assertion_id(commit, relative, node.location.start_line, node.location.start_column, "dynamic_matcher", node.slice),
                  "line" => node.location.start_line,
                  "column" => node.location.start_column,
                  "kind" => "dynamic_matcher",
                  "construct" => matcher_node&.slice.to_s,
                  "source_fragment" => node.slice
                }
              end
              assertions << {
                "inventory_id" => stable_assertion_id(commit, relative, node.location.start_line, node.location.start_column, "rspec_expectation", node.slice),
                "ast_kind" => "rspec_expectation",
                "line" => node.location.start_line,
                "end_line" => node.location.end_line,
                "column" => node.location.start_column,
                "positive" => node.name == :to,
                "matcher" => base_matcher,
                "actual_fragment" => actual_frag,
                "expected_fragment" => expected_frag,
                "source_fragment" => node.slice,
                "classification" => classification
              }
            end
          end
        end
        node.child_nodes.compact.each { |child| visit.call(child) }
      end
      visit.call(root_node)
    end

    def extract_rspec_base_matcher(node)
      current = node
      last_name = nil
      while current.is_a?(Prism::CallNode)
        last_name = current.name.to_s
        current = current.receiver
      end
      last_name || "dynamic_matcher"
    end

    def extract_rspec_expected_fragment(matcher_node, base_matcher)
      return matcher_node&.slice unless matcher_node.is_a?(Prism::CallNode)

      current = matcher_node
      current = current.receiver while current.receiver.is_a?(Prism::CallNode)
      args = current.arguments&.arguments || []
      if base_matcher == "eq" && args.length == 1
        args.first.slice
      else
        args.map(&:slice).join(", ")
      end
    end

    def collect_minitest_inventory(root_node, _source, relative, commit, assertions, dynamic_constructs)
      visit = lambda do |node|
        if node.is_a?(Prism::CallNode)
          name_str = node.name.to_s
          if DYNAMIC_ASSERTION_METHODS.include?(name_str) && node.slice.match?(/\b(?:assert|refute)/)
            dynamic_constructs << {
              "inventory_id" => stable_assertion_id(commit, relative, node.location.start_line, node.location.start_column, "dynamic_minitest_call", node.slice),
              "line" => node.location.start_line,
              "column" => node.location.start_column,
              "kind" => "dynamic_minitest_call",
              "construct" => name_str,
              "source_fragment" => node.slice
            }
          elsif node.receiver.nil? && name_str.match?(/\A(?:assert|refute)/)
            args = node.arguments&.arguments || []
            supported = SUPPORTED_MINITEST_METHODS.include?(name_str)
            if name_str == "assert_raises"
              classes = args.last.is_a?(Prism::StringNode) ? args[0...-1] : args
              supported &&= node.block.is_a?(Prism::BlockNode) && !classes.empty? &&
                            classes.all? { |arg| arg.is_a?(Prism::ConstantReadNode) || arg.is_a?(Prism::ConstantPathNode) }
            end
            assertions << {
              "inventory_id" => stable_assertion_id(commit, relative, node.location.start_line, node.location.start_column, "minitest_assertion", node.slice),
              "ast_kind" => "minitest_assertion",
              "line" => node.location.start_line,
              "end_line" => node.location.end_line,
              "column" => node.location.start_column,
              "matcher" => name_str,
              "arguments" => args.map(&:slice),
              "source_fragment" => node.slice,
              "classification" => supported ? "supported" : "unsupported"
            }
          end
        end
        node.child_nodes.compact.each { |child| visit.call(child) }
      end
      visit.call(root_node)
    end

    def verify_assertion_fragment(item, inv_item, raw_path)
      issues = []
      id = item.fetch("id")
      data = item.fetch("data", {})
      statement = item["statement"].to_s

      # Matcher must agree with independent AST
      if data["matcher"] && data["matcher"] != inv_item["matcher"]
        issues << "evidence #{id} matcher #{data['matcher'].inspect} does not match AST matcher #{inv_item['matcher'].inspect} at #{raw_path}:#{inv_item['line']}"
      end

      if inv_item["ast_kind"] == "minitest_assertion"
        unless statement == inv_item["source_fragment"]
          issues << "evidence #{id} statement does not match source AST fragment at #{raw_path}:#{inv_item['line']}"
        end
      elsif inv_item["ast_kind"] == "rspec_expectation"
        # Either unlowered verbatim slice OR lowered "<scenario>: <actual> [not ]eq <expected>"
        actual_src = data.dig("actual", "source")
        expected_src = data.dig("expected", "source")
        if data.key?("scenario")
          # Lowered RSpec expectation: verify actual/expected match AST fragments and statement matches lowered form
          if inv_item["actual_fragment"] && actual_src && actual_src != inv_item["actual_fragment"]
            issues << "evidence #{id} actual #{actual_src.inspect} does not match AST fragment #{inv_item['actual_fragment'].inspect} at #{raw_path}:#{inv_item['line']}"
          end
          if inv_item["expected_fragment"] && expected_src && expected_src != inv_item["expected_fragment"]
            issues << "evidence #{id} expected #{expected_src.inspect} does not match AST fragment #{inv_item['expected_fragment'].inspect} at #{raw_path}:#{inv_item['line']}"
          end
          expected_lowered = "#{data['scenario']}: #{actual_src} #{data['positive'] ? 'eq' : 'not eq'} #{expected_src}"
          unless statement == expected_lowered
            issues << "evidence #{id} statement does not match re-derived expectation at #{raw_path}:#{inv_item['line']}"
          end
        else
          unless statement == inv_item["source_fragment"]
            issues << "evidence #{id} statement does not match source AST fragment at #{raw_path}:#{inv_item['line']}"
          end
        end
      end
      issues
    end

    def verify_non_assertion_fragment(item, actual_path, raw_path)
      issues = []
      id = item.fetch("id")
      line_no = item.dig("source", "line")
      return issues unless line_no.is_a?(Integer) && line_no.positive?

      lines = File.readlines(actual_path, encoding: "utf-8")
      line_text = lines[line_no - 1]
      return issues unless line_text

      stripped = line_text.strip
      kind = item["kind"].to_s
      statement = item["statement"].to_s
      data = item["data"].is_a?(Hash) ? item["data"] : {}

      case kind
      when "validation", "association", "enum", "signature"
        unless statement == stripped
          issues << "evidence #{id} #{kind} statement does not match source line at #{raw_path}:#{line_no}"
        end
      when "method_source"
        method_name = data["name"].to_s
        unless method_name.empty? ||
               line_text.match?(/\bdef\s+(?:[A-Za-z_@][\w@]*(?:::[A-Z]\w*)*\.)?#{Regexp.escape(method_name)}(?=[\s(;]|\z)/)
          issues << "evidence #{id} method_source #{method_name.inspect} does not match def at #{raw_path}:#{line_no}"
        end
      when "requirement"
        req_id = data["requirement_id"].to_s
        unless stripped.include?("REQ:#{req_id}") && stripped.include?(statement)
          issues << "evidence #{id} requirement statement does not match source line at #{raw_path}:#{line_no}"
        end
      when "table"
        table = data["table"].to_s
        unless table.empty? || line_text.match?(/\b#{Regexp.escape(table)}\b/i)
          issues << "evidence #{id} table #{table.inspect} does not appear at #{raw_path}:#{line_no}"
        end
      when "rspec_approve", "rspec_create_request", "rspec_reject", "rspec_initial"
        action_name = kind.delete_prefix("rspec_")
        unless stripped.include?(action_name)
          issues << "evidence #{id} action #{action_name.inspect} does not appear at #{raw_path}:#{line_no}"
        end
      end
      issues
    end
  end
end
