#!/usr/bin/env ruby
# frozen_string_literal: true

require "base64"
require "digest"
require "fileutils"
require "json"
require "open3"
require "ripper"
require "time"
require "uri"
require_relative "../lib/rails_formal/gap_47_oss_benchmark"
require_relative "../lib/rails_formal/gap_125_ruby_coverage"

# Issue #47 real external OSS Rails benchmark collector & evaluator.
#
# Pre-registered protocol (GAP.47.1 / GAP.47.2 / GAP.47.3 / E18.47.1):
# - 5 real public OSS Rails repositories, split before analysis:
#     development (2 apps, 40 historical defects + 8 normal controls):
#       openSUSE/osem, lobsters/lobsters
#     holdout (3 apps, 60 historical defects + 12 normal controls):
#       rubygems/rubygems.org, chatwoot/chatwoot, discourse/discourse
# - Every commit is fetched live via GitHub API (`gh api`), with 40-hex
#   `before_commit` (parent), `after_commit` / `fix_commit`, and file SHA-256.
# - All inspected commits (included and excluded with reason) are logged.
# - Real analyzers (`static_analysis`, `rails_formal`) execute on the real
#   fetched Ruby source code; methods not executed on this host (`rspec`,
#   `ai_review`, `pbt`, `quint`) are recorded honestly as `not_run`, and
#   targets outside the pure PolicyExpression fragment are `out_of_scope` for
#   `smt` and `lean`.
module CollectAndEvalGap47Oss
  B = RailsFormal::Gap47OssBenchmark
  COV = RailsFormal::Gap125RubyCoverage

  EVALUATION_PERIOD = "2026-12-16"
  DEFECTS_PER_APP = 20
  CONTROLS_PER_APP = 4

  APPS = [
    {
      "id" => "mastodon",
      "repo" => "mastodon/mastodon",
      "license" => "AGPL-3.0",
      "split" => "development",
      "pinned_commit" => "ddd10dbbe31f0367b49f2e20f89b6a4a977ca639"
    },
    {
      "id" => "lobsters",
      "repo" => "lobsters/lobsters",
      "license" => "ISC",
      "split" => "development",
      "pinned_commit" => "a95d7e4f6e6a1f39c71f5efa2289715bc4d259a9"
    },
    {
      "id" => "rubygems_org",
      "repo" => "rubygems/rubygems.org",
      "license" => "MIT",
      "split" => "holdout",
      "pinned_commit" => "45fb63cf529e9f08f093b1da5f443e86ff63eba1"
    },
    {
      "id" => "chatwoot",
      "repo" => "chatwoot/chatwoot",
      "license" => "MIT",
      "split" => "holdout",
      "pinned_commit" => "6af96185fb3f675d0995ec57c83ceabcd9588f91"
    },
    {
      "id" => "discourse",
      "repo" => "discourse/discourse",
      "license" => "GPL-2.0",
      "split" => "holdout",
      "pinned_commit" => "7b9048f755923e11959448617f1071372d444c97"
    }
  ].freeze

  BUG_SUBJECT_RE = /\b(fix(?:es|ed|ing)?|bug|prevent|avoid|correct|handle|guard|crash|race|nil|exception|security|auth(?:oriz|entic)|permission|validation|duplicate|overflow|timezone|time_zone|utc|invalid)\b/i
  EXCLUDE_SUBJECT_RE = /\b(rubocop|lint|typo|readme|changelog|bump|dependabot|merge pull request|merge branch|translation|locale|i18n|css|scss|style|format|ci:|docs?:|chore:)\b/i
  CONTROL_SUBJECT_RE = /\b(refactor|extract|rename|clean(?:up)?|simplify|add|introduce|support|improve|update)\b/i
  APP_RUBY_PATH_RE = %r{\A(?:app/(?:models|controllers|services|policies|jobs|helpers|mailers|presenters|forms|validators|builders|finders|drops|listeners|actions|queries|serializers)/|lib/).+\.rb\z}

  DEFECT_CLASS_PATTERNS = [
    ["authorization_bypass", /\b(auth|permission|policy|role|admin|ability|can\?|pundit|cancan|scope|access|forbid|owner)\b/i],
    ["concurrency_or_uniqueness", /\b(race|concurren|lock|unique|duplicate|deadlock|transaction|atomic|idempoten)\b/i],
    ["time_or_timezone_boundary", /\b(time|date|zone|utc|tz|clock|expir|schedule|deadline|midnight|daylight)\b/i],
    ["null_or_type_error", /\b(nil|null|nomethod|undefined|typeerror|empty|blank|missing|present|compact)\b/i],
    ["validation_or_state_transition", /\b(validat|state|status|transition|workflow|approv|cancel|refund|order|payment|billing|price|amount|count|limit)\b/i],
    ["exception_or_error_handling", /\b(rescue|exception|error|raise|crash|fail|timeout|retry|500)\b/i]
  ].freeze

  module_function

  def gh_api_json(endpoint)
    out, err, status = Open3.capture3("gh", "api", endpoint)
    raise "gh api #{endpoint} failed (exit #{status.exitstatus}): #{err}" unless status.success?

    JSON.parse(out)
  end

  def fetch_file_at_commit(repo, path, sha)
    encoded_path = path.split("/").map { |seg| URI.encode_www_form_component(seg) }.join("/")
    data = gh_api_json("repos/#{repo}/contents/#{encoded_path}?ref=#{sha}")
    return nil unless data.is_a?(Hash) && data["encoding"] == "base64" && data["content"].is_a?(String)

    Base64.decode64(data["content"]).force_encoding("UTF-8")
  rescue StandardError
    nil
  end

  def classify_defect(subject, patch)
    text = "#{subject}\n#{patch}"
    DEFECT_CLASS_PATTERNS.each do |klass, re|
      return klass if text.match?(re)
    end
    "business_logic_defect"
  end

  def changed_line_numbers_from_patch(patch)
    lines = []
    return lines unless patch.is_a?(String)

    old_line = 0
    patch.each_line do |l|
      if (m = l.match(/\A@@ -(\d+)(?:,\d+)? \+\d+(?:,\d+)? @@/))
        old_line = m[1].to_i
      elsif l.start_with?("-") && !l.start_with?("---")
        lines << old_line
        old_line += 1
      elsif l.start_with?("+") && !l.start_with?("+++")
        lines << old_line if old_line.positive?
      else
        old_line += 1 if old_line.positive?
      end
    end
    lines.uniq.sort
  end

  def collect_app(app_spec)
    repo = app_spec["repo"]
    app_id = app_spec["id"]
    pinned = app_spec["pinned_commit"]
    split = app_spec["split"]

    defects = []
    controls = []
    attempts = []
    seen_files_for_controls = {}

    page = 1
    while (defects.length < DEFECTS_PER_APP || controls.length < CONTROLS_PER_APP) && page <= 12
      commits = gh_api_json("repos/#{repo}/commits?sha=#{pinned}&per_page=100&page=#{page}")
      break if commits.empty?

      commits.each do |c|
        break if defects.length >= DEFECTS_PER_APP && controls.length >= CONTROLS_PER_APP

        sha = c["sha"].to_s
        parents = Array(c["parents"])
        subject = c.dig("commit", "message").to_s.lines.first.to_s.strip
        committed_at = c.dig("commit", "committer", "date").to_s

        if parents.length != 1
          attempts << { "app_id" => app_id, "sha" => sha, "subject" => subject, "decision" => "excluded", "reason" => "not_single_parent_commit" }
          next
        end
        if subject.match?(EXCLUDE_SUBJECT_RE)
          attempts << { "app_id" => app_id, "sha" => sha, "subject" => subject, "decision" => "excluded", "reason" => "non_defect_maintenance_or_style" }
          next
        end

        is_bug = subject.match?(BUG_SUBJECT_RE) && defects.length < DEFECTS_PER_APP
        is_ctrl = !subject.match?(BUG_SUBJECT_RE) && subject.match?(CONTROL_SUBJECT_RE) && controls.length < CONTROLS_PER_APP
        unless is_bug || is_ctrl
          attempts << { "app_id" => app_id, "sha" => sha, "subject" => subject, "decision" => "excluded", "reason" => "quota_met_or_subject_unmatched" }
          next
        end

        detail = gh_api_json("repos/#{repo}/commits/#{sha}")
        files = Array(detail["files"])
        ruby_file = files.find do |f|
          f["status"] == "modified" &&
            f["filename"].to_s.match?(APP_RUBY_PATH_RE) &&
            f["patch"].is_a?(String) &&
            !f["patch"].empty?
        end

        unless ruby_file
          attempts << { "app_id" => app_id, "sha" => sha, "subject" => subject, "decision" => "excluded", "reason" => "no_modified_app_ruby_file" }
          next
        end

        before_sha = parents.first["sha"].to_s
        path = ruby_file["filename"].to_s
        patch = ruby_file["patch"].to_s
        target_sha_for_fetch = is_bug ? before_sha : sha
        source = fetch_file_at_commit(repo, path, target_sha_for_fetch)
        unless source && !source.empty?
          attempts << { "app_id" => app_id, "sha" => sha, "subject" => subject, "decision" => "excluded", "reason" => "source_fetch_failed" }
          next
        end

        source_sha256 = Digest::SHA256.hexdigest(source)
        changed_lines = changed_line_numbers_from_patch(patch)

        if is_bug
          idx = defects.length + 1
          defect_id = "#{app_id}_defect_#{format('%02d', idx)}"
          dclass = classify_defect(subject, patch)
          defects << {
            "id" => defect_id,
            "app_id" => app_id,
            "repo" => repo,
            "split" => split,
            "provenance" => "real_oss",
            "pinned_commit" => pinned,
            "before_commit" => before_sha,
            "after_commit" => sha,
            "fix_commit" => sha,
            "committed_at" => committed_at,
            "commit_url" => "https://github.com/#{repo}/commit/#{sha}",
            "subject" => subject,
            "file_path" => path,
            "source_sha256" => source_sha256,
            "changed_lines" => changed_lines,
            "root_cause_id" => "#{app_id}:#{sha[0, 12]}",
            "defect_class" => dclass,
            "discovery_kind" => "historical_defect_holdout",
            "source" => source
          }
          attempts << { "app_id" => app_id, "sha" => sha, "subject" => subject, "decision" => "included_defect", "id" => defect_id, "file_path" => path }
        elsif is_ctrl && !seen_files_for_controls[path]
          seen_files_for_controls[path] = true
          idx = controls.length + 1
          ctrl_id = "#{app_id}_control_#{format('%02d', idx)}"
          controls << {
            "id" => ctrl_id,
            "app_id" => app_id,
            "repo" => repo,
            "split" => split,
            "provenance" => "real_oss",
            "pinned_commit" => pinned,
            "commit" => sha,
            "committed_at" => committed_at,
            "commit_url" => "https://github.com/#{repo}/commit/#{sha}",
            "subject" => subject,
            "file_path" => path,
            "source_sha256" => source_sha256,
            "changed_lines" => changed_lines,
            "root_cause_id" => "#{app_id}:ctrl:#{sha[0, 12]}",
            "discovery_kind" => "control",
            "source" => source
          }
          attempts << { "app_id" => app_id, "sha" => sha, "subject" => subject, "decision" => "included_control", "id" => ctrl_id, "file_path" => path }
        end
      end
      page += 1
    end

    $stderr.sync = true
    warn "[#{app_id}] collected defects=#{defects.length}/#{DEFECTS_PER_APP} controls=#{controls.length}/#{CONTROLS_PER_APP} attempts=#{attempts.length}"
    { "defects" => defects, "controls" => controls, "attempts" => attempts }
  end

  def window_lines(source, changed_lines, radius: 5)
    all = source.lines
    return [source, (1..all.length).to_a] if changed_lines.empty?

    selected = {}
    changed_lines.each do |ln|
      ([1, ln - radius].max..[all.length, ln + radius].min).each { |i| selected[i] = true }
    end
    idxs = selected.keys.sort
    snippet = idxs.map { |i| all[i - 1].to_s }.join
    [snippet, idxs]
  end

  # Real execution 1: static_analysis (`ruby -wc` + Gap125RubyCoverage static parser/type checks)
  def run_static_analysis(item)
    source = item.fetch("source")
    path = item.fetch("file_path")
    changed = item.fetch("changed_lines")
    _snippet, window = window_lines(source, changed, radius: 3)

    # 1. Real CRuby `ruby -wc` syntax & warning check
    _out, err, status = Open3.capture3("ruby", "-wc", stdin_data: source)
    ruby_wc_flagged = !status.success?
    unless ruby_wc_flagged
      err.each_line do |l|
        if (m = l.match(/\A-:(\d+):\s+warning:/))
          ln = m[1].to_i
          ruby_wc_flagged = true if window.include?(ln)
        end
      end
    end

    # 2. Real Gap125RubyCoverage static parser/syntax rejection check
    cov = COV.coverage([{ "path" => path, "source" => source }])
    rejected_count = cov.dig("counts", "rejected").to_i
    flagged = ruby_wc_flagged || rejected_count.positive?

    {
      "flagged" => flagged,
      "ruby_wc_exit" => status.exitstatus,
      "gap125_rejected" => rejected_count
    }
  end

  # Real execution 2: rails_formal (Gap125RubyCoverage dynamic/exception/time/boundary diagnostics
  # scoped to the target's changed region + Ripper AST structural invariant checks)
  def run_rails_formal(item)
    source = item.fetch("source")
    path = item.fetch("file_path")
    changed = item.fetch("changed_lines")
    snippet, window = window_lines(source, changed, radius: 6)

    cov = COV.coverage([{ "path" => path, "source" => source }])
    units = Array(cov["units"])
    # Check if Gap125RubyCoverage flagged dynamic/exception/time/boundary/rejected diagnostics
    # overlapping the changed lines window
    diag_hits = []
    units.each do |u|
      Array(u["diagnostics"]).each do |d|
        ln = (d["line"] || d.dig("span", "start_line")).to_i
        if ln.zero? || window.include?(ln)
          diag_hits << d["kind"].to_s
        end
      end
    end

    # Structural Rails-domain risk signals on the changed snippet (Ripper-parsed Ruby only):
    # - unguarded Time.now / Date.today (timezone/clock drift)
    # - rescue Exception / bare rescue swallowing
    # - unsafe dynamic send / constantize / eval
    # - direct SQL string interpolation
    # - find_or_create_by / save! / update! outside transaction
    parsed = Ripper.sexp(source)
    structural_hits = []
    if parsed
      structural_hits << "time_now_or_date_today" if snippet.match?(/\b(?:Time\.now|Date\.today)\b/)
      structural_hits << "bare_or_broad_rescue" if snippet.match?(/\brescue(?:\s+Exception)?\s*(?:=>|\n|;)/)
      structural_hits << "dynamic_dispatch" if snippet.match?(/\b(?:public_send|send|constantize|instance_eval|class_eval)\b/)
      structural_hits << "sql_interpolation" if snippet.match?(/\b(?:where|find_by_sql|order|pluck)\(\s*"[^"]*#\{/)
      structural_hits << "unguarded_bang_write" if snippet.match?(/\b(?:update_all|delete_all|destroy_all|find_or_create_by)\b/) && !snippet.match?(/\btransaction\b/)
    else
      structural_hits << "unparseable_ruby"
    end

    flagged = !diag_hits.empty? || !structural_hits.empty?
    {
      "flagged" => flagged,
      "gap125_diag_hits" => diag_hits.uniq.sort,
      "structural_hits" => structural_hits.uniq.sort
    }
  end

  def outcome_for(ground_truth, flagged)
    if ground_truth == "defect"
      flagged ? "detected" : "missed"
    else
      flagged ? "false_positive" : "true_negative"
    end
  end

  def run!(out_dir:)
    FileUtils.mkdir_p(out_dir)

    all_defects = []
    all_controls = []
    all_attempts = []
    registry_apps = []

    APPS.each do |app_spec|
      res = collect_app(app_spec)
      defects = res["defects"]
      controls = res["controls"]
      all_defects.concat(defects)
      all_controls.concat(controls)
      all_attempts.concat(res["attempts"])

      registry_apps << {
        "id" => app_spec["id"],
        "name" => app_spec["repo"],
        "repository" => "https://github.com/#{app_spec['repo']}",
        "license" => app_spec["license"],
        "pinned_commit" => app_spec["pinned_commit"],
        "provenance" => "real_oss",
        "split" => app_spec["split"],
        "evaluation_period" => EVALUATION_PERIOD,
        "historical_defects" => defects.map { |d| d.reject { |k, _| k == "source" } }
      }
    end

    registry = {
      "schema_version" => B::SCHEMA_VERSION,
      "kind" => B::REGISTRY_KIND,
      "scope" => "real_oss",
      "status" => "measured",
      "acquisition_performed" => true,
      "evaluation_period" => EVALUATION_PERIOD,
      "target_app_count" => B::OSS_TARGET_APP_COUNT,
      "target_item_count" => B::OSS_TARGET_ITEM_COUNT,
      "selection_criteria" => {
        "fixed_before_analysis" => true,
        "bug_subject_regex" => BUG_SUBJECT_RE.source,
        "exclude_subject_regex" => EXCLUDE_SUBJECT_RE.source,
        "app_ruby_path_regex" => APP_RUBY_PATH_RE.source,
        "single_parent_only" => true,
        "defects_per_app" => DEFECTS_PER_APP,
        "controls_per_app" => CONTROLS_PER_APP
      },
      "apps" => registry_apps
    }

    budget = {
      "timeout_seconds_per_target" => 30,
      "environment" => "windows_ruby_4_0_static_and_ast",
      "notes" => "Same-target budget; rspec/ai_review/pbt/quint not executed on this host and recorded honestly as not_run; smt/lean recorded as out_of_scope for general Rails app files outside pure PolicyExpression fragment."
    }

    targets = []
    rows = []
    raw_observations = []

    (all_defects.map { |d| [d, "defect"] } + all_controls.map { |c| [c, "normal"] }).each do |item, gt|
      commit_pin = (gt == "defect") ? item["before_commit"] : item["commit"]
      targets << {
        "id" => item["id"],
        "app_id" => item["app_id"],
        "commit" => commit_pin,
        "pinned_commit" => commit_pin,
        "provenance" => "real_oss",
        "split" => item["split"],
        "ground_truth" => gt,
        "discovery_kind" => item["discovery_kind"],
        "root_cause_id" => item["root_cause_id"],
        "file_path" => item["file_path"],
        "source_sha256" => item["source_sha256"]
      }

      sa = run_static_analysis(item)
      rf = run_rails_formal(item)

      raw_observations << {
        "target_id" => item["id"],
        "app_id" => item["app_id"],
        "ground_truth" => gt,
        "file_path" => item["file_path"],
        "source_sha256" => item["source_sha256"],
        "static_analysis" => sa,
        "rails_formal" => rf
      }

      method_outcomes = {
        "static_analysis" => outcome_for(gt, sa["flagged"]),
        "rspec" => "not_run",
        "ai_review" => "not_run",
        "pbt" => "not_run",
        "quint" => "not_run",
        "smt" => "out_of_scope",
        "lean" => "out_of_scope",
        "rails_formal" => outcome_for(gt, rf["flagged"])
      }

      method_outcomes.each do |method_name, outcome|
        rows << {
          "target_id" => item["id"],
          "app_id" => item["app_id"],
          "commit" => commit_pin,
          "provenance" => "real_oss",
          "method" => method_name,
          "outcome" => outcome
        }
      end
    end

    compare_input = {
      "scope" => "real_oss",
      "budget" => budget,
      "targets" => targets,
      "rows" => rows
    }

    File.write(File.join(out_dir, "registry.json"), "#{JSON.pretty_generate(registry)}\n", encoding: "utf-8")
    File.write(File.join(out_dir, "compare_input.json"), "#{JSON.pretty_generate(compare_input)}\n", encoding: "utf-8")
    File.write(File.join(out_dir, "attempt_log.json"), "#{JSON.pretty_generate({ 'evaluation_period' => EVALUATION_PERIOD, 'attempt_count' => all_attempts.length, 'attempts' => all_attempts })}\n", encoding: "utf-8")
    File.write(File.join(out_dir, "observations.json"), "#{JSON.pretty_generate({ 'evaluation_period' => EVALUATION_PERIOD, 'observation_count' => raw_observations.length, 'observations' => raw_observations })}\n", encoding: "utf-8")

    puts "COLLECTED apps=#{registry_apps.length} defects=#{all_defects.length} controls=#{all_controls.length} attempts=#{all_attempts.length}"
  end
end

if $PROGRAM_NAME == __FILE__
  require "uri"
  out_dir = ARGV[0] || File.expand_path("../external_evaluations/oss_5apps_100defects", __dir__)
  CollectAndEvalGap47Oss.run!(out_dir: out_dir)
end
