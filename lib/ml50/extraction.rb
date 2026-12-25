# frozen_string_literal: true

require "digest"
require "json"
require "pathname"
require "time"
require_relative "canonical"
require_relative "data_policy"
require_relative "schema"

module ML50
  # Framework / dependency / business-rule extraction SDK (ML50-21, issue #106).
  #
  # The producer is intentionally thin: adapters are versioned JSON contracts,
  # extraction is a line-oriented contract rule, and every candidate carries a
  # source span. The validator never trusts producer bookkeeping. It reloads the
  # adapters, re-walks the repository, recomputes the inventory, re-runs every
  # rule, re-hashes every source file and dependency lockfile, and compares the
  # expected candidate set with the submitted one. A missing span, an expression
  # that is not present in the cited line, a missing evidence digest, an
  # unsupported framework, a hidden callback/raw-SQL use, or a changed lockfile
  # all fail closed.
  module Extraction
    class Invalid < ArgumentError; end
    class InvalidAdapter < Invalid; end

    SCHEMA_VERSION = 1
    TOOL_VERSION = "1.0.0"
    ADAPTER_CONTRACT = "ml50.extraction.adapter.v1"
    MANIFEST_CONTRACT = "ml50.extraction.manifest.v1"
    CANDIDATE_CONTRACT = "ml50.extraction.candidate.v1"
    VALIDATION_CONTRACT = "ml50.extraction.validation.v1"
    UNKNOWN_CONFIDENCE_THRESHOLD = 0.8

    SUPPORTED_FRAMEWORKS = %w[rails django fastapi spring aspnet go node].freeze
    ROLES = %w[model controller route service config schema test other].freeze
    CRITERION_IDS = %w[
      106.ML50-21.representative_frameworks
      106.ML50-21.unmodeled_contract_or_reject
      106.ML50-21.independent_inventory_coverage
      106.ML50-21.dependency_version_invalidation
      106.ML50-21.negative_cases
      106.ML50-21.no_customer_data
    ].freeze
    IGNORED_DIRECTORIES = %w[
      .git .bundle node_modules vendor tmp log target bin obj __pycache__
    ].freeze

    module_function

    def root
      File.expand_path("..", __dir__)
    end

    def adapters_dir
      File.join(__dir__, "extraction", "adapters")
    end

    def schema_dir
      File.expand_path("../../schema/ml50", __dir__)
    end

    def load_adapters(dir: nil)
      directory = dir || adapters_dir
      files = Dir.glob(File.join(directory, "*.json")).sort
      raise InvalidAdapter, "no extraction adapters found in #{directory}" if files.empty?

      schema = Schema.load(File.join(schema_dir, "extraction_adapter.schema.json"))
      adapters = {}
      files.each do |path|
        document = JSON.parse(File.read(path, encoding: "utf-8"))
        label = File.basename(path)
        begin
          Schema.validate!(document, schema, label: label)
        rescue Schema::InvalidSchema => error
          raise InvalidAdapter, error.message
        end
        validate_adapter_semantics!(document, label)
        framework = document.fetch("framework")
        raise InvalidAdapter, "duplicate adapter for #{framework.inspect}" if adapters.key?(framework)

        adapters[framework] = {
          "framework" => framework,
          "path" => path,
          "document" => document,
          "sha256" => Canonical.sha256(document),
          "rules" => document.fetch("rules").map { |rule| rule.merge("compiled" => Regexp.new(rule.fetch("regex"))) },
          "markers" => document.fetch("unmodeled_markers").map do |marker|
            marker.merge("compiled" => Regexp.new(marker.fetch("regex")))
          end
        }
      end
      adapters
    end

    def validate_adapter_semantics!(adapter, label)
      framework = adapter.fetch("framework")
      unless SUPPORTED_FRAMEWORKS.include?(framework)
        raise InvalidAdapter, "#{label}: unsupported framework #{framework.inspect}"
      end

      rule_ids = adapter.fetch("rules").map { |rule| rule.fetch("id") }
      raise InvalidAdapter, "#{label}: duplicate rule ids" unless rule_ids.uniq == rule_ids

      adapter.fetch("rules").each do |rule|
        Regexp.new(rule.fetch("regex"))
        placeholders = rule.fetch("expression").scan(/\$\{(\d+)\}/).flatten.map(&:to_i)
        raise InvalidAdapter, "#{label}: rule #{rule['id']} uses capture 0" if placeholders.include?(0)
        if rule.fetch("confidence") < UNKNOWN_CONFIDENCE_THRESHOLD && rule.fetch("unknowns").empty?
          raise InvalidAdapter, "#{label}: rule #{rule['id']} is low confidence but declares no unknown"
        end
      end
      adapter.fetch("unmodeled_markers").each { |marker| Regexp.new(marker.fetch("regex")) }
      builds = adapter.fetch("contracts").map { |contract| contract.fetch("construct") }
      raise InvalidAdapter, "#{label}: duplicate contracts" unless builds.uniq == builds
      raise InvalidAdapter, "#{label}: dependency contract is missing" unless adapter.dig("dependency_contract", "contract_id")
      raise InvalidAdapter, "#{label}: provenance is not neutral" unless adapter.dig("provenance", "neutral_fixture") == true
      true
    rescue JSON::ParserError => error
      raise InvalidAdapter, "#{label}: #{error.message}"
    end

    # Finds every directory that declares all of an adapter's detection markers.
    def discover_apps(root:, adapters: nil, frameworks: nil)
      adapters ||= load_adapters
      selected = frameworks.nil? || frameworks.empty? ? adapters : adapters.slice(*Array(frameworks))
      unknown = Array(frameworks) - adapters.keys
      raise Invalid, "unsupported framework filter: #{unknown.join(', ')}" unless unknown.empty?

      root = File.expand_path(root)
      directories = [root] + Dir.glob(File.join(root, "**/"), File::FNM_DOTMATCH).filter_map do |path|
        next unless File.directory?(path)
        next if File.symlink?(path)
        next if ignored_path?(path, root)

        path
      end
      apps = []
      directories.sort_by { |path| [path.count(File::SEPARATOR), path] }.each do |directory|
        next if File.symlink?(directory)

        selected.each_value do |adapter|
          markers = adapter.dig("document", "detection", "markers")
          next unless markers.all? { |marker| File.exist?(File.join(directory, marker)) }

          relative = relative_path(directory, root)
          id = relative.empty? ? File.basename(root) : relative
          apps << {
            "id" => id,
            "framework" => adapter.fetch("framework"),
            "language" => adapter.dig("document", "language"),
            "root" => relative.empty? ? "." : relative,
            "absolute_root" => directory,
            "adapter_version" => adapter.dig("document", "adapter_version"),
            "adapter_sha256" => adapter.fetch("sha256"),
            "detection_markers" => markers
          }
        end
      end
      raise Invalid, "no supported framework application found under #{root}" if apps.empty?

      apps.sort_by { |app| [app.fetch("id"), app.fetch("framework")] }
    end

    def ignored_path?(path, root)
      relative = relative_path(path, root)
      return true if relative.empty?

      relative.split("/").any? { |segment| IGNORED_DIRECTORIES.include?(segment) }
    end

    def relative_path(path, root)
      Pathname.new(File.expand_path(path)).relative_path_from(Pathname.new(File.expand_path(root))).to_s.tr("\\", "/")
    rescue ArgumentError
      File.expand_path(path)
    end

    def inventory(root:, apps:, adapters:)
      root = File.expand_path(root)
      sources = []
      dependencies = []
      apps.each do |app|
        adapter = adapters.fetch(app.fetch("framework"))
        globs = adapter.dig("document", "detection", "source_globs")
        files = globs.flat_map { |glob| glob_files(app.fetch("absolute_root"), glob) }
        files += adapter.dig("document", "dependency_files").map do |file|
          File.join(app.fetch("absolute_root"), file)
        end
        files.select { |path| File.file?(path) && !File.symlink?(path) }.uniq.sort.each do |path|
          relative = relative_path(path, root)
          dependency = adapter.dig("document", "dependency_files").include?(relative_path(path, app.fetch("absolute_root")))
          if dependency
            dependencies << {
              "app" => app.fetch("id"),
              "path" => relative,
              "sha256" => Canonical.file_sha256(path)
            }
            next
          end
          content = File.read(path, encoding: "utf-8")
          sources << {
            "app" => app.fetch("id"),
            "framework" => app.fetch("framework"),
            "path" => relative,
            "role" => source_role(adapter.dig("document"), relative_path(path, app.fetch("absolute_root"))),
            "sha256" => Canonical.file_sha256(path),
            "line_count" => content.lines.length
          }
        end
      end
      source_index = sources.uniq { |source| source.fetch("path") }
      dependency_index = dependencies.uniq { |dependency| dependency.fetch("path") }
      missing = apps.flat_map do |app|
        adapters.fetch(app.fetch("framework")).dig("document", "dependency_files").filter_map do |file|
          relative = File.join(app.fetch("root"), file).tr("\\", "/")
          relative unless File.file?(File.expand_path(relative, root))
        end
      end
      {
        "schema_version" => SCHEMA_VERSION,
        "sources" => source_index.sort_by { |source| source.fetch("path") },
        "dependencies" => dependency_index.sort_by { |dependency| dependency.fetch("path") },
        "missing_dependency_files" => missing.sort,
        "totals" => {
          "sources" => source_index.length,
          "dependencies" => dependency_index.length,
          "by_framework" => source_index.group_by { |source| source.fetch("framework") }.transform_values(&:length),
          "by_role" => source_index.group_by { |source| source.fetch("role") }.transform_values(&:length)
        },
        "sha256" => Canonical.sha256(
          "sources" => source_index.sort_by { |source| source.fetch("path") },
          "dependencies" => dependency_index.sort_by { |dependency| dependency.fetch("path") }
        )
      }
    end

    def glob_files(app_root, glob)
      Dir.glob(File.join(app_root, glob), File::FNM_EXTGLOB).sort
    end

    def source_role(adapter, relative)
      match = Array(adapter["source_roles"]).find do |row|
        File.fnmatch?(row.fetch("glob"), relative, File::FNM_PATHNAME | File::FNM_EXTGLOB)
      end
      match ? match.fetch("role") : "other"
    end

    def extract(root:, frameworks: nil, adapters: nil, generated_at: nil, commit: nil)
      root = File.expand_path(root)
      adapters ||= load_adapters
      apps = discover_apps(root: root, adapters: adapters, frameworks: frameworks)
      inv = inventory(root: root, apps: apps, adapters: adapters)
      raise Invalid, "missing dependency files: #{inv['missing_dependency_files'].join(', ')}" if
        inv.fetch("missing_dependency_files").any?

      candidates = []
      unmodeled = []
      apps.each do |app|
        adapter = adapters.fetch(app.fetch("framework"))
        source_paths = inv.fetch("sources")
                          .select { |source| source.fetch("app") == app.fetch("id") }
                          .map { |source| File.expand_path(source.fetch("path"), root) }
        source_paths.each do |path|
          lines = File.read(path, encoding: "utf-8").lines(chomp: true)
          lines.each_with_index do |line, index|
            candidates.concat(candidates_for_line(app, adapter, path, root, line, index + 1))
            unmodeled.concat(unmodeled_for_line(app, adapter, path, root, line, index + 1))
          end
        end
      end
      manifest = {
        "schema_version" => SCHEMA_VERSION,
        "contract_version" => MANIFEST_CONTRACT,
        "kind" => "ml50_extraction_manifest",
        "data_classification" => "neutral_fixture",
        "repository" => {
          "root" => ".",
          "commit" => commit || git_commit(root),
          "inventory_sha256" => inv.fetch("sha256")
        },
        "apps" => apps.map { |app| app.reject { |key, _value| key == "absolute_root" } },
        "inventory" => inv,
        "dependencies" => inv.fetch("dependencies"),
        "candidates" => candidates.sort_by { |candidate| candidate.fetch("id") },
        "unmodeled" => unmodeled.sort_by { |item| [item.fetch("path"), item.fetch("line"), item.fetch("construct")] },
        "producer" => {
          "tool" => "ml50_extraction",
          "tool_version" => TOOL_VERSION,
          "generator" => "ML50::Extraction.extract"
        },
        "boundaries" => {
          "claim" => "extraction contract validated over neutral fixtures",
          "not_claimed" => [
            "framework runtime execution",
            "Lean proof or kernel checking",
            "semantic equivalence of arbitrary application behavior",
            "per-package dependency semantics"
          ],
          "assumptions" => [
            "adapter contracts are reviewed and versioned",
            "source files are read as UTF-8 text",
            "repository-relative paths identify source spans"
          ],
          "tcb" => ["Ruby standard library", "filesystem", "git", "adapter regex contracts"],
          "unknowns" => ["semantics of unmodeled constructs", "opaque dependency behavior"]
        },
        "generated_at" => generated_at || Time.now.utc.iso8601
      }
      Schema.validate!(manifest, Schema.load(File.join(schema_dir, "extraction_manifest.schema.json")),
                       label: "extraction manifest")
      manifest
    end

    def candidates_for_line(app, adapter, path, root, line, line_number)
      adapter.fetch("rules").filter_map do |rule|
        match = rule.fetch("compiled").match(line)
        next unless match

        expression = substitute(rule.fetch("expression"), match, rule)
        relative = relative_path(path, root)
        span = {
          "path" => relative,
          "start_line" => line_number,
          "end_line" => line_number,
          "start_column" => match.begin(0) + 1,
          "end_column" => [match.end(0), match.begin(0) + 1].max,
          "line_sha256" => Canonical.text_sha256(line)
        }
        {
          "schema_version" => SCHEMA_VERSION,
          "contract_version" => CANDIDATE_CONTRACT,
          "id" => candidate_id(app, adapter, rule, span),
          "app" => app.fetch("id"),
          "framework" => app.fetch("framework"),
          "rule_id" => rule.fetch("id"),
          "kind" => rule.fetch("kind"),
          "subject" => expression.split(/\s+/).first,
          "expression" => { "language" => "ml50.business_rule.text.v1", "text" => expression },
          "span" => span,
          "evidence" => [{
            "kind" => "source_span",
            "path" => relative,
            "sha256" => Canonical.file_sha256(path),
            "adapter_id" => app.fetch("framework"),
            "adapter_version" => app.fetch("adapter_version")
          }],
          "confidence" => {
            "score" => rule.fetch("confidence"),
            "method" => "static_contract_rule"
          },
          "unknowns" => rule.fetch("unknowns").dup,
          "producer" => {
            "adapter_id" => app.fetch("framework"),
            "adapter_version" => app.fetch("adapter_version"),
            "adapter_sha256" => adapter.fetch("sha256")
          }
        }
      end
    end

    def unmodeled_for_line(app, adapter, path, root, line, line_number)
      adapter.fetch("markers").filter_map do |marker|
        next unless marker.fetch("compiled").match?(line)

        contract = adapter.dig("document", "contracts").find do |item|
          item.fetch("construct") == marker.fetch("construct")
        end
        {
          "app" => app.fetch("id"),
          "path" => relative_path(path, root),
          "line" => line_number,
          "construct" => marker.fetch("construct"),
          "line_sha256" => Canonical.text_sha256(line),
          "disposition" => contract ? "contracted" : "rejected",
          "contract_id" => contract && contract.fetch("contract_id")
        }
      end
    end

    def substitute(template, match, rule)
      result = template.gsub(/\$\{(\d+)\}/) do
        index = Regexp.last_match(1).to_i
        value = match[index]
        raise Invalid, "rule #{rule.fetch('id')} expected capture #{index} that the regex did not produce" if value.nil?

        value
      end
      raise Invalid, "rule #{rule.fetch('id')} left an unresolved expression placeholder" if result.include?("${")

      result
    end

    def candidate_id(app, adapter, rule, span)
      digest = Digest::SHA256.hexdigest(
        Canonical.json(
          "app" => app.fetch("id"),
          "framework" => app.fetch("framework"),
          "adapter" => adapter.fetch("sha256"),
          "rule" => rule.fetch("id"),
          "path" => span.fetch("path"),
          "line" => span.fetch("start_line"),
          "column" => span.fetch("start_column")
        )
      )
      "#{app.fetch('framework')}.#{rule.fetch('id')}.#{digest[0, 12]}"
    end

    def git_commit(root)
      require "open3"
      stdout, _stderr, status = Open3.capture3("git", "-C", root, "rev-parse", "HEAD")
      status.success? && stdout.strip.match?(/\A[0-9a-f]{40}\z/) ? stdout.strip : ("0" * 40)
    rescue StandardError
      "0" * 40
    end

    # Independently validates a manifest. The returned report is authoritative:
    # manifest fields such as candidate status, counts, and coverage are ignored.
    def validate(manifest:, root:, adapters: nil, now: Time.now.utc)
      root = File.expand_path(root)
      report = {
        "schema_version" => SCHEMA_VERSION,
        "contract_version" => VALIDATION_CONTRACT,
        "kind" => "ml50_extraction_validation",
        "generated_at" => now.utc.iso8601,
        "criterion_ids" => CRITERION_IDS,
        "status" => "rejected",
        "ok" => false,
        "environment" => {
          "ruby_version" => RUBY_VERSION,
          "tool" => "ml50_extraction",
          "tool_version" => TOOL_VERSION,
          "network" => "disabled",
          "seed" => "none"
        },
        "inputs" => {
          "manifest_sha256" => Canonical.sha256(manifest),
          "inventory_sha256" => nil
        },
        "boundaries" => {
          "claim" => "independent extraction-contract replay over the recorded sources",
          "not_claimed" => ["framework runtime execution", "Lean proof", "general application equivalence"],
          "tcb" => ["Ruby standard library", "filesystem", "git", "adapter regex contracts"]
        },
        "blockers" => [],
        "warnings" => [],
        "candidates" => [],
        "coverage" => nil,
        "unmodeled" => nil,
        "dependencies" => nil,
        "data_policy" => nil,
        "inventory" => nil
      }
      begin
        Schema.validate!(manifest, Schema.load(File.join(schema_dir, "extraction_manifest.schema.json")),
                         label: "extraction manifest")
      rescue Schema::InvalidSchema => error
        report["blockers"] << error.message
        return report
      end
      begin
        adapters ||= load_adapters
      rescue InvalidAdapter => error
        report["blockers"] << error.message
        return report
      end

      manifest_apps = Array(manifest.fetch("apps"))
      manifest_apps.each do |app|
        unless SUPPORTED_FRAMEWORKS.include?(app["framework"])
          report["blockers"] << "unsupported framework #{app['framework'].inspect} for app #{app['id'].inspect}"
        end
      end
      actual_apps = discover_apps(root: root, adapters: adapters)
      compare_apps(report, manifest_apps, actual_apps, adapters)

      actual_inventory = inventory(root: root, apps: actual_apps, adapters: adapters)
      report["inputs"]["inventory_sha256"] = actual_inventory.fetch("sha256")
      report["inventory"] = {
        "recomputed_sha256" => actual_inventory.fetch("sha256"),
        "manifest_sha256" => manifest.dig("repository", "inventory_sha256"),
        "matches" => actual_inventory.fetch("sha256") == manifest.dig("repository", "inventory_sha256"),
        "sources" => actual_inventory.fetch("totals", {}).fetch("sources", 0),
        "dependencies" => actual_inventory.fetch("totals", {}).fetch("dependencies", 0)
      }
      unless report["inventory"].fetch("matches")
        report["blockers"] << "source inventory changed since extraction; evidence is stale"
      end
      if actual_inventory.fetch("missing_dependency_files").any?
        report["blockers"] << "missing dependency files: #{actual_inventory['missing_dependency_files'].join(', ')}"
      end

      dependency_report = dependency_audit(manifest: manifest, root: root, inventory: actual_inventory)
      report["dependencies"] = dependency_report
      dependency_report.fetch("invalidated").each do |entry|
        report["blockers"] << "dependency evidence invalidated: #{entry['path']} (#{entry['reason']})"
      end

      data_files = actual_inventory.fetch("sources").map { |source| source.fetch("path") } +
                   actual_inventory.fetch("dependencies").map { |dependency| dependency.fetch("path") }
      data_report = DataPolicy.scan_files(data_files, root: root)
      report["data_policy"] = {
        "status" => data_report.all? { |item| item["status"] == "neutral" } ? "neutral" : "rejected",
        "files" => data_report
      }
      report["blockers"] << "non-neutral data found in extracted sources" unless report.dig("data_policy", "status") == "neutral"

      unmodeled_report, unmodeled_blockers = validate_unmodeled(
        manifest: manifest, root: root, inventory: actual_inventory, adapters: adapters
      )
      report["unmodeled"] = unmodeled_report
      report["blockers"].concat(unmodeled_blockers)

      expected = expected_candidates(actual_inventory, actual_apps, adapters, root)
      candidates, candidate_blockers = validate_candidates(
        manifest: manifest, root: root, inventory: actual_inventory, adapters: adapters
      )
      report["candidates"] = candidates
      report["blockers"].concat(candidate_blockers)
      coverage, coverage_blockers = compare_coverage(expected, candidates)
      report["coverage"] = coverage
      report["blockers"].concat(coverage_blockers)

      report["blockers"] = report["blockers"].uniq
      unknown_candidates = candidates.count { |candidate| candidate.fetch("status") == "unknown" }
      report["status"] = if report["blockers"].any?
                           "rejected"
                         elsif unknown_candidates.positive? || report.dig("unmodeled", "contracted").to_i.positive?
                           "incomplete"
                         else
                           "verified"
                         end
      report["ok"] = report["status"] == "verified"
      report["summary"] = {
        "apps" => report.dig("coverage", "by_framework")&.keys&.length.to_i,
        "candidates" => candidates.length,
        "verified_candidates" => candidates.count { |candidate| candidate.fetch("status") == "verified" },
        "unknown_candidates" => unknown_candidates,
        "rejected_candidates" => candidates.count { |candidate| candidate.fetch("status") == "rejected" },
        "rejected_unmodeled" => report.dig("unmodeled", "rejected").to_i,
        "contracted_unmodeled" => report.dig("unmodeled", "contracted").to_i
      }
      report
    end

    def validate!(**kwargs)
      report = validate(**kwargs)
      raise Invalid, report.fetch("blockers").join("\n") unless report.fetch("ok")

      report
    end

    def compare_apps(report, manifest_apps, actual_apps, adapters)
      expected = actual_apps.to_h { |app| [[app.fetch("id"), app.fetch("framework")], app] }
      submitted = manifest_apps.to_h { |app| [[app.fetch("id"), app.fetch("framework")], app] }
      (expected.keys - submitted.keys).each do |id, framework|
        report["blockers"] << "app #{id.inspect} (#{framework}) is present but absent from the manifest"
      end
      (submitted.keys - expected.keys).each do |id, framework|
        report["blockers"] << "manifest app #{id.inspect} (#{framework}) was not discovered on disk"
      end
      (expected.keys & submitted.keys).each do |key|
        id, framework = key
        next unless adapters.key?(framework)

        actual = expected.fetch(key)
        submitted_app = submitted.fetch(key)
        if submitted_app["adapter_sha256"] != actual.fetch("adapter_sha256")
          report["blockers"] << "adapter #{framework} changed for app #{id.inspect}; evidence is stale"
        end
        if submitted_app["adapter_version"] != actual.fetch("adapter_version")
          report["blockers"] << "adapter version mismatch for app #{id.inspect}"
        end
        next if submitted_app["root"] == actual.fetch("root")

        report["blockers"] << "app #{id.inspect} root does not match the discovered root"
      end
    end

    def dependency_audit(manifest:, root:, inventory: nil)
      adapters = load_adapters
      inventory ||= inventory(root: root, apps: discover_apps(root: root, adapters: adapters), adapters: adapters)
      actual = inventory.fetch("dependencies").to_h { |dependency| [dependency.fetch("path"), dependency] }
      recorded = Array(manifest["dependencies"])
      entries = recorded.map do |dependency|
        path = dependency.fetch("path")
        current = actual[path]
        reason = if current.nil?
                   "dependency file missing"
                 elsif current.fetch("sha256") != dependency.fetch("sha256")
                   "dependency version/content changed"
                 end
        {
          "path" => path,
          "app" => dependency["app"],
          "recorded_sha256" => dependency["sha256"],
          "actual_sha256" => current && current["sha256"],
          "status" => reason ? "invalidated" : "bound",
          "reason" => reason
        }
      end
      missing = actual.keys - recorded.map { |dependency| dependency.fetch("path") }
      missing.each do |path|
        entries << {
          "path" => path,
          "app" => actual.fetch(path)["app"],
          "recorded_sha256" => nil,
          "actual_sha256" => actual.fetch(path)["sha256"],
          "status" => "unrecorded",
          "reason" => "dependency file was not recorded in the manifest"
        }
      end
      invalidated = entries.reject { |entry| entry.fetch("status") == "bound" }
      {
        "status" => invalidated.empty? ? "bound" : "invalidated",
        "bound" => invalidated.empty?,
        "entries" => entries.sort_by { |entry| entry.fetch("path") },
        "invalidated" => invalidated
      }
    end

    def validate_unmodeled(manifest:, root:, inventory:, adapters:)
      actual = []
      inventory.fetch("sources").each do |source|
        app = manifest.fetch("apps").find { |item| item.fetch("id") == source.fetch("app") }
        next unless app

        adapter = adapters[app.fetch("framework")]
        next unless adapter

        path = File.expand_path(source.fetch("path"), root)
        File.read(path, encoding: "utf-8").lines(chomp: true).each_with_index do |line, index|
          adapter.fetch("markers").each do |marker|
            next unless marker.fetch("compiled").match?(line)

            contract = adapter.dig("document", "contracts").find do |item|
              item.fetch("construct") == marker.fetch("construct")
            end
            actual << {
              "app" => source.fetch("app"),
              "path" => source.fetch("path"),
              "line" => index + 1,
              "construct" => marker.fetch("construct"),
              "line_sha256" => Canonical.text_sha256(line),
              "disposition" => contract ? "contracted" : "rejected",
              "contract_id" => contract && contract.fetch("contract_id")
            }
          end
        end
      end
      expected = actual.to_h { |item| [[item["app"], item["path"], item["line"], item["construct"]], item] }
      submitted = Array(manifest["unmodeled"]).to_h do |item|
        [[item["app"], item["path"], item["line"], item["construct"]], item]
      end
      blockers = []
      (expected.keys - submitted.keys).each do |key|
        item = expected.fetch(key)
        blockers << "unreported #{item['construct']} at #{item['path']}:#{item['line']}"
      end
      (submitted.keys - expected.keys).each do |key|
        item = submitted.fetch(key)
        blockers << "recorded unmodeled construct not present at #{item['path']}:#{item['line']}"
      end
      (expected.keys & submitted.keys).each do |key|
        item = expected.fetch(key)
        reported = submitted.fetch(key)
        if reported["line_sha256"] != item["line_sha256"]
          blockers << "unmodeled span changed at #{item['path']}:#{item['line']}"
        end
        if reported["disposition"] != item["disposition"]
          blockers << "unmodeled disposition mismatch at #{item['path']}:#{item['line']}"
        end
      end
      rejected = actual.count { |item| item.fetch("disposition") == "rejected" }
      contracted = actual.count { |item| item.fetch("disposition") == "contracted" }
      rejected_items = actual.select { |item| item.fetch("disposition") == "rejected" }
      rejected_items.each do |item|
        blockers << "unmodeled #{item['construct']} is not contracted at #{item['path']}:#{item['line']}"
      end
      [
        {
          "independent" => true,
          "rejected" => rejected,
          "contracted" => contracted,
          "findings" => actual.sort_by { |item| [item["path"], item["line"], item["construct"]] },
          "contracts" => adapters.values.flat_map do |adapter|
            adapter.dig("document", "contracts").map { |contract| contract.merge("framework" => adapter.fetch("framework")) }
          end.concat(adapters.values.map do |adapter|
            adapter.dig("document", "dependency_contract").merge("framework" => adapter.fetch("framework"))
          end)
        },
        blockers
      ]
    end

    def expected_candidates(inventory, apps, adapters, root)
      app_by_id = apps.to_h { |app| [app.fetch("id"), app] }
      expected = []
      inventory.fetch("sources").each do |source|
        app = app_by_id[source.fetch("app")]
        next unless app

        adapter = adapters[app.fetch("framework")]
        path = File.expand_path(source.fetch("path"), root)
        lines = File.read(path, encoding: "utf-8").lines(chomp: true)
        lines.each_with_index do |line, index|
          adapter.fetch("rules").each do |rule|
            match = rule.fetch("compiled").match(line)
            next unless match

            expected << {
              "key" => [app.fetch("framework"), rule.fetch("id"), source.fetch("path"), index + 1,
                        match.begin(0) + 1, [match.end(0), match.begin(0) + 1].max],
              "expression" => substitute(rule.fetch("expression"), match, rule)
            }
          end
        end
      end
      expected
    end

    def validate_candidates(manifest:, root:, inventory:, adapters:)
      candidate_schema = Schema.load(File.join(schema_dir, "extraction_candidate.schema.json"))
      inventory_sources = inventory.fetch("sources").to_h { |source| [source.fetch("path"), source] }
      app_by_id = Array(manifest["apps"]).to_h { |app| [app.fetch("id"), app] }
      seen = {}
      reports = Array(manifest["candidates"]).map do |candidate|
        blockers = []
        begin
          Schema.validate!(candidate, candidate_schema, label: "candidate #{candidate['id']}")
        rescue Schema::InvalidSchema => error
          blockers << error.message
        end
        id = candidate["id"].to_s
        blockers << "duplicate candidate id #{id.inspect}" if seen.key?(id)
        seen[id] = true
        app = app_by_id[candidate["app"]]
        blocker = nil
        if app.nil?
          blockers << "candidate #{id.inspect} refers to unknown app #{candidate['app'].inspect}"
        elsif candidate["framework"] != app["framework"]
          blockers << "candidate #{id.inspect} framework does not match its app"
        end
        adapter = adapters[candidate["framework"]]
        rule = adapter&.fetch("rules")&.find { |item| item.fetch("id") == candidate["rule_id"] }
        blockers << "candidate #{id.inspect} uses an unknown adapter rule" if rule.nil?
        if adapter && candidate.dig("producer", "adapter_sha256") != adapter.fetch("sha256")
          blockers << "candidate #{id.inspect} was produced by a different adapter revision"
        end
        if rule
          if candidate.dig("confidence", "score") != rule.fetch("confidence")
            blockers << "candidate #{id.inspect} inflates or changes the rule confidence"
          end
          if Array(candidate["unknowns"]).sort != rule.fetch("unknowns").sort
            blockers << "candidate #{id.inspect} changes the rule unknown set"
          end
          if candidate["kind"] != rule.fetch("kind")
            blockers << "candidate #{id.inspect} changes the rule kind"
          end
        end
        source = inventory_sources[candidate.dig("span", "path")]
        if source.nil?
          blockers << "candidate #{id.inspect} has no source span in the independent inventory"
          blocker = "missing_source_span"
        else
          path = File.expand_path(source.fetch("path"), root)
          absolute = path
          lines = File.read(absolute, encoding: "utf-8").lines(chomp: true)
          line_number = candidate.dig("span", "start_line").to_i
          line = lines[line_number - 1]
          if line_number < 1 || line_number > lines.length || line.nil?
            blockers << "candidate #{id.inspect} span line is outside #{source['path']}"
            blocker = "missing_source_span"
          else
            if candidate.dig("span", "line_sha256") != Canonical.text_sha256(line)
              blockers << "candidate #{id.inspect} span no longer matches the source line"
            end
            if rule
              match = rule.fetch("compiled").match(line)
              if match.nil?
                blockers << "candidate #{id.inspect} cites a line where the rule does not match"
                blocker = "missing_source_span"
              else
                expected_columns = [match.begin(0) + 1, [match.end(0), match.begin(0) + 1].max]
                actual_columns = [candidate.dig("span", "start_column").to_i, candidate.dig("span", "end_column").to_i]
                if actual_columns != expected_columns
                  blockers << "candidate #{id.inspect} span columns do not identify the rule match"
                end
                expected_expression = substitute(rule.fetch("expression"), match, rule)
                if candidate.dig("expression", "text") != expected_expression
                  blockers << "candidate #{id.inspect} expression is not the expression at the cited source span"
                end
              end
            end
          end
          evidence = Array(candidate["evidence"]).find do |item|
            item["kind"] == "source_span" && item["path"] == source.fetch("path")
          end
          if evidence.nil?
            blockers << "candidate #{id.inspect} has no source-span evidence"
            blocker = "missing_span_evidence"
          else
            if evidence["sha256"] != source.fetch("sha256")
              blockers << "candidate #{id.inspect} evidence digest does not match the source file"
            end
            if adapter && (evidence["adapter_id"] != adapter.fetch("framework") ||
                           evidence["adapter_version"] != adapter.dig("document", "adapter_version"))
              blockers << "candidate #{id.inspect} evidence names a different adapter"
            end
          end
        end
        data_findings = DataPolicy.findings([candidate.dig("expression", "text"), candidate["subject"]].join(" "))
        unless data_findings.empty?
          blockers << "candidate #{id.inspect} contains non-neutral data patterns: #{data_findings.map(&:kind).join(', ')}"
        end
        unknown = rule && (rule.fetch("confidence") < UNKNOWN_CONFIDENCE_THRESHOLD || rule.fetch("unknowns").any?)
        {
          "id" => id,
          "app" => candidate["app"],
          "framework" => candidate["framework"],
          "rule_id" => candidate["rule_id"],
          "expression" => candidate.dig("expression", "text"),
          "span" => candidate["span"],
          "confidence" => candidate.dig("confidence", "score"),
          "status" => if blockers.any?
                        "rejected"
                      elsif unknown
                        "unknown"
                      else
                        "verified"
                      end,
          "blocker_kind" => blocker,
          "blockers" => blockers
        }
      end
      blockers = reports.flat_map { |report| report.fetch("blockers").map { |message| "#{report['id']}: #{message}" } }
      [reports, blockers]
    end

    def compare_coverage(expected, candidates)
      expected_by_key = expected.to_h { |item| [item.fetch("key"), item] }
      actual_by_key = candidates.each_with_object({}) do |candidate, map|
        span = candidate["span"] || {}
        key = [candidate["framework"], candidate["rule_id"], span["path"], span["start_line"],
               span["start_column"], span["end_column"]]
        map[key] = candidate
      end
      missing = expected_by_key.keys - actual_by_key.keys
      fabricated = actual_by_key.keys - expected_by_key.keys
      blockers = []
      missing.each do |key|
        item = expected_by_key.fetch(key)
        blockers << "independent extraction found a candidate the manifest omitted: #{key[0]} #{key[1]} at #{key[2]}:#{key[3]}"
        _ = item
      end
      fabricated.each do |key|
        blockers << "manifest candidate is not derivable from the source: #{key.join(' ')}"
      end
      expected.each do |item|
        candidate = actual_by_key[item.fetch("key")]
        next unless candidate && candidate["status"] != "rejected"

        if candidate["expression"] != item.fetch("expression")
          blockers << "manifest candidate expression differs from the independent rule result at #{item['key'][2]}:#{item['key'][3]}"
        end
      end
      frameworks = expected.map { |item| item.fetch("key").first }.uniq.sort
      by_framework = frameworks.to_h do |framework|
        expected_keys = expected.select { |item| item.fetch("key").first == framework }.map { |item| item.fetch("key") }
        actual = expected_keys.filter_map { |key| actual_by_key[key] }
        verified = actual.select { |candidate| candidate.fetch("status") == "verified" }
        unknown = actual.select { |candidate| candidate.fetch("status") == "unknown" }
        rejected = actual.select { |candidate| candidate.fetch("status") == "rejected" }
        [framework, {
          "expected" => expected_keys.length,
          "submitted" => actual.length,
          "verified" => verified.length,
          "unknown" => unknown.length,
          "rejected" => rejected.length,
          "coverage_ratio" => expected_keys.empty? ? 1.0 : (verified.length.to_f / expected_keys.length).round(4)
        }]
      end
      report = {
        "independent" => true,
        "expected_candidates" => expected.length,
        "submitted_candidates" => candidates.length,
        "matched_candidates" => (expected_by_key.keys & actual_by_key.keys).length,
        "missing_candidates" => missing.map { |key| key.join(":") },
        "fabricated_candidates" => fabricated.map { |key| key.join(":") },
        "by_framework" => by_framework
      }
      [report, blockers]
    end
  end
end
