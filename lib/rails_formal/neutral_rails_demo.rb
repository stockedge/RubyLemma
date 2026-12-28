# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "time"
require "timeout"

require_relative "governance"
require_relative "read_only_inventory"
require_relative "validation"
require_relative "neutral_runtime"
require_relative "evidence_graph_query"

module RailsFormal
  # Issue #198 W-RF01.3: neutral Rails demonstration over rails_example and an
  # independent small Rails consumer. Static inventory and the existing
  # SpecificationMap are combined with independent expected values, isolated
  # execution observations, source spans, unknowns, and counterexamples.
  module NeutralRailsDemo
    VERSION = "1.0.0"
    KIND = "rails_formal_neutral_rails_demo"
    OBSERVATIONS_KIND = "rails_formal_neutral_demo_observations"
    MANIFEST_KIND = "rails_formal_neutral_demo_manifest"
    ENGINE_ROOT = File.expand_path("../..", __dir__)
    EXPECTATIONS_PATH = File.join(ENGINE_ROOT, "rails_formal/assurance/neutral_rails_demo_expectations.json")
    DRIVER_PATH = File.join(ENGINE_ROOT, "lib/rails_formal/neutral_driver.rb")
    SPEC_VIEWS_TOOL = File.join(ENGINE_ROOT, "tools/spec_views.rb")
    TARGETS = {
      "rails_example" => {
        "default_root" => File.join(ENGINE_ROOT, "rails_example"),
        "label" => "rails_example"
      },
      "neutral_consumer" => {
        "default_root" => File.join(ENGINE_ROOT, "test/fixtures/rails_demo/neutral_rails_consumer"),
        "label" => "neutral_consumer"
      }
    }.freeze
    EXPECTED_KEYS = %w[
      http_status body_subset exception_class rescued_exception_class network_attempted
      db_delta state_counts state_contains
    ].freeze

    class InvalidInput < ArgumentError; end
    class PolicyViolation < StandardError
      attr_reader :code

      def initialize(message, code: "policy_violation")
        super(message)
        @code = code
      end
    end

    module_function

    def normalize_path(path)
      path.to_s.tr("\\", "/").sub(%r{/\z}, "")
    end

    def inside_directory?(candidate, base)
      c = normalize_path(candidate)
      b = normalize_path(base)
      if Gem.win_platform?
        c = c.downcase
        b = b.downcase
      end
      c == b || c.start_with?("#{b}/")
    end

    def default_roots
      TARGETS.to_h { |kind, entry| [kind, entry.fetch("default_root")] }
    end

    def load_expectations(path = EXPECTATIONS_PATH)
      document = JSON.parse(File.binread(path))
      raise InvalidInput, "expectations schema_version must be 1" unless document["schema_version"] == 1
      raise InvalidInput, "expectations kind is invalid" unless document["kind"] == "rails_formal_neutral_demo_expectations"
      minimum = document.fetch("minimum_selected_paths", 6)
      raise InvalidInput, "minimum_selected_paths must be at least 6" unless minimum.is_a?(Integer) && minimum >= 6

      targets = document.fetch("targets")
      TARGETS.each_key do |kind|
        entries = targets.fetch(kind).fetch("paths")
        raise InvalidInput, "target #{kind} must define at least #{minimum} paths" unless entries.is_a?(Array) && entries.length >= minimum
        ids = entries.map { |entry| entry.fetch("id") }
        raise InvalidInput, "duplicate path id in target #{kind}" unless ids.uniq == ids
        entries.each do |entry|
          unknown_keys = entry.fetch("expected").keys - EXPECTED_KEYS
          raise InvalidInput, "unknown expectation keys for #{entry['id']}: #{unknown_keys.join(', ')}" unless unknown_keys.empty?
          spans = entry.fetch("source_spans")
          raise InvalidInput, "path #{entry['id']} has no source spans" unless spans.is_a?(Array) && !spans.empty?
          spans.each do |span|
            raise InvalidInput, "source span path must be relative for #{entry['id']}" unless relative_path?(span.fetch("file"))
            Regexp.new(span.fetch("pattern"))
          end
        end
      end
      document
    rescue JSON::ParserError => error
      raise InvalidInput, "expectations JSON is invalid: #{error.message}"
    rescue KeyError => error
      raise InvalidInput, "expectations document is missing #{error.message}"
    end

    def relative_path?(path)
      path.is_a?(String) && !path.empty? && !path.start_with?("/", "\\") &&
        !path.match?(/\A[A-Za-z]:/) && !path.split(/[\\\/]/).include?("..")
    end

    def validate_expectations_digest(path = EXPECTATIONS_PATH)
      Digest::SHA256.file(path).hexdigest
    end

    def select_paths(expectations, selected_ids)
      all = expectations.fetch("targets").flat_map do |target, entry|
        entry.fetch("paths").map { |path| [target, path] }
      end
      return [all, []] if selected_ids.empty?

      wanted = selected_ids.map(&:to_s).uniq
      known = all.map { |_target, path| path.fetch("id") }
      unknown = wanted - known
      raise InvalidInput, "unknown --select path id(s): #{unknown.join(', ')}" unless unknown.empty?

      selected = all.select { |_target, path| wanted.include?(path.fetch("id")) }
      [selected, wanted]
    end

    def collect_inventory_unknowns(kind, inventory)
      unknowns = []
      inventory.dig("inventory", "categories").each do |category, entry|
        Array(entry["files"]).each do |file|
          next unless %w[unparsed dynamic].include?(file["status"])

          unknowns << {
            "id" => "inventory:#{kind}:file:#{file['path']}",
            "kind" => "inventory_file_#{file['status']}",
            "target" => kind,
            "category" => category,
            "path" => file["path"],
            "status" => file["status"],
            "reason" => file["reason"] || "unparsed or dynamic construct"
          }
        end
        Array(entry["declarations"]).each do |declaration|
          next unless %w[unparsed dynamic].include?(declaration["status"])

          unknowns << {
            "id" => "inventory:#{kind}:declaration:#{declaration['path']}:#{declaration['line']}",
            "kind" => "inventory_declaration_#{declaration['status']}",
            "target" => kind,
            "category" => category,
            "path" => declaration["path"],
            "line" => declaration["line"],
            "status" => declaration["status"],
            "reason" => declaration["reason"] || "unparsed or dynamic declaration"
          }
        end
      end
      Array(inventory.dig("inventory", "out_of_scope")).each do |file|
        unknowns << {
          "id" => "inventory:#{kind}:out_of_scope:#{file['path']}",
          "kind" => "inventory_out_of_scope",
          "target" => kind,
          "path" => file["path"],
          "status" => "out_of_scope",
          "reason" => file["reason"] || "outside declared inventory categories"
        }
      end
      unknowns.sort_by { |row| [row["kind"], row["path"].to_s, row["line"].to_i] }
    end

    def resolve_source_spans(root, selectors)
      physical_root = File.realpath(root)
      selectors.map do |selector|
        relative = selector.fetch("file")
        absolute = File.expand_path(relative, physical_root)
        unless inside_directory?(absolute, physical_root) && File.file?(absolute)
          next {
            "role" => selector["role"], "symbol" => selector["symbol"],
            "path" => relative, "status" => "unresolved", "reason" => "file_missing",
            "exists" => false, "pattern" => selector.fetch("pattern")
          }
        end
        if File.lstat(absolute).symlink?
          next {
            "role" => selector["role"], "symbol" => selector["symbol"],
            "path" => relative, "status" => "unresolved", "reason" => "symlink_rejected",
            "exists" => false
          }
        end
        bytes = File.binread(absolute)
        text = bytes.dup.force_encoding("UTF-8")
        unless text.valid_encoding?
          next {
            "role" => selector["role"], "symbol" => selector["symbol"],
            "path" => relative, "status" => "unresolved", "reason" => "non_utf8_source",
            "exists" => true
          }
        end
        pattern = Regexp.new(selector.fetch("pattern"))
        lines = text.lines
        index = lines.index { |line| pattern.match?(line.sub(/\r\z/, "")) }
        unless index
          next {
            "role" => selector["role"], "symbol" => selector["symbol"],
            "path" => relative, "status" => "unresolved", "reason" => "pattern_not_found",
            "exists" => true, "pattern" => selector.fetch("pattern"),
            "sha256" => Digest::SHA256.hexdigest(bytes)
          }
        end
        line = lines[index].sub(/\r\z/, "")
        match = pattern.match(line)
        start_line = index + 1
        end_line = start_line
        stripped = line.lstrip
        if stripped.start_with?("def ")
          indent = line[/\A\s*/].length
          (index + 1...lines.length).each do |candidate_index|
            candidate = lines[candidate_index].sub(/\r\z/, "")
            candidate_stripped = candidate.lstrip
            next unless candidate_stripped == "end" || candidate_stripped.start_with?("end ")

            if candidate[/\A\s*/].length <= indent
              end_line = candidate_index + 1
              break
            end
          end
        end
        {
          "role" => selector["role"],
          "symbol" => selector["symbol"],
          "path" => relative,
          "status" => "resolved",
          "exists" => true,
          "start_line" => start_line,
          "start_column" => match.begin(0) + 1,
          "end_line" => end_line,
          "end_column" => end_line == start_line ? match.end(0) + 1 : line.length + 1,
          "line_text" => line.strip,
          "sha256" => Digest::SHA256.hexdigest(bytes)
        }
      end
    end

    def normalize_delta(delta)
      return {} unless delta.is_a?(Hash)

      delta.each_with_object({}) do |(table, counts), out|
        next unless counts.is_a?(Hash)

        normalized = {
          "inserted" => counts.fetch("inserted", 0).to_i,
          "updated" => counts.fetch("updated", 0).to_i,
          "deleted" => counts.fetch("deleted", 0).to_i
        }
        next if normalized.values.all?(&:zero?)

        out[table.to_s] = normalized
      end.sort.to_h
    end

    def compare_expected(expected, observed, spans)
      mismatches = []
      expected.each do |key, value|
        case key
        when "http_status", "exception_class", "rescued_exception_class", "network_attempted"
          next if observed[key] == value

          mismatches << { "field" => key, "expected" => value, "observed" => observed[key] }
        when "body_subset"
          next if NeutralRuntime.subset?(value, observed["body"])

          mismatches << { "field" => "body_subset", "expected" => value, "observed" => observed["body"] }
        when "db_delta"
          expected_delta = normalize_delta(value)
          observed_delta = normalize_delta(observed["db_delta"])
          next if expected_delta == observed_delta

          mismatches << { "field" => "db_delta", "expected" => expected_delta, "observed" => observed_delta }
        when "state_counts"
          value.each do |table, count|
            actual = observed.dig("state_counts", table)
            next if actual == count

            mismatches << {
              "field" => "state_counts.#{table}", "expected" => count, "observed" => actual
            }
          end
        when "state_contains"
          value.each do |table, expected_rows|
            observed_rows = Array(observed.dig("state", table))
            Array(expected_rows).each do |expected_row|
              unless observed_rows.any? { |observed_row| NeutralRuntime.row_matches?(expected_row, observed_row) }
                mismatches << {
                  "field" => "state_contains.#{table}",
                  "expected" => expected_row,
                  "observed" => observed_rows
                }
              end
            end
          end
        end
      end
      spans.each do |span|
        next if span["status"] == "resolved"

        mismatches << {
          "field" => "source_span:#{span['path']}:#{span['symbol']}",
          "expected" => "resolved",
          "observed" => span["reason"] || "unresolved"
        }
      end
      mismatches
    end

    def tree_state(root)
      files = []
      walk = lambda do |directory, prefix|
        Dir.children(directory).sort.each do |name|
          next if name == ".git"

          absolute = File.join(directory, name)
          relative = prefix.empty? ? name : "#{prefix}/#{name}"
          stat = File.lstat(absolute)
          if stat.directory?
            walk.call(absolute, relative)
          elsif stat.file?
            files << [relative, Digest::SHA256.file(absolute).hexdigest]
          end
        end
      end
      walk.call(root, "")
      files.sort!
      {
        "file_count" => files.length,
        "tree_sha256" => Digest::SHA256.hexdigest(JSON.generate(files))
      }
    end

    def copy_checkout!(source, destination)
      Dir.children(source).sort.each do |name|
        next if name == ".git"

        FileUtils.cp_r(File.join(source, name), File.join(destination, name))
      end
    end

    def sanitized_environment(run_dir, isolated, database_path)
      env = {}
      %w[PATH Path SystemRoot SYSTEMROOT ComSpec COMSPEC PATHEXT TEMP TMP LANG LC_ALL].each do |key|
        env[key] = ENV[key] if ENV[key]
      end
      env["HOME"] = run_dir
      env["USERPROFILE"] = run_dir if Gem.win_platform?
      env.merge!(
        "RAILS_ENV" => "test",
        "RACK_ENV" => "test",
        "NODE_ENV" => "test",
        "DISABLE_NETWORK" => "1",
        "NETWORK_ALLOWED" => "0",
        "HTTP_PROXY" => "http://127.0.0.1:9",
        "HTTPS_PROXY" => "http://127.0.0.1:9",
        "ALL_PROXY" => "http://127.0.0.1:9",
        "http_proxy" => "http://127.0.0.1:9",
        "https_proxy" => "http://127.0.0.1:9",
        "all_proxy" => "http://127.0.0.1:9",
        "NO_PROXY" => "",
        "no_proxy" => "",
        "DATABASE_URL" => "isolated-file:#{normalize_path(File.join(isolated, 'db', 'neutral_demo.json'))}",
        "NEUTRAL_DEMO_DB" => normalize_path(database_path),
        "WORKFLOW_ISOLATION" => "temporary_checkout_copy"
      )
      env
    end

    def run_command(command, env:, chdir:, stdout_path:, stderr_path:, timeout:)
      timed_out = false
      exit_status = nil
      spawn_error = nil
      pid = nil
      begin
        pid = Process.spawn(env, *command, unsetenv_others: env.key?("WORKFLOW_ISOLATION"), chdir: chdir, in: File::NULL, out: stdout_path, err: stderr_path)
      rescue SystemCallError => error
        spawn_error = "#{error.class}"
      end
      if pid
        deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + timeout
        loop do
          waited = Process.waitpid2(pid, Process::WNOHANG)
          if waited
            exit_status = waited[1]
            break
          end
          if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
            timed_out = true
            begin
              Process.kill("KILL", pid)
            rescue SystemCallError
              nil
            end
            begin
              Process.waitpid2(pid)
            rescue SystemCallError
              nil
            end
            break
          end
          sleep 0.05
        end
      end
      {
        "timed_out" => timed_out,
        "exit_status" => timed_out ? 124 : (exit_status ? exit_status.exitstatus : nil),
        "spawn_error" => spawn_error,
        "stdout_sha256" => File.file?(stdout_path) ? Digest::SHA256.file(stdout_path).hexdigest : Digest::SHA256.hexdigest(""),
        "stderr_sha256" => File.file?(stderr_path) ? Digest::SHA256.file(stderr_path).hexdigest : Digest::SHA256.hexdigest(""),
        "stdout_bytes" => File.file?(stdout_path) ? File.size(stdout_path) : 0,
        "stderr_bytes" => File.file?(stderr_path) ? File.size(stderr_path) : 0
      }
    end

    class Runner
      attr_reader :roots, :workspace, :timeout, :expectations, :expectations_path, :selected_ids
      attr_reader :spec_model, :refinement, :verification_plan_registry, :quint

      def initialize(roots: NeutralRailsDemo.default_roots, workspace:, timeout: 60, real_rails: false,
                     expectations_path: EXPECTATIONS_PATH, selected_ids: [], spec_model: nil,
                     refinement: nil, verification_plan_registry: nil, quint: nil,
                     rule_provenance: nil, rule_id: nil, rule_changed_paths: [], rule_root: nil,
                     rule_reviewer_keys: {}, rule_trusted_reviewers: [],
                     rule_revoked_approval_ids: [], rule_now: nil, rule_expected_commit: nil)
        raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?
        raise InvalidInput, "workspace is required" if workspace.nil? || workspace.to_s.strip.empty?
        if rule_provenance || rule_id
          raise InvalidInput, "--rule-provenance is required with --rule-id" unless rule_provenance
          raise InvalidInput, "--rule-id is required with --rule-provenance" if rule_id.to_s.strip.empty?
        end
        @rule_provenance = rule_provenance
        @rule_id = rule_id
        @rule_changed_paths = Array(rule_changed_paths).map(&:to_s)
        @rule_root = rule_root
        @rule_reviewer_keys = rule_reviewer_keys || {}
        @rule_trusted_reviewers = Array(rule_trusted_reviewers)
        @rule_revoked_approval_ids = Array(rule_revoked_approval_ids)
        @rule_now = rule_now
        @rule_expected_commit = rule_expected_commit

        @real_rails = real_rails
        @timeout = timeout
        @workspace = File.expand_path(workspace.to_s)
        ancestor = @workspace
        until File.exist?(ancestor)
          parent = File.dirname(ancestor)
          raise InvalidInput, "workspace has no accessible parent" if parent == ancestor || File.symlink?(ancestor)

          ancestor = parent
        end
        physical_ancestor = File.realpath(ancestor)
        @expectations_path = File.expand_path(expectations_path.to_s)
        @expectations = NeutralRailsDemo.load_expectations(@expectations_path)
        @selected_ids = Array(selected_ids).map(&:to_s).reject(&:empty?)

        @roots = {}
        NeutralRailsDemo::TARGETS.each_key do |kind|
          supplied = roots[kind] || roots[kind.to_sym] || NeutralRailsDemo::TARGETS.fetch(kind).fetch("default_root")
          lexical = File.expand_path(supplied.to_s)
          raise InvalidInput, "target #{kind} checkout does not exist: #{lexical}" unless File.exist?(lexical)
          raise InvalidInput, "target #{kind} checkout must be a directory" unless File.directory?(lexical)
          raise PolicyViolation.new("target #{kind} root must not be a symlink", code: "symlink_root") if File.lstat(lexical).symlink?

          physical = File.realpath(lexical)
          if NeutralRailsDemo.inside_directory?(@workspace, lexical) ||
             NeutralRailsDemo.inside_directory?(physical_ancestor, physical)
            raise PolicyViolation.new(
              "workspace must be outside every scanned checkout so target code stays read-only",
              code: "workspace_inside_target"
            )
          end
          @roots[kind] = physical
        end
        @spec_model = spec_model && File.expand_path(spec_model.to_s)
        @refinement = refinement && File.expand_path(refinement.to_s)
        @verification_plan_registry = verification_plan_registry && File.expand_path(verification_plan_registry.to_s)
        @quint = quint && File.expand_path(quint.to_s)
      end

      def run(allow_execution: false)
        FileUtils.mkdir_p(@workspace)
        inventories = {}
        @roots.each do |kind, root|
          begin
            document = RailsFormal::ReadOnlyInventory.scan(
              root: root, repository: NeutralRailsDemo::TARGETS.fetch(kind).fetch("label"), timeout: @timeout
            )
            RailsFormal::Validation.read_only_inventory!(document)
            inventories[kind] = document
          rescue RailsFormal::ReadOnlyInventory::InvalidInput => error
            raise InvalidInput, error.message
          rescue RailsFormal::ReadOnlyInventory::PolicyViolation => error
            raise PolicyViolation.new("#{error.code}: #{error.message}", code: error.code)
          rescue Timeout::Error
            raise InvalidInput, "static inventory timed out"
          end
        end

        all_paths, = NeutralRailsDemo.select_paths(@expectations, @selected_ids)
        selected_by_target = all_paths.group_by(&:first).transform_values { |rows| rows.map(&:last) }
        minimum = @expectations.fetch("minimum_selected_paths", 6)
        if all_paths.length < minimum
          return write_report(
            blocked_report(inventories, "insufficient_selected_paths",
                           "at least #{minimum} paths must be selected; got #{all_paths.length}"),
            3
          )
        end
        unless allow_execution
          return write_report(
            blocked_report(inventories, "explicit_execution_allow_required",
                           "pass --allow-execution to permit isolated target code execution"),
            3
          )
        end

        run_id = "demo-#{Time.now.utc.strftime('%Y%m%d%H%M%S')}-#{$$}"
        target_reports = NeutralRailsDemo::TARGETS.keys.to_h do |kind|
          paths = selected_by_target.fetch(kind, [])
          [kind, run_target(kind, inventories.fetch(kind), paths, run_id)]
        end

        spec_map = run_spec_map(run_id)
        unknown_ids = spec_map.fetch("unknowns").map { |row| row.fetch("id") }
        target_reports.each_value do |target_report|
          target_report.fetch("paths").each do |path|
            path["spec_map_binding"] = {
              "spec_map_sha256" => spec_map["map_sha256"],
              "unverified_requirements" => spec_map["unverified_requirements"],
              "unresolved_unknown_ids" => unknown_ids,
              "proof_status" => "not_proved",
              "note" => "Observed path behavior is not a proof and does not remove unverified requirements or unknowns."
            }
          end
        end

        counterexamples = target_reports.values.flat_map { |target| target.fetch("paths").filter_map { |path| path["counterexample"] } }
        counterexample_artifact = write_workspace_json(run_id, "counterexamples.json", counterexamples)
        unknown_rows = target_reports.values.flat_map { |target| target.fetch("unknowns") } + spec_map.fetch("unknowns")

        failed_targets = target_reports.select { |_kind, report| target_failed?(report) }
        timeout_targets = target_reports.select { |_kind, report| report.dig("execution", "status") == "timeout" }
        mismatch_paths = target_reports.values.flat_map { |target| target.fetch("paths") }.reject { |path| path["matches_expected"] }
        status, exit_code, reason = if timeout_targets.any?
          ["timeout", 124, "target execution timed out; no partial result accepted"]
        elsif failed_targets.any?
          ["failed", 1, "target execution failed or modified the original checkout"]
        elsif mismatch_paths.any?
          ["counterexample_found", 1, "one or more independent expectations did not match observations"]
        elsif spec_map["status"] != "complete"
          ["error", 1, "specification map generation failed"]
        else
          ["passed", 0, nil]
        end

        report = {
          "schema_version" => 1,
          "kind" => NeutralRailsDemo::KIND,
          "issue" => "#198",
          "task" => "W-RF01.3",
          "feature" => "RF01.C2",
          "status" => status,
          "reason" => reason,
          "proof_status" => "not_proved",
          "proved_specifications" => [],
          "explicit_execution_allow" => true,
          "engine_version" => VERSION,
          "tool_versions" => {
            "ruby" => RUBY_DESCRIPTION,
            "engine" => VERSION,
            "driver" => VERSION
          },
          "timeout_seconds" => @timeout,
          "expectations" => {
            "path" => portable_engine_path(@expectations_path),
            "sha256" => NeutralRailsDemo.validate_expectations_digest(@expectations_path),
            "minimum_selected_paths" => minimum,
            "selected_path_ids" => all_paths.map { |_target, path| path.fetch("id") },
            "note" => "Expected values and source-span selectors are independent checked-in inputs, not generated from target runs."
          },
          "targets" => target_reports,
          "spec_map" => spec_map,
          "unknowns" => unknown_rows,
          "counterexamples" => counterexamples,
          "artifacts" => {
            "counterexamples" => counterexample_artifact
          },
          "assumptions" => [
            "The rails_example pure-Ruby test shim and process-local stores are the executable boundary for the checked-in example in this environment.",
            (@real_rails ? "The consumer uses Rails, a test actor header and a reset SQLite schema per path." :
              "The neutral consumer runs inside an isolated temporary copy with a per-path isolated file-backed transactional database."),
            "Network denial is enforced by Ruby socket monkeypatching plus environment deny defaults; it is not an OS firewall.",
            "Source spans bind the selected target files by path, line, symbol, and SHA-256 digest."
          ],
          "limitations" => [
            "This demonstration observes selected neutral paths; it does not prove arbitrary Rails applications or the whole consumer.",
            "Observations are compared to human-authored finite expectations, not a Lean theorem.",
            "Reference SpecificationMap rule links describe the reference leave model; they do not prove the neutral consumer.",
            "Unverified requirements, unparsed/dynamic inventory entries, out-of-scope files, and boundary unknowns are kept visible.",
            "Cross-process database isolation, Postgres behavior, callbacks beyond the selected paths, and OS-level network isolation remain outside this run."
          ],
          "provenance" => {
            "proved_specifications" => [],
            "rule" => "Executed expectations are observations, not proofs; unknown items are never hidden or promoted."
          }
        }
        if @rule_provenance
          NeutralRailsDemo.apply_rule_evidence(
            report, workspace: @workspace, provenance: @rule_provenance, rule_id: @rule_id,
            root: @rule_root || NeutralRailsDemo::ENGINE_ROOT,
            changed_paths: @rule_changed_paths, reviewer_keys: @rule_reviewer_keys,
            trusted_reviewers: @rule_trusted_reviewers,
            revoked_approval_ids: @rule_revoked_approval_ids,
            now: @rule_now || Time.now.utc, expected_commit: @rule_expected_commit
          )
          exit_code = 1 if exit_code == 0 && report["status"] == "failed"
        end
        RailsFormal::Validation.neutral_rails_demo!(report) if RailsFormal::Validation.respond_to?(:neutral_rails_demo!)
        report_artifact = write_workspace_json(run_id, "report.json", report)
        manifest = {
          "schema_version" => 1,
          "kind" => NeutralRailsDemo::MANIFEST_KIND,
          "issue" => "#198",
          "task" => "W-RF01.3",
          "feature" => "RF01.C2",
          "created_at" => Time.now.utc.iso8601,
          "expectations_sha256" => report.dig("expectations", "sha256"),
          "report" => report_artifact,
          "spec_map" => {
            "path" => spec_map["artifact"],
            "sha256" => spec_map["map_sha256"],
            "markdown" => spec_map.dig("markdown_artifact", "path"),
            "markdown_sha256" => spec_map.dig("markdown_artifact", "sha256")
          },
          "targets" => target_reports.to_h do |kind, target_report|
            [kind, {
              "status" => target_report.dig("execution", "status"),
              "observations" => target_report.dig("artifacts", "observations", "path"),
              "observations_sha256" => target_report.dig("artifacts", "observations", "sha256")
            }]
          end,
          "counterexamples" => counterexample_artifact,
          "unknown_count" => unknown_rows.length,
          "proof_status" => "not_proved"
        }
        write_workspace_json(run_id, "manifest.json", manifest)
        [report, exit_code]
      end

      private

      def blocked_report(inventories, reason, message)
        {
          "schema_version" => 1,
          "kind" => NeutralRailsDemo::KIND,
          "issue" => "#198",
          "task" => "W-RF01.3",
          "feature" => "RF01.C2",
          "status" => "blocked",
          "reason" => reason,
          "message" => message,
          "proof_status" => "not_proved",
          "proved_specifications" => [],
          "explicit_execution_allow" => false,
          "engine_version" => VERSION,
          "timeout_seconds" => @timeout,
          "expectations" => {
            "path" => portable_engine_path(@expectations_path),
            "sha256" => NeutralRailsDemo.validate_expectations_digest(@expectations_path),
            "selected_path_ids" => @selected_ids
          },
          "targets" => inventories.to_h do |kind, inventory|
            [kind, {
              "status" => "blocked",
              "repository" => repository_summary(inventory),
              "inventory" => inventory_summary(inventory),
              "unknowns" => NeutralRailsDemo.collect_inventory_unknowns(kind, inventory),
              "execution" => {
                "status" => "blocked",
                "reason" => reason,
                "explicit_execution_allow" => false,
                "target_ruby_executed" => false
              },
              "paths" => []
            }]
          end,
          "spec_map" => { "status" => "not_run", "proof_status" => "not_proved" },
          "unknowns" => inventories.flat_map do |kind, inventory|
            NeutralRailsDemo.collect_inventory_unknowns(kind, inventory)
          end,
          "counterexamples" => [],
          "limitations" => ["Target code was not executed because explicit consent or enough selected paths were not supplied."]
        }
      end

      def run_target(kind, inventory, expected_paths, run_id)
        root = @roots.fetch(kind)
        before_tree = NeutralRailsDemo.tree_state(root)
        target_run_root = File.join(@workspace, "runs", run_id, kind)
        isolated = File.join(target_run_root, "checkout")
        db_dir = File.join(target_run_root, "db")
        FileUtils.mkdir_p(isolated)
        FileUtils.mkdir_p(db_dir)
        NeutralRailsDemo.copy_checkout!(root, isolated)
        rack = @real_rails && kind == "neutral_consumer"
        database_path = rack ? File.join(isolated, "db/neutral_consumer_test.sqlite3") : File.join(db_dir, "neutral_demo.json")
        observations_path = File.join(target_run_root, "observations.json")
        stdout_path = File.join(target_run_root, "stdout.log")
        stderr_path = File.join(target_run_root, "stderr.log")
        env = NeutralRailsDemo.sanitized_environment(target_run_root, isolated, database_path)
        command = [RbConfig.ruby, NeutralRailsDemo::DRIVER_PATH, kind, observations_path]
        if rack
          if File.symlink?(File.dirname(database_path)) || File.symlink?(database_path) || File.exist?(database_path)
            raise InvalidInput, "real Rails requires a fresh isolated SQLite database"
          end
          env.delete("DATABASE_URL")
          env["BUNDLE_GEMFILE"] = File.join(isolated, "Gemfile")
          env["BUNDLE_FROZEN"] = "true"
          command << "--real-rails"
        end
        command_result = NeutralRailsDemo.run_command(
          command, env: env, chdir: isolated,
          stdout_path: stdout_path, stderr_path: stderr_path, timeout: @timeout
        )
        after_tree = NeutralRailsDemo.tree_state(root)
        mutated = before_tree != after_tree

        observations = nil
        observation_error = nil
        if command_result["exit_status"] == 0 && File.file?(observations_path)
          begin
            observations = JSON.parse(File.binread(observations_path))
            observation_error = "invalid observation kind" unless observations["kind"] == OBSERVATIONS_KIND
            observation_error = "invalid observation schema_version" unless observations["schema_version"] == 1
          rescue JSON::ParserError => error
            observation_error = "observations JSON invalid: #{error.message}"
          end
        elsif command_result["timed_out"]
          observation_error = "execution timed out"
        elsif command_result["spawn_error"]
          observation_error = "execution could not start: #{command_result['spawn_error']}"
        else
          observation_error = "driver exited with status #{command_result['exit_status']}"
        end

        observations_by_id = {}
        if observations.is_a?(Hash) && Array(observations["paths"]).is_a?(Array)
          observations_by_id = Array(observations["paths"]).to_h do |row|
            [row.fetch("path_id"), row]
          end
        end

        execution_status = if command_result["timed_out"]
          "timeout"
        elsif command_result["spawn_error"] || command_result["exit_status"] != 0 || observation_error || mutated
          "failed"
        else
          "passed"
        end

        paths = expected_paths.map do |expected_path|
          spans = NeutralRailsDemo.resolve_source_spans(root, expected_path.fetch("source_spans"))
          observed = observations_by_id[expected_path.fetch("id")]
          observed ||= {
            "path_id" => expected_path.fetch("id"), "executed" => false, "http_status" => nil,
            "body" => {}, "exception_class" => nil, "rescued_exception_class" => nil,
            "network_attempted" => false, "db_delta" => {}, "effects" => [], "state" => {},
            "state_counts" => {}
          }
          mismatches = if execution_status == "passed"
            NeutralRailsDemo.compare_expected(expected_path.fetch("expected"), observed, spans)
          else
            [{ "field" => "execution", "expected" => "passed", "observed" => execution_status }]
          end
          counterexample = if mismatches.empty?
            nil
          else
            artifact = counterexample_for(kind, expected_path, observed, mismatches, spans)
            {
              "schema_version" => 1,
              "id" => artifact.fetch("id"),
              "kind" => artifact.fetch("kind"),
              "classification" => artifact.fetch("classification"),
              "target" => kind,
              "path_id" => expected_path.fetch("id"),
              "category" => expected_path.fetch("category"),
              "expected" => expected_path.fetch("expected"),
              "observed" => observed,
              "mismatches" => mismatches,
              "source_spans" => spans,
              "replay" => artifact.fetch("replay"),
              "spec_map_proof_status" => "not_proved"
            }
          end
          {
            "id" => expected_path.fetch("id"),
            "category" => expected_path.fetch("category"),
            "description" => expected_path.fetch("description"),
            "expected" => expected_path.fetch("expected"),
            "observed" => observed,
            "matches_expected" => mismatches.empty?,
            "mismatches" => mismatches,
            "source_spans" => spans,
            "counterexample" => counterexample,
            "execution_status" => execution_status
          }
        end

        observations_artifact = copy_artifact(observations_path, File.join(@workspace, "artifacts", "#{kind}-observations.json"))
        {
          "target" => kind,
          "label" => NeutralRailsDemo::TARGETS.fetch(kind).fetch("label"),
          "status" => execution_status,
          "repository" => repository_summary(inventory),
          "inventory" => inventory_summary(inventory),
          "unknowns" => NeutralRailsDemo.collect_inventory_unknowns(kind, inventory),
          "execution" => {
            "status" => execution_status,
            "reason" => if mutated
              "original_checkout_modified"
            elsif command_result["timed_out"]
              "execution_timeout"
            elsif observation_error
              observation_error
            end,
            "exit_status" => command_result["exit_status"],
            "timed_out" => command_result["timed_out"],
            "timeout_seconds" => @timeout,
            "explicit_execution_allow" => true,
            "isolation" => {
              "mode" => "temporary_checkout_copy",
              "isolated_copy" => true,
              "target_checkout_read_only" => true,
              "original_checkout_modified" => mutated,
              "original_tree_sha256_before" => before_tree["tree_sha256"],
              "original_tree_sha256_after" => after_tree["tree_sha256"],
              "database" => rack ? "isolated_sqlite" : kind == "neutral_consumer" ? "isolated_json_file_transactional_store" : "reset_process_local_fixture_store",
              "database_path" => relative_to_workspace(database_path),
              "network" => "denied_by_default",
              "network_denial_mechanism" => "ruby socket monkeypatch plus DISABLE_NETWORK=1 and loopback proxy (no OS firewall)",
              "network_probe" => observations.is_a?(Hash) ? observations.dig("runtime", "network_probe") : nil,
              "inherited_secret_environment" => false,
              "run_logs" => "workspace-local private run directory"
            },
            "runtime" => observations.is_a?(Hash) ? observations["runtime"] : nil,
            "logs" => {
              "stdout" => relative_to_workspace(stdout_path),
              "stderr" => relative_to_workspace(stderr_path)
            },
            "stdout_sha256" => command_result["stdout_sha256"],
            "stderr_sha256" => command_result["stderr_sha256"],
            "stdout_bytes" => command_result["stdout_bytes"],
            "stderr_bytes" => command_result["stderr_bytes"]
          },
          "artifacts" => {
            "observations" => observations_artifact
          },
          "path_count" => paths.length,
          "matched_path_count" => paths.count { |path| path["matches_expected"] },
          "categories" => paths.group_by { |path| path["category"] }.transform_values(&:length),
          "paths" => paths
        }
      end

      def counterexample_for(kind, expected_path, observed, mismatches, spans)
        id = Digest::SHA256.hexdigest(
          JSON.generate([kind, expected_path.fetch("id"), mismatches, expected_path.fetch("expected")])
        )[0, 24]
        {
          "schema_version" => 1,
          "id" => id,
          "kind" => "rails_formal_neutral_demo_counterexample",
          "classification" => "expectation_mismatch",
          "target" => kind,
          "path_id" => expected_path.fetch("id"),
          "category" => expected_path.fetch("category"),
          "expected" => expected_path.fetch("expected"),
          "observed" => observed,
          "mismatches" => mismatches,
          "source_spans" => spans,
          "replay" => {
            "status" => "reproducible",
            "mode" => "isolated_copy",
            "path_id" => expected_path.fetch("id")
          },
          "spec_map_proof_status" => "not_proved"
        }
      end

      def target_failed?(target_report)
        target_report.dig("execution", "status") == "failed" ||
          target_report.fetch("paths").any? { |path| path["execution_status"] == "failed" }
      end

      def run_spec_map(run_id)
        output_path = File.join(@workspace, "spec_map.json")
        markdown_path = File.join(@workspace, "spec_map.md")
        stdout_path = File.join(@workspace, "runs", run_id, "spec_map.log")
        stderr_path = File.join(@workspace, "runs", run_id, "spec_map.err.log")
        FileUtils.mkdir_p(File.dirname(stdout_path))
        command = [RbConfig.ruby, NeutralRailsDemo::SPEC_VIEWS_TOOL, "map",
                   "--output", output_path, "--markdown", markdown_path]
        command << "--model" << @spec_model if @spec_model
        command << "--refinement" << @refinement if @refinement
        command << "--plan" << @verification_plan_registry if @verification_plan_registry
        command << "--quint" << @quint if @quint
        result = NeutralRailsDemo.run_command(
          command, env: {}, chdir: NeutralRailsDemo::ENGINE_ROOT,
          stdout_path: stdout_path, stderr_path: stderr_path, timeout: @timeout
        )
        map = nil
        error = nil
        if result["exit_status"] == 0 && File.file?(output_path)
          begin
            map = JSON.parse(File.binread(output_path))
          rescue JSON::ParserError => parse_error
            error = "spec_map JSON invalid: #{parse_error.message}"
          end
        elsif result["timed_out"]
          error = "spec_map timed out"
        else
          error = "spec_map command failed with status #{result['exit_status']}"
        end
        status = error.nil? && map.is_a?(Hash) ? "complete" : "failed"
        unverified = map.is_a?(Hash) ? Array(map.dig("verification", "unverified_requirements")) : []
        map_unknowns = [
          {
            "id" => "boundary:reference_spec_map_only",
            "kind" => "spec_map_boundary",
            "status" => "unverified",
            "reason" => "The reference SpecificationMap describes the checked-in leave model and does not prove the neutral consumer."
          }
        ] + unverified.map do |requirement|
          {
            "id" => "spec_map:unverified:#{requirement}",
            "kind" => "unverified_requirement",
            "status" => "unverified",
            "requirement" => requirement
          }
        end
        {
          "status" => status,
          "error" => error,
          "command" => "ruby tools/spec_views.rb map",
          "proof_status" => "not_proved",
          "artifact" => status == "complete" ? "spec_map.json" : nil,
          "map_sha256" => status == "complete" ? Digest::SHA256.file(output_path).hexdigest : nil,
          "markdown_artifact" => status == "complete" ? {
            "path" => "spec_map.md",
            "sha256" => Digest::SHA256.file(markdown_path).hexdigest
          } : nil,
          "map" => map,
          "unverified_requirements" => unverified,
          "unverified_count" => unverified.length,
          "unknowns" => map_unknowns,
          "logs" => {
            "stdout" => relative_to_workspace(stdout_path),
            "stderr" => relative_to_workspace(stderr_path)
          },
          "stdout_sha256" => result["stdout_sha256"],
          "stderr_sha256" => result["stderr_sha256"],
          "timed_out" => result["timed_out"],
          "exit_status" => result["exit_status"],
          "note" => "Existing tools/spec_views.rb map is reused without hiding unverified requirements or inventory unknowns."
        }
      end

      def repository_summary(inventory)
        repository = inventory.fetch("repository")
        {
          "name" => repository["name"],
          "git_repository" => repository["git_repository"],
          "commit" => repository["commit"],
          "commit_status" => repository["commit_status"],
          "dirty" => repository["dirty"],
          "dirty_state" => repository["dirty_state"],
          "dirty_entry_count" => repository["dirty_entry_count"],
          "dirty_entries" => repository["dirty_entries"]
        }
      end

      def inventory_summary(inventory)
        {
          "status" => inventory["status"],
          "mode" => inventory["mode"],
          "denominators" => inventory["denominators"],
          "safety" => inventory["safety"]
        }
      end

      def copy_artifact(source_path, destination_path)
        FileUtils.mkdir_p(File.dirname(destination_path))
        if File.file?(source_path)
          FileUtils.cp(source_path, destination_path)
          {
            "path" => relative_to_workspace(destination_path),
            "sha256" => Digest::SHA256.file(destination_path).hexdigest
          }
        else
          nil
        end
      end

      def write_workspace_json(_run_id, name, document)
        path = File.join(@workspace, name)
        RailsFormal::Governance.write_json(path, document)
        {
          "path" => relative_to_workspace(path),
          "sha256" => Digest::SHA256.file(path).hexdigest
        }
      end

      def write_report(report, exit_code)
        write_workspace_json("blocked", "report.json", report)
        [report, exit_code]
      end

      def relative_to_workspace(path)
        absolute = NeutralRailsDemo.normalize_path(File.expand_path(path))
        base = NeutralRailsDemo.normalize_path(@workspace)
        if Gem.win_platform?
          return absolute.delete_prefix("#{base}/") if absolute.downcase.start_with?("#{base.downcase}/")
        elsif absolute.start_with?("#{base}/")
          return absolute.delete_prefix("#{base}/")
        end
        File.basename(absolute)
      end

      def portable_engine_path(path)
        absolute = File.expand_path(path)
        root = File.expand_path(NeutralRailsDemo::ENGINE_ROOT)
        if NeutralRailsDemo.inside_directory?(absolute, root)
          NeutralRailsDemo.normalize_path(absolute).delete_prefix("#{NeutralRailsDemo.normalize_path(root)}/")
        else
          File.basename(absolute)
        end
      end
    end

    module_function

    # Issue #41 RF41.W3 / #198 connection: attach a versioned single-rule
    # evidence and change-impact query plus Markdown display to a neutral demo
    # report. Non-valid query status is never reported as passed.
    def apply_rule_evidence(report, workspace:, provenance:, rule_id:, root:, changed_paths: [],
                            reviewer_keys: {}, trusted_reviewers: [], revoked_approval_ids: [],
                            now: Time.now.utc, expected_commit: nil)
      result = RailsFormal::EvidenceGraphQuery.from_provenance(
        root: root, provenance: provenance, rule_id: rule_id, changed_paths: changed_paths,
        reviewer_keys: reviewer_keys, trusted_reviewers: trusted_reviewers,
        revoked_approval_ids: revoked_approval_ids, now: now, expected_commit: expected_commit
      )
      FileUtils.mkdir_p(workspace)
      json_path = File.join(workspace, "rule_evidence_query.json")
      markdown_path = File.join(workspace, "rule_evidence_query.md")
      File.write(json_path, JSON.pretty_generate(result) + "\n")
      File.write(markdown_path, RailsFormal::EvidenceGraphQuery.render_markdown(result) + "\n")
      report["rule_evidence"] = {
        "status" => result["status"],
        "query" => result,
        "artifacts" => {
          "query_json" => {
            "path" => "rule_evidence_query.json",
            "sha256" => Digest::SHA256.file(json_path).hexdigest
          },
          "markdown" => {
            "path" => "rule_evidence_query.md",
            "sha256" => Digest::SHA256.file(markdown_path).hexdigest
          }
        },
        "issue_links" => %w[#198 #41 #43],
        "note" => "Single-rule rationale and change-impact query attached to #198; status is not promoted to whole-system proof."
      }
      if result["status"] != "valid"
        if report["status"] == "passed"
          report["status"] = "failed"
          report["reason"] = "rule evidence query status is #{result['status']}; neutral demo is not passed"
        end
        report["rule_evidence"]["affects_report_status"] = true
      else
        report["rule_evidence"]["affects_report_status"] = false
      end
      report
    end

    def render_text(report)
      lines = []
      lines << "status: #{report['status']}"
      lines << "reason: #{report['reason']}" if report["reason"]
      lines << "proof_status: #{report.fetch('proof_status')}"
      lines << "task: #{report.fetch('task')} feature: #{report.fetch('feature')} issue: #{report.fetch('issue')}"
      if report["targets"].is_a?(Hash)
        report.fetch("targets").each do |kind, target|
          execution = target.fetch("execution")
          lines << "target: #{kind} execution=#{execution['status']} paths=#{target.fetch('path_count', 0)} matched=#{target.fetch('matched_path_count', 0)}"
          if execution["isolation"]
            isolation = execution["isolation"]
            lines << "  isolation: copy=#{isolation['isolated_copy']} original_modified=#{isolation['original_checkout_modified']} database=#{isolation['database']} network=#{isolation['network']} explicit_allow=#{execution['explicit_execution_allow']}"
          end
          Array(target["unknowns"]).each do |unknown|
            lines << "  unknown: #{unknown['id']} status=#{unknown['status']}"
          end
          Array(target["paths"]).each do |path|
            lines << "  path: #{path.fetch('id')} category=#{path.fetch('category')} expected=#{path.fetch('expected')} observed=#{observation_summary(path.fetch('observed'))} matched=#{path.fetch('matches_expected')}"
            Array(path["source_spans"]).each do |span|
              lines << "    source_span: role=#{span['role']} symbol=#{span['symbol']} path=#{span['path']} lines=#{span['start_line']}-#{span['end_line']} status=#{span['status']}"
            end
            if path["counterexample"]
              lines << "    counterexample: #{path.dig('counterexample', 'id')} mismatches=#{path.dig('counterexample', 'mismatches').length}"
            end
          end
        end
      end
      if report.dig("spec_map", "map").is_a?(Hash)
        spec_map = report.fetch("spec_map")
        lines << "spec_map: status=#{spec_map['status']} sha256=#{spec_map['map_sha256']} unverified_requirements=#{spec_map.fetch('unverified_requirements').length} unknowns=#{spec_map.fetch('unknowns').length}"
        Array(spec_map["unverified_requirements"]).each do |requirement|
          lines << "  unverified_requirement: #{requirement}"
        end
      else
        lines << "spec_map: status=#{report.dig('spec_map', 'status')}"
      end
      lines << "counterexamples: #{Array(report['counterexamples']).length}"
      lines << "unknowns: #{Array(report['unknowns']).length}"
      if (rule_evidence = report["rule_evidence"]).is_a?(Hash)
        query = rule_evidence.fetch("query", {})
        impact = query.fetch("change_impact", {})
        lines << "rule_evidence: status=#{rule_evidence['status']} rule=#{query.dig('rule', 'id')} affected_nodes=#{Array(impact['affected_nodes']).length} unproven_links=#{query.dig('summary', 'unproven_link_count')}"
        lines << "  rule_evidence_display: #{rule_evidence.dig('artifacts', 'markdown', 'path')} sha256=#{rule_evidence.dig('artifacts', 'markdown', 'sha256')}"
        lines << "  rule_evidence_issues: #{Array(rule_evidence['issue_links']).join(' ')}"
      end
      lines.join("\n")
    end

    def observation_summary(observed)
      {
        "http_status" => observed["http_status"],
        "body" => observed["body"],
        "exception_class" => observed["exception_class"],
        "rescued_exception_class" => observed["rescued_exception_class"],
        "network_attempted" => observed["network_attempted"],
        "db_delta" => observed["db_delta"],
        "effects" => observed["effects"]
      }
    end
  end
end
