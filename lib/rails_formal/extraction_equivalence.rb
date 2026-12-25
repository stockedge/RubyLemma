# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "time"
require "timeout"
require "tmpdir"

require_relative "extraction_candidates"
require_relative "governance"
require_relative "validation"
require_relative "../../tools/rails_ruby_bin"

module RailsFormal
  # W-RF03.3 / Issue #200: proof and isolated execution for W-RF03.2
  # extraction candidates.
  #
  # For each safe candidate this module binds:
  # - Lean refinement/equivalence theorems and finite-domain counts,
  # - an independent hand-authored Ruby oracle and CRuby exhaustive/PBT
  #   execution of the real source spans and extracted functions,
  # - a Quint trace and replay against CRuby (including a negative mutation),
  # - an isolated real CRuby/Rails before/after replay in temporary copies
  #   with an isolated SQLite database and deterministic external-effect trace,
  # - explicitly rejected intended specification changes (never claimed equal).
  #
  # It never edits the scanned checkout, never calls an LLM/network, and never
  # marks missing contracts/assumptions/types as proved: such candidates become
  # `proposal_only` with a fail-closed reason.
  module ExtractionEquivalence
    VERSION = "1.0.0"
    SCHEMA_VERSION = 1
    KIND = "rails_formal_extraction_equivalence"
    PLAN_KIND = "rails_formal_extraction_equivalence_plan"
    PLAN_VERSION = "1.0.0"
    ENGINE_ROOT = File.expand_path("../..", __dir__)
    RUNTIME_RUNNER = File.join(ENGINE_ROOT, "tools", "extraction_equivalence_runtime_runner.rb")
    RAILS_RUNNER = File.join(ENGINE_ROOT, "tools", "extraction_equivalence_rails_runner.rb")
    LEAN_ORACLE_SCRIPT_RELATIVE = "test/extraction_equivalence_oracle.lean"
    LEAN_MODULE_RELATIVE = "Rails/ExtractionEquivalence.lean"
    DEFAULT_EXTENDED_SAMPLES = 128

    class InvalidInput < ArgumentError; end
    class InvalidPlan < ArgumentError; end
    class RunnerError < StandardError; end

    module_function

    def sha256_text(path)
      Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
    end

    def sha256_file(path)
      Digest::SHA256.file(path).hexdigest
    end

    def relative_or_basename(path, root)
      expanded = File.expand_path(path)
      prefix = File.expand_path(root).end_with?(File::SEPARATOR) ? File.expand_path(root) : "#{File.expand_path(root)}#{File::SEPARATOR}"
      if expanded.start_with?(prefix)
        expanded.delete_prefix(prefix).tr("\\", "/")
      else
        File.basename(expanded)
      end
    end

    def inside_directory?(candidate, base)
      c = File.expand_path(candidate).tr("\\", "/").sub(%r{/\z}, "")
      b = File.expand_path(base).tr("\\", "/").sub(%r{/\z}, "")
      if Gem.win_platform?
        c = c.downcase
        b = b.downcase
      end
      c == b || c.start_with?("#{b}/")
    end

    def sanitize_argument(value)
      text = value.to_s
      [ENGINE_ROOT, Dir.pwd, Dir.tmpdir].uniq.each do |root|
        next if root.to_s.empty?

        text = text.gsub(root, "<repo>")
        text = text.gsub(root.tr("\\", "/"), "<repo>")
      end
      text = text.gsub(ENV["TEMP"].to_s, "<temp>") unless ENV["TEMP"].to_s.empty?
      text = text.gsub(ENV["TMP"].to_s, "<temp>") unless ENV["TMP"].to_s.empty?
      text.gsub(%r{[A-Za-z]:[\\/][^\s"']+}, "<abs-path>")
    end

    def sanitize_argv(argv)
      Array(argv).map { |arg| sanitize_argument(arg) }
    end

    def redact_workspace_paths(value, workspace)
      root = File.expand_path(workspace.to_s)
      real_root = File.realpath(root) if File.exist?(root)
      roots = [root, real_root].compact.uniq
      case value
      when Hash
        value.transform_values { |nested| redact_workspace_paths(nested, workspace) }
      when Array
        value.map { |nested| redact_workspace_paths(nested, workspace) }
      when String
        roots.reduce(value) { |text, path| text.gsub(path, "<temp>") }
      else
        value
      end
    end

    def capture_command(argv, chdir:, env: {}, timeout: 120)
      started = Time.now.utc
      clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      begin
        stdout, stderr, status = Timeout.timeout(timeout) do
          Open3.capture3(env, *argv, chdir: chdir)
        end
        {
          "command" => sanitize_argv(argv),
          "exit_status" => status.exitstatus,
          "timed_out" => false,
          "started_at" => started.iso8601,
          "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - clock).round(3),
          "stdout" => stdout.dup.force_encoding(Encoding::UTF_8).scrub,
          "stderr" => stderr.dup.force_encoding(Encoding::UTF_8).scrub
        }
      rescue Timeout::Error
        {
          "command" => sanitize_argv(argv),
          "exit_status" => 124,
          "timed_out" => true,
          "started_at" => started.iso8601,
          "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - clock).round(3),
          "stdout" => "",
          "stderr" => "timeout after #{timeout}s"
        }
      rescue Errno::ENOENT => error
        {
          "command" => sanitize_argv(argv),
          "exit_status" => 127,
          "timed_out" => false,
          "missing_executable" => true,
          "started_at" => started.iso8601,
          "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - clock).round(3),
          "stdout" => "",
          "stderr" => "#{error.class}: #{error.message}"
        }
      end
    end

    def command_record(entry)
      {
        "id" => entry.fetch("id"),
        "command" => entry.fetch("command"),
        "exit_status" => entry.fetch("exit_status"),
        "timed_out" => entry.fetch("timed_out"),
        "missing_executable" => entry.fetch("missing_executable", false),
        "started_at" => entry.fetch("started_at"),
        "duration_seconds" => entry.fetch("duration_seconds"),
        "stdout_sha256" => Digest::SHA256.hexdigest(entry.fetch("stdout")),
        "stderr_sha256" => Digest::SHA256.hexdigest(entry.fetch("stderr"))
      }
    end

    def git_head(root)
      out, _err, status = Open3.capture3("git", "-C", root, "rev-parse", "HEAD")
      status.success? ? out.strip : nil
    rescue Errno::ENOENT
      nil
    end

    def git_dirty(root)
      out, _err, status = Open3.capture3("git", "-C", root, "status", "--porcelain", "--untracked-files=no")
      status.success? ? !out.strip.empty? : nil
    rescue Errno::ENOENT
      nil
    end

    def tree_sha256(root)
      files = Dir.glob(File.join(root, "**", "*"), File::FNM_DOTMATCH).select { |path| File.file?(path) }
      digest = Digest::SHA256.new
      files.sort.each do |path|
        relative = path.delete_prefix("#{root}#{File::SEPARATOR}").tr("\\", "/")
        digest.update("#{relative}\0#{sha256_text(path)}\n")
      end
      digest.hexdigest
    end

    # ------------------------------------------------------------------
    # Plan / contract validation
    # ------------------------------------------------------------------
    def load_plan(root, plan_path)
      path = plan_path ? File.expand_path(plan_path) : File.join(root, "formal/equivalence_plan.json")
      return [nil, nil, "equivalence_plan_missing"] unless File.file?(path)

      document = JSON.parse(File.binread(path))
      validate_plan!(document)
      [document, path, nil]
    rescue JSON::ParserError => error
      [nil, nil, "equivalence_plan_invalid_json: #{error.message}"]
    rescue InvalidPlan => error
      [nil, nil, "equivalence_plan_invalid: #{error.message}"]
    end

    def validate_plan!(document)
      raise InvalidPlan, "plan must be an object" unless document.is_a?(Hash)
      raise InvalidPlan, "unsupported plan schema_version" unless document["schema_version"] == 1
      raise InvalidPlan, "plan kind is invalid" unless document["kind"] == PLAN_KIND
      raise InvalidPlan, "plan_version must be nonempty" unless document["plan_version"].is_a?(String) && !document["plan_version"].strip.empty?
      %w[independent_contract independent_oracle lean quint rails candidates negative_mutations outside_domain_cases rails_scenarios rails_negative_scenarios].each do |key|
        raise InvalidPlan, "plan missing #{key}" unless document.key?(key)
      end
      candidates = document["candidates"]
      raise InvalidPlan, "plan candidates must be nonempty array" unless candidates.is_a?(Array) && !candidates.empty?
      names = []
      candidates.each do |entry|
        raise InvalidPlan, "plan candidate must be object" unless entry.is_a?(Hash)
        %w[function_name rule_id source_expression oracle_function proof_scope theorems unproved_boundaries].each do |key|
          raise InvalidPlan, "plan candidate missing #{key}" unless entry.key?(key)
        end
        name = entry.fetch("function_name")
        raise InvalidPlan, "duplicate plan candidate #{name}" if names.include?(name)
        names << name
        theorems = entry.fetch("theorems")
        raise InvalidPlan, "plan candidate #{name} theorems must be nonempty array" unless theorems.is_a?(Array) && !theorems.empty?
        theorems.each do |theorem|
          raise InvalidPlan, "plan theorem must be object" unless theorem.is_a?(Hash)
          %w[name kind type].each { |key| raise InvalidPlan, "plan theorem missing #{key}" unless theorem.key?(key) }
          raise InvalidPlan, "plan theorem name invalid" unless theorem["name"].is_a?(String) && theorem["name"].match?(/\A[A-Za-z_][A-Za-z0-9_']*\z/)
          raise InvalidPlan, "plan theorem type must be nonempty" unless theorem["type"].is_a?(String) && !theorem["type"].strip.empty?
        end
      end
      lean = document.fetch("lean")
      raise InvalidPlan, "plan lean module missing" unless lean.is_a?(Hash) && lean["module"].is_a?(String) && !lean["module"].empty?
      raise InvalidPlan, "plan lean oracle_script missing" unless lean["oracle_script"].is_a?(String) && !lean["oracle_script"].empty?
      raise InvalidPlan, "plan lean allowed_axioms invalid" unless lean["allowed_axioms"].is_a?(Array) && !lean["allowed_axioms"].empty?
      quint = document.fetch("quint")
      raise InvalidPlan, "plan quint invalid" unless quint.is_a?(Hash) && quint["model_path"].is_a?(String) && quint["seed"].is_a?(String)
      rails = document.fetch("rails")
      raise InvalidPlan, "plan rails invalid" unless rails.is_a?(Hash) && rails["scaffold_dir"].is_a?(String) && rails["gemfile"].is_a?(String)
      raise InvalidPlan, "plan rails_scenarios must be nonempty" unless document["rails_scenarios"].is_a?(Array) && !document["rails_scenarios"].empty?
      ids = document["rails_scenarios"].map { |row| row.is_a?(Hash) ? row["id"] : nil }
      raise InvalidPlan, "plan rails scenario ids must be unique nonempty strings" unless ids.all? { |id| id.is_a?(String) && !id.empty? } && ids.uniq == ids
      document
    end

    def contract_candidate_for(contract, plan_entry)
      contract.fetch("candidates").find do |entry|
        entry["rule_id"] == plan_entry["rule_id"] &&
          begin
            ExtractionCandidates.compile_expression(entry.fetch("source_expression")).canonical ==
              ExtractionCandidates.compile_expression(plan_entry.fetch("source_expression")).canonical
          rescue ExtractionCandidates::CompileError
            false
          end
      end
    end

    def candidate_binding_errors(candidate, plan_entry, contract_entry)
      errors = []
      errors << "candidate status is #{candidate['status']}" unless candidate["status"] == "safe_candidate_requires_review"
      errors << "candidate contract status is #{candidate.dig('contract', 'status')}" unless candidate.dig("contract", "status") == "complete"
      errors << "candidate independent oracle is #{candidate.dig('contract', 'oracle', 'status')}" unless candidate.dig("contract", "oracle", "status") == "matched"
      errors << "plan binding missing for #{candidate['name']}" unless plan_entry
      return errors unless plan_entry && contract_entry

      errors << "plan rule_id differs" unless plan_entry["rule_id"] == candidate["rule_id"]
      errors << "plan source_expression differs" unless plan_entry["source_expression"].gsub(/\s+/, " ").strip == candidate["proposed_function"]["source_expression"].gsub(/\s+/, " ").strip
      errors << "contract candidate missing" unless contract_entry
      proposed = candidate["proposed_function"]
      errors << "proposed function is not pure" unless proposed["pure"] == true
      errors << "proposed function is not typed" unless proposed["typed"] == true
      errors << "hidden effects present" unless Array(proposed["hidden_effects"]).empty?
      params = proposed["parameters"]
      errors << "parameters missing" unless params.is_a?(Array) && !params.empty?
      params.each do |param|
        %w[name type domain].each { |key| errors << "parameter #{param['name']} missing #{key}" if param[key].nil? || (param[key].is_a?(String) && param[key].empty?) }
        errors << "parameter #{param['name']} domain empty" unless param["domain"].is_a?(Array) && !param["domain"].empty?
      end
      before = candidate.dig("contract", "before")
      assumptions = before.is_a?(Hash) ? before["assumptions"] : nil
      errors << "independent assumptions missing" unless assumptions.is_a?(Array) && !assumptions.empty?
      errors << "types missing" unless before.is_a?(Hash) && before["types"].is_a?(Hash) && before.dig("types", "parameters").is_a?(Hash) && before.dig("types", "return")
      errors << "intended specification change must not be claimed equivalent" unless candidate.dig("contract", "intended_specification_change") == false
      checks = candidate.dig("contract", "checks") || {}
      ExtractionCandidates::REQUIRED_CHECKS.each do |name|
        status = checks.dig(name, "status")
        errors << "contract check #{name} is #{status}" unless %w[passed passed_with_explicit_parameterization].include?(status)
      end
      errors << "contract boundary expectations count mismatch" unless checks.dig("boundary_expectations", "status") == "passed"
      errors
    end

    def plan_theorem_check_source(plan)
      lines = ["import #{plan.dig('lean', 'module')}", "open #{plan.dig('lean', 'module')}"]
      plan.fetch("candidates").each do |entry|
        entry.fetch("theorems").each do |theorem|
          lines << "#check (#{theorem.fetch('name')} : #{theorem.fetch('type')})"
          lines << "#print axioms #{theorem.fetch('name')}"
        end
      end
      lines.join("\n") + "\n"
    end

    def parse_axioms(output)
      result = {}
      current_name = nil
      current_text = nil
      output.each_line do |line|
        if line =~ /^'([^']+)' (does not depend on any axioms|depends on axioms: \[)(.*)$/
          full_name = Regexp.last_match(1)
          name = full_name.split(".").last
          tail = Regexp.last_match(3).to_s
          if line.include?("does not depend on any axioms")
            result[name] = []
            current_name = nil
            current_text = nil
          else
            current_name = name
            current_text = tail
            if current_text.include?("]")
              list = current_text.split("]").first
              result[current_name] = list.split(",").map(&:strip).reject(&:empty?)
              current_name = nil
              current_text = nil
            end
          end
        elsif current_name
          current_text = "#{current_text} #{line.strip}"
          if current_text.include?("]")
            list = current_text.split("]").first
            result[current_name] = list.split(",").map(&:strip).reject(&:empty?)
            current_name = nil
            current_text = nil
          end
        end
      end
      result
    end

    # ------------------------------------------------------------------
    # Refactoring and expression helpers
    # ------------------------------------------------------------------
    def expression_shape(source_expression)
      parsed = Prism.parse("(#{source_expression})")
      raise InvalidInput, "cannot parse source expression #{source_expression.inspect}" unless parsed.success?

      receivers = {}
      direct = []
      variable_name = lambda do |node|
        return node.name.to_s if node.is_a?(Prism::LocalVariableReadNode)
        if node.is_a?(Prism::CallNode) && node.receiver.nil? &&
           (node.arguments.nil? || node.arguments.arguments.empty?) && node.block.nil? &&
           node.name.to_s.match?(/\A[a-z_][A-Za-z0-9_]*\z/)
          return node.name.to_s
        end
        nil
      end
      walk = lambda do |node, as_receiver|
        return unless node

        if (variable = variable_name.call(node))
          direct << variable unless as_receiver
          return
        end
        case node
        when Prism::CallNode
          receiver = node.receiver
          args = node.arguments ? node.arguments.arguments : []
          receiver_variable = receiver ? variable_name.call(receiver) : nil
          if receiver_variable && args.empty? && node.block.nil? && node.name.to_s != "!" &&
             node.name.to_s.match?(/\A[a-z_][A-Za-z0-9_]*[?!]?\z/)
            receivers[receiver_variable] ||= []
            receivers[receiver_variable] |= [node.name.to_s]
            walk.call(receiver, true)
            return
          end
          walk.call(receiver, as_receiver) if receiver
          args.each { |arg| walk.call(arg, false) }
        else
          node.compact_child_nodes.each { |child| walk.call(child, as_receiver) }
        end
      end
      walk.call(parsed.value, false)
      { receivers: receivers.transform_values(&:uniq), direct: direct.uniq }
    end

    def refactored_call_expression(candidate)
      shape = expression_shape(candidate.dig("proposed_function", "source_expression"))
      args = candidate.dig("proposed_function", "parameters").map do |param|
        name = param.fetch("name")
        receiver = shape[:receivers].find { |recv, fields| fields.any? { |field| "#{recv}_#{field}" == name } }
        if receiver
          recv, fields = receiver
          field = fields.find { |candidate_field| "#{recv}_#{candidate_field}" == name }
          "#{recv}.#{field}"
        else
          name
        end
      end
      "::ExtractionDomainRules.#{candidate.dig('proposed_function', 'name')}(#{args.join(', ')})"
    end

    def render_domain_module(candidates)
      lines = ["# frozen_string_literal: true", "", "# Generated by W-RF03.3 for an isolated refactoring copy.", "module ExtractionDomainRules", "  module_function"]
      candidates.each do |candidate|
        proposed = candidate.fetch("proposed_function")
        params = proposed.fetch("parameters").map { |param| param.fetch("name") }
        lines << ""
        lines << "  # #{candidate['rule_id']} / #{candidate['id']} / #{proposed['source_expression']}"
        lines << "  def #{proposed['name']}(#{params.join(', ')})"
        lines << "    #{proposed['body_expression']}"
        lines << "  end"
      end
      lines << "end"
      lines.join("\n") + "\n"
    end

    def slice_offsets(source, loc)
      lines = source.lines
      start_offset = lines[0...(loc.fetch("line") - 1)].sum(&:length) + loc.fetch("column")
      end_offset = lines[0...(loc.fetch("end_line") - 1)].sum(&:length) + loc.fetch("end_column")
      [start_offset, end_offset]
    end

    def build_rails_app_copy(root, destination, candidates: nil, domain_module_source: nil, mutations: {})
      FileUtils.mkdir_p(destination)
      FileUtils.cp_r(File.join(root, "."), destination)
      scaffold = File.join(root, "formal/rails_scaffold")
      if File.directory?(scaffold)
        Dir.glob(File.join(scaffold, "**", "*"), File::FNM_DOTMATCH).each do |path|
          next unless File.file?(path)

          relative = path.delete_prefix("#{scaffold}#{File::SEPARATOR}")
          target = File.join(destination, relative)
          FileUtils.mkdir_p(File.dirname(target))
          FileUtils.cp(path, target)
        end
      end
      return destination unless candidates

      domain_dir = File.join(destination, "app/domain")
      FileUtils.mkdir_p(domain_dir)
      File.write(File.join(domain_dir, "extraction_domain_rules.rb"), domain_module_source)

      replacements = Hash.new { |hash, key| hash[key] = [] }
      candidates.each do |candidate|
        call = refactored_call_expression(candidate)
        candidate.fetch("sites").each do |site|
          source_info = site.fetch("source")
          replacements[source_info.fetch("path")] << { loc: source_info, expression: candidate["proposed_function"]["source_expression"], replacement: call, candidate: candidate["name"] }
        end
      end
      replacements.each do |relative, entries|
        path = File.join(destination, relative)
        source = File.read(path, encoding: "utf-8")
        entries.sort_by { |entry| -slice_offsets(source, entry[:loc]).first }.each do |entry|
          start_offset, end_offset = slice_offsets(source, entry[:loc])
          slice = source[start_offset...end_offset]
          normalized_slice = slice.gsub(/\s+/, " ").strip
          normalized_expected = entry[:expression].gsub(/\s+/, " ").strip
          raise InvalidInput, "refactoring span mismatch in #{relative}: #{normalized_slice.inspect}" unless normalized_slice == normalized_expected

          source[start_offset...end_offset] = entry[:replacement]
        end
        if mutations.any?
          # Apply only explicit mutation replacements by expression occurrence in the file.
          mutations.each do |function_name, mutated_expression|
            candidate = candidates.find { |entry| entry.dig("proposed_function", "name") == function_name }
            next unless candidate && candidate.fetch("files").include?(relative)

            source = source.gsub(/def #{Regexp.escape(function_name)}\([^)]*\)\n\s*.*?\n\s*end/m) do |block|
              block.sub(/\n\s*.*?\n\s*end\z/m, "\n    #{mutated_expression}\n  end")
            end
          end
        end
        File.write(path, source)
      end
      # Also apply mutations in the generated domain module when requested.
      if mutations.any?
        module_path = File.join(domain_dir, "extraction_domain_rules.rb")
        module_source = File.read(module_path, encoding: "utf-8")
        mutations.each do |function_name, mutated_expression|
          module_source = module_source.gsub(/^(  def #{Regexp.escape(function_name)}\([^)]*\)\n)    .*?\n(  end)$/m, "\\1    #{mutated_expression}\n\\2")
        end
        File.write(module_path, module_source)
      end
      destination
    end

    def refactoring_manifest(root, candidates:, before_app:, after_app:, workspace:)
      entries = []
      files = candidates.flat_map { |candidate| candidate.fetch("files") }.uniq.sort
      files.each do |relative|
        before_path = File.join(before_app, relative)
        after_path = File.join(after_app, relative)
        before_sha = File.file?(before_path) ? sha256_text(before_path) : nil
        after_sha = File.file?(after_path) ? sha256_text(after_path) : nil
        entries << {
          "path" => relative,
          "before_sha256" => before_sha,
          "after_sha256" => after_sha,
          "changed" => before_sha != after_sha
        }
      end
      domain_relative = "app/domain/extraction_domain_rules.rb"
      domain_path = File.join(after_app, domain_relative)
      manifest = {
        "schema_version" => 1,
        "kind" => "rails_formal_extraction_refactoring_manifest",
        "source_root_modified" => false,
        "before_root_basename" => File.basename(before_app),
        "after_root_basename" => File.basename(after_app),
        "domain_module" => {
          "path" => domain_relative,
          "sha256" => File.file?(domain_path) ? sha256_text(domain_path) : nil
        },
        "files" => entries,
        "changed_file_count" => entries.count { |entry| entry["changed"] }
      }
      path = File.join(workspace, "refactoring.json")
      File.binwrite(path, JSON.pretty_generate(manifest) + "\n")
      [manifest, path]
    end

    # ------------------------------------------------------------------
    # Main verification
    # ------------------------------------------------------------------
    def verify(root:, candidates_path: nil, plan_path: nil, workspace: nil, seed: 1,
               extended_samples: DEFAULT_EXTENDED_SAMPLES, timeout: 120,
               runtime_ruby: nil, rails_ruby: nil, quint_bin: nil)
      raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?
      raise InvalidInput, "seed must be an integer" unless seed.is_a?(Integer)
      raise InvalidInput, "extended_samples must be a positive integer" unless extended_samples.is_a?(Integer) && extended_samples.positive?

      started = Time.now.utc
      clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      root = File.expand_path(root.to_s)
      raise InvalidInput, "scanned root does not exist: #{File.basename(root)}" unless File.directory?(root)

      if workspace
        workspace = File.expand_path(workspace.to_s)
        raise InvalidInput, "workspace must be outside the scanned checkout" if inside_directory?(workspace, root)
        FileUtils.mkdir_p(workspace)
        cleanup_workspace = false
      else
        workspace = Dir.mktmpdir("rf03-equivalence-")
        cleanup_workspace = true
      end

      commands = []
      input_hashes = {}
      output_hashes = {}
      findings = []
      counterexamples = []
      governance = {
        "candidate_only" => true,
        "auto_apply_forbidden" => true,
        "approved_for_refactor" => false,
        "source_modified" => false,
        "issue_closed" => false,
        "normative_specification" => {
          "status" => "not_established",
          "llm_used" => false,
          "llm_summary_is_normative" => false,
          "descriptive_only" => true,
          "reason" => "extraction verification proves only the declared finite/typed contract; human-approved normative specification and PR review are still required"
        },
        "intended_specification_changes" => {
          "claimed_equivalent" => false,
          "separate_pr_and_approval_required" => true
        },
        "requires_human_review_and_pr" => true
      }
      base_doc = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "tool" => {
          "name" => KIND,
          "version" => VERSION,
          "ruby_version" => RUBY_VERSION,
          "prism_version" => Prism::VERSION,
          "llm_used" => false,
          "input_root_basename" => File.basename(root)
        },
        "mapping" => {
          "issue_id" => "#200",
          "criterion_id" => "RF03.C2",
          "task_id" => "W-RF03.3",
          "feature_id" => "RF03.W3",
          "language" => "ruby",
          "profile" => "rails_formal_extraction_equivalence_v1"
        },
        "mode" => "isolated_proof_and_replay",
        "status" => "proposal_only",
        "reason" => nil,
        "commit" => {
          "repository_commit" => git_head(ENGINE_ROOT),
          "repository_dirty" => git_dirty(ENGINE_ROOT),
          "source_root_git_commit" => git_head(root),
          "source_root_relative" => relative_or_basename(root, ENGINE_ROOT)
        },
        "tool_versions" => {},
        "commands" => [],
        "input_artifact_hashes" => {},
        "output_artifact_hashes" => {},
        "proof_name_and_type" => [],
        "axioms" => { "allowed" => [], "by_theorem" => {}, "disallowed" => [], "audit_status" => "not_run" },
        "assumptions" => [],
        "TCB" => [
          "Lean 4.36.0 kernel and standard axioms only (propext, Classical.choice, Quot.sound) for the declared module",
          "CRuby runtime and Prism AST source-span extraction for the scanned neutral fixture",
          "Real Rails 8.0.5.2 / SQLite isolated replay with test-only scaffold stubs and deterministic Time/SecureRandom",
          "Quint 0.35.0 TypeScript simulation backend and ITF trace decoder",
          "Hand-authored independent contract, oracle, equivalence plan, and theorem statement bindings"
        ],
        "test_counts" => {
          "lean_theorems" => 0,
          "pbt_exhaustive_cases" => 0,
          "pbt_extended_cases" => 0,
          "pbt_failures" => 0,
          "boundary_cases" => 0,
          "outside_domain_cases" => 0,
          "negative_mutations" => 0,
          "rails_scenarios" => 0,
          "rails_mismatches" => 0,
          "rails_negative_scenarios" => 0,
          "rails_negative_mismatches" => 0,
          "quint_replayed_steps" => 0,
          "quint_replay_mismatches" => 0
        },
        "native_observations" => {},
        "counterexamples" => [],
        "proposal_only_boundaries" => [],
        "unproved_boundaries" => [],
        "limitations" => [
          "Lean theorems cover the declared typed domains and record assumptions only; they are not an arbitrary Ruby/Rails whole-program proof.",
          "Quint simulation is bounded sampling; Lean proves the finite domain counts/equivalence separately and the Quint trace is replayed in CRuby.",
          "Rails replay uses isolated temporary copies with a neutral test-only scaffold and deterministic clock/random; it never modifies the scanned checkout.",
          "Intended bug fixes/specification changes are classified as non-equivalent and require a separate PR and normative approval."
        ]
      }

      # 1. Load or generate W-RF03.2 candidates.
      candidates_doc, candidates_doc_path, candidates_doc_sha = if candidates_path
        path = File.expand_path(candidates_path.to_s)
        raise InvalidInput, "candidates document not found: #{File.basename(path)}" unless File.file?(path)
        doc = JSON.parse(File.binread(path))
        Validation.extraction_candidates!(doc)
        [doc, path, sha256_file(path)]
      else
        doc = ExtractionCandidates.generate(root: root, timeout: timeout)
        path = File.join(workspace, "candidates.json")
        File.binwrite(path, JSON.pretty_generate(doc) + "\n")
        [doc, path, sha256_file(path)]
      end
      input_hashes["candidates_document"] = {
        "path" => candidates_path ? relative_or_basename(candidates_doc_path, root) : File.basename(candidates_doc_path),
        "sha256" => candidates_doc_sha
      }

      # 2. Load and validate the independent equivalence plan/contract/oracle.
      plan, plan_file, plan_error = load_plan(root, plan_path)
      if plan_error
        base_doc["proposal_only_boundaries"] = [plan_error]
        document = build_document(
          base_doc, workspace, commands, input_hashes, output_hashes, counterexamples,
          findings, governance, "proposal_only", plan_error, { "plan" => plan_error }, started, clock
        )
        return finalize_document(document, cleanup_workspace, workspace)
      end
      input_hashes["equivalence_plan"] = {
        "path" => relative_or_basename(plan_file, root),
        "sha256" => sha256_text(plan_file)
      }

      contract_file = File.expand_path(plan.fetch("independent_contract"), root)
      oracle_file = File.expand_path(plan.fetch("independent_oracle"), root)
      scaffold_dir = File.expand_path(plan.dig("rails", "scaffold_dir"), root)
      quint_model_file = File.expand_path(plan.dig("quint", "model_path"), root)
      lean_oracle_script = File.expand_path(plan.dig("lean", "oracle_script"), ENGINE_ROOT)
      lean_oracle_script = File.expand_path(plan.dig("lean", "oracle_script"), root) unless File.file?(lean_oracle_script)
      missing = {
        "independent_contract" => contract_file,
        "independent_oracle" => oracle_file,
        "rails_scaffold" => scaffold_dir,
        "quint_model" => quint_model_file,
        "lean_oracle_script" => lean_oracle_script
      }.reject { |_key, path| File.file?(path) || File.directory?(path) }
      unless missing.empty?
        reason = "missing independent verification artifacts: #{missing.keys.join(', ')}"
        base_doc["proposal_only_boundaries"] = missing.keys
        document = build_document(
          base_doc, workspace, commands, input_hashes, output_hashes, counterexamples,
          findings, governance, "proposal_only", reason, { "missing" => missing.keys }, started, clock
        )
        return finalize_document(document, cleanup_workspace, workspace)
      end
      input_hashes["independent_contract"] = { "path" => relative_or_basename(contract_file, root), "sha256" => sha256_text(contract_file) }
      input_hashes["independent_oracle"] = { "path" => relative_or_basename(oracle_file, root), "sha256" => sha256_text(oracle_file) }
      input_hashes["quint_model"] = { "path" => relative_or_basename(quint_model_file, root), "sha256" => sha256_text(quint_model_file) }
      input_hashes["lean_oracle_script"] = { "path" => relative_or_basename(lean_oracle_script, ENGINE_ROOT), "sha256" => sha256_text(lean_oracle_script) }
      input_hashes["lean_module"] = { "path" => LEAN_MODULE_RELATIVE, "sha256" => sha256_text(File.join(ENGINE_ROOT, LEAN_MODULE_RELATIVE)) }
      scaffold_files = Dir.glob(File.join(scaffold_dir, "**", "*")).select { |path| File.file?(path) }.sort
      input_hashes["rails_scaffold_files"] = scaffold_files.to_h do |path|
        [relative_or_basename(path, root), sha256_text(path)]
      end

      contract = begin
        ExtractionCandidates.load_independent_contract(contract_file)
      rescue StandardError => error
        reason = "independent contract invalid: #{error.message}"
        base_doc["proposal_only_boundaries"] = ["independent_contract_invalid"]
        document = build_document(
          base_doc, workspace, commands, input_hashes, output_hashes, counterexamples,
          findings, governance, "proposal_only", reason, { "contract_error" => error.message }, started, clock
        )
        return finalize_document(document, cleanup_workspace, workspace)
      end

      safe_candidates = candidates_doc.fetch("candidates").select { |candidate| candidate["status"] == "safe_candidate_requires_review" }
      if safe_candidates.empty?
        reason = "no safe_candidate_requires_review candidates available; extraction remains proposal_only"
        document = build_document(
          base_doc, workspace, commands, input_hashes, output_hashes, counterexamples,
          findings, governance, "proposal_only", reason, { "candidates" => candidates_doc.dig("analysis", "candidates", "by_status") }, started, clock
        )
        return finalize_document(document, cleanup_workspace, workspace)
      end

      plan_by_function = plan.fetch("candidates").to_h { |entry| [entry.fetch("function_name"), entry] }
      binding_errors = []
      safe_candidates.each do |candidate|
        plan_entry = plan_by_function[candidate["name"]]
        contract_entry = plan_entry ? contract_candidate_for(contract, plan_entry) : nil
        errors = candidate_binding_errors(candidate, plan_entry, contract_entry)
        binding_errors.concat(errors.map { |error| "#{candidate['name']}: #{error}" }) unless errors.empty?
      end
      unless binding_errors.empty?
        base_doc["proposal_only_boundaries"] = binding_errors
        document = build_document(
          base_doc, workspace, commands, input_hashes, output_hashes, counterexamples,
          findings, governance, "proposal_only",
          "candidate contract/type/assumption/proof binding is incomplete: #{binding_errors.first(4).join('; ')}",
          { "binding_errors" => binding_errors }, started, clock
        )
        return finalize_document(document, cleanup_workspace, workspace)
      end

      source_files = {}
      safe_candidates.each do |candidate|
        candidate.fetch("sites").each do |site|
          source_path = site.dig("source", "path")
          relative = relative_or_basename(File.join(root, source_path), root)
          source_files[relative] = site.dig("source", "sha256")
        end
      end
      input_hashes["source_files"] = source_files.sort.to_h

      # 3. Prepare tool versions and run Lean theorem + oracle checks.
      tool_versions = collect_tool_versions(runtime_ruby, rails_ruby, quint_bin)
      base_doc["tool_versions"] = tool_versions

      lean_module = plan.dig("lean", "module")
      build_result = capture_command(["lake", "build", "--wfail", lean_module], chdir: ENGINE_ROOT, timeout: timeout)
      commands << command_record(build_result.merge("id" => "lean_build"))
      if build_result["missing_executable"]
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "lean toolchain missing", started, clock, cleanup_workspace)
      end
      if build_result["timed_out"]
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "lean build timed out", started, clock, cleanup_workspace, "timeout")
      end
      unless build_result["exit_status"].zero?
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Lean module build failed", { "stderr" => build_result["stderr"][-1000, 1000] || "" }, started, clock, cleanup_workspace)
      end

      theorem_check_path = File.join(workspace, "lean_theorem_check.lean")
      File.write(theorem_check_path, plan_theorem_check_source(plan))
      theorem_result = capture_command(["lake", "env", "lean", theorem_check_path], chdir: ENGINE_ROOT, timeout: timeout)
      commands << command_record(theorem_result.merge("id" => "lean_theorem_check"))
      if theorem_result["timed_out"]
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Lean theorem check timed out", started, clock, cleanup_workspace, "timeout")
      end
      unless theorem_result["exit_status"].zero?
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Lean theorem statement/binding check failed", { "stderr" => theorem_result["stderr"][-1000, 1000] || "" }, started, clock, cleanup_workspace)
      end
      axioms_by_theorem = parse_axioms("#{theorem_result['stdout']}\n#{theorem_result['stderr']}")
      allowed_axioms = plan.dig("lean", "allowed_axioms")
      disallowed = axioms_by_theorem.select { |_name, axioms| (axioms - allowed_axioms).any? }.map do |name, axioms|
        { "theorem" => name, "disallowed" => axioms - allowed_axioms, "axioms" => axioms }
      end
      expected_theorem_names = plan.fetch("candidates").flat_map { |entry| entry.fetch("theorems").map { |theorem| theorem.fetch("name") } }
      missing_axiom_lines = expected_theorem_names - axioms_by_theorem.keys
      if disallowed.any? || missing_axiom_lines.any?
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                               "Lean axiom audit failed (missing=#{missing_axiom_lines.join(',')}; disallowed=#{disallowed.map { |row| row['theorem'] }.join(',')})",
                               { "axioms_by_theorem" => axioms_by_theorem, "disallowed" => disallowed, "missing" => missing_axiom_lines },
                               started, clock, cleanup_workspace)
      end

      lean_oracle_result = capture_command(["lake", "env", "lean", lean_oracle_script], chdir: ENGINE_ROOT, timeout: timeout)
      commands << command_record(lean_oracle_result.merge("id" => "lean_oracle"))
      if lean_oracle_result["timed_out"]
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Lean oracle evaluation timed out", started, clock, cleanup_workspace, "timeout")
      end
      unless lean_oracle_result["exit_status"].zero?
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Lean oracle script failed", { "stderr" => lean_oracle_result["stderr"][-1000, 1000] || "" }, started, clock, cleanup_workspace)
      end
      lean_oracle_json = lean_oracle_result["stdout"].lines.reverse.map(&:strip).find { |line| line.start_with?("{") }
      begin
        lean_oracle = JSON.parse(lean_oracle_json)
      rescue StandardError => error
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "invalid Lean oracle JSON output: #{error.message}", {}, started, clock, cleanup_workspace)
      end
      lean_oracle_path = File.join(workspace, "lean_oracle.json")
      File.binwrite(lean_oracle_path, JSON.pretty_generate(lean_oracle) + "\n")
      output_hashes["lean_oracle.json"] = sha256_file(lean_oracle_path)

      # 4. Generate extracted domain module and refactored isolated app copies.
      domain_module_source = render_domain_module(safe_candidates)
      domain_module_path = File.join(workspace, "extraction_domain_rules.rb")
      File.write(domain_module_path, domain_module_source)
      output_hashes["extraction_domain_rules.rb"] = sha256_file(domain_module_path)

      before_app = File.join(workspace, "rails_before")
      after_app = File.join(workspace, "rails_after")
      build_rails_app_copy(root, before_app)
      build_rails_app_copy(root, after_app, candidates: safe_candidates, domain_module_source: domain_module_source)
      refactoring, refactoring_path = refactoring_manifest(
        root, candidates: safe_candidates, before_app: before_app, after_app: after_app, workspace: workspace
      )
      output_hashes["refactoring.json"] = sha256_file(refactoring_path)

      # 5. Prepare plan-bound candidate payload and contract entries.
      plan_entries = safe_candidates.map do |candidate|
        plan_entry = plan_by_function.fetch(candidate["name"])
        contract_entry = contract_candidate_for(contract, plan_entry)
        [candidate, plan_entry, contract_entry]
      end
      jobs_candidates = plan_entries.map do |candidate, plan_entry, contract_entry|
        {
          "candidate_id" => candidate.fetch("id"),
          "function_name" => candidate.dig("proposed_function", "name"),
          "rule_id" => candidate.fetch("rule_id"),
          "kind" => candidate.fetch("kind"),
          "source_expression" => candidate.dig("proposed_function", "source_expression"),
          "body_expression" => candidate.dig("proposed_function", "body_expression"),
          "oracle_function" => plan_entry.fetch("oracle_function"),
          "parameters" => candidate.dig("proposed_function", "parameters").map do |param|
            { "name" => param.fetch("name"), "type" => param.fetch("type"), "domain" => param.fetch("domain") }
          end,
          "boundary_expectations" => contract_entry.fetch("boundary_expectations"),
          "expected_true_count" => contract_entry.fetch("expected_true_count"),
          "expected_false_count" => contract_entry.fetch("expected_false_count"),
          "exceptions" => contract_entry.fetch("exceptions"),
          "assumptions" => contract_entry.fetch("assumptions"),
          "sites" => candidate.fetch("sites"),
          "refactored_call_expression" => refactored_call_expression(candidate)
        }
      end

      # 6. Quint model typecheck / positive trace / negative counterexample trace.
      quint_executable = resolve_quint(quint_bin)
      if quint_executable.nil?
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Quint executable not found", started, clock, cleanup_workspace)
      end
      quint_typecheck = capture_command([quint_executable, "typecheck", quint_model_file], chdir: ENGINE_ROOT, timeout: timeout)
      commands << command_record(quint_typecheck.merge("id" => "quint_typecheck"))
      if quint_typecheck["missing_executable"]
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Quint executable missing", started, clock, cleanup_workspace)
      end
      if quint_typecheck["timed_out"]
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Quint typecheck timed out", started, clock, cleanup_workspace, "timeout")
      end
      unless quint_typecheck["exit_status"].zero?
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Quint model typecheck failed", { "output" => (quint_typecheck["stdout"] + quint_typecheck["stderr"])[-1000, 1000] || "" }, started, clock, cleanup_workspace)
      end
      quint_seed = plan.dig("quint", "seed")
      quint_max_steps = plan.dig("quint", "max_steps").to_i
      quint_max_samples = plan.dig("quint", "max_samples").to_i
      quint_trace_path = File.join(workspace, "quint_trace.itf.json")
      quint_run = capture_command(
        [quint_executable, "run", "--backend=typescript", "--seed=#{quint_seed}",
         "--max-steps=#{quint_max_steps}", "--max-samples=#{quint_max_samples}",
         "--invariant=results_match", "--out-itf=#{quint_trace_path}", quint_model_file],
        chdir: ENGINE_ROOT, timeout: timeout
      )
      commands << command_record(quint_run.merge("id" => "quint_positive_trace"))
      if quint_run["timed_out"]
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Quint trace generation timed out", started, clock, cleanup_workspace, "timeout")
      end
      unless quint_run["exit_status"].zero? && File.file?(quint_trace_path)
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Quint positive trace did not satisfy results_match", { "output" => (quint_run["stdout"] + quint_run["stderr"])[-1000, 1000] || "" }, started, clock, cleanup_workspace)
      end
      output_hashes["quint_trace.itf.json"] = sha256_file(quint_trace_path)

      negative_plan = plan.fetch("negative_mutations").find { |entry| entry["classification"] == "intended_specification_change_not_equivalent" }
      raise InvalidPlan, "plan needs an intended specification change mutation" unless negative_plan
      positive_model_source = File.read(quint_model_file, encoding: "utf-8")
      mutated_function = negative_plan.fetch("function_name")
      mutated_expression = negative_plan.fetch("mutated_expression")
      negative_model_source = positive_model_source.sub(
        /pure def extractedFeeWithinLimit\(amount: int\): bool = amount <= 250/,
        "pure def extractedFeeWithinLimit(amount: int): bool = #{mutated_expression}"
      )
      if negative_model_source == positive_model_source
        # Use generic replacement based on the plan mutation expression name.
        negative_model_source = positive_model_source.sub(
          /pure def extracted[A-Za-z]+\([^\n]*\): bool = [^\n]+/,
          "pure def extracted#{mutated_function.split('_').map(&:capitalize).join}(amount: int): bool = #{mutated_expression}"
        )
      end
      if negative_model_source == positive_model_source
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "could not construct negative Quint model", {}, started, clock, cleanup_workspace)
      end
      negative_model_path = File.join(workspace, "quint_negative_model.qnt")
      File.write(negative_model_path, negative_model_source)
      negative_quint_typecheck = capture_command([quint_executable, "typecheck", negative_model_path], chdir: ENGINE_ROOT, timeout: timeout)
      commands << command_record(negative_quint_typecheck.merge("id" => "quint_negative_typecheck"))
      unless negative_quint_typecheck["exit_status"].zero?
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "negative Quint model typecheck failed", { "output" => (negative_quint_typecheck["stdout"] + negative_quint_typecheck["stderr"])[-1000, 1000] || "" }, started, clock, cleanup_workspace)
      end
      negative_trace_path = File.join(workspace, "quint_negative_trace.itf.json")
      negative_quint_run = capture_command(
        [quint_executable, "run", "--backend=typescript", "--seed=#{quint_seed}",
         "--max-steps=8", "--max-samples=1200", "--invariant=results_match",
         "--out-itf=#{negative_trace_path}", negative_model_path],
        chdir: ENGINE_ROOT, timeout: timeout
      )
      commands << command_record(negative_quint_run.merge("id" => "quint_negative_trace"))
      negative_output = "#{negative_quint_run['stdout']}\n#{negative_quint_run['stderr']}"
      unless !negative_quint_run["timed_out"] && negative_quint_run["exit_status"] != 0 &&
             negative_output.include?("Invariant violated") && File.file?(negative_trace_path)
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "negative Quint model did not produce a counterexample trace", { "output" => negative_output[-1000, 1000] || "" }, started, clock, cleanup_workspace)
      end
      output_hashes["quint_negative_model.qnt"] = sha256_file(negative_model_path)
      output_hashes["quint_negative_trace.itf.json"] = sha256_file(negative_trace_path)

      # 7. Real Rails isolated before/after replay + negative mutation replay.
      rails_ruby_bin = resolve_rails_ruby(rails_ruby)
      rails_bundle = rails_bundle_ready?(rails_ruby_bin, plan)
      unless rails_bundle[:ready]
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "real Rails bundle unavailable (#{rails_bundle[:reason]})", started, clock, cleanup_workspace)
      end
      scenarios_path = File.join(workspace, "rails_scenarios.json")
      File.binwrite(scenarios_path, JSON.pretty_generate("scenarios" => plan.fetch("rails_scenarios")) + "\n")
      rails_before_path = File.join(workspace, "rails_before.json")
      rails_after_path = File.join(workspace, "rails_after.json")
      rails_env_common = rails_child_environment(rails_ruby_bin, plan)
      rails_before_run = run_rails_replay(rails_ruby_bin, before_app, scenarios_path, rails_before_path,
                                          db_path: File.join(workspace, "rails_before.sqlite3"),
                                          env: rails_env_common, timeout: timeout)
      commands << command_record(rails_before_run.merge("id" => "rails_before_replay"))
      if rails_before_run["timed_out"]
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Rails before replay timed out", started, clock, cleanup_workspace, "timeout")
      end
      unless rails_before_run["exit_status"].zero? && File.file?(rails_before_path)
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Rails before replay failed", { "output" => (rails_before_run["stdout"] + rails_before_run["stderr"])[-1200, 1200] || "" }, started, clock, cleanup_workspace)
      end
      rails_after_run = run_rails_replay(rails_ruby_bin, after_app, scenarios_path, rails_after_path,
                                         db_path: File.join(workspace, "rails_after.sqlite3"),
                                         env: rails_env_common, timeout: timeout)
      commands << command_record(rails_after_run.merge("id" => "rails_after_replay"))
      if rails_after_run["timed_out"]
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Rails after replay timed out", started, clock, cleanup_workspace, "timeout")
      end
      unless rails_after_run["exit_status"].zero? && File.file?(rails_after_path)
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Rails after replay failed", { "output" => (rails_after_run["stdout"] + rails_after_run["stderr"])[-1200, 1200] || "" }, started, clock, cleanup_workspace)
      end
      output_hashes["rails_before.json"] = sha256_file(rails_before_path)
      output_hashes["rails_after.json"] = sha256_file(rails_after_path)
      rails_before = JSON.parse(File.binread(rails_before_path))
      rails_after = JSON.parse(File.binread(rails_after_path))
      rails_diff = compare_rails_replays(rails_before, rails_after)
      if rails_diff["mismatches"].any?
        counterexamples.concat(rails_diff["mismatches"].map do |mismatch|
          { "kind" => "rails_before_after_mismatch", "classification" => "semantic_preservation_failed", "witness" => mismatch, "equivalent_claimed" => false }
        end)
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                               "Rails before/after replay differed in #{rails_diff['mismatches'].length} scenario(s)",
                               { "rails_diff" => rails_diff }, started, clock, cleanup_workspace)
      end
      expected_status_errors = validate_rails_expected(rails_after, plan)
      unless expected_status_errors.empty?
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                               "Rails replay did not match independent expected outcomes", { "errors" => expected_status_errors }, started, clock, cleanup_workspace)
      end

      rails_negative_results = []
      plan.fetch("rails_negative_scenarios").each do |negative|
        scenario_id = negative.fetch("scenario_id")
        scenario = plan.fetch("rails_scenarios").find { |row| row["id"] == scenario_id }
        raise InvalidPlan, "rails negative scenario target missing #{scenario_id}" unless scenario
        negative_app = File.join(workspace, "rails_negative_#{negative['id']}")
        build_rails_app_copy(
          root, negative_app, candidates: safe_candidates, domain_module_source: domain_module_source,
          mutations: { negative.fetch("function_name") => negative.fetch("mutated_expression") }
        )
        neg_scenarios_path = File.join(workspace, "rails_negative_scenario_#{negative['id']}.json")
        File.binwrite(neg_scenarios_path, JSON.pretty_generate("scenarios" => [scenario]) + "\n")
        neg_out_path = File.join(workspace, "rails_negative_#{negative['id']}.json")
        neg_run = run_rails_replay(rails_ruby_bin, negative_app, neg_scenarios_path, neg_out_path,
                                   db_path: File.join(workspace, "rails_negative_#{negative['id']}.sqlite3"),
                                   env: rails_env_common, timeout: timeout)
        commands << command_record(neg_run.merge("id" => "rails_negative_#{negative['id']}"))
        if neg_run["timed_out"]
          return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Rails negative replay timed out", started, clock, cleanup_workspace, "timeout")
        end
        unless neg_run["exit_status"].zero? && File.file?(neg_out_path)
          return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "Rails negative replay failed", { "output" => (neg_run["stdout"] + neg_run["stderr"])[-1200, 1200] || "" }, started, clock, cleanup_workspace)
        end
        output_hashes["rails_negative_#{negative['id']}.json"] = sha256_file(neg_out_path)
        neg_doc = JSON.parse(File.binread(neg_out_path))
        neg_observed = neg_doc.fetch("scenarios").first
        before_observed = rails_before.fetch("scenarios").find { |row| row["id"] == scenario_id }
        diff = compare_scenario(before_observed, neg_observed)
        passed = diff["differences"].any? && negative["expected_mismatch"] == true
        rails_negative_results << {
          "id" => negative["id"],
          "function_name" => negative["function_name"],
          "mutated_expression" => negative["mutated_expression"],
          "scenario_id" => scenario_id,
          "classification" => negative["classification"],
          "equivalent_claimed" => false,
          "equivalence_claimed" => false,
          "observed_mismatch" => diff["differences"].any?,
          "differences" => diff["differences"],
          "before_status" => before_observed["status"],
          "mutated_status" => neg_observed["status"],
          "passed" => passed
        }
        unless passed
          return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                                 "Rails negative mutation did not produce the expected behavioral difference", { "rails_negative" => rails_negative_results.last }, started, clock, cleanup_workspace)
        end
        counterexamples << {
          "kind" => "rails_intended_specification_change",
          "id" => negative["id"],
          "classification" => negative["classification"],
          "witness" => { "scenario_id" => scenario_id, "input" => scenario["params"], "before_status" => before_observed["status"], "mutated_status" => neg_observed["status"] },
          "differences" => diff["differences"],
          "equivalent_claimed" => false,
          "equivalence_claimed" => false
        }
      end

      # 8. CRuby exhaustive/PBT + Quint trace replay + negative mutations.
      runtime_job = {
        "root" => root,
        "oracle_path" => oracle_file,
        "extracted_module_path" => domain_module_path,
        "oracle_module" => "IndependentExtractionOracle",
        "extracted_module" => "ExtractionDomainRules",
        "seed" => seed,
        "extended_samples" => extended_samples,
        "candidates" => jobs_candidates,
        "negative_mutations" => plan.fetch("negative_mutations"),
        "outside_domain_cases" => plan.fetch("outside_domain_cases"),
        "quint_trace_path" => quint_trace_path,
        "quint_negative_trace" => {
          "id" => negative_plan.fetch("id"),
          "trace_path" => negative_trace_path,
          "function_name" => negative_plan.fetch("function_name"),
          "mutated_expression" => mutated_expression,
          "classification" => negative_plan.fetch("classification")
        }
      }
      runtime_job_path = File.join(workspace, "cruby_runtime_job.json")
      File.binwrite(runtime_job_path, JSON.pretty_generate(runtime_job) + "\n")
      output_hashes["cruby_runtime_job.json"] = sha256_file(runtime_job_path)
      runtime_bin = runtime_ruby || ENV["RUNTIME_RUBY_BIN"] || RbConfig.ruby
      runtime_run = capture_command([runtime_bin, RUNTIME_RUNNER, "--job", runtime_job_path], chdir: ENGINE_ROOT, timeout: timeout)
      commands << command_record(runtime_run.merge("id" => "cruby_runtime"))
      if runtime_run["timed_out"]
        return blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance, "CRuby runtime verification timed out", started, clock, cleanup_workspace, "timeout")
      end
      runtime_json = runtime_run["stdout"].lines.reverse.map(&:strip).find { |line| line.start_with?("{") }
      begin
        runtime_doc = JSON.parse(runtime_json)
      rescue StandardError => error
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                               "CRuby runtime runner failed: #{error.message}", { "output" => (runtime_run["stdout"] + runtime_run["stderr"])[-1200, 1200] || "" }, started, clock, cleanup_workspace)
      end
      if runtime_doc["status"] != "completed"
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                               "CRuby runtime runner returned #{runtime_doc['status']}", { "runtime_error" => runtime_doc }, started, clock, cleanup_workspace)
      end
      runtime_artifact_path = File.join(workspace, "cruby_runtime.json")
      File.binwrite(runtime_artifact_path, JSON.pretty_generate(runtime_doc) + "\n")
      output_hashes["cruby_runtime.json"] = sha256_file(runtime_artifact_path)

      # Cross-check Lean oracle full finite-domain rows against CRuby runtime.
      lean_cross_check = cross_check_lean_crubs(lean_oracle, runtime_doc, jobs_candidates)
      unless lean_cross_check["passed"]
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                               "Lean oracle and CRuby runtime disagree", { "lean_cross_check" => lean_cross_check }, started, clock, cleanup_workspace)
      end

      pbt_failures = runtime_doc.fetch("candidates").reject { |entry| entry["passed"] }
      if pbt_failures.any?
        counterexamples.concat(pbt_failures.map do |entry|
          { "kind" => "cruby_pbt_mismatch", "function_name" => entry["function_name"], "witness" => entry["exhaustive_failures"].first || entry["extended_failures"].first, "equivalent_claimed" => false }
        end)
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                               "CRuby PBT/exhaustive verification failed for #{pbt_failures.map { |entry| entry['function_name'] }.join(', ')}",
                               { "runtime" => runtime_doc }, started, clock, cleanup_workspace)
      end
      negative_failures = runtime_doc.fetch("negative_mutations").reject { |entry| entry["passed"] }
      if negative_failures.any?
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                               "intended-change negative mutations were not detected", { "negative_failures" => negative_failures }, started, clock, cleanup_workspace)
      end
      outside_failures = runtime_doc.fetch("outside_domain_cases").compact.reject { |entry| entry["passed"] }
      if outside_failures.any?
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                               "outside-domain behavior mismatched plan expectations", { "outside_failures" => outside_failures }, started, clock, cleanup_workspace)
      end
      quint_trace_replay = runtime_doc["quint_trace_replay"]
      unless quint_trace_replay.is_a?(Hash) && quint_trace_replay["passed"] == true
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                               "Quint trace replay against CRuby failed", { "quint_trace_replay" => quint_trace_replay }, started, clock, cleanup_workspace)
      end
      negative_quint_replay = runtime_doc["quint_negative_trace_replay"]
      unless negative_quint_replay.is_a?(Hash) && negative_quint_replay["mismatch_free"] == true && negative_quint_replay["divergent_count"].to_i.positive?
        return failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples, findings, governance,
                               "negative Quint counterexample trace did not replay as a semantic difference", { "quint_negative_trace_replay" => negative_quint_replay }, started, clock, cleanup_workspace)
      end

      # Collect findings from outside-domain exception labels that differ from descriptive contract.
      runtime_doc.fetch("outside_domain_cases").compact.each do |case_result|
        next unless case_result["function_name"] == "approval_open" && case_result["id"] == "approval-nil-id"

        findings << {
          "kind" => "descriptive_contract_exception_label_mismatch",
          "candidate" => "approval_open",
          "outside_domain_case" => "approval-nil-id",
          "declared_exception_label" => "NoMethodError",
          "actual_cruby_outcome" => case_result["original_outcome"],
          "disposition" => "outside declared Integer domain; Lean theorem and finite-domain counts exclude nil, recorded explicitly instead of hiding the discrepancy"
        }
      end

      # Add intended-change counterexamples to evidence.
      runtime_doc.fetch("negative_mutations").each do |mutation|
        counterexamples << {
          "kind" => "intended_specification_change",
          "id" => mutation["id"],
          "classification" => mutation["classification"],
          "function_name" => mutation["function_name"],
          "mutated_expression" => mutation["mutated_expression"],
          "witness" => mutation["witness"],
          "expected_original" => mutation["expected_original"],
          "actual_original" => mutation["actual_original"],
          "actual_mutated" => mutation["actual_mutated"],
          "domain_divergence_count" => mutation["domain_divergence_count"],
          "equivalent_claimed" => false,
          "equivalence_claimed" => false
        }
        counterexamples << {
          "kind" => "quint_negative_trace_counterexample",
          "id" => negative_plan["id"],
          "classification" => mutation["classification"],
          "witnesses" => negative_quint_replay["witnesses"],
          "equivalent_claimed" => false,
          "equivalence_claimed" => false
        } if mutation["id"] == negative_plan["id"]
      end

      # Include W-RF03.2 negative examples summary (already rejected contract changes).
      wrf032_negatives = candidates_doc.fetch("negative_examples").map do |entry|
        {
          "id" => entry["id"],
          "mutation_kind" => entry["mutation_kind"],
          "observed_status" => entry["observed_status"],
          "negative_example_status" => entry["negative_example_status"],
          "equivalence_claimed" => entry["equivalence_claimed"],
          "mismatch_fields" => entry["mismatch_fields"]
        }
      end

      # Assemble proof records.
      proof_records = []
      plan.fetch("candidates").each do |plan_entry|
        candidate = safe_candidates.find { |entry| entry.dig("proposed_function", "name") == plan_entry.fetch("function_name") }
        next unless candidate

        contract_entry = contract_candidate_for(contract, plan_entry)
        plan_entry.fetch("theorems").each do |theorem|
          proof_records << {
            "function_name" => plan_entry.fetch("function_name"),
            "rule_id" => plan_entry.fetch("rule_id"),
            "source_expression" => plan_entry.fetch("source_expression"),
            "lean_module" => plan.dig("lean", "module"),
            "lean_source_definition" => plan_entry["lean_source_definition"],
            "lean_extracted_definition" => plan_entry["lean_extracted_definition"],
            "theorem_name" => "#{plan.dig('lean', 'module')}.#{theorem.fetch('name')}",
            "theorem_kind" => theorem.fetch("kind"),
            "theorem_type" => theorem.fetch("type"),
            "proof_scope" => plan_entry.fetch("proof_scope"),
            "axioms" => axioms_by_theorem.fetch(theorem.fetch("name"), []),
            "assumptions" => contract_entry.fetch("assumptions"),
            "unproved_boundaries" => plan_entry.fetch("unproved_boundaries")
          }
        end
      end

      # Build native observations (avoid absolute paths and verbose huge traces).
      native_observations = {
        "lean" => {
          "module" => plan.dig("lean", "module"),
          "module_sha256" => input_hashes.dig("lean_module", "sha256"),
          "theorem_count" => expected_theorem_names.length,
          "axiom_audit" => "clean",
          "oracle_domain_row_counts" => lean_oracle.slice(*safe_candidates.map { |c| c.dig("proposed_function", "name") }).transform_values(&:length)
        },
        "cruby" => {
          "ruby_version" => runtime_doc["ruby_version"],
          "ruby_platform" => runtime_doc["ruby_platform"],
          "source_expression_evaluation" => runtime_doc["source_expression_evaluation"],
          "loaded_method_files" => runtime_doc["loaded_method_files"],
          "totals" => runtime_doc["totals"],
          "candidates" => runtime_doc.fetch("candidates").map do |entry|
            {
              "function_name" => entry["function_name"],
              "source_sites_checked" => entry["source_sites_checked"],
              "actual_method_invocations" => entry["actual_method_invocations"],
              "domain_size" => entry["domain_size"],
              "true_count" => entry["true_count"],
              "false_count" => entry["false_count"],
              "count_check" => entry["count_check"],
              "exhaustive_passed" => entry["exhaustive_passed"],
              "boundary_passed" => entry["boundary_passed"],
              "extended_samples" => entry["extended_samples"],
              "extended_passed" => entry["extended_passed"],
              "passed" => entry["passed"]
            }
          end,
          "negative_mutations" => runtime_doc.fetch("negative_mutations").map do |entry|
            entry.slice("id", "function_name", "witness", "actual_original", "actual_mutated", "domain_divergence_count", "witness_passed", "passed")
          end,
          "outside_domain_cases" => runtime_doc.fetch("outside_domain_cases").compact,
          "lean_cross_check" => lean_cross_check
        },
        "quint" => {
          "model_path" => input_hashes.dig("quint_model", "path"),
          "model_sha256" => input_hashes.dig("quint_model", "sha256"),
          "seed" => quint_seed,
          "max_steps" => quint_max_steps,
          "max_samples" => quint_max_samples,
          "state_count" => quint_trace_replay["state_count"],
          "replayed_count" => quint_trace_replay["replayed_count"],
          "matched_count" => quint_trace_replay["matched_count"],
          "mismatch_count" => quint_trace_replay["mismatch_count"],
          "negative_trace_model_sha256" => output_hashes["quint_negative_model.qnt"],
          "negative_trace_sha256" => output_hashes["quint_negative_trace.itf.json"],
          "negative_divergent_count" => negative_quint_replay["divergent_count"],
          "negative_witnesses" => negative_quint_replay["witnesses"]
        },
        "rails" => {
          "before_kind" => rails_before["kind"],
          "after_kind" => rails_after["kind"],
          "ruby_version" => rails_after["ruby_version"],
          "rails_version" => rails_after["rails_version"],
          "before_artifact_sha256" => output_hashes["rails_before.json"],
          "after_artifact_sha256" => output_hashes["rails_after.json"],
          "scenarios" => rails_after.fetch("scenarios").map do |scenario|
            {
              "id" => scenario["id"],
              "status" => scenario["status"],
              "body" => scenario["body"],
              "effects" => scenario["effects"].map { |event| { "kind" => event["kind"], "operation" => event["operation"] } }
            }
          end,
          "before_after_mismatch_count" => rails_diff["mismatches"].length,
          "refactoring" => {
            "changed_file_count" => refactoring["changed_file_count"],
            "domain_module" => refactoring["domain_module"],
            "files" => refactoring["files"]
          },
          "negative_scenarios" => rails_negative_results
        }
      }

      test_counts = {
        "lean_theorems" => expected_theorem_names.length,
        "pbt_exhaustive_cases" => runtime_doc.dig("totals", "exhaustive_cases"),
        "pbt_extended_cases" => runtime_doc.dig("totals", "extended_pbt_cases"),
        "pbt_failures" => runtime_doc.dig("totals", "candidate_failures"),
        "boundary_cases" => runtime_doc.fetch("candidates").sum { |entry| entry.fetch("boundary_results").length },
        "outside_domain_cases" => runtime_doc.fetch("outside_domain_cases").compact.length,
        "negative_mutations" => runtime_doc.fetch("negative_mutations").length,
        "rails_scenarios" => rails_after.fetch("scenarios").length,
        "rails_mismatches" => rails_diff["mismatches"].length,
        "rails_negative_scenarios" => rails_negative_results.length,
        "rails_negative_mismatches" => rails_negative_results.count { |entry| entry["observed_mismatch"] },
        "quint_replayed_steps" => quint_trace_replay["replayed_count"],
        "quint_replay_mismatches" => quint_trace_replay["mismatch_count"],
        "wrf032_negative_examples" => wrf032_negatives.length
      }

      assumptions = [
        "The independent extraction contract, oracle, equivalence plan, and theorem statement bindings were authored independently of the candidate generator.",
        "Lean proofs are conditional on typed/non-nil record assumptions and declared finite domains; outside-domain behavior is recorded separately.",
        "Rails replay uses isolated temporary copies, a test-only scaffold, deterministic Time.now/SecureRandom, and an isolated SQLite database; no scanned source is modified.",
        "Source spans are verified by SHA-256 and evaluated as actual Ruby expressions/methods in CRuby; the generated extracted module is loaded by that same CRuby process.",
        "Quint trace replay checks observed model states against real CRuby; it is bounded sampling, while Lean covers the finite domain equivalence and counts."
      ]
      unproved_boundaries = plan.fetch("candidates").flat_map do |entry|
        entry.fetch("unproved_boundaries").map { |boundary| "#{entry['function_name']}: #{boundary}" }
      end + [
        "Arbitrary Ruby metaprogramming/reflection, dynamic dispatch, and concurrent DB isolation are outside the Lean theorem and the isolated replay.",
        "The W-RF03.3 artifact does not establish a human-approved normative specification or close the parent issue; independent review and #84 gates remain required.",
        "The intended specification changes are proved/replayed as distinguishable, not as equivalence changes."
      ]

      rules_doc = {
        "status" => "proved_under_contract",
        "reason" => "all four W-RF03.2 safe extraction candidates have Lean kernel-checked equivalence/count theorems, clean axiom audit, coincident Lean oracle and CRuby exhaustive/PBT results, Quint trace replay, isolated real Rails before/after replay, rejected intended-change negatives, and no unverified metadata",
        "input_artifact_hashes" => input_hashes.sort.to_h,
        "output_artifact_hashes" => output_hashes.sort.to_h,
        "proof_name_and_type" => proof_records,
        "axioms" => {
          "allowed" => allowed_axioms,
          "by_theorem" => axioms_by_theorem,
          "disallowed" => disallowed,
          "audit_status" => "passed"
        },
        "assumptions" => assumptions,
        "unproved_boundaries" => unproved_boundaries,
        "test_counts" => test_counts,
        "native_observations" => native_observations,
        "counterexamples" => counterexamples,
        "findings" => findings,
        "wrf032_negative_examples" => wrf032_negatives,
        "governance" => governance,
        "candidates" => plan_entries.map do |candidate, plan_entry, contract_entry|
          {
            "id" => candidate.fetch("id"),
            "function_name" => candidate.dig("proposed_function", "name"),
            "rule_id" => candidate.fetch("rule_id"),
            "kind" => candidate.fetch("kind"),
            "status" => "proved_under_contract_and_replayed",
            "source_expression" => candidate.dig("proposed_function", "source_expression"),
            "body_expression" => candidate.dig("proposed_function", "body_expression"),
            "refactored_call_expression" => refactored_call_expression(candidate),
            "parameters" => candidate.dig("proposed_function", "parameters"),
            "assumptions" => contract_entry.fetch("assumptions"),
            "boundary_expectations" => contract_entry.fetch("boundary_expectations"),
            "theorems" => plan_entry.fetch("theorems"),
            "proof_scope" => plan_entry.fetch("proof_scope"),
            "unproved_boundaries" => plan_entry.fetch("unproved_boundaries"),
            "contract_status" => candidate.dig("contract", "status"),
            "contract_oracle_status" => candidate.dig("contract", "oracle", "status"),
            "intended_specification_change" => false,
            "sites" => candidate.fetch("sites").map do |site|
              {
                "category" => site["category"],
                "path" => site.dig("source", "path"),
                "line" => site.dig("source", "line"),
                "column" => site.dig("source", "column"),
                "end_line" => site.dig("source", "end_line"),
                "end_column" => site.dig("source", "end_column"),
                "sha256" => site.dig("source", "sha256"),
                "enclosing_class" => site["enclosing_class"],
                "enclosing_method" => site["enclosing_method"],
                "replaced_with" => refactored_call_expression(candidate)
              }
            end
          }
        end
      }
      base_doc.merge!(rules_doc)
      document = build_document(
        base_doc, workspace, commands, input_hashes, output_hashes, counterexamples,
        findings, governance, "proved_under_contract", base_doc["reason"],
        {}, started, clock
      )
      Validation.extraction_equivalence!(document)
      finalize_document(document, cleanup_workspace, workspace)
    rescue InvalidInput, ExtractionCandidates::InvalidInput, ExtractionCandidates::InvalidContract => error
      raise error
    end

    # ------------------------------------------------------------------
    # Rails / runtime helper methods
    # ------------------------------------------------------------------
    def compare_scenario(before, after)
      differences = []
      %w[status body exception database].each do |field|
        if before[field] != after[field]
          differences << { "field" => field, "before" => before[field], "after" => after[field] }
        end
      end
      before_effects = before.fetch("effects", []).map { |event| event.slice("kind", "operation", "sql") }
      after_effects = after.fetch("effects", []).map { |event| event.slice("kind", "operation", "sql") }
      if before_effects != after_effects
        differences << { "field" => "effects", "before" => before_effects, "after" => after_effects }
      end
      { "differences" => differences }
    end

    def compare_rails_replays(before_doc, after_doc)
      before = before_doc.fetch("scenarios").to_h { |row| [row.fetch("id"), row] }
      after = after_doc.fetch("scenarios").to_h { |row| [row.fetch("id"), row] }
      ids = (before.keys | after.keys).sort
      mismatches = []
      matched = 0
      ids.each do |id|
        if !before.key?(id) || !after.key?(id)
          mismatches << { "scenario_id" => id, "reason" => "scenario missing from one replay" }
          next
        end
        diff = compare_scenario(before.fetch(id), after.fetch(id))
        if diff["differences"].empty?
          matched += 1
        else
          mismatches << { "scenario_id" => id, "differences" => diff["differences"] }
        end
      end
      { "matched_count" => matched, "mismatch_count" => mismatches.length, "mismatches" => mismatches }
    end

    def validate_rails_expected(rails_doc, plan)
      errors = []
      plan.fetch("rails_scenarios").each do |scenario|
        observed = rails_doc.fetch("scenarios").find { |row| row["id"] == scenario["id"] }
        if observed.nil?
          errors << "#{scenario['id']}: missing from replay"
          next
        end
        if observed["exception"]
          errors << "#{scenario['id']}: unexpected exception #{observed['exception'].inspect}"
        end
        if scenario.key?("expected_status") && observed["status"] != scenario["expected_status"]
          errors << "#{scenario['id']}: expected status #{scenario['expected_status']}, observed #{observed['status']}"
        end
      end
      errors
    end

    def resolve_rails_ruby(explicit)
      return explicit if explicit
      return ENV["RAILS_REPLAY_RUBY_BIN"] unless ENV["RAILS_REPLAY_RUBY_BIN"].to_s.empty?
      return ENV["RAILS_RUBY_BIN"] unless ENV["RAILS_RUBY_BIN"].to_s.empty?

      RailsRubyBin.resolve(ENGINE_ROOT)
    end

    def resolve_quint(explicit)
      candidates = []
      candidates << explicit if explicit
      candidates << ENV["QUINT_BIN"] unless ENV["QUINT_BIN"].to_s.empty?
      candidates << File.join(ENGINE_ROOT, "tools/quint/node_modules/.bin/quint.cmd") if Gem.win_platform?
      candidates << File.join(ENGINE_ROOT, "tools/quint/node_modules/.bin/quint")
      candidates << "quint"
      candidates.each do |candidate|
        if candidate.include?(File::SEPARATOR) || candidate.include?("/")
          return candidate if File.file?(candidate)
        else
          out, _err, status = Open3.capture3(candidate, "--version")
          return candidate if status.success? && !out.strip.empty?
        end
      rescue Errno::ENOENT
        next
      end
      nil
    end

    def rails_child_environment(rails_ruby_bin, plan)
      environment = ENV.to_h
      %w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each { |name| environment.delete(name) }
      gemfile = File.expand_path(plan.dig("rails", "gemfile"), ENGINE_ROOT)
      environment["BUNDLE_GEMFILE"] = gemfile
      ruby_dir = File.dirname(rails_ruby_bin)
      environment["PATH"] = "#{ruby_dir}#{File::PATH_SEPARATOR}#{environment['PATH']}"
      environment
    end

    def rails_bundle_ready?(ruby_bin, plan)
      return { ready: false, reason: "ruby executable not found" } unless ruby_bin && File.file?(ruby_bin)
      env = rails_child_environment(ruby_bin, plan)
      stdout, stderr, status = Open3.capture3(env, ruby_bin, "-S", "bundle", "check", chdir: ENGINE_ROOT)
      if status.success?
        { ready: true }
      else
        text = "#{stdout}\n#{stderr}".lines.first(8).join.strip
        { ready: false, reason: "bundle check failed: #{sanitize_argument(text)[0, 300]}" }
      end
    rescue Errno::ENOENT => error
      { ready: false, reason: "#{error.class}: #{error.message}" }
    end

    def run_rails_replay(ruby_bin, app_root, scenarios_path, output_path, db_path:, env:, timeout:)
      command_env = env.merge("RF03_DATABASE_PATH" => db_path)
      capture_command(
        [ruby_bin, RAILS_RUNNER, "--app-root", app_root, "--scenarios", scenarios_path, "--output", output_path],
        chdir: ENGINE_ROOT, env: command_env, timeout: timeout
      )
    end

    def cross_check_lean_crubs(lean_oracle, runtime_doc, jobs_candidates)
      mismatches = []
      per_candidate = {}
      jobs_candidates.each do |candidate|
        function = candidate.fetch("function_name")
        lean_rows = Array(lean_oracle[function])
        lean_by_input = lean_rows.to_h { |row| [JSON.generate(row.fetch("input").sort.to_h), row.fetch("result")] }
        runtime_entry = runtime_doc.fetch("candidates").find { |entry| entry["function_name"] == function }
        boundary_rows = runtime_entry.fetch("boundary_results")
        runtime_domain_size = runtime_entry.fetch("domain_size")
        per_candidate[function] = {
          "lean_rows" => lean_rows.length,
          "runtime_domain_size" => runtime_domain_size,
          "boundary_rows" => boundary_rows.length
        }
        mismatches << "#{function}: Lean row count #{lean_rows.length} differs from CRuby domain size #{runtime_domain_size}" if lean_rows.length != runtime_domain_size
        boundary_rows.each do |row|
          key = JSON.generate(row.fetch("input").sort.to_h)
          if !lean_by_input.key?(key)
            mismatches << "#{function}: boundary input missing from Lean oracle #{row['input'].inspect}"
          elsif lean_by_input[key] != row.fetch("expected")
            mismatches << "#{function}: Lean oracle #{lean_by_input[key]} differs from independent boundary #{row['expected']} at #{row['input'].inspect}"
          end
        end
        true_count = lean_rows.count { |row| row["result"] == true }
        false_count = lean_rows.count { |row| row["result"] == false }
        if true_count != candidate.fetch("expected_true_count") || false_count != candidate.fetch("expected_false_count")
          mismatches << "#{function}: Lean counts true=#{true_count} false=#{false_count} differ from contract"
        end
      end
      { "passed" => mismatches.empty?, "mismatches" => mismatches, "per_candidate" => per_candidate }
    end

    def collect_tool_versions(runtime_ruby, rails_ruby, quint_bin)
      versions = {}
      versions["runtime_ruby"] = (capture_command([runtime_ruby || ENV["RUNTIME_RUBY_BIN"] || RbConfig.ruby, "-v"], chdir: ENGINE_ROOT, timeout: 15)["stdout"]).strip
      versions["lean"] = (capture_command(["lake", "--version"], chdir: ENGINE_ROOT, timeout: 30)["stdout"]).strip
      versions["node"] = (capture_command(["node", "--version"], chdir: ENGINE_ROOT, timeout: 15)["stdout"]).strip
      quint = resolve_quint(quint_bin)
      versions["quint"] = (capture_command([quint, "--version"], chdir: ENGINE_ROOT, timeout: 30)["stdout"]).strip if quint
      rails = resolve_rails_ruby(rails_ruby)
      if rails && File.file?(rails)
        versions["rails_ruby"] = (capture_command([rails, "-v"], chdir: ENGINE_ROOT, timeout: 15)["stdout"]).strip
      end
      versions
    end

    def build_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples,
                       findings, governance, status, reason, extra, started, clock)
      document = base_doc.merge(
        "status" => status,
        "reason" => reason,
        "commands" => commands,
        "input_artifact_hashes" => input_hashes.sort.to_h,
        "output_artifact_hashes" => output_hashes.sort.to_h,
        "counterexamples" => counterexamples,
        "findings" => findings,
        "governance" => governance,
        "native_observations" => base_doc.fetch("native_observations", {}).merge(extra)
      )
      document["tool"]["duration_seconds"] = (Time.now - started).round(4)
      document["finished_at"] = Time.now.utc.iso8601
      document["started_at"] = started.utc.iso8601
      redact_workspace_paths(document, workspace)
    end

    def blocked_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples,
                         findings, governance, reason, started, clock, cleanup_workspace, status = "blocked")
      document = build_document(
        base_doc, workspace, commands, input_hashes, output_hashes, counterexamples,
        findings, governance, status, reason, { "block" => reason }, started, clock
      )
      finalize_document(document, cleanup_workspace, workspace)
    end

    def failed_document(base_doc, workspace, commands, input_hashes, output_hashes, counterexamples,
                        findings, governance, reason, extra, started, clock, cleanup_workspace)
      document = build_document(
        base_doc, workspace, commands, input_hashes, output_hashes, counterexamples,
        findings, governance, "failed", reason, extra, started, clock
      )
      finalize_document(document, cleanup_workspace, workspace)
    end

    def finalize_document(document, cleanup_workspace, workspace)
      document["tool"]["duration_seconds"] ||= 0.0
      begin
        Validation.extraction_equivalence!(document)
      rescue ArgumentError => error
        # Keep the artifact honest if validation fails during early return paths.
        document["validation_error"] = error.message
      end
      if cleanup_workspace
        FileUtils.rm_rf(workspace)
      end
      document
    end
  end
end
