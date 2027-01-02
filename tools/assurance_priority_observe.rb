# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "pathname"
require "rbconfig"
require_relative "assurance_proposal_run"

module RailsFormal
  # Executes exactly one fixed priority proposal command as a local observation.
  module AssurancePriorityObserve
    module_function

    R = AssuranceProposalRun
    P = AssuranceProposalReview
    COMMANDS = P::PRIORITY_CONTRACT_COMMANDS
    ENVIRONMENT_KEYS = %w[
      BUNDLE_APP_CONFIG BUNDLE_DEPLOYMENT BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM BUNDLE_GEMFILE
      BUNDLE_PATH BUNDLE_WITHOUT GEM_HOME GEM_PATH LEAN_BIN QUINT_BIN RAILS_REPLAY_TIMEOUT_SECONDS
      RUBYLIB RUBYOPT Z3_BIN
    ].freeze

    def repository_root
      R.repository_root
    end

    def same_path?(actual, expected)
      P.same_canonical_path?(actual, expected)
    end

    def regular_file!(path, label, tracked: false)
      expanded = File.expand_path(path)
      raise ArgumentError, "#{label} is a symlink" if File.symlink?(expanded)
      raise ArgumentError, "#{label} is not a regular file" unless File.file?(expanded)

      real = File.realpath(expanded)
      raise ArgumentError, "#{label} resolves through a link" unless same_path?(real, expanded)
      if tracked
        relative = Pathname.new(expanded).relative_path_from(Pathname.new(repository_root)).to_s.tr("\\", "/")
        unless relative != ".." && !relative.start_with?("../") &&
               R.git("ls-files", "--error-unmatch", "--", relative) == relative
          raise ArgumentError, "#{label} is not tracked by this checkout"
        end
      end
      expanded
    end

    def parse_command!(command_id)
      command = COMMANDS.fetch(command_id) { raise ArgumentError, "unknown priority command ID #{command_id.inspect}" }
      if command_id == "rf36_real_rails_d11"
        relative = "rails_example/test/active_record_request_test.rb"
        path = regular_file!(File.join(repository_root, relative), "priority command source", tracked: true)
        expected = "bundle exec ruby #{relative}"
        raise ArgumentError, "priority command catalog mismatch" unless command == expected

        return [command, ["bundle", "exec", "ruby", relative], path]
      end

      match = command.match(/\Aruby (test\/[A-Za-z0-9_]+_test\.rb) --seed ([1-9][0-9]*)\z/)
      raise ArgumentError, "unsafe fixed priority command #{command_id}" unless match

      relative = match[1]
      path = regular_file!(File.join(repository_root, relative), "priority command source", tracked: true)
      [command, [RbConfig.ruby, path, "--seed", match[2]], path]
    end

    def environment_overrides(command_id)
      overrides = { "RUBYOPT" => nil, "RUBYLIB" => nil }
      if command_id == "rf36_real_rails_d11"
        gemfile = regular_file!(File.join(repository_root, "rails_example/Gemfile"), "trusted Rails Gemfile", tracked: true)
        overrides["BUNDLE_GEMFILE"] = gemfile
      end
      overrides
    end

    def environment_digest(overrides)
      values = ENVIRONMENT_KEYS.to_h { |key| [key, overrides.fetch(key, ENV[key])] }
      values["PATH_sha256"] = Digest::SHA256.hexdigest(ENV.fetch("PATH", ""))
      values["ruby_path"] = RbConfig.ruby
      values["ruby_version"] = RUBY_VERSION
      Digest::SHA256.hexdigest(JSON.generate(values))
    end

    def summarize_capture(stdout, stderr:, exit_code:, command_id: nil)
      if command_id == "rf36_real_rails_d11"
        expected = "ACTIVE RECORD RAILS D03 FINITE CASES PASSED (create=168, approval=63, lean=294, " \
                   "missing-index and missing-FK controls)."
        counts = { "create_cases" => 168, "approval_cases" => 63, "lean_cases" => 294 }
        lines = stdout.lines.map(&:chomp)
        markers = lines.select { |line| line.start_with?("ACTIVE RECORD RAILS D03 FINITE CASES") }
        reason = if exit_code != 0
                   "nonzero_exit"
                 elsif stderr.match?(/\b(?:error|exception|fatal|failed|failure)\b/i)
                   "stderr_error"
                 elsif markers != [expected] || lines.last != expected
                   "d11_output_mismatch"
                 end
        return { "counts" => reason ? nil : counts, "failure_reason" => reason,
                 "status" => reason.nil? ? "passed" : "rejected" }
      end

      counts, parse_issue = R.parse_summary(stdout, key: "priority command")
      failure_reason = if exit_code != 0
                         "nonzero_exit"
                       elsif !stderr.empty?
                         "stderr_not_empty"
                       elsif parse_issue
                         parse_issue
                       elsif counts.values_at("failures", "errors", "skips").any?(&:positive?)
                         counts.fetch("failures").positive? ? "failures" :
                           counts.fetch("errors").positive? ? "errors" : "skips"
                       end
      { "counts" => counts, "failure_reason" => failure_reason,
        "status" => failure_reason.nil? ? "passed" : "rejected" }
    end

    def command_source_inputs(command_id, source_path)
      inputs = { source_path => Digest::SHA256.file(source_path).hexdigest }
      if command_id == "rf36_real_rails_d11"
        %w[rails_example/Gemfile rails_example/Gemfile.lock].each do |relative|
          path = regular_file!(File.join(repository_root, relative), "trusted Rails dependency input", tracked: true)
          inputs[path] = Digest::SHA256.file(path).hexdigest
        end
      end
      inputs
    end

    def fixed_contract_bindings(command_id, plan, drafts, source_path)
      command = COMMANDS.fetch(command_id)
      source_input = Pathname.new(source_path).relative_path_from(Pathname.new(repository_root)).to_s.tr("\\", "/")
      criteria = plan.fetch("issues").values.flat_map do |issue|
        issue.fetch("criteria").filter_map do |criterion_id, contract|
          next unless contract.fetch("checks").include?(command_id)

          draft = drafts.fetch("contracts").fetch(criterion_id)
          expected = draft.fetch("expected_executions").any? do |execution|
            execution.fetch("command") == command && execution.fetch("input") == source_input
          end
          raise ArgumentError, "priority draft omits command #{command_id} for #{criterion_id}" unless expected

          criterion_id
        end
      end.sort
      raise ArgumentError, "command ID is not required by a priority draft" if criteria.empty?

      criteria
    end

    def read_bound_snapshot(path)
      expanded = regular_file!(path, "snapshot input")
      bytes = File.binread(expanded)
      snapshot = JSON.parse(bytes, allow_duplicate_key: false)
      raise ArgumentError, "snapshot input must be an object" unless snapshot.is_a?(Hash)

      [expanded, bytes, snapshot]
    rescue JSON::ParserError => error
      raise ArgumentError, "invalid snapshot JSON: #{error.message}"
    end

    def run(snapshot_path, command_id)
      raise ArgumentError, "command ID must be a string" unless command_id.is_a?(String)

      fixed_command, argv, source_path = parse_command!(command_id)
      before_head = R.clean_head!
      snapshot_path, snapshot_bytes, snapshot = read_bound_snapshot(snapshot_path)
      snapshot_sha256 = Digest::SHA256.hexdigest(snapshot_bytes)
      plans = P.plans
      priority = plans.fetch("priority")
      P.validate_priority_contracts!(priority)
      review = P.bindings(snapshot)
      P.validate_priority_proposals_against_snapshot!(review, priority)
      scope = P.compare(review, plans, P.baseline)
      raise ArgumentError, "priority proposal scope drift: #{scope.fetch(:drift).inspect}" unless scope.fetch(:drift).empty?
      raise ArgumentError, "priority proposal checkout head mismatch" unless scope.fetch(:checkout_head) == before_head

      drafts = plans.fetch("priority_drafts")
      P.validate_priority_criterion_contract_drafts!(drafts, priority)
      criteria = fixed_contract_bindings(command_id, priority, drafts, source_path)

      proposal_path = regular_file!(File.join(P::R::ROOT, "priority_contract_proposals.json"),
                                    "priority proposal", tracked: true)
      draft_path = regular_file!(File.join(P::R::ROOT, "priority_criterion_contract_drafts.json"),
                                 "priority draft", tracked: true)
      source_path = regular_file!(source_path, "priority command source", tracked: true)
      tool_path = regular_file!(__FILE__, "priority observation tool", tracked: true)
      environment = environment_overrides(command_id)
      source_inputs = command_source_inputs(command_id, source_path)
      hashes = {
        "snapshot_file_sha256" => snapshot_sha256,
        "snapshot_semantic_sha256" => scope.fetch(:snapshot_sha256),
        "proposal_sha256" => Digest::SHA256.file(proposal_path).hexdigest,
        "draft_sha256" => Digest::SHA256.file(draft_path).hexdigest,
        "command_source_sha256" => Digest::SHA256.file(source_path).hexdigest,
        "tool_sha256" => Digest::SHA256.file(tool_path).hexdigest,
        "environment_sha256" => environment_digest(environment),
        "additional_input_sha256" => source_inputs.reject { |path, _| path == source_path }
                                             .transform_keys { |path| Pathname.new(path).relative_path_from(Pathname.new(repository_root)).to_s.tr("\\", "/") }
      }
      input_state = {
        "checkout_head" => before_head, "command_id" => command_id, "command" => fixed_command,
        "argv" => argv, "hashes" => hashes
      }
      input_state_sha256 = Digest::SHA256.hexdigest(JSON.generate(input_state))

      captured = capture_priority_command(command_id, fixed_command, argv, source_path, environment)
      unless captured.fetch("source_test_sha256") == hashes.fetch("command_source_sha256")
        raise ArgumentError, "command source changed during priority command"
      end
      after_head = R.clean_head!
      raise ArgumentError, "checkout changed during priority command" unless after_head == before_head
      regular_file!(snapshot_path, "snapshot input")
      raise ArgumentError, "snapshot input changed during priority command" unless
        Digest::SHA256.file(snapshot_path).hexdigest == hashes.fetch("snapshot_file_sha256")
      source_inputs.each do |path, expected|
        raise ArgumentError, "priority input changed during command: #{File.basename(path)}" unless
          Digest::SHA256.file(path).hexdigest == expected
      end
      {
        proposal_path => hashes.fetch("proposal_sha256"), draft_path => hashes.fetch("draft_sha256"),
        tool_path => hashes.fetch("tool_sha256")
      }.each do |path, expected|
        raise ArgumentError, "priority input changed during command: #{File.basename(path)}" unless
          Digest::SHA256.file(path).hexdigest == expected
      end

      {
        "kind" => "priority_command_execution_observation",
        "command_id" => command_id, "command" => fixed_command, "argv" => argv,
        "environment_overrides" => environment,
        "criterion_ids" => criteria, "checkout_head" => before_head,
        "hashes" => hashes, "input_state_sha256" => input_state_sha256,
        "exit_code" => captured.fetch("exit_code"), "counts" => captured.fetch("counts"),
        "stdout_sha256" => captured.fetch("stdout_sha256"),
        "stderr_sha256" => captured.fetch("stderr_sha256"),
        "status" => captured.fetch("status"), "failure_reason" => captured.fetch("failure_reason"),
        "execution" => "local_observation_only",
        "authority" => { "normative_approved" => false, "attestation" => false,
                          "promotion_allowed" => false, "close_allowed" => false }
      }
    end

    def capture_priority_command(command_id, command, argv, source_path, environment = {})
      stdout, stderr, status = Open3.capture3(RailsFormal::CheckoutGit::ENVIRONMENT.merge(environment), *argv,
                                               chdir: repository_root)
      summary = summarize_capture(stdout, stderr: stderr, exit_code: status.exitstatus,
                                  command_id: command_id)
      {
        "command_id" => command_id, "command" => command, "argv" => argv,
        "environment_overrides" => environment,
        "exit_code" => status.exitstatus, "counts" => summary.fetch("counts"),
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
        "source_test_sha256" => Digest::SHA256.file(source_path).hexdigest,
        "status" => summary.fetch("status"), "failure_reason" => summary.fetch("failure_reason")
      }
    rescue SystemCallError => error
      {
        "command_id" => command_id, "command" => command, "argv" => argv,
        "exit_code" => nil, "counts" => nil, "stdout_sha256" => nil, "stderr_sha256" => nil,
        "source_test_sha256" => File.file?(source_path) ? Digest::SHA256.file(source_path).hexdigest : nil,
        "status" => "rejected", "failure_reason" => "spawn_error: #{error.class}"
      }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    unless ARGV.size == 2
      raise ArgumentError, "Usage: ruby tools/assurance_priority_observe.rb SNAPSHOT COMMAND_ID"
    end
    result = RailsFormal::AssurancePriorityObserve.run(ARGV.fetch(0), ARGV.fetch(1))
    puts JSON.pretty_generate(result)
    exit(result.fetch("status") == "passed" ? 0 : 1)
  rescue ArgumentError, KeyError, TypeError, SystemCallError, JSON::ParserError => error
    warn "priority observation: #{error.message}"
    exit 2
  end
end
