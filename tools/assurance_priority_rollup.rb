# frozen_string_literal: true

require "digest"
require "json"
require "pathname"
require "set"
require_relative "assurance_priority_observe"

module RailsFormal
  # Read-only, unauthenticated validation and grouping of all priority observations.
  module AssurancePriorityRollup
    module_function

    O = AssurancePriorityObserve
    P = AssuranceProposalReview
    R = AssuranceProposalRun
    OBSERVATION_FIELDS = %w[
      argv authority checkout_head command command_id counts criterion_ids environment_overrides execution
      failure_reason hashes input_state_sha256 kind status stderr_sha256 stdout_sha256 exit_code
    ].sort.freeze
    HASH_FIELDS = %w[
      additional_input_sha256 command_source_sha256 draft_sha256 environment_sha256 proposal_sha256
      snapshot_file_sha256 snapshot_semantic_sha256 tool_sha256
    ].sort.freeze
    AUTHORITY = { "normative_approved" => false, "attestation" => false,
                  "promotion_allowed" => false, "close_allowed" => false }.freeze
    SHA256 = /\A[0-9a-f]{64}\z/
    HEAD = /\A[0-9a-f]{40}\z/
    EMPTY_SHA256 = Digest::SHA256.hexdigest("").freeze

    def reject_duplicate_json_keys!(json)
      scopes = []
      index = 0
      while index < json.length
        char = json[index]
        if char == '"'
          finish = index + 1
          escaped = false
          while finish < json.length
            current = json[finish]
            if escaped
              escaped = false
            elsif current == "\\"
              escaped = true
            elsif current == '"'
              break
            end
            finish += 1
          end
          token_end = [finish + 1, json.length].min
          following = token_end
          following += 1 while following < json.length && json[following].match?(/\s/)
          if json[following] == ":" && !scopes.empty?
            key = JSON.parse(json[index...token_end])
            keys = scopes.last
            raise ArgumentError, "duplicate JSON key #{key.inspect}" if keys.include?(key)

            keys.add(key)
          end
          index = token_end
          next
        elsif char == "{"
          scopes << Set.new
        elsif char == "}"
          scopes.pop
        end
        index += 1
      end
      true
    end

    def regular_file!(path, label)
      expanded = File.expand_path(path)
      raise ArgumentError, "#{label} is a symlink" if File.symlink?(expanded)
      raise ArgumentError, "#{label} is not a regular file" unless File.file?(expanded)
      raise ArgumentError, "#{label} resolves through a link" unless O.same_path?(File.realpath(expanded), expanded)

      expanded
    end

    def absolute_path_with_relative_tail?(path, relative)
      return false unless path.is_a?(String)

      normalized = path.tr("\\", "/")
      suffix = "/#{relative.tr('\\', '/')}"
      return false unless normalized.end_with?(suffix)

      root = normalized[0...-suffix.length]
      root.match?(%r{\A(?:[A-Za-z]:/|/|//)[^\0]*\z}) && !root.end_with?(".", "..")
    end

    def expected_command_shape!(command_id, observation, command, source_path)
      argv = observation.fetch("argv")
      if command_id == "rf36_real_rails_d11"
        expected_argv = ["bundle", "exec", "ruby", "rails_example/test/active_record_request_test.rb"]
        raise ArgumentError, "D11 argv mismatch" unless argv == expected_argv
        environment = observation.fetch("environment_overrides")
        gemfile = environment["BUNDLE_GEMFILE"]
        unless environment.keys.sort == %w[BUNDLE_GEMFILE RUBYLIB RUBYOPT] &&
               environment["RUBYLIB"].nil? && environment["RUBYOPT"].nil? &&
               absolute_path_with_relative_tail?(gemfile, "rails_example/Gemfile")
          raise ArgumentError, "D11 Gemfile binding mismatch"
        end
        return
      end

      match = command.match(/\Aruby (test\/[A-Za-z0-9_]+_test\.rb) --seed ([1-9][0-9]*)\z/)
      raise ArgumentError, "priority command shape is not standard Ruby Minitest" unless match
      relative = match[1]
      argv = observation.fetch("argv")
      ruby_path = argv[0]
      normalized_ruby = ruby_path.is_a?(String) ? ruby_path.tr("\\", "/") : ""
      absolute_ruby = normalized_ruby.match?(%r{\A(?:[A-Za-z]:/|/|//)})
      ruby_name = normalized_ruby.split("/").last.to_s
      unless argv.size == 4 && absolute_ruby && ruby_name.match?(/\Aruby(?:\.exe)?\z/i) &&
             absolute_path_with_relative_tail?(argv[1], relative) && argv[2] == "--seed" && argv[3] == match[2]
        raise ArgumentError, "priority argv mismatch"
      end
      environment = observation.fetch("environment_overrides")
      raise ArgumentError, "unexpected priority environment overrides" unless
        environment.keys.sort == %w[RUBYLIB RUBYOPT] && environment["RUBYLIB"].nil? && environment["RUBYOPT"].nil?
      raise ArgumentError, "priority source is outside expected command" unless File.file?(source_path)
    end

    def expected_criterion_ids(command_id, priority, drafts, source_path)
      O.fixed_contract_bindings(command_id, priority, drafts, source_path)
    end

    def tracked_text_hashes(path)
      bytes = File.binread(path)
      lf = bytes.gsub(/\r\n?/, "\n")
      crlf = lf.gsub("\n", "\r\n")
      [bytes, lf, crlf].uniq.map { |candidate| Digest::SHA256.hexdigest(candidate) }.to_set
    end

    def tracked_text_hash_matches?(path, observed_hash)
      observed_hash.is_a?(String) && tracked_text_hashes(path).include?(observed_hash)
    end

    def observation_counts!(command_id, counts)
      if command_id == "rf36_real_rails_d11"
        expected = { "create_cases" => 168, "approval_cases" => 63, "lean_cases" => 294 }
        unless counts.is_a?(Hash) && counts.keys.sort == expected.keys.sort &&
               counts.all? { |key, value| value.instance_of?(Integer) && value.eql?(expected.fetch(key)) }
          raise ArgumentError, "D11 counts must be exact integers"
        end
      else
        keys = %w[assertions errors failures runs skips]
        unless counts.is_a?(Hash) && counts.keys.sort == keys &&
               counts.values.all? { |value| value.instance_of?(Integer) && value >= 0 } &&
               counts.fetch("runs").positive? && counts.fetch("assertions").positive? &&
               counts.fetch("failures").zero? && counts.fetch("errors").zero? && counts.fetch("skips").zero?
          raise ArgumentError, "priority Minitest counts are empty or nonpassing"
        end
      end
      true
    end

    def validate_observation!(observation, command_id, context)
      raise ArgumentError, "observation has unknown fields for #{command_id}" unless
        observation.is_a?(Hash) && observation.keys.sort == OBSERVATION_FIELDS
      command = O::COMMANDS.fetch(command_id)
      source_path = context.fetch(:sources).fetch(command_id)
      hashes = observation.fetch("hashes")
      raise ArgumentError, "observation hash fields mismatch for #{command_id}" unless
        hashes.is_a?(Hash) && hashes.keys.sort == HASH_FIELDS
      raise ArgumentError, "observation identity mismatch for #{command_id}" unless
        observation.fetch("kind") == "priority_command_execution_observation" &&
        observation.fetch("command_id") == command_id && observation.fetch("command") == command &&
        observation.fetch("checkout_head") == context.fetch(:head) && HEAD.match?(observation.fetch("checkout_head")) &&
        observation.fetch("status") == "passed" && observation.fetch("failure_reason").nil? &&
        observation.fetch("execution") == "local_observation_only" &&
        observation.fetch("authority").eql?(AUTHORITY) && observation.fetch("exit_code").eql?(0)
      expected_criteria = expected_criterion_ids(command_id, context.fetch(:priority), context.fetch(:drafts), source_path)
      raise ArgumentError, "observation criterion binding mismatch for #{command_id}" unless
        observation.fetch("criterion_ids") == expected_criteria
      expected_command_shape!(command_id, observation, command, source_path)

      raise ArgumentError, "stale observation snapshot_file_sha256 for #{command_id}" unless
        hashes.fetch("snapshot_file_sha256") == context.fetch(:snapshot_file_sha256)
      raise ArgumentError, "stale observation snapshot_semantic_sha256 for #{command_id}" unless
        hashes.fetch("snapshot_semantic_sha256") == context.fetch(:snapshot_semantic_sha256)
      source_hash_paths = {
        "proposal_sha256" => context.fetch(:proposal_path),
        "draft_sha256" => context.fetch(:draft_path),
        "command_source_sha256" => source_path,
        "tool_sha256" => File.join(O.repository_root, "tools/assurance_priority_observe.rb")
      }
      source_hash_paths.each do |key, path|
        raise ArgumentError, "stale observation #{key} for #{command_id}" unless
          tracked_text_hash_matches?(path, hashes.fetch(key))
      end
      expected_additional_paths = O.command_source_inputs(command_id, source_path).keys.reject { |path| path == source_path }
      expected_additional = expected_additional_paths.to_h do |path|
        relative = Pathname.new(path).relative_path_from(Pathname.new(O.repository_root)).to_s.tr("\\", "/")
        [relative, path]
      end
      observed_additional = hashes.fetch("additional_input_sha256")
      unless observed_additional.is_a?(Hash) && observed_additional.keys.sort == expected_additional.keys.sort &&
             expected_additional.all? { |relative, path| tracked_text_hash_matches?(path, observed_additional.fetch(relative)) }
        raise ArgumentError, "stale observation additional_input_sha256 for #{command_id}"
      end
      unless SHA256.match?(hashes.fetch("environment_sha256")) &&
             [observation.fetch("stdout_sha256"), observation.fetch("stderr_sha256")].all? do |value|
               value.is_a?(String) && SHA256.match?(value)
             end
        raise ArgumentError, "invalid observation output or environment digest for #{command_id}"
      end
      unless command_id == "rf36_real_rails_d11" || observation.fetch("stderr_sha256") == EMPTY_SHA256
        raise ArgumentError, "unexpected stderr digest for #{command_id}"
      end
      observation_counts!(command_id, observation.fetch("counts"))

      input = { "checkout_head" => context.fetch(:head), "command_id" => command_id,
                "command" => command, "argv" => observation.fetch("argv"), "hashes" => hashes }
      expected_input_sha = Digest::SHA256.hexdigest(JSON.generate(input))
      raise ArgumentError, "observation input-state digest mismatch for #{command_id}" unless
        observation.fetch("input_state_sha256") == expected_input_sha
      true
    rescue KeyError, TypeError, NoMethodError => error
      raise ArgumentError, "invalid observation for #{command_id}: #{error.message}"
    end

    def read_observation_set!(directory)
      root = File.expand_path(directory)
      raise ArgumentError, "observation directory is a symlink" if File.symlink?(root)
      raise ArgumentError, "observation directory does not exist" unless File.directory?(root)
      raise ArgumentError, "observation directory resolves through a link" unless O.same_path?(File.realpath(root), root)

      expected = O::COMMANDS.keys.map { |id| "#{id}.json" }.sort
      actual = Dir.children(root).sort
      missing = expected - actual
      extra = actual - expected
      unless missing.empty? && extra.empty?
        raise ArgumentError, "observation set mismatch; missing=#{missing.join(',')}; extra=#{extra.join(',')}"
      end

      seen = Set.new
      O::COMMANDS.keys.to_h do |command_id|
        path = regular_file!(File.join(root, "#{command_id}.json"), "observation #{command_id}")
        bytes = File.binread(path)
        reject_duplicate_json_keys!(bytes)
        observation = JSON.parse(bytes)
        raise ArgumentError, "observation root must be an object for #{command_id}" unless observation.is_a?(Hash)
        observation_id = observation.fetch("command_id")
        raise ArgumentError, "duplicate observation command ID #{observation_id}" unless seen.add?(observation_id)
        raise ArgumentError, "observation filename/ID mismatch for #{command_id}" unless observation_id == command_id

        [command_id, observation]
      rescue JSON::ParserError, ArgumentError => error
        raise ArgumentError, "invalid observation JSON #{command_id}: #{error.message}"
      end
    end

    def run(snapshot_path, observation_directory)
      head = R.clean_head!
      snapshot_path, snapshot_bytes, snapshot = O.read_bound_snapshot(snapshot_path)
      snapshot_file_sha = Digest::SHA256.hexdigest(snapshot_bytes)
      plans = P.plans
      priority = plans.fetch("priority")
      P.validate_priority_contracts!(priority)
      review = P.bindings(snapshot)
      P.validate_priority_proposals_against_snapshot!(review, priority)
      scope = P.compare(review, plans, P.baseline)
      raise ArgumentError, "priority proposal scope drift: #{scope.fetch(:drift).inspect}" unless scope.fetch(:drift).empty?
      raise ArgumentError, "snapshot checkout head mismatch" unless scope.fetch(:checkout_head) == head
      drafts = plans.fetch("priority_drafts")
      P.validate_priority_criterion_contract_drafts!(drafts, priority)

      proposal_path = regular_file!(File.join(P::R::ROOT, "priority_contract_proposals.json"), "priority proposal")
      draft_path = regular_file!(File.join(P::R::ROOT, "priority_criterion_contract_drafts.json"), "priority contract drafts")
      context = {
        head: head, priority: priority, drafts: drafts,
        snapshot_file_sha256: snapshot_file_sha,
        snapshot_semantic_sha256: scope.fetch(:snapshot_sha256),
        proposal_sha256: Digest::SHA256.file(proposal_path).hexdigest,
        draft_sha256: Digest::SHA256.file(draft_path).hexdigest,
        proposal_path: proposal_path, draft_path: draft_path,
        sources: O::COMMANDS.keys.to_h { |id| [id, O.parse_command!(id)[2]] }
      }
      observations = read_observation_set!(observation_directory)
      observations.each { |id, observation| validate_observation!(observation, id, context) }
      raise ArgumentError, "checkout changed during priority rollup" unless R.clean_head! == head
      raise ArgumentError, "snapshot changed during priority rollup" unless
        Digest::SHA256.file(snapshot_path).hexdigest == snapshot_file_sha

      criteria = P::PRIORITY_CONTRACT_CHECKS.keys.sort.map do |criterion_id|
        command_ids = P::PRIORITY_CONTRACT_CHECKS.fetch(criterion_id)
        { "criterion_id" => criterion_id, "command_ids" => command_ids,
          "observations" => command_ids.map do |id|
            observation = observations.fetch(id)
            { "command_id" => id, "status" => observation.fetch("status"),
              "counts" => observation.fetch("counts"), "stdout_sha256" => observation.fetch("stdout_sha256"),
              "stderr_sha256" => observation.fetch("stderr_sha256") }
          end,
          "rollup_status" => "all_required_local_observations_present" }
      end
      {
        "kind" => "priority_criterion_observation_rollup",
        "checkout_head" => head,
        "snapshot_file_sha256" => snapshot_file_sha,
        "snapshot_semantic_sha256" => scope.fetch(:snapshot_sha256),
        "proposal_sha256" => context.fetch(:proposal_sha256),
        "draft_sha256" => context.fetch(:draft_sha256),
        "observation_count" => observations.size,
        "criterion_count" => criteria.size,
        "criteria" => criteria,
        "status" => "complete_local_observations",
        "execution" => "read_only_unauthenticated_rollup",
        "authority" => AUTHORITY,
        "limits" => [
          "Observation JSON is not authenticated and does not prove who ran a command or that reported output bytes were produced by that command.",
          "This rollup checks file hashes, source bindings, counts and scope only; it does not approve, promote or close a criterion."
        ]
      }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    unless ARGV.size == 2
      raise ArgumentError, "Usage: ruby tools/assurance_priority_rollup.rb SNAPSHOT.json OBSERVATIONS_DIR"
    end
    result = RailsFormal::AssurancePriorityRollup.run(ARGV.fetch(0), ARGV.fetch(1))
    puts JSON.pretty_generate(result)
    exit 0
  rescue ArgumentError, KeyError, TypeError, SystemCallError, JSON::ParserError => error
    warn "priority rollup: #{error.message}"
    exit 2
  end
end
