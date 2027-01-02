# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require "open3"
require "pathname"
require "rbconfig"
require "timeout"
require "tmpdir"
require_relative "assurance_scope_review"
require_relative "../lib/rails_formal/checkout_git"

module RailsFormal
  module Usap36U2Evidence
    extend self
    ROOT = File.expand_path("..", __dir__)
    PACKET_PATH = "rails_formal/assurance/reviews/rf33_rf36_u2_183163cb.json"
    PACKET = File.join(ROOT, PACKET_PATH)
    SNAPSHOT = File.join(ROOT, "rails_formal/assurance/github_issue_state.json")
    ARTIFACTS = %w[
      test/rf36_lean_test.rb test/rf36_native_test.rb test/rf36_native_cli_test.rb
      test/rf36_shared_error_test.rb test/fixtures/rf36/NeutralPolicy.lean
      test/fixtures/rf36/LeaveEffects.lean test/fixtures/rf36/independent_expectation.json
      Rails/LeaveApproval.lean Rails/LeaveApprovalRefinement.lean
      test/fixtures/rf36/reference.rs lib/rails_formal/native_leave_replay.rb
      test/rf36_quint_policy_test.rb tools/rf36_quint_evaluator.cjs
      test/fixtures/rf36/neutral_policy.rb test/fixtures/rf36/neutral_policy_test.rb
      test/fixtures/rf36/RailsD03.lean test/fixtures/rf36/leave_policy.qnt test/fixtures/rf36/approval.policy
      test/fixtures/rf36/rails_probe.rb test/fixtures/rf36/run_pbt.rb
      test/fixtures/rf36/run_rspec.rb test/fixtures/rf36/policy_probe.rb
      test/fixtures/rf36/pbt_contract.json test/fixtures/rf36/find_minimum.rb
      test/fixtures/rf36/trace_calls.rb lib/rails_formal/leave_replay.rb
      lib/rails_formal/leave_rspec_replay.rb lib/rails_formal/verification_portfolio.rb
      lib/rails_formal/policy_expression_backends.rb tools/rails_formal.rb
      tools/verify_rspec_quint.sh tools/verify_rspec_quint_proofs.sh
      tools/quint/package.json tools/quint/package-lock.json
    ].freeze
    U1_ARTIFACTS = %w[
      test/fixtures/rf36/reference.rs lib/rails_formal/native_leave_replay.rb
      test/rf36_quint_policy_test.rb tools/rf36_quint_evaluator.cjs
      test/fixtures/rf36/leave_policy.qnt tools/quint/package.json
      tools/quint/package-lock.json
    ].freeze
    REPLAY_TESTS = [%w[test/rf36_lean_test.rb --seed 36].freeze].freeze
    EXECUTION_INPUTS = %w[
      test/rf36_lean_test.rb test/fixtures/rf36/neutral_policy.rb
      test/fixtures/rf36/independent_expectation.json
      test/fixtures/rf36/NeutralPolicy.lean test/fixtures/rf36/LeaveEffects.lean
      test/fixtures/rf36/RailsD03.lean lean-toolchain tools/usap36_u2_evidence.rb
    ].freeze
    NATIVE_REPLAY_TEST = %w[test/rf36_native_test.rb --seed 36].freeze
    NATIVE_EXECUTION_INPUTS = ([PACKET_PATH] + ARTIFACTS + %w[
      test/fixtures/rf36/REQUIREMENTS.md tools/usap36_u2_evidence.rb lean-toolchain
      tools/rails_ruby_bin.rb tools/rspec_to_quint.rb rails_example/app/effects/rails_effect_contract.rb
      lib/rails_formal/evidence.rb lib/rails_formal/governance.rb lib/rails_formal/validation.rb
      lib/rails_formal/openai_hypothesis_provider.rb lib/rails_formal/gemini_hypothesis_provider.rb
      lib/rails_formal/semantic_preservation.rb lib/rails_formal/hypothesis_checker.rb
      lib/rails_formal/policy_expression.rb lib/rails_formal/policy_expression_typing.rb
      lib/rails_formal/business_rule_inventory.rb lib/rails_formal/extraction_candidates.rb
    ]).uniq.freeze
    NATIVE_MUTANT_WITNESSES = {
      "manager_same_tenant_exact_balance" => %w[manager_same_tenant_exact_balance],
      "other_tenant_manager_denied" => %w[other_tenant_manager_denied],
      "member_same_tenant_denied" => %w[member_same_tenant_denied unknown_role_denied],
      "self_approval_denied" => %w[self_approval_denied]
    }.freeze
    NATIVE_FIELDS = %w[role actor_tenant request_tenant actor_id requester_id total used requested].freeze
    NATIVE_DECISIONS = %w[allow deny invalid].freeze
    TEST_SUMMARY = /^\d+ runs?, \d+ assertions?, \d+ failures?, \d+ errors?, \d+ skips?\s*$/i
    REPLAY_TIMEOUT_SECONDS = 180
    NATIVE_REPLAY_TIMEOUT_SECONDS = 300
    TOOL_VERSION_TIMEOUT_SECONDS = 10
    TIMEOUT_FACTOR_ENV = "RF36_U2_TIMEOUT_FACTOR"

    def git(root, *args)
      out, status = Open3.capture2(RailsFormal::CheckoutGit::ENVIRONMENT,
                                   "git", "-C", root, *args, binmode: true)
      raise ArgumentError, "git #{args.first} failed" unless status.success?

      out.b
    end

    def repo_root(root)
      path = File.expand_path(root)
      actual = git(path, "rev-parse", "--show-toplevel").strip
      raise ArgumentError, "wrong repository checkout" unless File.expand_path(actual) == path

      path
    end

    def issue(snapshot, number)
      matches = snapshot.fetch("issues").select { |item| item.fetch("number") == number }
      raise ArgumentError, "snapshot issue ##{number} missing or duplicated" unless matches.length == 1

      matches.first
    end

    def conditions(snapshot, number)
      record = issue(snapshot, number)
      raise ArgumentError, "issue ##{number} body hash mismatch" unless
        RailsFormal::AssuranceSync.body_sha256(record.fetch("body")) == record.fetch("body_sha256")

      RailsFormal::AssuranceSync.parse_conditions(number, record.fetch("body"))
    end

    def tracked_packet!(root, packet_path)
      absolute = File.expand_path(packet_path, root)
      relative = Pathname.new(absolute).relative_path_from(Pathname.new(root)).to_s.tr("\\", "/")
      raise ArgumentError, "historical packet path mismatch" unless relative == PACKET_PATH
      raise ArgumentError, "historical packet is not tracked at HEAD" unless
        git(root, "ls-files", "--error-unmatch", "--", PACKET_PATH).strip == PACKET_PATH

      head, status = Open3.capture2(RailsFormal::CheckoutGit::ENVIRONMENT,
                                    "git", "-C", root, "show", "HEAD:#{PACKET_PATH}", binmode: true)
      raise ArgumentError, "git show failed" unless status.success?
      live = File.binread(absolute)
      raise ArgumentError, "historical packet modified" unless live == head

      [JSON.parse(head), Digest::SHA256.hexdigest(head)]
    rescue JSON::ParserError => error
      raise ArgumentError, "invalid historical packet: #{error.message}"
    end

    def build(packet_path: PACKET, snapshot_path: SNAPSHOT, root: ROOT, max_snapshot_age_hours: nil)
      root = repo_root(root)
      packet, packet_digest = tracked_packet!(root, packet_path)
      snapshot_bytes = File.binread(snapshot_path)
      snapshot = JSON.parse(snapshot_bytes)
      RailsFormal::AssuranceSync.validate_snapshot!(snapshot, expected_repository_id: packet.fetch("repository_id"), max_age_hours: max_snapshot_age_hours)
      raise ArgumentError, "wrong repository" unless packet.fetch("repository_id") == snapshot.fetch("repository_id")
      current_snapshot_digest = Digest::SHA256.hexdigest(snapshot_bytes)
      historical_snapshot_digest = packet.fetch("snapshot_sha256")
      provenance_matches = historical_snapshot_digest == current_snapshot_digest

      parsed = [36, 84, 161].to_h { |n| [n, conditions(snapshot, n)] }
      ids = parsed.transform_values { |items| items.map { |item| item.fetch("id") } }
      %w[36.U1 36.U2].each { |id| raise ArgumentError, "#36 criterion #{id} missing or duplicated" unless ids.fetch(36).count(id) == 1 }
      (1..9).map { |n| "84.SYNC.C#{n}" }.each do |id|
        raise ArgumentError, "#84 criterion #{id} missing or duplicated" unless ids.fetch(84).count(id) == 1
      end
      current_161_ids = ids.fetch(161)
      required_161_ids = %w[161.USAP.E1 161.USAP.E2 161.G101 161.G102]
      missing_161 = required_161_ids - current_161_ids
      raise ArgumentError, "#161 required criterion IDs missing: #{missing_161.join(', ')}" unless missing_161.empty?

      tracked = git(root, "ls-files", "--", *ARTIFACTS).lines.map(&:strip).sort
      raise ArgumentError, "tracked artifact set incomplete or duplicated" unless tracked == ARTIFACTS.sort
      artifacts = ARTIFACTS.to_h do |path|
        absolute = File.expand_path(path, root)
        raise ArgumentError, "missing artifact #{path}" unless File.file?(absolute)

        head, status = Open3.capture2(RailsFormal::CheckoutGit::ENVIRONMENT,
                                      "git", "-C", root, "show", "HEAD:#{path}", binmode: true)
        raise ArgumentError, "git show failed" unless status.success?
        live = File.binread(absolute)
        raise ArgumentError, "modified artifact #{path}" unless live == head

        [path, Digest::SHA256.hexdigest(live)]
      end

      gates = packet.fetch("gates")
      expected = (1..15).map { |n| format("D%02d", n) }
      raise ArgumentError, "incomplete #161 gate links" unless gates.keys.sort == expected.sort
      rows = expected.to_h do |gate|
        item = gates.fetch(gate)
        links = gate_links(gate, item, parsed)
        [gate, { "status" => "unverified", "runs" => item.fetch("runs"), "gap" => item.fetch("gap"),
                 "criterion_ids" => links.fetch("established"),
                 "candidate_criterion_ids" => links.fetch("candidate"),
                 "evidence" => { "historical_runs" => item.fetch("runs"),
                   "current_36_ids" => ids.fetch(36), "current_84_ids" => ids.fetch(84),
                   "current_161_ids" => current_161_ids, "tcb" => packet.fetch("tcb"),
                   "proof_scope" => "pure models only; no general Ruby/Rails refinement" } }]
      end
      { "kind" => "usap36_u2_evidence_coverage_diagnostic", "verified" => false,
        "historical_packet_sha256" => packet_digest,
        "historical_snapshot_sha256" => historical_snapshot_digest,
        "current_snapshot_sha256" => current_snapshot_digest,
        "snapshot_provenance" => provenance_matches ? "matched" : "unverified_gap",
        "criteria" => ids, "artifacts" => artifacts,
        "applicability" => { "36.U1" => { "artifacts" => U1_ARTIFACTS, "status" => "unverified" } },
        "gates_161" => rows, "tcb" => packet.fetch("tcb"),
        "provenance" => { "packet" => packet.fetch("commit"), "snapshot_captured_at" => snapshot.fetch("captured_at") },
        "gaps" => [*(provenance_matches ? [] : ["current snapshot digest differs from historical packet snapshot digest; current input is not historical evidence"]),
                    "D01-D15 links are diagnostic relevance links only; each remains unverified and no applicability approval is asserted",
                    "historical evidence is a subset and cannot be promoted"] }
    end

    # Executes a substantive RF36 replay only from a clean checkout. Check the
    # named HEAD inputs before and after the child process and checkout status
    # at both boundaries.
    def reproduce(root: ROOT, lean_bin: ENV["LEAN_BIN"])
      root = repo_root(root)
      raise ArgumentError, "checkout is dirty or has untracked files before replay" unless clean_status?(root)
      ruby = RbConfig.ruby
      raise ArgumentError, "Ruby executable is missing" unless File.file?(ruby)
      before = execution_inputs!(root)
      version_out, _version_err, version_status = capture_subprocess({}, ruby, "--version",
                                                                     chdir: root, timeout_seconds: tool_version_timeout_seconds)
      raise ArgumentError, "Ruby version command failed or returned empty output" unless version_status.success? && !version_out.strip.empty?
      lean = resolve_executable(lean_bin, root)
      raise ArgumentError, "LEAN_BIN must name an existing executable" unless lean
      lean_out, _lean_err, lean_status = capture_subprocess({}, lean, "--version",
                                                             chdir: root, timeout_seconds: tool_version_timeout_seconds)
      raise ArgumentError, "Lean version command failed or returned empty output" unless lean_status.success? && !lean_out.strip.empty?
      ruby_digest = Digest::SHA256.file(ruby).hexdigest
      lean_digest = Digest::SHA256.file(lean).hexdigest

      results = REPLAY_TESTS.map { |args| execute_replay([ruby, *args], root: root, lean_bin: lean) }
      after = execution_inputs!(root)
      raise ArgumentError, "tracked inputs changed during replay" unless before == after
      raise ArgumentError, "checkout became dirty during replay" unless clean_status?(root)

      { "kind" => "usap36_u2_local_reproducibility",
        "scope" => { "issue" => 36, "criterion" => "36.U2", "gates" => %w[161.D08 161.D09],
                     "tests" => REPLAY_TESTS },
        "head" => before.fetch("head"), "head_tree" => before.fetch("tree"), "execution_inputs" => before.fetch("inputs"),
        "tool_version_timeout_seconds" => tool_version_timeout_seconds,
        "tool_versions" => { "ruby" => { "version" => version_out.strip, "sha256" => ruby_digest },
                             "lean" => { "version" => lean_out.lines.first.to_s.strip, "sha256" => lean_digest } },
        "runs" => results, "limitations" => ["local replay of the named RF36 neutral-policy Lean/Ruby controls only",
                                                "does not establish gate applicability or approval"] }
    end

    # Captures the existing Rust/Ruby/Lean/Quint/RSpec comparison as a local
    # observation. This is deliberately separate from the Lean-only --reproduce
    # path and never promotes a #161 gate or a normative specification.
    def reproduce_native(root: ROOT, lean_bin: ENV["LEAN_BIN"], rustc_bin: ENV["RUSTC"],
                         quint_bin: ENV["QUINT_BIN"], capture: method(:capture_subprocess), output_dir: nil)
      root = repo_root(root)
      raise ArgumentError, "checkout is dirty or has untracked files before replay" unless clean_status?(root)
      packet, packet_sha = tracked_packet!(root, File.join(root, PACKET_PATH))
      before = execution_inputs!(root, paths: NATIVE_EXECUTION_INPUTS)

      ruby = File.realpath(RbConfig.ruby)
      lean = resolve_executable(lean_bin, root)
      rustc = resolve_executable(rustc_bin || "rustc", root)
      quint_value = quint_bin || File.join(root, "tools/quint/node_modules/.bin/quint")
      quint = resolve_executable(quint_value, root)
      raise ArgumentError, "LEAN_BIN must name an existing executable" unless lean
      raise ArgumentError, "RUSTC must name an existing executable" unless rustc
      raise ArgumentError, "QUINT_BIN must name an existing executable" unless quint

      tool_versions = {
        "ruby" => executable_identity(ruby, ["--version"], root),
        "lean" => executable_identity(lean, ["--version"], root),
        "rustc" => executable_identity(rustc, ["-Vv"], root),
        "quint" => executable_identity(quint, ["--version"], root)
      }
      native_argv = [ruby, *NATIVE_REPLAY_TEST]
      Dir.mktmpdir("usap36-native-") do |dir|
        report_path = File.join(dir, "rf36-native-report.json")
        child_env = RailsFormal::CheckoutGit::ENVIRONMENT.merge(
          "LEAN_BIN" => lean, "RUSTC" => rustc, "QUINT_BIN" => quint,
          "RF36_NATIVE_REPORT" => report_path
        )
        replay = execute_native_replay(native_argv, root: root, child_env: child_env,
                                        report_path: report_path, input_hashes: before.fetch("inputs"),
                                        rustc_version: tool_versions.fetch("rustc").fetch("version"),
                                        capture: capture)
        after = execution_inputs!(root, paths: NATIVE_EXECUTION_INPUTS)
        raise ArgumentError, "tracked inputs changed during native replay" unless before == after
        raise ArgumentError, "checkout became dirty during native replay" unless clean_status?(root)

        observation = replay.merge(
          "kind" => "usap36_u2_native_runtime_observation", "status" => "observed_local", "verified" => false,
          "normative_approved" => false,
          "scope" => { "issue" => 36, "criterion" => "36.U2", "candidate_gate" => "161.D06",
                       "test" => NATIVE_REPLAY_TEST },
          "head" => before.fetch("head"), "head_tree" => before.fetch("tree"),
          "execution_inputs" => before.fetch("inputs"),
          "reference_packet" => { "path" => PACKET_PATH, "sha256" => packet_sha, "commit" => packet.fetch("commit") },
          "tool_version_timeout_seconds" => tool_version_timeout_seconds, "tool_versions" => tool_versions,
          "limitations" => ["single-host finite RF36 policy comparison",
                             "saved local output digests do not authenticate a runner",
                             "does not establish independent normative approval",
                             "does not promote any #161 gate or #36 criterion"]
        )
        if output_dir
          observation["saved_outputs"] = persist_native_observation(output_dir: output_dir, root: root,
                                                                      observation: observation)
        end
        observation.reject { |key, _| %w[native_report_bytes replay_stdout replay_stderr].include?(key) }
      end
    end

    def external_output_directory(root, output_dir, existing: false)
      checkout = File.realpath(root)
      requested = File.expand_path(output_dir)
      if existing
        raise ArgumentError, "saved native output directory is missing" unless File.directory?(requested)
        resolved = File.realpath(requested)
      else
        raise ArgumentError, "saved native output directory already exists" if File.exist?(requested) || File.symlink?(requested)
        parent = File.realpath(File.dirname(requested))
        resolved = File.join(parent, File.basename(requested))
      end
      relative = Pathname.new(resolved).relative_path_from(Pathname.new(checkout)).to_s.tr("\\", "/")
      raise ArgumentError, "saved native output directory must be outside checkout" unless
        relative == ".." || relative.start_with?("../")

      resolved
    rescue Errno::ENOENT => error
      raise ArgumentError, "saved native output parent is missing: #{error.message}"
    end

    def write_new_file(path, bytes)
      File.open(path, "wbx") { |file| file.write(bytes) }
    end
    def persist_native_observation(output_dir:, root:, observation:)
      destination = external_output_directory(root, output_dir)
      Dir.mkdir(destination)
      contents = {
        "native_report.json" => observation.fetch("native_report_bytes"),
        "replay.stdout" => observation.fetch("replay_stdout"),
        "replay.stderr" => observation.fetch("replay_stderr")
      }
      contents.each { |name, bytes| write_new_file(File.join(destination, name), bytes) }
      manifest = {
        "kind" => "usap36_u2_saved_native_observation", "status" => "saved_local",
        "verified" => false, "normative_approved" => false,
        "head" => observation.fetch("head"), "head_tree" => observation.fetch("head_tree"),
        "execution_inputs" => observation.fetch("execution_inputs"),
        "reference_packet" => observation.fetch("reference_packet"),
        "tool_versions" => observation.fetch("tool_versions"),
        "exit_code" => observation.fetch("exit_code"), "summary" => observation.fetch("summary"),
        "counts" => observation.fetch("counts"), "timeout_seconds" => observation.fetch("timeout_seconds"),
        "files" => contents.to_h { |name, bytes| [name, Digest::SHA256.hexdigest(bytes)] }
      }
      write_new_file(File.join(destination, "manifest.json"), JSON.pretty_generate(manifest) + "\n")
      manifest
    rescue SystemCallError => error
      raise ArgumentError, "cannot save native observation: #{error.message}"
    end
    def verify_native_observation(output_dir:, root: ROOT)
      root = repo_root(root)
      raise ArgumentError, "checkout is dirty or has untracked files before saved-output verification" unless clean_status?(root)
      directory = external_output_directory(root, output_dir, existing: true)
      manifest_path = File.join(directory, "manifest.json")
      raise ArgumentError, "saved native manifest is missing or unsafe" unless File.file?(manifest_path) && !File.symlink?(manifest_path)
      manifest = JSON.parse(File.binread(manifest_path))
      raise ArgumentError, "unsupported saved native observation" unless
        manifest.is_a?(Hash) && manifest["kind"] == "usap36_u2_saved_native_observation" &&
        manifest["verified"] == false && manifest["normative_approved"] == false

      current = execution_inputs!(root, paths: NATIVE_EXECUTION_INPUTS)
      raise ArgumentError, "saved native observation checkout HEAD differs" unless
        manifest.fetch("head") == current.fetch("head") && manifest.fetch("head_tree") == current.fetch("tree")
      raise ArgumentError, "saved native observation inputs differ from current checkout" unless
        manifest.fetch("execution_inputs") == current.fetch("inputs")
      packet, packet_sha = tracked_packet!(root, File.join(root, PACKET_PATH))
      expected_packet = { "path" => PACKET_PATH, "sha256" => packet_sha, "commit" => packet.fetch("commit") }
      raise ArgumentError, "saved native observation reference packet differs" unless
        manifest.fetch("reference_packet") == expected_packet

      expected_files = %w[native_report.json replay.stdout replay.stderr]
      files = manifest.fetch("files")
      raise ArgumentError, "saved native observation file set differs" unless
        files.is_a?(Hash) && files.keys.sort == expected_files.sort
      bytes = expected_files.to_h do |name|
        path = File.join(directory, name)
        raise ArgumentError, "saved native output missing: #{name}" unless File.file?(path)
        raise ArgumentError, "saved native output must be a regular file: #{name}" if File.symlink?(path)
        content = File.binread(path)
        raise ArgumentError, "saved native output digest mismatch: #{name}" unless
          Digest::SHA256.hexdigest(content) == files.fetch(name)
        [name, content]
      end
      report_sha = Digest::SHA256.hexdigest(bytes.fetch("native_report.json"))
      stdout = bytes.fetch("replay.stdout")
      report_markers = stdout.scan(/^RF36_NATIVE_SHA256=([0-9a-f]{64})\s*$/).flatten
      raise ArgumentError, "saved native report marker differs" unless report_markers == [report_sha]
      summaries = stdout.lines.filter_map { |line| line.match(TEST_SUMMARY) }
      raise ArgumentError, "saved native replay summary differs" unless
        summaries.length == 1 && summaries.fetch(0)[0].strip == manifest.fetch("summary")
      counts = summaries.fetch(0)[0].scan(/\d+/).map(&:to_i)
      raise ArgumentError, "saved native replay counts differ" unless
        counts == manifest.fetch("counts") && counts.length == 5 && counts[0] == 2 && counts[1].positive? && counts.drop(2).all?(&:zero?)
      raise ArgumentError, "saved native replay exit code differs" unless manifest.fetch("exit_code") == 0

      report = JSON.parse(bytes.fetch("native_report.json"))
      comparison = validate_native_report(report, root: root, input_hashes: current.fetch("inputs"),
                                          rustc_version: manifest.fetch("tool_versions").fetch("rustc").fetch("version"))
      { "kind" => "usap36_u2_saved_native_observation_check", "status" => "matched_saved_outputs",
        "verified" => false, "normative_approved" => false, "head" => current.fetch("head"),
        "reference_packet" => expected_packet, "native_report_sha256" => report_sha,
        "counts" => counts, "comparison" => comparison,
        "limitations" => ["checks saved bytes, local packet, and current checkout bindings only",
                           "does not rerun tools or authenticate the runner"] }
    rescue JSON::ParserError => error
      raise ArgumentError, "saved native observation is invalid JSON: #{error.message}"
    rescue KeyError, TypeError => error
      raise ArgumentError, "saved native observation is missing required data: #{error.message}"
    end
    def execute_native_replay(argv, root:, child_env:, report_path:, input_hashes:, rustc_version:,
                              timeout_seconds: native_replay_timeout_seconds,
                              capture: method(:capture_subprocess))
      stdout, stderr, status = capture.call(child_env, *argv, chdir: root, timeout_seconds: timeout_seconds)
      summaries = stdout.lines.filter_map { |line| line.match(TEST_SUMMARY) }
      raise ArgumentError, "native replay must emit exactly one anchored Minitest summary" unless summaries.length == 1
      summary_line = stdout.lines.index { |line| line.match(TEST_SUMMARY) }
      raise ArgumentError, "native replay emitted trailing nonblank text after summary" unless
        stdout.lines.drop(summary_line + 1).all? { |line| line.strip.empty? }
      counts = summaries.fetch(0)[0].scan(/\d+/).map(&:to_i)
      unless status.success? && counts.length == 5 && counts[0] == 2 && counts[1].positive? && counts.drop(2).all?(&:zero?)
        raise ArgumentError, "native replay failed, skipped, or had no assertions (#{counts.inspect})"
      end

      report_bytes = File.binread(report_path)
      announced = stdout.scan(/^RF36_NATIVE_SHA256=([0-9a-f]{64})\s*$/).flatten
      report_sha = Digest::SHA256.hexdigest(report_bytes)
      raise ArgumentError, "native report digest is missing or mismatched" unless announced == [report_sha]
      report = JSON.parse(report_bytes)
      comparison = validate_native_report(report, root: root, input_hashes: input_hashes, rustc_version: rustc_version)
      { "exit_code" => status.exitstatus, "summary" => summaries.fetch(0)[0].strip,
        "counts" => counts, "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr), "native_report_sha256" => report_sha,
        "comparison" => comparison, "native_report" => report, "native_report_bytes" => report_bytes,
        "replay_stdout" => stdout, "replay_stderr" => stderr,
        "timeout_seconds" => timeout_seconds }
    rescue Errno::ENOENT => error
      raise ArgumentError, "native replay report missing: #{error.message}"
    rescue JSON::ParserError => error
      raise ArgumentError, "native replay report is invalid JSON: #{error.message}"
    end

    def validate_native_report(report, root:, input_hashes:, rustc_version:)
      raise ArgumentError, "native report must explicitly remain non-normative" unless report.is_a?(Hash) && report["normative_approved"] == false
      source_sha = report.fetch("source_sha256")
      binary_sha = report.fetch("binary_sha256")
      raise ArgumentError, "native source hash does not match bound Rust input" unless
        source_sha == input_hashes.fetch("test/fixtures/rf36/reference.rs").fetch("sha256")
      validate_sha256!(binary_sha, "native binary")
      raise ArgumentError, "Rust compiler version differs from measured tool" unless
        report.fetch("compiler").to_s.strip == rustc_version.to_s.strip

      expectation = JSON.parse(File.binread(File.join(root, "test/fixtures/rf36/independent_expectation.json")))
      expectation_status = expectation.fetch("approval").fetch("status")
      expected_rows = expectation.fetch("expectation").fetch("policy_cases")
      expected_decisions = expected_rows.values.map { |row| expected_native_decision(row.fetch("expected")) }
      fixed = report.fetch("fixed")
      validate_native_decisions!(fixed.fetch("decisions"), expected_rows.length, "fixed")
      fixed_input_sha = native_input_sha256(expected_rows.values.map { |row| row.fetch("call") })
      fixed_stdout_sha = native_stdout_sha256(fixed.fetch("decisions"))
      validate_sha256!(fixed.fetch("input_sha256"), "fixed input")
      validate_sha256!(fixed.fetch("stdout_sha256"), "fixed stdout")
      raise ArgumentError, "native fixed controls differ from the independent expected rows" unless
        fixed.fetch("exit") == 0 && fixed.fetch("decisions") == expected_decisions &&
        fixed.fetch("input_sha256") == fixed_input_sha && fixed.fetch("stdout_sha256") == fixed_stdout_sha
      fixed_counts = fixed.fetch("decisions").tally
      raise ArgumentError, "fixed controls lack positive, negative, or invalid cases" unless
        %w[allow deny invalid].all? { |decision| fixed_counts.fetch(decision, 0).positive? }

      trace = report.fetch("trace")
      pbt = trace.fetch("pbt")
      observations = trace.fetch("observations")
      sampled = report.fetch("sampled")
      unless pbt.fetch("status") == "passed" && pbt.fetch("seed") == 36 && pbt.fetch("attempted") == 4096 &&
             pbt.fetch("tested") == 2213 && pbt.fetch("discarded") + pbt.fetch("tested") == pbt.fetch("attempted") &&
             observations.length == pbt.fetch("tested")
        raise ArgumentError, "native generated-call counts are incomplete or unexpected"
      end
      validate_sha256!(sampled.fetch("input_sha256"), "sampled input")
      validate_sha256!(sampled.fetch("stdout_sha256"), "sampled stdout")
      raise ArgumentError, "native generated replay failed" unless sampled.fetch("exit") == 0
      validate_native_decisions!(sampled.fetch("decisions"), observations.length, "generated")
      generated_input_sha = native_input_sha256(observations.map { |row| row.fetch("call") })
      generated_decisions = observations.each_with_index.map do |row, index|
        raise ArgumentError, "native generated row order changed" unless row.fetch("index") == index
        expected = row.fetch("result") ? "allow" : "deny"
        unless [true, false].include?(row.fetch("result")) && [true, false].include?(row.fetch("rspec")) &&
               row.fetch("rspec") == row.fetch("result") && row.fetch("lean") == expected && row.fetch("quint") == expected
          raise ArgumentError, "native generated runtimes disagree at row #{index}"
        end
        expected
      end
      raise ArgumentError, "Rust generated output differs from other runtimes" unless
        sampled.fetch("decisions") == generated_decisions && sampled.fetch("input_sha256") == generated_input_sha &&
        sampled.fetch("stdout_sha256") == native_stdout_sha256(generated_decisions)
      generated_counts = generated_decisions.tally
      raise ArgumentError, "generated comparison lacks positive and negative cases" unless
        %w[allow deny].all? { |decision| generated_counts.fetch(decision, 0).positive? }

      expected_shared_witnesses = [[], *NATIVE_MUTANT_WITNESSES.values]
      raise ArgumentError, "shared-error witnesses do not match named negative cases" unless
        report.fetch("shared_error_witnesses") == expected_shared_witnesses
      mutants = report.fetch("common_errors")
      raise ArgumentError, "native mutant set differs from the reviewed four cases" unless
        mutants.keys.sort == NATIVE_MUTANT_WITNESSES.keys.sort
      mutants.each do |name, row|
        validate_native_decisions!(row.fetch("decisions"), expected_rows.length, "#{name} mutant")
        validate_sha256!(row.fetch("source_sha256"), "#{name} source")
        validate_sha256!(row.fetch("binary_sha256"), "#{name} binary")
        validate_sha256!(row.fetch("stdout_sha256"), "#{name} stdout")
        raise ArgumentError, "native mutant did not change source and binary: #{name}" if
          row.fetch("source_sha256") == source_sha || row.fetch("binary_sha256") == binary_sha
        raise ArgumentError, "native mutant input differs from fixed baseline: #{name}" unless
          row.fetch("input_sha256") == fixed_input_sha
        raise ArgumentError, "native mutant stdout digest does not match decisions: #{name}" unless
          row.fetch("stdout_sha256") == native_stdout_sha256(row.fetch("decisions"))
        mutated_decisions = row.fetch("decisions")
        actual_differences = expected_rows.keys.each_with_index.filter_map do |id, index|
          id unless mutated_decisions.fetch(index) == expected_decisions.fetch(index)
        end
        raise ArgumentError, "native mutant witness mismatch: #{name}" unless
          row.fetch("differences") == NATIVE_MUTANT_WITNESSES.fetch(name) &&
          actual_differences == NATIVE_MUTANT_WITNESSES.fetch(name)
        raise ArgumentError, "native mutant did not execute successfully: #{name}" unless row.fetch("exit") == 0
      end
      raise ArgumentError, "native primary mutant is not one of the checked mutants" unless
        report.fetch("mutant") == mutants.fetch("manager_same_tenant_exact_balance")

      { "fixed_calls" => expected_rows.length, "fixed_decisions" => fixed_counts,
        "generated_calls" => generated_decisions.length, "generated_decisions" => generated_counts,
        "mutant_count" => mutants.length, "mutant_witnesses" => mutants.transform_values { |row| row.fetch("differences") },
        "rspec_version" => trace.fetch("rspec").fetch("version"),
        "independent_expectation_approval" => expectation_status }
    rescue JSON::ParserError => error
      raise ArgumentError, "independent expectation data is invalid JSON: #{error.message}"
    rescue KeyError, TypeError => error
      raise ArgumentError, "native report is missing required comparison evidence: #{error.message}"
    end

    def expected_native_decision(expected)
      return "invalid" if expected["error_class"] == "ArgumentError"
      return "allow" if expected["allowed"] == true
      return "deny" if expected["allowed"] == false

      raise ArgumentError, "unsupported independent expected result"
    end

    def native_input_sha256(calls)
      input = calls.map do |call|
        values = call.fetch_values(*NATIVE_FIELDS)
        raise ArgumentError, "unsupported native label" unless values.take(3).all? { |value| value.is_a?(String) && value.match?(/\A[a-zA-Z0-9_-]+\z/) }

        (values.take(3) + values.drop(3).map { |value| JSON.generate(value) }).join("\t")
      end.join("\n")
      Digest::SHA256.hexdigest(input)
    end

    def native_stdout_sha256(decisions)
      Digest::SHA256.hexdigest(decisions.join("\n") + "\n")
    end

    def validate_native_decisions!(decisions, expected_length, label)
      raise ArgumentError, "native #{label} decision vector has an unexpected length" unless
        decisions.is_a?(Array) && decisions.length == expected_length
      raise ArgumentError, "native #{label} decision vector contains an unsupported value" unless
        decisions.all? { |decision| NATIVE_DECISIONS.include?(decision) }
    end

    def validate_sha256!(value, label)
      raise ArgumentError, "#{label} hash is not SHA-256" unless value.is_a?(String) && value.match?(/\A[0-9a-f]{64}\z/)
    end

    def executable_identity(executable, version_args, root)
      version, stderr, status = capture_subprocess({}, executable, *version_args,
                                                    chdir: root, timeout_seconds: tool_version_timeout_seconds)
      raise ArgumentError, "tool version command failed: #{File.basename(executable)} (#{stderr.lines.last.to_s.strip})" unless
        status.success? && !version.strip.empty?
      { "executable" => File.basename(executable), "version" => version.strip,
        "sha256" => Digest::SHA256.file(executable).hexdigest }
    end

    # Capture one owned child process tree with a hard deadline. On Unix a
    # private process group lets timeout cleanup reach descendants; on Windows
    # taskkill /T is scoped to the pid created by this method.
    def capture_subprocess(env, *command, chdir:, timeout_seconds:)
      timeout_seconds = Float(timeout_seconds)
      unless timeout_seconds.positive? && timeout_seconds.finite?
        raise ArgumentError, "child timeout must be a positive finite number"
      end

      spawn_options = Gem.win_platform? ? {} : { pgroup: true }
      Open3.popen3(env, *command, chdir: chdir, **spawn_options) do |stdin, stdout, stderr, wait_thread|
        stdin.close
        streams = [stdout, stderr]
        readers = streams.map { |stream| Thread.new { stream.read } }
        begin
          Timeout.timeout(timeout_seconds) do
            while wait_thread.alive? || readers.any?(&:alive?)
              wait_thread.join(0.01) if wait_thread.alive?
              readers.each { |reader| reader.join(0.01) if reader.alive? }
            end
          end
        rescue Exception
          terminate_child_tree(wait_thread)
          drain_capture_readers!(readers, timeout_seconds: 5)
          raise
        ensure
          streams.each { |stream| stream.close unless stream.closed? }
          readers.each do |reader|
            reader.join(0.1)
            if reader.alive?
              reader.kill
              reader.join
            end
          end
        end
        [readers.fetch(0).value, readers.fetch(1).value, wait_thread.value]
      end
    end

    def terminate_child_tree(wait_thread)
      pid = wait_thread.pid
      if Gem.win_platform?
        system("taskkill", "/PID", pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
        Process.kill("KILL", pid) if wait_thread.alive?
      else
        begin
          Process.kill("TERM", -pid)
        rescue Errno::ESRCH
          nil
        end
        wait_thread.join(0.1) if wait_thread.alive?
        # The group can outlive its leader when a descendant ignores TERM.
        begin
          Process.kill("KILL", -pid)
        rescue Errno::ESRCH
          nil
        end
      end
      wait_thread.join(5) if wait_thread.alive?
      raise "timed-out child process tree could not be reaped" if wait_thread.alive?
    ensure
      if wait_thread.alive?
        begin
          Process.kill("KILL", pid)
        rescue Errno::ESRCH
          nil
        end
        wait_thread.join(5)
      end
    end

    def drain_capture_readers!(readers, timeout_seconds:)
      deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + timeout_seconds
      readers.each do |reader|
        next unless reader.alive?

        remaining = deadline - Process.clock_gettime(Process::CLOCK_MONOTONIC)
        reader.join([remaining, 0].max)
      end
      raise "child output streams did not drain after process-tree termination" if readers.any?(&:alive?)
    end

    def timeout_factor
      raw = ENV.fetch(TIMEOUT_FACTOR_ENV, "1")
      raise ArgumentError, "#{TIMEOUT_FACTOR_ENV} must be an integer from 1 through 10" unless raw.match?(/\A(?:[1-9]|10)\z/)

      raw.to_i
    end

    def replay_timeout_seconds
      REPLAY_TIMEOUT_SECONDS * timeout_factor
    end

    def native_replay_timeout_seconds
      NATIVE_REPLAY_TIMEOUT_SECONDS * timeout_factor
    end

    def tool_version_timeout_seconds
      TOOL_VERSION_TIMEOUT_SECONDS * timeout_factor
    end

    def execute_replay(argv, root:, lean_bin:, timeout_seconds: replay_timeout_seconds,
                       capture: method(:capture_subprocess))
      child_env = RailsFormal::CheckoutGit::ENVIRONMENT.merge("LEAN_BIN" => lean_bin)
      stdout, stderr, status = capture.call(child_env, *argv, chdir: root, timeout_seconds: timeout_seconds)
      summaries = stdout.lines.filter_map { |line| line.match(TEST_SUMMARY) }
      raise ArgumentError, "replay must emit exactly one anchored Minitest summary: #{argv.last}" unless summaries.length == 1
      summary = summaries.fetch(0)[0]
      summary_line = stdout.lines.index { |line| line.match(TEST_SUMMARY) }
      raise ArgumentError, "replay emitted trailing nonblank text after summary: #{argv.last}" unless
        stdout.lines.drop(summary_line + 1).all? { |line| line.strip.empty? }
      counts = summary.scan(/\d+/).map(&:to_i)
      expected = [5, 89, 0, 0, 0]
      unless status.success? && counts == expected
        raise ArgumentError, "replay failed or was skipped: #{argv.last} (#{counts})"
      end
      { "argv" => argv, "exit_code" => status.exitstatus, "counts" => counts,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr), "summary" => summary.strip,
        "timeout_seconds" => timeout_seconds }
    end

    def clean_status?(root)
      out, status = Open3.capture2(RailsFormal::CheckoutGit::ENVIRONMENT,
                                   "git", "-C", root, "status", "--porcelain=v1", "--untracked-files=all")
      raise ArgumentError, "git status failed" unless status.success?
      out.empty?
    end

    def resolve_executable(value, root)
      return nil if value.to_s.empty?
      candidate = File.expand_path(value, root)
      return candidate if File.file?(candidate)
      if Gem.win_platform?
        %w[.exe .cmd .bat].each do |extension|
          return "#{candidate}#{extension}" if File.file?("#{candidate}#{extension}")
        end
      end
      return nil if value.match?(/[\\\/]/)

      ENV.fetch("PATH", "").split(File::PATH_SEPARATOR).each do |directory|
        path = File.join(directory, value)
        return path if File.file?(path)
        if Gem.win_platform?
          %w[.exe .cmd .bat].each do |extension|
            return "#{path}#{extension}" if File.file?("#{path}#{extension}")
          end
        end
      end
      nil
    end

    def execution_inputs!(root, paths: EXECUTION_INPUTS)
      head = git(root, "rev-parse", "HEAD").strip
      tree = git(root, "rev-parse", "HEAD^{tree}").strip
      raw = git(root, "ls-tree", "-r", "-z", "HEAD")
      entries = raw.split("\0").reject(&:empty?).to_h do |entry|
        metadata, path = entry.split("\t", 2)
        mode, type, oid = metadata.split(" ")
        [path, { "mode" => mode, "type" => type, "oid" => oid }]
      end
      inputs = paths.to_h do |path|
        entry = entries[path]
        raise ArgumentError, "execution input missing from HEAD: #{path}" unless entry && entry.fetch("type") == "blob"
        live_path = File.join(root, path)
        raise ArgumentError, "execution input missing: #{path}" unless File.file?(live_path)
        bytes = File.binread(live_path)
        oid = Digest::SHA1.hexdigest("blob #{bytes.bytesize}\0" + bytes)
        raise ArgumentError, "execution input differs from HEAD: #{path}" unless oid == entry.fetch("oid")
        [path, { "git_blob" => oid, "sha256" => Digest::SHA256.hexdigest(bytes) }]
      end
      { "head" => head, "tree" => tree, "inputs" => inputs }
    end

    # Issue #36 U2 names #161's applicable D gates and #84 synchronization,
    # but does not assign its criterion IDs to individual gate meanings.
    # Keep those issue-level references as candidates until #161 publishes
    # the gate texts and an explicit mapping supports promotion.
    def gate_links(gate, item, parsed)
      candidates = case gate
                   when "D01", "D08", "D09", "D15"
                     ["36.U2"]
                   when "D13"
                     sync_ids = parsed.fetch(84).map { |condition| condition.fetch("id") }
                                      .select { |id| id.match?(/\A84\.SYNC\.C[1-9]\z/) }
                     ["36.U2", *sync_ids]
                   else
                     []
                   end
      { "established" => [], "candidate" => candidates.uniq }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    if ARGV == ["--reproduce"]
      puts JSON.pretty_generate(RailsFormal::Usap36U2Evidence.reproduce)
      exit 0
    end
    if ARGV[0] == "--reproduce-native" && (ARGV.length == 1 || ARGV.length == 2)
      puts JSON.pretty_generate(RailsFormal::Usap36U2Evidence.reproduce_native(output_dir: ARGV[1]))
      exit 0
    end
    if ARGV.length == 2 && ARGV[0] == "--verify-native-observation"
      puts JSON.pretty_generate(RailsFormal::Usap36U2Evidence.verify_native_observation(output_dir: ARGV[1]))
      exit 0
    end
    abort "usage: ruby tools/usap36_u2_evidence.rb SNAPSHOT | --reproduce | --reproduce-native [OUTPUT_DIR] | --verify-native-observation DIRECTORY" unless ARGV.length == 1
    puts JSON.pretty_generate(RailsFormal::Usap36U2Evidence.build(snapshot_path: ARGV.fetch(0)))
    exit 1
  rescue StandardError => error
    warn "USAP.36.U2 diagnostic: #{error.message}"
    exit 2
  end
end
