# frozen_string_literal: true

require_relative "assurance_migration_draft"
require "set"
require "digest"
require_relative "../lib/rails_formal/assurance"

module RailsFormal
  module AssuranceProposalReview
    module_function

    R = AssuranceScopeReview
    FOUNDATION_ISSUES = [3, 5, 7, 10, 13, 17, 22, 26, 27, 28, 29, 30, 32].freeze
    APPLICATION_ISSUES = [37, 39, 40, 41, 43, 44, 46].freeze
    REVIEW_ISSUES = [48, 52, 53, 59, 61, 65, 84].freeze
    PARTIAL_58_WITH_95 = (R::PARTIAL_58 | [95]).freeze
    PRIORITY_CONTRACT_COMMANDS = {
      "rf33_portfolio" => "ruby test/verification_portfolio_33_test.rb --seed 33",
      "rf33_gate_binding" => "ruby test/g_gate_execution_binding_test.rb --seed 33",
      "rf33_request_replay" => "ruby test/rf33_request_replay_test.rb --seed 33",
      "rf33_concurrent" => "ruby test/rf33_concurrent_request_test.rb --seed 33",
      "rf33_mutation" => "ruby test/rf33_ruby_mutation_test.rb --seed 33",
      "rf33_independent_contract" => "ruby test/rf33_independent_contract_test.rb --seed 33",
      "rf36_gem_replay" => "ruby test/rf36_gem_replay_test.rb --seed 36",
      "rf36_negative" => "ruby test/rf36_negative_test.rb --seed 36",
      "rf36_native_cli" => "ruby test/rf36_native_cli_test.rb --seed 36",
      "rf36_effects_cli" => "ruby test/rf36_effects_cli_test.rb --seed 36",
      "rf36_real_rails_d11" => "bundle exec ruby rails_example/test/active_record_request_test.rb",
      "ml50_contract" => "ruby test/ml50_payment_contract_test.rb --seed 95",
      "ml50_boundary" => "ruby test/ml50_payment_boundary_test.rb --seed 95",
      "ml50_boundary_evidence" => "ruby test/ml50_payment_boundary_evidence_test.rb --seed 95",
      "ml50_recheck" => "ruby test/ml50_payment_recheck_test.rb --seed 95",
      "ml50_packets" => "ruby test/ml50_payment_packets_test.rb --seed 95",
      "ml50_summary" => "ruby test/ml50_payment_summary_test.rb --seed 95"
    }.freeze
    PRIORITY_CONTRACT_CHECKS = {
      "33.RF.33.C1" => %w[rf33_portfolio rf33_gate_binding rf33_request_replay rf33_concurrent rf33_mutation rf33_independent_contract],
      "36.RF.36.C1" => %w[rf36_gem_replay rf36_negative rf36_native_cli rf36_effects_cli rf36_real_rails_d11],
      "95.G101" => %w[ml50_contract ml50_boundary ml50_boundary_evidence ml50_recheck],
      "95.G102" => %w[ml50_packets ml50_summary ml50_recheck]
    }.freeze
    PRIORITY_ACCEPTANCE_EXPECTATIONS = {
      "33.RF.33.C1" => {
        "oracle" => "request call and durable row relation, independently derived from implementation output",
        "scope" => { "seed" => 33, "histories" => 32, "calls_per_history" => 5,
                     "requested_days" => [1, 2, 3, 4] },
        "status_counts" => { "201" => 32, "200" => 64, "409" => 64 },
        "durable_invariants" => { "request_rows_per_key" => 1, "audit_rows_per_key" => 1,
                                  "leave_used_after_history" => 0,
                                  "same_payload_retry_reuses_created_row" => true,
                                  "different_payload_conflict_preserves_created_row" => true },
        "lean_theorems" => ["Rails.RequestCreation.retry_does_not_add_row",
                            "Rails.RequestCreation.payload_conflict_preserves_existing_rows"]
      },
      "36.RF.36.C1" => {
        "policy_decision_oracle" => {
          "file" => "test/fixtures/rf36/independent_expectation.json",
          "scope" => "neutral policy input to expected allow/error result"
        },
        "synthetic_installed_gem_database_probe" => {
          "probe_file" => "test/fixtures/rf36/database_probe.rb",
          "service_file" => "test/fixtures/rf36/leave_service.rb",
          "row_and_sql_oracle_file" => "lib/rails_formal/leave_database_effects.rb",
          "database_expectation_file" => "test/fixtures/rf36/database_expectation.json",
          "database_expectation_sha256" => "e6a2b5551aee8b4855587ee6cc96c30d722f31ecbabb76b5e6ff16d321a7fde0",
          "independent_oracle_test_command_id" => "rf36_effects_cli",
          "independent_oracle_test_command" => "ruby test/rf36_effects_cli_test.rb --seed 36",
          "request_employee_pairs" => [[17, 42], [17, 43], [18, 42], [18, 43]],
          "service_input_values" => [true, false],
          "audit_columns" => %w[request_id approved],
          "true_input_effects" => { "target_request_approved_value" => 1,
                                    "other_request_unchanged" => true,
                                    "employee_rows_unchanged" => true,
                                    "audit_row" => ["request_id", 1],
                                    "transaction_event" => "transaction_commit" },
          "false_input_effects" => { "request_rows_unchanged" => true,
                                     "employee_rows_unchanged" => true,
                                     "audit_rows_unchanged" => true,
                                     "transaction_event" => "transaction_rollback" }
        },
        "real_rails_d11_observation" => {
          "command_id" => "rf36_real_rails_d11",
          "command" => "bundle exec ruby rails_example/test/active_record_request_test.rb",
          "environment" => { "BUNDLE_GEMFILE" => "rails_example/Gemfile",
                             "BUNDLE_PATH" => "external Rails bundle directory" },
          "harness_and_assertions_file" => "rails_example/test/active_record_request_test.rb",
          "lean_finite_model_file" => "test/fixtures/rf36/RailsD03.lean",
          "request_owner_pairs" => [[17001, 42001], [17002, 42002], [17003, 42001], [17004, 42002]],
          "audit_identity_fields" => %w[event actor_id employee_id request_id],
          "retry_effect" => "business and audit rows unchanged",
          "policy_rejection_effect" => "business rows unchanged; one attributed rejection audit commits",
          "injected_exception_effect" => "after audit insert, employee/request/audit snapshots restore"
        },
        "limits" => [
          "The installed-gem probe is a synthetic schema and does not exercise Rails associations, actor identity, employee counters, or Rails retries.",
          "The Rails D11 run is a local sample-app observation on private SQLite; it is not an independent normative policy oracle or proof for arbitrary apps, database backends, or concurrent schedules.",
          "The Rails identity Lean equations check generated finite observations and do not authenticate rows or prove a general SQL refinement."
        ],
        "installed_cli_report_required" => true
      },
      "95.G101" => {
        "oracle" => "test/ml50_payment_contract_test.rb expected_payment",
        "languages" => %w[kotlin python ruby rust],
        "role_indices" => [0, 1, 2, 3], "amount_range_inclusive" => [0, 750], "boundary_amount" => 751,
        "rows_per_language" => 3008, "role_ceilings" => [0, 250, 750, 0],
        "fee_rule" => { "divisor" => 10, "threshold" => 375, "below_addend" => 5, "at_or_above_addend" => 3 },
        "allowed_rule" => { "requires_positive_role_ceiling" => true, "amount_min" => 1, "amount_max" => 750 },
        "approved_rule" => { "amount_min" => 1, "amount_at_most_role_ceiling" => true },
        "net_rule" => { "if_approved" => "amount_plus_fee", "otherwise" => 0 },
        "at_751" => { "allowed" => false, "approved" => false, "fee" => 78, "net" => 0, "native_status" => 1 }
      },
      "95.G102" => {
        "packet_ids" => %w[W95.2.kotlin W95.2.python W95.2.ruby W95.2.rust],
        "prerequisites_by_language" => {
          "kotlin" => %w[ruby python3 lake formal/ML50/DogfoodPolicy.lean test/fixtures/ml50/dogfood/ruby/oracle.py JDK21 gradle adapters/ml50/kotlin/packages.sha256],
          "python" => %w[ruby python3 lake formal/ML50/DogfoodPolicy.lean test/fixtures/ml50/dogfood/ruby/oracle.py venv pip flit_core==3.12.0],
          "ruby" => %w[ruby python3 lake formal/ML50/DogfoodPolicy.lean test/fixtures/ml50/dogfood/ruby/oracle.py bundler Gemfile.lock lean_ruby],
          "rust" => %w[ruby python3 lake formal/ML50/DogfoodPolicy.lean test/fixtures/ml50/dogfood/ruby/oracle.py rustc cargo Cargo.lock]
        },
        "required_packet_fields" => %w[head command exit result dependencies tests runner_sha256 suite_sha256
                                        packet_sha256 artifact_sha256 next_work_id],
        "result_on_complete_recheck" => "executed", "cross_language_receipt_reuse_allowed" => false
      }
    }.freeze

    PRIORITY_CRITERION_DRAFTS = {
      "33.RF.33.C1" => {
        "property" => "rf33_request_creation_retry_conflict_v1",
        "subject" => "Rails/RequestCreation.lean and the Rails request replay portfolio",
        "observed_property" => "authorized same-payload retry reuses the original request and payload conflict preserves the original rows",
        "required_evidence" => %w[test command model_check proof replay artifact]
      },
      "36.RF.36.C1" => {
        "property" => "rf36_request_identity_database_effects_v1",
        "subject" => "RF36 independent policy fixture, installed-gem DB probe, and Rails D11 request test",
        "observed_property" => "request and employee identity plus durable approved, rejected, and rollback effects",
        "required_evidence" => %w[test command replay artifact]
      },
      "95.G101" => {
        "property" => "ml50_payment_role_domain_v1",
        "subject" => "ML50 shared payment contract and Kotlin, Python, Ruby, and Rust consumers",
        "observed_property" => "role-based fee, allowance, approval, and net values for the complete finite domain and 751 boundary",
        "required_evidence" => %w[test command model_check artifact]
      },
      "95.G102" => {
        "property" => "ml50_payment_packet_lineage_v1",
        "subject" => "ML50 language work packets and the cross-language recheck",
        "observed_property" => "each language packet carries its own prerequisites, inputs, outputs, digests, and next work ID",
        "required_evidence" => %w[test command artifact document]
      }
    }.freeze
    PRIORITY_DRAFT_CONTRACT_FIELDS = %w[acceptance_expectation awaiting_evidence body_id boundary_ok check_method
                                        depends_on expected_artifacts expected_documents expected_executions
                                        expected_proof expected_proposition expected_runs mandatory normalized_sha256
                                        observed_property property provenance required_evidence scope subject].sort.freeze
    PRIORITY_DRAFT_SOURCE_SNAPSHOT_SHA256 = "3f0c523e7ba76d3225e7d7c53a095b85d979c6d461599f2a033e63449dc81be8"
    PRIORITY_RF36_DATABASE_EXPECTATION_PATH = "test/fixtures/rf36/database_expectation.json"
    PRIORITY_RF36_DATABASE_EXPECTATION_SHA256 = "e6a2b5551aee8b4855587ee6cc96c30d722f31ecbabb76b5e6ff16d321a7fde0"

    def plans
      result = %w[priority rails stale_review stale_foundation stale_application].each_with_object({}) do |name, rows|
        path = File.join(R::ROOT, "#{name}_contract_proposals.json")
        next unless File.file?(path)

        rows[name] = R::S.catalog_file(path)
      end
      result["priority_drafts"] = R::S.catalog_file(File.join(R::ROOT, "priority_criterion_contract_drafts.json"))
      result
    end

    def build_priority_criterion_contract_drafts(plan)
      proposal_path = "rails_formal/assurance/priority_contract_proposals.json"
      proposal_sha256 = Digest::SHA256.file(File.join(R::ROOT, "priority_contract_proposals.json")).hexdigest
      contracts = PRIORITY_CRITERION_DRAFTS.to_h do |id, spec|
        issue = id.split(".").first
        proposal_issue = plan.fetch("issues").fetch(issue)
        proposal = proposal_issue.fetch("criteria").fetch(id)
        request = proposal.fetch("request")
        executions = proposal.fetch("checks").map do |key|
          command = plan.fetch("commands").fetch(key)
          input = command.split.find { |part| part.match?(%r{\A(?:test|rails_example/test)/.+\.rb\z}) }
          raise ArgumentError, "priority draft command has no test input for #{id}" unless input
          { "kind" => "test", "input" => input, "command" => command }
        end
        contract = {
          "property" => spec.fetch("property"),
          "subject" => spec.fetch("subject"),
          "scope" => "Issue ##{issue} criterion #{id}: #{spec.fetch('observed_property')}",
          "observed_property" => spec.fetch("observed_property"),
          "check_method" => {
            "kind" => "test", "input" => executions.first.fetch("input"),
            "command" => executions.first.fetch("command"),
            "description" => "Run the exact pending proposal checks; all results remain unreviewed observations."
          },
          "expected_proposition" => proposal.fetch("expected_proposition"),
          "required_evidence" => spec.fetch("required_evidence"),
          "boundary_ok" => false,
          "expected_executions" => executions,
          "expected_documents" => [], "expected_artifacts" => [], "expected_proof" => [], "expected_runs" => [],
          "awaiting_evidence" => true,
          "body_id" => request.fetch("body_id"), "normalized_sha256" => request.fetch("normalized_sha256"),
          "mandatory" => request.fetch("mandatory"), "depends_on" => request.fetch("depends_on"),
          "acceptance_expectation" => proposal.fetch("acceptance_expectation"),
          "provenance" => {
            "source_snapshot" => "supplied issue snapshot",
            "source_snapshot_sha256" => PRIORITY_DRAFT_SOURCE_SNAPSHOT_SHA256,
            "source_proposal" => proposal_path,
            "source_proposal_sha256" => proposal_sha256,
            "issue_number" => Integer(issue), "criterion_id" => id,
            "issue_revision" => proposal_issue.fetch("revision"),
            "issue_body_sha256" => proposal_issue.fetch("body_sha256"),
            "criterion_request" => request,
            "acceptance_expectation_sha256" => Digest::SHA256.hexdigest(JSON.generate(proposal.fetch("acceptance_expectation"))),
            "review_state" => "not_reviewed"
          }
        }
        [id, contract]
      end
      {
        "schema_version" => 2,
        "kind" => "rails_formal_criterion_contract_drafts",
        "source_snapshot" => { "path" => "post650/issues.json", "sha256" => PRIORITY_DRAFT_SOURCE_SNAPSHOT_SHA256 },
        "source_proposal" => { "path" => proposal_path, "sha256" => proposal_sha256 },
        "authority" => { "review_state" => "not_reviewed", "close_allowed" => false,
                         "active_ledger_write" => false, "promotion_allowed" => false },
        "contracts" => contracts
      }
    end

    def validate_priority_criterion_contract_drafts!(drafts, plan)
      expected = build_priority_criterion_contract_drafts(plan)
      raise ArgumentError, "priority criterion contract drafts drift from proposal or snapshot" unless drafts.eql?(expected)

      drafts.fetch("contracts").each do |id, contract|
        raise ArgumentError, "invalid criterion contract draft fields for #{id}" unless
          contract.keys.sort == PRIORITY_DRAFT_CONTRACT_FIELDS

        Assurance.validate_contract!(id, contract)
      end
      true
    rescue KeyError, TypeError, Assurance::InvalidAssurance => error
      raise ArgumentError, "invalid priority criterion contract drafts: #{error.message}"
    end

    def validate_priority_proposals_against_snapshot!(review, plan)
      rows = review.fetch(:issues).to_h { |row| [row.fetch(:number), row] }
      %w[33 36 95].each do |number|
        proposal_issue = plan.fetch("issues").fetch(number)
        snapshot_issue = rows.fetch(Integer(number))
        unless proposal_issue.fetch("revision") == snapshot_issue.fetch(:revision) &&
               proposal_issue.fetch("body_sha256") == snapshot_issue.fetch(:body_sha256)
          raise ArgumentError, "priority proposal snapshot issue drift for ##{number}"
        end
        proposal_criteria = proposal_issue.fetch("criteria")
        snapshot_requests = snapshot_issue.fetch(:contract_requests)
        unless proposal_criteria.keys.sort == snapshot_requests.keys.select { |id| id.start_with?(number + ".") }.sort
          raise ArgumentError, "priority proposal snapshot criterion drift for ##{number}"
        end
        proposal_criteria.each do |id, entry|
          unless entry.fetch("request") == snapshot_requests.fetch(id)
            raise ArgumentError, "priority proposal snapshot request drift for #{id}"
          end
        end
      end
      true
    rescue KeyError, TypeError => error
      raise ArgumentError, "invalid priority proposal snapshot binding: #{error.message}"
    end

    def stale_plan_numbers
      { "stale_foundation" => FOUNDATION_ISSUES, "stale_application" => APPLICATION_ISSUES,
        "stale_review" => REVIEW_ISSUES }
    end

    def validate_priority_contracts!(plan)
      expected_fields = %w[close_allowed commands issues kind repository_id]
      unless plan.keys.sort == expected_fields && plan.fetch("kind") == "contract_proposals" &&
             plan.fetch("close_allowed") == false
        raise ArgumentError, "invalid priority proposal plan identity or authority"
      end

      commands = plan.fetch("commands")
      tracked_paths = tracked_ruby_test_paths
      unless commands.is_a?(Hash) && commands.values.all? do |command|
               if command == PRIORITY_CONTRACT_COMMANDS.fetch("rf36_real_rails_d11")
                 valid_test_command?(command) && tracked_rails_d11_test?
               else
                 valid_test_command?(command) && tracked_ruby_test?(command.split[1], tracked_paths)
               end
             end
        raise ArgumentError, "invalid priority proposal test commands"
      end

      required = { "33" => "33.RF.33.C1", "36" => "36.RF.36.C1",
                   "95" => %w[95.G101 95.G102] }
      used_commands = Set.new
      required.each do |issue, criterion_ids|
        criteria = plan.fetch("issues").fetch(issue).fetch("criteria")
        Array(criterion_ids).each do |id|
          entry = criteria.fetch(id)
          expected_entry_fields = %w[acceptance_expectation checks evidence_requirements expected_proposition
                                    negative_control remaining_work request]
          unless entry.keys.sort == expected_entry_fields
            raise ArgumentError, "invalid priority contract fields for #{id}"
          end

          checks = entry.fetch("checks")
          unless checks.is_a?(Array) && !checks.empty? && checks.uniq == checks &&
                 checks.all? { |command_id| commands.key?(command_id) } &&
                 checks == PRIORITY_CONTRACT_CHECKS.fetch(id)
            raise ArgumentError, "invalid priority contract commands for #{id}"
          end
          unless entry.fetch("acceptance_expectation").eql?(PRIORITY_ACCEPTANCE_EXPECTATIONS.fetch(id))
            raise ArgumentError, "missing or altered independent acceptance expectation for #{id}"
          end
          used_commands.merge(checks)

          requirements = entry.fetch("evidence_requirements")
          unless requirements.is_a?(Array) && !requirements.empty? &&
                 requirements.all? { |requirement| requirement.is_a?(String) && !requirement.strip.empty? }
            raise ArgumentError, "invalid priority evidence requirements for #{id}"
          end
          %w[expected_proposition negative_control remaining_work].each do |field|
            value = entry.fetch(field)
            unless value.is_a?(String) && !value.strip.empty?
              raise ArgumentError, "invalid priority #{field} for #{id}"
            end
          end
        end
      end
      unless commands.keys.to_set == used_commands
        raise ArgumentError, "unused or missing priority proposal test commands"
      end
      unless commands == PRIORITY_CONTRACT_COMMANDS
        raise ArgumentError, "priority proposal command catalog differs from the fixed test contract"
      end
      validate_priority_rf36_database_expectation!
      true
    end

    def validate_priority_rf36_database_expectation!(root = File.expand_path("../..", R::ROOT))
      expanded_root = File.expand_path(root)
      if File.symlink?(expanded_root)
        raise ArgumentError, "RF36 database expectation root must not resolve through a link"
      end
      canonical_root = File.realpath(expanded_root)
      unless same_canonical_path?(canonical_root, expanded_root)
        raise ArgumentError, "RF36 database expectation root must not resolve through a link"
      end
      path = File.join(canonical_root, PRIORITY_RF36_DATABASE_EXPECTATION_PATH)
      cursor = canonical_root
      PRIORITY_RF36_DATABASE_EXPECTATION_PATH.split("/").each do |component|
        cursor = File.join(cursor, component)
        if File.symlink?(cursor)
          raise ArgumentError, "RF36 database expectation must not resolve through a link"
        end
      end
      unless File.file?(path)
        raise ArgumentError, "missing independent RF36 database expectation: #{PRIORITY_RF36_DATABASE_EXPECTATION_PATH}"
      end
      unless same_canonical_path?(File.realpath(path), path)
        raise ArgumentError, "RF36 database expectation must not resolve through a link"
      end
      unless Digest::SHA256.file(path).hexdigest == PRIORITY_RF36_DATABASE_EXPECTATION_SHA256
        raise ArgumentError, "independent RF36 database expectation digest mismatch"
      end
      true
    end

    def same_canonical_path?(actual, expected)
      if RUBY_PLATFORM.match?(/mswin|mingw|cygwin/i)
        actual.casecmp?(expected)
      else
        actual == expected
      end
    end

    def validate_compact_plan!(name, plan, numbers, rows, history, repository_id)
      unless plan.keys.sort == %w[close_allowed commands issues kind repository_id].sort
        raise ArgumentError, "unknown #{name} proposal fields"
      end
      unless plan.fetch("kind") == "contract_proposals" && plan.fetch("close_allowed") == false &&
             plan.fetch("repository_id") == repository_id
        raise ArgumentError, "invalid #{name} proposal identity or authority"
      end
      issues = plan.fetch("issues")
      commands = plan.fetch("commands")
      unless commands.is_a?(Hash) && commands.values.all? { |command| valid_test_command?(command) }
        raise ArgumentError, "invalid #{name} test commands"
      end
      tracked_paths = tracked_ruby_test_paths
      drift = {}
      count = 0
      used_commands = Set.new
      (numbers.map(&:to_s) | issues.keys).each do |key|
        number = Integer(key, 10)
        unless numbers.include?(number) && issues.key?(key) && rows.key?(number) && history.key?(number)
          drift[number] = ["issue_membership"]
          next
        end
        proposal = issues.fetch(key)
        unless proposal.keys.sort == %w[body_sha256 criteria revision].sort
          drift[number] = ["proposal_fields"]
          next
        end
        row = rows.fetch(number)
        old = history.fetch(number)
        changes = %w[revision body_sha256].reject do |field|
          proposal.fetch(field) == row.fetch(field.to_sym) && old.fetch(field.to_sym) == row.fetch(field.to_sym)
        end
        criteria = proposal.fetch("criteria")
        requests = row.fetch(:contract_requests)
        count += criteria.size
        (criteria.keys | requests.keys | old.fetch(:contract_requests).keys).each do |id|
          entry = criteria[id]
          request = requests[id]
          unless entry && request && request == old.fetch(:contract_requests)[id] &&
                 entry.fetch("body_id") == request.fetch("body_id") &&
                 entry.fetch("normalized_sha256") == request.fetch("normalized_sha256")
            changes << id
            next
          end
          checks = entry.fetch("checks")
          used_commands.merge(checks) if checks.is_a?(Array)
          checks_valid = checks.is_a?(Array) && !checks.empty?
          if checks_valid
            checks_valid = checks.all? do |id|
              command = commands[id]
              match = command.match(%r{\Aruby (test/[A-Za-z0-9_]+_test\.rb) --seed ([1-9][0-9]*)\z}) if command.is_a?(String)
              match && tracked_ruby_test?(match[1], tracked_paths)
            end
          end
          checks_valid &&= checks.uniq == checks && checks.all? { |command_id| commands.key?(command_id) }
          allowed_criterion_fields = %w[body_id checks expected_proposition negative_control normalized_sha256 remaining_work]
          checks_valid &&= (entry.keys - allowed_criterion_fields).empty?
          unless checks_valid
            changes << "#{id}:checks"
          end
          %w[expected_proposition negative_control remaining_work].each do |field|
            changes << "#{id}:#{field}" unless entry[field].is_a?(String) && !entry[field].strip.empty?
          end
          changes << "#{id}:approval" if entry.keys.any? { |field| field.match?(/approval|approved|claim/i) }
        end
        drift[number] = changes.uniq unless changes.empty?
      end
      drift[:commands] = ["unused_command"] unless commands.keys.to_set == used_commands
      [count, drift]
    end

    def tracked_ruby_test?(path, tracked_paths)
      return false unless path.is_a?(String) && path.match?(%r{\Atest/[A-Za-z0-9_./-]+_test\.rb\z})

      root = File.expand_path("../..", R::ROOT)
      absolute = File.expand_path(path, root)
      return false unless absolute.start_with?(File.join(root, "test") + File::SEPARATOR)
      return false unless File.file?(absolute) && !File.zero?(absolute)
      return false if File.symlink?(absolute)

      tracked_paths.include?(path)
    end

    def tracked_ruby_test_paths
      root = File.expand_path("../..", R::ROOT)
      output, status = Open3.capture2(CheckoutGit::ENVIRONMENT, "git", "ls-tree", "-r", "--name-only", "HEAD", "--", "test", chdir: root)
      raise ArgumentError, "cannot inspect tracked Ruby tests" unless status.success?

      output.lines.map(&:chomp).to_set
    end

    def tracked_rails_d11_test?
      root = File.expand_path("../..", R::ROOT)
      path = "rails_example/test/active_record_request_test.rb"
      absolute = File.expand_path(path, root)
      return false unless absolute.start_with?(File.join(root, "rails_example", "test") + File::SEPARATOR)
      return false unless File.file?(absolute) && !File.zero?(absolute) && !File.symlink?(absolute)

      output, status = Open3.capture2(CheckoutGit::ENVIRONMENT, "git", "ls-tree", "-r", "--name-only", "HEAD", "--", path, chdir: root)
      status.success? && output.lines.map(&:chomp).include?(path)
    end

    def valid_test_command?(command)
      return false unless command.is_a?(String)
      return true if command == PRIORITY_CONTRACT_COMMANDS.fetch("rf36_real_rails_d11")

      match = command.match(%r{\Aruby test/[A-Za-z0-9_]+_test\.rb --seed ([1-9][0-9]*)\z})
      match && Integer(match[1], 10).positive?
    end

    # The compact Rails proposals omit dependencies and mandatory flags.
    # Recover those fields from the historical snapshot, never from live input.
    def bindings(snapshot, now: Time.now.utc, numbers: :migration)
      migration = R.build(snapshot, :migration, now: now)
      draft = AssuranceMigrationDraft.build(snapshot, JSON.parse(JSON.generate(migration)), now: now)
      pending = draft.fetch("candidate").fetch("criterion_contracts").fetch("pending_contracts")
      migration.fetch(:issues).each do |row|
        row[:contract_requests] = row.fetch(:contract_requests).to_h { |id, _| [id, pending.fetch(id)] }
      end
      return migration if numbers == :migration

      selected = numbers.to_set
      migration.merge(issues: migration.fetch(:issues).select { |row| selected.include?(row.fetch(:number)) })
    end

    def baseline(numbers: :migration)
      snapshot = R::S.catalog_file(File.join(R::ROOT, "github_issue_state.json"))
      bindings(snapshot, now: Time.iso8601(snapshot.fetch("captured_at")), numbers: numbers)
    end

    def compare(review, plans, original)
      validate_priority_contracts!(plans.fetch("priority"))
      validate_priority_criterion_contract_drafts!(plans.fetch("priority_drafts"), plans.fetch("priority"))
      rows = review.fetch(:issues).to_h { |row| [row.fetch(:number), row] }
      history = original.fetch(:issues).to_h { |row| [row.fetch(:number), row] }
      catalog = R::S.catalog_file(File.join(R::ROOT, "issues.json"))
      missing = R::PARTIAL_58 - catalog.fetch("issues").map { |entry| entry.fetch("number") }
      drift = {}
      count = 0
      { "priority" => [33, 36, 95], "rails" => missing }.each do |name, numbers|
        plan = plans.fetch(name)
        unless plan.fetch("kind") == "contract_proposals" && plan.fetch("close_allowed") == false &&
               plan.fetch("repository_id") == review.fetch(:repository_id)
          raise ArgumentError, "invalid #{name} proposal identity or authority"
        end
        issues = plan.fetch("issues")
        (numbers.map(&:to_s) | issues.keys).each do |key|
          number = Integer(key, 10)
          unless numbers.include?(number) && issues.key?(key) && rows.key?(number)
            drift[number] = ["issue_membership"]
            next
          end
          proposal = issues.fetch(key)
          row = rows.fetch(number)
          old = history.fetch(number)
          changes = %i[revision body_sha256].reject do |field|
            proposal.fetch(field.to_s) == row.fetch(field) && old.fetch(field) == row.fetch(field)
          end.map(&:to_s)
          criteria = proposal.fetch("criteria")
          requests = row.fetch(:contract_requests)
          previous = old.fetch(:contract_requests)
          count += criteria.size
          (criteria.keys | requests.keys | previous.keys).each do |id|
            entry = criteria[id]
            request = requests[id]
            unless entry && request && request == previous[id]
              changes << id
              next
            end
            matches = if name == "priority"
                        entry.fetch("request") == request
                      else
                        %w[body_id normalized_sha256].all? { |k| entry.fetch(k) == request.fetch(k) }
                      end
            changes << id unless matches
          end
          drift[number] = changes unless changes.empty?
        end
      end
      { kind: "proposal_scope_only", close_allowed: false, execution: "not_run",
        checkout_head: review.fetch(:checkout_head), snapshot_sha256: review.fetch(:snapshot_sha256),
        conditions: count, drift: drift }
    end

    def compare_partial_58(review, plans, original)
      result = compare(review, plans, original)
      rows = review.fetch(:issues).to_h { |row| [row.fetch(:number), row] }
      history = original.fetch(:issues).to_h { |row| [row.fetch(:number), row] }
      drift = result.fetch(:drift).dup
      compact_count = 0
      stale_plan_numbers.each do |name, numbers|
        unless plans.key?(name)
          raise ArgumentError, "missing #{name} proposal plan"
        end
        count, plan_drift = validate_compact_plan!(name, plans.fetch(name), numbers, rows, history,
                                                   review.fetch(:repository_id))
        compact_count += count
        drift.merge!(plan_drift)
      end
      unless review.fetch(:issues).map { |row| row.fetch(:number) }.sort == PARTIAL_58_WITH_95.sort
        raise ArgumentError, "partial-58 review must contain exactly 58 issues plus #95"
      end
      extra_95 = plans.fetch("priority").fetch("issues").fetch("95").fetch("criteria").size
      raise ArgumentError, "legacy proposal count drift: expected 244, got #{result.fetch(:conditions)}" unless result.fetch(:conditions) == 244
      total = result.fetch(:conditions) + compact_count
      raise ArgumentError, "partial-58 condition count drift: expected 360, got #{total}" unless total == 360
      { kind: "proposal_scope_only", close_allowed: false, execution: "not_run",
        checkout_head: review.fetch(:checkout_head), snapshot_sha256: review.fetch(:snapshot_sha256),
        partial_58_issues: 58, extra_issue: 95, conditions_58: total - extra_95,
        conditions_extra_95: extra_95, conditions: total,
        compact_plan_conditions: compact_count, drift: drift }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    unless [1, 2, 3].include?(ARGV.size)
      raise ArgumentError, "Usage: ruby tools/assurance_proposal_review.rb SNAPSHOT [--partial-58 | --emit-drafts OUTPUT.json]"
    end
    if ARGV.size == 2 && ARGV[1] != "--partial-58"
      raise ArgumentError, "unknown option #{ARGV[1]}"
    end
    if ARGV.size == 3 && ARGV[1] != "--emit-drafts"
      raise ArgumentError, "unknown option #{ARGV[1]}"
    end

    checker = RailsFormal::AssuranceProposalReview
    snapshot = checker::R::S.catalog_file(ARGV.first)
    if ARGV[1] == "--emit-drafts"
      raise ArgumentError, "--emit-drafts needs one output path" unless ARGV.size == 3

      output = File.expand_path(ARGV[2])
      raise ArgumentError, "draft output cannot be a symlink" if File.symlink?(output)
      output = File.join(File.realpath(File.dirname(output)), File.basename(output))
      resolved_output = File.exist?(output) ? File.realpath(output) : output
      protected = %w[criterion_contracts.json issues.json resolution.json audit_findings.json priority_contract_proposals.json]
                    .map { |name| File.realpath(File.join(checker::R::ROOT, name)) }
      protected << File.realpath(ARGV.first)
      if protected.any? { |path| path.casecmp?(resolved_output) }
        raise ArgumentError, "draft output cannot replace an active ledger"
      end
      review = checker.bindings(snapshot)
      plan = checker.plans.fetch("priority")
      checker.validate_priority_contracts!(plan)
      checker.validate_priority_proposals_against_snapshot!(review, plan)
      drafts = checker.build_priority_criterion_contract_drafts(plan)
      checker.validate_priority_criterion_contract_drafts!(drafts, plan)
      File.open(output, File::WRONLY | File::CREAT | File::EXCL, 0o600) do |file|
        file.write(JSON.pretty_generate(drafts) + "\n")
      end
      puts JSON.pretty_generate({ "kind" => drafts.fetch("kind"), "output" => output,
                                  "reviewed_snapshot_sha256" => review.fetch(:snapshot_sha256),
                                  "source_snapshot_sha256" => drafts.dig("source_snapshot", "sha256"),
                                  "close_allowed" => false, "review_state" => "not_reviewed" })
      exit 0
    end
    partial = ARGV[1] == "--partial-58"
    numbers = partial ? checker::PARTIAL_58_WITH_95 : :migration
    review = checker.bindings(snapshot, numbers: numbers)
    result = partial ? checker.compare_partial_58(review, checker.plans, checker.baseline(numbers: numbers)) :
                       checker.compare(review, checker.plans, checker.baseline)
    puts JSON.pretty_generate(result)
    exit 1 unless result.fetch(:drift).empty?
  rescue ArgumentError, KeyError, SystemCallError, JSON::ParserError => error
    warn "proposal review: #{error.message}"
    exit 2
  end
end
