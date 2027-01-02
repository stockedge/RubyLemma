# frozen_string_literal: true

require "digest"
require_relative "checkout_git"
require_relative "integer_bounds"
require_relative "semantic_diff"
require "fileutils"
require "json"
require "socket"
require "open3"
require "rbconfig"
require "timeout"
require "tmpdir"
require "tempfile"

module RailsFormal
  # Risk-based verification planning, generated property tests, independent
  # oracle aggregation, exploration reports, and mutation testing. These are
  # deliberately separate from the proof pipeline: a model check or a generated
  # test never replaces a kernel-checked theorem, and a timeout is never a
  # successful mutation kill.
  module VerificationPortfolio
    PLAN_METHODS = %w[normal_test pbt model_check theorem contract_test differential].freeze
    RISK_DIMENSIONS = %w[crud computation authorization isolation approval synchronization concurrency dependency_boundary].freeze
    RISK_LEVELS = %w[low medium high].freeze

    # Machine-readable recommendation matrix for #33. The methods listed for a
    # level are cumulative: a high risk also requires the medium and low
    # methods for that dimension. The matrix is intentionally data, not prose,
    # so CI can report a missing method for every property without a human
    # interpreting a document.
    RISK_MATRIX = {
      "crud" => {
        "rationale" => "CRUD mistakes are cheap to execute and are not covered by a model of another layer.",
        "methods" => {
          "low" => ["normal_test"],
          "medium" => ["normal_test"],
          "high" => ["normal_test", "differential"]
        },
        "out_of_scope" => ["database engine crash recovery", "multi-process cache coherence"]
      },
      "computation" => {
        "rationale" => "A calculation can be wrong at boundaries and in composition; normal examples alone do not distinguish a rewritten formula.",
        "methods" => {
          "low" => ["normal_test"],
          "medium" => ["normal_test"],
          "high" => ["normal_test", "pbt", "theorem"]
        },
        "out_of_scope" => ["floating-point reassociation and platform math libraries"]
      },
      "authorization" => {
        "rationale" => "Authorization errors are security defects; a passing example does not establish denial for every actor and resource.",
        "methods" => {
          "low" => ["normal_test"],
          "medium" => ["normal_test"],
          "high" => ["normal_test", "pbt", "model_check", "theorem"]
        },
        "out_of_scope" => ["identity-provider compromise", "database administrator bypass"]
      },
      "isolation" => {
        "rationale" => "Isolation failures are ordering and scope dependent, so a model check is required in addition to examples.",
        "methods" => {
          "low" => ["normal_test"],
          "medium" => ["normal_test"],
          "high" => ["normal_test", "model_check"]
        },
        "out_of_scope" => ["DBMS snapshot-isolation implementation internals", "cross-data-center replication lag"]
      },
      "approval" => {
        "rationale" => "Approval combines authorization, balance, and replay/idempotency; independent generation and a state model are required.",
        "methods" => {
          "low" => ["normal_test"],
          "medium" => ["normal_test"],
          "high" => ["normal_test", "pbt", "model_check"]
        },
        "out_of_scope" => ["manual approval by support staff outside the application"]
      },
      "synchronization" => {
        "rationale" => "Retries and duplicate delivery are visible only across repeated operations, which a state model can explore.",
        "methods" => {
          "low" => ["normal_test"],
          "medium" => ["normal_test"],
          "high" => ["normal_test", "model_check"]
        },
        "out_of_scope" => ["network partition semantics of the message broker"]
      },
      "concurrency" => {
        "rationale" => "Interleavings are not enumerated by sequential examples; the model records which interleavings were explored.",
        "methods" => {
          "low" => ["normal_test"],
          "medium" => ["normal_test", "model_check"],
          "high" => ["normal_test", "model_check"]
        },
        "out_of_scope" => ["OS scheduler and CPU memory-model behavior", "DBMS lock-manager implementation"]
      },
      "dependency_boundary" => {
        "rationale" => "A dependency boundary needs a contract test plus differential comparison against an independent implementation.",
        "methods" => {
          "low" => ["normal_test"],
          "medium" => ["normal_test", "contract_test"],
          "high" => ["normal_test", "contract_test", "differential"]
        },
        "out_of_scope" => ["vendor service outage behaviour outside the retry contract"]
      }
    }.freeze

    METHOD_SEMANTICS = {
      "normal_test" => "example-based implementation test",
      "pbt" => "generated property test over the implementation",
      "model_check" => "finite/bounded/simulated/inductive exploration of a model",
      "theorem" => "kernel-checked proof of a formal statement",
      "contract_test" => "dependency contract or adapter conformance test",
      "differential" => "comparison against an independent implementation or oracle"
    }.freeze

    SUPPLEMENTAL_METHODS = {
      "abstract_interpretation" => {
        "triggers" => %w[computation crud synchronization],
        "related_issues" => [176, 177],
        "independent_check" => "Compare inferred numeric/state bounds with independently authored boundary expectations."
      },
      "symbolic_execution" => {
        "triggers" => %w[authorization isolation approval synchronization concurrency],
        "related_issues" => [176, 177],
        "independent_check" => "Replay solver witnesses against the implementation with independently selected identities and event order."
      },
      "fuzzing" => {
        "triggers" => %w[computation dependency_boundary concurrency crud],
        "related_issues" => [177, 180],
        "independent_check" => "Check generated inputs against an independently authored oracle and retain a minimized mutant-killing case."
      },
      "external_certificate" => {
        "triggers" => ["theorem"],
        "related_issues" => [176, 180],
        "independent_check" => "Verify the certificate proposition and assumptions independently against the source rule."
      }
    }.freeze

    class InvalidPlan < ArgumentError; end
    class InvalidContract < ArgumentError; end
    class InvalidOracleReport < ArgumentError; end
    class InvalidExplorationReport < ArgumentError; end
    class MutationError < ArgumentError; end

    module_function

    # ---------------------------------------------------------------------
    # #33 Risk-based verification plan & typed execution evaluation
    # ---------------------------------------------------------------------
    PLAN_HASH_PATTERN = /\A[0-9a-f]{64}\z/
    ALLOWED_LEAN_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    TRIVIAL_COMMANDS = %w[true : pass].freeze
    IMPLEMENTATION_METHODS = %w[normal_test pbt contract_test differential].freeze
    MODEL_FORMAL_METHODS = %w[model_check theorem].freeze
    MODEL_CHECK_SCOPES = %w[exhaustive inductive bounded simulation].freeze

    # Pure planning stage: declares required methods per property from the risk
    # matrix without claiming any execution has passed.
    def declare_verification_plan(registry)
      raise InvalidPlan, "plan registry must be an object" unless registry.is_a?(Hash)
      properties = registry.fetch("properties")
      raise InvalidPlan, "properties must be a nonempty array" unless properties.is_a?(Array) && !properties.empty?

      seen_ids = {}
      required_dims = Array(registry["required_risk_dimensions"])
      require_all_dims = registry["require_all_risk_dimensions"] == true
      rows = properties.map do |property|
        validate_property!(property)
        pid = property.fetch("id")
        raise InvalidPlan, "duplicate property id #{pid.inspect}" if seen_ids[pid]
        seen_ids[pid] = true

        risks = property.fetch("risks")
        missing_dims = if require_all_dims
          RISK_DIMENSIONS - risks.keys
        else
          required_dims - risks.keys
        end
        required = required_methods(risks)
        out_of_scope = validate_out_of_scope!(property, required)
        {
          "id" => pid,
          "description" => property.fetch("description"),
          "spec_sha256" => property["spec_sha256"],
          "subject_sha256" => property["subject_sha256"],
          "subject_path" => property["subject_path"],
          "risks" => risks,
          "undeclared_risk_dimensions" => RISK_DIMENSIONS - risks.keys,
          "missing_required_risk_dimensions" => missing_dims,
          "required_methods" => required,
          "out_of_scope" => out_of_scope,
          "rationale" => rationale(risks)
        }
      end
      {
        "schema_version" => 2,
        "kind" => "rails_formal_verification_plan_declaration",
        "method_count" => PLAN_METHODS.length,
        "methods" => METHOD_SEMANTICS,
        "risk_matrix" => RISK_MATRIX,
        "properties" => rows
      }
    end

    def verification_plan(registry, root: Dir.pwd, allow_live_fuzzing: false, live_fuzzing_root: nil,
                          allow_live_abstract_interpretation: false, allow_live_symbolic_execution: false,
                          allow_live_external_certificate: false)
      declaration = declare_verification_plan(registry)
      raw_properties = registry.fetch("properties")
      seen_executions = {}

      rows = declaration.fetch("properties").each_with_index.map do |plan_row, idx|
        property = raw_properties[idx]
        required = plan_row.fetch("required_methods")
        out_of_scope = plan_row.fetch("out_of_scope")
        missing_dims = plan_row.fetch("missing_required_risk_dimensions")
        present = property.fetch("methods", {})
        evidence_checks = {}

        statuses = PLAN_METHODS.to_h do |method|
          declared_status = present.fetch(method, "not_run")
          evidence = property.dig("method_evidence", method)
          check = verify_method_evidence(method, evidence, property, root: root, seen_executions: seen_executions)
          evidence_checks[method] = check
          status = if declared_status == "passed"
            check[:valid] ? "passed" : check[:status]
          elsif %w[failed skipped timeout unknown incomplete not_run unverified stale].include?(declared_status)
            declared_status
          else
            "unknown"
          end
          [method, status]
        end

        missing = required.reject { |method| statuses[method] == "passed" }
        # The registry supplies requests and reasons, never independent approval.
        requested = Array(property["allowed_gaps"])
        raw_rationales = Array(property["gap_rationale"])
        unapproved_gaps = requested & missing
        unexpected = missing
        stale_methods = statuses.select { |_m, s| s == "stale" }.keys
        review_required = !missing_dims.empty? || !unapproved_gaps.empty? || !stale_methods.empty?

        prop_status = if !unexpected.empty? || !stale_methods.empty?
          "gap"
        elsif !missing_dims.empty?
          "review_required"
        else
          "planned_complete"
        end

        impl_req = required & IMPLEMENTATION_METHODS
        model_req = required & MODEL_FORMAL_METHODS
        {
          "id" => plan_row.fetch("id"),
          "description" => plan_row.fetch("description"),
          "risks" => plan_row.fetch("risks"),
          "undeclared_risk_dimensions" => plan_row.fetch("undeclared_risk_dimensions"),
          "missing_required_risk_dimensions" => missing_dims,
          "required_methods" => required,
          "methods" => statuses,
          "supplemental_methods" => supplemental_method_results(
            property, plan_row.fetch("risks"), required,
            allow_live_fuzzing: allow_live_fuzzing, live_fuzzing_root: live_fuzzing_root,
            allow_live_abstract_interpretation: allow_live_abstract_interpretation,
            allow_live_symbolic_execution: allow_live_symbolic_execution,
            allow_live_external_certificate: allow_live_external_certificate, root: root
          ),
          "method_evidence" => property["method_evidence"] || {},
          "method_results" => PLAN_METHODS.to_h do |method|
            [method, {
              "required" => required.include?(method),
              "out_of_scope" => out_of_scope.include?(method),
              "guarantee_scope" => IMPLEMENTATION_METHODS.include?(method) ? "implementation" : "model_or_formal",
              "status" => statuses.fetch(method),
              "evidence_valid" => evidence_checks.fetch(method)[:valid],
              "rejection_reasons" => evidence_checks.fetch(method)[:reasons],
              "evidence" => property.dig("method_evidence", method)
            }]
          end,
          "guarantee_breakdown" => {
            "implementation" => {
              "required" => impl_req,
              "passed" => impl_req.select { |m| statuses[m] == "passed" },
              "missing" => impl_req.reject { |m| statuses[m] == "passed" }
            },
            "model_or_formal" => {
              "required" => model_req,
              "passed" => model_req.select { |m| statuses[m] == "passed" },
              "missing" => model_req.reject { |m| statuses[m] == "passed" }
            }
          },
          "missing_or_incomplete" => missing,
          "allowed_gaps" => [],
          "unapproved_gaps" => unapproved_gaps,
          "stale_methods" => stale_methods,
          "gap_rationale" => unapproved_gaps.to_h { |method| [method, raw_rationales[requested.index(method)]] },
          "unexpected_gaps" => unexpected,
          "out_of_scope" => out_of_scope,
          "review_required" => review_required,
          "status" => prop_status,
          "rationale" => plan_row.fetch("rationale")
        }
      end

      method_totals = PLAN_METHODS.to_h do |method|
        [method, {
          "required" => rows.count { |row| row.fetch("required_methods").include?(method) },
          "passed" => rows.count { |row| row.fetch("methods").fetch(method) == "passed" },
          "missing" => rows.count { |row| row.fetch("required_methods").include?(method) && row.fetch("methods").fetch(method) != "passed" },
          "out_of_scope" => rows.count { |row| row.fetch("out_of_scope").include?(method) }
        }]
      end
      ci_missing = rows.flat_map do |row|
        row.fetch("unexpected_gaps").map do |method|
          { "id" => row.fetch("id"), "method" => method, "declared_gap" => false,
            "status" => row.dig("methods", method),
            "command" => "ruby tools/verification_portfolio.rb plan --input REGISTRY.json" }
        end
      end
      review_rows = rows.select { |row| row.fetch("review_required") }.map { |row| row.fetch("id") }
      overall_status = if rows.any? { |row| row.fetch("status") == "gap" }
        "gaps"
      elsif rows.any? { |row| row.fetch("status") == "review_required" }
        "review_required"
      elsif rows.all? { |row| row.fetch("status") == "planned_complete" }
        "complete"
      else
        "complete_with_declared_gaps"
      end

      {
        "schema_version" => 2,
        "kind" => "rails_formal_verification_plan",
        "method_count" => PLAN_METHODS.length,
        "methods" => METHOD_SEMANTICS,
        "risk_matrix" => RISK_MATRIX,
        "plan_declaration" => declaration,
        "properties" => rows,
        "method_totals" => method_totals,
        "gaps" => rows.reject { |row| row.fetch("unexpected_gaps").empty? }.map { |row| row.fetch("id") },
        "declared_gaps" => rows.flat_map { |row| row.fetch("allowed_gaps").map { |method| "#{row.fetch('id')}:#{method}" } },
        "review_required" => review_rows,
        "ci" => {
          "missing" => ci_missing,
          "declared_gaps" => rows.flat_map do |row|
            row.fetch("allowed_gaps").map { |method| { "id" => row.fetch("id"), "method" => method, "declared_gap" => true } }
          end,
          "review_required" => review_rows,
          "exit_code" => ci_missing.empty? && review_rows.empty? ? 0 : 1,
          "strict_exit_code" => rows.any? { |row| !row.fetch("missing_or_incomplete").empty? || row.fetch("review_required") } ? 1 : 0,
          "note" => "Registry rationales request review. Missing required methods fail both normal and strict CI."
        },
        "status" => overall_status,
        "limitations" => [
          "A method marked passed is evidence for that property only; it does not imply another method or a whole-application guarantee.",
          "Missing methods are reported as gaps instead of being replaced by a passing model check.",
          "Out-of-scope methods are listed explicitly and do not count as completed.",
          "The risk matrix is a recommendation for the named dimensions; an unfamiliar domain still needs a human risk review."
        ]
      }
    end

    # CI view of a plan. It reports every missing required method, including
    # declared gaps, and distinguishes them from unexpected gaps.
    def verification_ci(registry, root: Dir.pwd, strict: false, allow_live_fuzzing: false, live_fuzzing_root: nil,
                        allow_live_abstract_interpretation: false, allow_live_symbolic_execution: false,
                        allow_live_external_certificate: false)
      plan = verification_plan(registry, root: root, allow_live_fuzzing: allow_live_fuzzing,
                               live_fuzzing_root: live_fuzzing_root,
                               allow_live_abstract_interpretation: allow_live_abstract_interpretation,
                               allow_live_symbolic_execution: allow_live_symbolic_execution,
                               allow_live_external_certificate: allow_live_external_certificate)
      missing = plan.fetch("ci").fetch("missing")
      declared = plan.fetch("ci").fetch("declared_gaps")
      review = plan.fetch("ci").fetch("review_required")
      failures = strict ? missing + declared : missing
      passed = failures.empty? && review.empty?
      {
        "schema_version" => 2,
        "kind" => "rails_formal_verification_ci",
        "status" => passed ? "passed" : "failed",
        "strict" => strict,
        "unexpected_gaps" => missing,
        "declared_gaps" => declared,
        "review_required" => review,
        "exit_code" => passed ? 0 : 1,
        "method_totals" => plan.fetch("method_totals"),
        "plan_status" => plan.fetch("status")
      }
    end

    def validate_out_of_scope!(property, required)
      value = property["out_of_scope"]
      return [] if value.nil?
      raise InvalidPlan, "property #{property['id']} out_of_scope must be an array of method names" unless value.is_a?(Array)

      invalid = value - PLAN_METHODS
      raise InvalidPlan, "property #{property['id']} has unknown out_of_scope methods: #{invalid.join(', ')}" unless invalid.empty?

      conflicts = value & required
      unless conflicts.empty?
        raise InvalidPlan, "property #{property['id']} marks required methods out_of_scope: #{conflicts.join(', ')}"
      end

      value
    end

    def method_evidence_valid?(evidence, root, method: nil, property: nil)
      verify_method_evidence(method, evidence, property || {}, root: root)[:valid]
    end

    # A serialized report can describe a run, but cannot authorize a pass.
    # Only the local runner constructs these properties, with the original
    # declaration, evidence and source snapshot bound together.
    class ExecutedProperty < Hash
      def initialize(property, root, snapshot)
        super()
        update(property)
        @root = File.realpath(root).freeze
        @digest = Digest::SHA256.hexdigest(JSON.generate(self)).freeze
        @snapshot = snapshot
      end

      def current?(root, method, evidence)
        File.realpath(root) == @root && dig("method_evidence", method).equal?(evidence) &&
          Digest::SHA256.hexdigest(JSON.generate(self)) == @digest && @snapshot.call
      rescue SystemCallError
        false
      end

      private_class_method :new
    end
    private_constant :ExecutedProperty

    # Execute one property-bound Minitest case locally. Serialized registry
    # evidence still cannot pass verification_plan; this method builds the
    # private live-execution token only after observing the test process.
    def run_normal_test_evidence(registry, property_id:, root: Dir.pwd, timeout_seconds: 30)
      raise InvalidPlan, "normal_test timeout must be in 0.05..300 seconds" unless
        timeout_seconds.is_a?(Numeric) && (0.05..300).cover?(timeout_seconds)
      properties = registry.fetch("properties")
      declaration = declare_verification_plan(registry)
      index = properties.index { |property| property.fetch("id") == property_id }
      raise InvalidPlan, "unknown property #{property_id.inspect}" unless index

      property = properties.fetch(index)
      plan_row = declaration.fetch("properties").fetch(index)
      raise InvalidPlan, "normal_test is not required for #{property_id.inspect}" unless
        plan_row.fetch("required_methods").include?("normal_test")
      test_name = property["normal_test_name"]
      unless test_name.is_a?(String) && test_name.match?(/\Atest_[A-Za-z0-9_]+\z/)
        raise InvalidPlan, "normal_test requires an exact property normal_test_name"
      end
      test_relative_path = property["normal_test_path"]
      raise InvalidPlan, "normal_test requires a property normal_test_path" unless
        test_relative_path.is_a?(String) && !test_relative_path.strip.empty?

      root_path = File.realpath(root)
      test_path = local_method_path!(root_path, test_relative_path, "test")
      argv = [File.realpath(RbConfig.ruby)]
      test_source = File.read(test_path, encoding: "UTF-8")
      unless test_source.match?(/^\s*def\s+#{Regexp.escape(test_name)}\b/)
        raise InvalidPlan, "normal_test #{test_name} is not declared in #{test_relative_path}"
      end

      spec_sha = property["spec_sha256"]
      raise InvalidPlan, "normal_test requires a valid property spec_sha256" unless
        spec_sha.is_a?(String) && spec_sha.match?(PLAN_HASH_PATTERN)
      subject_path = property["subject_path"]
      subject_sha_expected = property["subject_sha256"]
      unless subject_path.is_a?(String) && subject_sha_expected.is_a?(String) &&
             subject_sha_expected.match?(PLAN_HASH_PATTERN)
        raise InvalidPlan, "normal_test requires a subject_path and subject_sha256"
      end
      subject_file = local_method_path!(root_path, subject_path, "subject")
      subject_sha = Digest::SHA256.file(subject_file).hexdigest
      raise InvalidPlan, "subject_sha256 does not match the live normal_test subject" unless
        subject_sha == subject_sha_expected
      test_sha = Digest::SHA256.file(test_path).hexdigest
      captured = capture_normal_test(argv, root_path, test_path, test_name, subject_file, timeout_seconds)
      summary = captured.fetch("summary")
      subject_loaded = captured.fetch("subject_loaded")
      subject_exercised = captured.fetch("subject_exercised")
      status = if captured.fetch("timed_out")
        "timeout"
      elsif !summary || !subject_loaded || !subject_exercised
        "unknown"
      elsif summary.fetch("runs").zero? || summary.fetch("assertions").zero?
        "unknown"
      elsif summary.values_at("failures", "errors", "skips").any?(&:positive?)
        "failed"
      elsif captured.fetch("exit_code") == 0
        "passed"
      else
        "unknown"
      end
      output_sha = Digest::SHA256.hexdigest(captured.fetch("stdout") + "\0" + captured.fetch("stderr"))
      execution_id = Digest::SHA256.hexdigest(JSON.generate(
        [property_id, test_name, argv, Process.pid, Process.clock_gettime(Process::CLOCK_MONOTONIC), output_sha]
      ))
      evidence = {
        "method_kind" => "normal_test", "property_id" => property_id,
        "execution_id" => execution_id, "path" => relative_method_path(root_path, test_path),
        "artifact_sha256" => test_sha, "command" => argv.join(" "), "argv" => argv,
        "test_name" => test_name, "tested_properties" => [property_id], "result" => status,
        "subject_loaded" => subject_loaded, "subject_exercised" => subject_exercised,
        "runs" => summary&.fetch("runs"), "assertions" => summary&.fetch("assertions"),
        "failures" => summary&.fetch("failures"), "errors" => summary&.fetch("errors"),
        "skips" => summary&.fetch("skips"), "exit_code" => captured.fetch("exit_code"),
        "timed_out" => captured.fetch("timed_out"), "output_sha256" => output_sha,
        "ruby_version" => RUBY_VERSION
      }
      evidence["spec_sha256"] = property["spec_sha256"] if property["spec_sha256"]
      evidence["subject_sha256"] = subject_sha if subject_sha
      property_copy = JSON.parse(JSON.generate(property))
      property_copy["methods"] = property_copy.fetch("methods", {}).merge("normal_test" => status)
      existing_evidence = property_copy.fetch("method_evidence", {})
      raise InvalidPlan, "property method_evidence must be an object" unless existing_evidence.is_a?(Hash)

      property_copy["method_evidence"] = existing_evidence.merge("normal_test" => evidence)
      snapshot = lambda do
        Digest::SHA256.file(test_path).hexdigest == test_sha &&
          (!subject_file || Digest::SHA256.file(subject_file).hexdigest == subject_sha)
      rescue SystemCallError
        false
      end
      bound_property = ExecutedProperty.__send__(:new, property_copy, root_path, snapshot)
      bound_properties = properties.dup
      bound_properties[index] = bound_property
      bound_registry = registry.merge("properties" => bound_properties)
      plan = verification_plan(bound_registry, root: root_path)
      ci = verification_ci(bound_registry, root: root_path, strict: true)
      {
        "schema_version" => 1, "kind" => "rails_formal_local_normal_test_evidence",
        "property_id" => property_id, "test_name" => test_name,
        "execution" => {
          "status" => status, "exit_code" => captured.fetch("exit_code"),
          "timed_out" => captured.fetch("timed_out"), "summary" => summary,
          "subject_loaded" => subject_loaded, "subject_exercised" => subject_exercised,
          "stdout_sha256" => Digest::SHA256.hexdigest(captured.fetch("stdout")),
          "stderr_sha256" => Digest::SHA256.hexdigest(captured.fetch("stderr"))
        },
        "plan" => plan, "ci" => ci
      }
    rescue Errno::ENOENT, Errno::EACCES, SystemCallError => error
      raise InvalidPlan, "normal_test could not execute: #{error.message}"
    end

    def local_method_path!(root, path, kind)
      raise InvalidPlan, "normal_test #{kind} path must be a nonempty string" unless path.is_a?(String) && !path.strip.empty?

      absolute = File.realpath(File.expand_path(path, root))
      prefix = root.end_with?(File::SEPARATOR) ? root : root + File::SEPARATOR
      raise InvalidPlan, "normal_test #{kind} path escapes workspace root" unless absolute == root || absolute.start_with?(prefix)

      absolute
    rescue Errno::ENOENT, Errno::EACCES => error
      raise InvalidPlan, "normal_test #{kind} file is unavailable: #{error.message}"
    end
    private_class_method :local_method_path!

    def relative_method_path(root, path)
      path.delete_prefix(root + File::SEPARATOR).tr("\\", "/")
    end
    private_class_method :relative_method_path

    def capture_normal_test(argv, root, test_path, test_name, subject_path, timeout_seconds)
      Tempfile.create("verification-portfolio-stdout") do |stdout_file|
        Tempfile.create("verification-portfolio-stderr") do |stderr_file|
          Tempfile.create(["verification-portfolio-runner", ".rb"]) do |runner_file|
            Tempfile.create("verification-portfolio-result") do |result_file|
              runner_file.write(<<~RUBY)
                require "json"
                require "minitest"
                $vp_summary = nil
                $vp_subject_exercised = false
                $vp_subject_path = #{subject_path.dump}
                $vp_result_path = #{result_file.path.dump}
                $vp_test_name = #{test_name.to_sym.inspect}
                at_exit do
                  loaded = $LOADED_FEATURES.any? do |feature|
                    begin
                      File.realpath(feature) == File.realpath($vp_subject_path)
                    rescue SystemCallError
                      false
                    end
                  end
                  File.write($vp_result_path, JSON.generate("summary" => $vp_summary,
                    "subject_loaded" => loaded, "subject_exercised" => $vp_subject_exercised))
                end
                require "minitest/autorun"
                class Minitest::SummaryReporter
                  alias_method :verification_portfolio_report, :report
                  def report
                    result = verification_portfolio_report
                    $vp_summary = { "runs" => count, "assertions" => assertions, "failures" => failures,
                                    "errors" => errors, "skips" => skips }
                    result
                  end
                end
                $vp_inside_test = false
                $vp_trace = TracePoint.new(:call, :return) do |event|
                  if event.self.is_a?(Minitest::Test) && event.method_id == $vp_test_name
                    $vp_inside_test = event.event == :call
                  elsif $vp_inside_test && event.event == :call
                    begin
                      $vp_subject_exercised = true if File.realpath(event.path) == File.realpath($vp_subject_path)
                    rescue SystemCallError
                      nil
                    end
                  end
                end
                $vp_trace.enable
                $vp_test_path = #{test_path.dump}
                ARGV.replace(["--name", #{test_name.dump}])
                load $vp_test_path
              RUBY
              runner_file.flush
              command = argv + [runner_file.path]
          options = { chdir: root, out: stdout_file.path, err: stderr_file.path }
          options[:pgroup] = true unless Gem.win_platform?
          pid = Process.spawn(*command, **options)
          deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + timeout_seconds
          timed_out = false
          status = nil
          loop do
            waited = Process.waitpid2(pid, Process::WNOHANG)
            if waited
              status = waited.fetch(1)
              break
            end
            if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
              timed_out = true
              target = Gem.win_platform? ? pid : -pid
              Process.kill("TERM", target) rescue nil
              grace_deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + 0.2
              loop do
                waited = Process.waitpid2(pid, Process::WNOHANG)
                if waited
                  status = waited.fetch(1)
                  break
                end
                break if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= grace_deadline

                sleep 0.01
              end
              unless status
                Process.kill("KILL", target) rescue nil
                status = Process.waitpid2(pid).fetch(1)
              end
              break
            end
            sleep 0.01
          end
          structured = begin
            JSON.parse(File.read(result_file.path, encoding: "UTF-8"))
          rescue JSON::ParserError, Errno::ENOENT
            {}
          end
          {
            "stdout" => File.binread(stdout_file.path).force_encoding(Encoding::UTF_8).scrub,
            "stderr" => File.binread(stderr_file.path).force_encoding(Encoding::UTF_8).scrub,
            "exit_code" => status&.exitstatus, "signal" => status&.termsig, "timed_out" => timed_out,
            "summary" => structured["summary"], "subject_loaded" => structured["subject_loaded"] == true,
            "subject_exercised" => structured["subject_exercised"] == true
          }
            end
          end
        end
      end
    end
    private_class_method :capture_normal_test

    def verify_method_evidence(method, evidence, property, root:, seen_executions: nil)
      reasons = []
      return { valid: false, status: "unverified", reasons: ["missing evidence object"] } unless evidence.is_a?(Hash)

      unless property.instance_of?(ExecutedProperty) && property.current?(root, method, evidence)
        reasons << "missing bound live execution"
      end
      path = evidence["path"]
      command = evidence["command"] || (evidence["argv"].is_a?(Array) ? evidence["argv"].join(" ") : nil)
      result = evidence["result"]
      reasons << "missing or empty path" unless path.is_a?(String) && !path.strip.empty?
      reasons << "missing or empty command" unless command.is_a?(String) && !command.strip.empty?
      reasons << "result must be passed (got #{result.inspect})" unless result == "passed"

      if command.is_a?(String)
        cmd_head = command.strip.split(/\s+/).first.to_s
        if TRIVIAL_COMMANDS.include?(cmd_head) || command.strip.start_with?("echo ", "exit 0")
          reasons << "trivial or no-op command #{command.inspect} is rejected"
        end
      end

      # File existence + root containment + digest binding (Counterexample C)
      expanded_root = File.expand_path(root)
      artifact_digest = evidence["artifact_sha256"] || evidence["sha256"]
      stale = false
      if path.is_a?(String) && !path.strip.empty?
        absolute = File.expand_path(path, expanded_root)
        if !absolute.start_with?("#{expanded_root}/") && absolute != expanded_root
          reasons << "artifact path escapes workspace root"
        elsif !File.file?(absolute)
          reasons << "artifact file does not exist: #{path}"
        else
          actual_sha = Digest::SHA256.file(absolute).hexdigest
          if !artifact_digest.is_a?(String) || !artifact_digest.match?(PLAN_HASH_PATTERN)
            reasons << "missing valid 64-hex artifact_sha256"
          elsif artifact_digest != actual_sha
            reasons << "artifact_sha256 mismatch (file content changed or tampered)"
            stale = true
          end
        end
      end

      # Method kind binding (Counterexample B)
      if method
        ev_kind = evidence["method_kind"]
        if ev_kind != method
          reasons << "method_kind #{ev_kind.inspect} does not match required method #{method.inspect}"
        end
      end

      # Property ID & spec/subject hash binding (Counterexample B & staleness)
      prop_id = property["id"]
      if prop_id
        covered = Array(evidence["covered_properties"])
        ev_prop = evidence["property_id"]
        if ev_prop != prop_id && !covered.include?(prop_id)
          reasons << "evidence property_id #{ev_prop.inspect} does not bind to property #{prop_id.inspect}"
        end
      end

      if property["spec_sha256"] && evidence["spec_sha256"] != property["spec_sha256"]
        reasons << "spec_sha256 mismatch"
        stale = true
      end

      if property["subject_sha256"]
        if evidence["subject_sha256"] != property["subject_sha256"]
          reasons << "subject_sha256 mismatch"
          stale = true
        end
      end
      if property["subject_path"].is_a?(String) && !property["subject_path"].strip.empty?
        subj_abs = File.expand_path(property["subject_path"], expanded_root)
        if File.file?(subj_abs) && evidence["subject_sha256"].is_a?(String)
          actual_subj = Digest::SHA256.file(subj_abs).hexdigest
          if evidence["subject_sha256"] != actual_subj
            reasons << "subject file content drifted from evidence subject_sha256"
            stale = true
          end
        end
      end

      # Cross-property reuse detection (Counterexample B)
      if seen_executions && prop_id && evidence["execution_id"].is_a?(String) && !evidence["execution_id"].strip.empty?
        exec_key = "#{method}:#{evidence['execution_id']}"
        prior_prop = seen_executions[exec_key]
        covered = Array(evidence["covered_properties"])
        if prior_prop && prior_prop != prop_id && !(covered.include?(prop_id) && covered.include?(prior_prop))
          reasons << "execution_id #{evidence['execution_id'].inspect} reused from property #{prior_prop.inspect} without multi-property coverage"
        else
          seen_executions[exec_key] ||= prop_id
        end
      end

      # Method-specific checkers (33.R2)
      case method
      when "normal_test"
        runs = evidence["runs"]
        assertions = evidence["assertions"]
        reasons << "normal_test requires runs >= 1" unless runs.is_a?(Integer) && runs >= 1
        reasons << "normal_test requires assertions >= 1" unless assertions.is_a?(Integer) && assertions >= 1
        reasons << "normal_test requires failures == 0" unless evidence["failures"] == 0
        reasons << "normal_test requires errors == 0" unless evidence["errors"] == 0
        reasons << "normal_test requires skips == 0" unless evidence["skips"] == 0
        if evidence["test_name"].to_s.strip.empty? && Array(evidence["tested_properties"]).empty?
          reasons << "normal_test requires test_name or tested_properties"
        end
      when "pbt"
        trials = evidence["trials"]
        accepted = evidence["accepted"]
        reasons << "pbt requires trials >= 1" unless trials.is_a?(Integer) && trials >= 1
        reasons << "pbt requires accepted >= 1 (non-vacuous)" unless accepted.is_a?(Integer) && accepted >= 1
        reasons << "pbt requires failures == 0" unless evidence["failures"] == 0
        reasons << "pbt requires integer seed" unless evidence["seed"].is_a?(Integer)
      when "model_check"
        states_explored = evidence["states_explored"] || evidence.dig("coverage", "states")
        reasons << "model_check requires states_explored >= 1" unless states_explored.is_a?(Integer) && states_explored >= 1
        reasons << "model_check requires valid model_sha256" unless evidence["model_sha256"].to_s.match?(PLAN_HASH_PATTERN)
        reasons << "model_check requires property_name" if evidence["property_name"].to_s.strip.empty?
        reasons << "model_check requires execution_status == completed" unless evidence["execution_status"] == "completed"
        unless MODEL_CHECK_SCOPES.include?(evidence["scope"])
          reasons << "model_check requires scope in #{MODEL_CHECK_SCOPES.join('/')}"
        end
      when "theorem"
        reasons << "theorem requires theorem_name" if evidence["theorem_name"].to_s.strip.empty?
        reasons << "theorem requires statement" if evidence["statement"].to_s.strip.empty?
        reasons << "theorem requires lean_verified == true" unless evidence["lean_verified"] == true
        axioms = evidence["axioms"]
        if !axioms.is_a?(Array)
          reasons << "theorem requires axioms array"
        else
          disallowed = axioms.map(&:to_s) - ALLOWED_LEAN_AXIOMS
          reasons << "theorem depends on disallowed axioms: #{disallowed.join(', ')}" unless disallowed.empty?
        end
      when "contract_test"
        cases = evidence["cases_executed"]
        reasons << "contract_test requires cases_executed >= 1" unless cases.is_a?(Integer) && cases >= 1
        reasons << "contract_test requires failures == 0" unless evidence["failures"] == 0
      when "differential"
        cases = evidence["cases_executed"]
        reasons << "differential requires cases_executed >= 1" unless cases.is_a?(Integer) && cases >= 1
        reasons << "differential requires disagreements == 0" unless evidence["disagreements"] == 0
        reasons << "differential requires failures == 0" unless evidence["failures"] == 0
      end

      {
        valid: reasons.empty?,
        status: reasons.empty? ? "passed" : (stale ? "stale" : "unverified"),
        reasons: reasons
      }
    end

    def required_methods(risks)
      raise InvalidPlan, "risks must be an object" unless risks.is_a?(Hash)
      unknown = risks.keys - RISK_DIMENSIONS
      raise InvalidPlan, "unknown risk dimensions: #{unknown.join(', ')}" unless unknown.empty?
      invalid = risks.values.reject { |value| RISK_LEVELS.include?(value) }
      raise InvalidPlan, "risk levels must be #{RISK_LEVELS.join('/')}" unless invalid.empty?

      required = ["normal_test"]
      risks.each do |dimension, level|
        matrix = RISK_MATRIX.fetch(dimension).fetch("methods")
        # A high risk includes the lower-level recommendations.
        levels = RISK_LEVELS.take(RISK_LEVELS.index(level) + 1)
        required.concat(levels.flat_map { |name| matrix.fetch(name) })
      end
      required.uniq
    end

    # Selection is per property. Until a live engine and independent check are
    # both bound to this property, a recommendation remains not_run. The
    # independent expectation is intentionally separate from engine outputs so
    # correlated engines cannot vote one shared error into a pass.
    def supplemental_method_results(property, risks, required, allow_live_fuzzing: false, live_fuzzing_root: nil,
                                    allow_live_abstract_interpretation: false, allow_live_symbolic_execution: false,
                                    allow_live_external_certificate: false, root: Dir.pwd)
      triggers = risks.select { |_dimension, level| level == "high" }.keys
      triggers.concat(required & ["theorem"])
      selected = SUPPLEMENTAL_METHODS.filter_map do |method, config|
        matched = config.fetch("triggers") & triggers
        matched |= ["independent_expectation"] if method == "fuzzing" &&
          Array(property["independent_expectations"]).any?
        next if matched.empty?

        evaluation = property.dig("independent_evaluations", method)
        live_fuzz = if method == "fuzzing" && allow_live_fuzzing &&
                      live_fuzzing_root.is_a?(String) && property["live_fuzzing"].is_a?(Hash)
          run_live_ruby_fuzz(property["live_fuzzing"], root: live_fuzzing_root)
        end
        live_abstract = if method == "abstract_interpretation" && allow_live_abstract_interpretation &&
                           property["live_abstract_interpretation"].is_a?(Hash)
          run_live_integer_bounds(property["live_abstract_interpretation"])
        end
        live_symbolic = if method == "symbolic_execution" && allow_live_symbolic_execution &&
                           property["live_symbolic_execution"].is_a?(Hash)
          run_live_authorization_symbolic(property["live_symbolic_execution"], root: root)
        end
        live_certificate = if method == "external_certificate" && allow_live_external_certificate &&
                              property["live_external_certificate"].is_a?(Hash)
          run_live_rf33_request_certificate(property["live_external_certificate"],
                                             property_id: property.fetch("id"), root: root)
        end
        # Serialized registry fields are not live engine or oracle receipts.
        # Keep them visible for diagnosis, but never promote them to a result.
        live_result = live_abstract || live_fuzz || live_symbolic || live_certificate
        status = evaluation ? "unverified" : (live_result ? live_result.fetch("status") : "not_run")
        [method, {
          "status" => status,
          "triggers" => matched,
          "related_issues" => config.fetch("related_issues"),
          "independent_check" => config.fetch("independent_check"),
          "oracle_id" => live_result && live_result["oracle_id"],
          "live_result" => live_result,
          "rejection_reason" => evaluation ? "serialized evaluation is not a bound live engine and independent oracle receipt" : nil
        }]
      end
      selected.to_h
    end

    # Exhaustively interpret a restricted parsed arithmetic IR over a small,
    # explicit integer domain. Observed outputs are never accepted as inputs.
    def run_live_integer_bounds(config)
      required = %w[property expression variable domain expected_interval expectation_source]
      missing = required - config.keys
      raise InvalidPlan, "live abstract interpretation missing #{missing.join(', ')}" unless missing.empty?
      raise InvalidPlan, "live abstract property must be integer_interval_v1" unless config["property"] == "integer_interval_v1"
      expression = config["expression"]
      variable = config["variable"]
      domain = config["domain"]
      expected = config["expected_interval"]
      unless expression.is_a?(String) && !expression.empty? && variable.is_a?(String) &&
             variable.match?(/\A[A-Za-z_][A-Za-z0-9_]*\z/) && domain.is_a?(Hash) &&
             domain["lower"].is_a?(Integer) && domain["upper"].is_a?(Integer) &&
             domain["lower"] <= domain["upper"] && domain["upper"] - domain["lower"] <= 10_000 && expected.is_a?(Hash) &&
             expected["lower"].is_a?(Integer) && expected["upper"].is_a?(Integer) && expected["lower"] <= expected["upper"]
        raise InvalidPlan, "live abstract interpretation requires an expression, variable, small closed domain, and expected interval"
      end
      raise InvalidPlan, "independent expectation source is required" unless config["expectation_source"].is_a?(String) && !config["expectation_source"].strip.empty?
      if config.key?("observed_outputs")
        raise InvalidPlan, "observed_outputs are not accepted as live abstract interpretation evidence"
      end
      begin
        ast = SpecExpression.parse(expression)
      rescue SpecExpression::ParseError => error
        raise InvalidPlan, "invalid integer expression: #{error.message}"
      end
      raise InvalidPlan, "expression must reference only #{variable}" unless SpecExpression.collect_variables(ast).uniq == [variable]
      lower, upper = domain.values_at("lower", "upper")
      concrete = (lower..upper).map do |value|
        begin
          output = SpecExpression.evaluate_node(ast, variable => value)
          raise InvalidPlan, "expression output is not an integer" unless output.is_a?(Integer)
          [value, output]
        rescue SpecExpression::EvaluationError => error
          raise InvalidPlan, "incomplete expression evaluation at #{variable}=#{value}: #{error.message}"
        end
      end
      abstract = abstract_integer_interval(ast, { variable => [lower, upper] })
      raise InvalidPlan, "unsupported expression in integer interval analyzer" unless abstract
      actual = { "lower" => concrete.map(&:last).min, "upper" => concrete.map(&:last).max }
      unreachable_extrema = []
      unreachable_extrema << "lower" unless concrete.any? { |_x, y| y == abstract[0] }
      unreachable_extrema << "upper" unless concrete.any? { |_x, y| y == abstract[1] }
      expected_extrema_missing = []
      expected_extrema_missing << "lower" unless concrete.any? { |_x, y| y == expected["lower"] }
      expected_extrema_missing << "upper" unless concrete.any? { |_x, y| y == expected["upper"] }
      expectation_violations = concrete.select { |_x, y| y < expected["lower"] || y > expected["upper"] }
      unsound_bounds = concrete.select { |_x, y| y < abstract[0] || y > abstract[1] }
      status = if !expectation_violations.empty?
                 "counterexample"
               elsif !unsound_bounds.empty?
                 "counterexample"
               elsif expected != actual || !unreachable_extrema.empty?
                 "unknown"
               else
                 "passed"
               end
      { "status" => status, "property" => config["property"],
        "oracle_id" => "rails_formal.integer_interval_v1", "cases_executed" => concrete.length,
        "expression_sha256" => Digest::SHA256.hexdigest(expression), "expression" => expression,
        "domain" => domain, "abstract_interval" => { "lower" => abstract[0], "upper" => abstract[1] },
        "concrete_reachable_interval" => actual, "expected_interval" => expected,
        "domain_exhausted" => true,
        "unreachable_abstract_extrema" => unreachable_extrema,
        "missing_expected_extrema" => expected_extrema_missing,
        "expectation_source" => config["expectation_source"],
        "input_sha256" => Digest::SHA256.hexdigest(JSON.generate([expression, variable, domain, expected])),
        "counterexample" => (expectation_violations.first && { "input" => { variable => expectation_violations.first[0] },
          "concrete_output" => expectation_violations.first[1], "expected_interval" => expected,
          "reason" => "concrete output violates the expected interval" }),
        "unsound_bound_witness" => (unsound_bounds.first && { "input" => { variable => unsound_bounds.first[0] },
          "concrete_output" => unsound_bounds.first[1], "abstract_interval" => abstract,
          "reason" => "concrete output lies outside the abstract interval" }) }
    end

    def abstract_integer_interval(node, environment)
      case node
      when SpecExpression::IntegerLiteral then [node.value, node.value]
      when SpecExpression::Variable then environment[node.name]
      when SpecExpression::Unary
        return unless node.operator == "-"
        interval = abstract_integer_interval(node.operand, environment)
        interval && [-interval[1], -interval[0]]
      when SpecExpression::Binary
        return unless %w[+ - *].include?(node.operator)
        left = abstract_integer_interval(node.left, environment)
        right = abstract_integer_interval(node.right, environment)
        return unless left && right
        values = case node.operator
                 when "+" then [left[0] + right[0], left[1] + right[1]]
                 when "-" then [left[0] - right[1], left[1] - right[0]]
                 when "*" then [left[0] * right[0], left[0] * right[1], left[1] * right[0], left[1] * right[1]]
                 end
        [values.min, values.max]
      end
    end

    # Fixed translation for the reviewed RF36 neutral authorization policy.
    # Registry data selects only finite identities; it cannot supply SMT or code.
    LIVE_AUTHORIZATION_POLICY = "rf36_neutral_leave_approval_v1"
    LIVE_AUTHORIZATION_SOURCE = "test/fixtures/rf36/neutral_policy.rb"
    RF33_REQUEST_CERTIFICATE_PROPERTY = "rf33_request_creation_retry_conflict_v1"
    RF33_REQUEST_CERTIFICATE_PROPERTY_ID = "rf33_request_creation_retry_conflict"
    RF33_REQUEST_CERTIFICATE_CHECK = "test/rf33_request_certificate_check.lean"
    RF33_REQUEST_CERTIFICATE_CHECK_SHA256 = "86943d2d5178e24a06c749050dbae65ea84f9793cee3524517b9a882ec0057cd"
    RF33_REQUEST_LEAN_VERSION = "4.36.0"
    RF33_REQUEST_CERTIFICATE_INPUTS = %w[
      lean-toolchain lakefile.toml lake-manifest.json Examples/Authorization.lean Examples/PaidLeave.lean
      Rails/RequestCreation.lean test/rf33_request_certificate_check.lean
    ].freeze
    RF33_REQUEST_CERTIFICATE_THEOREMS = %w[
      Rails.RequestCreation.retry_does_not_add_row Rails.RequestCreation.payload_conflict_preserves_existing_rows
    ].freeze
    RF33_REQUEST_CERTIFICATE_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    RF33_REQUEST_CERTIFICATE_CONTRACTS = [
      {
        "theorem" => "Rails.RequestCreation.retry_does_not_add_row",
        "hypotheses" => [
          "authorizeLeave c.actor .request c.owner = true",
          "findByKey k s.rows = some r", "r.id = id", "r.requestedDays = c.requestDays"
        ],
        "conclusion" => "(create c id k s).1 = s ∧ (create c id k s).2 = .replayed"
      },
      {
        "theorem" => "Rails.RequestCreation.payload_conflict_preserves_existing_rows",
        "hypotheses" => [
          "authorizeLeave c.actor .request c.owner = true",
          "findByKey k s.rows = some r", "r.id ≠ id ∨ r.requestedDays ≠ c.requestDays"
        ],
        "conclusion" => "(create c id k s).1 = s ∧ (create c id k s).2 = .conflict"
      }
    ].freeze

    def rf33_request_certificate_axiom_output_matches?(stdout, stderr)
      return false unless stdout.is_a?(String) && stderr.is_a?(String) && stderr.empty?
      return false if (stdout + stderr).match?(/\b(?:sorry|admit)\b/i)

      expected = RF33_REQUEST_CERTIFICATE_THEOREMS.map do |name|
        "'#{name}' depends on axioms: [#{RF33_REQUEST_CERTIFICATE_AXIOMS.join(', ')}]"
      end.join(" ")
      stdout.gsub(/\s+/, " ").strip == expected
    end

    def run_live_rf33_request_certificate(config, property_id:, root: Dir.pwd)
      required = %w[property]
      unless config.is_a?(Hash) && config.keys.sort == required &&
             config.fetch("property") == RF33_REQUEST_CERTIFICATE_PROPERTY
        raise InvalidPlan, "unsupported live RF33 request certificate configuration"
      end

      unless property_id == RF33_REQUEST_CERTIFICATE_PROPERTY_ID
        return { "property" => RF33_REQUEST_CERTIFICATE_PROPERTY, "property_id" => property_id,
                 "status" => "unknown", "reason" => "property_id_mismatch",
                 "close_allowed" => false, "normative_pass" => false }
      end

      root_path = File.realpath(root)
      trusted_root = File.realpath(File.expand_path("../..", __dir__))
      unless root_path == trusted_root
        return { "property" => RF33_REQUEST_CERTIFICATE_PROPERTY, "status" => "unknown",
                 "reason" => "untrusted_project_root", "close_allowed" => false, "normative_pass" => false }
      end

      lake_name = RbConfig::CONFIG.fetch("host_os").match?(/mswin|mingw/i) ? "lake.exe" : "lake"
      lake_path = File.realpath(File.join(Dir.home, ".elan", "bin", lake_name))
      elan_bin = File.realpath(File.join(Dir.home, ".elan", "bin"))
      unless lake_path.start_with?(elan_bin + File::SEPARATOR) && File.file?(lake_path)
        return { "property" => RF33_REQUEST_CERTIFICATE_PROPERTY, "status" => "unknown",
                 "reason" => "trusted_lake_unavailable", "close_allowed" => false, "normative_pass" => false }
      end

      source_sha256 = RF33_REQUEST_CERTIFICATE_INPUTS.to_h do |relative|
        path = File.realpath(File.join(root_path, relative))
        unless path.start_with?(root_path + File::SEPARATOR) && File.file?(path)
          return { "property" => RF33_REQUEST_CERTIFICATE_PROPERTY, "status" => "unknown",
                   "reason" => "certificate_input_unavailable", "path" => relative,
                   "close_allowed" => false, "normative_pass" => false }
        end
        [relative, Digest::SHA256.file(path).hexdigest]
      end
      unless source_sha256.fetch(RF33_REQUEST_CERTIFICATE_CHECK) == RF33_REQUEST_CERTIFICATE_CHECK_SHA256
        return { "property" => RF33_REQUEST_CERTIFICATE_PROPERTY, "property_id" => property_id,
                 "status" => "unknown", "reason" => "trusted_checker_digest_mismatch",
                 "close_allowed" => false, "normative_pass" => false }
      end
      commands = [
        [lake_path, "build", "Rails.RequestCreation"],
        [lake_path, "env", "lean", "--version"],
        [lake_path, "env", "lean", RF33_REQUEST_CERTIFICATE_CHECK]
      ]
      result_base = {
        "property" => RF33_REQUEST_CERTIFICATE_PROPERTY,
        "checker" => RF33_REQUEST_CERTIFICATE_CHECK,
        "theorem_contracts" => RF33_REQUEST_CERTIFICATE_CONTRACTS,
        "theorem_names" => RF33_REQUEST_CERTIFICATE_THEOREMS,
        "allowed_axioms" => RF33_REQUEST_CERTIFICATE_AXIOMS,
        "input_sha256" => source_sha256,
        "commands" => commands,
        "close_allowed" => false,
        "normative_pass" => false
      }

      outputs = []
      tool_version = nil
      commands.each do |argv|
        stdout, stderr, status = Timeout.timeout(120) { Open3.capture3(*argv, chdir: root_path) }
        outputs << { "argv" => argv, "exit_code" => status.exitstatus,
                     "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
                     "stderr_sha256" => Digest::SHA256.hexdigest(stderr) }
        unless status.success?
          return result_base.merge("status" => "unknown", "reason" => "lean_command_failed", "runs" => outputs)
        end
        if argv.last == "--version"
          unless stdout.include?("Lean (version #{RF33_REQUEST_LEAN_VERSION}")
            return result_base.merge("status" => "unknown", "reason" => "lean_toolchain_mismatch", "runs" => outputs)
          end
          tool_version = stdout.strip
        end
        if argv.last == RF33_REQUEST_CERTIFICATE_CHECK
          unless rf33_request_certificate_axiom_output_matches?(stdout, stderr)
            return result_base.merge("status" => "unknown", "reason" => "axiom_closure_mismatch",
                                     "runs" => outputs)
          end
        end
      end

      after_sha256 = RF33_REQUEST_CERTIFICATE_INPUTS.to_h do |relative|
        [relative, Digest::SHA256.file(File.join(root_path, relative)).hexdigest]
      end
      unless after_sha256 == source_sha256
        return result_base.merge("status" => "unknown", "reason" => "source_changed_during_check", "runs" => outputs)
      end

      result_base.merge("status" => "observations_match", "runs" => outputs)
        .merge("tool_version" => tool_version)
    rescue Timeout::Error
      result_base ? result_base.merge("status" => "unknown", "reason" => "lean_timeout") :
        { "property" => RF33_REQUEST_CERTIFICATE_PROPERTY, "status" => "unknown", "reason" => "lean_timeout",
          "close_allowed" => false, "normative_pass" => false }
    rescue Errno::ENOENT, Errno::EACCES, Errno::EISDIR, Errno::ELOOP, Errno::ENOTDIR => error
      result_base ? result_base.merge("status" => "unknown", "reason" => "certificate_input_unavailable",
                                      "detail" => error.class.name) :
        { "property" => RF33_REQUEST_CERTIFICATE_PROPERTY, "status" => "unknown",
          "reason" => "certificate_input_unavailable", "detail" => error.class.name,
          "close_allowed" => false, "normative_pass" => false }
    end

    def run_live_authorization_symbolic(config, root: Dir.pwd)
      unless config.is_a?(Hash) && config["property"] == LIVE_AUTHORIZATION_POLICY
        raise InvalidPlan, "unsupported live symbolic authorization property"
      end
      required = %w[property actor_ids requester_ids]
      missing = required - config.keys
      raise InvalidPlan, "live symbolic execution missing #{missing.join(', ')}" unless missing.empty?
      extra = config.keys - required
      raise InvalidPlan, "live symbolic execution has unknown keys #{extra.join(', ')}" unless extra.empty?
      actors = config["actor_ids"]
      requesters = config["requester_ids"]
      unless [actors, requesters].all? { |ids| ids.is_a?(Array) && !ids.empty? && ids.length <= 32 && ids.all? { |id| id.is_a?(Integer) } && ids.uniq == ids }
        raise InvalidPlan, "identity sets must be unique nonempty integer arrays of at most 32 values"
      end
      source_path = File.realpath(File.join(root, LIVE_AUTHORIZATION_SOURCE))
      expected_path = File.realpath(File.join(__dir__, "..", "..", LIVE_AUTHORIZATION_SOURCE))
      source_digest = Digest::SHA256.file(source_path).hexdigest
      expected_digest = Digest::SHA256.file(expected_path).hexdigest
      base = { "property" => LIVE_AUTHORIZATION_POLICY, "implementation_path" => LIVE_AUTHORIZATION_SOURCE,
               "implementation_sha256" => source_digest, "independent_oracle_id" => "rf36.approval_identity_rule_v1",
               "identity_choices" => { "actor_ids" => actors, "requester_ids" => requesters },
               "cases" => actors.length * requesters.length, "solver" => "z3" }
      return base.merge("status" => "unknown", "reason" => "source_digest_mismatch") unless source_digest == expected_digest

      # This encoding is intentionally generated here, using only validated integers.
      # Search for disagreement between the independently stated inequality
      # oracle and the actual finite Ruby truth table, encoded as a lookup.
      # Use the digest-pinned checkout path for subprocess execution. The root
      # supplied by the registry is only used to prove it names these bytes.
      ruby_rows = live_authorization_ruby_batch(expected_path, actors.product(requesters))
      table = actors.product(requesters).zip(ruby_rows).map do |(actor, requester), result|
        "(and (= actor #{smt_integer(actor)}) (= requester #{smt_integer(requester)}) (= ruby_truth #{result ? 'true' : 'false'}))"
      end
      smt = ["(declare-const actor Int)", "(declare-const requester Int)",
             "(declare-const ruby_truth Bool)",
             "(assert (or #{actors.map { |id| "(= actor #{smt_integer(id)})" }.join(' ')}))",
             "(assert (or #{requesters.map { |id| "(= requester #{smt_integer(id)})" }.join(' ')}))",
             "(assert (or #{table.join(' ')}))",
             "(assert (not (= ruby_truth (not (= actor requester)))))",
             "(check-sat)"].join("\n")
      begin
        stdout, stderr, status = Open3.capture3(ENV.fetch("Z3_BIN", "z3"), "-T:5", "-in", "-smt2", stdin_data: smt)
      rescue Errno::ENOENT, Errno::EACCES => error
        return base.merge("status" => "unknown", "reason" => "solver_unavailable", "solver_error" => error.class.name)
      end
      return base.merge("status" => "unknown", "reason" => "solver_failed", "solver_exit_code" => status.exitstatus,
                        "solver_stderr" => stderr) unless status.success?
      answer = stdout.strip
      return base.merge("status" => "unknown", "reason" => "solver_unknown", "solver_output" => stdout) unless %w[sat unsat].include?(answer)
      if answer == "sat"
        model_smt = smt.sub("(check-sat)", "(check-sat)\n(get-value (actor requester ruby_truth))")
        begin
          model_out, model_err, model_status = Open3.capture3(ENV.fetch("Z3_BIN", "z3"), "-T:5", "-in", "-smt2", stdin_data: model_smt)
        rescue Errno::ENOENT, Errno::EACCES => error
          return base.merge("status" => "unknown", "reason" => "solver_unavailable", "solver_error" => error.class.name)
        end
        unless model_status.success?
          return base.merge("status" => "unknown", "reason" => "solver_model_failed", "solver_stderr" => model_err,
                            "solver_output" => model_out, "solver_exit_code" => model_status.exitstatus)
        end
        unless model_out.lines.first&.strip == "sat"
          return base.merge("status" => "unknown", "reason" => "solver_model_status_mismatch", "solver_output" => model_out)
        end
        stdout = model_out
      end

      pairs = actors.product(requesters)
      actual_values = ruby_rows
      assignments = pairs.zip(actual_values).map do |(actor, requester), actual|
        expected = actor != requester # independent rule: self approval is denied
        { "actor_id" => actor, "requester_id" => requester, "oracle_approved" => expected, "implementation_approved" => actual }
      end
      mismatch = assignments.find { |row| row["implementation_approved"] != row["oracle_approved"] }
      if answer == "sat"
        smt_int = '(?:-?\\d+|\\(-\\s+\\d+\\))'
        model = stdout.match(/\Asat\s*\n\s*\(\(actor (?<actor>#{smt_int})\)\s*\(requester (?<requester>#{smt_int})\)\s*\(ruby_truth (?<ruby_truth>true|false)\)\)\s*\z/m)
        return base.merge("status" => "unknown", "reason" => "invalid_solver_model", "solver_output" => stdout) unless model
        actor = parse_smt_integer(model[:actor])
        requester = parse_smt_integer(model[:requester])
        return base.merge("status" => "unknown", "reason" => "out_of_domain_solver_model") unless actors.include?(actor) && requesters.include?(requester)
        witness = assignments.find { |row| row["actor_id"] == actor && row["requester_id"] == requester }
        model_truth = model[:ruby_truth] == "true"
        unless witness && witness["implementation_approved"] == model_truth &&
               witness["implementation_approved"] != witness["oracle_approved"]
          return base.merge("status" => "unknown", "reason" => "spurious_or_unreplayed_sat", "assignments_checked" => assignments.length)
        end
        begin
          replay_values = live_authorization_ruby_batch(expected_path, [[actor, requester]])
        rescue InvalidPlan => error
          return base.merge("status" => "unknown", "reason" => "sat_replay_failed", "detail" => error.message)
        end
        replayed = replay_values.length == 1 && replay_values.first.equal?(model_truth) &&
                   replay_values.first != witness["oracle_approved"]
        unless replayed
          return base.merge("status" => "unknown", "reason" => "spurious_or_unreplayed_sat", "assignments_checked" => assignments.length)
        end
        base.merge("status" => "counterexample", "solver_status" => "sat", "assignments_checked" => assignments.length,
                   "witness" => witness.merge("replayed_against_implementation" => replayed,
                                              "independent_oracle_denied" => witness["oracle_approved"] == false))
      elsif mismatch
        base.merge("status" => "counterexample", "solver_status" => "unsat", "reason" => "exhaustive_oracle_mismatch", "witness" => mismatch)
      elsif stdout.lines.first&.strip == "unsat" && assignments.all? { |row| row["implementation_approved"] == row["oracle_approved"] }
        base.merge("status" => "passed", "solver_status" => "unsat", "assignments_checked" => assignments.length,
                   "exhaustive_cross_check" => true, "all_assignments_match_oracle" => true)
      else
        base.merge("status" => "unknown", "reason" => "solver_result_inconsistent_with_finite_table",
                   "solver_status" => answer, "assignments_checked" => assignments.length)
      end
    rescue SystemCallError => error
      base ? base.merge("status" => "unknown", "reason" => "source_unavailable", "detail" => error.class.name) : raise
    end

    def smt_integer(value)
      value.negative? ? "(- #{value.abs})" : value.to_s
    end

    def parse_smt_integer(value)
      value.start_with?("(-") ? -value[/\d+/].to_i : value.to_i
    end

    def live_authorization_ruby_batch(source_path, pairs)
      script = <<~'RUBY'
        require "json"
        require ARGV.fetch(0)
        pairs = JSON.parse(STDIN.read)
        values = pairs.map do |actor, requester|
          Rf36NeutralPolicy.approve?(role: "manager", actor_tenant: "tenant-a", request_tenant: "tenant-a",
                                     actor_id: actor, requester_id: requester, total: 1, used: 0, requested: 1)
        end
        abort "invalid policy outputs" unless values.all? { |value| value.equal?(true) || value.equal?(false) }
        puts JSON.generate(values)
      RUBY
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "-e", script, source_path,
                                              stdin_data: JSON.generate(pairs))
      raise InvalidPlan, "authorization fixture subprocess failed" unless status.success?
      values = JSON.parse(stdout)
      raise InvalidPlan, "malformed authorization fixture response" unless values.is_a?(Array) && values.length == pairs.length && values.all? { |v| v.equal?(true) || v.equal?(false) }
      values
    rescue JSON::ParserError, SystemCallError
      raise InvalidPlan, "malformed authorization fixture response"
    end

    # Bounded, live differential checks for a deliberately small pure Ruby
    # policy: threshold_accepts?(value:, threshold:) must equal value >=
    # threshold. The expectation is implemented here and is never loaded from
    # target source. Target code runs in a fresh Ruby subprocess per trial batch.
    # Trusted callers may run a serialized fuzz configuration only after they
    # explicitly opt in and supply the trusted source root separately.
    def run_live_ruby_fuzz(config, root:)
      required = %w[source source_sha256 property module domain seed trials]
      raise InvalidPlan, "live fuzz config missing #{(required - config.keys).join(', ')}" unless (required - config.keys).empty?
      raise InvalidPlan, "live fuzz property must be threshold_accepts_v1" unless config["property"] == "threshold_accepts_v1"
      domain = config["domain"]
      unless domain.is_a?(Hash) && %w[value threshold].all? { |key| domain[key].is_a?(Hash) } &&
             %w[value threshold].all? { |key| domain.dig(key, "min").is_a?(Integer) && domain.dig(key, "max").is_a?(Integer) && domain.dig(key, "min") <= domain.dig(key, "max") }
        raise InvalidPlan, "live fuzz domain requires bounded integer value and threshold ranges"
      end
      raise InvalidPlan, "live fuzz ranges are limited to 10000 values" unless %w[value threshold].all? { |key| domain.dig(key, "max") - domain.dig(key, "min") <= 10_000 }
      seed = config["seed"]
      trials = config["trials"]
      raise InvalidPlan, "live fuzz seed must be an integer" unless seed.is_a?(Integer)
      raise InvalidPlan, "live fuzz trials must be in 1..10000" unless trials.is_a?(Integer) && (1..10_000).cover?(trials)
      timeout_seconds = config.fetch("timeout_seconds", 5.0)
      raise InvalidPlan, "live fuzz timeout must be in 0.05..60 seconds" unless timeout_seconds.is_a?(Numeric) && (0.05..60).cover?(timeout_seconds)
      root_path = File.realpath(root)
      source_path = File.realpath(File.expand_path(config.fetch("source"), root_path))
      validate_live_fuzz_source_root!(root_path, source_path)
      raise InvalidPlan, "live fuzz source missing" unless File.file?(source_path)
      source_bytes = File.binread(source_path)
      source_sha = Digest::SHA256.hexdigest(source_bytes)
      expected_sha = config["source_sha256"]
      raise InvalidPlan, "live fuzz source_sha256 must be a SHA-256 digest" unless expected_sha.is_a?(String) && expected_sha.match?(/\A[0-9a-f]{64}\z/)
      if expected_sha && expected_sha != source_sha
        return { "status" => "stale", "reason" => "source digest mismatch", "source_sha256" => source_sha }
      end
      method_name = config.fetch("method", "threshold_accepts?")
      unless method_name.is_a?(String) && method_name.match?(/\A[a-zA-Z_]\w*[!?]?\z/)
        raise InvalidPlan, "invalid live fuzz method"
      end
      raise InvalidPlan, "live fuzz module must be a constant name" unless config["module"].is_a?(String) && config.fetch("module").match?(/\A[A-Z]\w*\z/)
      random = Random.new(seed)
      cases = Array.new(trials) do
        [random.rand(domain.dig("value", "min")..domain.dig("value", "max")),
         random.rand(domain.dig("threshold", "min")..domain.dig("threshold", "max"))]
      end
      overlap_min = [domain.dig("value", "min"), domain.dig("threshold", "min")].max
      overlap_max = [domain.dig("value", "max"), domain.dig("threshold", "max")].min
      cases[0] = [overlap_min, overlap_min] if overlap_min <= overlap_max
      observations = live_ruby_policy_batch(source_bytes, config.fetch("module"), method_name, cases, timeout_seconds)
      failing_index = cases.each_index.find { |index| observations[index] != (cases[index][0] >= cases[index][1]) }
      failing = failing_index && cases[failing_index]
      result = { "status" => "passed", "property" => config.fetch("property"), "seed" => seed,
                 "trials" => trials, "cases_executed" => cases.length, "source_sha256" => source_sha,
                 "oracle_id" => "rails_formal.threshold_accepts_v1",
                 "replay" => { "source" => config.fetch("source"), "source_sha256" => source_sha,
                               "property" => config.fetch("property"), "module" => config.fetch("module"),
                               "method" => method_name, "domain" => domain, "seed" => seed, "trials" => trials } }
      if failing
        value, threshold = failing
        # Bounded shrinking holds the threshold fixed and scans every smaller
        # declared value, so the returned value is the minimum failing value.
        shrink_values = (domain.dig("value", "min")..value).to_a
        shrink_cases = shrink_values.map { |candidate_value| [candidate_value, threshold] }
        shrink_observations = live_ruby_policy_batch(source_bytes, config.fetch("module"), method_name, shrink_cases, timeout_seconds)
        shrink_index = shrink_values.each_index.find { |index| shrink_observations[index] != (shrink_values[index] >= threshold) }
        candidate = shrink_index && shrink_values.fetch(shrink_index)
        replay_observation = if candidate
          live_ruby_policy_batch(source_bytes, config.fetch("module"), method_name, [[candidate, threshold]], timeout_seconds).fetch(0)
        end
        reproduced = !candidate.nil? && replay_observation != (candidate >= threshold)
        unless reproduced
          result.merge!("status" => "unverified", "failures" => 0,
                        "reason" => "minimized candidate did not reproduce in isolation",
                        "minimization" => { "kind" => "exhaustive_bounded_value_scan", "candidates" => shrink_values.length,
                                            "threshold_fixed" => threshold, "replay_status" => "non_reproducible" })
          return result
        end
        result.merge!("status" => "counterexample", "failures" => 1,
                      "counterexample" => { "value" => candidate, "threshold" => threshold,
                                            "expected" => candidate >= threshold,
                                            "observed" => replay_observation },
                      "minimization" => { "kind" => "exhaustive_bounded_value_scan", "candidates" => shrink_values.length,
                                          "threshold_fixed" => threshold, "replay_status" => "reproduced" })
      else
        result["failures"] = 0
      end
      result
    rescue Timeout::Error
      { "status" => "timeout", "source_sha256" => (source_sha if defined?(source_sha)), "reason" => "target Ruby subprocess timed out" }
    end

    def validate_live_fuzz_source_root!(root_path, source_path)
      return true if source_path.start_with?("#{root_path}#{File::SEPARATOR}")

      raise InvalidPlan, "live fuzz source must be inside root"
    end

    def live_ruby_policy_batch(source_bytes, module_name, method_name, cases, timeout_seconds)
      script = <<~'RUBY'
        require "json"
        require File.expand_path(ARGV.fetch(0))
        owner = Object.const_get(ARGV.fetch(1), false)
        method_name = ARGV.fetch(2).to_sym
        abort "target method not found" unless owner.respond_to?(method_name, true)
        cases = JSON.parse(File.read(ARGV.fetch(3)))
        results = cases.map do |value, threshold|
          result = owner.public_send(method_name, value: Integer(value), threshold: Integer(threshold))
          abort "target result is not boolean" unless result == true || result == false
          result
        end
        puts(JSON.generate(results))
      RUBY
      status = stdout = stderr = nil
      Tempfile.create("ruby-fuzz-out") do |stdout_file|
        Tempfile.create("ruby-fuzz-err") do |stderr_file|
          Tempfile.create("ruby-fuzz-input") do |input_file|
            Tempfile.create(["ruby-fuzz-target", ".rb"]) do |target_file|
              target_file.binmode
              target_file.write(source_bytes)
              target_file.flush
              input_file.write(JSON.generate(cases))
              input_file.flush
              pid = Process.spawn(RbConfig.ruby, "-e", script,
                                  target_file.path, module_name, method_name, input_file.path,
                                  out: stdout_file, err: stderr_file)
              begin
                _pid, status = Timeout.timeout(timeout_seconds) { Process.wait2(pid) }
              rescue Timeout::Error
                Process.kill("KILL", pid) rescue nil
                Process.wait(pid) rescue nil
                raise
              end
            end
          end
          stdout_file.rewind
          stderr_file.rewind
          stdout = stdout_file.read
          stderr = stderr_file.read
        end
      end
      raise InvalidPlan, "target Ruby failed: #{stderr.to_s.strip}" unless status.success?
      results = JSON.parse(stdout)
      raise InvalidPlan, "target Ruby returned malformed batch" unless results.is_a?(Array) && results.length == cases.length && results.all? { |item| item == true || item == false }
      results
    end

    def high?(risks, dimension)
      risks[dimension] == "high"
    end

    def validate_property!(property)
      raise InvalidPlan, "property must be an object" unless property.is_a?(Hash)
      %w[id description].each do |key|
        value = property[key]
        raise InvalidPlan, "property.#{key} is required" unless value.is_a?(String) && !value.strip.empty?
      end
      raise InvalidPlan, "property #{property['id']} has empty risks" unless property["risks"].is_a?(Hash) && !property["risks"].empty?
      if property["methods"] && !property["methods"].is_a?(Hash)
        raise InvalidPlan, "property #{property['id']} methods must be an object"
      end
      unknown_methods = Array(property["methods"]&.keys) - PLAN_METHODS
      raise InvalidPlan, "property #{property['id']} has unknown methods: #{unknown_methods.join(', ')}" unless unknown_methods.empty?
    end

    def rationale(risks)
      risks.filter_map do |dimension, level|
        next unless level == "high"

        RISK_MATRIX.fetch(dimension).fetch("rationale")
      end
    end

    # ---------------------------------------------------------------------
    # #34 Generated RSpec / standalone property tests
    # ---------------------------------------------------------------------
    PBT_DEFAULT_SHRINK_BUDGET = 400
    PBT_DEFAULT_ENUM_LIMIT = 100_000
    PBT_CANDIDATE_LIMIT = 2_000
    PBT_DEFAULT_SHRINK_TIMEOUT_SECONDS = 2.0
    PBT_MAX_NESTING = 8
    PBT_MAX_ITEMS = 200

    # The legacy canonical form used for contract and constraint bindings.
    def canonical_pbt_hash(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.each_with_object({}) do |key, memo|
          original = value.key?(key) ? key : value.keys.find { |candidate| candidate.to_s == key }
          memo[key] = canonical_pbt_hash(value[original])
        end
      when Array
        value.map { |entry| canonical_pbt_hash(entry) }
      else
        value
      end
    end

    # Replay-only typed encoding prevents JSON version formatting differences
    # from changing float digests while retaining the exact IEEE-754 value.
    def canonical_pbt_replay(value)
      case value
      when Hash
        keys = value.keys.map(&:to_s)
        raise ArgumentError, "ambiguous canonical hash keys" unless keys.uniq.length == keys.length
        ["object", keys.sort.map do |key|
          original = value.key?(key) ? key : value.keys.find { |candidate| candidate.to_s == key }
          [key, canonical_pbt_replay(value[original])]
        end]
      when Array
        ["array", value.map { |entry| canonical_pbt_replay(entry) }]
      when Float
        ["float64", [value].pack("G").unpack1("H*")]
      when Integer
        ["integer", value.to_s]
      when String
        ["string", value]
      when TrueClass
        ["boolean", true]
      when FalseClass
        ["boolean", false]
      when NilClass
        ["null"]
      else
        raise ArgumentError, "unsupported PBT replay value: #{value.class}"
      end
    end

    # Nested counterexample values must be replayed with the same shape the
    # generator produced. Recorded JSON reports carry string keys, while
    # generated object arguments use symbol keys.
    def pbt_deep_symbolize(value)
      case value
      when Hash
        value.each_with_object({}) { |(key, entry), memo| memo[key.to_sym] = pbt_deep_symbolize(entry) }
      when Array
        value.map { |entry| pbt_deep_symbolize(entry) }
      else
        value
      end
    end

    def pbt_constraint_sha256(contract)
      Digest::SHA256.hexdigest(JSON.generate(canonical_pbt_hash(
        "arguments" => contract["arguments"],
        "constraints" => contract["constraints"],
        "preconditions" => contract["preconditions"],
        "db_constraints" => contract["db_constraints"]
      )))
    end

    def pbt_generator_sha256(contract)
      pbt_constraint_sha256(contract)
    end

    def pbt_spec_sha256(contract)
      Digest::SHA256.hexdigest(JSON.generate(canonical_pbt_hash(
        "property" => contract["property"],
        "expected" => Array(contract["postconditions"]) + Array(contract["invariants"]),
        "generator_sha256" => pbt_generator_sha256(contract)
      )))
    end

    def pbt_satisfiability_sha256(contract)
      pbt_constraint_sha256(contract)
    end

    # Only translate a fragment whose integer semantics match Ruby exactly.
    # Omitted constraints would make a recorded verdict about a different query.
    def pbt_integer_query(domain, predicates)
      symbols = {}
      numeral = ->(n) { n.negative? ? "(- #{-n})" : n.to_s }
      lines = ["(set-logic QF_LIA)"]
      domain.each_with_index do |argument, index|
        return unless argument["type"] == "integer" && (argument.keys - %w[name type min max]).empty?
        name = argument.fetch("name")
        return if symbols.key?(name)
        symbol = symbols[name] = "v#{index}"
        lines << "(declare-const #{symbol} Int)"
        lines << "(assert (<= #{numeral.call(argument.fetch('min'))} #{symbol} #{numeral.call(argument.fetch('max'))}))"
      end
      predicates.each do |predicate|
        text = predicate.strip
        if %w[true false].include?(text)
          lines << "(assert #{text})"
          next
        end
        match = /\Aargs\[:([a-zA-Z_]\w*)\]\s*(==|!=|<=|>=|<|>)\s*(-?(?:0|[1-9]\d*))\z/.match(text)
        return unless match && symbols.key?(match[1])
        operator = { "==" => "=", "!=" => "distinct" }.fetch(match[2], match[2])
        lines << "(assert (#{operator} #{symbols.fetch(match[1])} #{numeral.call(Integer(match[3]))}))"
      end
      (lines << "(check-sat)").join("\n") + "\n"
    end

    def generate_property_test(contract)
      validate_contract!(contract)
      property = contract.fetch("property")
      target = contract.fetch("target")
      seed = contract.fetch("seed", 0)
      trials = contract.fetch("trials", 200)
      domain = contract.fetch("arguments")
      db_constraints = contract["db_constraints"] || {}
      domain = domain.map do |argument|
        foreign_keys = Array(db_constraints.dig("foreign_keys", argument["name"]))
        next argument if foreign_keys.empty?

        argument.merge("association" => {
          "table" => db_constraints.dig("foreign_key_tables", argument["name"]) || "referenced",
          "primary_key" => foreign_keys,
          "nilable" => argument["nilable"] == true
        })
      end
      constraint_expressions = Array(contract["constraints"]).dup
      Array(db_constraints["not_null"]).each { |name| constraint_expressions << "!args[:#{name}].nil?" }
      constraint_expressions.concat(Array(db_constraints["checks"]))
      preconditions = Array(contract["preconditions"]).map { |expression| "(#{expression})" }
      preconditions = ["true"] if preconditions.empty?
      postconditions = Array(contract["postconditions"]) + Array(contract["invariants"])
      post_checks = postconditions.map { |expression| "    ->(args, result) { (#{expression}) }," }.join("\n")
      constraints = constraint_expressions.map { |expression| "    ->(args) { (#{expression}) }," }.join("\n")
      module_name = "GeneratedProperty_#{property.gsub(/[^A-Za-z0-9_]/, '_')}"
      min_tested = contract.fetch("min_tested", [trials / 2, 1].max)
      shrink_budget = contract.fetch("shrink_budget", PBT_DEFAULT_SHRINK_BUDGET)
      enum_limit = contract.fetch("enum_limit", PBT_DEFAULT_ENUM_LIMIT)
      candidate_limit = contract.fetch("shrink_candidate_limit", PBT_CANDIDATE_LIMIT)
      shrink_timeout_seconds = contract.fetch("shrink_timeout_seconds", PBT_DEFAULT_SHRINK_TIMEOUT_SECONDS)
      generator_sha256 = pbt_generator_sha256(contract)
      spec_sha256 = pbt_spec_sha256(contract)
      satisfiability_sha256 = pbt_satisfiability_sha256(contract)
      # A subsequent commit of the generated fixtures must not change their
      # own bytes. Track the generator's revision and its actual source digest.
      revision, status = Open3.capture2e(CheckoutGit::ENVIRONMENT, "git", "log", "-1", "--format=%H", "--", File.basename(__FILE__),
                                        chdir: __dir__)
      generator_commit = status.success? && !revision.strip.empty? ? revision.strip : "unknown"
      source_digest = Digest::SHA256.hexdigest(File.binread(__FILE__).gsub("\r\n", "\n"))
      evidence = contract["satisfiability_evidence"]
      query = pbt_integer_query(domain, constraint_expressions + Array(contract["preconditions"])) if evidence
      header = <<~RUBY
        # frozen_string_literal: true
        # Generated by tools/verification_portfolio.rb pbt from a property contract.
        # Do not edit by hand: change the contract and regenerate.
        require "digest"
        require "json"
        require "timeout"
        require_relative #{target.fetch("require").inspect}

        module #{module_name}
          PROPERTY = #{property.inspect}
          SEED = #{seed}
          TRIALS = #{trials}
          MIN_TESTED = #{min_tested}
          SHRINK_BUDGET = #{shrink_budget}
          SHRINK_CANDIDATE_LIMIT = #{candidate_limit}
          SHRINK_TIMEOUT_SECONDS = #{shrink_timeout_seconds.inspect}
          EVALUATION_TIMEOUT_SECONDS = #{contract.fetch("evaluation_timeout_seconds", 30).inspect}
          ENUM_LIMIT = #{enum_limit}
          DOMAIN = JSON.parse(#{JSON.generate(domain).inspect})
          TARGET = #{target.fetch("module").inspect}
          METHOD = #{target.fetch("method").inspect}.to_sym
          TARGET_REQUIRE = #{target.fetch("require").inspect}
          TARGET_SHA256 = begin
            target_path = File.expand_path(TARGET_REQUIRE, __dir__)
            target_path += ".rb" unless File.exist?(target_path)
            Digest::SHA256.file(target_path).hexdigest
          end
          GENERATOR_SHA256 = #{generator_sha256.inspect}
          GENERATOR_COMMIT = #{generator_commit.inspect}
          GENERATOR_SOURCE_SHA256 = #{source_digest.inspect}
          SPEC_SHA256 = #{spec_sha256.inspect}
          SATISFIABILITY_SHA256 = #{satisfiability_sha256.inspect}
          SATISFIABILITY_EVIDENCE = JSON.parse(#{JSON.generate(evidence).inspect})
          SMT_QUERY = #{query.inspect}
          EXPECTED = #{postconditions.inspect}
          PRE = ->(args) { #{preconditions.join(' && ')} }
          POST_CHECKS = [
        #{post_checks}
          ].freeze
          POST = ->(args, result) { POST_CHECKS.all? { |check| check.call(args, result) } }
          DB_CONSTRAINTS = [
        #{constraints}
          ].freeze

          module_function
      RUBY
      body = <<~'RUBY'
          def nilable?(argument)
            argument["nilable"] == true
          end

          def integer_domain(argument)
            argument.fetch("min", 0)..argument.fetch("max", 0)
          end

          def association_keys(argument)
            Array(argument.dig("association", "primary_key"))
          end

          # Nested object arguments use symbol keys when generated, but recorded
          # witnesses and JSON artifacts can carry string keys. Both are the
          # same value for domain validation and measurement.
          def lookup_key(hash, name)
            return nil unless hash.is_a?(Hash)

            symbol = name.to_sym
            return symbol if hash.key?(symbol)

            string = name.to_s
            return string if hash.key?(string)

            nil
          end

          def property_required?(property)
            property.fetch("required", true) == true
          end

          def deep_symbolize(value)
            case value
            when Hash
              value.each_with_object({}) { |(key, entry), memo| memo[key.to_sym] = deep_symbolize(entry) }
            when Array
              value.map { |entry| deep_symbolize(entry) }
            when String
              value.dup
            else
              value
            end
          end

          def boundary_values(argument)
            values =
              case argument.fetch("type")
              when "integer"
                keys = association_keys(argument)
                keys.empty? ? [argument.fetch("min", 0), argument.fetch("max", 0), 0, 1, -1] : keys.dup
              when "bool"
                [false, true]
              when "enum"
                argument.fetch("values").dup
              when "integer_set"
                low = argument.fetch("min_items", 0)
                high = argument.fetch("max_items", 3)
                base = [[]]
                base << Array.new([low, 1].max, argument.fetch("min", 0)) if low.positive?
                if high >= [low, 1].max
                  base << Array.new(high) { |index| argument.fetch("min", 0) + index }
                  base << [argument.fetch("min", 0), argument.fetch("max", 0)].uniq
                end
                base
              when "string"
                ["", "a", "a" * argument.fetch("min_length", 0), "a" * argument.fetch("max_length", 8)]
              when "array"
                items = argument.fetch("items")
                minimum = argument.fetch("min_items", 0)
                maximum = argument.fetch("max_items", 3)
                item_boundaries = boundary_values(items)
                base = [[]]
                unless item_boundaries.empty?
                  base << Array.new(minimum) { |index| item_boundaries[index % item_boundaries.length] }
                  base << Array.new(maximum) { |index| item_boundaries[index % item_boundaries.length] }
                end
                base
              when "object"
                properties = argument.fetch("properties")
                full = properties.each_with_object({}) do |property, memo|
                  memo[property.fetch("name").to_sym] = boundary_values(property).first
                end
                base = [full]
                required = properties.select { |property| property_required?(property) }
                if required.length != properties.length
                  base << required.each_with_object({}) do |property, memo|
                    memo[property.fetch("name").to_sym] = boundary_values(property).first
                  end
                end
                base
              else
                raise ArgumentError, "unknown generator type: #{argument.fetch('type')}"
              end
            values.concat(Array(argument["boundaries"]))
            values << nil if nilable?(argument)
            values.uniq.select { |value| valid_value?(argument, value) }
          end

          def generate_value(argument, random)
            return nil if nilable?(argument) && random.rand(10).zero?

            case argument.fetch("type")
            when "integer"
              keys = association_keys(argument)
              keys.empty? ? random.rand(integer_domain(argument)) : keys.sample(random: random)
            when "bool"
              random.rand(2).zero?
            when "enum"
              argument.fetch("values").sample(random: random)
            when "integer_set"
              internal_generate_set(argument, random)
            when "string"
              minimum = argument.fetch("min_length", 0)
              maximum = argument.fetch("max_length", 8)
              Array.new(random.rand(minimum..maximum)) { (97 + random.rand(26)).chr }.join
            when "array"
              items = argument.fetch("items")
              minimum = argument.fetch("min_items", 0)
              maximum = argument.fetch("max_items", 3)
              length = random.rand(minimum..maximum)
              if argument.fetch("unique", false)
                pool = []
                attempts = 0
                while pool.length < length && attempts <= maximum * 8 + 16
                  candidate = generate_value(items, random)
                  pool << candidate unless pool.include?(candidate)
                  attempts += 1
                end
                pool
              else
                Array.new(length) { generate_value(items, random) }
              end
            when "object"
              argument.fetch("properties").each_with_object({}) do |property, memo|
                next if !property_required?(property) && random.rand(10).zero?

                memo[property.fetch("name").to_sym] = generate_value(property, random)
              end
            else
              raise ArgumentError, "unknown generator type: #{argument.fetch('type')}"
            end
          end

          def domain_size(argument)
            argument.fetch("max", 0) - argument.fetch("min", 0) + 1
          end

          def internal_generate_set(argument, random)
            minimum = argument.fetch("min_items", 0)
            maximum = argument.fetch("max_items", 3)
            unique = argument.fetch("unique", true)
            if unique
              maximum = [maximum, domain_size(argument)].min
              length = random.rand([minimum, maximum].min..maximum)
              pool = []
              attempts = 0
              while pool.length < length && attempts <= domain_size(argument) * 4 + 8
                candidate = random.rand(integer_domain(argument))
                pool << candidate unless pool.include?(candidate)
                attempts += 1
              end
              pool
            else
              Array.new(random.rand(minimum..[maximum, minimum].max)) { random.rand(integer_domain(argument)) }
            end
          end

          def valid_value?(argument, value)
            return nilable?(argument) if value.nil?

            keys = association_keys(argument)
            case argument.fetch("type")
            when "integer"
              value.is_a?(Integer) && (keys.empty? ? integer_domain(argument).cover?(value) : keys.include?(value))
            when "bool"
              value == true || value == false
            when "enum"
              argument.fetch("values").include?(value)
            when "integer_set"
              return false unless value.is_a?(Array)
              return false unless value.length.between?(argument.fetch("min_items", 0), argument.fetch("max_items", 3))
              return false if argument.fetch("unique", true) && value.uniq.length != value.length

              value.all? { |item| item.is_a?(Integer) && integer_domain(argument).cover?(item) }
            when "string"
              value.is_a?(String) && value.length.between?(argument.fetch("min_length", 0), argument.fetch("max_length", 8))
            when "array"
              return false unless value.is_a?(Array)
              return false unless value.length.between?(argument.fetch("min_items", 0), argument.fetch("max_items", 3))
              return false if argument.fetch("unique", false) && value.uniq.length != value.length

              items = argument.fetch("items")
              value.all? { |item| valid_value?(items, item) }
            when "object"
              return false unless value.is_a?(Hash)

              properties = argument.fetch("properties")
              known = properties.map { |property| property.fetch("name") }
              return false unless value.keys.all? { |key| known.include?(key.to_s) }
              return false unless value.keys.map(&:to_s).uniq.length == value.keys.length

              properties.all? do |property|
                key = lookup_key(value, property.fetch("name"))
                if key.nil?
                  !property_required?(property)
                else
                  valid_value?(property, value[key])
                end
              end
            else
              false
            end
          end

          # Predicates observe the generated value tree. A write must never
          # change an admitted input or an object shared by enumerated rows.
          def readonly_input(value)
            case value
            when Hash
              value.transform_values { |item| readonly_input(item) }.freeze
            when Array
              value.map { |item| readonly_input(item) }.freeze
            when String
              value.dup.freeze
            else
              value
            end
          end

          def satisfies_constraints?(args)
            return false unless args.is_a?(Hash) && args.size == DOMAIN.size &&
                                DOMAIN.all? { |argument| valid_value?(argument, args.fetch(argument.fetch("name").to_sym)) }
            return true if DB_CONSTRAINTS.empty?

            input = readonly_input(args)
            DB_CONSTRAINTS.all? { |constraint| constraint.call(input) }
          end

          def valid_candidate?(args)
            satisfies_constraints?(args)
          rescue StandardError
            false
          end

          def eligibility(args, seconds = EVALUATION_TIMEOUT_SECONDS)
            return :constraint_timeout unless seconds.positive?

            Timeout.timeout(seconds) do
              next :domain unless satisfies_constraints?(args)

              PRE.call(readonly_input(args)) ? :accepted : :pre
            end
          rescue Timeout::Error
            :constraint_timeout
          rescue StandardError
            :constraint_error
          end

          def accepts?(args)
            eligibility(args) == :accepted
          end

          def holds?(args, result)
            POST.call(args, result)
          end

          def call_target(args)
            # Keep the pre-state for POST and shrinking even if the target mutates nested values.
            input = Marshal.load(Marshal.dump(args))
            Object.const_get(TARGET).public_send(METHOD, **input.transform_keys(&:to_sym))
          end

          def error_origin(error)
            frames = Array(error.backtrace_locations).take_while do |frame|
              frame.path != __FILE__ || frame.base_label != "evaluate"
            end
            return nil if frames.empty?

            sites = frames.map { |frame| [frame.path, frame.lineno, frame.label] }
            Digest::SHA256.hexdigest(JSON.generate(sites))
          end

          def same_failure?(original, candidate)
            return false unless violation_signature(candidate) == violation_signature(original)
            return true unless original["kind"] == "error"

            original["error_origin"] && original["error_origin"] == candidate["error_origin"] &&
              original["error"] == candidate["error"]
          end

          def evaluate(args)
            begin
              result = call_target(args)
              failed = POST_CHECKS.each_index.select do |index|
                !POST_CHECKS[index].call(args, result)
              rescue StandardError => error
                return { "kind" => "error", "post_index" => index,
                         "error_origin" => error_origin(error),
                         "error_class" => error.class.name, "error" => "#{error.class}: #{error.message}" }
              end
              return { "kind" => "passed", "result" => result } if failed.empty?

              { "kind" => "postcondition", "failed" => failed, "result" => result }
            rescue StandardError => error
              { "kind" => "error", "error_origin" => error_origin(error),
                "error_class" => error.class.name, "error" => "#{error.class}: #{error.message}" }
            end
          end

          # Use the default Timeout interrupt so evaluate's StandardError
          # rescue cannot turn the watchdog into a target exception.
          def bounded_evaluation(args, seconds = EVALUATION_TIMEOUT_SECONDS)
            return { "kind" => "timeout" } unless seconds.positive?

            Timeout.timeout(seconds) do
              evaluation = evaluate(args)
              next evaluation unless evaluation["kind"] == "postcondition"

              # Snapshot before another call can mutate a shared result. Preserve
              # Ruby value types for comparison even when JSON erases them.
              begin
                actual = evaluation.fetch("result")
                evaluation["actual_sha256"] = Digest::SHA256.hexdigest(Marshal.dump(actual))
                evaluation["result"] = JSON.parse(JSON.generate(actual))
              rescue TypeError, JSON::JSONError
                evaluation["actual_sha256"] = nil
                evaluation["result"] = nil
              end
              evaluation
            end
          rescue Timeout::Error
            { "kind" => "timeout" }
          end

          def violation_signature(evaluation)
            case evaluation.fetch("kind")
            when "timeout"
              "not_evaluated"
            when "postcondition"
              "postcondition:#{Array(evaluation['failed']).join(',')}"
            when "error"
              return "post_error:#{evaluation['post_index']}:#{evaluation['error_class']}" if evaluation.key?("post_index")
              "error:#{evaluation['error_class']}"
            else
              "passed"
            end
          end

          # The measure is a natural number: every accepted shrink candidate
          # must have a strictly smaller measure. This is the Ruby side of
          # Rails/PbtShrinkTermination.lean.
          def integer_measure(value)
            value >= 0 ? 2 * value : -2 * value - 1
          end

          def value_measure(argument, value)
            return 0 if value.nil?

            case argument.fetch("type")
            when "integer"
              keys = association_keys(argument)
              keys.empty? ? integer_measure(value) : (keys.index(value) || 0)
            when "bool"
              value ? 1 : 0
            when "enum"
              index = argument.fetch("values").index(value)
              index.nil? ? 0 : index
            when "integer_set"
              value.length + value.sum { |item| item.is_a?(Integer) ? integer_measure(item) : 0 }
            when "string"
              value.length
            when "array"
              items = argument.fetch("items")
              value.length + value.sum { |item| value_measure(items, item) }
            when "object"
              argument.fetch("properties").sum do |property|
                key = lookup_key(value, property.fetch("name"))
                key.nil? ? 0 : value_measure(property, value[key])
              end
            else
              generic_measure(value)
            end
          end

          # Fallback for values that are not described by a scalar schema. It
          # is still a natural-number measure over the finite structure, so a
          # nested value cannot be adopted without a strict decrease.
          def generic_measure(value)
            case value
            when Integer then integer_measure(value)
            when String then value.length
            when Array then value.length + value.sum { |item| generic_measure(item) }
            when Hash then value.values.sum { |item| generic_measure(item) }
            when true then 1
            else 0
            end
          end

          def measure(args)
            DOMAIN.sum { |argument| value_measure(argument, args.fetch(argument.fetch("name").to_sym)) }
          end

          def strictly_smaller?(candidate, current)
            measure(candidate) < measure(current)
          end

          def canonical_value(value)
            case value
            when Hash
              value.keys.map(&:to_s).sort.each_with_object({}) do |key, memo|
                original = value.key?(key) ? key : value.keys.find { |candidate| candidate.to_s == key }
                memo[key] = canonical_value(value[original])
              end
            when Array
              value.map { |entry| canonical_value(entry) }
            else
              value
            end
          end

          def canonical_input(args)
            JSON.generate(canonical_value(args))
          end

          def canonical_replay_input(value)
            JSON.generate(canonical_replay_value(value))
          end

          def canonical_replay_value(value)
            case value
            when Hash
              keys = value.keys.map(&:to_s)
              raise ArgumentError, "ambiguous canonical hash keys" unless keys.uniq.length == keys.length
              ["object", keys.sort.map do |key|
                original = value.key?(key) ? key : value.keys.find { |candidate| candidate.to_s == key }
                [key, canonical_replay_value(value[original])]
              end]
            when Array
              ["array", value.map { |entry| canonical_replay_value(entry) }]
            when Float
              ["float64", [value].pack("G").unpack1("H*")]
            when Integer
              ["integer", value.to_s]
            when String
              ["string", value]
            when TrueClass
              ["boolean", true]
            when FalseClass
              ["boolean", false]
            when NilClass
              ["null"]
            else
              raise ArgumentError, "unsupported PBT replay value: #{value.class}"
            end
          end

          # Candidate generation is lazy: without a block the method returns an
          # Enumerator, and with a block it yields one candidate at a time.
          # A wide nested value can have an exponential number of recursive
          # candidates, so the shrinker never materializes the whole list.
          def value_candidates(argument, value, &block)
            return enum_for(:value_candidates, argument, value) unless block

            return if value.nil?

            case argument.fetch("type")
            when "integer"
              keys = association_keys(argument)
              if keys.empty?
                candidates = [0, value / 2, value - 1]
                candidates << value + 1 if value.negative?
                candidates.each { |candidate| block.call(candidate) }
              else
                index = keys.index(value) || 0
                block.call(keys.first) unless index.zero?
              end
            when "bool"
              block.call(false) if value
            when "enum"
              values = argument.fetch("values")
              index = values.index(value) || 0
              values[0, index].each { |candidate| block.call(candidate) }
            when "integer_set"
              block.call([])
              value.each_index do |index|
                block.call(value.each_with_index.filter_map { |item, position| item unless position == index })
              end
              value.each_index do |index|
                item = value[index]
                next unless item.is_a?(Integer)

                block.call(value.each_with_index.map { |entry, position| position == index ? 0 : entry })
                block.call(value.each_with_index.map { |entry, position| position == index ? entry / 2 : entry })
              end
            when "string"
              block.call("")
              block.call(value[0, value.length / 2])
              value.each_char.with_index do |_character, index|
                block.call(value[0...index] + (value[(index + 1)..] || ""))
              end
            when "array"
              items = argument.fetch("items")
              block.call([])
              value.each_index do |index|
                block.call(value[0...index] + (value[(index + 1)..] || []))
              end
              value.each_index do |index|
                value_candidates(items, value[index]) do |item_candidate|
                  candidate = value.dup
                  candidate[index] = item_candidate
                  block.call(candidate)
                end
              end
            when "object"
              argument.fetch("properties").each do |property|
                name = property.fetch("name")
                key = lookup_key(value, name)
                if key
                  value_candidates(property, value[key]) do |candidate_value|
                    block.call(value.merge(key => candidate_value))
                  end
                end
                unless property_required?(property)
                  block.call(value.reject { |existing_key, _| existing_key.to_s == name })
                end
              end
            end
          end

          def monotonic_now
            Process.clock_gettime(Process::CLOCK_MONOTONIC)
          end

          # Lazy, bounded candidate stream. At most +limit+ candidates are
          # yielded, and enumeration stops once the monotonic +deadline+ has
          # passed. The +state+ hash records whether the candidate limit or
          # the wall clock cut enumeration short so that the caller never
          # reports a truncated search as a local minimum.
          def shrink_candidates(args, limit: SHRINK_CANDIDATE_LIMIT, deadline: nil, state: nil)
            state ||= {}
            Enumerator.new do |yielder|
              emitted = 0
              seen = {}
              truncated = false
              DOMAIN.each do |argument|
                name = argument.fetch("name").to_sym
                value_candidates(argument, args.fetch(name)) do |value|
                  if deadline && monotonic_now >= deadline
                    state["timed_out"] = true
                    break
                  end
                  candidate = args.merge(name => value)
                  next if candidate == args
                  next if seen.key?(candidate)

                  seen[candidate] = true
                  yielder << candidate
                  emitted += 1
                  if emitted >= limit
                    truncated = true
                    break
                  end
                end
                break if truncated || state["timed_out"]
              end
              state["truncated"] = truncated
              state["emitted"] = emitted
            end
          end

          def apply_evaluation!(failure, evaluation)
            failure.delete("actual_sha256")
            failure["actual_sha256"] = evaluation["actual_sha256"] if evaluation.key?("actual_sha256")
            failure.delete("result")
            failure.delete("error")
            failure.delete("error_class")
            failure.delete("post_index")
            failure.delete("error_origin")
            failure["error_origin"] = evaluation["error_origin"] if evaluation.key?("error_origin")
            failure["post_index"] = evaluation["post_index"] if evaluation.key?("post_index")
            failure.delete("failed")
            failure["kind"] = evaluation.fetch("kind")
            return if evaluation.fetch("kind") == "timeout"

            if evaluation.fetch("kind") == "error"
              failure["error_class"] = evaluation["error_class"]
              failure["error"] = evaluation["error"]
            else
              failure["result"] = evaluation["result"]
              failure["failed"] = evaluation["failed"] || []
            end
          end

          def shrink_failure(failure, budget: SHRINK_BUDGET)
            started_at = monotonic_now
            deadline = started_at + SHRINK_TIMEOUT_SECONDS
            original_args = deep_symbolize(JSON.parse(JSON.generate(failure.fetch("args"))))
            original_signature = violation_signature(failure)
            original_measure = measure(original_args)
            current = deep_symbolize(failure.fetch("args"))
            current_measure = original_measure
            visited = { canonical_input(current) => true }
            stats = {
              "candidates" => 0, "generated" => 0, "reexecuted" => 0, "accepted" => 0,
              "evaluation_timeout_seconds" => EVALUATION_TIMEOUT_SECONDS,
              "rejected" => 0, "rejected_domain" => 0, "rejected_pre" => 0, "constraint_errors" => 0,
              "rejected_measure" => 0, "rejected_visited" => 0, "rejected_signature" => 0,
              "budget" => budget, "candidate_limit" => SHRINK_CANDIDATE_LIMIT,
              "timeout_seconds" => SHRINK_TIMEOUT_SECONDS, "stop_reason" => nil,
              "measure_trace" => [original_measure]
            }
            stop_reason = nil
            budget_exhausted = false
            timed_out = false
            candidate_limit_exhausted = false
            loop do
              if monotonic_now >= deadline
                budget_exhausted = true
                timed_out = true
                stop_reason = "wall_clock_timeout"
                break
              end
              if stats["reexecuted"] >= budget
                budget_exhausted = true
                stop_reason = "candidate_budget_exhausted"
                break
              end
              state = {}
              candidates = shrink_candidates(current, limit: SHRINK_CANDIDATE_LIMIT,
                                             deadline: deadline, state: state)
              adopted = false
              candidates.each do |candidate|
                stats["candidates"] += 1
                stats["generated"] += 1
                if monotonic_now >= deadline
                  budget_exhausted = true
                  timed_out = true
                  stop_reason = "wall_clock_timeout"
                  break
                end
                if stats["reexecuted"] >= budget
                  budget_exhausted = true
                  break
                end
                admission = eligibility(candidate, [deadline - monotonic_now, EVALUATION_TIMEOUT_SECONDS].min)
                if admission == :constraint_timeout
                  stats["rejected"] += 1
                  stats["constraint_timeouts"] = 1
                  budget_exhausted = true
                  timed_out = true
                  stop_reason = "wall_clock_timeout"
                  break
                end
                if admission == :constraint_error
                  stats["rejected"] += 1
                  stats["constraint_errors"] += 1
                  next
                end
                if admission == :domain
                  stats["rejected"] += 1
                  stats["rejected_domain"] += 1
                  next
                end
                if admission == :pre
                  stats["rejected"] += 1
                  stats["rejected_pre"] += 1
                  next
                end
                candidate_measure = measure(candidate)
                # SHRINK-MEASURE-GATE: adoption requires a strict measure decrease.
                unless candidate_measure < current_measure
                  stats["rejected"] += 1
                  stats["rejected_measure"] += 1
                  next
                end
                key = canonical_input(candidate)
                if visited[key]
                  stats["rejected"] += 1
                  stats["rejected_visited"] += 1
                  next
                end
                evaluated = bounded_evaluation(candidate, [deadline - monotonic_now, EVALUATION_TIMEOUT_SECONDS].min)
                stats["reexecuted"] += 1
                if evaluated["kind"] == "timeout"
                  stats["rejected"] += 1
                  timed_out = true
                  budget_exhausted = true
                  stop_reason = "wall_clock_timeout"
                  break
                end
                visited[key] = true
                unless same_failure?(failure, evaluated)
                  stats["rejected"] += 1
                  stats["rejected_signature"] += 1
                  next
                end
                current = candidate
                current_measure = candidate_measure
                stats["accepted"] += 1
                stats["measure_trace"] << current_measure
                apply_evaluation!(failure, evaluated)
                adopted = true
                break
              end
              if timed_out
                break
              end
              if state["timed_out"]
                budget_exhausted = true
                timed_out = true
                stop_reason = "wall_clock_timeout"
                break
              end
              if stats["reexecuted"] >= budget && !adopted
                budget_exhausted = true
                stop_reason = "candidate_budget_exhausted"
                break
              end
              unless adopted
                if monotonic_now >= deadline
                  budget_exhausted = true
                  timed_out = true
                  stop_reason = "wall_clock_timeout"
                elsif state["truncated"]
                  budget_exhausted = true
                  candidate_limit_exhausted = true
                  stop_reason = "candidate_limit_reached"
                else
                  stop_reason = "local_minimum"
                end
                break
              end
            end
            # Reserve an independent bounded replay even when enumeration
            # exhausted its own deadline. Never reuse the prior result on timeout.
            final = bounded_evaluation(current)
            replay_timeout = final["kind"] == "timeout"
            stats["reexecuted"] += 1
            final_signature = violation_signature(final)
            if failure["kind"] == "postcondition"
              stats["accepted_actual_sha256"] = failure["actual_sha256"]
              stats["final_actual_sha256"] = final["actual_sha256"]
              stats["recorded_result_sha256"] = Digest::SHA256.hexdigest(canonical_replay_input(final["result"]))
            end
            stable_actual = failure["kind"] != "postcondition" ||
              (!failure["actual_sha256"].nil? && failure["actual_sha256"] == final["actual_sha256"] &&
               failure["result"].eql?(final["result"]))
            final_admission = eligibility(current)
            if final_admission == :constraint_timeout
              stats["constraint_timeouts"] = stats.fetch("constraint_timeouts", 0) + 1
              replay_timeout = true
            end
            reproduced = !!same_failure?(failure, final) && stable_actual && final_admission == :accepted
            finished_at = monotonic_now
            if replay_timeout || finished_at >= deadline
              timed_out = true
              budget_exhausted = true
              stop_reason = "wall_clock_timeout"
            elsif stats["constraint_errors"].positive? && stop_reason == "local_minimum"
              stop_reason = "constraint_evaluation_error"
            end
            failure["args"] = current
            apply_evaluation!(failure, final)
            failure["original_args"] = original_args
            failure["original_measure"] = original_measure
            failure["final_measure"] = current_measure
            failure["violation"] = original_signature
            failure["final_violation"] = final_signature
            failure["reproduced"] = reproduced
            stats["budget_exhausted"] = budget_exhausted
            stats["timed_out"] = timed_out
            stats["candidate_limit_exhausted"] = candidate_limit_exhausted
            stats["elapsed_seconds"] = (finished_at - started_at).round(6)
            stats["stop_reason"] = if replay_timeout
              "final_replay_timeout"
            elsif reproduced
              stop_reason
            else
              "final_replay_mismatch"
            end
            stats["strictly_decreasing"] = stats["measure_trace"].each_cons(2).all? { |left, right| right < left }
            stats["minimality"] = if !reproduced
              "not_claimed_non_reproducible"
            elsif budget_exhausted || timed_out || candidate_limit_exhausted
              "budget_exhausted_not_known_local_minimum"
            elsif stats["constraint_errors"].positive?
              "not_claimed_constraint_evaluation_error"
            else
              "1-minimal_under_measure_order_and_candidates"
            end
            failure["shrink"] = stats
            failure["failure_status"] = if replay_timeout
              "incomplete"
            elsif !reproduced
              "non_reproducible"
            elsif budget_exhausted || timed_out || candidate_limit_exhausted || stats["constraint_errors"].positive?
              "incomplete"
            else
              "reproduced"
            end
            failure
          end

          # A unique integer_set is passed to Ruby as an ordered array.
          # A predicate can distinguish permutations of the same members.
          def permutation_count(size, length)
            return 0 if length.negative? || length > size

            (0...length).reduce(1) { |memo, index| memo * (size - index) }
          end

          def finite_value_count(argument)
            count =
              case argument.fetch("type")
              when "integer"
                keys = association_keys(argument)
                keys.empty? ? argument.fetch("max", 0) - argument.fetch("min", 0) + 1 : keys.length
              when "bool"
                2
              when "enum"
                argument.fetch("values").length
              when "integer_set"
                low = argument.fetch("min_items", 0)
                high = argument.fetch("max_items", 3)
                size = domain_size(argument)
                unique = argument.fetch("unique", true)
                total = 0
                (low..high).each do |length|
                  total += unique ? permutation_count(size, length) : size**length
                  return nil if total > ENUM_LIMIT
                end
                total
              when "string"
                return nil unless argument.fetch("max_length", 8).zero?

                1
              when "array"
                item_count = finite_value_count(argument.fetch("items"))
                return nil if item_count.nil?

                low = argument.fetch("min_items", 0)
                high = argument.fetch("max_items", 3)
                unique = argument.fetch("unique", false)
                total = 0
                (low..high).each do |length|
                  total += unique ? permutation_count(item_count, length) : item_count**length
                  return nil if total > ENUM_LIMIT
                end
                total
              when "object"
                argument.fetch("properties").reduce(1) do |product, property|
                  count = finite_value_count(property)
                  return nil if count.nil?

                  count += 1 unless property_required?(property)
                  product *= count
                  return nil if product > ENUM_LIMIT

                  product
                end
              else
                return nil
              end
            count += 1 if nilable?(argument)
            count
          end

          def finite_domain_cardinality
            DOMAIN.reduce(1) do |product, argument|
              count = finite_value_count(argument)
              return nil if count.nil?

              product *= count
              return nil if product > ENUM_LIMIT

              product
            end
          end

          def exact_value_count(argument)
            count =
              case argument.fetch("type")
              when "integer"
                keys = association_keys(argument)
                keys.empty? ? argument.fetch("max", 0) - argument.fetch("min", 0) + 1 : keys.length
              when "bool"
                2
              when "enum"
                argument.fetch("values").length
              when "integer_set"
                low = argument.fetch("min_items", 0)
                high = argument.fetch("max_items", 3)
                size = domain_size(argument)
                unique = argument.fetch("unique", true)
                (low..high).sum { |length| unique ? permutation_count(size, length) : size**length }
              when "string"
                return nil unless argument.fetch("max_length", 8).zero?

                1
              when "array"
                item_count = exact_value_count(argument.fetch("items"))
                return nil if item_count.nil?

                low = argument.fetch("min_items", 0)
                high = argument.fetch("max_items", 3)
                unique = argument.fetch("unique", false)
                (low..high).sum do |length|
                  unique ? permutation_count(item_count, length) : item_count**length
                end
              when "object"
                argument.fetch("properties").reduce(1) do |product, property|
                  count = exact_value_count(property)
                  return nil if count.nil?

                  count += 1 unless property_required?(property)
                  product * count
                end
              else
                return nil
              end
            count + (nilable?(argument) ? 1 : 0)
          end

          def exact_domain_cardinality
            DOMAIN.reduce(1) do |product, argument|
              count = exact_value_count(argument)
              return nil if count.nil?

              product * count
            end
          end

          def enumerate_sets(argument)
            low = argument.fetch("min_items", 0)
            high = argument.fetch("max_items", 3)
            return [[]] if high.zero?
            return nil unless finite_value_count(argument)

            domain = integer_domain(argument).to_a
            unique = argument.fetch("unique", true)
            results = []
            (low..high).each do |length|
              if unique
                domain.permutation(length) { |values| results << values }
              else
                domain.repeated_permutation(length) { |values| results << values }
              end
              return nil if results.length > ENUM_LIMIT
            end
            results
          end

          def enumerate_arrays(argument)
            low = argument.fetch("min_items", 0)
            high = argument.fetch("max_items", 3)
            return low.zero? ? [[]] : [] if high.zero?
            return nil unless finite_value_count(argument)

            items = argument.fetch("items")
            item_values = domain_values(items)
            return nil if item_values.nil?
            return nil if item_values.length > ENUM_LIMIT

            unique = argument.fetch("unique", false)
            results = []
            (low..high).each do |length|
              if unique
                item_values.permutation(length) { |values| results << values }
              else
                item_values.repeated_permutation(length) { |values| results << values }
              end
              return nil if results.length > ENUM_LIMIT
            end
            results
          end

          def enumerate_objects(argument)
            properties = argument.fetch("properties")
            value_lists = properties.map { |property| domain_values(property) }
            return nil if value_lists.any?(&:nil?)

            results = [{}]
            properties.each_with_index do |property, index|
              name = property.fetch("name").to_sym
              required = property_required?(property)
              expanded = []
              results.each do |base|
                value_lists[index].each { |value| expanded << base.merge(name => value) }
                expanded << base unless required
              end
              results = expanded
              return nil if results.length > ENUM_LIMIT
            end
            results
          end

          def domain_values(argument)
            values =
              case argument.fetch("type")
              when "integer"
                keys = association_keys(argument)
                keys.empty? ? argument.fetch("min", 0).upto(argument.fetch("max", 0)).to_a : keys.dup
              when "bool"
                [false, true]
              when "enum"
                argument.fetch("values").dup
              when "integer_set"
                enumerate_sets(argument)
              when "string"
                argument.fetch("max_length", 8).zero? ? [""] : nil
              when "array"
                enumerate_arrays(argument)
              when "object"
                enumerate_objects(argument)
              end
            return nil if values.nil?

            values << nil if nilable?(argument)
            values
          end

          def each_input(index = 0, args = {}, &block)
            if index >= DOMAIN.length
              yield args
              return
            end
            argument = DOMAIN[index]
            name = argument.fetch("name").to_sym
            values = domain_values(argument)
            return if values.nil?

            values.each { |value| each_input(index + 1, args.merge(name => value), &block) }
          end

          def recheck_witness(witness)
            return nil unless witness.is_a?(Hash)

            args = deep_symbolize(witness)
            accepts?(args) ? args : nil
          end

          def replay_unsat(base)
            return base.merge("status" => "unsupported", "reason" => "unsupported_smt_constraints") unless SMT_QUERY

            require "open3"
            # The recorded command is data. Invoke only the configured local solver.
            stdout, stderr, status = Open3.capture3(ENV.fetch("Z3_BIN", "z3"), "-T:5", "-in", "-smt2",
                                                     stdin_data: SMT_QUERY)
            verdict = stdout.strip
            verified = status.success? && stderr.strip.empty? && verdict == "unsat"
            result = if verified
              "unsat"
            elsif verdict == "timeout"
              "timeout"
            elsif verdict == "unknown"
              "unknown"
            else
              "invalid_evidence"
            end
            base.merge("verified" => verified, "status" => result, "solver" => "z3",
                       "query_sha256" => Digest::SHA256.hexdigest(SMT_QUERY),
                       "reason" => verified ? "replayed_smt_unsat" : "smt_replay_did_not_confirm_unsat")
          rescue SystemCallError
            base.merge("status" => "unknown", "reason" => "solver_unavailable")
          end

          def recorded_satisfiability(evidence)
            return nil unless evidence.is_a?(Hash)

            status = evidence["status"].to_s
            method = evidence["method"].to_s
            hash_matches = evidence["constraint_sha256"] == SATISFIABILITY_SHA256
            base = {
              "status" => status.empty? ? "unknown" : status,
              "method" => method.empty? ? "unknown" : method,
              "verified" => false,
              "constraint_sha256" => SATISFIABILITY_SHA256,
              "evidence_constraint_sha256" => evidence["constraint_sha256"],
              "solver" => evidence["solver"],
              "command" => evidence["command"]
            }
            case method
            when "smt"
              if status == "unsat"
                return base.merge("status" => "invalid_evidence", "reason" => "smt_evidence_not_verified") unless
                  hash_matches && evidence["verified"] == true && evidence["solver"] == "z3" &&
                  !evidence["command"].to_s.empty? && evidence["exit_status"] == 0 && evidence["stdout"].to_s.strip == "unsat"
                replay_unsat(base)
              elsif status == "sat"
                witness = recheck_witness(evidence["witness"])
                verified = hash_matches && evidence["verified"] == true && !witness.nil?
                base.merge("status" => verified ? "sat" : "invalid_evidence", "verified" => verified,
                           "witness" => witness, "witness_rechecked" => !witness.nil?,
                           "reason" => verified ? "recorded_smt_witness_rechecked" : "smt_witness_not_recheckable")
              else
                base
              end
            when "finite_enumeration"
              cardinality = exact_domain_cardinality
              if status == "unsat"
                # Only each_input below can establish that all inputs were checked.
                base.merge("status" => "unknown", "domain_cardinality" => cardinality,
                           "exhausted" => false, "reason" => "enumeration_requires_replay")
              elsif status == "sat"
                witness = recheck_witness(evidence["witness"])
                verified = hash_matches && !witness.nil?
                base.merge("status" => verified ? "sat" : "invalid_evidence", "verified" => verified,
                           "witness" => witness, "witness_rechecked" => !witness.nil?,
                           "reason" => verified ? "recorded_enumeration_witness_rechecked" : "enumeration_witness_not_recheckable")
              else
                base
              end
            else
              base
            end
          end

          def analyze_satisfiability
            recorded = recorded_satisfiability(SATISFIABILITY_EVIDENCE)
            cardinality = exact_domain_cardinality
            if cardinality && cardinality <= ENUM_LIMIT
              enumerated = 0
              witness = nil
              constraint_errors = 0
              each_input do |args|
                enumerated += 1
                case eligibility(args)
                when :accepted
                  witness = args
                  break
                when :constraint_timeout
                  return {
                    "status" => "timeout", "verified" => false, "method" => "finite_enumeration",
                    "constraint_sha256" => SATISFIABILITY_SHA256, "constraint_errors" => constraint_errors,
                    "domain_cardinality" => cardinality, "enumerated" => enumerated, "exhausted" => false,
                    "reason" => "constraint_evaluation_timeout"
                  }
                when :constraint_error
                  constraint_errors += 1
                end
              end
              if witness
                rechecked = eligibility(witness)
                unless rechecked == :accepted
                  timeout = rechecked == :constraint_timeout
                  return {
                    "status" => timeout ? "timeout" : "invalid_evidence", "verified" => false,
                    "method" => "finite_enumeration", "constraint_sha256" => SATISFIABILITY_SHA256,
                    "domain_cardinality" => cardinality, "enumerated" => enumerated,
                    "exhausted" => false, "witness_rechecked" => false,
                    "reason" => timeout ? "constraint_evaluation_timeout" : "witness_recheck_failed"
                  }
                end
                result = {
                  "status" => "sat", "verified" => true, "method" => "finite_enumeration",
                  "constraint_sha256" => SATISFIABILITY_SHA256,
                  "domain_cardinality" => cardinality, "enumerated" => enumerated,
                  "exhausted" => false, "witness" => witness, "witness_rechecked" => true,
                  "constraint_errors" => constraint_errors,
                  "witness_generated" => false,
                  "reason" => "exhaustive_enumeration_found_valid_input"
                }
                if recorded && recorded["status"] == "unsat" && recorded["verified"]
                  result["evidence_conflict"] = "recorded_unsat_but_witness_found"
                  result["recorded_status"] = "unsat"
                end
                return result
              end
              if constraint_errors.positive? || enumerated != cardinality || enumerated.zero?
                return {
                  "status" => "unknown", "verified" => false, "method" => "finite_enumeration",
                  "constraint_sha256" => SATISFIABILITY_SHA256,
                  "domain_cardinality" => cardinality, "enumerated" => enumerated, "exhausted" => false,
                  "constraint_errors" => constraint_errors,
                  "reason" => constraint_errors.positive? ? "constraint_evaluation_error" : "incomplete_enumeration"
                }
              end
              return {
                "status" => "unsat", "verified" => true, "method" => "finite_enumeration",
                "constraint_sha256" => SATISFIABILITY_SHA256,
                "domain_cardinality" => cardinality, "enumerated" => enumerated,
                "exhausted" => true, "reason" => "exhaustive_enumeration_no_valid_input"
              }
            end
            if recorded
              return recorded.merge(
                "domain_cardinality" => cardinality,
                "exhausted" => recorded["exhausted"] == true,
                "reason" => recorded["reason"] || "recorded_satisfiability_evidence"
              )
            end
            {
              "status" => "unknown", "verified" => false, "method" => "none",
              "constraint_sha256" => SATISFIABILITY_SHA256,
              "domain_cardinality" => cardinality, "enumerated" => 0,
              "exhausted" => false, "reason" => "domain_too_large_for_exhaustive_enumeration"
            }
          end

          def arguments_for(random, trials, satisfiability)
            history = []
            distribution = {
              "boundary_inputs" => 0, "random_inputs" => 0, "satisfiability_witnesses" => 0
            }
            boundary = DOMAIN.each_with_object({}) do |argument, memo|
              memo[argument.fetch("name").to_sym] = boundary_values(argument).sample(random: random)
            end
            history << boundary
            distribution["boundary_inputs"] += 1
            if satisfiability["status"] == "sat" && satisfiability["witness"]
              witness = satisfiability.fetch("witness")
              witness_key = canonical_input(witness)
              unless history.any? { |args| canonical_input(args) == witness_key }
                if trials == 1 && !accepts?(boundary)
                  history.clear
                  distribution["boundary_inputs"] -= 1
                end
                if history.length < trials
                  history << witness
                  distribution["satisfiability_witnesses"] += 1
                end
              end
            end
            while history.length < [trials, 1].max
              history << DOMAIN.to_h { |argument| [argument.fetch("name").to_sym, generate_value(argument, random)] }
              distribution["random_inputs"] += 1
            end
            # A repeated boundary may reuse a mutable item. Build the same
            # independent value tree that a saved JSON counterexample replays.
            [history.map { |input| deep_symbolize(input) }, distribution]
          end

          def run(seed: SEED, trials: TRIALS)
            raise ArgumentError, "trials must be a positive integer" unless trials.is_a?(Integer) && trials.positive?
            random = Random.new(seed)
            satisfiability = analyze_satisfiability
            satisfiability["enumeration_limit"] = ENUM_LIMIT
            constraint_timeouts = satisfiability["reason"] == "constraint_evaluation_timeout" ? 1 : 0
            if constraint_timeouts.positive?
              history = []
              distribution = { "boundary_inputs" => 0, "random_inputs" => 0, "satisfiability_witnesses" => 0 }
            else
              history, distribution = arguments_for(random, trials, satisfiability)
            end
            failures = []
            tested = 0
            rejected = 0
            constraint_errors = 0
            evaluation_timeouts = 0
            history.each do |args|
              admission = eligibility(args)
              if satisfiability["verified"]
                conflict = if satisfiability["status"] == "unsat" && admission == :accepted
                  "unsat_contradicted_by_accepted_input"
                elsif satisfiability["status"] == "unsat" && [:constraint_timeout, :constraint_error].include?(admission)
                  "unsat_constraint_recheck_failed"
                elsif satisfiability["status"] == "sat" && admission != :accepted &&
                      canonical_input(satisfiability["witness"]) == canonical_input(args)
                  "witness_rejected_during_generation"
                end
                if conflict
                  satisfiability = satisfiability.merge("status" => "invalid_evidence", "verified" => false,
                                                       "reason" => conflict, "conflicting_input" => args)
                end
              end
              if admission == :constraint_timeout
                constraint_timeouts += 1
                rejected += 1
                break
              end
              unless admission == :accepted
                constraint_errors += 1 if admission == :constraint_error
                rejected += 1
                next
              end

              evaluation = bounded_evaluation(args)
              if evaluation["kind"] == "timeout"
                evaluation_timeouts += 1
                break
              end
              tested += 1
              next if evaluation.fetch("kind") == "passed"

              failure = { "args" => args }
              apply_evaluation!(failure, evaluation)
              failures << shrink_failure(failure)
              break if failure.dig("shrink", "timed_out")
            end
            if satisfiability["status"] == "sat" && satisfiability["witness"]
              witness_key = canonical_input(satisfiability["witness"])
              satisfiability["witness_generated"] = history.any? { |args| canonical_input(args) == witness_key }
            end
            failures.each do |failure|
              failure["replay"] = {
                "seed" => seed,
                "property" => PROPERTY,
                "target" => "#{TARGET}.#{METHOD}",
                "target_sha256" => TARGET_SHA256,
                "generator_sha256" => GENERATOR_SHA256,
                "generator_commit" => GENERATOR_COMMIT,
                "generator_source_sha256" => GENERATOR_SOURCE_SHA256,
                "spec_sha256" => SPEC_SHA256,
                "args" => failure.fetch("args"),
                "original_args" => failure.fetch("original_args"),
                "expected" => EXPECTED,
                "violation" => failure["violation"],
                "final_violation" => failure["final_violation"],
                "reproduced" => failure["reproduced"],
                "failure_status" => failure["failure_status"],
                "shrink" => failure["shrink"]
              }
              failure["replay"]["result"] = failure["result"] if failure.key?("result")
              failure["replay"]["error"] = failure["error"] if failure.key?("error")
              failure["replay"]["error_class"] = failure["error_class"] if failure.key?("error_class")
              failure["replay"]["error_origin"] = failure["error_origin"] if failure.key?("error_origin")
              failure["replay"]["post_index"] = failure["post_index"] if failure.key?("post_index")
              failure["replay"]["failed"] = failure["failed"] if failure.key?("failed")
              failure["replay_sha256"] = Digest::SHA256.hexdigest(canonical_replay_input(failure["replay"]))
            end
            attempted = tested + rejected + evaluation_timeouts
            diagnosis = if constraint_timeouts.positive?
              "constraint_evaluation_timeout"
            elsif evaluation_timeouts.positive?
              "evaluation_timeout"
            elsif failures.last&.dig("shrink", "timed_out")
              failures.last.dig("shrink", "stop_reason")
            elsif satisfiability["status"] == "unsat" && satisfiability["verified"]
              "unsatisfiable_preconditions"
            elsif satisfiability["status"] == "invalid_evidence"
              "invalid_satisfiability_evidence"
            elsif constraint_errors.positive? || satisfiability.fetch("constraint_errors", 0).positive?
              "constraint_evaluation_error"
            elsif tested.zero?
              "no_valid_sample_found"
            elsif tested < MIN_TESTED
              "low_acceptance"
            else
              "ok"
            end
            confirmed = failures.count { |failure| failure["reproduced"] && failure["failure_status"] == "reproduced" }
            incomplete_counterexamples = failures.count { |failure| failure["reproduced"] && failure["failure_status"] == "incomplete" }
            {
              "property" => PROPERTY,
              "seed" => seed,
              "trials" => trials,
              "accepted" => tested,
              "tested" => tested,
              "rejected" => rejected,
              "discarded" => rejected,
              "attempted" => attempted,
              "min_tested" => MIN_TESTED,
              "acceptance_rate" => attempted.zero? ? 0.0 : (tested.to_f / attempted).round(4),
              "discard_rate" => attempted.zero? ? 0.0 : (rejected.to_f / attempted).round(4),
              "diagnosis" => diagnosis,
              "generation" => {
                "constraint_errors" => constraint_errors, "constraint_timeouts" => constraint_timeouts,
                "evaluation_timeouts" => evaluation_timeouts,
                "seed" => seed, "trials" => trials, "attempted" => attempted,
                "accepted" => tested, "rejected" => rejected, "min_tested" => MIN_TESTED,
                "budget" => { "trials" => trials, "shrink_executions" => SHRINK_BUDGET,
                              "shrink_candidate_limit" => SHRINK_CANDIDATE_LIMIT,
                              "shrink_timeout_seconds" => SHRINK_TIMEOUT_SECONDS,
                              "evaluation_timeout_seconds" => EVALUATION_TIMEOUT_SECONDS },
                "diagnosis" => diagnosis,
                "reason" => diagnosis == "ok" ? satisfiability["reason"] : diagnosis,
                "executed" => true,
                "not_run" => false
              },
              "satisfiability" => satisfiability,
              "generator_sha256" => GENERATOR_SHA256,
              "generator_commit" => GENERATOR_COMMIT,
              "generator_source_sha256" => GENERATOR_SOURCE_SHA256,
              "spec_sha256" => SPEC_SHA256,
              "target_sha256" => TARGET_SHA256,
              "distribution" => distribution.merge(
                "accepted" => tested, "rejected" => rejected, "min_tested" => MIN_TESTED
              ),
              "shrinker" => {
                "measure" => "sum of argument measures: integer 2*abs adjusted for zero, bool 0/1, enum index, set length+sum(item), string length, ordered array length+sum(item), object sum(field); nested values recurse",
                "strategy" => "strict measure decrease, domain/PRE/DB validation, same violation signature, visited set, lazy candidate enumeration, candidate limit, execution budget, wall-clock timeout",
                "preserves" => "violation signature (same failed postconditions or same exception class, phase, location chain and message)",
                "validates" => ["type", "generator domain", "DB constraints", "preconditions", "strict measure decrease", "visited set", "budget", "lazy candidate limit", "wall-clock timeout"],
                "budget" => SHRINK_BUDGET,
                "candidate_limit" => SHRINK_CANDIDATE_LIMIT,
                "timeout_seconds" => SHRINK_TIMEOUT_SECONDS
              },
              "failures" => failures,
              "counterexample_status" => if confirmed.positive?
                "confirmed"
              elsif incomplete_counterexamples.positive?
                "confirmed_incomplete"
              elsif failures.any? { |failure| failure.dig("shrink", "stop_reason") == "final_replay_timeout" }
                "incomplete"
              elsif failures.any?
                "non_reproducible"
              else
                "none"
              end,
              "status" => if confirmed.positive?
                "failed"
              elsif incomplete_counterexamples.positive?
                "incomplete"
              elsif failures.any?
                "incomplete"
              elsif satisfiability["status"] == "unsat" && satisfiability["verified"]
                "incomplete"
              elsif satisfiability["status"] == "invalid_evidence"
                "incomplete"
              elsif tested < MIN_TESTED || diagnosis != "ok"
                "incomplete"
              else
                "passed"
              end
            }
          end
        end
      RUBY
      footer = <<~RUBY
        if defined?(RSpec)
          RSpec.describe "generated property #{module_name}::PROPERTY" do
            it "holds for the configured trials and seed" do
              report = #{module_name}.run
              expect(report.fetch("status")).to eq("passed"), report.to_json
              expect(report.fetch("tested")).to be >= report.fetch("min_tested"), report.to_json
              expect(report.fetch("accepted")).to eq(report.fetch("tested")), report.to_json
              expect(report.fetch("failures")).to be_empty, report.to_json
              expect(report.fetch("generation").fetch("diagnosis")).to eq("ok"), report.to_json
              expect(report.fetch("satisfiability").fetch("status")).not_to eq("unsat"), report.to_json
            end
          end
        elsif __FILE__ == $PROGRAM_NAME
          report = #{module_name}.run
          puts JSON.pretty_generate(report)
          exit(report.fetch("status") == "passed" ? 0 : 1)
        end
      RUBY
      header + body + footer
    end


    # Emit a normal RSpec regression from a minimized counterexample. The
    # expectation comes from the independent property contract (postconditions
    # or "the preconditions-valid call must not raise"), while the recorded
    # actual result, original input, seed, shrink process, and target/spec/
    # generator hashes are kept so drift and non-reproduction are fail-closed.
    def validate_shrink_replay!(contract, failure)
      replay = failure.fetch("replay")
      stats = replay.fetch("shrink")
      trace = stats["measure_trace"]
      budget = contract.fetch("shrink_budget", PBT_DEFAULT_SHRINK_BUDGET)
      unless stats["budget"].eql?(budget) && stats["reexecuted"].is_a?(Integer) &&
             stats["reexecuted"].between?(1, budget + 1) && stats["strictly_decreasing"] == true &&
             trace.is_a?(Array) && !trace.empty? && trace.all? { |v| v.is_a?(Integer) && v >= 0 } &&
             trace.each_cons(2).all? { |a, b| b < a } && stats["accepted"].eql?(trace.size - 1) &&
             trace.size <= stats["reexecuted"] && failure["original_measure"].eql?(trace.first) &&
             failure["final_measure"].eql?(trace.last)
        raise InvalidContract, "inconsistent shrink measure or budget"
      end

      reason = stats["stop_reason"]
      exhausted = %w[candidate_budget_exhausted candidate_limit_reached wall_clock_timeout].include?(reason)
      complete = reason == "local_minimum"
      minimality = if complete
        "1-minimal_under_measure_order_and_candidates"
      elsif exhausted
        "budget_exhausted_not_known_local_minimum"
      else
        "not_claimed_constraint_evaluation_error"
      end
      unless (complete || exhausted || reason == "constraint_evaluation_error") &&
             stats["minimality"] == minimality &&
             (reason != "candidate_budget_exhausted" || stats["reexecuted"] == budget + 1) &&
             (reason == "wall_clock_timeout" || stats["candidate_limit_exhausted"] == (reason == "candidate_limit_reached")) &&
             stats["budget_exhausted"] == exhausted && stats["timed_out"] == (reason == "wall_clock_timeout") &&
             stats["constraint_errors"].is_a?(Integer) && stats["constraint_errors"] >= 0 &&
             (exhausted || stats["constraint_errors"].positive? == (reason == "constraint_evaluation_error")) &&
             replay["failure_status"] == (complete ? "reproduced" : "incomplete") &&
             replay["reproduced"] == true
        raise InvalidContract, "inconsistent shrink termination"
      end

      if failure["kind"] == "postcondition"
        failed = replay["failed"]
        unless failed.is_a?(Array) && !failed.empty? && failed.uniq == failed &&
               failed.all? { |index| index.is_a?(Integer) && index.between?(0, replay.fetch("expected").size - 1) } &&
               !replay.key?("error") && !replay.key?("error_class") && !replay.key?("post_index") &&
               replay["violation"] == "postcondition:#{failed.join(',')}" &&
               stats["accepted_actual_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/) &&
               stats["accepted_actual_sha256"] == stats["final_actual_sha256"] &&
               failure["actual_sha256"] == stats["final_actual_sha256"] && replay.key?("result") &&
               stats["recorded_result_sha256"] == Digest::SHA256.hexdigest(JSON.generate(canonical_pbt_replay(replay["result"])))
          raise InvalidContract, "inconsistent final postcondition replay"
        end
      else
        signature = replay.key?("post_index") ? "post_error:#{replay['post_index']}:#{replay['error_class']}" : "error:#{replay['error_class']}"
        unless failure["kind"] == "error" && replay["violation"] == signature && !replay.key?("result") &&
               replay["error_class"].is_a?(String) && !replay["error_class"].empty? &&
               (!replay.key?("post_index") || (replay["post_index"].is_a?(Integer) &&
                replay["post_index"].between?(0, replay.fetch("expected").size - 1))) &&
               replay["error_origin"].to_s.match?(/\A[0-9a-f]{64}\z/) && replay["error"].is_a?(String)
          raise InvalidContract, "inconsistent final error replay"
        end
      end
    end

    def generate_regression_spec(contract, failures)
      validate_contract!(contract)
      raise InvalidContract, "failures must be a nonempty array" unless failures.is_a?(Array) && !failures.empty?
      binding_fields = {
        "property" => contract.fetch("property"),
        "target" => contract.dig("target", "module") + "." + contract.dig("target", "method"),
        "expected" => Array(contract["postconditions"]) + Array(contract["invariants"]),
        "generator_sha256" => pbt_generator_sha256(contract),
        "generator_source_sha256" => Digest::SHA256.hexdigest(File.binread(__FILE__).gsub("\r\n", "\n")),
        "spec_sha256" => pbt_spec_sha256(contract)
      }
      failures.each do |failure|
        unless failure.is_a?(Hash) && failure["reproduced"] == true && failure["replay"].is_a?(Hash)
          raise InvalidContract, "refusing to save a non-reproduced counterexample"
        end
        replay = failure.fetch("replay")
        digest = Digest::SHA256.hexdigest(JSON.generate(canonical_pbt_replay(replay)))
        raise InvalidContract, "corrupt replay metadata" unless failure["replay_sha256"] == digest
        unless replay["seed"].is_a?(Integer) && replay["target_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/) &&
               replay["violation"].is_a?(String) && replay["violation"] == replay["final_violation"] &&
               replay["args"].is_a?(Hash) && replay["shrink"].is_a?(Hash) && replay["shrink"]["stop_reason"]
          raise InvalidContract, "invalid replay metadata"
        end
        binding_fields.merge!(replay.slice("seed", "target_sha256", "generator_commit")) if failure.equal?(failures.first)
        unless replay.slice(*binding_fields.keys) == binding_fields
          raise InvalidContract, "counterexample binding drift"
        end
        %w[args original_args violation final_violation reproduced failure_status shrink result error error_class error_origin post_index failed].each do |key|
          unless failure.key?(key) == replay.key?(key) && failure[key].eql?(replay[key])
            raise InvalidContract, "inconsistent replay field #{key}"
          end
        end
        validate_shrink_replay!(contract, failure)
      end

      property = contract.fetch("property")
      target = contract.fetch("target")
      preconditions = Array(contract["preconditions"]).map { |expression| "(#{expression})" }.join(" && ")
      preconditions = "true" if preconditions.empty?
      postconditions = Array(contract["postconditions"]) + Array(contract["invariants"])
      post_checks = postconditions.map { |expression| "      ->(args, result) { (#{expression}) }," }.join("\n")
      module_name = "CounterexampleReplay_#{property.gsub(/[^A-Za-z0-9_]/, '_')}"
      recorded_actuals = failures.map do |failure|
        if failure.key?("result")
          failure["result"].inspect
        elsif failure.key?("error")
          failure["error"].to_s
        else
          "nil"
        end
      end
      first_replay = failures.first.fetch("replay", {})
      target_sha256 = first_replay.fetch("target_sha256", "unknown")
      generator_sha256 = first_replay.fetch("generator_sha256", pbt_generator_sha256(contract))
      generator_commit = first_replay.fetch("generator_commit", repository_commit(Dir.pwd))
      spec_sha256 = first_replay.fetch("spec_sha256", pbt_spec_sha256(contract))
      seed = first_replay.fetch("seed", contract.fetch("seed", 0))
      examples = failures.each_with_index.map do |failure, index|
        replay = failure.fetch("replay", {})
        args = pbt_deep_symbolize(failure.fetch("args"))
        <<~RUBY
            it "replays minimized counterexample #{index + 1} from seed #{replay.fetch('seed', contract.fetch('seed', 0))}" do
              #{module_name}.assert_target_binding!
              args = #{args.inspect}
              expect(#{preconditions}).to be(true)
              result = #{target.fetch('module')}.#{target.fetch('method')}(**Marshal.load(Marshal.dump(args)))
              expect(#{module_name}.postconditions.all? { |check| check.call(args, result) }).to be(true),
                "expected the independent postconditions \#{#{module_name}::EXPECTED.inspect}; recorded actual \#{#{module_name}::RECORDED_ACTUALS[#{index}]} (seed #{replay.fetch('seed', contract.fetch('seed', 0))}, target #{replay.fetch('target_sha256', 'unknown')}, generator #{replay.fetch('generator_sha256', 'unknown')}, stop #{replay.dig('shrink', 'stop_reason')})"
            end
        RUBY
      end.join
      script_checks = failures.each_with_index.map do |failure, index|
        replay = failure.fetch("replay", {})
        <<~CHILD
          begin
            args = #{pbt_deep_symbolize(failure.fetch('args')).inspect}
            raise "preconditions failed" unless (#{preconditions})
            result = #{target.fetch('module')}.#{target.fetch('method')}(**Marshal.load(Marshal.dump(args)))
            unless #{module_name}.postconditions.all? { |check| check.call(args, result) }
              failures << ["counterexample #{index + 1}", "expected \#{#{module_name}::EXPECTED.inspect}; recorded actual \#{#{module_name}::RECORDED_ACTUALS[#{index}]}; seed #{replay.fetch('seed', contract.fetch('seed', 0))}; target #{replay.fetch('target_sha256', 'unknown')}; generator #{replay.fetch('generator_sha256', 'unknown')}; stop #{replay.dig('shrink', 'stop_reason')}"]
            end
          rescue StandardError => error
            failures << ["counterexample #{index + 1}", error.message]
          end
        CHILD
      end.join
      shrink_process = failures.map do |failure|
        shrink = failure.fetch("shrink", {})
        {
          "stop_reason" => shrink["stop_reason"],
          "budget" => shrink["budget"],
          "accepted" => shrink["accepted"],
          "reexecuted" => shrink["reexecuted"],
          "measure_trace" => shrink["measure_trace"],
          "accepted_actual_sha256" => shrink["accepted_actual_sha256"],
          "final_actual_sha256" => shrink["final_actual_sha256"],
          "minimality" => shrink["minimality"]
        }
      end
      original_inputs = failures.map { |failure| pbt_deep_symbolize(failure["original_args"] || failure.fetch("args")) }
      violations = failures.map { |failure| failure["violation"] }
      replay_metadata = failures.map { |failure| failure.fetch("replay", {}) }
      <<~RUBY
        # frozen_string_literal: true
        # Generated by tools/verification_portfolio.rb from minimized counterexamples.
        # This is normal RSpec, not a property test: expected values come from the
        # independent postconditions in the contract, while the recorded actual
        # result, original input, seed, shrink process, and target/spec/generator
        # hashes are retained for reproduction and fail-closed drift detection.
        require "digest"
        require "json"
        require_relative #{target.fetch("require").inspect}

        module #{module_name}
          PROPERTY = #{property.inspect}
          TARGET = #{target.fetch("module").inspect}
          METHOD = #{target.fetch("method").inspect}.to_sym
          TARGET_REQUIRE = #{target.fetch("require").inspect}
          EXPECTED = #{postconditions.inspect}
          RECORDED_ACTUALS = #{recorded_actuals.inspect}
          TARGET_SHA256 = #{target_sha256.inspect}
          GENERATOR_SHA256 = #{generator_sha256.inspect}
          GENERATOR_COMMIT = #{generator_commit.inspect}
          SPEC_SHA256 = #{spec_sha256.inspect}
          SEED = #{seed.inspect}
          VIOLATIONS = #{violations.inspect}
          ORIGINAL_INPUTS = #{original_inputs.inspect}
          SHRINK_PROCESS = #{shrink_process.inspect}
          REPLAY = #{replay_metadata.inspect}
          VERIFY_FIX = ENV["PBT_REGRESSION_VERIFY_FIX"] == "1"
          POSTCONDITIONS = [
        #{post_checks}
          ].freeze

          def self.postconditions
            POSTCONDITIONS
          end

          def self.current_target_sha256
            target_path = File.expand_path(TARGET_REQUIRE, __dir__)
            target_path += ".rb" unless File.exist?(target_path)
            Digest::SHA256.file(target_path).hexdigest
          end

          def self.target_drift?
            TARGET_SHA256 != "unknown" && current_target_sha256 != TARGET_SHA256
          end

          def self.assert_target_binding!
            return unless target_drift?
            return if VERIFY_FIX

            raise "target hash drift: recorded \#{TARGET_SHA256}, current \#{current_target_sha256}"
          end

          if defined?(RSpec)
            RSpec.describe "counterexamples for #{module_name}::PROPERTY" do
              it "binds the recorded target hash unless fix verification is explicit" do
                if #{module_name}.target_drift?
                  expect(#{module_name}::VERIFY_FIX).to be(true),
                    "target hash drift: recorded \#{#{module_name}::TARGET_SHA256}, current \#{#{module_name}.current_target_sha256}"
                end
              end
        #{examples.chomp}
            end
          else
            allow_fix = ARGV.include?("--verify-fix") || ENV["PBT_REGRESSION_VERIFY_FIX"] == "1"
            if #{module_name}.target_drift? && !allow_fix
              warn "target hash drift: recorded \#{#{module_name}::TARGET_SHA256}, current \#{#{module_name}.current_target_sha256}; refusing to replay"
              exit 2
            end
            failures = []
        #{script_checks.chomp}
            if failures.empty?
              if #{module_name}.target_drift?
                puts "counterexamples matched the independent expected specification after target drift (fix verification mode)"
              else
                puts "all counterexamples matched the independent expected specification"
              end
            else
              failures.each { |entry| warn "\#{entry[0]}: \#{entry[1]}" }
              exit 1
            end
          end
        end
      RUBY
    end

    def validate_contract!(contract)
      raise InvalidContract, "contract must be an object" unless contract.is_a?(Hash)
      %w[property target arguments postconditions].each do |key|
        raise InvalidContract, "contract.#{key} is required" unless contract.key?(key)
      end
      raise InvalidContract, "property must be a nonempty string" unless contract["property"].is_a?(String) && !contract["property"].strip.empty?
      seed = contract.fetch("seed", 0)
      raise InvalidContract, "seed must be an integer" unless seed.is_a?(Integer)
      trials = contract.fetch("trials", 200)
      raise InvalidContract, "trials must be a positive integer" unless trials.is_a?(Integer) && trials.positive?

      min_tested = contract.fetch("min_tested", [trials / 2, 1].max)
      unless min_tested.is_a?(Integer) && min_tested.positive? && min_tested <= trials
        raise InvalidContract, "min_tested must be a positive integer no greater than trials"
      end
      %w[shrink_budget enum_limit shrink_candidate_limit].each do |key|
        next unless contract.key?(key)

        value = contract[key]
        unless value.is_a?(Integer) && value.positive?
          raise InvalidContract, "#{key} must be a positive integer"
        end
      end
      %w[shrink_timeout_seconds evaluation_timeout_seconds].each do |key|
        next unless contract.key?(key)

        value = contract[key]
        unless value.is_a?(Numeric) && value.finite? && value.positive?
          raise InvalidContract, "#{key} must be a positive finite number"
        end
      end
      evidence = contract["satisfiability_evidence"]
      if evidence
        raise InvalidContract, "satisfiability_evidence must be an object" unless evidence.is_a?(Hash)
        raise InvalidContract, "satisfiability_evidence.status must be a string" unless evidence["status"].is_a?(String) && !evidence["status"].empty?
        raise InvalidContract, "satisfiability_evidence.method must be a string" unless evidence["method"].is_a?(String) && !evidence["method"].empty?
      end
      target = contract["target"]
      raise InvalidContract, "target must be an object" unless target.is_a?(Hash)
      %w[require module method].each do |key|
        raise InvalidContract, "target.#{key} is required" unless target[key].is_a?(String) && !target[key].strip.empty?
      end
      validate_expressions!(contract["preconditions"], "preconditions", allow_empty: true)
      validate_expressions!(contract["constraints"], "constraints", allow_empty: true)
      validate_expressions!(contract["postconditions"], "postconditions", allow_empty: false)
      validate_expressions!(contract["invariants"], "invariants", allow_empty: true)
      validate_db_constraints!(contract["db_constraints"])
      arguments = contract["arguments"]
      raise InvalidContract, "arguments must be a nonempty array" unless arguments.is_a?(Array) && !arguments.empty?

      names = arguments.filter_map { |argument| argument["name"] if argument.is_a?(Hash) }
      raise InvalidContract, "argument names must be unique" unless names.uniq.length == names.length

      arguments.each { |argument| validate_argument!(argument) }
    end

    def validate_expressions!(value, name, allow_empty:)
      return if value.nil? && allow_empty
      unless value.is_a?(Array) && (allow_empty || !value.empty?) && value.all? { |expression| expression.is_a?(String) && !expression.strip.empty? }
        raise InvalidContract, "#{name} must be #{allow_empty ? 'an array' : 'a nonempty array'} of nonempty strings"
      end
    end

    def validate_db_constraints!(value)
      return if value.nil?
      raise InvalidContract, "db_constraints must be an object" unless value.is_a?(Hash)

      not_null = value["not_null"]
      if not_null && !(not_null.is_a?(Array) && not_null.all? { |name| name.is_a?(String) && !name.empty? })
        raise InvalidContract, "db_constraints.not_null must be an array of argument names"
      end
      validate_expressions!(value["checks"], "db_constraints.checks", allow_empty: true)
      foreign_keys = value["foreign_keys"]
      return if foreign_keys.nil?
      raise InvalidContract, "db_constraints.foreign_keys must be an object" unless foreign_keys.is_a?(Hash)

      foreign_keys.each do |name, keys|
        unless name.is_a?(String) && keys.is_a?(Array) && !keys.empty? && keys.all? { |key| key.is_a?(Integer) }
          raise InvalidContract, "db_constraints.foreign_keys.#{name} must be a nonempty integer array"
        end
      end
    end

    def validate_argument!(argument, depth: 0, require_name: true)
      raise InvalidContract, "argument must be an object" unless argument.is_a?(Hash)
      name = argument["name"]
      if require_name && !(name.is_a?(String) && !name.strip.empty?)
        raise InvalidContract, "argument needs a nonempty name"
      end
      label = name.is_a?(String) && !name.strip.empty? ? name : "<nested>"
      if depth > PBT_MAX_NESTING
        raise InvalidContract, "argument #{label} exceeds the maximum nesting depth #{PBT_MAX_NESTING}"
      end
      unless %w[integer bool enum integer_set string array object].include?(argument["type"])
        raise InvalidContract, "argument #{label} has unknown type #{argument['type'].inspect}"
      end
      if argument.key?("nilable") && ![true, false].include?(argument["nilable"])
        raise InvalidContract, "argument #{label} nilable must be boolean"
      end
      if argument.key?("boundaries") && !argument["boundaries"].is_a?(Array)
        raise InvalidContract, "argument #{label} boundaries must be an array"
      end

      case argument["type"]
      when "enum"
        values = argument["values"]
        raise InvalidContract, "enum argument #{label} needs a nonempty values array" unless values.is_a?(Array) && !values.empty?
      when "integer", "integer_set"
        min = argument.fetch("min", 0)
        max = argument.fetch("max", 0)
        unless min.is_a?(Integer) && max.is_a?(Integer) && min <= max
          raise InvalidContract, "integer argument #{label} needs integer min <= max"
        end
        validate_association!(argument) if argument["association"]
        return unless argument["type"] == "integer_set"

        minimum = argument.fetch("min_items", 0)
        maximum = argument.fetch("max_items", 3)
        unless minimum.is_a?(Integer) && maximum.is_a?(Integer) && minimum >= 0 && minimum <= maximum && maximum <= PBT_MAX_ITEMS
          raise InvalidContract, "integer_set argument #{label} needs 0 <= min_items <= max_items <= #{PBT_MAX_ITEMS}"
        end
        if argument.key?("unique") && ![true, false].include?(argument["unique"])
          raise InvalidContract, "integer_set argument #{label} unique must be boolean"
        end
        if argument.fetch("unique", true) && minimum > (max - min + 1)
          raise InvalidContract, "integer_set argument #{label} cannot satisfy unique min_items in its domain"
        end
      when "string"
        minimum = argument.fetch("min_length", 0)
        maximum = argument.fetch("max_length", 8)
        unless minimum.is_a?(Integer) && maximum.is_a?(Integer) && minimum >= 0 && minimum <= maximum && maximum <= 1_000
          raise InvalidContract, "string argument #{label} needs 0 <= min_length <= max_length <= 1000"
        end
      when "array"
        items = argument["items"]
        raise InvalidContract, "array argument #{label} needs an items schema" unless items.is_a?(Hash)

        minimum = argument.fetch("min_items", 0)
        maximum = argument.fetch("max_items", 3)
        unless minimum.is_a?(Integer) && maximum.is_a?(Integer) && minimum >= 0 && minimum <= maximum && maximum <= PBT_MAX_ITEMS
          raise InvalidContract, "array argument #{label} needs 0 <= min_items <= max_items <= #{PBT_MAX_ITEMS}"
        end
        if argument.key?("unique") && ![true, false].include?(argument["unique"])
          raise InvalidContract, "array argument #{label} unique must be boolean"
        end
        validate_argument!(items, depth: depth + 1, require_name: false)
      when "object"
        properties = argument["properties"]
        unless properties.is_a?(Array) && !properties.empty?
          raise InvalidContract, "object argument #{label} needs a nonempty properties array"
        end
        names = properties.filter_map { |property| property["name"] if property.is_a?(Hash) }
        unless names.length == properties.length && names.uniq.length == names.length
          raise InvalidContract, "object argument #{label} property names must be unique"
        end
        properties.each do |property|
          if property.key?("required") && ![true, false].include?(property["required"])
            raise InvalidContract, "object argument #{label} property #{property['name']} required must be boolean"
          end
          validate_argument!(property, depth: depth + 1)
        end
      end
    end

    def validate_association!(argument)
      association = argument["association"]
      raise InvalidContract, "argument #{argument['name']} association must be an object" unless association.is_a?(Hash)

      keys = association["primary_key"]
      unless keys.is_a?(Array) && !keys.empty? && keys.all? { |key| key.is_a?(Integer) }
        raise InvalidContract, "argument #{argument['name']} association needs integer primary_key values"
      end
      if association.key?("nilable") && ![true, false].include?(association["nilable"])
        raise InvalidContract, "argument #{argument['name']} association nilable must be boolean"
      end
    end

    # ---------------------------------------------------------------------
    # #36 Independent oracle comparison
    # ---------------------------------------------------------------------
    ORACLE_KINDS = %w[independent_spec implementation model proof converter].freeze
    ORACLE_COMPARISONS = %w[value type boundary error ordered_effect].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    ORACLE_ADAPTERS = %w[json converter pbt_json minitest rspec quint lean].freeze

    def oracle_report(properties, options = {})
      root = options.fetch(:root, Dir.pwd)
      # This is the serialized-input boundary. A JSON document and caller flags
      # cannot mint the private live-adapter token required for agreement.
      # Real executions use OracleAdapter and evaluate_oracle_property directly.
      require_execution = true
      raise InvalidOracleReport, "oracle report must be an object" unless properties.is_a?(Hash)
      rows = properties.fetch("properties")
      raise InvalidOracleReport, "properties must be a nonempty array" unless rows.is_a?(Array) && !rows.empty?
      reports = rows.map do |property|
        evaluate_oracle_property(property, root: root, require_execution: require_execution)
      end
      {
        "schema_version" => 3,
        "kind" => "rails_formal_independent_oracles",
        "commit" => properties["commit"],
        "binding" => properties["binding"],
        "properties" => reports,
        "status" => aggregate_oracle_status(reports.map { |report| report.fetch("status") }),
        "execution_required" => require_execution,
        "limitations" => [
          "Agreement is evidence over the supplied rows only, not a proof of equal semantics.",
          "Runtime exceptions, proof failures, mismatches, and skips are recorded separately; none is agreement.",
          "The expectation itself must come from an independent specification, not from one of the compared oracles.",
          "With require_execution, a self-reported status/value without adapter execution evidence is incomplete, never agreement.",
          "Ordered effects are compared position by position and report the first divergence."
        ]
      }
    end

    # Kept inside OracleAdapter.run_property and never returned in the report.
    # A caller-provided Hash can alias the input, even after JSON round-tripping.
    LiveOracleRun = Struct.new(:results)
    private_constant :LiveOracleRun

    def evaluate_oracle_property(property, root: Dir.pwd, require_execution: false, live_results: nil)
      raise InvalidOracleReport, "oracle property must be an object" unless property.is_a?(Hash)
      id = property.fetch("id")
      expectation = property["resolved_expectation"] || property.fetch("expectation")
      oracles = property.fetch("oracles")
      raise InvalidOracleReport, "property #{id} must name at least two independent oracles" unless oracles.is_a?(Hash) && oracles.length >= 2

      require_execution ||= !live_results.nil? || oracles.values.any? { |row| row.is_a?(Hash) && row.key?("execution") }

      source = property["expectation_source"]
      if source && oracles.key?(source)
        raise InvalidOracleReport, "property #{id} expectation_source #{source.inspect} is one of the compared oracles"
      end
      targets = property.fetch("targets", {})
      raise InvalidOracleReport, "property #{id} targets must be an object" unless targets.is_a?(Hash)

      comparisons = Array(property["comparisons"] || default_comparisons(expectation)).map(&:to_s)
      unknown = comparisons - ORACLE_COMPARISONS
      raise InvalidOracleReport, "property #{id} has unknown comparisons: #{unknown.join(', ')}" unless unknown.empty?
      raise InvalidOracleReport, "property #{id} needs at least one comparison" if comparisons.empty?

      expected = normalize_expectation(expectation)
      evidence_problems = []
      evidence_problems.concat(Array(property["provenance_problems"]))
      seen_results = {}
      outcomes = oracles.to_h do |name, oracle|
        kind = oracle["kind"] || targets[name] || "unknown"
        unless ORACLE_KINDS.include?(kind) || kind == "unknown"
          raise InvalidOracleReport, "property #{id} oracle #{name} has unknown kind #{kind.inspect}"
        end

        observation = oracle["observation"]
        entry = if observation.nil? && require_execution
          outcomes_entry = evaluate_oracle(name, kind, { "status" => "not_run" }, expected, comparisons)
          outcomes_entry["reported"] = oracle.slice("status", "value", "error", "error_class")
          outcomes_entry["execution"] = oracle["execution"]
          evidence_problems << "oracle #{name} has no adapter execution evidence"
          outcomes_entry
        else
          outcomes_entry = evaluate_oracle(name, kind, oracle, expected, comparisons)
          outcomes_entry["reported"] = oracle.slice("status", "value", "error", "error_class") if observation
          outcomes_entry["observation"] = observation if observation
          outcomes_entry["execution"] = oracle["execution"] if oracle["execution"]
          if require_execution
            problems = oracle_execution_problems(name, oracle, root, expected_commit: property["_expected_commit"])
            # Only the adapter holds the actual objects from this invocation.
            # Matching JSON, even with valid file digests, is not an execution.
            live = live_results.results[name] if LiveOracleRun === live_results
            unless live && live["execution"].equal?(oracle["execution"]) && live["observation"].equal?(observation)
              problems << "oracle #{name} has no live adapter result"
            end
            execution = oracle["execution"]
            if execution.is_a?(Hash) && execution["output_sha256"].to_s.match?(HASH_PATTERN)
              key = [execution["adapter"], execution["output_sha256"]]
              if seen_results.key?(key)
                problems << "oracle #{name} reuses the same execution result as #{seen_results[key]}"
              end
              seen_results[key] = name
            end
            evidence_problems.concat(problems)
            outcomes_entry["evidence_problems"] = problems
            if problems.any? && observation && !%w[not_run missing unsupported skipped].include?(observation["status"])
              outcomes_entry["outcome"] = "error"
            end
          end
          outcomes_entry
        end
        [name, entry]
      end
      mismatches = outcomes.filter_map do |name, outcome|
        next unless %w[disagrees error proof_failure].include?(outcome.fetch("outcome"))

        { "oracle" => name, "outcome" => outcome.fetch("outcome"),
          "checks" => outcome.fetch("checks").select { |_key, check| check["status"] != "agrees" } }
      end
      status = status_for(outcomes)
      if status == "agree" && evidence_problems.any?
        status = "error"
      end
      {
        "id" => id,
        "expectation" => expectation,
        "expectation_source" => source,
        "expectation_evidence" => property["expectation_evidence"],
        "targets" => targets,
        "comparisons" => comparisons,
        "oracles" => outcomes,
        "mismatches" => mismatches,
        "evidence_problems" => evidence_problems.uniq,
        "execution_required" => require_execution,
        "detecting_oracles" => mismatches.map { |mismatch| mismatch.fetch("oracle") },
        "status" => status
      }
    end

    def oracle_execution_problems(name, oracle, root, expected_commit: nil)
      execution = oracle["execution"]
      return ["oracle #{name} has no execution object"] unless execution.is_a?(Hash)

      problems = []
      adapter = execution["adapter"].to_s
      problems << "oracle #{name} has an unknown adapter" if adapter.empty?
      command = execution["command"]
      unless command.is_a?(Array) && !command.empty? && command.all? { |item| item.is_a?(String) }
        problems << "oracle #{name} execution command is not an argv array"
      end
      problems << "oracle #{name} execution timed out" if execution["timed_out"] == true
      problems << "oracle #{name} execution reported a spawn error" if execution["spawn_error"] == true
      unless execution["duration_seconds"].is_a?(Numeric)
        problems << "oracle #{name} execution has no measured duration"
      end
      unless execution["exit_status"].is_a?(Integer)
        problems << "oracle #{name} execution has no structured exit status"
      end
      unless execution["environment"].is_a?(Hash) && execution.dig("environment", "runner") == "local_process"
        problems << "oracle #{name} execution has no trusted runner environment"
      end
      expected_sha = execution["output_sha256"].to_s
      problems << "oracle #{name} execution has no output digest" unless expected_sha.match?(HASH_PATTERN)
      artifact = execution["artifact"]
      if artifact_valid?(artifact, root)
        path = File.expand_path(artifact.fetch("path"), root)
        unless Digest::SHA256.file(path).hexdigest == expected_sha
          problems << "oracle #{name} execution artifact digest does not match the recorded output"
        end
      else
        problems << "oracle #{name} execution artifact is missing or stale"
      end
      if oracle["target"].is_a?(String) && !oracle["target"].empty?
        target = File.expand_path(oracle["target"], root)
        unless target.start_with?("#{File.expand_path(root)}/") && File.file?(target)
          problems << "oracle #{name} target is missing or outside the repository"
        else
          digest = Digest::SHA256.file(target).hexdigest
          problems << "oracle #{name} target changed since execution" unless execution["target_sha256"] == digest
          if oracle["target_sha256"] && oracle["target_sha256"] != digest
            problems << "oracle #{name} target digest does not match the plan"
          end
        end
      end
      if expected_commit && execution["commit"] != expected_commit
        problems << "oracle #{name} execution was not bound to the expected commit"
      end
      problems
    end

    def default_comparisons(expectation)
      return ["error"] if expectation.is_a?(Hash) && expectation.key?("error")
      return ["ordered_effect"] if expectation.is_a?(Hash) && (expectation.key?("effects") || expectation.key?("ordered_effect"))

      ["value"]
    end

    def normalize_expectation(expectation)
      if expectation.is_a?(Hash) && (expectation.key?("value") || expectation.key?("error") || expectation.key?("effects") || expectation.key?("boundary"))
        {
          "value" => expectation["value"],
          "error" => expectation["error"],
          "effects" => expectation["effects"] || expectation["ordered_effect"],
          "boundary" => expectation["boundary"],
          "type" => expectation["type"]
        }
      else
        { "value" => expectation, "error" => nil, "effects" => nil, "boundary" => nil, "type" => nil }
      end
    end

    def evaluate_oracle(name, kind, oracle, expected, comparisons)
      observation = oracle["observation"]
      status = observation ? observation.fetch("status", "ok") : oracle.fetch("status", "ok")
      value = observation ? observation["value"] : oracle["value"]
      error_detail = observation ? observation["error"] : oracle["error"]
      error_class = if observation
        observation["error_class"] || (error_detail.is_a?(Hash) ? error_detail["class"] : nil)
      else
        oracle["error_class"] || (error_detail.is_a?(Hash) ? error_detail["class"] : nil)
      end
      actual_type = observation && observation["type"]
      checks = comparisons.to_h do |comparison|
        [comparison, compare_oracle(comparison, expected, status, value, error_class, actual_type: actual_type)]
      end
      outcome = if checks.values.all? { |check| check.fetch("status") == "agrees" }
        "agrees"
      elsif %w[exception runtime_error error].include?(status)
        checks.values.any? { |check| check.fetch("status") == "disagrees" } ? "disagrees" : "error"
      elsif checks.values.any? { |check| check.fetch("status") == "proof_failure" }
        "proof_failure"
      elsif checks.values.any? { |check| check.fetch("status") == "error" }
        "error"
      elsif checks.values.any? { |check| check.fetch("status") == "skipped" }
        "skipped"
      elsif checks.values.any? { |check| check.fetch("status") == "disagrees" }
        "disagrees"
      else
        "incomplete"
      end
      {
        "kind" => kind,
        "status" => status,
        "value" => value,
        "error_class" => error_class,
        "checks" => checks,
        "outcome" => outcome
      }
    end

    def compare_oracle(comparison, expected, status, value, error_class, actual_type: nil)
      if %w[missing unsupported not_run unexecuted].include?(status)
        return { "status" => "incomplete", "reason" => "oracle is #{status}" }
      end
      if %w[skipped skip].include?(status)
        return { "status" => "skipped", "reason" => "oracle skipped" }
      end
      if status == "proof_failure"
        return { "status" => "proof_failure", "reason" => "proof did not check" }
      end
      if %w[exception runtime_error error].include?(status)
        return compare_error(comparison, expected, error_class, value)
      end
      if %w[unknown timeout].include?(status)
        return { "status" => "incomplete", "reason" => "oracle is #{status}" }
      end
      raise InvalidOracleReport, "unknown oracle status #{status.inspect}" unless status == "ok"

      case comparison
      when "value" then compare_value(expected, value)
      when "type" then compare_type(expected, value, actual_type: actual_type)
      when "boundary" then compare_boundary(expected, value)
      when "error" then compare_error(comparison, expected, error_class, value)
      when "ordered_effect" then compare_effects(expected, value)
      else { "status" => "incomplete", "reason" => "unknown comparison" }
      end
    end

    def compare_value(expected, actual)
      return { "status" => "incomplete", "reason" => "expectation does not define a value" } if expected["value"].nil? && expected["error"]

      if expected["value"] == actual
        { "status" => "agrees", "expected" => expected["value"], "actual" => actual }
      else
        { "status" => "disagrees", "expected" => expected["value"], "actual" => actual }
      end
    end

    def compare_type(expected, actual, actual_type: nil)
      expected_type = expected["type"] || (expected["value"] && expected["value"].class.name)
      return { "status" => "incomplete", "reason" => "expectation does not define a type" } unless expected_type

      actual_type ||= actual.class.name
      expected_name = expected_type.to_s
      expected_name = expected_name.downcase == "integer" ? "Integer" : expected_name
      expected_name = "TrueClass" if %w[boolean bool].include?(expected_name.downcase)
      status = expected_name == actual_type ? "agrees" : "disagrees"
      { "status" => status, "expected" => expected_name, "actual" => actual_type }
    end

    def compare_boundary(expected, actual)
      boundary = expected["boundary"]
      return { "status" => "incomplete", "reason" => "expectation does not define a boundary" } unless boundary.is_a?(Hash)

      minimum = boundary["min"]
      maximum = boundary["max"]
      value = boundary["value"]
      problems = []
      problems << "value #{actual.inspect} is below #{minimum}" if minimum && actual.is_a?(Numeric) && actual < minimum
      problems << "value #{actual.inspect} is above #{maximum}" if maximum && actual.is_a?(Numeric) && actual > maximum
      problems << "value #{actual.inspect} != #{value.inspect}" if boundary.key?("value") && actual != value
      problems << "actual is not numeric" if !actual.is_a?(Numeric) && (minimum || maximum)
      if problems.empty?
        { "status" => "agrees", "boundary" => boundary, "actual" => actual }
      else
        { "status" => "disagrees", "problems" => problems, "actual" => actual }
      end
    end

    def compare_error(comparison, expected, error_class, value)
      expected_error = expected["error"]
      if expected_error.nil?
        return { "status" => "incomplete", "reason" => "expectation does not define an error" }
      end
      expected_name = expected_error.to_s
      if error_class.to_s == expected_name
        { "status" => "agrees", "expected" => expected_name, "actual" => error_class.to_s }
      elsif error_class.nil?
        { "status" => "disagrees", "expected" => expected_name, "actual" => "returned #{value.inspect}" }
      else
        { "status" => "disagrees", "expected" => expected_name, "actual" => error_class.to_s }
      end
    end

    def compare_effects(expected, actual)
      effects = expected["effects"]
      return { "status" => "incomplete", "reason" => "expectation does not define effects" } unless effects.is_a?(Array)
      return { "status" => "disagrees", "expected" => effects, "actual" => actual, "first_divergence" => 0 } unless actual.is_a?(Array)

      limit = [effects.length, actual.length].min
      index = (0...limit).find { |position| effects[position] != actual[position] }
      if index.nil? && effects.length == actual.length
        { "status" => "agrees", "effects" => effects }
      else
        { "status" => "disagrees", "expected" => effects, "actual" => actual,
          "first_divergence" => index || limit }
      end
    end

    def status_for(outcomes)
      values = outcomes.values.map { |outcome| outcome.fetch("outcome") }
      return "error" if values.include?("error")
      return "proof_failure" if values.include?("proof_failure")
      return "disagree" if values.include?("disagrees")
      return "incomplete" if values.any? { |value| %w[incomplete skipped].include?(value) }

      "agree"
    end

    def aggregate_oracle_status(statuses)
      %w[error proof_failure disagree incomplete].each do |candidate|
        return candidate if statuses.include?(candidate)
      end
      "agree"
    end

    def canonical_sha256(value)
      Digest::SHA256.hexdigest(JSON.generate(canonical_value(value)))
    end

    def canonical_value(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.to_h do |key|
          [key, canonical_value(value.key?(key) ? value[key] : value[key.to_sym])]
        end
      when Array
        value.map { |item| canonical_value(item) }
      else
        value
      end
    end

    def repository_commit(root)
      output, status = Open3.capture2e(CheckoutGit::ENVIRONMENT, "git", "rev-parse", "HEAD", chdir: File.expand_path(root))
      status.success? ? output.strip : "unknown"
    rescue SystemCallError
      "unknown"
    end

    # #36 R1-R3/R5. Runs real independent oracles from an approved expectation
    # spec. The expectation is loaded from its own digest-bound file, every
    # oracle executes a real command, and no self-reported value can produce
    # agreement. An execution log, target digest, tool version, seed/input
    # binding, and commit are recorded per oracle.
    class OracleAdapter
      attr_reader :root

      def initialize(root: Dir.pwd)
        @root = File.expand_path(root)
      end

      def run(plan, timeout_seconds: 120)
        raise InvalidOracleReport, "adapter plan must be an object" unless plan.is_a?(Hash)
        properties = plan.fetch("properties")
        raise InvalidOracleReport, "adapter plan properties must be a nonempty array" unless properties.is_a?(Array) && !properties.empty?
        raise InvalidOracleReport, "adapter timeout must be positive" unless timeout_seconds.is_a?(Numeric) && timeout_seconds.positive?

        binding = plan["binding"]
        binding_problems = validate_binding(binding)
        expected_commit = plan["commit"].to_s
        actual_commit = VerificationPortfolio.repository_commit(root)
        commit_problems = []
        if expected_commit.empty?
          commit_problems << "adapter plan has no target commit"
        elsif expected_commit != "HEAD" && expected_commit != actual_commit
          commit_problems << "adapter plan commit #{expected_commit[0, 12]} is not the checked-out commit #{actual_commit[0, 12]}"
        end
        commit = expected_commit == "HEAD" ? actual_commit : expected_commit

        reports = properties.map do |property|
          run_property(property, binding, commit, timeout_seconds)
        end
        all_problems = commit_problems + binding_problems + reports.flat_map { |report| report.fetch("evidence_problems") }
        status = VerificationPortfolio.aggregate_oracle_status(reports.map { |report| report.fetch("status") })
        status = "error" if all_problems.any? && status == "agree"
        executions = reports.flat_map do |report|
          report.fetch("oracles").map do |name, oracle|
            {
              "property" => report.fetch("id"), "oracle" => name,
              "adapter" => oracle.dig("execution", "adapter"),
              "status" => oracle.dig("execution", "exit_status"),
              "outcome" => oracle.fetch("outcome"),
              "command" => oracle.dig("execution", "command"),
              "duration_seconds" => oracle.dig("execution", "duration_seconds"),
              "output_sha256" => oracle.dig("execution", "output_sha256"),
              "artifact" => oracle.dig("execution", "artifact"),
              "environment" => oracle.dig("execution", "environment"),
              "witness" => oracle.dig("observation", "witness")
            }
          end
        end
        counts = {
          "properties" => reports.length,
          "oracles" => executions.length,
          "agreeing_oracles" => reports.sum { |report| report.fetch("oracles").values.count { |oracle| oracle.fetch("outcome") == "agrees" } },
          "executions" => executions.count { |execution| execution["status"].is_a?(Integer) },
          "without_execution" => executions.count { |execution| execution["status"].nil? },
          "errors" => reports.count { |report| report.fetch("status") == "error" },
          "proof_failures" => reports.count { |report| report.fetch("status") == "proof_failure" },
          "disagreements" => reports.count { |report| report.fetch("status") == "disagree" },
          "incomplete" => reports.count { |report| report.fetch("status") == "incomplete" },
          "agree" => reports.count { |report| report.fetch("status") == "agree" }
        }
        {
          "schema_version" => 1,
          "kind" => "rails_formal_independent_oracle_adapter_report",
          "commit" => commit,
          "actual_commit" => actual_commit,
          "binding" => binding,
          "binding_sha256" => binding.is_a?(Hash) ? VerificationPortfolio.canonical_sha256(binding) : nil,
          "properties" => reports,
          "executions" => executions,
          "counts" => counts,
          "evidence_problems" => all_problems.uniq,
          "status" => status,
          "limitations" => [
            "Executed oracle commands are evidence about the recorded commit and inputs, not a proof of equal semantics.",
            "A missing, skipped, unknown, or unexecuted oracle is incomplete and never agreement.",
            "The independent expectation is loaded from a digest-bound approved spec file; inline self-reported expectations are not accepted here."
          ]
        }
      end

      private

      def validate_binding(binding)
        return ["adapter plan needs a common input/state/action/seed binding"] unless binding.is_a?(Hash)

        problems = []
        problems << "binding.seed is required" unless binding.key?("seed")
        %w[input_sha256 state_sha256 actions_sha256].each do |key|
          problems << "binding.#{key} must be a sha256" unless binding[key].to_s.match?(HASH_PATTERN)
        end
        problems
      end

      def run_property(property, binding, commit, timeout_seconds)
        raise InvalidOracleReport, "adapter property must be an object" unless property.is_a?(Hash)
        id = property.fetch("id")
        oracles = property.fetch("oracles")
        raise InvalidOracleReport, "property #{id} needs at least two oracles" unless oracles.is_a?(Hash) && oracles.length >= 2

        expectation, spec_evidence, spec_provenance = resolve_expectation(property)
        provenance_problems = provenance_blockers(id, spec_provenance, oracles)
        property_commit_problems = []
        property_commit_problems << "property #{id} has no commit binding" if commit.to_s.empty?

        executed = oracles.to_h do |name, config|
          [name, execute_oracle(name, config, commit, timeout_seconds)]
        end
        provenance_problems.concat(duplicate_execution_blockers(id, executed))

        # The report engine only sees the observation. Any user-supplied
        # status/value is retained for audit but cannot create agreement.
        prepared = oracles.to_h do |name, config|
          entry = config.merge("observation" => executed.dig(name, "observation"),
                              "execution" => executed.dig(name, "execution"),
                              "target_sha256" => executed.dig(name, "execution", "target_sha256"))
          [name, entry]
        end
        document = property.merge(
          "expectation" => expectation,
          "resolved_expectation" => expectation,
          "expectation_source" => spec_evidence.fetch("source"),
          "expectation_evidence" => spec_evidence,
          "targets" => property.fetch("targets", oracles.transform_values { |config| config["kind"] }),
          "oracles" => prepared,
          "provenance_problems" => provenance_problems + property_commit_problems,
          "_expected_commit" => commit
        )
        report = VerificationPortfolio.evaluate_oracle_property(
          document, root: root, require_execution: true, live_results: LiveOracleRun.new(executed)
        )
        report["executions"] = executed.transform_values { |data| data.fetch("execution") }
        report["observations"] = executed.transform_values { |data| data.fetch("observation") }
        report["evidence_problems"] = (report.fetch("evidence_problems") + property_commit_problems).uniq
        report["status"] = "error" if report.fetch("evidence_problems").any? && report.fetch("status") == "agree"
        report
      end

      def resolve_expectation(property)
        spec = property["spec"]
        unless spec.is_a?(Hash) && spec["path"].is_a?(String) && spec["sha256"].to_s.match?(HASH_PATTERN)
          raise InvalidOracleReport, "property #{property['id']} needs a digest-bound independent expectation spec"
        end
        absolute = File.expand_path(spec.fetch("path"), root)
        raise InvalidOracleReport, "expectation spec is outside the repository" unless absolute.start_with?("#{root}/")
        raise InvalidOracleReport, "expectation spec is missing: #{spec['path']}" unless File.file?(absolute)
        actual = Digest::SHA256.file(absolute).hexdigest
        raise InvalidOracleReport, "expectation spec digest does not match the plan" unless actual == spec["sha256"]

        document = JSON.parse(File.read(absolute, encoding: "utf-8"))
        raise InvalidOracleReport, "expectation spec has an unexpected kind" unless document["kind"] == "rails_formal_independent_expectation"
        raise InvalidOracleReport, "expectation spec id does not match the property" unless document["id"] == property["id"]
        approval = document["approval"]
        unless approval.is_a?(Hash) && approval["status"] == "accepted" &&
               approval["reviewer"].is_a?(String) && !approval["reviewer"].strip.empty? &&
               approval["reason"].is_a?(String) && !approval["reason"].strip.empty?
          raise InvalidOracleReport, "expectation spec is not approved"
        end
        expectation = document.fetch("expectation")
        subject = VerificationPortfolio.canonical_sha256(expectation)
        unless approval["subject_sha256"] == subject
          raise InvalidOracleReport, "expectation spec changed without a matching approval subject digest"
        end
        source = document["source"]
        unless source.is_a?(Hash) && source["id"].is_a?(String) && source["kind"] == "independent_spec"
          raise InvalidOracleReport, "expectation spec has no independent source provenance"
        end
        provenance = document.fetch("provenance", {})
        unless provenance.is_a?(Hash) && (provenance.key?("files") || provenance.key?("derived_from"))
          raise InvalidOracleReport, "expectation spec has no provenance files or derivation"
        end
        [
          expectation,
          {
            "spec_path" => spec["path"], "spec_sha256" => actual,
            "approval" => approval, "subject_sha256" => subject,
            "source" => source["id"], "source_kind" => source["kind"],
            "provenance" => provenance
          },
          provenance
        ]
      end

      def provenance_blockers(id, spec_provenance, oracles)
        problems = []
        source_files = Array(spec_provenance["files"]).map(&:to_s)
        source_names = Array(spec_provenance["derived_from"]).map(&:to_s)
        oracles.each do |name, config|
          provenance = config["provenance"].is_a?(Hash) ? config["provenance"] : {}
          oracle_files = Array(provenance["files"]).map(&:to_s) + [config["target"]].compact.map(&:to_s)
          overlap = source_files & oracle_files
          unless overlap.empty?
            problems << "property #{id} expectation provenance overlaps oracle #{name}: #{overlap.join(', ')}"
          end
          if source_names.include?(name)
            problems << "property #{id} expectation is derived from compared oracle #{name}"
          end
        end

        graph = oracles.to_h do |name, config|
          provenance = config["provenance"].is_a?(Hash) ? config["provenance"] : {}
          dependencies = Array(config["depends_on"]).map(&:to_s) +
                         Array(provenance["derived_from"]).map(&:to_s)
          [name, dependencies.select { |dependency| oracles.key?(dependency) }]
        end
        visiting = {}
        visited = {}
        cycle = lambda do |node, stack|
          return true if visiting[node]

          return false if visited[node]

          visiting[node] = true
          found = graph.fetch(node, []).any? { |dependency| cycle.call(dependency, stack + [node]) }
          visiting.delete(node)
          visited[node] = true
          found
        end
        graph.each_key do |name|
          problems << "property #{id} oracle dependency graph contains a cycle through #{name}" if cycle.call(name, [])
        end
        problems
      end

      def duplicate_execution_blockers(id, executed)
        problems = []
        commands = executed.values.filter_map { |data| data.dig("execution", "command") }
        commands.tally.each do |command, count|
          problems << "property #{id} reuses one command for #{count} oracle names: #{command.join(' ')}" if count > 1
        end
        digests = executed.filter_map do |name, data|
          digest = data.dig("execution", "output_sha256")
          next unless digest

          [digest, name, data.dig("execution", "adapter")]
        end
        digests.group_by { |digest, _name, adapter| [digest, adapter] }.each_value do |entries|
          next if entries.length < 2

          names = entries.map { |entry| entry[1] }
          problems << "property #{id} reuses the same execution result under different oracle names: #{names.join(', ')}"
        end
        problems
      end

      def execute_oracle(name, config, commit, timeout_seconds)
        raise InvalidOracleReport, "oracle #{name} must be an object" unless config.is_a?(Hash)

        command = config["command"]
        unless command.is_a?(Array) && !command.empty? && command.all? { |item| item.is_a?(String) }
          return { "observation" => { "status" => "not_run", "reason" => "oracle command is missing" }, "execution" => nil }
        end
        adapter = config["adapter"].to_s
        raise InvalidOracleReport, "oracle #{name} has unknown adapter #{adapter.inspect}" unless ORACLE_ADAPTERS.include?(adapter)
        unless config["target"].is_a?(String) && !config["target"].strip.empty?
          raise InvalidOracleReport, "oracle #{name} needs a target code or artifact path"
        end

        begin
          capture = VerificationPortfolio.capture_external_command(command, root: root, timeout_seconds: timeout_seconds)
        rescue SystemCallError => error
          return {
            "observation" => { "status" => "error", "reason" => "oracle process could not start: #{error.message}" },
            "execution" => {
              "adapter" => adapter, "command" => command, "cwd" => root, "exit_status" => nil,
              "timed_out" => false, "spawn_error" => true, "duration_seconds" => nil,
              "stdout_sha256" => Digest::SHA256.hexdigest(""), "stderr_sha256" => Digest::SHA256.hexdigest(""),
              "output_sha256" => Digest::SHA256.hexdigest(""), "artifact" => nil,
              "target" => config["target"], "target_sha256" => nil, "commit" => commit,
              "tool_version" => config["tool_version"] || "unknown"
            }
          }
        end
        directory = File.join(root, ".rails-formal/oracle-adapter")
        FileUtils.mkdir_p(directory)
        label = "#{name}-#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}-#{Digest::SHA256.hexdigest(capture.fetch('output'))[0, 10]}"
        log = File.join(directory, "#{label}.log")
        File.binwrite(log, capture.fetch("output"))
        artifact = { "path" => log.sub("#{root}/", "").tr("\\", "/"),
                     "sha256" => Digest::SHA256.file(log).hexdigest }
        target_sha = nil
        if config["target"].is_a?(String) && !config["target"].empty?
          target_path = File.expand_path(config["target"], root)
          target_sha = Digest::SHA256.file(target_path).hexdigest if File.file?(target_path)
        end
        execution = {
          "adapter" => adapter, "command" => command, "cwd" => root,
          "exit_status" => capture.fetch("status")&.exitstatus,
          "signal" => capture.fetch("status")&.termsig,
          "timed_out" => capture.fetch("timed_out"),
          "spawn_error" => capture.fetch("status").nil? && !capture.fetch("timed_out"),
          "duration_seconds" => capture.fetch("duration_seconds"),
          "stdout_sha256" => Digest::SHA256.hexdigest(capture.fetch("stdout")),
          "stderr_sha256" => Digest::SHA256.hexdigest(capture.fetch("stderr")),
          "output_sha256" => Digest::SHA256.hexdigest(capture.fetch("output")),
          "artifact" => artifact, "target" => config["target"], "target_sha256" => target_sha,
          "commit" => commit, "tool_version" => config["tool_version"] || oracle_tool_version(adapter, command),
          "environment" => {
            "runner" => "local_process", "platform" => RUBY_PLATFORM, "ruby" => RUBY_VERSION
          }
        }
        observation = parse_observation(adapter, capture, config)
        { "observation" => observation, "execution" => execution }
      end

      def oracle_tool_version(adapter, command)
        case adapter
        when "json", "converter", "pbt_json", "minitest", "rspec"
          "ruby #{RUBY_VERSION}"
        when "quint"
          "quint #{quint_version(command.first)}"
        when "lean"
          lean_version(command.first)
        else
          "unknown"
        end
      end

      def quint_version(executable)
        output, status = Open3.capture2e(executable, "--version")
        status.success? ? output.strip.lines.first.to_s.strip : "unknown"
      rescue SystemCallError
        "unknown"
      end

      def lean_version(executable)
        output, status = Open3.capture2e(executable, "--version")
        status.success? ? output.strip.lines.first.to_s.strip : "unknown"
      rescue SystemCallError
        "unknown"
      end

      def parse_observation(adapter, capture, config)
        text = capture.fetch("output")
        if capture.fetch("timed_out")
          return { "status" => "timeout", "reason" => "oracle timed out" }
        end
        if capture.fetch("status").nil?
          return { "status" => "error", "reason" => "oracle process did not start" }
        end

        case adapter
        when "json", "converter"
          parse_json_observation(text, capture, config)
        when "pbt_json"
          parse_pbt_observation(text, capture)
        when "minitest"
          parse_minitest_observation(text, capture)
        when "rspec"
          parse_rspec_observation(text, capture)
        when "quint"
          parse_quint_observation(text, capture)
        when "lean"
          parse_lean_observation(text, capture)
        else
          { "status" => "unknown", "reason" => "no parser for #{adapter}" }
        end
      end

      def parse_json_observation(text, capture, config)
        document = extract_json(text)
        return { "status" => "unknown", "reason" => "oracle did not print a JSON object" } unless document.is_a?(Hash)

        status = document["status"].to_s
        status = "ok" if %w[ok passed].include?(status)
        status = "ok" if %w[failed violation].include?(status)
        status = "exception" if %w[exception runtime_error error].include?(status)
        status = "proof_failure" if status == "proof_failure"
        status = "skipped" if %w[skipped skip].include?(status)
        status = "not_run" if %w[missing not_run unsupported].include?(status)
        status = "unknown" unless %w[ok exception proof_failure skipped not_run unknown].include?(status)
        value = document.key?("value") ? document["value"] : document["result"]
        value = document["proposition"] if value.nil? && document.key?("proposition")
        value = false if value.nil? && %w[failed violation].include?(document["status"].to_s)
        target_digest = document["target_sha256"]
        if config["target"] && target_digest &&
           target_digest != Digest::SHA256.file(File.expand_path(config["target"], root)).hexdigest
          return { "status" => "error", "reason" => "oracle output target digest does not match the executed target" }
        end
        {
          "status" => status,
          "value" => value,
          "type" => document["type"] || value.class.name,
          "effects" => document["effects"] || document["ordered_effect"],
          "error_class" => document["error_class"] || (document["error"].is_a?(Hash) ? document["error"]["class"] : nil),
          "witness" => document["witness"] || document["checked"],
          "target_sha256" => target_digest,
          "observed_exit_status" => capture.fetch("status")&.exitstatus
        }
      end

      def parse_pbt_observation(text, capture)
        document = extract_json(text)
        return { "status" => "unknown", "reason" => "property-test JSON report is missing" } unless document.is_a?(Hash)

        case document["status"]
        when "passed"
          { "status" => "ok", "value" => true, "type" => "TrueClass",
            "witness" => { "tested" => document["tested"], "accepted" => document["accepted"] },
            "observed_exit_status" => capture.fetch("status")&.exitstatus }
        when "failed"
          { "status" => "ok", "value" => false, "type" => "FalseClass",
            "witness" => { "tested" => document["tested"], "failures" => Array(document["failures"]).length },
            "observed_exit_status" => capture.fetch("status")&.exitstatus }
        when "incomplete", "unsupported"
          { "status" => "unknown", "reason" => "property test was incomplete: #{document['diagnosis']}" }
        else
          { "status" => "unknown", "reason" => "property-test report does not establish a pass or failure" }
        end
      end

      def parse_minitest_observation(text, capture)
        summary = text.match(/(\d+) runs?, (\d+) assertions?, (\d+) failures?, (\d+) errors?, (\d+) skips?/)
        return { "status" => "unknown", "reason" => "minitest result summary is missing" } unless summary

        runs, _assertions, failures, errors, skips = summary.captures.map(&:to_i)
        if runs.zero?
          { "status" => "unknown", "reason" => "no tests executed" }
        elsif skips >= runs
          { "status" => "skipped", "reason" => "all tests skipped" }
        elsif failures.positive? || errors.positive?
          { "status" => "ok", "value" => false, "type" => "FalseClass",
            "witness" => { "runs" => runs, "failures" => failures, "errors" => errors } }
        elsif capture.fetch("status")&.exitstatus.to_i.zero?
          { "status" => "ok", "value" => true, "type" => "TrueClass",
            "witness" => { "runs" => runs, "assertions" => _assertions } }
        else
          { "status" => "unknown", "reason" => "minitest exited nonzero without a structured failure" }
        end
      end

      def parse_rspec_observation(text, capture)
        summary = text.match(/(\d+) examples?, (\d+) failures?(?:, (\d+) pending)?/)
        return { "status" => "unknown", "reason" => "rspec result summary is missing" } unless summary

        examples = summary[1].to_i
        failures = summary[2].to_i
        pending = summary[3].to_i
        if examples.zero?
          { "status" => "unknown", "reason" => "no examples executed" }
        elsif pending >= examples
          { "status" => "skipped", "reason" => "all examples pending" }
        elsif failures.positive?
          { "status" => "ok", "value" => false, "type" => "FalseClass",
            "witness" => { "examples" => examples, "failures" => failures } }
        elsif capture.fetch("status")&.exitstatus.to_i.zero?
          { "status" => "ok", "value" => true, "type" => "TrueClass",
            "witness" => { "examples" => examples } }
        else
          { "status" => "unknown", "reason" => "rspec exited nonzero without a reported failure" }
        end
      end

      def parse_quint_observation(text, capture)
        if capture.fetch("timed_out")
          return { "status" => "timeout", "reason" => "Quint timed out" }
        end
        if text.match?(/Invariant .* is violated|\[violation\] Found an issue/i)
          { "status" => "ok", "value" => false, "type" => "FalseClass",
            "proposition" => false, "witness" => { "trace" => text.lines.grep(/State \d+|violated/i).first(20) } }
        elsif text.match?(/\[ok\] No violation found|No violation found/i) && capture.fetch("status")&.exitstatus.to_i.zero?
          { "status" => "ok", "value" => true, "type" => "TrueClass", "proposition" => true,
            "witness" => { "model_check" => "no_violation" } }
        elsif text.match?(/SyntaxError|parse error|NameError|unknown module|cannot load such file/i)
          { "status" => "error", "reason" => "Quint input or configuration error" }
        else
          { "status" => "unknown", "reason" => "Quint output does not establish a pass or violation" }
        end
      end

      def parse_lean_observation(text, capture)
        if text.match?(/declaration uses 'sorry'|declaration uses "sorry"/i)
          return { "status" => "proof_failure", "reason" => "Lean proof contains sorry" }
        end
        if text.match?(/unsolved goals|failed to prove|tactic .* failed|error:.*(?:omega|linarith|simp|norm_num|counterexample)/i)
          return { "status" => "proof_failure", "reason" => "Lean proof obligation failed" }
        end
        if capture.fetch("status")&.exitstatus.to_i.zero? && !text.match?(/error:/)
          { "status" => "ok", "value" => true, "type" => "TrueClass", "proposition" => true,
            "witness" => { "lean_exit_status" => 0 } }
        elsif text.match?(/error:/)
          { "status" => "error", "reason" => "Lean elaboration error" }
        else
          { "status" => "unknown", "reason" => "Lean output does not establish a proof or a proof failure" }
        end
      end

      def extract_json(text)
        index = text.index("{")
        return nil unless index

        JSON.parse(text[index..].to_s)
      rescue JSON::ParserError
        nil
      end
    end

    # ---------------------------------------------------------------------
    # #37 Exploration / coverage / counterexample classification
    # ---------------------------------------------------------------------
    def artifact_valid?(artifact, root)
      return false unless artifact.is_a?(Hash)

      path = artifact["path"]
      digest = artifact["sha256"].to_s
      return false unless path.is_a?(String) && digest.match?(/\A[0-9a-f]{64}\z/)

      absolute = File.expand_path(path, root)
      absolute.start_with?("#{File.expand_path(root)}/") &&
        File.file?(absolute) &&
        Digest::SHA256.file(absolute).hexdigest == digest
    end

    def quint_executable
      relative = Gem.win_platform? ? "quint.cmd" : "quint"
      candidates = [
        ENV["QUINT_BIN"], ENV["QUINT_CLI"],
        File.expand_path("../../tools/quint/node_modules/.bin/#{relative}", __dir__)
      ]
      candidates.find { |path| path && !path.empty? && File.file?(path) }
    end

    def with_quint_server_endpoint(argv)
      return [argv, nil] unless argv.include?("verify")

      existing = argv.find { |argument| argument.start_with?("--server-endpoint=") }
      return [argv, existing.split(":", 2).last.to_i] if existing

      port = TCPServer.open("127.0.0.1", 0) { |server| server.addr[1] }
      [argv + ["--server-endpoint=localhost:#{port}"], port]
    end
    private_class_method :with_quint_server_endpoint

    def wait_for_quint_server_shutdown(port, timeout_seconds: 10)
      return true unless port && port.positive?

      deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + timeout_seconds
      free_since = nil
      loop do
        ipv4_free = quint_port_free?("127.0.0.1", port)
        ipv6_free = quint_port_free?("::1", port)
        if ipv4_free && ipv6_free
          free_since ||= Process.clock_gettime(Process::CLOCK_MONOTONIC)
          return true if Process.clock_gettime(Process::CLOCK_MONOTONIC) - free_since >= 0.5
        else
          free_since = nil
        end
        return false if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline

        sleep 0.05
      end
    end
    private_class_method :wait_for_quint_server_shutdown

    def quint_port_free?(address, port)
      server = TCPServer.new(address, port)
      server.close
      true
    rescue Errno::EADDRINUSE, Errno::EACCES
      false
    rescue Errno::EAFNOSUPPORT, Errno::EADDRNOTAVAIL, SocketError
      true
    end
    private_class_method :quint_port_free?

    def normalize_quint_expression(expression)
      expression.to_s.gsub(/\s+/, " ").strip
    end

    # #66 Resolve the property to its definition in the Quint model and bind
    # both the model file and the property expression to SHA-256 digests. A
    # report may not invent a model or property hash: both are recomputed from
    # the checked-in source before a strong claim is accepted.
    def quint_model_property(root, model_path, property)
      absolute = File.expand_path(model_path, root)
      raise InvalidExplorationReport, "model is outside the repository" unless absolute.start_with?("#{File.expand_path(root)}/")
      raise InvalidExplorationReport, "model does not exist: #{model_path}" unless File.file?(absolute)

      source = File.binread(absolute)
      definitions = {}
      source.each_line do |line|
        match = line.match(/^\s*invariant\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+?)\s*$/)
        definitions[match[1]] = match[2] if match
      end
      name = property["name"] || property["id"]
      expression = property["expression"]
      if name && definitions.key?(name)
        expression = definitions.fetch(name) if expression.nil? || expression == name
      elsif expression && definitions.key?(expression)
        name = expression
        expression = definitions.fetch(name)
      end
      name ||= definitions.key(expression)
      raise InvalidExplorationReport, "property is not defined in the model" unless name && definitions.key?(name)

      expected = normalize_quint_expression(definitions.fetch(name))
      raise InvalidExplorationReport, "property expression does not match the model" unless normalize_quint_expression(expression) == expected

      {
        "name" => name,
        "expression" => expected,
        "sha256" => Digest::SHA256.hexdigest(expected),
        "model_sha256" => Digest::SHA256.file(absolute).hexdigest,
        "path" => absolute.sub("#{File.expand_path(root)}/", "").tr("\\", "/")
      }
    end

    def capture_external_command(argv, root:, timeout_seconds: 120)
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      stdout = ""
      stderr = ""
      status = nil
      timed_out = false
      begin
        Timeout.timeout(timeout_seconds) do
          stdout, stderr, status = Open3.capture3(*argv, chdir: root)
        end
      rescue Timeout::Error
        timed_out = true
      end
      stdout = stdout.to_s.dup.force_encoding(Encoding::UTF_8).scrub
      stderr = stderr.to_s.dup.force_encoding(Encoding::UTF_8).scrub
      {
        "stdout" => stdout, "stderr" => stderr, "output" => "#{stdout}#{stderr}", "status" => status,
        "timed_out" => timed_out,
        "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started).round(3)
      }
    end

    def parse_quint_tlc_output(exit_status, output, timed_out: false)
      text = output.to_s
      stats = text.match(/(\d+) states generated, (\d+) distinct states found, (\d+) states left on queue/)
      initial = text.match(/Finished computing initial states: (\d+) distinct state/)
      depth = text.match(/depth of the complete state graph search is (\d+)/)
      outdegree = text.match(/maximum (?:is )?(\d+)/)
      generated = stats && stats[1].to_i
      distinct = stats && stats[2].to_i
      left = stats && stats[3].to_i
      initial_states = initial && initial[1].to_i
      transitions = generated && initial_states ? [generated - initial_states, 0].max : nil
      branches = outdegree && outdegree[1].to_i
      action_sequences = transitions
      coverage = {
        "states" => distinct, "initial_states" => initial_states, "states_generated" => generated,
        "states_left_on_queue" => left, "depth" => depth && depth[1].to_i, "source" => "tool",
        "transitions" => transitions, "branches" => branches, "action_sequences" => action_sequences,
        "definitions" => {
          "states" => "distinct reachable states reported by TLC",
          "transitions" => "states generated minus initial states",
          "branches" => "maximum state-graph outdegree reported by TLC",
          "action_sequences" => "explored transition prefixes (states generated minus initial states)"
        }
      }
      result = if timed_out
        "timeout"
      elsif text.match?(/Invariant .* is violated|The behavior up to this point is:/i)
        "violation"
      elsif exit_status.eql?(0) && text.match?(/No error has been found/i) &&
            stats && left.zero? && distinct.to_i.positive? && initial_states.to_i.positive?
        "safe"
      elsif text.match?(/Error:|error:/)
        "unknown"
      else
        "unknown"
      end
      termination = case result
      when "safe" then "exhausted"
      when "violation" then "invariant_violation"
      when "timeout" then "timeout"
      when "error" then "tool_error"
      else "unknown"
      end
      coverage["completed"] = result == "safe"
      coverage["termination"] = termination
      {
        "result" => result,
        "coverage" => coverage,
        "termination" => termination,
        "exhausted" => result == "safe",
        "exit_status" => exit_status,
        "timed_out" => timed_out
      }
    end

    # #66 Real exhaustive Quint exploration through TLC. The result carries the
    # exact command, tool version, model/property digests, measured state
    # coverage, exit status, and the raw log. A mutation of the model that
    # reaches a violation is reported as `violation`, never `safe`.
    def quint_exploration(model:, property:, root: Dir.pwd, quint_executable: nil,
                         artifacts_dir: nil, timeout_seconds: 180)
      executable = quint_executable || self.quint_executable
      raise InvalidExplorationReport, "Quint CLI is not available" unless executable

      root = File.expand_path(root)
      model_path = model.fetch("path")
      info = quint_model_property(root, model_path, property)
      relative = info.fetch("path")
      argv = [executable, "verify", relative, "--backend=tlc", "--invariant=#{info.fetch('name')}", "--verbosity=3"]
      argv, server_port = with_quint_server_endpoint(argv)
      version_argv = [executable, "--version"]
      version_capture = capture_external_command(version_argv, root: root, timeout_seconds: 30)
      tool_version = version_capture.fetch("stdout").strip.lines.first.to_s.strip
      capture = capture_external_command(argv, root: root, timeout_seconds: timeout_seconds)
      server_shutdown = wait_for_quint_server_shutdown(server_port)
      parsed = parse_quint_tlc_output(capture.fetch("status")&.exitstatus, capture.fetch("output"),
                                     timed_out: capture.fetch("timed_out"))
      parsed = parsed.merge("result" => "unknown", "exhausted" => false, "termination" => "unknown",
                            "coverage" => parsed.fetch("coverage").merge("completed" => false, "termination" => "unknown")) unless server_shutdown
      directory = File.expand_path(artifacts_dir || ".rails-formal/quint-exploration", root)
      FileUtils.mkdir_p(directory)
      log = File.join(directory, "quint_tlc_#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}_#{Digest::SHA256.hexdigest(capture.fetch('output'))[0, 12]}.log")
      File.binwrite(log, capture.fetch("output"))
      artifact = {
        "path" => log.sub("#{root}/", "").tr("\\", "/"),
        "sha256" => Digest::SHA256.file(log).hexdigest
      }
      execution = {
        "adapter" => "quint_tlc", "command" => argv, "version_command" => version_argv,
        "cwd" => root, "exit_status" => capture.fetch("status")&.exitstatus,
        "signal" => capture.fetch("status")&.termsig, "timed_out" => capture.fetch("timed_out"),
        "duration_seconds" => capture.fetch("duration_seconds"),
        "stdout_sha256" => Digest::SHA256.hexdigest(capture.fetch("stdout")),
        "stderr_sha256" => Digest::SHA256.hexdigest(capture.fetch("stderr")),
        "output_sha256" => Digest::SHA256.hexdigest(capture.fetch("output")),
        "artifact" => artifact, "tool_version" => tool_version,
        "server_endpoint" => server_port, "server_shutdown" => server_shutdown,
        "model_sha256" => info.fetch("model_sha256"), "property_sha256" => info.fetch("sha256"),
        "result" => parsed.fetch("result"), "coverage" => parsed.fetch("coverage"),
        "termination" => parsed.fetch("termination"), "commit" => VerificationPortfolio.repository_commit(root)
      }
      {
        "schema_version" => 3, "kind" => "rails_formal_exploration_adapter_result",
        "method" => "exhaustive", "result" => parsed.fetch("result"),
        "execution_status" => capture.fetch("timed_out") ? "timeout" : "completed",
        "exhausted" => parsed.fetch("exhausted"),
        "bounds" => { "states" => parsed.dig("coverage", "states"), "depth" => parsed.dig("coverage", "depth") },
        "search" => {
          "strategy" => "exhaustive", "tool" => "quint", "backend" => "tlc",
          "bounds" => { "states" => parsed.dig("coverage", "states"), "depth" => parsed.dig("coverage", "depth") },
          "termination" => parsed.fetch("termination"), "command" => argv
        },
        "coverage" => parsed.fetch("coverage"), "scope" => "quint_model",
        "commit" => execution.fetch("commit"),
        "unmodeled" => ["Rails/ActiveRecord refinement", "database transaction semantics", "Ruby runtime"],
        "denominators" => {
          "states" => "distinct reachable states in the finite Quint model",
          "transitions" => "generated successor states",
          "branches" => "maximum outdegree in the reachable state graph",
          "action_sequences" => "explored transition prefixes"
        },
        "model_sha256" => info.fetch("model_sha256"), "property_sha256" => info.fetch("sha256"),
        "model" => { "path" => relative, "sha256" => info.fetch("model_sha256") },
        "property" => { "name" => info.fetch("name"), "expression" => info.fetch("expression"),
                        "sha256" => info.fetch("sha256"), "path" => relative },
        "tool" => "quint", "tool_version" => tool_version, "artifact" => artifact,
        "execution" => execution, "trace" => parsed.fetch("result") == "violation" ? capture.fetch("output") : nil,
        "limitations" => [
          "TLC explores the finite Quint model; it does not prove Rails/ActiveRecord refinement.",
          "Transition and branch coverage are derived from TLC state-graph statistics and the tool's reported outdegree."
        ]
      }
    end

    # #37 R1/R5. Real bounded quantification over a Quint model with Apalache's
    # `--max-steps` bound. A safe result is explicitly bounded: it never claims
    # all states of the unbounded transition system.
    def quint_bounded_exploration(model:, property:, depth:, root: Dir.pwd, quint_executable: nil,
                                  artifacts_dir: nil, timeout_seconds: 240)
      executable = quint_executable || self.quint_executable
      raise InvalidExplorationReport, "Quint CLI is not available" unless executable
      raise InvalidExplorationReport, "bounded exploration requires a positive depth" unless depth.is_a?(Integer) && depth.positive?

      root = File.expand_path(root)
      info = quint_model_property(root, model.fetch("path"), property)
      base_argv = [executable, "verify", info.fetch("path"), "--backend=apalache",
                   "--invariant=#{info.fetch('name')}", "--max-steps=#{depth}", "--verbosity=3"]
      capture = nil
      parsed = nil
      argv = nil
      server_port = nil
      server_shutdown = nil
      attempts = []
      directory = File.expand_path(artifacts_dir || ".rails-formal/quint-exploration", root)
      FileUtils.mkdir_p(directory)
      2.times do |attempt|
        argv, server_port = with_quint_server_endpoint(base_argv)
        capture = capture_external_command(argv, root: root, timeout_seconds: timeout_seconds)
        server_shutdown = wait_for_quint_server_shutdown(server_port)
        parsed = parse_bounded_output(capture.fetch("status")&.exitstatus, capture.fetch("output"),
                                      timed_out: capture.fetch("timed_out"), depth: depth)
        attempt_log = File.join(directory, "quint_bounded_attempt#{attempt + 1}_#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}_#{Digest::SHA256.hexdigest(capture.fetch('output'))[0, 12]}.log")
        File.binwrite(attempt_log, capture.fetch("output"))
        attempts << {
          "command" => argv, "exit_status" => capture.fetch("status")&.exitstatus,
          "signal" => capture.fetch("status")&.termsig, "timed_out" => capture.fetch("timed_out"),
          "duration_seconds" => capture.fetch("duration_seconds"), "server_shutdown" => server_shutdown,
          "result" => parsed.fetch("result"), "output_sha256" => Digest::SHA256.hexdigest(capture.fetch("output")),
          "artifact" => { "path" => attempt_log.sub("#{root}/", "").tr("\\", "/"),
                          "sha256" => Digest::SHA256.file(attempt_log).hexdigest }
        }
        startup_failure = capture.fetch("status") && !capture.fetch("status").success? &&
          capture.fetch("output").match?(/Address already in use|EADDRINUSE|Failed to bind|Failed to launch Apalache server|Timed out waiting for Apalache server/i)
        break unless attempt.zero? && startup_failure

        sleep 0.1
      end
      log = File.join(directory, "quint_bounded_#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}_#{Digest::SHA256.hexdigest(capture.fetch('output'))[0, 12]}.log")
      File.binwrite(log, capture.fetch("output"))
      parsed = parsed.merge("result" => "unknown", "termination" => "unknown",
                            "coverage" => parsed.fetch("coverage").merge("completed" => false, "termination" => "unknown")) unless server_shutdown
      artifact = { "path" => log.sub("#{root}/", "").tr("\\", "/"),
                   "sha256" => Digest::SHA256.file(log).hexdigest }
      commit = VerificationPortfolio.repository_commit(root)
      execution = {
        "adapter" => "quint_apalache_bounded", "command" => argv, "cwd" => root,
        "exit_status" => capture.fetch("status")&.exitstatus, "signal" => capture.fetch("status")&.termsig,
        "timed_out" => capture.fetch("timed_out"), "duration_seconds" => capture.fetch("duration_seconds"),
        "server_endpoint" => server_port, "server_shutdown" => server_shutdown, "attempts" => attempts,
        "stdout_sha256" => Digest::SHA256.hexdigest(capture.fetch("stdout")),
        "stderr_sha256" => Digest::SHA256.hexdigest(capture.fetch("stderr")),
        "output_sha256" => Digest::SHA256.hexdigest(capture.fetch("output")),
        "artifact" => artifact, "tool_version" => quint_version_of(executable),
        "model_sha256" => info.fetch("model_sha256"), "property_sha256" => info.fetch("sha256"),
        "result" => parsed.fetch("result"), "coverage" => parsed.fetch("coverage"),
        "termination" => parsed.fetch("termination"), "commit" => commit, "depth" => depth
      }
      {
        "schema_version" => 3, "kind" => "rails_formal_exploration_adapter_result",
        "method" => "bounded", "result" => parsed.fetch("result"),
        "execution_status" => if capture.fetch("timed_out") then "timeout" elsif server_shutdown then "completed" else "incomplete" end,
        "exhausted" => false,
        "termination" => parsed.fetch("termination"),
        "bounds" => { "depth" => depth, "states" => parsed.dig("coverage", "states") },
        "search" => {
          "strategy" => "bounded", "tool" => "quint", "backend" => "apalache",
          "bounds" => { "depth" => depth }, "termination" => parsed.fetch("termination"),
          "command" => argv
        },
        "coverage" => parsed.fetch("coverage"), "scope" => "quint_model",
        "commit" => commit,
        "unmodeled" => ["Rails/ActiveRecord refinement", "database transaction semantics", "Ruby runtime",
                        "paths longer than the recorded depth bound"],
        "denominators" => {
          "states" => "distinct symbolic states in the bounded exploration",
          "transitions" => "bounded steps checked",
          "branches" => "maximum enabled transitions at a bounded step",
          "action_sequences" => "symbolic bounded exploration paths"
        },
        "model_sha256" => info.fetch("model_sha256"), "property_sha256" => info.fetch("sha256"),
        "model" => { "path" => info.fetch("path"), "sha256" => info.fetch("model_sha256") },
        "property" => { "name" => info.fetch("name"), "expression" => info.fetch("expression"),
                        "sha256" => info.fetch("sha256"), "path" => info.fetch("path") },
        "tool" => "quint", "tool_version" => execution.fetch("tool_version"), "artifact" => artifact,
        "execution" => execution,
        "trace" => parsed.fetch("result") == "violation" ? capture.fetch("output") : nil,
        "limitations" => [
          "Apalache bounded checking is not an exhaustive proof of the unbounded model.",
          "A safe bounded result only covers executions of at most #{depth} steps."
        ]
      }
    end

    def parse_bounded_output(exit_status, output, timed_out:, depth:)
      text = output.to_s
      result = if timed_out
        "timeout"
      elsif text.match?(/Invariant .* is violated|\[violation\]|The outcome is:\s*Error|Found an issue/i)
        "violation"
      elsif exit_status.to_i.zero? && text.match?(/No violation found|The outcome is:\s*NoError|NoError/i)
        "safe"
      elsif text.match?(/error:/i)
        "unknown"
      else
        "unknown"
      end
      state_indexes = text.scan(/^State (\d+):/).flatten.map(&:to_i)
      step_indexes = text.scan(/^Step (\d+):/).flatten.map(&:to_i)
      branch_counts = text.scan(/picking a transition out of (\d+) transition/).flatten.map(&:to_i)
      states = state_indexes.empty? ? nil : state_indexes.max + 1
      transitions = step_indexes.empty? ? nil : step_indexes.max + 1
      branches = branch_counts.empty? ? nil : branch_counts.max
      coverage = {
        "states" => states, "initial_states" => result == "safe" ? 1 : nil,
        "transitions" => transitions, "branches" => branches,
        "action_sequences" => result == "safe" ? 1 : nil,
        "source" => "tool", "completed" => result == "safe",
        "depth_bound" => depth, "termination" => result == "safe" ? "depth_bound" : result,
        "definitions" => {
          "states" => "distinct symbolic states visited within the depth bound",
          "transitions" => "bounded steps checked",
          "branches" => "maximum enabled transitions reported at one step",
          "action_sequences" => "symbolic bounded exploration paths"
        }
      }
      {
        "result" => result, "coverage" => coverage,
        "termination" => coverage.fetch("termination"), "exhausted" => false,
        "exit_status" => exit_status, "timed_out" => timed_out
      }
    end

    def quint_version_of(executable)
      output, status = Open3.capture2e(executable, "--version")
      status.success? ? output.strip.lines.first.to_s.strip : "unknown"
    rescue SystemCallError
      "unknown"
    end

    # #37 R1/R5. Real Quint simulation with a fixed seed and explicit trace,
    # step, and sample bounds. Coverage comes from the ITF traces written by
    # the tool, not from the caller's JSON.
    def quint_simulation(model:, property:, root: Dir.pwd, quint_executable: nil,
                         artifacts_dir: nil, timeout_seconds: 180, seed: "0x1",
                         max_steps: 8, max_samples: 100, traces: 3)
      executable = quint_executable || self.quint_executable
      raise InvalidExplorationReport, "Quint CLI is not available" unless executable
      %w[max_steps max_samples traces].each do |name|
        value = binding.local_variable_get(name.to_sym)
        raise InvalidExplorationReport, "#{name} must be a positive integer" unless value.is_a?(Integer) && value.positive?
      end

      root = File.expand_path(root)
      info = quint_model_property(root, model.fetch("path"), property)
      directory = File.expand_path(artifacts_dir || ".rails-formal/quint-exploration", root)
      FileUtils.mkdir_p(directory)
      itf_directory = Dir.mktmpdir("quint-sim-")
      base = File.join(itf_directory, "simulation_#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}_#{Digest::SHA256.hexdigest(seed.to_s)[0, 8]}")
      argv = [executable, "run", info.fetch("path"), "--backend=typescript",
              "--seed=#{seed}", "--max-steps=#{max_steps}", "--max-samples=#{max_samples}",
              "--n-traces=#{traces}", "--invariant=#{info.fetch('name')}",
              "--out-itf=#{base}.itf.json", "--verbosity=2"]
      capture = VerificationPortfolio.capture_external_command(argv, root: root, timeout_seconds: timeout_seconds)
      itf_files = Dir.glob("#{base}*.itf.json").sort
      coverage, trace_states = parse_itf_coverage(itf_files)
      violation = capture.fetch("output").match?(/\[violation\]|Invariant .* violated|Found an issue/i) ||
                  capture.fetch("status")&.exitstatus.to_i != 0
      result = if capture.fetch("timed_out")
        "timeout"
      elsif violation
        "violation"
      elsif itf_files.any? && coverage.fetch("states").to_i.positive? &&
            capture.fetch("output").match?(/\[ok\] No violation found|No violation found/i)
        "safe"
      else
        "unknown"
      end
      log = File.join(directory, "quint_simulation_#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}.log")
      File.binwrite(log, capture.fetch("output"))
      artifact = { "path" => log.sub("#{root}/", "").tr("\\", "/"),
                   "sha256" => Digest::SHA256.file(log).hexdigest }
      commit = VerificationPortfolio.repository_commit(root)
      itf_artifacts = itf_files.map do |path|
        { "path" => path.sub("#{root}/", "").tr("\\", "/"),
          "sha256" => Digest::SHA256.file(path).hexdigest }
      end
      execution = {
        "adapter" => "quint_run", "command" => argv, "cwd" => root,
        "exit_status" => capture.fetch("status")&.exitstatus, "signal" => capture.fetch("status")&.termsig,
        "timed_out" => capture.fetch("timed_out"), "duration_seconds" => capture.fetch("duration_seconds"),
        "stdout_sha256" => Digest::SHA256.hexdigest(capture.fetch("stdout")),
        "stderr_sha256" => Digest::SHA256.hexdigest(capture.fetch("stderr")),
        "output_sha256" => Digest::SHA256.hexdigest(capture.fetch("output")),
        "artifact" => artifact, "itf_artifacts" => itf_artifacts,
        "tool_version" => quint_version_of(executable),
        "model_sha256" => info.fetch("model_sha256"), "property_sha256" => info.fetch("sha256"),
        "result" => result, "coverage" => coverage, "termination" => result == "safe" ? "sample_limit" : result,
        "commit" => commit, "seed" => seed
      }
      coverage["termination"] = execution.fetch("termination")
      {
        "schema_version" => 3, "kind" => "rails_formal_exploration_adapter_result",
        "method" => "simulation", "result" => result,
        "execution_status" => capture.fetch("timed_out") ? "timeout" : "completed",
        "exhausted" => false,
        "termination" => execution.fetch("termination"),
        "bounds" => { "depth" => max_steps, "samples" => max_samples, "traces" => traces },
        "search" => {
          "strategy" => "simulation", "tool" => "quint", "backend" => "typescript",
          "seed" => seed, "bounds" => { "depth" => max_steps, "samples" => max_samples, "traces" => traces },
          "termination" => execution.fetch("termination"), "command" => argv
        },
        "coverage" => coverage, "scope" => "quint_model",
        "commit" => commit,
        "unmodeled" => ["Rails/ActiveRecord refinement", "database transaction semantics", "Ruby runtime",
                        "executions not sampled by the seed and sample bound"],
        "denominators" => {
          "states" => "distinct states observed in ITF traces",
          "transitions" => "observed ITF state transitions",
          "branches" => "distinct observed state-change labels",
          "action_sequences" => "ITF traces generated by the tool"
        },
        "model_sha256" => info.fetch("model_sha256"), "property_sha256" => info.fetch("sha256"),
        "model" => { "path" => info.fetch("path"), "sha256" => info.fetch("model_sha256") },
        "property" => { "name" => info.fetch("name"), "expression" => info.fetch("expression"),
                        "sha256" => info.fetch("sha256"), "path" => info.fetch("path") },
        "tool" => "quint", "tool_version" => execution.fetch("tool_version"), "artifact" => artifact,
        "execution" => execution,
        "trace" => result == "violation" ? trace_states : nil,
        "limitations" => [
          "Simulation with a fixed seed is not exhaustive; safe means only the sampled executions passed.",
          "A bounded or simulated safe result is never promoted to proof_of_all_states."
        ]
      }
    end

    def parse_itf_coverage(paths)
      states = {}
      transitions = 0
      labels = {}
      traces = 0
      first_trace = []
      Array(paths).each do |path|
        document = JSON.parse(File.read(path, encoding: "utf-8"))
        entries = Array(document["states"])
        next if entries.empty?

        traces += 1
        first_trace = entries if first_trace.empty?
        signatures = entries.filter_map do |entry|
          next unless entry.is_a?(Hash)

          variables = entry.reject { |key, _value| key.to_s.start_with?("#") }
          [JSON.generate(canonical_value(variables)), variables]
        end
        signatures.each { |signature, _variables| states[signature] = true }
        signatures.each_cons(2) do |left, right|
          transitions += 1
          left_vars = left[1]
          right_vars = right[1]
          changed = (left_vars.keys | right_vars.keys).select { |key| left_vars[key] != right_vars[key] }.sort
          labels[changed.join(",")] = true
        end
      end
      coverage = {
        "states" => states.length, "initial_states" => traces.positive? ? 1 : nil,
        "transitions" => transitions, "branches" => labels.length,
        "action_sequences" => traces, "source" => "tool", "completed" => traces.positive?,
        "definitions" => {
          "states" => "distinct state tuples observed in ITF traces",
          "transitions" => "consecutive ITF state transitions",
          "branches" => "distinct changed-variable labels across observed transitions",
          "action_sequences" => "number of ITF traces written by Quint"
        }
      }
      [coverage, first_trace]
    end

    def quint_initial_count(output, exit_status:, timed_out:, signal:)
      return unless exit_status.eql?(0) && timed_out == false && signal.nil?

      counts = output.scan(/Finished computing initial states: (\d+) distinct state/)
      return counts.empty? ? 0 : nil if output.match?(/No initial states found/i)
      return unless counts.one?
      return 0 if counts.first.first == "0"

      result = parse_quint_tlc_output(exit_status, output)
      result.dig("coverage", "initial_states") if result["exhausted"]
    end

    def captured_initial_count(capture)
      status = capture.fetch("status")
      quint_initial_count(capture.fetch("output"), exit_status: status&.exitstatus,
                          timed_out: capture.fetch("timed_out"), signal: status&.termsig)
    end

    # initial-state enumeration is recorded separately so an inductive report
    # can show at least one concrete initial state exists.
    def quint_initial_state_check(model:, root: Dir.pwd, quint_executable: nil,
                                 artifacts_dir: nil, timeout_seconds: 120)
      executable = quint_executable || self.quint_executable
      raise InvalidExplorationReport, "Quint CLI is not available" unless executable

      root = File.expand_path(root)
      absolute = File.expand_path(model.fetch("path"), root)
      raise InvalidExplorationReport, "model is outside the repository" unless absolute.start_with?("#{root}/")
      raise InvalidExplorationReport, "model does not exist: #{model.fetch('path')}" unless File.file?(absolute)

      relative = absolute.sub("#{root}/", "").tr("\\", "/")
      argv = [executable, "verify", relative, "--backend=tlc", "--no-invariant", "--verbosity=3"]
      argv, port = with_quint_server_endpoint(argv)
      capture = capture_external_command(argv, root: root, timeout_seconds: timeout_seconds)
      server_shutdown = wait_for_quint_server_shutdown(port)
      initial_states = server_shutdown ? captured_initial_count(capture) : nil
      directory = File.expand_path(artifacts_dir || ".rails-formal/quint-exploration", root)
      FileUtils.mkdir_p(directory)
      log = File.join(directory, "quint_initial_#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}_#{Digest::SHA256.hexdigest(capture.fetch('output'))[0, 12]}.log")
      File.binwrite(log, capture.fetch("output"))
      artifact = { "path" => log.sub("#{root}/", "").tr("\\", "/"),
                   "sha256" => Digest::SHA256.file(log).hexdigest }
      execution = {
        "adapter" => "quint_tlc_initial", "command" => argv, "cwd" => root,
        "exit_status" => capture.fetch("status")&.exitstatus, "signal" => capture.fetch("status")&.termsig,
        "timed_out" => capture.fetch("timed_out"), "duration_seconds" => capture.fetch("duration_seconds"),
        "server_endpoint" => port, "server_shutdown" => server_shutdown,
        "stdout_sha256" => Digest::SHA256.hexdigest(capture.fetch("stdout")),
        "stderr_sha256" => Digest::SHA256.hexdigest(capture.fetch("stderr")),
        "output_sha256" => Digest::SHA256.hexdigest(capture.fetch("output")),
        "artifact" => artifact, "initial_states" => initial_states
      }
      {
        "adapter" => "quint_tlc_initial", "initial_states" => initial_states,
        "model_sha256" => Digest::SHA256.file(absolute).hexdigest,
        "execution" => execution, "artifact" => artifact
      }
    end

    # #66 Re-execute the recorded command and compare the parsed result and
    # measured coverage. This is the independent check that a report is not
    # merely a well-shaped document with hashes.
    def verify_exploration_execution(document, root: Dir.pwd)
      execution = document["execution"]
      return { "status" => "failed", "issues" => ["adapter execution evidence is missing"] } unless execution.is_a?(Hash)
      adapter = execution["adapter"].to_s
      unless %w[quint_tlc quint_apalache_bounded quint_run].include?(adapter)
        return { "status" => "failed", "issues" => ["unknown exploration adapter"] }
      end

      root = File.expand_path(root)
      issues = []
      issues << "execution timed out" if execution["timed_out"] == true
      issues << "execution exit status is not success" unless execution["exit_status"].to_i.zero?
      issues << "execution artifact is missing or stale" unless artifact_valid?(execution["artifact"], root)
      if artifact_valid?(execution["artifact"], root)
        artifact_path = File.expand_path(execution.dig("artifact", "path"), root)
        issues << "artifact digest does not match the recorded output digest" unless Digest::SHA256.file(artifact_path).hexdigest == execution["output_sha256"]
      end
      model = document["model"].is_a?(Hash) ? document["model"] : {}
      property = document["property"].is_a?(Hash) ? document["property"] : {}
      begin
        info = quint_model_property(root, model.fetch("path"), property)
        issues << "model digest does not match the checked-in model" unless info.fetch("model_sha256") == document["model_sha256"]
        issues << "property digest does not match the checked-in model" unless info.fetch("sha256") == document["property_sha256"]
      rescue InvalidExplorationReport, KeyError => error
        issues << "model/property cannot be re-resolved: #{error.message}"
      end
      if document["commit"] && execution["commit"] != document["commit"]
        issues << "execution commit does not match the report commit"
      end
      command = execution["command"]
      unless command.is_a?(Array) && !command.empty? && command.all? { |item| item.is_a?(String) }
        issues << "execution command is not an argv array"
        return { "status" => "failed", "issues" => issues }
      end
      if adapter == "quint_run"
        base = command.find { |argument| argument.start_with?("--out-itf=") }&.split("=", 2)&.last
        FileUtils.rm_f(Dir.glob("#{base.sub(/\.itf\.json\z/, '')}*.itf.json")) if base
      end
      replay_command = command
      replay_port = nil
      if %w[quint_tlc quint_apalache_bounded].include?(adapter)
        replay_base = command.reject { |argument| argument.start_with?("--server-endpoint=") }
        replay_command, replay_port = with_quint_server_endpoint(replay_base)
      end
      replay = VerificationPortfolio.capture_external_command(replay_command, root: root, timeout_seconds: 240)
      replay_shutdown = nil
      if %w[quint_tlc quint_apalache_bounded].include?(adapter)
        replay_shutdown = wait_for_quint_server_shutdown(replay_port)
        issues << "replayed Apalache server did not shut down" unless replay_shutdown
      end
      replayed = case adapter
      when "quint_tlc"
        parse_quint_tlc_output(replay.fetch("status")&.exitstatus, replay.fetch("output"),
                               timed_out: replay.fetch("timed_out"))
      when "quint_apalache_bounded"
        depth = execution["depth"] || document.dig("bounds", "depth")
        parse_bounded_output(replay.fetch("status")&.exitstatus, replay.fetch("output"),
                             timed_out: replay.fetch("timed_out"), depth: depth)
      when "quint_run"
        base = command.find { |argument| argument.start_with?("--out-itf=") }&.split("=", 2)&.last
        files = []
        if base
          glob = "#{base.sub(/\.itf\.json\z/, '')}*.itf.json"
          files = Dir.glob(glob).sort
        end
        coverage, _trace = parse_itf_coverage(files)
        coverage["termination"] = replay.fetch("timed_out") ? "timeout" : "sample_limit"
        {
          "result" => if replay.fetch("timed_out")
            "timeout"
          elsif replay.fetch("output").match?(/\[violation\]|Invariant .* violated|Found an issue/i)
            "violation"
          elsif files.any? && replay.fetch("output").match?(/\[ok\] No violation found|No violation found/i)
            "safe"
          else
            "unknown"
          end,
          "coverage" => coverage
        }
      end
      issues << "replayed result #{replayed['result'].inspect} does not match #{execution['result'].inspect}" unless replayed.fetch("result") == execution.fetch("result")
      issues << "Apalache server did not shut down after the recorded execution" if
        %w[quint_tlc quint_apalache_bounded].include?(adapter) && execution["server_shutdown"] == false
      %w[states initial_states states_left_on_queue transitions branches action_sequences].each do |key|
        expected = execution.dig("coverage", key)
        actual = replayed.dig("coverage", key)
        next if expected.nil? && actual.nil?

        issues << "replayed coverage.#{key} #{actual.inspect} does not match #{expected.inspect}" unless actual == expected
      end
      {
        "status" => issues.empty? ? "verified" : "failed",
        "issues" => issues,
        "replayed_result" => replayed,
        "command" => replay_command,
        "server_endpoint" => replay_port,
        "server_shutdown" => replay_shutdown
      }
    end

    def exhaustive_evidence_problems(document, root)
      execution = document["execution"]
      unless execution.is_a?(Hash) && execution["adapter"] == "quint_tlc"
        return ["exhaustive safe requires a completed quint_tlc adapter execution"]
      end

      problems = []
      problems << "adapter execution timed out" if execution["timed_out"] == true
      problems << "adapter execution did not exit successfully" unless execution["exit_status"].to_i.zero?
      problems << "adapter result is not safe" unless execution["result"] == "safe"
      problems << "adapter model digest does not match the report" unless execution["model_sha256"] == document["model_sha256"]
      problems << "adapter property digest does not match the report" unless execution["property_sha256"] == document["property_sha256"]
      problems << "artifact is missing or stale" unless artifact_valid?(execution["artifact"], root)
      coverage = document["coverage"].is_a?(Hash) ? document["coverage"] : {}
      problems << "coverage.states must be positive" unless coverage["states"].is_a?(Integer) && coverage["states"].positive?
      problems << "coverage.initial_states must be positive" unless coverage["initial_states"].is_a?(Integer) && coverage["initial_states"].positive?
      problems << "coverage.states_left_on_queue must be zero" unless coverage["states_left_on_queue"] == 0
      problems << "coverage.completed must be true" unless coverage["completed"] == true
      %w[transitions branches action_sequences].each do |key|
        problems << "coverage.#{key} must be a measured non-negative integer" unless coverage[key].is_a?(Integer) && coverage[key] >= 0
      end
      problems << "coverage.termination must be exhausted" unless coverage["termination"] == "exhausted"
      problems << "unmodeled scope must be explicit" unless document["unmodeled"].is_a?(Array) && !document["unmodeled"].empty?
      model = document["model"].is_a?(Hash) ? document["model"] : {}
      property = document["property"].is_a?(Hash) ? document["property"] : {}
      begin
        info = quint_model_property(root, model.fetch("path"), property)
        problems << "model digest does not match the checked-in model" unless info.fetch("model_sha256") == document["model_sha256"]
        problems << "property digest does not match the checked-in model" unless info.fetch("sha256") == document["property_sha256"]
      rescue InvalidExplorationReport, KeyError => error
        problems << "model/property cannot be resolved: #{error.message}"
      end
      problems
    end

    def bounded_evidence_problems(document, root)
      execution = document["execution"]
      unless execution.is_a?(Hash) && %w[quint_run quint_apalache_bounded].include?(execution["adapter"])
        return ["bounded/simulated safe requires a completed quint_run or quint_apalache_bounded adapter execution"]
      end

      problems = []
      problems << "adapter execution timed out" if execution["timed_out"] == true
      problems << "adapter execution did not exit successfully" unless execution["exit_status"].to_i.zero?
      problems << "adapter result is not safe" unless execution["result"] == "safe"
      problems << "adapter model digest does not match the report" unless execution["model_sha256"] == document["model_sha256"]
      problems << "adapter property digest does not match the report" unless execution["property_sha256"] == document["property_sha256"]
      problems << "artifact is missing or stale" unless artifact_valid?(execution["artifact"], root)
      coverage = document["coverage"].is_a?(Hash) ? document["coverage"] : {}
      problems << "coverage.states must be a positive measured integer" unless coverage["states"].is_a?(Integer) && coverage["states"].positive?
      problems << "coverage.initial_states must be a positive measured integer" unless coverage["initial_states"].is_a?(Integer) && coverage["initial_states"].positive?
      %w[transitions branches action_sequences].each do |key|
        problems << "coverage.#{key} must be a measured non-negative integer" unless coverage[key].is_a?(Integer) && coverage[key] >= 0
      end
      problems << "coverage.action_sequences must be positive" unless coverage["action_sequences"].is_a?(Integer) && coverage["action_sequences"].positive?
      problems << "coverage.source must be the exploring tool or its ITF output" unless %w[tool itf].include?(coverage["source"])
      termination = document["search"].is_a?(Hash) ? document.dig("search", "termination") : nil
      termination ||= coverage["termination"] || document["termination"]
      unless %w[depth_bound sample_limit step_bound trace_limit].include?(termination)
        problems << "bounded/simulated safe requires an explicit bound termination reason"
      end
      problems << "bounded/simulated safe must not claim exhausted=true" if document["exhausted"] == true
      problems << "unmodeled scope must be explicit" unless document["unmodeled"].is_a?(Array) && !document["unmodeled"].empty?
      model = document["model"].is_a?(Hash) ? document["model"] : {}
      property = document["property"].is_a?(Hash) ? document["property"] : {}
      begin
        info = quint_model_property(root, model.fetch("path"), property)
        problems << "model digest does not match the checked-in model" unless info.fetch("model_sha256") == document["model_sha256"]
        problems << "property digest does not match the checked-in model" unless info.fetch("sha256") == document["property_sha256"]
      rescue InvalidExplorationReport, KeyError => error
        problems << "model/property cannot be resolved: #{error.message}"
      end
      problems
    end

    def lean_executable
      relative = Gem.win_platform? ? "lean.exe" : "lean"
      candidates = [ENV["LEAN_BIN"], ENV["LEAN_CLI"]]
      candidates << File.join(ENV["USERPROFILE"].to_s, ".elan", "bin", relative) if Gem.win_platform?
      candidates.find { |path| path && !path.empty? && File.file?(path) } || relative
    end

    # #37 R1/R2. A real Lean inductive-proof adapter. Each obligation is a
    # checked-in Lean file whose theorem and `#print axioms` output are captured;
    # the combined wrapper is re-executable and the initial state is checked by
    # the separate Quint/TLC adapter.
    def lean_inductive_proof(model:, property:, obligations:, root: Dir.pwd,
                             artifacts_dir: nil, timeout_seconds: 180, lean_bin: nil)
      root = File.expand_path(root)
      require_relative "domain_synthesis" unless defined?(RailsFormal::DomainSynthesis::UpdrSynthesis)
      info = quint_model_property(root, model.fetch("path"), property)
      expected = %w[init inductive_closure safety_implication]
      unless obligations.is_a?(Hash) && obligations.keys.sort == expected.sort
        raise InvalidExplorationReport, "Lean inductive proof needs init/closure/implication obligations"
      end
      executable = lean_bin || lean_executable
      directory = File.expand_path(artifacts_dir || ".rails-formal/lean-inductive", root)
      FileUtils.mkdir_p(directory)
      results = expected.map do |name|
        entry = obligations.fetch(name)
        path = File.expand_path(entry.fetch("path"), root)
        raise InvalidExplorationReport, "Lean obligation #{name} is outside the repository" unless path.start_with?("#{root}/")
        raise InvalidExplorationReport, "Lean obligation #{name} file is missing" unless File.file?(path)

        argv = [executable, path]
        capture = capture_external_command(argv, root: root, timeout_seconds: timeout_seconds)
        source = File.binread(path)
        artifact_text = "#{source}\n--- lean output ---\n#{capture.fetch('output')}"
        log = File.join(directory, "lean_#{name}_#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}.log")
        File.binwrite(log, artifact_text)
        artifact = { "path" => log.sub("#{root}/", "").tr("\\", "/"),
                     "sha256" => Digest::SHA256.file(log).hexdigest }
        passed = capture.fetch("status")&.exitstatus.to_i.zero? &&
                 !capture.fetch("output").match?(/declaration uses 'sorry'|declaration uses "sorry"|error:/i)
        {
          "name" => name, "status" => passed ? "passed" : "failed",
          "basis" => "lean_inductive_check", "theorem" => entry.fetch("theorem"),
          "command" => argv, "artifact" => artifact,
          "output_sha256" => artifact.fetch("sha256"),
          "exit_status" => capture.fetch("status")&.exitstatus,
          "timed_out" => capture.fetch("timed_out")
        }
      end
      wrapper = File.join(directory, "run_lean_inductive_#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}.rb")
      obligation_paths = obligations.values.map { |entry| File.expand_path(entry.fetch("path"), root) }
      File.write(wrapper, <<~RUBY)
        # frozen_string_literal: true
        require "open3"
        lean = #{executable.inspect}
        statuses = #{obligation_paths.inspect}.map do |path|
          out, err, status = Open3.capture3(lean, path)
          puts out
          warn err
          status.exitstatus
        end
        exit(statuses.max || 1)
      RUBY
      execution_capture = capture_external_command([RbConfig.ruby, wrapper], root: root, timeout_seconds: timeout_seconds)
      combined = results.map { |result| File.binread(File.expand_path(result.dig("artifact", "path"), root)) }.join("\n")
      combined_log = File.join(directory, "lean_inductive_certificate_#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}.log")
      File.binwrite(combined_log, combined + "\n--- wrapper output ---\n" + execution_capture.fetch("output"))
      certificate_artifact = { "path" => combined_log.sub("#{root}/", "").tr("\\", "/"),
                               "sha256" => Digest::SHA256.file(combined_log).hexdigest }
      axioms = results.flat_map do |result|
        text = File.binread(File.expand_path(result.dig("artifact", "path"), root))
        text.scan(/depends on axioms: \[([^\]]*)\]/).flat_map { |match| match[0].split(",").map(&:strip) }
      end.uniq.sort
      standard = RailsFormal::DomainSynthesis::UpdrSynthesis::STANDARD_AXIOMS
      all_passed = results.all? { |result| result.fetch("status") == "passed" } &&
                   execution_capture.fetch("status")&.exitstatus.to_i.zero?
      tool_version = begin
        out, status = Open3.capture2e(executable, "--version")
        status.success? ? out.strip.lines.first.to_s.strip : "unknown"
      rescue SystemCallError
        "unknown"
      end
      {
        "adapter" => "lean_inductive",
        "tool" => "lean", "tool_version" => tool_version,
        "model" => { "path" => info.fetch("path"), "sha256" => info.fetch("model_sha256") },
        "property" => { "name" => info.fetch("name"), "expression" => info.fetch("expression"),
                        "sha256" => info.fetch("sha256"), "path" => info.fetch("path") },
        "certificate" => {
          "status" => all_passed ? "valid" : "invalid",
          "kernel_checked" => all_passed,
          "standard_axioms_only" => (axioms - standard).empty?,
          "axioms" => axioms,
          "theorem" => "neutral_leave.balance_safe",
          "model_sha256" => info.fetch("model_sha256"),
          "property_sha256" => info.fetch("sha256"),
          "artifact" => certificate_artifact,
          "output_sha256" => certificate_artifact.fetch("sha256")
        },
        "execution" => {
          "command" => [RbConfig.ruby, wrapper], "exit_status" => execution_capture.fetch("status")&.exitstatus,
          "timed_out" => execution_capture.fetch("timed_out"),
          "artifact" => certificate_artifact, "output_sha256" => certificate_artifact.fetch("sha256"),
          "duration_seconds" => execution_capture.fetch("duration_seconds")
        },
        "obligations" => results
      }
    end

    def inductive_evidence_problems(document, root)
      proof = document["proof"]
      return ["inductive safe requires a Veil UPDR proof or Lean inductive proof object"] unless proof.is_a?(Hash)

      case proof["adapter"]
      when "veil_updr"
        require_relative "domain_synthesis" unless defined?(RailsFormal::DomainSynthesis::UpdrSynthesis)
        inductive_veil_evidence_problems(document, proof, root)
      when "lean_inductive"
        inductive_lean_evidence_problems(document, proof, root)
      else
        ["inductive proof adapter is not veil_updr or lean_inductive"]
      end
    end

    def inductive_lean_evidence_problems(document, proof, root)
      problems = []
      certificate = proof["certificate"]
      problems << "proof has no certificate" unless certificate.is_a?(Hash)
      certificate ||= {}
      standard_axioms = %w[propext Classical.choice Quot.sound]
      problems << "certificate is not kernel-checked" unless certificate["kernel_checked"] == true
      problems << "certificate uses non-standard axioms" unless certificate["standard_axioms_only"] == true &&
        Array(certificate["axioms"]).any? && (Array(certificate["axioms"]) - standard_axioms).empty?
      problems << "certificate has no theorem name" if certificate["theorem"].to_s.strip.empty?
      model = document["model"].is_a?(Hash) ? document["model"] : {}
      property = document["property"].is_a?(Hash) ? document["property"] : {}
      begin
        info = quint_model_property(root, model.fetch("path"), property)
        problems << "model digest does not match the checked-in model" unless info.fetch("model_sha256") == document["model_sha256"]
        problems << "property digest does not match the checked-in model" unless info.fetch("sha256") == document["property_sha256"]
        problems << "certificate model digest does not bind the model" unless certificate["model_sha256"] == info.fetch("model_sha256")
        problems << "certificate property digest does not bind the property" unless certificate["property_sha256"] == info.fetch("sha256")
      rescue InvalidExplorationReport, KeyError => error
        problems << "model/property cannot be resolved: #{error.message}"
      end
      certificate_artifact = certificate["artifact"]
      problems << "certificate artifact is missing or stale" unless artifact_valid?(certificate_artifact, root)
      if artifact_valid?(certificate_artifact, root)
        path = File.expand_path(certificate_artifact.fetch("path"), root)
        problems << "certificate artifact does not match its output digest" unless Digest::SHA256.file(path).hexdigest == certificate["output_sha256"]
      end
      execution = proof["execution"]
      if !execution.is_a?(Hash) || !execution["command"].is_a?(Array) || execution["command"].empty?
        problems << "Lean inductive execution command is missing"
      else
        problems << "Lean inductive execution timed out" if execution["timed_out"] == true
        problems << "Lean inductive execution did not exit successfully" unless execution["exit_status"].to_i.zero?
      end
      expected = %w[init inductive_closure safety_implication]
      obligations = proof["obligations"]
      unless obligations.is_a?(Array) && obligations.map { |item| item["name"] }.sort == expected.sort
        problems << "three obligations init/closure/implication are required"
        obligations = []
      end
      obligations.each do |obligation|
        name = obligation["name"]
        problems << "obligation #{name} is not passed" unless obligation["status"] == "passed"
        problems << "obligation #{name} has no command" unless obligation["command"].is_a?(Array) && !obligation["command"].empty?
        problems << "obligation #{name} artifact is missing or stale" unless artifact_valid?(obligation["artifact"], root)
        next unless artifact_valid?(obligation["artifact"], root)

        path = File.expand_path(obligation.fetch("artifact").fetch("path"), root)
        text = File.binread(path)
        problems << "obligation #{name} artifact digest does not match" unless Digest::SHA256.file(path).hexdigest == obligation["output_sha256"]
        problems << "obligation #{name} artifact does not contain its theorem" unless text.match?(/theorem\s+#{Regexp.escape(obligation['theorem'].to_s)}/i)
        problems << "obligation #{name} artifact reports a proof failure" if text.match?(/sorry|error:/i)
      end
      initial = proof["initial_state_check"]
      if !initial.is_a?(Hash) || initial["adapter"] != "quint_tlc_initial"
        problems << "inductive proof requires a nonempty Quint initial-state check"
      else
        if !initial["initial_states"].is_a?(Integer)
          problems << "initial-state check failed or incomplete"
        elsif !initial["initial_states"].positive?
          problems << "initial-state check found no initial states"
        end
        problems << "initial-state check model digest does not match" unless initial["model_sha256"] == document["model_sha256"]
        initial_artifact = initial["artifact"]
        problems << "initial-state artifact is missing or stale" unless artifact_valid?(initial_artifact, root)
        if artifact_valid?(initial_artifact, root)
          initial_path = File.expand_path(initial_artifact.fetch("path"), root)
          execution = initial["execution"].is_a?(Hash) ? initial["execution"] : {}
          count = quint_initial_count(File.binread(initial_path), exit_status: execution["exit_status"],
                                      timed_out: execution["timed_out"], signal: execution["signal"])
          unless count && count == initial["initial_states"] && count == execution["initial_states"]
            problems << "initial-state artifact does not substantiate the recorded count"
          end
          problems << "initial-state artifact does not match its output digest" unless Digest::SHA256.file(initial_path).hexdigest == execution["output_sha256"]
        end
      end
      problems
    end

    def inductive_veil_evidence_problems(document, proof, root)
      problems = []
      certificate = proof["certificate"]
      problems << "proof has no certificate" unless certificate.is_a?(Hash)
      certificate ||= {}
      standard_axioms = RailsFormal::DomainSynthesis::UpdrSynthesis::STANDARD_AXIOMS
      problems << "certificate is not kernel-checked" unless certificate["kernel_checked"] == true
      problems << "certificate uses non-standard axioms" unless certificate["standard_axioms_only"] == true &&
        Array(certificate["axioms"]).any? && (Array(certificate["axioms"]) - standard_axioms).empty?
      problems << "certificate has no theorem name" if certificate["theorem"].to_s.strip.empty?
      model = document["model"].is_a?(Hash) ? document["model"] : {}
      property = document["property"].is_a?(Hash) ? document["property"] : {}
      begin
        info = quint_model_property(root, model.fetch("path"), property)
        problems << "model digest does not match the checked-in model" unless info.fetch("model_sha256") == document["model_sha256"]
        problems << "property digest does not match the checked-in model" unless info.fetch("sha256") == document["property_sha256"]
        problems << "certificate model digest does not bind the model" unless certificate["model_sha256"] == info.fetch("model_sha256")
        problems << "certificate property digest does not bind the property" unless certificate["property_sha256"] == info.fetch("sha256")
      rescue InvalidExplorationReport, KeyError => error
        problems << "model/property cannot be resolved: #{error.message}"
      end
      certificate_artifact = certificate["artifact"]
      problems << "certificate artifact is missing or stale" unless artifact_valid?(certificate_artifact, root)
      if artifact_valid?(certificate_artifact, root)
        artifact_path = File.expand_path(certificate_artifact.fetch("path"), root)
        problems << "certificate artifact does not match its output digest" unless Digest::SHA256.file(artifact_path).hexdigest == certificate["output_sha256"]
      end
      execution = proof["execution"]
      if !execution.is_a?(Hash) || !execution["command"].is_a?(Array) || execution["command"].empty?
        problems << "synthesis command is missing"
      else
        problems << "synthesis execution timed out" if execution["timed_out"] == true
        problems << "synthesis execution did not exit successfully" unless execution["exit_status"].to_i.zero?
      end

      initial = proof["initial_state_check"]
      if !initial.is_a?(Hash) || initial["adapter"] != "quint_tlc_initial"
        problems << "inductive proof requires a nonempty initial-state check"
      else
        if !initial["initial_states"].is_a?(Integer)
          problems << "initial-state check failed or incomplete"
        elsif !initial["initial_states"].positive?
          problems << "initial-state check found no initial states"
        end
        problems << "initial-state check model digest does not match" unless initial["model_sha256"] == document["model_sha256"]
        initial_artifact = initial["artifact"]
        problems << "initial-state artifact is missing or stale" unless artifact_valid?(initial_artifact, root)
        if artifact_valid?(initial_artifact, root)
          initial_path = File.expand_path(initial_artifact.fetch("path"), root)
          execution = initial["execution"].is_a?(Hash) ? initial["execution"] : {}
          count = quint_initial_count(File.binread(initial_path), exit_status: execution["exit_status"],
                                      timed_out: execution["timed_out"], signal: execution["signal"])
          unless count && count == initial["initial_states"] && count == execution["initial_states"]
            problems << "initial-state artifact does not substantiate the recorded count"
          end
          problems << "initial-state artifact does not match its output digest" unless Digest::SHA256.file(initial_path).hexdigest == execution["output_sha256"]
        end
      end

      obligations = proof["obligations"]
      expected = RailsFormal::DomainSynthesis::UpdrSynthesis::OBLIGATIONS
      unless obligations.is_a?(Array) && obligations.map { |item| item["name"] }.sort == expected.sort
        problems << "three obligations init/closure/implication are required"
        obligations = []
      end
      obligations.each do |obligation|
        name = obligation["name"]
        problems << "obligation #{name} is not passed" unless obligation["status"] == "passed"
        problems << "obligation #{name} has no command" unless obligation["command"].is_a?(Array) && !obligation["command"].empty?
        problems << "obligation #{name} artifact is missing or stale" unless artifact_valid?(obligation["artifact"], root)
        next unless artifact_valid?(obligation["artifact"], root)

        artifact_path = File.expand_path(obligation.fetch("artifact").fetch("path"), root)
        text = File.binread(artifact_path)
        problems << "obligation #{name} artifact digest does not match" unless Digest::SHA256.file(artifact_path).hexdigest == obligation["output_sha256"]
        problems << "obligation #{name} artifact does not contain its check" unless text.match?(
          RailsFormal::DomainSynthesis::UpdrSynthesis::OBLIGATION_MARKERS.fetch(name)
        )
        problems << "obligation #{name} artifact reports a violation" if text.match?(/\[violation\]/i)
      end
      problems
    end

    def reexecute_inductive_evidence(document, root)
      proof = document["proof"]
      if proof.is_a?(Hash) && proof["adapter"] == "lean_inductive"
        problems = []
        execution = proof["execution"]
        if execution.is_a?(Hash) && execution["command"].is_a?(Array)
          replay = capture_external_command(execution["command"], root: root, timeout_seconds: 300)
          problems << "replayed Lean inductive wrapper did not pass" unless replay.fetch("status")&.success? && !replay.fetch("timed_out")
        else
          problems << "Lean inductive wrapper command is missing for replay"
        end
        Array(proof["obligations"]).each do |obligation|
          command = obligation["command"]
          next unless command.is_a?(Array) && !command.empty?

          replay = capture_external_command(command, root: root, timeout_seconds: 300)
          problems << "replayed Lean obligation #{obligation['name']} did not pass" unless replay.fetch("status")&.success? && !replay.fetch("timed_out")
        end
        return problems
      end
      require_relative "domain_synthesis" unless defined?(RailsFormal::DomainSynthesis::UpdrSynthesis)
      problems = []
      execution = proof["execution"]
      if execution.is_a?(Hash) && execution["command"].is_a?(Array)
        replay = capture_external_command(execution["command"], root: root, timeout_seconds: 300)
        replay_model = { "sha256" => document["model_sha256"] }
        property = { "id" => document.dig("property", "name"), "expression" => document.dig("property", "expression") }
        parsed = RailsFormal::DomainSynthesis::UpdrSynthesis.parse_veil_output(
          replay.fetch("status")&.exitstatus, replay.fetch("output"), model: replay_model, property: property
        )
        unless parsed.dig("certificate", "theorem") == proof.dig("certificate", "theorem")
          problems << "replayed Veil certificate theorem does not match"
        end
      else
        problems << "synthesis command is missing for replay"
      end
      Array(proof["obligations"]).each do |obligation|
        command = obligation["command"]
        next unless command.is_a?(Array) && !command.empty?

        replay = capture_external_command(command, root: root, timeout_seconds: 300)
        parsed = RailsFormal::DomainSynthesis::UpdrSynthesis.parse_obligation_output(
          replay.fetch("status")&.exitstatus, replay.fetch("output")
        )
        problems << "replayed obligation #{obligation['name']} did not pass" unless parsed.fetch("classification") == "obligations_passed"
      end
      initial = proof["initial_state_check"]
      if initial.is_a?(Hash) && initial.dig("execution", "command").is_a?(Array)
        replay = capture_external_command(initial.dig("execution", "command"), root: root, timeout_seconds: 180)
        count = captured_initial_count(replay)
        problems << "replayed initial-state check failed or incomplete" if count.nil?
        problems << "replayed initial-state check found no initial states" if count == 0
        problems << "replayed initial-state count does not match" unless count == initial["initial_states"]
      else
        problems << "initial-state check command is missing for replay"
      end
      problems
    end

    def exploration_report(document, root: Dir.pwd, reexecute: true)
      raise InvalidExplorationReport, "exploration report must be an object" unless document.is_a?(Hash)
      method = document.fetch("method")
      raise InvalidExplorationReport, "unknown exploration method #{method.inspect}" unless %w[exhaustive bounded simulation inductive].include?(method)
      result = document.fetch("result", "unknown")
      raise InvalidExplorationReport, "unknown exploration result #{result.inspect}" unless %w[safe violation unknown unsupported timeout].include?(result)
      bounds = document.fetch("bounds", {})
      coverage = document.fetch("coverage", {})
      if result == "safe" && %w[bounded simulation].include?(method)
        %w[states transitions branches action_sequences].each do |key|
          unless coverage[key].is_a?(Integer) && coverage[key] >= 0
            raise InvalidExplorationReport, "safe #{method} search requires coverage.#{key} (states/transitions/branches/action sequences)"
          end
        end
        raise InvalidExplorationReport, "coverage must be tool-reported" unless %w[tool itf].include?(coverage["source"])
        raise InvalidExplorationReport, "safe #{method} search requires a positive measured state count" unless coverage["states"].positive?
      end
      if result == "safe" && method == "exhaustive"
        raise InvalidExplorationReport, "safe exhaustive search requires measured coverage.states" unless coverage["states"].is_a?(Integer) && coverage["states"].positive?
        raise InvalidExplorationReport, "coverage must be tool-reported" unless coverage["source"] == "tool"
      end
      if method == "exhaustive"
        raise InvalidExplorationReport, "exhaustive search requires positive bounds.states" unless bounds["states"].is_a?(Integer) && bounds["states"].positive?
        raise InvalidExplorationReport, "exhaustive search must record exhausted=true" unless document["exhausted"] == true
      end
      if method == "bounded"
        raise InvalidExplorationReport, "bounded search requires positive bounds.depth" unless bounds["depth"].is_a?(Integer) && bounds["depth"].positive?
      end
      if method == "simulation"
        raise InvalidExplorationReport, "simulation search requires positive bounds.samples" unless bounds["samples"].is_a?(Integer) && bounds["samples"].positive?
      end
      counterexample = document["counterexample"]
      if result == "violation"
        validate_counterexample!(counterexample)
      end

      problems = []
      if result == "safe"
        problems << "execution_status must be completed" unless document["execution_status"] == "completed"
      end
      if result == "safe" && %w[exhaustive inductive].include?(method)
        problems << "model_sha256 is required" unless document["model_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
        problems << "property_sha256 is required" unless document["property_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
        problems << "tool is required" if document["tool"].to_s.strip.empty?
        problems << "tool_version is required" if document["tool_version"].to_s.strip.empty?
      end
      if result == "safe" && %w[bounded simulation].include?(method)
        problems << "model_sha256 is required" unless document["model_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
        problems << "property_sha256 is required" unless document["property_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
        problems << "tool is required" if document["tool"].to_s.strip.empty?
        problems << "tool_version is required" if document["tool_version"].to_s.strip.empty?
        problems.concat(bounded_evidence_problems(document, root))
        if reexecute && problems.empty?
          replay = verify_exploration_execution(document, root: root)
          problems.concat(Array(replay["issues"]))
          problems << "re-execution did not verify" unless replay["status"] == "verified"
        elsif !reexecute
          problems << "independent verification evidence is required when re-execution is disabled" unless independent_verification?(document)
        end
      end
      if result == "safe" && %w[exhaustive bounded simulation].include?(method) && coverage["source"] != "tool"
        problems << "coverage source is not the exploring tool"
      end
      if result == "safe" && method == "exhaustive"
        problems.concat(exhaustive_evidence_problems(document, root))
        if reexecute && problems.empty?
          replay = verify_exploration_execution(document, root: root)
          problems.concat(Array(replay["issues"]))
          problems << "re-execution did not verify" unless replay["status"] == "verified"
        elsif !reexecute
          problems << "independent verification evidence is required when re-execution is disabled" unless independent_verification?(document)
        end
      end
      if result == "safe" && method == "inductive"
        problems << "unmodeled scope must be explicit" unless document["unmodeled"].is_a?(Array) && !document["unmodeled"].empty?
        problems.concat(inductive_evidence_problems(document, root))
        if reexecute && problems.empty?
          problems.concat(reexecute_inductive_evidence(document, root))
        elsif !reexecute
          problems << "independent verification evidence is required when re-execution is disabled" unless independent_verification?(document)
        end
      end
      if document["oracle_registration"]
        registration = ExplorationOracleRegistry.new(root: root).register(document["oracle_registration"])
        problems << "oracle registration is not reproducible" unless registration.fetch("status") == "registered"
      end
      status = if result != "safe"
        result
      elsif problems.any?
        "unverified_safe"
      elsif method == "exhaustive" && document["exhausted"] == true
        "exhaustively_safe"
      elsif method == "inductive"
        "inductively_safe"
      else
        "bounded_safe"
      end
      coverage_complete = if result != "safe"
        false
      elsif method == "inductive"
        status == "inductively_safe"
      elsif method == "exhaustive"
        coverage["completed"] == true && coverage["states_left_on_queue"] == 0 &&
          %w[transitions branches action_sequences].all? { |key| coverage[key].is_a?(Integer) }
      else
        %w[states transitions branches action_sequences].all? { |key| coverage[key].is_a?(Integer) }
      end
      search = document["search"].is_a?(Hash) ? document["search"] : {}
      termination = search["termination"] || document["termination"] || coverage["termination"]
      termination ||= case method
      when "exhaustive" then "exhausted"
      when "inductive" then "proof"
      when "simulation" then "sample_limit"
      when "bounded" then "depth_bound"
      end
      unexplored = Array(document["unexplored"]).map(&:to_s)
      if %w[bounded simulation].include?(method)
        unexplored << "states and paths beyond the recorded bounds #{bounds.inspect}"
        unexplored << "executions not sampled by the seed and sample bound" if method == "simulation"
      elsif method == "exhaustive"
        unexplored << "behaviors outside the finite model or beyond the declared model boundary"
      elsif method == "inductive"
        unexplored << "behaviors not covered by the three inductive obligations or outside the model boundary"
      end
      Array(document["unmodeled"]).each { |scope| unexplored << "unmodeled scope: #{scope}" }
      unexplored = unexplored.uniq
      {
        "schema_version" => 4,
        "kind" => "rails_formal_exploration_report",
        "method" => method,
        "result" => result,
        "status" => status,
        "commit" => document["commit"],
        "search" => {
          "strategy" => method,
          "bounds" => bounds,
          "exhausted" => document["exhausted"] == true,
          "termination" => termination,
          "scope" => document["scope"],
          "coverage" => coverage,
          "seed" => search["seed"],
          "command" => search["command"] || document.dig("execution", "command"),
          "unexplored" => unexplored
        },
        "bounds" => bounds,
        "coverage" => coverage,
        "coverage_definitions" => coverage["definitions"],
        "denominators" => document["denominators"],
        "termination" => termination,
        "coverage_complete" => coverage_complete,
        "scope" => document["scope"],
        "unmodeled" => Array(document["unmodeled"]),
        "unexplored" => unexplored,
        "counterexample" => counterexample,
        "oracle_registration" => document["oracle_registration"],
        "model" => document["model"],
        "property" => document["property"],
        "model_sha256" => document["model_sha256"],
        "property_sha256" => document["property_sha256"],
        "execution" => document["execution"],
        "proof" => document["proof"],
        "independent_verification" => document["independent_verification"],
        "evidence" => {
          "model_sha256" => document["model_sha256"], "property_sha256" => document["property_sha256"],
          "tool" => document["tool"], "tool_version" => document["tool_version"], "artifact" => document["artifact"],
          "execution" => document["execution"], "proof" => document["proof"], "commit" => document["commit"]
        },
        "problems" => problems,
        "claims" => {
          "proof_of_all_states" => status == "exhaustively_safe" || status == "inductively_safe",
          "bounded_only" => status == "bounded_safe",
          "coverage_complete" => coverage_complete
        },
        "limitations" => [
          "A bounded or simulated safe result is not an exhaustive proof.",
          "Coverage numbers describe the recorded exploration, not the full input space.",
          "A violation is reusable only after minimization, value reduction, and replay are all recorded.",
          "An exhaustive or inductive result is a guarantee about the supplied formal model, not Rails/ActiveRecord refinement.",
          "Unmodeled scope: #{Array(document['unmodeled']).join(', ')}"
        ]
      }
    end

    def independent_verification?(document)
      verification = document["independent_verification"]
      verification.is_a?(Hash) && verification["status"] == "verified" &&
        verification["runner"].to_s.strip != "" &&
        verification["artifact"].is_a?(Hash) &&
        verification["artifact"]["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
    end

    def copy_value(value)
      Marshal.load(Marshal.dump(value))
    rescue TypeError
      JSON.parse(JSON.generate(value))
    end

    def counterexample_scalar_candidates(value)
      case value
      when Hash
        value.keys.sort.flat_map do |key|
          nested = counterexample_scalar_candidates(value.fetch(key)).map do |smaller|
            candidate = copy_value(value)
            candidate[key] = smaller
            candidate
          end
          nested + [value.reject { |candidate_key, _| candidate_key == key }]
        end
      when Array
        nested = value.each_index.flat_map do |index|
          counterexample_scalar_candidates(value.fetch(index)).map do |smaller|
            candidate = copy_value(value)
            candidate[index] = smaller
            candidate
          end
        end
        removals = value.each_index.map do |index|
          value.each_with_index.filter_map { |item, item_index| item unless item_index == index }
        end
        nested + removals
      when Integer
        return [] if value.zero?

        if value.positive?
          candidates = [0, value / 2]
          candidates << value - 1 if value > 1
        else
          candidates = [0, value / 2]
          candidates << value + 1
        end
        candidates.uniq.reject { |candidate| candidate == value }
      when Float
        return [] if value.zero?

        [0.0, value / 2.0].uniq.reject { |candidate| candidate == value }
      when String
        ["", value[0, value.length / 2]].uniq.reject { |candidate| candidate == value }
      when TrueClass
        [false]
      else
        []
      end
    end

    def validate_counterexample!(counterexample)
      raise InvalidExplorationReport, "violation needs a counterexample object" unless counterexample.is_a?(Hash)
      raise InvalidExplorationReport, "counterexample must be minimized" unless counterexample["minimized"] == true
      raise InvalidExplorationReport, "counterexample must be replayed" unless counterexample["replay_status"] == "reproduced"
      actions = counterexample["actions"]
      values = counterexample["values"]
      raise InvalidExplorationReport, "counterexample needs an actions array" unless actions.is_a?(Array) && !actions.empty?
      raise InvalidExplorationReport, "counterexample needs a values object" unless values.is_a?(Hash) && !values.empty?
      replay = counterexample["replay"]
      raise InvalidExplorationReport, "counterexample replay evidence is required" unless replay.is_a?(Hash)
      raise InvalidExplorationReport, "counterexample replay must be reproduced" unless replay["status"] == "reproduced"
      raise InvalidExplorationReport, "counterexample replay needs property_sha256" unless replay["property_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
      minimization = counterexample["minimization"]
      if minimization
        unless minimization.is_a?(Hash) && minimization["reverified"] == true &&
               minimization["actions_removed"].is_a?(Integer) && minimization["values_rewritten"].is_a?(Integer)
          raise InvalidExplorationReport, "counterexample minimization must record actions_removed, values_rewritten, and reverified=true"
        end
      end
      true
    end

    # Minimize a counterexample on both axes (action sequence and input values)
    # with a caller-supplied replay. Every candidate is re-executed and must
    # retain the same violation signature. The result is directly consumable by
    # exploration_report after a regression asset is promoted.
    def minimize_counterexample(actions:, values:, replay:, seed: nil, valid_values: nil,
                                oracle_replay: nil, domain: nil, initial_state: nil,
                                property_sha256: nil, preconditions: nil, valid_candidate: nil,
                                max_attempts: 500)
      raise InvalidExplorationReport, "counterexample actions must be a nonempty array" unless actions.is_a?(Array) && !actions.empty?
      raise InvalidExplorationReport, "counterexample values must be an object" unless values.is_a?(Hash) && !values.empty?
      raise InvalidExplorationReport, "replay must be callable" unless replay.respond_to?(:call)
      raise InvalidExplorationReport, "max_attempts must be a positive integer" unless max_attempts.is_a?(Integer) && max_attempts.positive?

      domain ||= {}
      domain_ok = lambda do |candidate_values|
        domain.all? do |key, bounds|
          next true unless bounds.is_a?(Hash)

          value = candidate_values.key?(key) ? candidate_values[key] : candidate_values[key.to_sym]
          minimum = bounds["min"] || bounds[:min]
          maximum = bounds["max"] || bounds[:max]
          allowed = Array(bounds["enum"] || bounds[:enum])
          (!minimum || (value.is_a?(Numeric) && value >= minimum)) &&
            (!maximum || (value.is_a?(Numeric) && value <= maximum)) &&
            (allowed.empty? || allowed.include?(value))
        end
      end
      candidate_in_domain = lambda do |candidate_actions, candidate_values|
        return false unless domain_ok.call(candidate_values)
        return false if valid_values && !valid_values.call(candidate_values)
        return false if valid_candidate && !valid_candidate.call(actions: candidate_actions, values: candidate_values)

        true
      rescue StandardError
        false
      end
      safe_replay = lambda do |callable, candidate_actions, candidate_values|
        result = callable.call(actions: candidate_actions, values: candidate_values)
        return result if result.is_a?(Hash)

        { "status" => "error", "violation_signature" => "invalid_replay_result", "reason" => "replay must return an object" }
      rescue StandardError => error
        { "status" => "error", "violation_signature" => "exception:#{error.class}:#{error.message}",
          "error_class" => error.class.name, "error" => error.message }
      end
      replay_signature = lambda do |result|
        result["violation_signature"] || result["status"]
      end
      property_matches = lambda do |result|
        return true unless property_sha256 && result.is_a?(Hash) && result.key?("property_sha256")

        result["property_sha256"] == property_sha256
      end
      evaluate_baseline = lambda do |candidate_actions, candidate_values|
        unless candidate_in_domain.call(candidate_actions, candidate_values)
          raise InvalidExplorationReport, "counterexample does not satisfy the initial state, domain, or preconditions"
        end

        result = safe_replay.call(replay, candidate_actions, candidate_values)
        unless %w[violation failed].include?(result["status"].to_s) && property_matches.call(result)
          raise InvalidExplorationReport, "counterexample replay did not report the same property violation"
        end

        result
      end
      evaluate_candidate = lambda do |candidate_actions, candidate_values|
        unless candidate_in_domain.call(candidate_actions, candidate_values)
          return { "result" => { "status" => "invalid_domain", "violation_signature" => "invalid_domain" },
                   "oracle_result" => nil, "in_domain" => false }
        end

        result = safe_replay.call(replay, candidate_actions, candidate_values)
        oracle_result = oracle_replay ? safe_replay.call(oracle_replay, candidate_actions, candidate_values) : nil
        { "result" => result, "oracle_result" => oracle_result, "in_domain" => true }
      end
      baseline = evaluate_baseline.call(actions, values)
      signature = baseline["violation_signature"]
      unless signature.is_a?(String) && !signature.strip.empty?
        raise InvalidExplorationReport, "counterexample replay must report a stable violation_signature"
      end
      if oracle_replay
        oracle_baseline = safe_replay.call(oracle_replay, actions, values)
        unless %w[violation failed].include?(oracle_baseline["status"].to_s) &&
               replay_signature.call(oracle_baseline) == signature && property_matches.call(oracle_baseline)
          raise InvalidExplorationReport, "independent oracle does not reproduce the same violation signature"
        end
      end
      attempts = []
      current_actions = copy_value(actions)
      current_values = copy_value(values)
      actions_removed = 0
      values_rewritten = 0
      budget_exhausted = false
      initial_state_digest = initial_state.nil? ? nil : canonical_sha256(initial_state)
      preconditions_digest = preconditions.nil? ? nil : canonical_sha256(preconditions)
      attempt_budget_available = lambda { attempts.length < max_attempts }
      accepts_candidate = lambda do |evaluation|
        result = evaluation.fetch("result")
        oracle_result = evaluation["oracle_result"]
        evaluation["in_domain"] &&
          %w[violation failed].include?(result["status"].to_s) &&
          replay_signature.call(result) == signature && property_matches.call(result) &&
          (oracle_result.nil? ||
            (%w[violation failed].include?(oracle_result["status"].to_s) &&
             replay_signature.call(oracle_result) == signature && property_matches.call(oracle_result)))
      end

      granularity = 2
      loop do
        break if budget_exhausted

        chunk = (current_actions.length.to_f / granularity).ceil
        reduced = false
        (0...current_actions.length).step(chunk) do |start|
          candidate = current_actions.each_with_index.filter_map do |action, index|
            action unless (start...[start + chunk, current_actions.length].min).include?(index)
          end
          next if candidate.empty?

          unless attempt_budget_available.call
            budget_exhausted = true
            break
          end
          evaluation = evaluate_candidate.call(candidate, current_values)
          result = evaluation.fetch("result")
          oracle_result = evaluation["oracle_result"]
          attempts << { "kind" => "actions", "actions" => candidate.length,
                        "in_domain" => evaluation["in_domain"],
                        "status" => result["status"],
                        "signature" => replay_signature.call(result),
                        "oracle_signature" => oracle_result && replay_signature.call(oracle_result),
                        "accepted" => accepts_candidate.call(evaluation) }
          next unless accepts_candidate.call(evaluation)

          actions_removed += current_actions.length - candidate.length
          current_actions = candidate
          granularity = [granularity - 1, 2].max
          reduced = true
          break
        end
        break if budget_exhausted
        next if reduced
        break if granularity >= current_actions.length

        granularity = [granularity * 2, current_actions.length].min
      end

      action_values_reduced = 0
      loop do
        break if budget_exhausted

        changed = false
        current_values.each do |key, value|
          next unless value.is_a?(Integer)

          candidates = [0, value / 2]
          candidates << value - 1 if value.positive?
          candidates << value + 1 if value.negative?
          candidates.uniq.each do |candidate|
            next if candidate == value

            candidate_values = current_values.merge(key => candidate)
            unless attempt_budget_available.call
              budget_exhausted = true
              break
            end
            evaluation = evaluate_candidate.call(current_actions, candidate_values)
            result = evaluation.fetch("result")
            oracle_result = evaluation["oracle_result"]
            attempts << { "kind" => "values", "value" => key, "candidate" => candidate,
                          "in_domain" => evaluation["in_domain"],
                          "status" => result["status"],
                          "signature" => replay_signature.call(result),
                          "oracle_signature" => oracle_result && replay_signature.call(oracle_result),
                          "accepted" => accepts_candidate.call(evaluation) }
            next unless accepts_candidate.call(evaluation)

            current_values = candidate_values
            values_rewritten += 1
            changed = true
            break
          end
          break if changed || budget_exhausted
        end
        break if changed || budget_exhausted

        current_actions.each_with_index do |action, action_index|
          action.keys.sort.each do |key|
            next if key == "type"

            counterexample_scalar_candidates(action[key]).each do |candidate|
              proposed = copy_value(action)
              proposed[key] = candidate
              next if proposed.eql?(action)

              candidate_actions = copy_value(current_actions)
              candidate_actions[action_index] = proposed
              unless attempt_budget_available.call
                budget_exhausted = true
                break
              end
              evaluation = evaluate_candidate.call(candidate_actions, current_values)
              result = evaluation.fetch("result")
              oracle_result = evaluation["oracle_result"]
              attempts << { "kind" => "action_values", "action_index" => action_index, "value" => key,
                            "candidate" => candidate, "in_domain" => evaluation["in_domain"],
                            "status" => result["status"],
                            "signature" => replay_signature.call(result),
                            "oracle_signature" => oracle_result && replay_signature.call(oracle_result),
                            "accepted" => accepts_candidate.call(evaluation) }
              next unless accepts_candidate.call(evaluation)

              current_actions = candidate_actions
              action_values_reduced += 1
              values_rewritten += 1
              changed = true
              break
            end
            break if changed || budget_exhausted
          end
          break if changed || budget_exhausted
        end
        break unless changed
      end
      final = evaluate_baseline.call(current_actions, current_values)
      unless replay_signature.call(final) == signature && property_matches.call(final)
        raise InvalidExplorationReport, "minimized counterexample no longer reproduces the original violation"
      end
      oracle_final = oracle_replay ? safe_replay.call(oracle_replay, current_actions, current_values) : nil
      if oracle_replay && !(%w[violation failed].include?(oracle_final["status"].to_s) &&
                              replay_signature.call(oracle_final) == signature && property_matches.call(oracle_final))
        raise InvalidExplorationReport, "minimized counterexample no longer reproduces on the independent oracle"
      end
      replay_document = final.merge("status" => "reproduced", "observed_status" => final["status"])
      replay_document["property_sha256"] = property_sha256 if property_sha256
      replay_document["oracle"] = oracle_final if oracle_final
      claims_any_reduction = actions_removed.positive? || values_rewritten.positive?
      unexplored = [
        "action sequences longer than the supplied #{actions.length} action(s)",
        "input values outside the recorded domain, initial_state, and preconditions",
        "candidate actions and value reductions not proposed by the deterministic deletion/reduction order",
        "all traces and input assignments other than the supplied counterexample and evaluated candidates; no exhaustive state-space search was run"
      ]
      unexplored << "candidates after the max_attempts=#{max_attempts} exploration bound was exhausted" if budget_exhausted
      {
        "schema_version" => 2,
        "kind" => "rails_formal_counterexample_minimization",
        "status" => budget_exhausted ? "incomplete" : "minimized",
        "seed" => seed,
        "property_sha256" => property_sha256,
        "initial_state" => initial_state,
        "initial_state_sha256" => initial_state_digest,
        "preconditions_sha256" => preconditions_digest,
        "actions" => current_actions,
        "values" => current_values,
        "minimized" => !budget_exhausted,
        "replay_status" => "reproduced",
        "minimization" => {
          "actions_removed" => actions_removed,
          "action_values_reduced" => action_values_reduced,
          "values_rewritten" => values_rewritten,
          "reverified" => true,
          "signature" => signature,
          "oracle_reverified" => !oracle_replay.nil?,
          "reduced" => claims_any_reduction,
          "budget_exhausted" => budget_exhausted
        },
        "search" => {
          "bounds" => {
            "max_attempts" => max_attempts,
            "max_actions" => actions.length,
            "domain" => domain
          },
          "executed_attempts" => attempts.length,
          "termination" => budget_exhausted ? "attempt_budget_exhausted" : "local_minimum",
          "exhausted_within_defined_search" => !budget_exhausted,
          "unexplored" => unexplored,
          "claims" => {
            "local_search_only" => true,
            "exhaustive_state_space" => false,
            "proof_of_all_states" => false
          }
        },
        "attempts" => attempts,
        "replay" => replay_document,
        "limitations" => [
          "Minimality is relative to the candidate generators, exploration bound, and replay oracle.",
          "Values are only reduced when the caller's replay and the independent oracle still report the same violation signature.",
          "A budget-exhausted result is incomplete and never claims a local minimum."
        ]
      }
    end

    # Registration, reproduction, and promotion of an exploration oracle or
    # counterexample. Nothing is promoted unless its replay actually reproduces
    # the recorded expected status and its hashes still match the artifact.
    class ExplorationOracleRegistry
      class RegistrationError < ArgumentError; end

      attr_reader :root

      def initialize(root: Dir.pwd)
        @root = File.expand_path(root)
      end

      def register(document = nil, require_binding: false, **options)
        document = options if document.nil? && !options.empty?
        raise RegistrationError, "registration must be an object" unless document.is_a?(Hash)
        %w[name kind property_sha256 model_sha256].each do |key|
          raise RegistrationError, "registration.#{key} is required" unless document[key].is_a?(String)
        end
        raise RegistrationError, "registration.name is required" unless document["name"].is_a?(String) && !document["name"].empty?
        raise RegistrationError, "registration.kind must be violation or safe" unless %w[violation safe].include?(document["kind"])
        %w[property_sha256 model_sha256].each do |key|
          raise RegistrationError, "registration.#{key} must be a sha256" unless document[key].to_s.match?(/\A[0-9a-f]{64}\z/)
        end
        replay = document["replay"]
        raise RegistrationError, "registration.replay must be an object" unless replay.is_a?(Hash)
        command = replay["command"]
        raise RegistrationError, "registration.replay.command must be a nonempty argv array" unless command.is_a?(Array) && !command.empty? && command.all? { |item| item.is_a?(String) }
        expected = replay.fetch("expected_status", document["kind"] == "violation" ? "failed" : "passed")
        raise RegistrationError, "unsupported expected_status #{expected.inspect}" unless %w[passed failed violation safe].include?(expected)
        artifact = document["artifact"]
        unless artifact.nil? || VerificationPortfolio.artifact_valid?(artifact, root)
          raise RegistrationError, "registration.artifact is missing or stale"
        end

        problems = []
        target = document["target"]
        target_digest = nil
        if target.is_a?(Hash)
          if target["path"].is_a?(String) && target["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
            absolute = File.expand_path(target["path"], root)
            if absolute.start_with?("#{root}/") && File.file?(absolute)
              target_digest = Digest::SHA256.file(absolute).hexdigest
              problems << "registration.target digest does not match the checked-in target" unless target_digest == target["sha256"]
            else
              problems << "registration.target is missing or outside the repository"
            end
          else
            problems << "registration.target needs path and sha256"
          end
        elsif require_binding
          problems << "registration.target (target code or artifact) is required"
        end
        input_spec = document["input_spec"]
        if input_spec.is_a?(Hash)
          if input_spec["path"].is_a?(String) && input_spec["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
            absolute = File.expand_path(input_spec["path"], root)
            if absolute.start_with?("#{root}/") && File.file?(absolute)
              problems << "registration.input_spec digest does not match the checked-in input spec" unless Digest::SHA256.file(absolute).hexdigest == input_spec["sha256"]
            else
              problems << "registration.input_spec is missing or outside the repository"
            end
          else
            problems << "registration.input_spec needs path and sha256"
          end
        elsif require_binding
          problems << "registration.input_spec is required"
        end
        if require_binding
          environment = document["environment"]
          unless environment.is_a?(Hash) && environment["runner"].is_a?(String) && !environment["runner"].strip.empty?
            problems << "registration.environment.runner is required"
          end
          problems << "registration.seed is required" unless document.key?("seed")
        end
        expectation = document["independent_expectation"]
        if expectation.nil? && require_binding
          problems << "registration.independent_expectation is required"
        end
        measured = document["measured"]
        if measured.nil? && require_binding
          problems << "registration.measured is required"
        end
        if document["kind"] == "violation" && document["counterexample"]
          begin
            VerificationPortfolio.validate_counterexample!(document["counterexample"])
          rescue InvalidExplorationReport => error
            problems << "registration.counterexample is invalid: #{error.message}"
          end
        end
        raise RegistrationError, problems.join("; ") unless problems.empty?

        {
          "schema_version" => 2,
          "kind" => "rails_formal_exploration_oracle",
          "status" => "registered",
          "name" => document["name"],
          "oracle_kind" => document["kind"],
          "property_sha256" => document["property_sha256"],
          "model_sha256" => document["model_sha256"],
          "target" => target,
          "target_sha256" => target_digest,
          "input_spec" => input_spec,
          "input_sha256" => input_spec.is_a?(Hash) ? input_spec["sha256"] : nil,
          "environment" => document["environment"],
          "seed" => document["seed"],
          "independent_expectation" => expectation,
          "independent_expectation_sha256" => expectation.nil? ? nil : VerificationPortfolio.canonical_sha256(expectation),
          "measured" => measured,
          "counterexample" => document["counterexample"],
          "binding_complete" => target.is_a?(Hash) && input_spec.is_a?(Hash) &&
            document["environment"].is_a?(Hash) && document.key?("seed") &&
            !expectation.nil? && !measured.nil?,
          "binding_sha256" => VerificationPortfolio.canonical_sha256(
            {
              "target" => target, "input_spec" => input_spec, "environment" => document["environment"],
              "seed" => document["seed"], "independent_expectation" => expectation,
              "command" => command, "property_sha256" => document["property_sha256"],
              "model_sha256" => document["model_sha256"]
            }
          ),
          "replay" => replay.merge("expected_status" => expected),
          "artifact" => artifact
        }
      end

      def reproduce(registration, timeout_seconds: 30)
        raise RegistrationError, "registration must be registered first" unless registration.is_a?(Hash) && registration["replay"].is_a?(Hash)

        command = registration.dig("replay", "command")
        expected = registration.dig("replay", "expected_status")
        started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
        stdout = ""
        stderr = ""
        status = nil
        timed_out = false
        begin
          Open3.popen3(*command, chdir: root) do |stdin, out, err, wait|
            stdin.close
            readers = [Thread.new { stdout = out.read }, Thread.new { stderr = err.read }]
            begin
              Timeout.timeout(timeout_seconds) do
                status = wait.value.exitstatus
                readers.each(&:join)
              end
            rescue Timeout::Error
              timed_out = true
              terminate_process(wait)
              readers.each { |reader| reader.join(1); reader.kill if reader.alive?; reader.join }
            end
          end
        rescue Errno::ENOENT => error
          return { "status" => "error", "reason" => error.message,
                   "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
                   "stderr_sha256" => Digest::SHA256.hexdigest(stderr) }
        end
        duration = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
        if timed_out
          return { "status" => "timeout", "expected_status" => expected, "duration_seconds" => duration.round(3),
                   "command" => command, "environment" => environment_evidence }
        end
        observed = status.to_i.zero? ? "passed" : "failed"
        reproduced = case expected
        when "passed", "safe" then observed == "passed"
        when "failed", "violation" then observed == "failed"
        else false
        end
        output = "#{stdout}#{stderr}"
        directory = File.join(root, ".rails-formal/oracle-registry")
        FileUtils.mkdir_p(directory)
        log = File.join(directory, "#{registration.fetch('name', 'oracle').gsub(/[^A-Za-z0-9_.-]/, '_')}_#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}.log")
        File.binwrite(log, output)
        artifact = { "path" => log.sub("#{root}/", "").tr("\\", "/"),
                     "sha256" => Digest::SHA256.file(log).hexdigest }
        {
          "status" => reproduced ? "reproduced" : "mismatch",
          "expected_status" => expected,
          "observed_status" => observed,
          "exit_status" => status,
          "duration_seconds" => duration.round(3),
          "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
          "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
          "output_sha256" => Digest::SHA256.hexdigest(output),
          "artifact" => artifact,
          "command" => command,
          "seed" => registration["seed"],
          "target_sha256" => registration["target_sha256"],
          "input_sha256" => registration["input_sha256"],
          "environment" => environment_evidence,
          "measured" => registration["measured"],
          "independent_expectation_sha256" => registration["independent_expectation_sha256"]
        }
      end

      def environment_evidence
        {
          "platform" => RUBY_PLATFORM, "ruby" => RUBY_VERSION,
          "runner" => "local_process", "cwd" => root
        }
      end

      # #37 R4. Replays a promoted regression asset and re-checks its target,
      # input, replay command, and expected status. A changed target or stale
      # artifact makes the asset unverified rather than silently reusable.
      def verify_asset(path, timeout_seconds: 30)
        absolute = File.expand_path(path, root)
        raise RegistrationError, "asset is outside the repository" unless absolute.start_with?("#{root}/")
        raise RegistrationError, "asset does not exist: #{path}" unless File.file?(absolute)

        asset = JSON.parse(File.read(absolute, encoding: "utf-8"))
        raise RegistrationError, "asset has an unexpected kind" unless asset["kind"] == "rails_formal_exploration_oracle"
        problems = []
        target = asset["target"]
        if target.is_a?(Hash)
          target_path = File.expand_path(target["path"], root)
          digest = File.file?(target_path) ? Digest::SHA256.file(target_path).hexdigest : nil
          problems << "target changed or is missing" unless digest == target["sha256"]
        elsif asset["binding_complete"] == true
          problems << "bound asset has no target"
        end
        input_spec = asset["input_spec"]
        if input_spec.is_a?(Hash)
          input_path = File.expand_path(input_spec["path"], root)
          digest = File.file?(input_path) ? Digest::SHA256.file(input_path).hexdigest : nil
          problems << "input spec changed or is missing" unless digest == input_spec["sha256"]
        end
        reproduction = problems.empty? ? reproduce(asset, timeout_seconds: timeout_seconds) : nil
        if reproduction && reproduction["status"] != "reproduced"
          problems << "replay did not reproduce the recorded status: #{reproduction['status']}"
        end
        {
          "schema_version" => 1, "kind" => "rails_formal_oracle_asset_verification",
          "path" => path, "sha256" => Digest::SHA256.file(absolute).hexdigest,
          "status" => problems.empty? ? "verified" : "failed",
          "problems" => problems, "reproduction" => reproduction
        }
      rescue JSON::ParserError => error
        { "schema_version" => 1, "kind" => "rails_formal_oracle_asset_verification",
          "path" => path, "status" => "failed", "problems" => ["asset JSON is invalid: #{error.message}"] }
      end

      def promote(registration, fixture_path:, timeout_seconds: 30, force: false)
        reproduction = reproduce(registration, timeout_seconds: timeout_seconds)
        unless reproduction.fetch("status") == "reproduced"
          return { "schema_version" => 2, "kind" => "rails_formal_oracle_promotion",
                   "status" => "refused", "reproduction" => reproduction,
                   "reason" => "replay did not reproduce the expected status" }
        end
        absolute = File.expand_path(fixture_path, root)
        unless absolute.start_with?("#{root}/")
          raise RegistrationError, "promotion path is outside the repository"
        end
        if File.exist?(absolute) && !force
          return { "schema_version" => 2, "kind" => "rails_formal_oracle_promotion",
                   "status" => "refused", "reproduction" => reproduction, "reason" => "fixture already exists" }
        end
        asset = registration.merge(
          "promotion" => reproduction, "fixture_path" => fixture_path,
          "replayable" => true, "promoted_at" => Time.now.utc.iso8601
        )
        FileUtils.mkdir_p(File.dirname(absolute))
        File.write(absolute, JSON.pretty_generate(asset) + "\n")
        verified = verify_asset(fixture_path, timeout_seconds: timeout_seconds)
        { "schema_version" => 2, "kind" => "rails_formal_oracle_promotion",
          "status" => verified.fetch("status") == "verified" ? "promoted" : "unverified",
          "path" => fixture_path,
          "sha256" => Digest::SHA256.file(absolute).hexdigest, "reproduction" => reproduction,
          "verification" => verified }
      end

      def terminate_process(wait)
        if Gem.win_platform?
          system("taskkill", "/PID", wait.pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
          wait.join
        else
          Process.kill("TERM", -wait.pid) rescue nil
          wait.join(0.25)
          Process.kill("KILL", -wait.pid) rescue nil
          wait.join
        end
      end
    end

    # ---------------------------------------------------------------------
    # #38 Mutation testing across independent methods
    # ---------------------------------------------------------------------
    class MutationRunner
      ADAPTERS = %w[minitest rspec pbt_json quint lean generic].freeze
      FAILURE_CLASSIFICATIONS = %w[assertion_failure property_failure proof_failure].freeze

      attr_reader :root

      def initialize(root)
        @root = File.expand_path(root)
      end

      def run(mutant, methods:, timeout_seconds: 60)
        validate_mutant!(mutant)
        raise MutationError, "methods must be a nonempty object" unless methods.is_a?(Hash) && !methods.empty?
        raise MutationError, "timeout_seconds must be positive" unless timeout_seconds.is_a?(Numeric) && timeout_seconds.positive?

        edits = mutant_edits(mutant)
        originals = {}
        edits.each do |edit|
          path = File.expand_path(edit.fetch("file"), root)
          raise MutationError, "mutant target is outside the repository" unless path.start_with?("#{root}/")
          raise MutationError, "mutant target does not exist: #{edit.fetch('file')}" unless File.file?(path)
          originals[path] = File.binread(path)
        end
        specs = methods.to_h { |name, spec| [name, normalize_method(spec)] }
        target = target_evidence(mutant, edits, originals)
        baselines = specs.to_h do |name, spec|
          [name, run_method(spec, timeout_seconds: timeout_seconds, baseline: true)]
        end
        invalid = baselines.reject { |_name, result| result.fetch("classification") == "passed" }
        unless invalid.empty?
          return {
            "schema_version" => 3,
            "kind" => "rails_formal_mutation_result",
            "mutant" => mutant,
            "commit" => current_commit,
            "target" => target,
            "scope" => scope_for(mutant, specs, timeout_seconds),
            "baseline" => baselines,
            "methods" => {},
            "counts" => counts_for({}),
            "applied" => false,
            "status" => "invalid_baseline",
            "limitations" => [
              "A method that fails, times out, or cannot be structurally parsed before mutation cannot kill a mutant; its result is not counted.",
              "Timeout, spawn error, signal, configuration error, and missing tool are recorded as unknown/error/invalid, never as killed."
            ]
          }
        end

        mutated = originals.to_h { |path, text| [path, text.dup.force_encoding(Encoding::UTF_8)] }
        edits.each do |edit|
          path = File.expand_path(edit.fetch("file"), root)
          mutated[path] = apply(mutated.fetch(path), edit)
        end
        results = {}
        begin
          mutated.each { |path, text| File.binwrite(path, text) }
          mutated.each do |path, text|
            raise MutationError, "mutant was not applied to #{path}" unless File.binread(path) == text
          end
          specs.each do |name, spec|
            results[name] = run_method(spec, timeout_seconds: timeout_seconds)
          end
        ensure
          originals.each { |path, text| File.binwrite(path, text) }
        end
        status = if results.values.all? { |value| value.fetch("classification") == "killed" }
          "all_killed"
        elsif results.values.any? { |value| %w[invalid error unknown].include?(value.fetch("classification")) }
          "incomplete"
        else
          "survivors"
        end
        mutant_digest = Digest::SHA256.hexdigest(
          JSON.generate(VerificationPortfolio.canonical_value(mutated.transform_keys { |path| path.sub("#{root}/", "").tr("\\", "/") }))
        )
        {
          "schema_version" => 3,
          "kind" => "rails_formal_mutation_result",
          "mutant" => mutant,
          "mutant_sha256" => mutant_digest,
          "target" => target.merge("mutant_sha256" => mutant_digest,
                                   "files" => target.fetch("files").map do |file|
                                     file.merge("mutant_sha256" => Digest::SHA256.hexdigest(mutated.fetch(File.expand_path(file.fetch("path"), root))))
                                   end),
          "commit" => current_commit,
          "scope" => scope_for(mutant, specs, timeout_seconds),
          "baseline" => baselines,
          "methods" => results,
          "counts" => counts_for(results),
          "applied" => true,
          "status" => status,
          "limitations" => [
            "A survived mutant may be equivalent; equivalence is not inferred from a passing test alone.",
            "Timeout, spawn error, signal, configuration error, and unknown nonzero exits are recorded as unknown/error, never as killed.",
            "Only assertion, property, model-invariant, and proof-obligation failures count as killed.",
            "The mutated files are restored in an ensure block; this runner is not safe for concurrent mutation of the same file."
          ]
        }
      end

      def mutant_edits(mutant)
        if mutant["edits"]
          edits = mutant["edits"]
          raise MutationError, "mutant.edits must be a nonempty array" unless edits.is_a?(Array) && !edits.empty?

          edits.map do |edit|
            raise MutationError, "mutant edit must be an object" unless edit.is_a?(Hash)
            %w[file from to].each do |key|
              value = edit[key]
              raise MutationError, "mutant edit #{key} must be a nonempty string" unless value.is_a?(String) && !value.strip.empty?
            end
            {
              "file" => edit["file"], "from" => edit["from"], "to" => edit["to"],
              "occurrences" => edit.fetch("occurrences", 1)
            }
          end
        else
          [{
            "file" => mutant.fetch("file"), "from" => mutant.fetch("from"), "to" => mutant.fetch("to"),
            "occurrences" => mutant.fetch("occurrences", 1)
          }]
        end
      end

      def target_evidence(mutant, edits, originals)
        files = edits.map do |edit|
          path = File.expand_path(edit.fetch("file"), root)
          {
            "path" => edit.fetch("file"),
            "original_sha256" => Digest::SHA256.hexdigest(originals.fetch(path)),
            "from" => edit["from"], "to" => edit["to"], "occurrences" => edit["occurrences"]
          }
        end
        {
          "path" => files.length == 1 ? files.first.fetch("path") : nil,
          "original_sha256" => files.length == 1 ? files.first.fetch("original_sha256") : nil,
          "files" => files,
          "diff" => {
            "from" => mutant["from"], "to" => mutant["to"],
            "occurrences" => mutant.fetch("occurrences", 1),
            "edits" => files.map { |file| file.slice("path", "from", "to", "occurrences") }
          }
        }
      end

      def apply(original, mutant)
        text = original.dup.force_encoding(Encoding::UTF_8)
        from = mutant.fetch("from")
        to = mutant.fetch("to")
        occurrences = text.scan(from).length
        expected = mutant.fetch("occurrences", 1)
        raise MutationError, "mutant `from` occurs #{occurrences} times, expected #{expected}" unless occurrences == expected

        mutated = text.sub(from, to)
        raise MutationError, "mutant did not change the target text" if mutated == text

        mutated
      end

      def validate_mutant!(mutant)
        raise MutationError, "mutant must be an object" unless mutant.is_a?(Hash)
        raise MutationError, "mutant.id must be a nonempty string" unless mutant["id"].is_a?(String) && !mutant["id"].strip.empty?
        if mutant["edits"]
          raise MutationError, "mutant.edits must be a nonempty array" unless mutant["edits"].is_a?(Array) && !mutant["edits"].empty?
          mutant["edits"].each_with_index do |edit, index|
            raise MutationError, "mutant edit #{index} must be an object" unless edit.is_a?(Hash)
            %w[file from to].each do |key|
              value = edit[key]
              raise MutationError, "mutant edit #{index}.#{key} must be a nonempty string" unless value.is_a?(String) && !value.strip.empty?
            end
            if edit.key?("occurrences") && !(edit["occurrences"].is_a?(Integer) && edit["occurrences"].positive?)
              raise MutationError, "mutant edit #{index}.occurrences must be a positive integer"
            end
          end
        else
          %w[file from to].each do |key|
            value = mutant[key]
            raise MutationError, "mutant.#{key} must be a nonempty string" unless value.is_a?(String) && !value.strip.empty?
          end
        end
        allowed = %w[authorization boundary computation state transition transaction converter]
        raise MutationError, "unknown mutant kind #{mutant['kind'].inspect}" unless allowed.include?(mutant["kind"])
      end

      def normalize_method(spec)
        command = case spec
        when Array then spec
        when Hash then spec["command"] || spec["argv"]
        end
        raise MutationError, "method command must be a nonempty argv array" unless command.is_a?(Array) && !command.empty? &&
                                                                             command.all? { |item| item.is_a?(String) }

        adapter = (spec.is_a?(Hash) && spec["adapter"]) || infer_adapter(command)
        raise MutationError, "unknown mutation adapter #{adapter.inspect}" unless ADAPTERS.include?(adapter.to_s)

        {
          "command" => command, "adapter" => adapter.to_s,
          "tool_version" => (spec.is_a?(Hash) && spec["tool_version"]) || detect_tool_version(adapter.to_s, command)
        }
      end

      def detect_tool_version(adapter, command)
        return "ruby #{RUBY_VERSION}" if %w[minitest rspec pbt_json].include?(adapter)
        return "generic ruby #{RUBY_VERSION}" if adapter == "generic" && command.first.to_s.match?(/ruby/i)

        @tool_versions ||= {}
        executable = command.first.to_s
        @tool_versions[executable] ||= begin
          stdout, _stderr, status = Open3.capture3(executable, "--version")
          status.success? ? stdout.to_s.dup.force_encoding(Encoding::UTF_8).scrub.strip.lines.first.to_s.strip : "unknown"
        rescue SystemCallError
          "unknown"
        end
      end

      def infer_adapter(command)
        joined = command.join(" ").downcase
        return "rspec" if joined.match?(/\brspec\b/)
        return "quint" if joined.match?(/(?:^|[\\\/\s])quint(?:\.cmd|\.exe)?(?:\s|$)/)
        return "lean" if joined.match?(/(?:^|[\\\/\s])lean(?:\.exe)?(?:\s|$)/) || joined.include?("lake env lean")
        return "pbt_json" if joined.match?(/generated_test|property_test|pbt/)
        return "minitest" if joined.include?("minitest")

        "generic"
      end

      def run_method(spec, timeout_seconds: 60, baseline: false)
        argv = spec.fetch("command").dup
        adapter = spec.fetch("adapter")
        argv, quint_server_port = VerificationPortfolio.__send__(:with_quint_server_endpoint, argv) if adapter == "quint"
        started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
        stdout = (+"").force_encoding(Encoding::UTF_8)
        stderr = (+"").force_encoding(Encoding::UTF_8)
        status = nil
        spawn_options = { chdir: root }
        spawn_options[:pgroup] = true unless Gem.win_platform?
        timed_out = false
        termination = nil
        signal = nil
        # Block-form popen3 unconditionally joins the child, even after a timeout.
        stdin, out, err, wait = Open3.popen3(*argv, **spawn_options)
        readers = []
        begin
          stdin.close
          [[out, stdout], [err, stderr]].each do |stream, buffer|
            stream.set_encoding(Encoding::UTF_8, Encoding::UTF_8, invalid: :replace, undef: :replace)
            readers << Thread.new do
              buffer << stream.read
            rescue IOError, SystemCallError
              raise unless timed_out
            end
          end
          readers.each { |reader| reader.report_on_exception = false }
          Timeout.timeout(timeout_seconds) do
            status = wait.value.exitstatus
            signal = wait.value.termsig
            readers.each(&:join)
          end
        rescue Timeout::Error
          timed_out = true
          termination = terminate_mutation_process(wait.pid, wait)
        ensure
          [stdin, out, err].each { |stream| stream.close unless stream.closed? }
          readers.each { |reader| reader.kill if reader.alive? }
          readers.each { |reader| reader.join(0.25) }
        end
        duration = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
        server_shutdown = VerificationPortfolio.__send__(:wait_for_quint_server_shutdown, quint_server_port) if quint_server_port
        stdout = stdout.dup.force_encoding(Encoding::UTF_8).scrub
        stderr = stderr.dup.force_encoding(Encoding::UTF_8).scrub
        base = {
          "adapter" => adapter, "command" => argv, "exit_status" => status, "signal" => signal,
          "duration_seconds" => duration.round(3), "stdout" => stdout, "stderr" => stderr,
          "server_endpoint" => quint_server_port, "server_shutdown" => server_shutdown,
          "stdout_sha256" => Digest::SHA256.hexdigest(stdout), "stderr_sha256" => Digest::SHA256.hexdigest(stderr)
        }
        if quint_server_port && !server_shutdown
          return base.merge("classification" => "error", "reason" => "Quint left its isolated Apalache server running",
                            "structured" => { "server_shutdown" => false })
        end
        if timed_out
          return base.merge("classification" => "unknown", "reason" => "timeout",
                            "structured" => { "timed_out" => true, "termination" => termination })
        end

        classification, reason, structured = classify_result(adapter, status, signal, stdout, stderr, baseline: baseline)
        if FAILURE_CLASSIFICATIONS.include?(classification)
          structured = structured.merge("failure_kind" => classification)
          classification = baseline ? "failed" : "killed"
        elsif !baseline && classification == "passed"
          classification = "survived"
        end
        base.merge("classification" => classification, "reason" => reason, "structured" => structured).compact
      rescue Errno::ENOENT, Errno::EACCES, SystemCallError => error
        {
          "adapter" => adapter, "command" => argv, "classification" => "error", "reason" => error.message,
          "stdout" => "", "stderr" => "", "stdout_sha256" => Digest::SHA256.hexdigest(""),
          "stderr_sha256" => Digest::SHA256.hexdigest(""), "structured" => { "spawn_error" => true }
        }
      end

      # Classify a verifier result by its structured report, not by a nonzero
      # exit status alone. `killed` is produced only after the mutant run
      # reports an assertion, property, invariant, or proof failure; baseline
      # runs use the same parser and must be `passed`.
      def classify_result(adapter, status, signal, stdout, stderr, baseline:)
        return ["error", "signal #{signal}", { "signal" => signal }] if signal

        text = "#{stdout}\n#{stderr}"
        case adapter
        when "minitest" then classify_minitest(text, status, baseline)
        when "rspec" then classify_rspec(text, status, baseline)
        when "pbt_json" then classify_pbt_json(text, status, baseline)
        when "quint" then classify_quint(text, status, baseline)
        when "lean" then classify_lean(text, status, baseline)
        else classify_generic(text, status, baseline)
        end
      end

      def classify_minitest(text, status, baseline)
        summary = text.match(/(\d+) runs?, (\d+) assertions?, (\d+) failures?, (\d+) errors?, (\d+) skips?/)
        unless summary
          return ["invalid", "minitest result summary is missing", {}]
        end
        runs, assertions, failures, errors, skips = summary.captures.map(&:to_i)
        structured = { "runs" => runs, "assertions" => assertions, "failures" => failures,
                       "errors" => errors, "skips" => skips }
        if text.match?(/SyntaxError|LoadError|NameError: uninitialized constant|cannot load such file/i) && runs.zero?
          return ["invalid", "minitest could not load the test", structured]
        elsif runs.zero?
          return ["invalid", "no tests executed", structured]
        elsif failures.positive? && status.to_i.zero?
          return ["invalid", "minitest reported failures but exited successfully", structured]
        elsif failures.positive?
          return ["assertion_failure", "minitest assertion failure", structured]
        elsif errors.positive? && status.to_i.zero?
          return ["invalid", "minitest reported errors but exited successfully", structured]
        elsif errors.positive?
          return ["error", "minitest test error", structured]
        elsif skips >= runs
          return ["invalid", "all tests skipped", structured]
        elsif status.to_i.zero?
          return ["passed", nil, structured]
        end
        ["error", "minitest exited nonzero without a reported failure", structured]
      end

      def classify_rspec(text, status, baseline)
        summary = text.match(/(\d+) examples?, (\d+) failures?(?:, (\d+) pending)?/)
        unless summary
          return ["invalid", "rspec result summary is missing", {}]
        end
        examples = summary[1].to_i
        failures = summary[2].to_i
        pending = summary[3].to_i
        structured = { "examples" => examples, "failures" => failures, "pending" => pending }
        if examples.zero?
          return ["invalid", "no examples executed", structured]
        elsif failures.positive? && status.to_i.zero?
          return ["invalid", "rspec reported failures but exited successfully", structured]
        elsif failures.positive?
          return ["assertion_failure", "rspec example failure", structured]
        elsif pending >= examples
          return ["invalid", "all examples pending", structured]
        elsif status.to_i.zero?
          return ["passed", nil, structured]
        end
        ["error", "rspec exited nonzero without a reported failure", structured]
      end

      def classify_pbt_json(text, status, baseline)
        document = begin
          JSON.parse(text[text.index("{")..].to_s)
        rescue JSON::ParserError, TypeError
          nil
        end
        return ["invalid", "property-test JSON report is missing", {}] unless document.is_a?(Hash)

        failures = Array(document["failures"])
        structured = { "status" => document["status"], "failures" => failures.length,
                       "tested" => document["tested"], "diagnosis" => document["diagnosis"] }
        if document["status"] == "passed" && failures.empty? && document["tested"].to_i.positive? &&
           status.to_i.zero?
          return ["passed", nil, structured]
        elsif document["status"] == "failed" && failures.any? && status.to_i != 0
          return ["property_failure", "property test reported a counterexample", structured]
        elsif document["status"] == "failed" && failures.any?
          return ["invalid", "property test reported failures but exited successfully", structured]
        elsif %w[incomplete unsupported].include?(document["status"])
          return ["invalid", "property test was incomplete: #{document['diagnosis']}", structured]
        end
        ["unknown", "property-test report does not establish a pass or failure", structured]
      end

      def classify_quint(text, status, baseline)
        structured = {
          "violation" => text.match?(/\[violation\] Found an issue|Invariant .* is violated/i),
          "ok" => text.match?(/\[ok\] No violation found/i)
        }
        if structured["violation"]
          return ["property_failure", "model checker found an invariant violation", structured]
        elsif structured["ok"] && status.to_i.zero?
          return ["passed", nil, structured]
        elsif text.match?(/SyntaxError|parse error|NameError|unknown module|cannot load such file/i)
          return ["invalid", "Quint input or configuration error", structured]
        end
        ["unknown", "Quint output does not establish a pass or violation", structured]
      end

      def classify_lean(text, status, baseline)
        structured = {
          "sorry" => text.match?(/declaration uses 'sorry'|declaration uses "sorry"/i),
          "unsolved" => text.match?(/unsolved goals|failed to prove|tactic .* failed|error:.*(?:omega|linarith|simp|norm_num|counterexample)/i)
        }
        if status.to_i.zero? && !text.match?(/error:/)
          return ["passed", nil, structured]
        elsif structured["sorry"] || structured["unsolved"]
          return ["proof_failure", "Lean proof obligation failed", structured]
        elsif text.match?(/error:/) && text.match?(/syntax error|unknown identifier|unexpected token|invalid syntax/i)
          return ["invalid", "Lean input or configuration error", structured]
        elsif text.match?(/error:/)
          return ["error", "Lean elaboration error", structured]
        end
        ["unknown", "Lean output does not establish a proof or a proof failure", structured]
      end

      def classify_generic(text, status, baseline)
        return [baseline ? "passed" : "survived", nil, {}] if status.to_i.zero?

        if text.match?(/(?:SyntaxError|LoadError|NameError|NoMethodError|cannot load such file|configuration error|unknown command)/i)
          ["invalid", "tool/config/load failure", {}]
        elsif baseline
          ["failed", "baseline command exited #{status}", {}]
        else
          ["unknown", "nonzero exit without a structured failure; not counted as killed", {}]
        end
      end

      def scope_for(mutant, specs, timeout_seconds)
        files = if mutant["edits"].is_a?(Array)
          mutant["edits"].map { |edit| edit["file"] }
        else
          [mutant.fetch("file")]
        end
        {
          "file" => files.length == 1 ? files.first : nil, "files" => files,
          "kind" => mutant.fetch("kind"),
          "methods" => specs.keys,
          "adapters" => specs.transform_values { |spec| spec.fetch("adapter") },
          "tool_versions" => specs.transform_values { |spec| spec.fetch("tool_version") },
          "timeout_seconds" => timeout_seconds
        }
      end

      def counts_for(results)
        values = results.values.map { |result| result.fetch("classification") }
        excluded = results.select { |_name, result| %w[invalid error unknown unexecuted].include?(result.fetch("classification")) }
        {
          "denominator" => results.length,
          "methods" => results.length, "killed" => values.count("killed"),
          "survived" => values.count("survived"),
          "error" => values.count("error"),
          "timeout" => results.count { |_name, result| result.fetch("classification") == "unknown" && result["reason"] == "timeout" },
          "unknown" => values.count("unknown"),
          "invalid" => values.count("invalid"),
          "unexecuted" => values.count("unexecuted"),
          "excluded" => excluded.length,
          "exclusions" => excluded.to_h { |name, result| [name, result.fetch("reason", result.fetch("classification"))] }
        }
      end

      def current_commit
        output, status = Open3.capture2e(CheckoutGit::ENVIRONMENT, "git", "rev-parse", "HEAD", chdir: root)
        status.success? ? output.strip : "unknown"
      rescue SystemCallError
        "unknown"
      end

      def terminate_mutation_process(pid, wait_thread)
        if Gem.win_platform?
          return "already_exited" if wait_thread.join(0)

          begin
            helper = Process.spawn("taskkill", "/PID", pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
            helper_wait = Process.detach(helper)
            unless helper_wait.join(10)
              Process.kill("KILL", helper)
              helper_wait.join(1)
            end
          rescue Errno::ENOENT, Errno::EACCES, Errno::EPERM, Errno::ESRCH
            # A restricted host may still allow termination of our direct child.
          end
          Process.kill("KILL", pid) unless wait_thread.join(0)
        else
          begin
            Process.kill("TERM", -pid)
          rescue Errno::ESRCH
            return "already_exited"
          end
          wait_thread.join(0.25)
          Process.kill("KILL", -pid)
        end
        wait_thread.join(1) ? "terminated" : "termination_unconfirmed"
      rescue Errno::ESRCH
        "already_exited"
      rescue Errno::EPERM, Errno::EACCES
        "permission_denied"
      end
    end

    MUTATION_KINDS = %w[authorization boundary computation state transition transaction converter].freeze
    REQUIRED_MUTATION_KINDS = %w[authorization boundary state transition transaction converter].freeze

    # Expand a mutation catalog and report missing mutation kinds. The catalog
    # is data so the same mutant set can be run against normal tests, PBT,
    # model checks, and any independent oracle.
    class MutationCatalog
      class CatalogError < ArgumentError; end

      def self.expand(document)
        raise CatalogError, "catalog must be an object" unless document.is_a?(Hash)
        mutants = Array(document["mutants"])
        mutants += Array(document["generated"])
        operators = Array(document["operators"])
        mutants = mutants + operators.flat_map { |operator| expand_operator(operator) }
        raise CatalogError, "catalog must contain at least one mutant" if mutants.empty?
        mutants.each { |mutant| validate_mutant!(mutant) }
        ids = mutants.map { |mutant| mutant.fetch("id") }
        duplicate_ids = ids.tally.select { |_id, count| count > 1 }.keys
        raise CatalogError, "duplicate mutant ids: #{duplicate_ids.join(', ')}" unless duplicate_ids.empty?

        signatures = {}
        duplicates = []
        mutants.each do |mutant|
          signature = signature_for(mutant)
          if signatures.key?(signature)
            duplicates << { "mutant" => mutant.fetch("id"), "duplicate_of" => signatures.fetch(signature) }
          else
            signatures[signature] = mutant.fetch("id")
          end
        end
        raise CatalogError, "duplicate mutation signatures: #{duplicates.map { |item| "#{item['mutant']}=#{item['duplicate_of']}" }.join(', ')}" unless duplicates.empty?

        split = mutants.group_by { |mutant| mutant.fetch("cohort", "holdout") }
        # A known-defect mutant must not be reused as an independent holdout.
        cross = split.fetch("known_defect", []).filter_map do |known|
          known_signature = reuse_signature_for(known)
          duplicate = split.fetch("holdout", []).find { |holdout| reuse_signature_for(holdout) == known_signature }
          "#{known.fetch('id')}/#{duplicate.fetch('id')}" if duplicate
        end
        unless cross.empty?
          raise CatalogError, "mutations reused across known_defect and holdout: #{cross.join(', ')}"
        end

        unproven = mutants.select { |mutant| mutant["equivalent"] == true && !equivalence_evidence_valid?(mutant) }
        required = Array(document.fetch("required_kinds", REQUIRED_MUTATION_KINDS))
        unknown_required = required - MUTATION_KINDS
        raise CatalogError, "unknown required kinds: #{unknown_required.join(', ')}" unless unknown_required.empty?
        present = mutants.map { |mutant| mutant.fetch("kind") }.uniq
        missing = required - present
        allowed = Array(document["allowed_missing_kinds"])
        unexpected = missing - allowed
        {
          "schema_version" => 2,
          "kind" => "rails_formal_mutation_catalog",
          "mutants" => mutants,
          "kind_coverage" => {
            "required" => required, "present" => present, "missing" => missing,
            "allowed_missing" => allowed, "unexpected_missing" => unexpected
          },
          "cohorts" => split.transform_values(&:length),
          "duplicates" => duplicates,
          "cross_cohort_reuse" => cross,
          "equivalence" => {
            "proven" => mutants.count { |mutant| mutant["equivalent"] == true && equivalence_evidence_valid?(mutant) },
            "unproven" => unproven.map { |mutant| mutant.fetch("id") },
            "note" => "equivalent=true is not excluded from the denominator unless a checked equivalence basis is recorded"
          },
          "status" => if unexpected.empty?
            unproven.empty? ? "complete" : "complete_with_unproven_equivalence"
          else
            "incomplete"
          end,
          "limitations" => [
            "A catalog entry is a textual mutation, not proof that the mutant is semantically distinct.",
            "Equivalent mutants are excluded only with a recorded equivalence basis; a self-declared equivalent survivor remains in the denominator.",
            "Known-defect and holdout cohorts must not reuse the same mutation signature."
          ]
        }
      end

      def self.signature_for(mutant)
        edits = if mutant["edits"].is_a?(Array)
          mutant["edits"].map { |edit| edit.slice("file", "from", "to", "occurrences") }
        else
          [mutant.slice("file", "from", "to", "occurrences")]
        end
        VerificationPortfolio.canonical_sha256({ "kind" => mutant["kind"], "edits" => edits })
      end

      def self.reuse_signature_for(mutant)
        edits = if mutant["edits"].is_a?(Array)
          mutant["edits"].map { |edit| edit.slice("file", "from", "to", "occurrences") }
        else
          [mutant.slice("file", "from", "to", "occurrences")]
        end
        VerificationPortfolio.canonical_sha256(edits)
      end

      def self.equivalence_evidence_valid?(mutant)
        evidence = mutant["equivalence"]
        return false unless evidence.is_a?(Hash)
        return false unless %w[lean_proof exhaustive_check reviewed_argument].include?(evidence["basis"])
        return false unless evidence["reverified"] == true
        return false unless evidence["artifact"].is_a?(Hash) && evidence["artifact"]["sha256"].to_s.match?(HASH_PATTERN)
        return false if evidence["basis"] == "reviewed_argument" && evidence["reviewer"].to_s.strip.empty?
        return false if evidence["basis"] == "reviewed_argument" && evidence["rationale"].to_s.strip.empty?

        true
      end

      def self.expand_operator(operator)
        raise CatalogError, "operator must be an object" unless operator.is_a?(Hash)
        %w[id_prefix kind file occurrences pairs].each do |key|
          raise CatalogError, "operator.#{key} is required" unless operator.key?(key)
        end
        pairs = operator["pairs"]
        raise CatalogError, "operator.pairs must be a nonempty array" unless pairs.is_a?(Array) && !pairs.empty?

        pairs.map.with_index do |pair, index|
          raise CatalogError, "operator pair must have from/to" unless pair.is_a?(Hash) && pair["from"].is_a?(String) && pair["to"].is_a?(String)

          {
            "id" => "#{operator['id_prefix']}-#{index + 1}",
            "kind" => operator["kind"],
            "file" => operator["file"],
            "from" => pair["from"],
            "to" => pair["to"],
            "occurrences" => operator["occurrences"],
            "cohort" => operator.fetch("cohort", "holdout"),
            "equivalent" => pair.fetch("equivalent", false),
            "semantic_change" => pair.fetch("semantic_change", { "from" => pair["from"], "to" => pair["to"] }),
            "operator" => operator.fetch("operator", "textual_pair"),
            "defect_class" => operator["defect_class"],
            "seed" => operator["seed"]
          }
        end
      end

      def self.validate_mutant!(mutant)
        raise CatalogError, "mutant must be an object" unless mutant.is_a?(Hash)
        raise CatalogError, "mutant.id must be a nonempty string" unless mutant["id"].is_a?(String) && !mutant["id"].strip.empty?
        if mutant["edits"]
          raise CatalogError, "mutant.edits must be a nonempty array" unless mutant["edits"].is_a?(Array) && !mutant["edits"].empty?
          mutant["edits"].each_with_index do |edit, index|
            raise CatalogError, "mutant edit #{index} must be an object" unless edit.is_a?(Hash)
            %w[file from to].each do |key|
              value = edit[key]
              raise CatalogError, "mutant edit #{index}.#{key} must be a nonempty string" unless value.is_a?(String) && !value.strip.empty?
            end
            if edit.key?("occurrences") && !(edit["occurrences"].is_a?(Integer) && edit["occurrences"].positive?)
              raise CatalogError, "mutant edit #{index}.occurrences must be a positive integer"
            end
          end
        else
          %w[file from to].each do |key|
            value = mutant[key]
            raise CatalogError, "mutant.#{key} must be a nonempty string" unless value.is_a?(String) && !value.strip.empty?
          end
        end
        raise CatalogError, "unknown mutant kind #{mutant['kind'].inspect}" unless MUTATION_KINDS.include?(mutant["kind"])
        if mutant.key?("occurrences") && !(mutant["occurrences"].is_a?(Integer) && mutant["occurrences"].positive?)
          raise CatalogError, "mutant.occurrences must be a positive integer"
        end
        if mutant.key?("cohort") && !%w[known_defect holdout].include?(mutant["cohort"])
          raise CatalogError, "mutant.cohort must be known_defect or holdout"
        end
      end
    end

    # #38 R1/R3. Systematic textual operator application. A candidate is only
    # runnable when its source line occurs exactly once, the replacement changes
    # the text, and its signature has not already been generated. Unapplied,
    # ambiguous, and duplicate candidates are reported separately.
    class MutationGenerator
      # RF38.W1 defect classes. Each operator carries the defect class and the
      # semantic change it injects so generated mutants can be grouped without
      # inferring intent from the replacement text.
      OPERATORS = {
        "authorization" => [
          { "id" => "eq_to_ne", "defect_class" => "authorization_predicate_inversion",
            "line" => /actor|owner|allowed|authorized|permission/i,
            "match" => "==", "replace" => "!=", "semantic" => "allow the wrong actor" },
          { "id" => "delete_authorization_guard", "defect_class" => "authorization_guard_deletion",
            "line" => /\A\s*(?:return|raise|head)\b.*\b(?:unless|if)\b.*(?:authoriz\w*|allowed\??|leave_allowed|leave_authorized|permission|forbidden|unauthorized|access_denied|archived|current_user|authenticate)/i,
            "mode" => "delete_statement", "comment" => "authorization guard deleted",
            "semantic" => "remove an authorization guard so a denied caller proceeds" },
          { "id" => "delete_tenant_scope", "defect_class" => "tenant_condition_deletion",
            "line" => /tenant|department/i,
            "match" => /(?:[A-Za-z_]\w*\.)?(?:\w*tenant_id\w*|\w*department\w*)\s*==\s*(?:[A-Za-z_]\w*\.)?(?:\w*tenant_id\w*|\w*department\w*)/i,
            "replace" => "true",
            "semantic" => "delete a tenant or department equality condition so cross-tenant access is allowed" }
        ],
        "boundary" => [
          { "id" => "gt_to_ge", "defect_class" => "boundary_gt_to_ge",
            "line" => /total|limit|used|requested|count|max|min|tenure|amount|days/i,
            "match" => /(?<![<>!=])>(?!=)/, "replace" => ">=",
            "semantic" => "accept a boundary-violating value" },
          { "id" => "ge_to_gt", "defect_class" => "boundary_ge_to_gt",
            "line" => /total|limit|used|requested|count|max|min|tenure|amount|days/i,
            "match" => ">=", "replace" => ">",
            "semantic" => "reject an equal boundary value by shifting >= to >" },
          { "id" => "lt_to_le", "defect_class" => "boundary_lt_to_le",
            "line" => /total|limit|used|requested|count|max|min|tenure|amount|days/i,
            "match" => /(?<![<>!=])<(?!\=)/, "replace" => "<=",
            "semantic" => "accept a boundary-violating value" },
          { "id" => "le_to_lt", "defect_class" => "boundary_le_to_lt",
            "line" => /total|limit|used|requested|count|max|min|tenure|amount|days/i,
            "match" => "<=", "replace" => "<", "semantic" => "reject a valid boundary value" }
        ],
        "state" => [
          { "id" => "true_to_false", "defect_class" => "state_transition_drop",
            "line" => /approved|active|committed|enabled/i,
            "match" => "=> true", "replace" => "=> false", "semantic" => "do not persist the state transition" },
          { "id" => "plus_to_minus", "defect_class" => "state_direction_flip",
            "line" => /used|count|total|balance/i,
            "match" => "+=", "replace" => "-=", "semantic" => "move state in the wrong direction" },
          { "id" => "double_update", "defect_class" => "double_update",
            "line" => /\.(?:update!?|save!?)\s*\([^\n]*\)\s*$/,
            "mode" => "duplicate_line",
            "semantic" => "apply the state update twice" }
        ],
        "transition" => [
          { "id" => "submit_to_false", "defect_class" => "transition_drop",
            "line" => /submitted/i,
            "match" => "state.merge(\"submitted\" => true)", "replace" => "state.merge(\"submitted\" => false)",
            "semantic" => "drop the submitted state transition" },
          { "id" => "approve_to_submit", "defect_class" => "transition_route_swap",
            "line" => /when "approve"/,
            "match" => "when \"approve\"", "replace" => "when \"submit\"",
            "semantic" => "route approval through the submit transition" },
          { "id" => "delete_retry_guard", "defect_class" => "retry_duplication",
            "line" => /\A\s*return\b.*\b(?:if|unless)\b.*(?:replayed|existing|already_approved|approved\?|request_key|idempotency)/i,
            "mode" => "delete_statement", "comment" => "retry guard deleted",
            "semantic" => "remove the idempotent retry guard so a retry duplicates the state change" }
        ],
        "transaction" => [
          { "id" => "commit_to_rollback", "defect_class" => "commit_rollback_swap",
            "line" => /commit|transaction/i,
            "match" => "transaction_commit", "replace" => "transaction_rollback",
            "semantic" => "commit the wrong transaction outcome" },
          { "id" => "rollback_to_commit", "defect_class" => "commit_rollback_swap",
            "line" => /rollback|transaction/i,
            "match" => "transaction_rollback", "replace" => "transaction_commit",
            "semantic" => "roll back the wrong transaction outcome" },
          { "id" => "delete_transaction_boundary", "defect_class" => "commit_rollback_boundary_removed",
            "line" => /\.transaction\s+do\b/,
            "match" => /\.transaction\s+do\b/, "replace" => "begin",
            "semantic" => "remove the transaction wrapper so effects are not committed or rolled back together" }
        ],
        "converter" => [
          { "id" => "swap_arguments", "defect_class" => "converter_argument_swap",
            "line" => /convert|actor|request/i,
            "match" => "actor: actor_id, request: request_id",
            "replace" => "actor: request_id, request: actor_id",
            "semantic" => "swap converter arguments" }
        ]
      }.freeze

      def initialize(root)
        @root = File.expand_path(root)
      end

      def generate(document)
        raise MutationError, "generator document must be an object" unless document.is_a?(Hash)
        seed = document.fetch("seed", 0)
        cohort = document.fetch("cohort", "holdout")
        raise MutationError, "cohort must be known_defect or holdout" unless %w[known_defect holdout].include?(cohort)

        targets = Array(document["targets"])
        raise MutationError, "generator.targets must be a nonempty array" if targets.empty?
        generated = []
        rejected = []
        per_kind = Array(document["kinds"] || targets.map { |target| target["kind"] }).uniq
        targets.each do |target|
          file = target.fetch("file")
          absolute = File.expand_path(file, @root)
          raise MutationError, "generator target is outside the repository" unless absolute.start_with?("#{@root}/")
          raise MutationError, "generator target does not exist: #{file}" unless File.file?(absolute)

          source = File.binread(absolute).force_encoding(Encoding::UTF_8)
          target_sha = Digest::SHA256.file(absolute).hexdigest
          operators = OPERATORS.fetch(target.fetch("kind"), [])
          raise MutationError, "no generator operators for kind #{target['kind']}" if operators.empty?

          operators.each do |operator|
            candidates = candidate_lines(source, operator)
            if candidates.empty?
              rejected << { "file" => file, "kind" => target["kind"], "operator" => operator["id"],
                            "reason" => "not_applied", "line_pattern" => operator["line"].source }
              next
            end
            candidates.each_with_index do |candidate, index|
              if candidate.fetch("occurrences") != 1
                rejected << { "file" => file, "kind" => target["kind"], "operator" => operator["id"],
                              "reason" => "ambiguous", "occurrences" => candidate.fetch("occurrences"),
                              "line" => candidate.fetch("line") }
                next
              end
              mutant = {
                "id" => "#{target['kind']}-#{operator['id']}-#{generated.count { |item| item['kind'] == target['kind'] } + 1}",
                "kind" => target["kind"], "file" => file,
                "from" => candidate.fetch("from"), "to" => candidate.fetch("to"), "occurrences" => 1,
                "cohort" => cohort, "operator" => operator["id"],
                "defect_class" => operator["defect_class"], "seed" => seed,
                "semantic_change" => { "kind" => target["kind"],
                                       "defect_class" => operator["defect_class"],
                                       "from" => candidate.fetch("from"),
                                       "to" => candidate.fetch("to"), "description" => operator["semantic"] },
                "target_sha256" => target_sha,
                "mutant_sha256" => Digest::SHA256.hexdigest(
                  source.sub(candidate.fetch("from"), candidate.fetch("to"))
                ),
                "applicable_methods" => target["applicable_methods"]
              }.compact
              signature = MutationCatalog.signature_for(mutant)
              duplicate = generated.find { |item| MutationCatalog.signature_for(item) == signature }
              if duplicate
                rejected << { "file" => file, "kind" => target["kind"], "operator" => operator["id"],
                              "reason" => "duplicate", "duplicate_of" => duplicate.fetch("id") }
              else
                generated << mutant
              end
            end
          end
        end
        missing = REQUIRED_MUTATION_KINDS - generated.map { |mutant| mutant.fetch("kind") }.uniq
        allowed_missing = Array(document["allowed_missing_kinds"])
        unexpected = missing - allowed_missing
        {
          "schema_version" => 1, "kind" => "rails_formal_mutation_generation",
          "seed" => seed, "cohort" => cohort, "mutants" => generated, "rejected" => rejected,
          "kinds" => per_kind, "missing_kinds" => missing, "unexpected_missing" => unexpected,
          "counts" => {
            "generated" => generated.length, "not_applied" => rejected.count { |item| item["reason"] == "not_applied" },
            "ambiguous" => rejected.count { |item| item["reason"] == "ambiguous" },
            "duplicate" => rejected.count { |item| item["reason"] == "duplicate" }
          },
          "status" => unexpected.empty? && !generated.empty? ? "complete" : "incomplete"
        }
      end

      private

      def candidate_lines(source, operator)
        source.lines.each_with_index.filter_map do |line, _index|
          next if line.lstrip.start_with?("#")
          next unless line.match?(operator["line"])

          match = operator["match"]
          if match
            if match.is_a?(Regexp)
              next unless line.match?(match)
            else
              next unless line.include?(match)
              next if operator["exclude"] && line.include?(operator["exclude"])
            end
          end

          replacement = case operator["mode"]
          when "delete_statement"
            eol = line.end_with?("\r\n") ? "\r\n" : line.end_with?("\n") ? "\n" : ""
            indent = line[/\A[ \t]*/]
            "#{indent}# [mutation] #{operator.fetch('comment', 'statement deleted')}#{eol}"
          when "duplicate_line"
            separator = line.end_with?("\n") ? "" : "\n"
            line + separator + line
          else
            if match.is_a?(Regexp)
              line.sub(match, operator.fetch("replace"))
            else
              line.sub(match.to_s, operator.fetch("replace"))
            end
          end
          next if replacement == line

          {
            "from" => line, "to" => replacement, "line" => line.strip,
            "occurrences" => source.scan(line).length
          }
        end
      end
    end

    # Run a cohort of mutants through several methods and build a detection
    # matrix. Only `killed` is detection. Equivalent, unexecuted, invalid, and
    # environment-error outcomes are recorded separately and never counted.
    class MutationCohort
      def initialize(root, timeout_seconds: 60)
        @root = File.expand_path(root)
        @timeout_seconds = timeout_seconds
      end

      def run(mutants:, methods:)
        raise MutationError, "mutants must be a nonempty array" unless mutants.is_a?(Array) && !mutants.empty?
        raise MutationError, "methods must be a nonempty object" unless methods.is_a?(Hash) && !methods.empty?

        results = mutants.map { |mutant| run_mutant(mutant, methods) }
        matrix = methods.keys.to_h do |method|
          [method, results.to_h { |result| [result.fetch("id"), result.fetch("methods").fetch(method).fetch("classification")] }]
        end
        metrics = metrics(results)
        status = if results.any? { |result| %w[invalid environment_error error timeout unknown unexecuted].include?(result.fetch("classification")) }
          "incomplete"
        elsif results.any? { |result| %w[survivor equivalent_unproven].include?(result.fetch("classification")) }
          "gaps"
        else
          "complete"
        end
        {
          "schema_version" => 2,
          "kind" => "rails_formal_mutation_cohort",
          "commit" => MutationRunner.new(@root).current_commit,
          "methods" => methods.keys,
          "mutants" => results,
          "detection_matrix" => matrix,
          "metrics" => metrics,
          "status" => status,
          "limitations" => [
            "Only a killed mutant counts as detection; survival, equivalence, invalid input, crash, timeout, unknown output, and environment errors do not.",
            "A self-declared equivalent mutant remains in the denominator unless checked equivalence evidence is recorded.",
            "A method not applicable to a mutant is recorded as not_applicable with a reason and is not a kill.",
            "Crash/error, timeout, unknown output, invalid output, unexecuted, and baseline environment errors are classified separately.",
            "Rates are over the fixed denominator of declared non-equivalent mutants and do not establish semantic completeness."
          ]
        }
      end

      def run_mutant(mutant, methods)
        equivalent_claim = mutant["equivalent"] == true
        equivalent = equivalent_claim && MutationCatalog.equivalence_evidence_valid?(mutant)
        cohort = mutant.fetch("cohort", "holdout")
        applicable = Array(mutant["applicable_methods"] || methods.keys) & methods.keys
        begin
          if applicable.empty?
            return {
              "id" => mutant.fetch("id"), "kind" => mutant.fetch("kind"), "cohort" => cohort,
              "equivalent" => equivalent, "equivalent_unproven" => equivalent_claim && !equivalent,
              "classification" => "invalid", "reason" => "no applicable verification method",
              "methods" => methods.keys.to_h do |method|
                [method, { "classification" => "not_applicable", "detected" => false,
                           "reason" => "no applicable method" }]
              end
            }
          end
          runner = MutationRunner.new(@root)
          report = runner.run(mutant, methods: methods.slice(*applicable), timeout_seconds: @timeout_seconds)
          baseline_invalid = report.fetch("status") == "invalid_baseline"
          classifications = methods.keys.to_h do |method|
            if !applicable.include?(method)
              entry = { "classification" => "not_applicable", "detected" => false,
                        "reason" => "mutant does not declare method #{method} as applicable" }
            elsif baseline_invalid
              entry = { "classification" => "environment_error", "reason" => "baseline did not pass" }
            else
              entry = report.dig("methods", method) || { "classification" => "unexecuted", "reason" => "method missing from report" }
            end
            entry = entry.merge("detected" => !equivalent && entry.fetch("classification") == "killed")
            if equivalent && entry.fetch("classification") == "killed"
              entry = entry.merge("classification" => "equivalent_but_killed", "detected" => false)
            end
            [method, entry]
          end
          completed = applicable.all? do |method|
            %w[killed survived].include?(classifications.fetch(method).fetch("classification"))
          end
          classification = if baseline_invalid
            "environment_error"
          elsif equivalent
            "equivalent"
          elsif completed
            if equivalent_claim
              "equivalent_unproven"
            elsif applicable.all? { |method| classifications.fetch(method).fetch("classification") == "killed" }
              "killed"
            else
              "survivor"
            end
          else
            failure_classification(classifications, applicable)
          end
          {
            "id" => mutant.fetch("id"),
            "kind" => mutant.fetch("kind"),
            "cohort" => cohort,
            "equivalent" => equivalent,
            "equivalent_unproven" => equivalent_claim && !equivalent,
            "equivalence" => mutant["equivalence"],
            "operator" => mutant["operator"],
            "defect_class" => mutant["defect_class"],
            "seed" => mutant["seed"],
            "semantic_change" => mutant["semantic_change"],
            "target_sha256" => mutant["target_sha256"],
            "mutant_sha256" => mutant["mutant_sha256"],
            "applicable_methods" => applicable,
            "not_applicable_methods" => methods.keys - applicable,
            "classification" => classification,
            "methods" => classifications,
            "assignments" => report.dig("baseline")&.transform_values { |entry| entry["classification"] }
          }
        rescue MutationError, SystemCallError => error
          {
            "id" => mutant.fetch("id"), "kind" => mutant.fetch("kind"), "cohort" => cohort,
            "equivalent" => equivalent, "equivalent_unproven" => equivalent_claim && !equivalent,
            "operator" => mutant["operator"], "defect_class" => mutant["defect_class"],
            "classification" => "invalid", "reason" => error.message,
            "methods" => methods.keys.to_h do |method|
              [method, { "classification" => applicable.include?(method) ? "unexecuted" : "not_applicable",
                         "detected" => false }]
            end
          }
        end
      end

      # Keep non-detection outcomes separate. Crash/spawn/signal failures are
      # `error`, a process timeout is `timeout`, and output that cannot establish
      # a pass or structured failure is `unknown` or `invalid`.
      def failure_classification(classifications, applicable)
        entries = applicable.map { |method| classifications.fetch(method) }
        return "error" if entries.any? { |entry| entry.fetch("classification") == "error" }
        return "timeout" if entries.any? do |entry|
          entry.fetch("classification") == "unknown" && entry["reason"] == "timeout"
        end
        return "unknown" if entries.any? { |entry| entry.fetch("classification") == "unknown" }
        return "invalid" if entries.any? { |entry| entry.fetch("classification") == "invalid" }
        return "unexecuted" if entries.any? { |entry| entry.fetch("classification") == "unexecuted" }

        "invalid"
      end

      def metrics(results)
        cohorts = %w[known_defect holdout].to_h do |cohort|
          all = results.select { |result| result.fetch("cohort") == cohort }
          selected = all.reject { |result| result.fetch("equivalent") }
          detected = selected.count { |result| result.fetch("methods").values.any? { |entry| entry.fetch("detected") } }
          denominator = selected.length
          unmeasured = selected.select do |result|
            %w[environment_error error timeout unknown invalid unexecuted].include?(result.fetch("classification"))
          end
          [cohort, {
            "declared" => all.length, "denominator" => denominator, "scored" => denominator,
            "detected" => detected,
            "killed" => selected.count { |result| result.fetch("classification") == "killed" },
            "survived" => selected.count { |result| result.fetch("classification") == "survivor" },
            "environment_error" => selected.count { |result| result.fetch("classification") == "environment_error" },
            "error" => selected.count { |result| %w[error environment_error].include?(result.fetch("classification")) },
            "timeout" => selected.count { |result| result.fetch("classification") == "timeout" },
            "unknown" => selected.count { |result| result.fetch("classification") == "unknown" },
            "invalid" => selected.count { |result| result.fetch("classification") == "invalid" },
            "unexecuted" => selected.count { |result| result.fetch("classification") == "unexecuted" },
            "unmeasured" => unmeasured.length,
            "equivalent" => all.count { |result| result.fetch("equivalent") },
            "equivalent_unproven" => all.count { |result| result.fetch("equivalent_unproven") },
            "excluded_equivalent" => all.count { |result| result.fetch("equivalent") },
            "rate" => denominator.zero? ? nil : (detected.to_f / denominator).round(4),
            "rate_denominator" => denominator,
            "rate_numerator" => detected
          }]
        end
        methods = results.flat_map { |result| result.fetch("methods").keys }.uniq.to_h do |method|
          applicable = results.select do |result|
            !result.fetch("equivalent") && result.fetch("methods").fetch(method).fetch("classification") != "not_applicable"
          end
          detected = applicable.count { |result| result.fetch("methods").fetch(method).fetch("detected") }
          classifications = applicable.map { |result| result.fetch("methods").fetch(method).fetch("classification") }
          [method, {
            "mutants" => applicable.length, "denominator" => applicable.length, "detected" => detected,
            "killed" => classifications.count("killed"),
            "survived" => applicable.count { |result| result.fetch("methods").fetch(method).fetch("classification") == "survived" },
            "environment_error" => classifications.count("environment_error"),
            "error" => classifications.count { |value| %w[error environment_error].include?(value) },
            "timeout" => applicable.count do |result|
              entry = result.fetch("methods").fetch(method)
              entry.fetch("classification") == "unknown" && entry["reason"] == "timeout"
            end,
            "unknown" => classifications.count("unknown"),
            "invalid" => classifications.count("invalid"),
            "unexecuted" => classifications.count("unexecuted"),
            "not_applicable" => results.count { |result| result.fetch("methods").fetch(method).fetch("classification") == "not_applicable" },
            "rate" => applicable.empty? ? nil : (detected.to_f / applicable.length).round(4),
            "rate_denominator" => applicable.length,
            "rate_numerator" => detected
          }]
        end
        cohort_method = lambda do |cohort, method|
          results.select do |result|
            result.fetch("cohort") == cohort && !result.fetch("equivalent") &&
              result.fetch("methods").fetch(method).fetch("classification") != "not_applicable"
          end
        end
        known_by_method = methods.keys.to_h do |method|
          [method, cohort_method.call("known_defect", method).count { |result| result.fetch("methods").fetch(method).fetch("detected") }]
        end
        holdout_by_method = methods.keys.to_h do |method|
          [method, cohort_method.call("holdout", method).count { |result| result.fetch("methods").fetch(method).fetch("detected") }]
        end
        {
          "cohorts" => cohorts, "methods" => methods,
          "incremental_detection" => {
            "known_defect" => known_by_method,
            "holdout" => holdout_by_method,
            "denominators" => {
              "known_defect" => methods.keys.to_h { |method| [method, cohort_method.call("known_defect", method).length] },
              "holdout" => methods.keys.to_h { |method| [method, cohort_method.call("holdout", method).length] }
            },
            "holdout_only_methods" => methods.keys.select do |method|
              holdout_by_method.fetch(method).positive? && known_by_method.fetch(method).zero?
            end
          }
        }
      end
    end
  end
end
