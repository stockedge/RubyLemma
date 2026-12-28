# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "timeout"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W238: Zenn P4 - Approved Spec -> Ruby Property-Based Test (PBT) Generator
  # and PR `stale` Auto-Reverification.
  #
  # Generates standalone executable Ruby RSpec PBT files (`*_pbt_spec.rb`) from
  # approved specification JSON (embedding boundary values, distinguishing
  # inputs such as `(101, 10)`, deterministic seeded 500-trial random generation,
  # and a strict `price + rate` shrinking loop), executes them LIVE via RSpec
  # 3.13 against real Ruby implementations, tracks SHA256 source/schema/spec
  # freshness digests, detects `stale` artifacts on code or schema mutation,
  # re-verifies with counterexample shrinking, emits a PR diff Markdown report
  # (`pr_stale_report.md`), and couples every scenario with a Lean 4 kernel
  # certificate verified via `RailsFormal::GenAudit.verify`
  # (`import Rails.SpecToPbtAndStaleSync`).
  #
  # Five live scenarios:
  #   1. approved_spec_to_live_pbt_500_trials
  #      -> status: "checked", certificate.status: "proved"
  #   2. pr_boundary_diff_report_generation
  #      -> status: "checked", certificate.status: "proved"
  #   3. mutated_impl_stale_and_pbt_shrunk_counterexample
  #      -> status: "refuted", certificate.status: "proved"
  #   4. schema_digest_drift_invalidates_freshness
  #      -> status: "refuted", certificate.status: "proved"
  #   5. unapproved_draft_or_nondeterministic_pbt_fail_closed
  #      -> status: "unknown", certificate.status: "proved"
  #
  # Every report enforces strict honest boundaries (`user_paths_redacted: true`,
  # `normative_approved: false`, `human_understanding_evaluation: "not_run"`,
  # `whole_program_unconditional_decision: "unknown"`) and contains zero PII or
  # user-home paths.
  module SpecToPbtAndStaleSync
    KIND = "rails_formal_spec_to_pbt_and_stale_sync"
    WORK_ID = "W238"
    LEAN_MODULE = "Rails.SpecToPbtAndStaleSync"
    CERT_FILENAME = "spec_to_pbt_and_stale_sync.lean"
    PR_REPORT_FILENAME = "pr_stale_report.md"
    GENERATED_PBT_FILENAME = "discount_policy_pbt_spec.rb"
    GENERATED_IMPL_FILENAME = "discount_policy.rb"
    TRACE_FORMATTER_NAME = "W238PbtRspecTraceFormatter"
    RSPEC_TIMEOUT_SECONDS = 90
    DEFAULT_TRIAL_COUNT = 500
    DEFAULT_SEED = 20_260_238

    SCENARIOS = %w[
      approved_spec_to_live_pbt_500_trials
      pr_boundary_diff_report_generation
      mutated_impl_stale_and_pbt_shrunk_counterexample
      schema_digest_drift_invalidates_freshness
      unapproved_draft_or_nondeterministic_pbt_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      SpecToPbtAndStaleSync.generated_pbt_includes_all_boundaries_and_distinguishing_inputs
      SpecToPbtAndStaleSync.pbt_shrinker_terminates_and_preserves_failure
      SpecToPbtAndStaleSync.digest_mutation_forces_stale_status
      SpecToPbtAndStaleSync.pr_boundary_diff_detects_exact_shift_witness
      SpecToPbtAndStaleSync.stale_reverification_catches_mutated_impl_violation
      SpecToPbtAndStaleSync.unapproved_or_nondeterministic_pbt_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "approved_spec_to_live_pbt_500_trials" =>
        "concreteApprovedSpecToLivePbt500Trials",
      "pr_boundary_diff_report_generation" =>
        "concretePrBoundaryDiffReportGeneration",
      "mutated_impl_stale_and_pbt_shrunk_counterexample" =>
        "concreteMutatedImplStaleAndPbtShrunkCounterexample",
      "schema_digest_drift_invalidates_freshness" =>
        "concreteSchemaDriftInvalidatesFreshness",
      "unapproved_draft_or_nondeterministic_pbt_fail_closed" =>
        "concreteUnapprovedOrNondeterministicPbtFailClosed"
    }.freeze

    ALWAYS_UNKNOWN = {
      "untested_inputs_beyond_finite_pbt_trials" => "unknown",
      "unmodeled_runtime_io_and_monkey_patching" => "unknown",
      "business_norm_approval_beyond_recorded_spec" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    HONEST_BOUNDARIES = ALWAYS_UNKNOWN.merge(
      "normative_approved" => false,
      "human_understanding_evaluation" => "not_run"
    ).freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    DEFAULT_BOUNDARY_INPUTS = [
      [0, 0],
      [0, 100],
      [1, 0],
      [1, 100],
      [49, 10],
      [50, 0],
      [50, 9],
      [100, 0],
      [100, 50],
      [100, 100],
      [99_999, 10],
      [100_000, 10],
      [100_001, 10]
    ].map { |pair| pair.freeze }.freeze

    DEFAULT_DISTINGUISHING_INPUTS = [
      [101, 10],
      [199, 15],
      [501, 25]
    ].map { |pair| pair.freeze }.freeze

    CLEAN_IMPL_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true

      module DiscountPolicy
        APPROVAL_LIMIT = 100_000

        module_function

        def apply_discount(price, rate)
          raise ArgumentError, "price must be non-negative" if price < 0
          raise ArgumentError, "rate must be in 0..100" if rate < 0 || rate > 100

          price - ((price * rate) / 100)
        end

        def requires_approval?(amount)
          amount > APPROVAL_LIMIT
        end
      end
    RUBY

    HEAD_PR_LIMIT_SHIFT_IMPL_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true

      module DiscountPolicy
        APPROVAL_LIMIT = 99_999

        module_function

        def apply_discount(price, rate)
          raise ArgumentError, "price must be non-negative" if price < 0
          raise ArgumentError, "rate must be in 0..100" if rate < 0 || rate > 100

          price - ((price * rate) / 100)
        end

        def requires_approval?(amount)
          amount > APPROVAL_LIMIT
        end
      end
    RUBY

    MUTATED_BUGGY_IMPL_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true

      module DiscountPolicy
        APPROVAL_LIMIT = 100_000

        module_function

        def apply_discount(price, rate)
          raise ArgumentError, "price must be non-negative" if price < 0
          raise ArgumentError, "rate must be in 0..100" if rate < 0 || rate > 100

          # Regression bug: surcharge off-by-one when price >= 50 and rate >= 10
          return price + 1 if price >= 50 && rate >= 10

          price - ((price * rate) / 100)
        end

        def requires_approval?(amount)
          amount > APPROVAL_LIMIT
        end
      end
    RUBY

    BASE_SCHEMA_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true
      ActiveRecord::Schema[8.0].define(version: 2026_12_26_000100) do
        create_table "pricing_orders", force: :cascade do |t|
          t.integer "price_cents", null: false
          t.integer "discount_rate_pct", null: false
          t.integer "approval_limit_cents", default: 100_000, null: false
        end
      end
    RUBY

    DRIFTED_SCHEMA_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true
      ActiveRecord::Schema[8.0].define(version: 2026_12_26_000200) do
        create_table "pricing_orders", force: :cascade do |t|
          t.integer "price_cents", null: false
          t.integer "discount_rate_pct", null: false
          t.integer "approval_limit_cents", default: 99_999, null: false
          t.integer "manual_override_bps", default: 0, null: false
        end
      end
    RUBY

    IMPURE_NONDETERMINISTIC_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true
      require "net/http"

      module ImpureDiscountPolicy
        module_function

        def apply_discount(price, rate)
          jitter = rand(0..5)
          stamp = Time.now.to_i
          _remote = Net::HTTP.get(URI("https://pricing.invalid/rate?t=#{stamp}"))
          price - ((price * rate) / 100) + jitter
        end
      end
    RUBY

    module_function

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def analyze(spec, output_dir = nil, **options)
      output_dir ||= options[:output_dir]
      created_tmp = output_dir.nil?
      dir = output_dir ? File.expand_path(output_dir.to_s) : Dir.mktmpdir("w238_pbt_")
      FileUtils.mkdir_p(dir)

      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return sanitize_value(unknown_document("spec_must_be_a_json_object"))
      end

      scenario = fetch_any(document, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        return sanitize_value(unknown_document("unsupported_scenario", scenario: scenario))
      end

      fixture =
        begin
          run_live_scenario(scenario, document, dir)
        rescue StandardError => error
          return sanitize_value(
            unknown_document(
              "live_scenario_failed: #{error.class}: #{redact(error.message)}",
              scenario: scenario
            )
          )
        end

      initial_status = fixture.delete("initial_status")
      result = build_result(scenario, initial_status, fixture, document)

      certificate =
        begin
          generate_certificate(scenario, result, dir)
        rescue StandardError => error
          {
            "file" => CERT_FILENAME,
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{redact(error.message)}"
          }
        end

      result["certificate"] = certificate
      apply_certificate_status!(result, certificate)
      sanitize_value(result)
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      sanitize_value(unknown_document("#{error.class}: #{redact(error.message)}"))
    rescue StandardError => error
      sanitize_value(unknown_document("internal_failure: #{error.class}: #{redact(error.message)}"))
    ensure
      FileUtils.rm_rf(dir) if created_tmp && dir && File.directory?(dir)
    end

    def run(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def verify(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def cli(argv)
      unless argv.is_a?(Array) && argv.length == 2
        warn "usage: ruby tools/spec_to_pbt_and_stale_sync.rb <scenario_json> <output_dir>"
        return 2
      end

      scenario_path, output_dir = argv
      unless scenario_path.is_a?(String) && File.file?(scenario_path)
        warn "scenario_json not found"
        return 2
      end

      spec =
        begin
          JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
        rescue JSON::ParserError, SystemCallError => error
          warn "invalid scenario_json: #{redact(error.message)}"
          return 2
        end

      unless spec.is_a?(Hash)
        warn "scenario_json must contain a JSON object"
        return 2
      end

      result =
        begin
          analyze(spec, output_dir)
        rescue StandardError => error
          sanitize_value(
            unknown_document(
              "cli_error: #{error.class}: #{error.message}",
              scenario: spec["scenario"]
            )
          )
        end

      FileUtils.mkdir_p(output_dir)
      json = JSON.pretty_generate(result)
      File.binwrite(File.join(output_dir, "spec_to_pbt_and_stale_sync_result.json"), json)
      File.binwrite(File.join(output_dir, "result.json"), json)
      puts json

      ok = result["status"] == "checked" &&
           result["checked"] == true &&
           result.dig("certificate", "status") == "proved"
      ok ? 0 : 1
    rescue SystemCallError, ArgumentError => error
      warn redact(error.message)
      2
    end

    # ------------------------------------------------------------------
    # Specification, Digest Manifest, and Freshness Engine
    # ------------------------------------------------------------------

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      if File.file?(spec)
        JSON.parse(File.read(spec, encoding: "UTF-8"))
      else
        JSON.parse(spec)
      end
    end

    def fetch_any(hash, key)
      return nil unless hash.is_a?(Hash)

      if hash.key?(key)
        hash[key]
      elsif hash.key?(key.to_sym)
        hash[key.to_sym]
      end
    end

    def build_approved_spec(document = {})
      seed = Integer(fetch_any(document, "seed") || DEFAULT_SEED)
      trial_count = Integer(fetch_any(document, "trial_count") || DEFAULT_TRIAL_COUNT)
      trial_count = DEFAULT_TRIAL_COUNT if trial_count < 1
      approval_limit = Integer(fetch_any(document, "approval_limit") || 100_000)

      {
        "spec_id" => "discount_and_approval_policy_v1",
        "approved" => true,
        "purity" => "deterministic_pure",
        "approval_limit" => approval_limit,
        "discount_formula" => "floor_div_100",
        "seed" => seed,
        "trial_count" => trial_count,
        "properties" => %w[
          bounded_output
          zero_rate_identity
          full_rate_zero
          approval_limit_threshold
        ],
        "boundary_inputs" => DEFAULT_BOUNDARY_INPUTS.map(&:dup),
        "distinguishing_inputs" => DEFAULT_DISTINGUISHING_INPUTS.map(&:dup)
      }
    end

    def canonical_json(obj)
      case obj
      when Hash
        sorted = obj.keys.map(&:to_s).sort.each_with_object({}) do |k, acc|
          val = obj.key?(k) ? obj[k] : obj[k.to_sym]
          acc[k] = canonical_json(val)
        end
        JSON.generate(sorted)
      when Array
        "[#{obj.map { |v| canonical_json(v) }.join(',')}]"
      else
        JSON.generate(obj)
      end
    end

    def compute_manifest(source_code:, schema_sql:, spec_doc:)
      {
        "source_sha256" => Digest::SHA256.hexdigest(source_code.to_s),
        "schema_sha256" => Digest::SHA256.hexdigest(schema_sql.to_s),
        "spec_sha256" => Digest::SHA256.hexdigest(canonical_json(spec_doc))
      }
    end

    def check_freshness(recorded, current)
      required_keys = %w[source_sha256 schema_sha256 spec_sha256]
      if !recorded.is_a?(Hash) || !current.is_a?(Hash) ||
         required_keys.any? { |k| !recorded[k].is_a?(String) || recorded[k].empty? } ||
         required_keys.any? { |k| !current[k].is_a?(String) || current[k].empty? }
        return {
          "status" => "unknown",
          "source_match" => false,
          "schema_match" => false,
          "spec_match" => false,
          "stale_artifacts" => ["missing_manifest"]
        }
      end

      src_ok = recorded["source_sha256"] == current["source_sha256"]
      sch_ok = recorded["schema_sha256"] == current["schema_sha256"]
      spc_ok = recorded["spec_sha256"] == current["spec_sha256"]
      stale = []
      stale << "source_sha256" unless src_ok
      stale << "schema_sha256" unless sch_ok
      stale << "spec_sha256" unless spc_ok

      {
        "status" => stale.empty? ? "fresh" : "stale",
        "source_match" => src_ok,
        "schema_match" => sch_ok,
        "spec_match" => spc_ok,
        "stale_artifacts" => stale
      }
    end

    # ------------------------------------------------------------------
    # Prism AST Impurity / Non-Determinism Scanner
    # ------------------------------------------------------------------

    def scan_impure_constructs(ruby_source)
      parsed = Prism.parse(ruby_source)
      findings = []
      walk_prism(parsed.value) do |node|
        case node
        when Prism::CallNode
          name = node.name.to_s
          recv_src = node.receiver ? node.receiver.slice : nil
          if name == "rand" && (recv_src.nil? || recv_src == "Kernel" || recv_src == "Random")
            findings << "unseeded_rand"
          elsif recv_src == "Time" && name == "now"
            findings << "wall_clock_time_now"
          elsif recv_src == "DateTime" && name == "now"
            findings << "wall_clock_datetime_now"
          elsif recv_src&.include?("Net::HTTP")
            findings << "network_io_net_http"
          elsif recv_src == "SecureRandom"
            findings << "nondeterministic_secure_random"
          elsif recv_src == "File" && %w[read open write binread binwrite].include?(name)
            findings << "filesystem_io"
          elsif %w[system exec spawn].include?(name) && recv_src.nil?
            findings << "subprocess_io"
          end
        when Prism::XStringNode, Prism::InterpolatedXStringNode
          findings << "shell_backtick_io"
        end
      end
      findings.uniq.sort
    end

    def walk_prism(node, &blk)
      return unless node

      yield node
      node.compact_child_nodes.each { |child| walk_prism(child, &blk) }
    end

    # ------------------------------------------------------------------
    # Standalone Executable Ruby RSpec PBT File Generator
    # ------------------------------------------------------------------

    def generate_ruby_pbt_spec(approved_spec, impl_filename: GENERATED_IMPL_FILENAME)
      boundaries = approved_spec.fetch("boundary_inputs")
      distinguishing = approved_spec.fetch("distinguishing_inputs")
      seed = Integer(approved_spec.fetch("seed"))
      trial_count = Integer(approved_spec.fetch("trial_count"))
      approval_limit = Integer(approved_spec.fetch("approval_limit"))
      spec_id = approved_spec.fetch("spec_id").to_s

      <<~RUBY
        # frozen_string_literal: true
        # Auto-generated standalone Property-Based Test (PBT) RSpec suite
        # Spec ID: #{spec_id}
        # Deterministic Seed: #{seed}
        # Seeded Trials: #{trial_count}

        require "json"
        require_relative "./#{impl_filename.sub(/\.rb\z/, '')}"

        module GeneratedPbtHarness
          SPEC_ID = #{spec_id.inspect}
          SEED = #{seed}
          TRIAL_COUNT = #{trial_count}
          APPROVAL_LIMIT = #{approval_limit}

          BOUNDARY_INPUTS = #{boundaries.inspect}.freeze
          DISTINGUISHING_INPUTS = #{distinguishing.inspect}.freeze

          STATS = {
            "spec_id" => SPEC_ID,
            "seed" => SEED,
            "boundary_count" => BOUNDARY_INPUTS.length,
            "distinguishing_count" => DISTINGUISHING_INPUTS.length,
            "seeded_trial_count" => TRIAL_COUNT,
            "total_trials_executed" => 0,
            "boundary_failures" => [],
            "distinguishing_failures" => [],
            "seeded_failures" => [],
            "first_raw_counterexample" => nil,
            "shrunk_counterexample" => nil,
            "shrink_steps" => [],
            "approval_boundary_checks" => {}
          }

          module_function

          def seeded_step(s)
            ((s * 1_103_515_245) + 12_345) % 2_147_483_648
          end

          def generate_seeded_inputs(seed, count)
            out = []
            s = seed
            count.times do
              s1 = seeded_step(s)
              s2 = seeded_step(s1)
              out << [s1 % 100_001, s2 % 101]
              s = s2
            end
            out
          end

          def check_universal_properties(price, rate)
            result = DiscountPolicy.apply_discount(price, rate)
            return false unless result.is_a?(Integer)
            return false unless result >= 0 && result <= price
            return false if rate == 0 && result != price
            return false if rate == 100 && result != 0

            true
          end

          def shrink_candidates(price, rate)
            cands = []
            if price > 0
              cands << [0, rate]
              cands << [price / 2, rate]
              cands << [price - 1, rate]
            end
            if rate > 0
              cands << [price, 0]
              cands << [price, rate / 2]
              cands << [price, rate - 1]
            end
            cands.uniq.select { |p, r| (p + r) < (price + rate) }
          end

          def shrink_pair(price, rate)
            cur_p = price
            cur_r = rate
            trace = [{ "price" => cur_p, "rate" => cur_r, "measure" => cur_p + cur_r }]
            loop do
              smaller = shrink_candidates(cur_p, cur_r).find do |np, nr|
                !check_universal_properties(np, nr)
              end
              break unless smaller

              cur_p, cur_r = smaller
              trace << { "price" => cur_p, "rate" => cur_r, "measure" => cur_p + cur_r }
            end
            [[cur_p, cur_r], trace]
          end

          def record_failure!(bucket, price, rate)
            result = DiscountPolicy.apply_discount(price, rate)
            entry = { "price" => price, "rate" => rate, "observed_output" => result }
            STATS[bucket] << entry
            return unless STATS["first_raw_counterexample"].nil?

            shrunk, trace = shrink_pair(price, rate)
            STATS["first_raw_counterexample"] = entry.merge("measure" => price + rate)
            STATS["shrunk_counterexample"] = {
              "price" => shrunk[0],
              "rate" => shrunk[1],
              "observed_output" => DiscountPolicy.apply_discount(shrunk[0], shrunk[1]),
              "measure" => shrunk[0] + shrunk[1]
            }
            STATS["shrink_steps"] = trace
          end
        end

        RSpec.configure do |config|
          config.after(:suite) do
            out_path = ENV["W238_PBT_SUMMARY_OUT"]
            if out_path && !out_path.empty?
              File.binwrite(out_path, JSON.pretty_generate(GeneratedPbtHarness::STATS))
            end
          end
        end

        RSpec.describe "Approved Spec Generated PBT (#{spec_id})" do
          it "satisfies universal discount properties across all boundary inputs" do
            failures = []
            GeneratedPbtHarness::BOUNDARY_INPUTS.each do |price, rate|
              GeneratedPbtHarness::STATS["total_trials_executed"] += 1
              unless GeneratedPbtHarness.check_universal_properties(price, rate)
                GeneratedPbtHarness.record_failure!("boundary_failures", price, rate)
                failures << [price, rate]
              end
            end
            expect(failures).to eq([])
          end

          it "satisfies universal discount properties across all distinguishing inputs including (101, 10)" do
            expect(GeneratedPbtHarness::DISTINGUISHING_INPUTS).to include([101, 10])
            failures = []
            GeneratedPbtHarness::DISTINGUISHING_INPUTS.each do |price, rate|
              GeneratedPbtHarness::STATS["total_trials_executed"] += 1
              unless GeneratedPbtHarness.check_universal_properties(price, rate)
                GeneratedPbtHarness.record_failure!("distinguishing_failures", price, rate)
                failures << [price, rate]
              end
            end
            expect(failures).to eq([])
          end

          it "satisfies universal discount properties across #{trial_count} deterministic seeded trials with shrinking" do
            inputs = GeneratedPbtHarness.generate_seeded_inputs(
              GeneratedPbtHarness::SEED,
              GeneratedPbtHarness::TRIAL_COUNT
            )
            expect(inputs.length).to eq(GeneratedPbtHarness::TRIAL_COUNT)
            failures = []
            inputs.each do |price, rate|
              GeneratedPbtHarness::STATS["total_trials_executed"] += 1
              unless GeneratedPbtHarness.check_universal_properties(price, rate)
                GeneratedPbtHarness.record_failure!("seeded_failures", price, rate)
                failures << [price, rate]
                break
              end
            end
            expect(failures).to eq([])
          end

          it "checks approval threshold boundary around \#{GeneratedPbtHarness::APPROVAL_LIMIT}" do
            lim = GeneratedPbtHarness::APPROVAL_LIMIT
            below = DiscountPolicy.requires_approval?(lim - 1)
            at_lim = DiscountPolicy.requires_approval?(lim)
            above = DiscountPolicy.requires_approval?(lim + 1)
            GeneratedPbtHarness::STATS["approval_boundary_checks"] = {
              "limit" => lim,
              "below" => below,
              "at_limit" => at_lim,
              "above" => above
            }
            expect(below).to eq(false)
            expect(at_lim).to eq(false)
            expect(above).to eq(true)
          end
        end
      RUBY
    end

    # ------------------------------------------------------------------
    # Live RSpec 3.13 Execution Engine
    # ------------------------------------------------------------------

    def trace_formatter_source
      <<~'RUBY'
        # frozen_string_literal: true
        require "json"

        class W238PbtRspecTraceFormatter
          RSpec::Core::Formatters.register self,
            :example_passed, :example_failed, :example_pending, :example_skipped, :close

          def initialize(_output)
            @path = ENV.fetch("W238_RSPEC_TRACE_OUT")
            @file = File.open(@path, "w")
            @closed = false
          end

          def example_passed(notification)
            record_terminal("example_passed", notification, "passed")
          end

          def example_failed(notification)
            record_terminal("example_failed", notification, "failed")
          end

          def example_pending(notification)
            record_terminal("example_pending", notification, "pending")
          end

          def example_skipped(notification)
            record_terminal("example_skipped", notification, "skipped")
          end

          def close(_notification)
            return if @closed

            @closed = true
            record(
              "kind" => "suite_finished",
              "rspec_core_version" => defined?(RSpec::Core::Version::STRING) ? RSpec::Core::Version::STRING : nil,
              "rspec_expectations_version" => defined?(RSpec::Expectations::Version::STRING) ? RSpec::Expectations::Version::STRING : nil
            )
            @file.flush
            @file.close unless @file.closed?
          end

          private

          def record_terminal(kind, notification, status_name)
            ex = notification.example
            exc = ex.exception
            record(
              "kind" => kind,
              "description" => ex.description.to_s,
              "full_description" => ex.full_description.to_s,
              "line_number" => ex.metadata[:line_number],
              "status" => status_name,
              "exception_class" => exc ? exc.class.name : nil,
              "exception_message" => exc ? exc.message.to_s[0, 500] : nil
            )
          end

          def record(payload)
            @file.puts(JSON.generate(payload))
            @file.flush
          end
        end
      RUBY
    end

    def capture_subprocess(env, command, chdir)
      stdin, stdout, stderr, wait_thread = Open3.popen3(env, *command, chdir: chdir)
      stdin.close
      out_t = Thread.new { stdout.read rescue "" }
      err_t = Thread.new { stderr.read rescue "" }
      timed_out = false
      begin
        Timeout.timeout(RSPEC_TIMEOUT_SECONDS) { wait_thread.join }
      rescue Timeout::Error
        timed_out = true
        begin
          Process.kill("KILL", wait_thread.pid)
        rescue Errno::ESRCH, Errno::EINVAL
          nil
        end
        wait_thread.join(2)
      end
      [out_t.value, err_t.value, wait_thread.value, timed_out]
    rescue SystemCallError => error
      [nil, error.message, nil, false]
    end

    def execute_live_pbt_rspec(impl_source:, pbt_spec_source:, persist_dir: nil,
                               impl_filename: GENERATED_IMPL_FILENAME,
                               spec_filename: GENERATED_PBT_FILENAME)
      if persist_dir
        FileUtils.mkdir_p(persist_dir)
        File.binwrite(File.join(persist_dir, impl_filename), impl_source)
        File.binwrite(File.join(persist_dir, spec_filename), pbt_spec_source)
      end

      Dir.mktmpdir("w238_rspec_live_") do |run_dir|
        impl_path = File.join(run_dir, impl_filename)
        spec_path = File.join(run_dir, spec_filename)
        trace_path = File.join(run_dir, "rspec_trace.jsonl")
        summary_path = File.join(run_dir, "pbt_summary.json")
        formatter_path = File.join(run_dir, "w238_trace_formatter.rb")
        options_path = File.join(run_dir, "empty_rspec_options")

        File.binwrite(impl_path, impl_source)
        File.binwrite(spec_path, pbt_spec_source)
        File.binwrite(formatter_path, trace_formatter_source)
        File.binwrite(options_path, "")

        env = {
          "W238_RSPEC_TRACE_OUT" => trace_path,
          "W238_PBT_SUMMARY_OUT" => summary_path,
          "SPEC_OPTS" => nil,
          "RUBYOPT" => nil,
          "RUBYLIB" => nil,
          "BUNDLE_GEMFILE" => nil,
          "RSPEC_CONFIG_PATH" => nil
        }

        command = [
          RbConfig.ruby,
          "-S", "rspec",
          "--options", options_path,
          "--order", "defined",
          "--require", formatter_path,
          "--format", TRACE_FORMATTER_NAME,
          spec_path
        ]

        stdout, stderr, status, timed_out = capture_subprocess(env, command, run_dir)
        raw_events = []
        if File.file?(trace_path)
          File.readlines(trace_path, encoding: "UTF-8").each do |line|
            next if line.strip.empty?

            raw_events << JSON.parse(line)
          rescue JSON::ParserError
            nil
          end
        end

        terminal = raw_events.select do |ev|
          %w[example_passed example_failed example_pending example_skipped].include?(ev["kind"])
        end
        events = terminal.each_with_index.map do |ev, idx|
          st = ev["status"].to_s
          {
            "id" => idx,
            "description" => ev["description"],
            "full_description" => ev["full_description"],
            "line_number" => ev["line_number"],
            "status" => st,
            "passed" => st == "passed",
            "exception_class" => ev["exception_class"],
            "exception_message" => redact(ev["exception_message"])
          }
        end

        suite_summary = raw_events.reverse.find { |ev| ev["kind"] == "suite_finished" } || {}
        pbt_stats =
          if File.file?(summary_path)
            JSON.parse(File.read(summary_path, encoding: "UTF-8"))
          else
            {}
          end

        {
          "generated_spec_file" => spec_filename,
          "generated_impl_file" => impl_filename,
          "generated_spec_sha256" => Digest::SHA256.hexdigest(pbt_spec_source),
          "exit_code" => status ? status.exitstatus : nil,
          "timed_out" => timed_out,
          "ruby_version" => RUBY_VERSION,
          "rspec_core_version" => suite_summary["rspec_core_version"],
          "rspec_expectations_version" => suite_summary["rspec_expectations_version"],
          "passed_count" => events.count { |e| e["status"] == "passed" },
          "failed_count" => events.count { |e| e["status"] == "failed" },
          "examples" => events,
          "pbt_stats" => pbt_stats,
          "stdout" => redact(stdout.to_s[0, 1500]),
          "stderr" => redact(stderr.to_s[0, 1500])
        }
      end
    end

    # ------------------------------------------------------------------
    # Live PR Boundary Diff Evaluation (base vs head)
    # ------------------------------------------------------------------

    def evaluate_pr_boundary_diff_live(base_source:, head_source:, base_limit:, head_limit:)
      witness = base_limit == head_limit ? nil : ([base_limit, head_limit].min + 1)
      probe_amounts = witness ? [witness - 1, witness, witness + 1] : [base_limit - 1, base_limit, base_limit + 1]

      eval_script = <<~'RUBY'
        # frozen_string_literal: true
        require "json"

        source_path = ENV.fetch("W238_DIFF_IMPL")
        probes = JSON.parse(ENV.fetch("W238_DIFF_PROBES"))
        load source_path
        out = {
          "approval_limit" => DiscountPolicy::APPROVAL_LIMIT,
          "probes" => probes.each_with_object({}) { |amt, h| h[amt.to_s] = DiscountPolicy.requires_approval?(amt) },
          "discount_101_10" => DiscountPolicy.apply_discount(101, 10)
        }
        puts JSON.generate(out)
      RUBY

      base_obs, head_obs = Dir.mktmpdir("w238_pr_diff_") do |diff_dir|
        runner_path = File.join(diff_dir, "probe.rb")
        base_path = File.join(diff_dir, "base_policy.rb")
        head_path = File.join(diff_dir, "head_policy.rb")
        File.binwrite(runner_path, eval_script)
        File.binwrite(base_path, base_source)
        File.binwrite(head_path, head_source)

        run_one = lambda do |impl_path|
          env = {
            "W238_DIFF_IMPL" => impl_path,
            "W238_DIFF_PROBES" => JSON.generate(probe_amounts),
            "RUBYOPT" => nil,
            "RUBYLIB" => nil,
            "BUNDLE_GEMFILE" => nil
          }
          out, err, st, timed_out = capture_subprocess(env, [RbConfig.ruby, runner_path], diff_dir)
          raise "PR diff probe failed: #{redact(err)}" unless st&.success? && !timed_out

          JSON.parse(out)
        end

        [run_one.call(base_path), run_one.call(head_path)]
      end

      differing = probe_amounts.select do |amt|
        base_obs.dig("probes", amt.to_s) != head_obs.dig("probes", amt.to_s)
      end

      {
        "changed" => (base_limit != head_limit) || (base_obs["discount_101_10"] != head_obs["discount_101_10"]),
        "base_approval_limit" => base_obs["approval_limit"],
        "head_approval_limit" => head_obs["approval_limit"],
        "exact_boundary_witness" => witness,
        "probe_amounts" => probe_amounts,
        "differing_probe_amounts" => differing,
        "base_probes" => base_obs["probes"],
        "head_probes" => head_obs["probes"],
        "base_at_witness" => witness ? base_obs.dig("probes", witness.to_s) : nil,
        "head_at_witness" => witness ? head_obs.dig("probes", witness.to_s) : nil,
        "base_discount_101_10" => base_obs["discount_101_10"],
        "head_discount_101_10" => head_obs["discount_101_10"]
      }
    end

    # ------------------------------------------------------------------
    # PR Stale & Diff Markdown Report Writer
    # ------------------------------------------------------------------

    def write_pr_report(dir, scenario:, status:, freshness:, recorded_manifest:, current_manifest:,
                        pbt_run: nil, pr_diff: nil, fail_closed_details: nil)
      lines = []
      lines << "# PR Specification Freshness & PBT Re-Verification Report"
      lines << ""
      lines << "- **Work ID**: `#{WORK_ID}`"
      lines << "- **Scenario**: `#{scenario}`"
      lines << "- **Verification Status**: `#{status}`"
      lines << "- **Freshness Status**: `#{freshness['status']}`"
      lines << "- **Stale Artifacts**: `#{freshness['stale_artifacts'].empty? ? 'none' : freshness['stale_artifacts'].join(', ')}`"
      lines << ""
      lines << "## Digest Freshness Manifest"
      lines << ""
      lines << "| Artifact | Recorded SHA256 (prefix) | Current SHA256 (prefix) | Match |"
      lines << "| --- | --- | --- | --- |"
      %w[source_sha256 schema_sha256 spec_sha256].each do |key|
        rec = recorded_manifest.is_a?(Hash) && recorded_manifest[key] ? recorded_manifest[key][0, 12] : "missing"
        cur = current_manifest.is_a?(Hash) && current_manifest[key] ? current_manifest[key][0, 12] : "missing"
        matched = recorded_manifest.is_a?(Hash) && current_manifest.is_a?(Hash) &&
                  recorded_manifest[key] && recorded_manifest[key] == current_manifest[key]
        lines << "| `#{key}` | `#{rec}` | `#{cur}` | `#{matched}` |"
      end

      if pr_diff
        lines << ""
        lines << "## PR Boundary Shift Diff (`base` vs `head`)"
        lines << ""
        lines << "- **Base Approval Limit**: `#{pr_diff['base_approval_limit']}`"
        lines << "- **Head Approval Limit**: `#{pr_diff['head_approval_limit']}`"
        lines << "- **Exact Boundary Shift Witness**: `#{pr_diff['exact_boundary_witness']}`"
        lines << ""
        lines << "| Amount | Base `requires_approval?` | Head `requires_approval?` | Shifted |"
        lines << "| --- | --- | --- | --- |"
        Array(pr_diff["probe_amounts"]).each do |amt|
          bval = pr_diff.dig("base_probes", amt.to_s)
          hval = pr_diff.dig("head_probes", amt.to_s)
          lines << "| `#{amt}` | `#{bval}` | `#{hval}` | `#{bval != hval}` |"
        end
      end

      if pbt_run
        stats = pbt_run["pbt_stats"] || {}
        lines << ""
        lines << "## Live RSpec PBT Execution"
        lines << ""
        lines << "- **Generated Spec**: `#{pbt_run['generated_spec_file']}`"
        lines << "- **RSpec Core**: `#{pbt_run['rspec_core_version']}`"
        lines << "- **Total Trials Executed**: `#{stats['total_trials_executed']}` (boundaries: `#{stats['boundary_count']}`, distinguishing: `#{stats['distinguishing_count']}`, seeded: `#{stats['seeded_trial_count']}`)"
        lines << "- **Examples Passed / Failed**: `#{pbt_run['passed_count']} / #{pbt_run['failed_count']}`"

        if stats["first_raw_counterexample"]
          raw = stats["first_raw_counterexample"]
          shrunk = stats["shrunk_counterexample"]
          lines << ""
          lines << "### Counterexample & Shrinking Trace"
          lines << ""
          lines << "- **Raw Failing Input**: `(price=#{raw['price']}, rate=#{raw['rate']})` -> observed `#{raw['observed_output']}` (measure `#{raw['measure']}`)"
          lines << "- **Shrunk Minimal Counterexample**: `(price=#{shrunk['price']}, rate=#{shrunk['rate']})` -> observed `#{shrunk['observed_output']}` (measure `#{shrunk['measure']}`)"
          lines << "- **Shrink Steps**: `#{Array(stats['shrink_steps']).length}`"
        end
      end

      if fail_closed_details
        lines << ""
        lines << "## Fail-Closed Gate Summary"
        lines << ""
        lines << "- **Unapproved Draft Status**: `#{fail_closed_details.dig('unapproved_draft', 'status')}`"
        lines << "- **Impure / Non-Deterministic Property Status**: `#{fail_closed_details.dig('nondeterministic_property', 'status')}` (`#{Array(fail_closed_details.dig('nondeterministic_property', 'impure_constructs')).join(', ')}`)"
        lines << "- **Missing Manifest Status**: `#{fail_closed_details.dig('missing_manifest', 'status')}`"
      end

      lines << ""
      lines << "## Honest Verification Boundaries"
      lines << ""
      lines << "- `normative_approved`: `false`"
      lines << "- `human_understanding_evaluation`: `not_run`"
      lines << "- `whole_program_unconditional_decision`: `unknown`"
      lines << "- `user_paths_redacted`: `true`"
      lines << ""

      markdown = redact(lines.join("\n"))
      FileUtils.mkdir_p(dir)
      File.binwrite(File.join(dir, PR_REPORT_FILENAME), markdown)
      {
        "file" => PR_REPORT_FILENAME,
        "sha256" => Digest::SHA256.hexdigest(markdown),
        "bytes" => markdown.bytesize,
        "lines" => markdown.lines.length
      }
    end

    # ------------------------------------------------------------------
    # Live Scenario Runners (5 Scenarios)
    # ------------------------------------------------------------------

    def run_live_scenario(scenario, document, dir)
      case scenario
      when "approved_spec_to_live_pbt_500_trials"
        run_scenario_1(document, dir)
      when "pr_boundary_diff_report_generation"
        run_scenario_2(document, dir)
      when "mutated_impl_stale_and_pbt_shrunk_counterexample"
        run_scenario_3(document, dir)
      when "schema_digest_drift_invalidates_freshness"
        run_scenario_4(document, dir)
      when "unapproved_draft_or_nondeterministic_pbt_fail_closed"
        run_scenario_5(document, dir)
      else
        raise ArgumentError, "unsupported scenario: #{scenario}"
      end
    end

    # Scenario 1: Approved spec -> standalone Ruby PBT RSpec (500 seeded + boundaries + distinguishing), live RSpec 3.13, fresh manifest
    def run_scenario_1(document, dir)
      approved_spec = build_approved_spec(document)
      manifest = compute_manifest(
        source_code: CLEAN_IMPL_SOURCE,
        schema_sql: BASE_SCHEMA_SOURCE,
        spec_doc: approved_spec
      )
      freshness = check_freshness(manifest, manifest)
      pbt_source = generate_ruby_pbt_spec(approved_spec)
      pbt_run = execute_live_pbt_rspec(
        impl_source: CLEAN_IMPL_SOURCE,
        pbt_spec_source: pbt_source,
        persist_dir: dir
      )

      stats = pbt_run.fetch("pbt_stats")
      expected_trials = approved_spec["boundary_inputs"].length +
                        approved_spec["distinguishing_inputs"].length +
                        approved_spec["trial_count"]
      ok = freshness["status"] == "fresh" &&
           pbt_run["exit_code"] == 0 &&
           !pbt_run["timed_out"] &&
           pbt_run["failed_count"] == 0 &&
           pbt_run["passed_count"] == 4 &&
           stats["total_trials_executed"] == expected_trials

      pr_report = write_pr_report(
        dir,
        scenario: "approved_spec_to_live_pbt_500_trials",
        status: ok ? "checked" : "unknown",
        freshness: freshness,
        recorded_manifest: manifest,
        current_manifest: manifest,
        pbt_run: pbt_run
      )

      {
        "initial_status" => ok ? "checked" : "unknown",
        "approved_spec" => approved_spec,
        "recorded_manifest" => manifest,
        "current_manifest" => manifest,
        "freshness" => freshness,
        "pbt_execution" => pbt_run,
        "pr_report" => pr_report,
        "fail_closed" => false,
        "counterexample_reproduced" => false
      }
    end

    # Scenario 2: PR boundary diff (`base` 100_000 vs `head` 99_999) + live RSpec PBT + PR Markdown report
    def run_scenario_2(document, dir)
      base_spec = build_approved_spec(document.merge("approval_limit" => 100_000))
      head_spec = build_approved_spec(document.merge("approval_limit" => 99_999))

      recorded_manifest = compute_manifest(
        source_code: CLEAN_IMPL_SOURCE,
        schema_sql: BASE_SCHEMA_SOURCE,
        spec_doc: base_spec
      )
      current_manifest = compute_manifest(
        source_code: HEAD_PR_LIMIT_SHIFT_IMPL_SOURCE,
        schema_sql: BASE_SCHEMA_SOURCE,
        spec_doc: head_spec
      )
      freshness = check_freshness(recorded_manifest, current_manifest)

      pr_diff = evaluate_pr_boundary_diff_live(
        base_source: CLEAN_IMPL_SOURCE,
        head_source: HEAD_PR_LIMIT_SHIFT_IMPL_SOURCE,
        base_limit: 100_000,
        head_limit: 99_999
      )

      pbt_source = generate_ruby_pbt_spec(head_spec)
      pbt_run = execute_live_pbt_rspec(
        impl_source: HEAD_PR_LIMIT_SHIFT_IMPL_SOURCE,
        pbt_spec_source: pbt_source,
        persist_dir: dir
      )

      ok = pr_diff["changed"] == true &&
           pr_diff["exact_boundary_witness"] == 100_000 &&
           pr_diff["base_at_witness"] == false &&
           pr_diff["head_at_witness"] == true &&
           pr_diff["differing_probe_amounts"] == [100_000] &&
           freshness["status"] == "stale" &&
           freshness["stale_artifacts"] == %w[source_sha256 spec_sha256] &&
           pbt_run["exit_code"] == 0 &&
           pbt_run["failed_count"] == 0

      pr_report = write_pr_report(
        dir,
        scenario: "pr_boundary_diff_report_generation",
        status: ok ? "checked" : "unknown",
        freshness: freshness,
        recorded_manifest: recorded_manifest,
        current_manifest: current_manifest,
        pbt_run: pbt_run,
        pr_diff: pr_diff
      )

      {
        "initial_status" => ok ? "checked" : "unknown",
        "base_spec" => base_spec,
        "head_spec" => head_spec,
        "recorded_manifest" => recorded_manifest,
        "current_manifest" => current_manifest,
        "freshness" => freshness,
        "pr_boundary_diff" => pr_diff,
        "pbt_execution" => pbt_run,
        "pr_report" => pr_report,
        "fail_closed" => false,
        "counterexample_reproduced" => false
      }
    end

    # Scenario 3: Mutated Ruby impl -> source_sha256 stale -> live RSpec PBT catches bug & shrinks to (50, 10)
    def run_scenario_3(document, dir)
      approved_spec = build_approved_spec(document)
      recorded_manifest = compute_manifest(
        source_code: CLEAN_IMPL_SOURCE,
        schema_sql: BASE_SCHEMA_SOURCE,
        spec_doc: approved_spec
      )
      current_manifest = compute_manifest(
        source_code: MUTATED_BUGGY_IMPL_SOURCE,
        schema_sql: BASE_SCHEMA_SOURCE,
        spec_doc: approved_spec
      )
      freshness = check_freshness(recorded_manifest, current_manifest)

      pbt_source = generate_ruby_pbt_spec(approved_spec)
      pbt_run = execute_live_pbt_rspec(
        impl_source: MUTATED_BUGGY_IMPL_SOURCE,
        pbt_spec_source: pbt_source,
        persist_dir: dir
      )

      stats = pbt_run.fetch("pbt_stats")
      raw_ce = stats["first_raw_counterexample"]
      shrunk_ce = stats["shrunk_counterexample"]
      shrink_steps = Array(stats["shrink_steps"])

      monotone_shrink = shrink_steps.length >= 2 &&
                        shrink_steps.each_cons(2).all? { |a, b| b["measure"] < a["measure"] }

      reproduced = freshness["status"] == "stale" &&
                   freshness["stale_artifacts"] == ["source_sha256"] &&
                   pbt_run["exit_code"] != 0 &&
                   pbt_run["failed_count"] >= 1 &&
                   raw_ce.is_a?(Hash) &&
                   shrunk_ce.is_a?(Hash) &&
                   shrunk_ce["price"] == 50 &&
                   shrunk_ce["rate"] == 10 &&
                   shrunk_ce["observed_output"] == 51 &&
                   shrunk_ce["measure"] == 60 &&
                   shrunk_ce["measure"] < raw_ce["measure"] &&
                   monotone_shrink

      pr_report = write_pr_report(
        dir,
        scenario: "mutated_impl_stale_and_pbt_shrunk_counterexample",
        status: reproduced ? "refuted" : "unknown",
        freshness: freshness,
        recorded_manifest: recorded_manifest,
        current_manifest: current_manifest,
        pbt_run: pbt_run
      )

      {
        "initial_status" => reproduced ? "refuted" : "unknown",
        "approved_spec" => approved_spec,
        "recorded_manifest" => recorded_manifest,
        "current_manifest" => current_manifest,
        "freshness" => freshness,
        "pbt_execution" => pbt_run,
        "counterexample" => {
          "raw" => raw_ce,
          "shrunk" => shrunk_ce,
          "shrink_steps" => shrink_steps,
          "strictly_decreasing_measure" => monotone_shrink,
          "reproduced_in_live_rspec" => reproduced
        },
        "pr_report" => pr_report,
        "fail_closed" => false,
        "counterexample_reproduced" => reproduced
      }
    end

    # Scenario 4: Schema digest drift -> deterministically flags stale_artifacts: ["schema_sha256"]
    def run_scenario_4(document, dir)
      approved_spec = build_approved_spec(document)
      recorded_manifest = compute_manifest(
        source_code: CLEAN_IMPL_SOURCE,
        schema_sql: BASE_SCHEMA_SOURCE,
        spec_doc: approved_spec
      )
      current_manifest = compute_manifest(
        source_code: CLEAN_IMPL_SOURCE,
        schema_sql: DRIFTED_SCHEMA_SOURCE,
        spec_doc: approved_spec
      )
      freshness = check_freshness(recorded_manifest, current_manifest)

      drifted = freshness["status"] == "stale" &&
                freshness["source_match"] == true &&
                freshness["spec_match"] == true &&
                freshness["schema_match"] == false &&
                freshness["stale_artifacts"] == ["schema_sha256"]

      pr_report = write_pr_report(
        dir,
        scenario: "schema_digest_drift_invalidates_freshness",
        status: drifted ? "refuted" : "unknown",
        freshness: freshness,
        recorded_manifest: recorded_manifest,
        current_manifest: current_manifest
      )

      {
        "initial_status" => drifted ? "refuted" : "unknown",
        "approved_spec" => approved_spec,
        "recorded_manifest" => recorded_manifest,
        "current_manifest" => current_manifest,
        "freshness" => freshness,
        "schema_drift" => {
          "base_schema_sha256" => recorded_manifest["schema_sha256"],
          "drifted_schema_sha256" => current_manifest["schema_sha256"],
          "stale_artifacts" => freshness["stale_artifacts"],
          "freshness_invalidated" => drifted
        },
        "pr_report" => pr_report,
        "fail_closed" => false,
        "counterexample_reproduced" => drifted
      }
    end

    # Scenario 5: Unapproved draft, non-deterministic/IO property, or missing manifest -> fail-closed `unknown`
    def run_scenario_5(document, dir)
      draft_spec = build_approved_spec(document).merge("approved" => false)
      impure_constructs = scan_impure_constructs(IMPURE_NONDETERMINISTIC_SOURCE)
      missing_freshness = check_freshness(nil, nil)

      fail_closed_details = {
        "unapproved_draft" => {
          "approved" => false,
          "pbt_certified" => false,
          "status" => "unknown",
          "reason" => "spec_not_approved"
        },
        "nondeterministic_property" => {
          "purity" => "io_and_unseeded_random",
          "impure_constructs" => impure_constructs,
          "pbt_certified" => false,
          "status" => "unknown",
          "reason" => "nondeterministic_or_io_bound_property"
        },
        "missing_manifest" => {
          "freshness" => missing_freshness,
          "pbt_certified" => false,
          "status" => "unknown",
          "reason" => "missing_digest_manifest"
        }
      }

      pr_report = write_pr_report(
        dir,
        scenario: "unapproved_draft_or_nondeterministic_pbt_fail_closed",
        status: "unknown",
        freshness: missing_freshness,
        recorded_manifest: nil,
        current_manifest: nil,
        fail_closed_details: fail_closed_details
      )

      {
        "initial_status" => "unknown",
        "draft_spec" => draft_spec,
        "freshness" => missing_freshness,
        "fail_closed_gates" => fail_closed_details,
        "pr_report" => pr_report,
        "fail_closed" => true,
        "counterexample_reproduced" => false
      }
    end

    # ------------------------------------------------------------------
    # Result Assembly & Honest Boundary Enforcement
    # ------------------------------------------------------------------

    def outcome_for_status(status)
      case status
      when "checked" then "checked"
      when "refuted" then "refuted"
      when "blocked" then "blocked"
      else "unknown"
      end
    end

    def build_result(scenario, initial_status, fixture, _document)
      {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "scenario" => scenario,
        "status" => initial_status,
        "verify_outcome" => outcome_for_status(initial_status),
        "checked" => initial_status == "checked",
        "refuted" => initial_status == "refuted",
        "proved" => false,
        "model_status" => initial_status,
        "reason" => nil,
        "lean_module" => LEAN_MODULE,
        "lean_theorems" => LEAN_THEOREMS.dup,
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "user_paths_redacted" => true,
        "normative_approved" => false,
        "human_understanding_evaluation" => "not_run"
      }.merge(ALWAYS_UNKNOWN).merge(fixture)
    end

    def unknown_document(reason, scenario: nil)
      {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "scenario" => scenario,
        "status" => "unknown",
        "verify_outcome" => "unknown",
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => true,
        "model_status" => "unknown",
        "reason" => redact(reason.to_s),
        "lean_module" => LEAN_MODULE,
        "lean_theorems" => LEAN_THEOREMS.dup,
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "user_paths_redacted" => true,
        "normative_approved" => false,
        "human_understanding_evaluation" => "not_run"
      }.merge(ALWAYS_UNKNOWN)
    end

    def apply_certificate_status!(result, certificate)
      cert_status = certificate["status"]
      if cert_status == "proved"
        # Preserve scenario verdict (checked / refuted / unknown)
      elsif cert_status == "blocked"
        result["status"] = "blocked"
        result["reason"] ||= certificate["reason"] || "lean_blocked"
      else
        result["status"] = "unknown"
        result["reason"] ||= certificate["reason"] || "certificate_not_proved"
      end

      if result["scenario"] == "unapproved_draft_or_nondeterministic_pbt_fail_closed"
        result["status"] = "unknown"
        result["fail_closed"] = true
      end

      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["verify_outcome"] = outcome_for_status(result["status"])
      result["proved"] = cert_status == "proved"
      result["model_status"] = result["status"]
      result["user_paths_redacted"] = true
      result["normative_approved"] = false
      result["human_understanding_evaluation"] = "not_run"
      result["whole_program_unconditional_decision"] = "unknown"
    end

    # ------------------------------------------------------------------
    # Lean 4 Certificate Generation & Tamper-Resistant Verification
    # ------------------------------------------------------------------

    def generate_certificate(scenario, result, dir)
      source = certificate_source(scenario, result)
      concrete_theorem = CONCRETE_THEOREMS.fetch(scenario)
      cert = verify_certificate(dir, CERT_FILENAME, source, expected_theorems: [concrete_theorem])
      cert.merge("concrete_theorem" => concrete_theorem, "lean_module" => LEAN_MODULE)
    end

    def lean_sysroot_libdir
      @lean_sysroot_libdir ||= begin
        out, _err, status = Open3.capture3("lean", "--print-libdir")
        status.success? ? out.strip : nil
      rescue SystemCallError
        nil
      end
    end

    def with_lean_path(root: repo_root)
      build_lib = File.join(root, ".lake", "build", "lib", "lean")
      vendor_lib = File.join(root, "vendor", "ruby-lean", "ruby-lean", ".lake", "build", "lib", "lean")
      old_lean_path = ENV["LEAN_PATH"]
      entries = [build_lib, vendor_lib, lean_sysroot_libdir, old_lean_path]
        .compact
        .map(&:to_s)
        .reject(&:empty?)
        .uniq
      ENV["LEAN_PATH"] = entries.join(File::PATH_SEPARATOR)
      yield
    ensure
      ENV["LEAN_PATH"] = old_lean_path
    end

    def verify_certificate(dir, filename, source, expected_theorems: nil)
      FileUtils.mkdir_p(dir)
      unless source.is_a?(String) && !source.empty?
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "empty_certificate_source"
        }
      end
      unless source.ascii_only?
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "non_ascii_certificate"
        }
      end
      if prohibited_certificate_source?(source)
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "forbidden_proof_token"
        }
      end
      unless source.match?(/^\s*import\s+#{Regexp.escape(LEAN_MODULE)}\b/)
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "missing_expected_import"
        }
      end
      if expected_theorems
        missing = Array(expected_theorems).reject do |name|
          source.match?(/^\s*theorem\s+#{Regexp.escape(name)}\b/)
        end
        unless missing.empty?
          return {
            "file" => filename,
            "status" => "unknown",
            "sha256" => Digest::SHA256.hexdigest(source),
            "reason" => "missing_expected_theorem",
            "missing_theorems" => missing
          }
        end
      end

      result = with_lean_path { GenAudit.verify(dir, filename, source) }
      result = result.merge("theorem_names" => Array(expected_theorems)) if expected_theorems
      sanitize_value(result)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_verification_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def verify_certificate_file(dir, filename = CERT_FILENAME,
                                expected_sha256: nil, expected_theorems: nil)
      path = File.join(dir, filename)
      unless File.file?(path)
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "certificate_missing"
        }
      end
      source = File.read(path, encoding: "UTF-8")
      digest = Digest::SHA256.hexdigest(source)
      if expected_sha256 && digest != expected_sha256
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => digest,
          "reason" => "certificate_sha256_mismatch"
        }
      end
      verify_certificate(dir, filename, source, expected_theorems: expected_theorems)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_read_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def certificate_intact?(dir, report)
      certificate = report["certificate"]
      return false unless certificate.is_a?(Hash)
      expected = certificate["sha256"]
      return false unless expected.is_a?(String)
      filename = certificate["file"]
      return false unless filename.is_a?(String)
      path = File.join(dir, filename)
      return false unless File.file?(path)

      Digest::SHA256.hexdigest(File.read(path, encoding: "UTF-8")) == expected
    end

    def strip_lean_comments(source)
      out = +""
      i = 0
      len = source.length
      block_depth = 0
      in_str = false
      while i < len
        ch = source[i]
        nxt = source[i + 1]
        if block_depth > 0
          if ch == "/" && nxt == "-"
            block_depth += 1
            i += 2
          elsif ch == "-" && nxt == "/"
            block_depth -= 1
            i += 2
          else
            out << "\n" if ch == "\n"
            i += 1
          end
        elsif in_str
          out << ch
          if ch == "\\" && i + 1 < len
            out << nxt
            i += 2
          elsif ch == "\""
            in_str = false
            i += 1
          else
            i += 1
          end
        else
          if ch == "/" && nxt == "-"
            block_depth = 1
            i += 2
          elsif ch == "-" && nxt == "-"
            i += 1 while i < len && source[i] != "\n"
          elsif ch == "\""
            in_str = true
            out << ch
            i += 1
          else
            out << ch
            i += 1
          end
        end
      end
      out
    end

    def prohibited_certificate_source?(source)
      cleaned = strip_lean_comments(source)
      cleaned.match?(FORBIDDEN_CERTIFICATE_TOKENS) || cleaned.match?(/^\s*axiom\b/)
    end

    def lean_string(value)
      escaped = value.to_s.each_char.map do |ch|
        case ch
        when "\\" then "\\\\"
        when "\"" then "\\\""
        when "\n" then "\\n"
        when "\r" then "\\r"
        when "\t" then "\\t"
        else ch
        end
      end.join
      "\"#{escaped}\""
    end

    def lean_pair_list(pairs)
      inner = Array(pairs).map { |p, r| "{ price := #{Integer(p)}, rate := #{Integer(r)} }" }.join(", ")
      "[#{inner}]"
    end

    def certificate_source(scenario, result)
      body =
        case scenario
        when "approved_spec_to_live_pbt_500_trials"
          lean_cert_s1_live_pbt(result)
        when "pr_boundary_diff_report_generation"
          lean_cert_s2_pr_diff(result)
        when "mutated_impl_stale_and_pbt_shrunk_counterexample"
          lean_cert_s3_mutated_stale_shrink(result)
        when "schema_digest_drift_invalidates_freshness"
          lean_cert_s4_schema_drift(result)
        when "unapproved_draft_or_nondeterministic_pbt_fail_closed"
          lean_cert_s5_fail_closed(result)
        else
          raise ArgumentError, "unsupported scenario"
        end
      "import #{LEAN_MODULE}\n\nopen SpecToPbtAndStaleSync\n\n#{body.rstrip}\n"
    end

    def lean_cert_s1_live_pbt(result)
      spec = result.fetch("approved_spec")
      rec = result.fetch("recorded_manifest")
      seed = Integer(spec.fetch("seed"))
      trials = Integer(spec.fetch("trial_count"))
      b_len = spec.fetch("boundary_inputs").length
      d_len = spec.fetch("distinguishing_inputs").length
      total = b_len + d_len + trials

      <<~LEAN
        def concreteManifestS1 : DigestManifest := {
          sourceDigest := #{lean_string(rec.fetch("source_sha256"))}
          schemaDigest := #{lean_string(rec.fetch("schema_sha256"))}
          specDigest := #{lean_string(rec.fetch("spec_sha256"))}
        }

        def concreteSpecS1 : ApprovedSpec := {
          approved := true
          purity := SpecPurity.deterministicPure
          manifest := some concreteManifestS1
          properties := [PropertyKind.boundedOutput, PropertyKind.zeroRateIdentity,
                         PropertyKind.fullRateZero, PropertyKind.approvalLimitThreshold]
          distinguishingInputs := #{lean_pair_list(spec.fetch("distinguishing_inputs"))}
          boundaryInputs := #{lean_pair_list(spec.fetch("boundary_inputs"))}
        }

        theorem concreteApprovedSpecToLivePbt500Trials :
            (generatePbtCases concreteSpecS1 #{seed} #{trials}).length = #{total} /\\
            List.Mem distinguishingPair101 (generatePbtCases concreteSpecS1 #{seed} #{trials}) /\\
            (checkFreshness (some concreteManifestS1) (some concreteManifestS1)).status = FreshnessStatus.fresh /\\
            (forall inp : PbtInput, discountSpecProp DiscountFormula.floorDiv100 inp = true) := by
          have h1 := generated_pbt_includes_all_boundaries_and_distinguishing_inputs concreteSpecS1 #{seed} #{trials}
          have h3 := digest_mutation_forces_stale_status concreteManifestS1 concreteManifestS1
          have hfresh : (checkFreshness (some concreteManifestS1) (some concreteManifestS1)).status =
              FreshnessStatus.fresh := h3.1.mpr (And.intro rfl (And.intro rfl rfl))
          have hdist : List.Mem distinguishingPair101 concreteSpecS1.distinguishingInputs := List.Mem.head _
          have hmem : List.Mem distinguishingPair101 (generatePbtCases concreteSpecS1 #{seed} #{trials}) :=
            h1.2.1 distinguishingPair101 hdist
          have hlen : (generatePbtCases concreteSpecS1 #{seed} #{trials}).length = #{total} := by
            rw [h1.2.2]
            rfl
          exact And.intro hlen (And.intro hmem (And.intro hfresh floorDiv100_satisfies_discountSpecProp))
      LEAN
    end

    def lean_cert_s2_pr_diff(_result)
      <<~LEAN
        theorem concretePrBoundaryDiffReportGeneration :
            (prBoundaryDiff basePolicy100k headPolicy99999).changed = true /\\
            (prBoundaryDiff basePolicy100k headPolicy99999).approvalBoundaryWitness = some 100000 /\\
            requiresApproval 100000 100000 = false /\\
            requiresApproval 99999 100000 = true /\\
            (forall a : Nat,
              (requiresApproval 100000 a != requiresApproval 99999 a) = true <-> a = 100000) := by
          have h4 := pr_boundary_diff_detects_exact_shift_witness basePolicy100k headPolicy99999
          exact And.intro rfl (And.intro h4.2.2.1 (And.intro h4.2.2.2.1 (And.intro h4.2.2.2.2.1 h4.2.2.2.2.2)))
      LEAN
    end

    def lean_cert_s3_mutated_stale_shrink(result)
      spec = result.fetch("approved_spec")
      rec = result.fetch("recorded_manifest")
      cur = result.fetch("current_manifest")
      seed = Integer(spec.fetch("seed"))
      trials = Integer(spec.fetch("trial_count"))

      <<~LEAN
        def recordedManifestS3 : DigestManifest := {
          sourceDigest := #{lean_string(rec.fetch("source_sha256"))}
          schemaDigest := #{lean_string(rec.fetch("schema_sha256"))}
          specDigest := #{lean_string(rec.fetch("spec_sha256"))}
        }

        def currentManifestS3 : DigestManifest := {
          sourceDigest := #{lean_string(cur.fetch("source_sha256"))}
          schemaDigest := #{lean_string(cur.fetch("schema_sha256"))}
          specDigest := #{lean_string(cur.fetch("spec_sha256"))}
        }

        def concreteSpecS3 : ApprovedSpec := {
          approved := true
          purity := SpecPurity.deterministicPure
          manifest := some recordedManifestS3
          properties := [PropertyKind.boundedOutput, PropertyKind.zeroRateIdentity,
                         PropertyKind.fullRateZero, PropertyKind.approvalLimitThreshold]
          distinguishingInputs := #{lean_pair_list(spec.fetch("distinguishing_inputs"))}
          boundaryInputs := #{lean_pair_list(spec.fetch("boundary_inputs"))}
        }

        theorem concreteMutatedImplStaleAndPbtShrunkCounterexample :
            (runStaleReverification concreteSpecS3 (some recordedManifestS3) (some currentManifestS3)
              DiscountFormula.buggyOffByOne #{seed} #{trials}).freshness = FreshnessStatus.stale /\\
            (runStaleReverification concreteSpecS3 (some recordedManifestS3) (some currentManifestS3)
              DiscountFormula.buggyOffByOne #{seed} #{trials}).status = VerifyStatus.refuted /\\
            List.Mem "source_sha256" (checkFreshness (some recordedManifestS3) (some currentManifestS3)).staleArtifacts /\\
            shrinkPair (discountSpecProp DiscountFormula.buggyOffByOne) distinguishingPair101 =
              { price := 50, rate := 10 } /\\
            discountSpecProp DiscountFormula.buggyOffByOne { price := 50, rate := 10 } = false /\\
            findSmallerFailing (discountSpecProp DiscountFormula.buggyOffByOne)
              { price := 50, rate := 10 } = none := by
          have hsrc : (recordedManifestS3.sourceDigest != currentManifestS3.sourceDigest) = true := by decide
          have hdist : List.Mem distinguishingPair101 concreteSpecS3.distinguishingInputs := List.Mem.head _
          have h5 := stale_reverification_catches_mutated_impl_violation
            concreteSpecS3 recordedManifestS3 currentManifestS3 #{seed} #{trials} rfl rfl hdist hsrc
          have h3 := digest_mutation_forces_stale_status recordedManifestS3 currentManifestS3
          have hmin := buggyOffByOne_minimal_counterexample_is_50_10
          exact And.intro h5.1 (And.intro h5.2.1 (And.intro (h3.2.2.1 hsrc)
            (And.intro hmin.1 (And.intro hmin.2.1 hmin.2.2))))
      LEAN
    end

    def lean_cert_s4_schema_drift(result)
      rec = result.fetch("recorded_manifest")
      cur = result.fetch("current_manifest")

      <<~LEAN
        def recordedManifestS4 : DigestManifest := {
          sourceDigest := #{lean_string(rec.fetch("source_sha256"))}
          schemaDigest := #{lean_string(rec.fetch("schema_sha256"))}
          specDigest := #{lean_string(rec.fetch("spec_sha256"))}
        }

        def currentManifestS4 : DigestManifest := {
          sourceDigest := #{lean_string(cur.fetch("source_sha256"))}
          schemaDigest := #{lean_string(cur.fetch("schema_sha256"))}
          specDigest := #{lean_string(cur.fetch("spec_sha256"))}
        }

        theorem concreteSchemaDriftInvalidatesFreshness :
            (checkFreshness (some recordedManifestS4) (some currentManifestS4)).status = FreshnessStatus.stale /\\
            (checkFreshness (some recordedManifestS4) (some currentManifestS4)).staleArtifacts = ["schema_sha256"] /\\
            List.Mem "schema_sha256" (checkFreshness (some recordedManifestS4) (some currentManifestS4)).staleArtifacts := by
          have hsch : (recordedManifestS4.schemaDigest != currentManifestS4.schemaDigest) = true := by decide
          have h3 := digest_mutation_forces_stale_status recordedManifestS4 currentManifestS4
          exact And.intro (h3.2.1 (Or.inr (Or.inl hsch))) (And.intro rfl (h3.2.2.2.1 hsch))
      LEAN
    end

    def lean_cert_s5_fail_closed(_result)
      <<~LEAN
        def draftSpecS5 : ApprovedSpec := {
          approved := false
          purity := SpecPurity.deterministicPure
          manifest := none
          properties := [PropertyKind.boundedOutput]
          distinguishingInputs := [distinguishingPair101]
          boundaryInputs := [{ price := 0, rate := 0 }]
        }

        def impureIoSpecS5 : ApprovedSpec := {
          approved := true
          purity := SpecPurity.ioDependent
          manifest := none
          properties := [PropertyKind.boundedOutput]
          distinguishingInputs := [distinguishingPair101]
          boundaryInputs := [{ price := 0, rate := 0 }]
        }

        def unseededRandSpecS5 : ApprovedSpec := {
          approved := true
          purity := SpecPurity.unseededRandom
          manifest := none
          properties := [PropertyKind.boundedOutput]
          distinguishingInputs := [distinguishingPair101]
          boundaryInputs := [{ price := 0, rate := 0 }]
        }

        def pureMissingManifestSpecS5 : ApprovedSpec := {
          approved := true
          purity := SpecPurity.deterministicPure
          manifest := none
          properties := [PropertyKind.boundedOutput]
          distinguishingInputs := [distinguishingPair101]
          boundaryInputs := [{ price := 0, rate := 0 }]
        }

        theorem concreteUnapprovedOrNondeterministicPbtFailClosed :
            (runStaleReverification draftSpecS5 none none DiscountFormula.floorDiv100 1 10).status = VerifyStatus.unknown /\\
            (runStaleReverification draftSpecS5 none none DiscountFormula.floorDiv100 1 10).normativeApproved = false /\\
            (runStaleReverification impureIoSpecS5 none none DiscountFormula.floorDiv100 1 10).status = VerifyStatus.unknown /\\
            (runStaleReverification unseededRandSpecS5 none none DiscountFormula.floorDiv100 1 10).status = VerifyStatus.unknown /\\
            (runStaleReverification pureMissingManifestSpecS5 none none DiscountFormula.floorDiv100 1 10).status = VerifyStatus.unknown /\\
            (runStaleReverification pureMissingManifestSpecS5 none none DiscountFormula.floorDiv100 1 10).freshness = FreshnessStatus.unknown := by
          have hd := unapproved_or_nondeterministic_pbt_fails_closed draftSpecS5 none none DiscountFormula.floorDiv100 1 10
          have hio := unapproved_or_nondeterministic_pbt_fails_closed impureIoSpecS5 none none DiscountFormula.floorDiv100 1 10
          have hrnd := unapproved_or_nondeterministic_pbt_fails_closed unseededRandSpecS5 none none DiscountFormula.floorDiv100 1 10
          have hmiss := unapproved_or_nondeterministic_pbt_fails_closed pureMissingManifestSpecS5 none none DiscountFormula.floorDiv100 1 10
          exact And.intro (hd.2.1 rfl)
            (And.intro hd.1
              (And.intro (hio.2.2.1 (by decide))
                (And.intro (hrnd.2.2.1 (by decide))
                  (And.intro (hmiss.2.2.2 (Or.inl rfl)).1 (hmiss.2.2.2 (Or.inl rfl)).2))))
      LEAN
    end

    # ------------------------------------------------------------------
    # PII and User-Home Path Redaction
    # ------------------------------------------------------------------

    def redact(text)
      return nil if text.nil?

      s = text.to_s.dup
      s.gsub!(/[A-Za-z]:\\Users\\[^\s"'<>|]+/i, "<REDACTED_USER_PATH>")
      s.gsub!(%r{[A-Za-z]:/Users/[^\s"'<>|]+}i, "<REDACTED_USER_PATH>")
      s.gsub!(%r{/Users/[^\s"'<>|]+}, "<REDACTED_USER_PATH>")
      s.gsub!(%r{/home/[^\s"'<>|]+}, "<REDACTED_USER_PATH>")
      s.gsub!(/\b[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}\b/, "<REDACTED_EMAIL>")
      s.gsub!(/Bearer\s+[A-Za-z0-9._\-~+\/=]+/i, "Bearer <REDACTED_TOKEN>")
      s
    end

    def sanitize_value(value)
      case value
      when String
        redact(value)
      when Array
        value.map { |v| sanitize_value(v) }
      when Hash
        value.each_with_object({}) do |(k, v), acc|
          acc[redact(k.to_s)] = sanitize_value(v)
        end
      else
        value
      end
    end
  end
end
