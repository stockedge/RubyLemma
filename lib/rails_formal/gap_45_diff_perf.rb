# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "rbconfig"
require "thread"
require "timeout"
require_relative "proof_carrying"
require_relative "semantic_diff"

module RailsFormal
  # Issue #45 (GAP.45.1 / GAP.45.2):
  # - Deterministic small/large neutral Rails-style checkout fixtures with four
  #   change classes: local, shared_dependency, schema_change, toolchain_change.
  # - A real file-backed incremental verifier reusing #61 ProofCarrying::Incremental
  #   cache keys/reusability and #40 SemanticDiff expression comparison.
  # - A bounded-worker benchmark engine that separates cold/warm runs, queue
  #   wait time and execution time, p50/p95, failure rate, timeout count, and
  #   runner specification. The #50 warm p95 <= 300s goal never excludes timeouts.
  # - Resume after interrupted/corrupted/stale cache artifacts on real temporary
  #   directories, with exact invalidation of dependent evidence.
  module Gap45DiffPerf
    VERSION = "1.0.0"
    ISSUE_ID = 45
    WORK_IDS = %w[GAP.45.1 GAP.45.2].freeze
    SCHEMA_VERSION = 1
    REPORT_KIND = "rails_formal_gap_45_diff_perf_report"
    RECOVERY_KIND = "rails_formal_gap_45_recovery_report"

    SEMANTIC_VERSION = "gap45_pr_diff_v1"
    GENERATOR_VERSION = "gap45_fixture_generator_v1"
    CHECKER_VERSION = "gap45_incremental_checker_v1"
    RUNNER_ID = "gap45_diff_perf_runner"
    SCOPE = "pr_diff_perf"

    SIZES = %w[small large].freeze
    CHANGE_TYPES = %w[local shared_dependency schema_change toolchain_change].freeze
    CACHE_MODES = %w[cold warm].freeze
    PROPERTY_COUNTS = { "small" => 3, "large" => 16 }.freeze

    MINIMUM_ITERATIONS = 20
    DEFAULT_ITERATIONS = 20
    DEFAULT_PARALLELISM = 2
    DEFAULT_MAX_MEMORY_MB = 512
    DEFAULT_TIMEOUT_SECONDS = 300.0
    PR_GOAL_P95_SECONDS = 300.0

    SHARED_A = "app/policies/shared_a.rb"
    SHARED_B = "app/policies/shared_b.rb"
    SCHEMA_PATH = "db/schema.rb"
    BASE_MIGRATION_PATH = "db/migrate/20261215000001_create_approval_requests.rb"
    SCHEMA_MIGRATION_PATH = "db/migrate/20261215000002_add_decision_note.rb"
    CONTRACT_PATH = "formal/contract.json"
    DOMAINS_PATH = "formal/domains.json"

    INVENTORY_CHECK = "inventory:change-mapping"
    DEPENDENCY_CHECK = "dependency:lockfile"
    TOOLCHAIN_CHECK = "toolchain:compatibility"
    SCHEMA_CHECK = "schema:consistency"

    class InvalidInput < ArgumentError; end
    class SimulatedInterruption < StandardError; end

    module_function

    def normalize_rel(path)
      path.to_s.tr("\\", "/").sub(%r{\A\./}, "")
    end

    def sha256_text(text)
      Digest::SHA256.hexdigest(text.to_s)
    end

    def now_monotonic
      Process.clock_gettime(Process::CLOCK_MONOTONIC)
    end

    def percentile(values, pct)
      clean = Array(values).compact.map(&:to_f).sort
      return nil if clean.empty?
      return clean.first if clean.length == 1

      rank = (pct / 100.0) * (clean.length - 1)
      lower = rank.floor
      upper = rank.ceil
      return clean[lower] if lower == upper

      clean[lower] + ((clean[upper] - clean[lower]) * (rank - lower))
    end

    def stats(values)
      clean = Array(values).compact.map(&:to_f)
      p50 = percentile(clean, 50)
      p95 = percentile(clean, 95)
      {
        "count" => clean.length,
        "p50_ms" => p50 && p50.round(3),
        "p95_ms" => p95 && p95.round(3),
        "min_ms" => clean.min&.round(3),
        "max_ms" => clean.max&.round(3),
        "mean_ms" => clean.empty? ? nil : (clean.sum / clean.length).round(3),
        "p50_seconds" => p50 && (p50 / 1000.0).round(6),
        "p95_seconds" => p95 && (p95 / 1000.0).round(6)
      }
    end

    # A file-backed cache entry/output store. Every check owns one output file
    # and one cache manifest file, written atomically (temp file + rename), so a
    # parallel worker interruption cannot tear another check's evidence. The
    # manifest/output formats are ProofCarrying::Incremental schema 3 artifacts.
    class CacheStore
      attr_reader :dir

      def initialize(dir)
        @dir = File.expand_path(dir.to_s)
      end

      def safe_name(check_id)
        check_id.to_s.gsub(/[^A-Za-z0-9_.-]/, "_")
      end

      def entry_path(check_id)
        File.join(@dir, "entries", "#{safe_name(check_id)}.json")
      end

      def output_path(check_id)
        File.join(@dir, "outputs", "#{safe_name(check_id)}.json")
      end

      def read_entry(check_id)
        path = entry_path(check_id)
        return [nil, nil] unless File.file?(path)

        raw = File.binread(path)
        parsed = JSON.parse(raw)
        return [nil, "cache manifest is not a JSON object"] unless parsed.is_a?(Hash)

        [parsed, nil]
      rescue JSON::ParserError, EncodingError => error
        [nil, "corrupt cache manifest: #{error.class}: #{error.message}"]
      rescue SystemCallError => error
        [nil, "unreadable cache manifest: #{error.class}: #{error.message}"]
      end

      def read_output(check_id)
        path = output_path(check_id)
        return nil unless File.file?(path)

        parsed = JSON.parse(File.binread(path))
        parsed.is_a?(Hash) ? parsed : nil
      rescue JSON::ParserError, EncodingError, SystemCallError
        nil
      end

      def write_atomic(path, content)
        FileUtils.mkdir_p(File.dirname(path))
        temp = "#{path}.tmp.#{Process.pid}.#{Thread.current.object_id}.#{rand(1_000_000)}"
        File.open(temp, "wb") do |file|
          file.write(content)
          file.flush
          file.fsync
        end
        begin
          File.rename(temp, path)
        rescue Errno::EEXIST, Errno::EACCES, Errno::EPERM
          File.delete(path) if File.exist?(path)
          File.rename(temp, path)
        end
      ensure
        File.delete(temp) if temp && File.exist?(temp)
      end

      # Writes the passing output record first and its manifest second. The
      # optional fault injector is used only by recovery tests to simulate a
      # process/worker dying between those two atomic writes.
      def write_passed(check_id:, check_result:, key:, inputs:, contracts:, toolchain:, target:,
                      fault_injector: nil)
        output_path = output_path(check_id)
        entry_path = entry_path(check_id)
        fault_injector&.call(:before_output_write, check_id, output_path)
        output_document = {
          "schema_version" => ProofCarrying::CACHE_OUTPUT_SCHEMA_VERSION,
          "kind" => ProofCarrying::CACHE_OUTPUT_KIND,
          "status" => "passed",
          "exit_code" => 0,
          "skipped" => false,
          "runs" => 1,
          "failures" => 0,
          "errors" => 0,
          "skips" => 0,
          "result" => "passed",
          "target" => target,
          "check_result" => check_result
        }
        write_atomic(output_path, "#{JSON.pretty_generate(output_document)}\n")
        fault_injector&.call(:after_output_before_manifest, check_id, output_path)

        digest = ProofCarrying.digest_file(output_path)
        manifest = ProofCarrying::Incremental.cache_manifest(
          key: key, inputs: inputs, outputs: { output_path => digest },
          generator_version: GENERATOR_VERSION, contracts: contracts,
          checker_version: CHECKER_VERSION, target: target,
          runner: { "id" => RUNNER_ID, "provenance" => "trusted_runner" },
          checks: [{ "name" => check_id, "status" => "passed", "exit_code" => 0, "skipped" => false }],
          toolchain: toolchain, semantic_version: SEMANTIC_VERSION, scope: SCOPE
        )
        fault_injector&.call(:before_manifest_write, check_id, entry_path)
        write_atomic(entry_path, "#{JSON.pretty_generate(manifest)}\n")
        fault_injector&.call(:after_manifest_write, check_id, entry_path)
        manifest
      end
    end

    # Deterministic neutral Rails-style checkout fixture set.
    class Fixture
      attr_reader :size, :root, :base_dir, :head_dirs, :properties, :baseline_revision

      def initialize(size, workspace)
        raise InvalidInput, "unknown fixture size #{size.inspect}" unless SIZES.include?(size)

        @size = size
        @root = File.join(File.expand_path(workspace.to_s), "fixtures", size)
        @base_dir = File.join(@root, "base")
        @head_dirs = {}
        @properties = (1..PROPERTY_COUNTS.fetch(size)).to_a
        @baseline_revision = sha256_text("gap45_fixture_#{size}_v1")[0, 40]
        build!
      end

      def property_id(index)
        format("property_%02d", index)
      end

      def property_path(index)
        "app/policies/#{property_id(index)}.rb"
      end

      def property_check_id(index)
        "property:#{property_id(index)}"
      end

      def threshold(index)
        100 + index
      end

      def property_depends_on_shared_a?(index)
        index.even?
      end

      def property_depends_on_shared_b?(index)
        index.odd?
      end

      def property_uses_schema?(index)
        (index % 3).zero?
      end

      def property_check_ids
        @properties.map { |index| property_check_id(index) }
      end

      def check_ids
        [INVENTORY_CHECK, DEPENDENCY_CHECK, TOOLCHAIN_CHECK, SCHEMA_CHECK] + property_check_ids
      end

      def base_files
        @base_files ||= build_base_files
      end

      def head_files(change)
        @head_files ||= {}
        @head_files[change] ||= build_head_files(change)
      end

      def head_dir(change)
        @head_dirs.fetch(change)
      end

      def changed_paths(change)
        base = base_files
        head = head_files(change)
        (base.keys | head.keys).sort.select { |path| base[path] != head[path] }
      end

      def mapping
        @mapping ||= begin
          inventory = [INVENTORY_CHECK]
          all_checks = check_ids
          all_props = property_check_ids
          even_props = @properties.select(&:even?).map { |i| property_check_id(i) }
          odd_props = @properties.select(&:odd?).map { |i| property_check_id(i) }
          schema_props = @properties.select { |i| property_uses_schema?(i) }.map { |i| property_check_id(i) }
          map = {
            SHARED_A => (even_props + inventory).uniq,
            SHARED_B => (odd_props + inventory).uniq,
            SCHEMA_PATH => ([SCHEMA_CHECK] + schema_props + inventory).uniq,
            "db/migrate/*" => ([SCHEMA_CHECK] + schema_props + inventory).uniq,
            CONTRACT_PATH => (all_props + inventory).uniq,
            DOMAINS_PATH => (all_props + inventory).uniq,
            "Gemfile" => ([DEPENDENCY_CHECK] + inventory).uniq,
            "Gemfile.lock" => all_checks.dup,
            ".ruby-version" => all_checks.dup,
            "lean-toolchain" => all_checks.dup
          }
          @properties.each do |index|
            map[property_path(index)] = ([property_check_id(index)] + inventory).uniq
          end
          map
        end
      end

      def expected_affected_check_ids(change)
        Gap45DiffPerf.invalidation_plan(self, changed_paths: changed_paths(change)).fetch("required_check_ids")
      end

      private

      def sha256_text(text)
        Gap45DiffPerf.sha256_text(text)
      end

      def build!
        FileUtils.rm_rf(@root)
        write_files(@base_dir, base_files)
        CHANGE_TYPES.each do |change|
          dir = File.join(@root, "head_#{change}")
          write_files(dir, head_files(change))
          @head_dirs[change] = dir
        end
      end

      def write_files(root, files)
        FileUtils.mkdir_p(root)
        files.sort.each do |relative, content|
          path = File.join(root, relative)
          FileUtils.mkdir_p(File.dirname(path))
          File.binwrite(path, content)
        end
      end

      def build_base_files
        files = {
          ".ruby-version" => "4.0.10\n",
          "Gemfile" => "source \"https://rubygems.org\"\ngem \"rails\", \"~> 8.0\"\n",
          "Gemfile.lock" => lockfile_content("8.0.5.2"),
          "lean-toolchain" => "leanprover/lean4:v4.36.0\n",
          "config/routes.rb" => <<~RUBY,
            Rails.application.routes.draw do
              post "/approval_requests", to: "approval_requests#create"
            end
          RUBY
          "app/controllers/requests_controller.rb" => <<~RUBY,
            class RequestsController < ApplicationController
              def create
                render json: { status: "pending" }
              end
            end
          RUBY
          SHARED_A => shared_content("SharedPolicyA"),
          SHARED_B => shared_content("SharedPolicyB"),
          SCHEMA_PATH => schema_content(false),
          BASE_MIGRATION_PATH => base_migration_content,
          CONTRACT_PATH => "#{JSON.pretty_generate(contract_document)}\n",
          DOMAINS_PATH => "#{JSON.pretty_generate(domains_document)}\n"
        }
        @properties.each do |index|
          files[property_path(index)] = property_content(index, false)
        end
        files
      end

      def build_head_files(change)
        files = base_files.dup
        case change
        when "local"
          files[property_path(1)] = property_content(1, true)
        when "shared_dependency"
          files[SHARED_A] = shared_content("SharedPolicyA", true)
        when "schema_change"
          files[SCHEMA_PATH] = schema_content(true)
          files[SCHEMA_MIGRATION_PATH] = schema_migration_content
        when "toolchain_change"
          files["Gemfile.lock"] = lockfile_content("8.0.5.3")
        else
          raise InvalidInput, "unknown change type #{change.inspect}"
        end
        files
      end

      def contract_document
        {
          "schema_version" => 1,
          "expressions" => @properties.map do |index|
            { "id" => property_id(index), "source" => "amount <= #{threshold(index)}" }
          end,
          "invariants" => [],
          "operations" => []
        }
      end

      def domains_document
        @properties.to_h do |index|
          t = threshold(index)
          [property_id(index), { "amount" => [t - 1, t, t + 1] }]
        end
      end

      def property_content(index, refactor)
        klass = "Property#{format('%02d', index)}Policy"
        body = refactor ? "limit >= amount" : "amount <= limit"
        <<~RUBY
          # frozen_string_literal: true

          class #{klass}
            def self.allowed?(amount)
              limit = #{threshold(index)}
              #{body}
            end
          end
        RUBY
      end

      def shared_content(module_name, refactor = false)
        default_line = refactor ? "DEFAULT_LIMIT = 50 * 2" : "DEFAULT_LIMIT = 100"
        comparison = refactor ? "limit >= amount" : "amount <= limit"
        <<~RUBY
          # frozen_string_literal: true

          module #{module_name}
            #{default_line}

            def self.permitted?(amount, limit = DEFAULT_LIMIT)
              #{comparison}
            end
          end
        RUBY
      end

      def schema_content(decision_note)
        version = decision_note ? "2026_12_15_000002" : "2026_12_15_000001"
        lines = [
          "ActiveRecord::Schema[8.0].define(version: #{version}) do",
          "  create_table \"approval_requests\", force: :cascade do |t|",
          "    t.integer \"amount\", null: false",
          "    t.string \"status\", default: \"pending\", null: false"
        ]
        lines << "    t.string \"decision_note\", default: \"\", null: false" if decision_note
        lines.concat([
          "    t.datetime \"created_at\", null: false",
          "    t.datetime \"updated_at\", null: false",
          "  end",
          "end"
        ])
        "#{lines.join("\n")}\n"
      end

      def base_migration_content
        <<~RUBY
          class CreateApprovalRequests < ActiveRecord::Migration[8.0]
            def change
              create_table :approval_requests do |t|
                t.integer :amount, null: false
                t.string :status, default: "pending", null: false
                t.timestamps
              end
            end
          end
        RUBY
      end

      def schema_migration_content
        <<~RUBY
          class AddDecisionNote < ActiveRecord::Migration[8.0]
            def change
              add_column :approval_requests, :decision_note, :string, default: "", null: false
            end
          end
        RUBY
      end

      def lockfile_content(rails_version)
        <<~LOCK
          GEM
            remote: https://rubygems.org/
            specs:
              rails (#{rails_version})

          PLATFORMS
            ruby

          DEPENDENCIES
            rails (~> 8.0)
        LOCK
      end
    end

    # Plans invalidation from changed paths using ProofCarrying::Incremental's
    # existing unmapped-path fallback. Unmapped paths never skip checks.
    def invalidation_plan(fixture, changed_paths:)
      changed = Array(changed_paths).map { |path| normalize_rel(path) }.uniq.sort
      affected = ProofCarrying::Incremental.affected_properties(
        changed_paths: changed, mapping: fixture.mapping
      )
      full = affected.fetch("full_verification_required") == true
      required = full ? fixture.check_ids.sort : affected.fetch("properties").sort
      {
        "changed_paths" => changed,
        "mapping_status" => affected.fetch("status"),
        "affected_check_ids" => affected.fetch("properties").sort,
        "unmapped_changed_paths" => affected.fetch("unmapped").sort,
        "full_verification_required" => full,
        "fallback_full" => full,
        "safe_to_skip_unmapped" => false,
        "required_check_ids" => required
      }
    end

    # Incremental/full verification over one fixture pair and real cache files.
    class Verifier
      attr_reader :fixture, :base_dir, :head_dir, :cache_dir, :parallelism,
                  :timeout_seconds, :max_memory_mb, :scope

      def initialize(fixture:, base_dir:, head_dir:, cache_dir: nil, parallelism: 1,
                     timeout_seconds: DEFAULT_TIMEOUT_SECONDS, max_memory_mb: DEFAULT_MAX_MEMORY_MB,
                     fault_injector: nil, check_overrides: {}, changed_paths: nil, clock: nil)
        unless timeout_seconds.is_a?(Numeric) && timeout_seconds.positive?
          raise InvalidInput, "timeout_seconds must be a positive number"
        end
        unless parallelism.is_a?(Integer) && parallelism.positive?
          raise InvalidInput, "parallelism must be a positive integer"
        end

        @fixture = fixture
        @base_dir = File.realpath(base_dir.to_s)
        @head_dir = File.realpath(head_dir.to_s)
        @cache_dir = cache_dir ? File.expand_path(cache_dir.to_s) : nil
        @cache_store = @cache_dir ? CacheStore.new(@cache_dir) : nil
        @parallelism = parallelism
        @timeout_seconds = timeout_seconds
        @max_memory_mb = max_memory_mb
        @scope = SCOPE
        @fault_injector = fault_injector
        @check_overrides = check_overrides || {}
        @changed_paths_override = changed_paths
        @clock = clock || -> { Gap45DiffPerf.now_monotonic }
      end

      def full_run(changed_paths: nil, write_cache: false)
        run(mode: "full", changed_paths: changed_paths, write_cache: write_cache)
      end

      def incremental_run(changed_paths: nil, write_cache: true)
        run(mode: "incremental", changed_paths: changed_paths, write_cache: write_cache)
      end

      def safe_name(check_id)
        @cache_store.safe_name(check_id)
      end

      private

      def run(mode:, changed_paths:, write_cache:)
        started = @clock.call
        changed = resolve_changed_paths(changed_paths)
        plan = Gap45DiffPerf.invalidation_plan(@fixture, changed_paths: changed)
        fallback = plan.fetch("fallback_full")
        @active_mode = mode
        @active_write_cache = write_cache == true
        @active_fallback = fallback
        @active_unmapped = plan.fetch("unmapped_changed_paths")

        queue = Queue.new
        jobs = @fixture.check_ids.each_with_index.map do |check_id, index|
          job = { "check_id" => check_id, "index" => index, "queued_at" => @clock.call }
          queue << job
          job
        end
        results = Array.new(jobs.length)
        mutex = Mutex.new
        worker_count = [@parallelism, jobs.length].min
        threads = worker_count.times.map do
          Thread.new do
            loop do
              job = begin
                queue.pop(true)
              rescue ThreadError
                break
              end
              record = process_with_timing(job)
              mutex.synchronize { results[job.fetch("index")] = record }
            end
          end
        end
        threads.each(&:join)
        finished = @clock.call

        records = results.compact
        result_by_id = records.to_h { |record| [record.fetch("check_id"), record] }
        timed_out_ids = records.select { |record| record["timed_out"] == true }.map { |record| record["check_id"] }
        interrupted_ids = records.select { |record| record["status"] == "interrupted" }.map { |record| record["check_id"] }
        error_ids = records.select { |record| record["status"] == "error" }.map { |record| record["check_id"] }
        verification_failed_ids = records.select { |record| record["status"] == "failed" }.map { |record| record["check_id"] }
        rerun_ids = records.select { |record| record["executed"] == true && record["reused"] != true }
                             .map { |record| record["check_id"] }
        reused_ids = records.select { |record| record["reused"] == true }.map { |record| record["check_id"] }
        peak_rss = ProofCarrying.peak_rss_kb
        within_memory = peak_rss.nil? ? nil : peak_rss <= (@max_memory_mb.to_i * 1024)

        verdict = aggregate_verdict(records, fallback_full: fallback, unmapped: @active_unmapped)
        {
          "mode" => mode,
          "scope" => @scope,
          "parallelism" => @parallelism,
          "timeout_seconds" => @timeout_seconds,
          "max_memory_mb" => @max_memory_mb,
          "cache_dir" => @cache_dir,
          "cache_writes_enabled" => @active_write_cache,
          "changed_paths" => changed,
          "changed_paths_override" => changed_paths.nil? ? false : true,
          "fallback_full" => fallback,
          "unmapped_changed_paths" => @active_unmapped,
          "expected_affected_check_ids" => plan.fetch("affected_check_ids"),
          "required_check_ids" => plan.fetch("required_check_ids"),
          "verdict" => verdict,
          "checks_total" => records.length,
          "checks_executed" => rerun_ids.length,
          "checks_reused" => reused_ids.length,
          "rerun_check_ids" => rerun_ids,
          "reused_check_ids" => reused_ids,
          "completed_check_ids" => records.select { |r| r["status"] == "passed" }.map { |r| r["check_id"] },
          "timed_out" => !timed_out_ids.empty?,
          "timeout_check_ids" => timed_out_ids,
          "interrupted_check_ids" => interrupted_ids,
          "error_check_ids" => error_ids,
          "verification_failed_check_ids" => verification_failed_ids,
          "check_verdicts" => check_verdicts(result_by_id),
          "check_records" => records,
          "wall_ms" => ((finished - started) * 1000.0).round(3),
          "wait_ms" => records.sum { |record| record["wait_ms"].to_f }.round(3),
          "execution_ms" => records.sum { |record| record["execution_ms"].to_f }.round(3),
          "peak_rss_kb" => peak_rss,
          "within_max_memory" => within_memory
        }
      rescue Errno::ENOENT, Errno::EACCES, JSON::ParserError => error
        {
          "mode" => mode,
          "scope" => @scope,
          "parallelism" => @parallelism,
          "verdict" => "error",
          "error" => "#{error.class}: #{error.message}",
          "checks_total" => @fixture.check_ids.length,
          "checks_executed" => 0,
          "checks_reused" => 0,
          "rerun_check_ids" => [],
          "reused_check_ids" => [],
          "completed_check_ids" => [],
          "timed_out" => false,
          "timeout_check_ids" => [],
          "interrupted_check_ids" => [],
          "error_check_ids" => [],
          "verification_failed_check_ids" => [],
          "check_verdicts" => {},
          "check_records" => [],
          "wall_ms" => 0.0,
          "wait_ms" => 0.0,
          "execution_ms" => 0.0,
          "peak_rss_kb" => nil,
          "within_max_memory" => nil
        }
      end

      def process_with_timing(job)
        check_id = job.fetch("check_id")
        queued_at = job.fetch("queued_at")
        started_at = @clock.call
        record = begin
          Timeout.timeout(@timeout_seconds) { process_check(check_id) }
        rescue Timeout::Error => error
          base_record(check_id, "timeout").merge(
            "timed_out" => true,
            "executed" => true,
            "reused" => false,
            "cache_reason" => "timeout after #{@timeout_seconds}s",
            "error" => error.message.to_s,
            "check_result" => {
              "check_id" => check_id, "status" => "failed", "verdict" => "timeout",
              "error" => "timeout after #{@timeout_seconds}s"
            }
          )
        rescue SimulatedInterruption => error
          base_record(check_id, "interrupted").merge(
            "timed_out" => false,
            "interrupted" => true,
            "executed" => true,
            "reused" => false,
            "cache_reason" => "simulated interruption: #{error.message}",
            "check_result" => {
              "check_id" => check_id, "status" => "failed", "verdict" => "interrupted",
              "error" => error.message.to_s
            }
          )
        rescue StandardError => error
          base_record(check_id, "error").merge(
            "timed_out" => false,
            "executed" => true,
            "reused" => false,
            "cache_reason" => "check error",
            "error" => "#{error.class}: #{error.message}",
            "check_result" => {
              "check_id" => check_id, "status" => "failed", "verdict" => "error",
              "error" => "#{error.class}: #{error.message}"
            }
          )
        end
        finished_at = @clock.call
        record["wait_ms"] = [((started_at - queued_at) * 1000.0), 0.0].max.round(3)
        record["execution_ms"] = [((finished_at - started_at) * 1000.0), 0.0].max.round(3)
        record["total_ms"] = [((finished_at - queued_at) * 1000.0), 0.0].max.round(3)
        record
      end

      def base_record(check_id, status)
        {
          "check_id" => check_id,
          "status" => status,
          "timed_out" => false,
          "interrupted" => false,
          "executed" => false,
          "reused" => false,
          "cache_reason" => nil,
          "wait_ms" => 0.0,
          "execution_ms" => 0.0
        }
      end

      def process_check(check_id)
        if @active_mode == "full"
          return execute_check(check_id, "full verification")
        end

        if @active_fallback
          return execute_check(check_id, "unmapped change fallback_full")
        end

        return execute_check(check_id, "cache disabled") unless @cache_store

        attempt_cache(check_id)
      end

      def attempt_cache(check_id)
        key = cache_key_for(check_id)
        entry, read_problem = @cache_store.read_entry(check_id)
        return execute_check(check_id, read_problem, key: key) if read_problem
        return execute_check(check_id, "no cache entry", key: key) if entry.nil?

        output_path = @cache_store.output_path(check_id)
        reusable = ProofCarrying::Incremental.reusable?(
          entry, key,
          required_outputs: [output_path],
          expected_inputs: inputs_for(check_id),
          expected_contracts: contracts_for(check_id),
          expected_toolchain: toolchain_map,
          expected_generator_version: GENERATOR_VERSION,
          expected_checker_version: CHECKER_VERSION,
          expected_target: target_for(check_id),
          expected_scope: @scope,
          expected_settings: nil,
          trusted_runners: [RUNNER_ID]
        )
        if reusable.fetch("reusable") == true
          output = @cache_store.read_output(check_id)
          check_result = output && output["check_result"].is_a?(Hash) ? output["check_result"] : {
            "check_id" => check_id, "status" => "passed", "verdict" => "passed"
          }
          return base_record(check_id, "passed").merge(
            "executed" => false,
            "reused" => true,
            "cache_reason" => reusable.fetch("reason"),
            "cache_key" => key,
            "check_result" => check_result
          )
        end

        execute_check(check_id, reusable.fetch("reason"), key: key)
      end

      def execute_check(check_id, reason, key: nil)
        check_result = compute_check(check_id)
        status = check_result.fetch("status") == "passed" ? "passed" : "failed"
        record = base_record(check_id, status).merge(
          "executed" => true,
          "reused" => false,
          "cache_reason" => reason,
          "check_result" => check_result
        )
        record["cache_key"] = key if key
        return record unless @active_write_cache && status == "passed" && @cache_store

        begin
          key ||= cache_key_for(check_id)
          @cache_store.write_passed(
            check_id: check_id, check_result: check_result, key: key,
            inputs: inputs_for(check_id), contracts: contracts_for(check_id),
            toolchain: toolchain_map, target: target_for(check_id),
            fault_injector: @fault_injector
          )
          record["cache_key"] = key
        rescue SimulatedInterruption => error
          record = record.merge(
            "status" => "interrupted",
            "interrupted" => true,
            "cache_reason" => "simulated interruption: #{error.message}",
            "check_result" => {
              "check_id" => check_id, "status" => "failed", "verdict" => "interrupted",
              "error" => error.message.to_s
            }
          )
        end
        record
      end

      def check_verdicts(result_by_id)
        result_by_id.sort.to_h do |check_id, record|
          detail = record["check_result"] || {}
          [check_id, {
            "status" => record["status"],
            "verdict" => detail["verdict"],
            "semantic_diff_status" => detail["semantic_diff_status"]
          }]
        end
      end

      def aggregate_verdict(records, fallback_full:, unmapped:)
        return "blocked_incomplete" if fallback_full && !unmapped.empty?
        return "failed" if records.any? { |record| %w[timeout error interrupted].include?(record["status"]) }

        details = records.map { |record| record["check_result"] || {} }
        return "review_required" if details.any? do |detail|
          detail["verdict"] == "review_required" || detail["semantic_diff_status"] == "differences_found"
        end
        return "blocked_incomplete" if details.any? { |detail| detail["status"] != "passed" }
        return "passed" if records.all? { |record| record["status"] == "passed" }

        "failed"
      end

      def resolve_changed_paths(override)
        if override
          return Array(override).map { |path| Gap45DiffPerf.normalize_rel(path) }.uniq.sort
        end
        return @changed_paths_override.map { |path| Gap45DiffPerf.normalize_rel(path) }.uniq.sort if @changed_paths_override

        diff_paths
      end

      def diff_paths
        base_files = file_digest_map(@base_dir)
        head_files = file_digest_map(@head_dir)
        (base_files.keys | head_files.keys).sort.select { |path| base_files[path] != head_files[path] }
      end

      def file_digest_map(root)
        map = {}
        Dir.glob("**/*", File::FNM_DOTMATCH, base: root).sort.each do |rel|
          normalized = Gap45DiffPerf.normalize_rel(rel)
          next if normalized == "." || normalized == ".."
          next if normalized.start_with?(".git/") || normalized == ".git"

          absolute = File.join(root, rel)
          next unless File.file?(absolute)
          next if File.lstat(absolute).symlink?

          map[normalized] = ProofCarrying.digest_file(absolute)
        end
        map
      end

      def sha256_text(text)
        Gap45DiffPerf.sha256_text(text)
      end

      def tree_digest(root)
        map = file_digest_map(root)
        sha256_text(JSON.generate(map.sort.to_h))
      end

      def read_head_file(relative)
        File.binread(File.join(@head_dir, relative))
      end

      def read_base_file(relative)
        File.binread(File.join(@base_dir, relative))
      end

      def file_sha(relative, side: :head)
        root = side == :head ? @head_dir : @base_dir
        path = File.join(root, relative)
        raise Errno::ENOENT, path unless File.file?(path)

        ProofCarrying.digest_file(path)
      end

      def base_contract
        @base_contract ||= JSON.parse(read_base_file(CONTRACT_PATH))
      end

      def head_contract
        @head_contract ||= JSON.parse(read_head_file(CONTRACT_PATH))
      end

      def domains_document
        @domains_document ||= JSON.parse(read_head_file(DOMAINS_PATH))
      end

      def expression_map(document)
        Array(document["expressions"]).to_h { |row| [row.fetch("id"), row.fetch("source")] }
      end

      def property_index(check_id)
        id = check_id.sub("property:", "")
        index = @fixture.properties.find { |i| @fixture.property_id(i) == id }
        raise InvalidInput, "unknown property check #{check_id.inspect}" unless index

        index
      end

      def property_sources(index)
        id = @fixture.property_id(index)
        base = expression_map(base_contract).fetch(id)
        head = expression_map(head_contract).fetch(id)
        domains = domains_document.fetch(id)
        [base, head, domains]
      end

      def inputs_for(check_id)
        case check_id
        when INVENTORY_CHECK
          { "head_tree" => tree_digest(@head_dir) }
        when DEPENDENCY_CHECK
          {
            "Gemfile" => file_sha("Gemfile"),
            "Gemfile.lock" => file_sha("Gemfile.lock")
          }
        when TOOLCHAIN_CHECK
          {
            ".ruby-version" => file_sha(".ruby-version"),
            "Gemfile.lock" => file_sha("Gemfile.lock"),
            "lean-toolchain" => file_sha("lean-toolchain")
          }
        when SCHEMA_CHECK
          schema_inputs
        else
          index = property_index(check_id)
          old_source, new_source, domains = property_sources(index)
          inputs = {
            "property_file" => file_sha(@fixture.property_path(index)),
            "expression_base" => sha256_text(old_source),
            "expression_head" => sha256_text(new_source),
            "domains" => sha256_text(JSON.generate(domains))
          }
          shared_path = @fixture.property_depends_on_shared_a?(index) ? SHARED_A : SHARED_B
          inputs["shared_dependency"] = file_sha(shared_path)
          inputs["schema_dependency"] = file_sha(SCHEMA_PATH) if @fixture.property_uses_schema?(index)
          inputs
        end
      end

      def schema_inputs
        inputs = { "db/schema.rb" => file_sha(SCHEMA_PATH) }
        Dir.glob("db/migrate/*", base: @head_dir).sort.each do |relative|
          inputs[Gap45DiffPerf.normalize_rel(relative)] = file_sha(relative)
        end
        inputs
      end

      def contracts_for(check_id)
        case check_id
        when INVENTORY_CHECK
          { "mapping" => sha256_text(JSON.generate(@fixture.mapping.sort.to_h)) }
        when DEPENDENCY_CHECK
          { "lockfile_contract" => sha256_text("gemfile_rails_8") }
        when TOOLCHAIN_CHECK
          { "toolchain_contract" => sha256_text("ruby_3_or_4_rails_8_lean_4_36") }
        when SCHEMA_CHECK
          { "schema_contract" => sha256_text("approval_requests_amount_status_optional_decision_note") }
        else
          index = property_index(check_id)
          old_source, new_source, domains = property_sources(index)
          {
            "expression:#{@fixture.property_id(index)}" => sha256_text(JSON.generate([old_source, new_source])),
            "domains" => sha256_text(JSON.generate(domains))
          }
        end
      end

      def toolchain_map
        {
          "ruby" => RUBY_VERSION,
          "fixture_toolchain" => sha256_text([
            file_sha(".ruby-version"),
            file_sha("Gemfile.lock"),
            file_sha("lean-toolchain")
          ].join("\0"))
        }
      end

      def target_for(check_id)
        {
          "commit" => @fixture.baseline_revision,
          "property" => check_id,
          "scope" => @scope
        }
      end

      def cache_key_for(check_id)
        ProofCarrying::Incremental.cache_key(
          semantic_version: SEMANTIC_VERSION, toolchain: toolchain_map,
          inputs: inputs_for(check_id), contracts: contracts_for(check_id),
          generator_version: GENERATOR_VERSION, checker_version: CHECKER_VERSION,
          scope: @scope, settings: nil
        )
      end

      def compute_check(check_id)
        override = @check_overrides[check_id] || @check_overrides[check_id.to_sym]
        return override.call(check_id, self) if override

        case check_id
        when INVENTORY_CHECK then compute_inventory_check
        when DEPENDENCY_CHECK then compute_dependency_check
        when TOOLCHAIN_CHECK then compute_toolchain_check
        when SCHEMA_CHECK then compute_schema_check
        else compute_property_check(check_id)
        end
      end

      def compute_inventory_check
        changed = resolve_changed_paths(nil)
        plan = Gap45DiffPerf.invalidation_plan(@fixture, changed_paths: changed)
        unmapped = plan.fetch("unmapped_changed_paths")
        if unmapped.empty?
          {
            "check_id" => INVENTORY_CHECK, "status" => "passed", "verdict" => "passed",
            "changed_paths" => changed, "mapped_check_ids" => plan.fetch("affected_check_ids")
          }
        else
          {
            "check_id" => INVENTORY_CHECK, "status" => "failed", "verdict" => "blocked_incomplete",
            "changed_paths" => changed, "unmapped_changed_paths" => unmapped,
            "failure_class" => "unmapped_changed_source_file"
          }
        end
      end

      def compute_dependency_check
        gemfile = read_head_file("Gemfile")
        lockfile = read_head_file("Gemfile.lock")
        problems = []
        problems << "Gemfile does not declare rails" unless gemfile.include?("gem \"rails\"")
        problems << "Gemfile.lock has no Rails 8 version" unless lockfile.match?(/rails \(8\.\d+\.\d+(?:\.\d+)?\)/)
        {
          "check_id" => DEPENDENCY_CHECK,
          "status" => problems.empty? ? "passed" : "failed",
          "verdict" => problems.empty? ? "passed" : "blocked_incomplete",
          "problems" => problems
        }
      end

      def compute_toolchain_check
        ruby_version = read_head_file(".ruby-version").strip
        lockfile = read_head_file("Gemfile.lock")
        lean_toolchain = read_head_file("lean-toolchain").strip
        problems = []
        problems << ".ruby-version is not Ruby 3/4" unless ruby_version.match?(/\A(?:3|4)\.\d+/)
        problems << "Gemfile.lock has no Rails 8 version" unless lockfile.match?(/rails \(8\.\d+/)
        problems << "lean-toolchain is not the pinned v4.36.0 toolchain" unless lean_toolchain == "leanprover/lean4:v4.36.0"
        {
          "check_id" => TOOLCHAIN_CHECK,
          "status" => problems.empty? ? "passed" : "failed",
          "verdict" => problems.empty? ? "passed" : "blocked_incomplete",
          "problems" => problems
        }
      end

      def compute_schema_check
        schema = read_head_file(SCHEMA_PATH)
        migrations = Dir.glob("db/migrate/*", base: @head_dir).sort.map do |relative|
          File.binread(File.join(@head_dir, relative))
        end
        problems = []
        problems << "schema missing approval_requests table" unless schema.include?("create_table \"approval_requests\"")
        problems << "schema missing amount column" unless schema.include?("t.integer \"amount\"")
        if schema.include?("\"decision_note\"")
          unless migrations.any? { |text| text.include?("decision_note") && text.include?("add_column") }
            problems << "decision_note schema column has no matching migration"
          end
        end
        {
          "check_id" => SCHEMA_CHECK,
          "status" => problems.empty? ? "passed" : "failed",
          "verdict" => problems.empty? ? "passed" : "blocked_incomplete",
          "problems" => problems
        }
      end

      def compute_property_check(check_id)
        index = property_index(check_id)
        problems = []
        property_text = read_head_file(@fixture.property_path(index))
        problems << "property implementation missing allowed? method" unless property_text.include?("def self.allowed?")
        shared_path = @fixture.property_depends_on_shared_a?(index) ? SHARED_A : SHARED_B
        shared_text = read_head_file(shared_path)
        problems << "shared dependency module missing" unless shared_text.include?("module SharedPolicy")
        if @fixture.property_uses_schema?(index)
          schema_text = read_head_file(SCHEMA_PATH)
          problems << "schema dependency missing" unless schema_text.include?("create_table \"approval_requests\"")
        end
        old_source, new_source, domains = property_sources(index)
        diff = SemanticDiff.expressions(old_source: old_source, new_source: new_source, domains: domains, smt: false)
        status = if !problems.empty?
          "failed"
        elsif diff["status"] == "no_observed_difference"
          "passed"
        else
          "failed"
        end
        verdict = if status == "passed"
          "passed"
        elsif diff["status"] == "differences_found"
          "review_required"
        else
          "blocked_incomplete"
        end
        {
          "check_id" => check_id,
          "kind" => "property",
          "status" => status,
          "verdict" => verdict,
          "semantic_diff_status" => diff["status"],
          "witness_count" => diff["witness_count"],
          "witnesses" => Array(diff["witnesses"]).first(3),
          "failure_class" => diff["failure_class"],
          "problems" => problems
        }
      rescue KeyError, RailsFormal::SemanticDiff::InvalidDiff, JSON::ParserError => error
        {
          "check_id" => check_id,
          "kind" => "property",
          "status" => "failed",
          "verdict" => "blocked_incomplete",
          "semantic_diff_status" => "incomplete",
          "error" => "#{error.class}: #{error.message}"
        }
      end
    end

    # Evaluates the #50 PR goal from aggregate benchmark rows. Timeouts are
    # failures and are never excluded from p50/p95 or the pass decision.
    def evaluate_pr_goal(rows, threshold_seconds: PR_GOAL_P95_SECONDS,
                         required_sizes: SIZES, required_changes: CHANGE_TYPES,
                         minimum_iterations: MINIMUM_ITERATIONS)
      warm_rows = Array(rows).select { |row| row["cache_mode"] == "warm" }
      reasons = []
      goal_rows = []
      required_sizes.each do |size|
        required_changes.each do |change|
          unless warm_rows.any? { |row| row["size"] == size && row["change_type"] == change }
            reasons << "#{size}/#{change}: missing warm aggregate row"
          end
        end
      end
      warm_rows.each do |row|
        label = "#{row['size']}/#{row['change_type']}"
        iterations = row["iterations"].to_i
        timeout_count = row["timeout_count"].to_i
        failed_count = row["failed_count"].to_i
        error_count = row["error_count"].to_i
        mismatch_count = row["verdict_mismatch_count"].to_i
        failure_rate = row["failure_rate"].to_f
        p95_seconds = row["wall_seconds_p95"]
        if p95_seconds.nil?
          ms_p95 = row.dig("wall_ms", "p95_ms") || row["p95_ms"]
          p95_seconds = ms_p95 && (ms_p95.to_f / 1000.0)
        end
        row_reasons = []
        row_reasons << "iterations #{iterations} < #{minimum_iterations}" if iterations < minimum_iterations
        row_reasons << "timeout_count #{timeout_count} > 0" if timeout_count.positive?
        row_reasons << "failed_count #{failed_count} > 0" if failed_count.positive?
        row_reasons << "error_count #{error_count} > 0" if error_count.positive?
        row_reasons << "verdict_mismatch_count #{mismatch_count} > 0" if mismatch_count.positive?
        row_reasons << "failure_rate #{failure_rate} > 0" if failure_rate.positive?
        if p95_seconds.nil?
          row_reasons << "missing p95 wall time"
        elsif p95_seconds > threshold_seconds.to_f
          row_reasons << "p95 #{p95_seconds}s > #{threshold_seconds}s"
        end
        if row["timeout_excluded"] == true || row["timeouts_included_in_metrics"] == false
          row_reasons << "timeout exclusion policy violated"
        end
        row_reasons.each { |reason| reasons << "#{label}: #{reason}" }
        goal_rows << {
          "size" => row["size"],
          "change_type" => row["change_type"],
          "cache_mode" => "warm",
          "iterations" => iterations,
          "p95_seconds" => p95_seconds,
          "failure_rate" => failure_rate,
          "timeout_count" => timeout_count,
          "passed" => row_reasons.empty?,
          "reasons" => row_reasons
        }
      end
      reasons = reasons.uniq
      {
        "criterion" => "#50 warm all required checks p95 <= #{threshold_seconds} seconds",
        "threshold_seconds" => threshold_seconds.to_f,
        "warm_scope" => "all required checks",
        "timeout_excluded" => false,
        "timeout_policy" => "Timeouts count as failures, remain in p50/p95 and failure_rate, and any timeout fails the goal.",
        "minimum_iterations" => minimum_iterations,
        "passed" => reasons.empty? && !goal_rows.empty?,
        "reasons" => reasons,
        "rows" => goal_rows
      }
    end

    # Runs a benchmark matrix over fixed neutral fixtures.
    class BenchmarkEngine
      attr_reader :workspace, :iterations, :sizes, :changes, :cache_modes,
                  :parallelism, :max_memory_mb, :timeout_seconds,
                  :goal_p95_seconds, :seed, :check_overrides, :fault_injector

      def initialize(workspace:, iterations: DEFAULT_ITERATIONS, sizes: SIZES,
                     changes: CHANGE_TYPES, cache_modes: CACHE_MODES,
                     parallelism: DEFAULT_PARALLELISM, max_memory_mb: DEFAULT_MAX_MEMORY_MB,
                     timeout_seconds: DEFAULT_TIMEOUT_SECONDS,
                     goal_p95_seconds: PR_GOAL_P95_SECONDS, seed: 45,
                     check_overrides: {}, fault_injector: nil)
        raise InvalidInput, "iterations must be a positive integer" unless iterations.is_a?(Integer) && iterations.positive?
        raise InvalidInput, "sizes must be a nonempty subset of #{SIZES.join(', ')}" unless
          sizes.is_a?(Array) && !sizes.empty? && (sizes - SIZES).empty?
        raise InvalidInput, "changes must be a nonempty subset of #{CHANGE_TYPES.join(', ')}" unless
          changes.is_a?(Array) && !changes.empty? && (changes - CHANGE_TYPES).empty?
        raise InvalidInput, "cache_modes must be a nonempty subset of #{CACHE_MODES.join(', ')}" unless
          cache_modes.is_a?(Array) && !cache_modes.empty? && (cache_modes - CACHE_MODES).empty?
        raise InvalidInput, "parallelism must be a positive integer" unless parallelism.is_a?(Integer) && parallelism.positive?
        raise InvalidInput, "max_memory_mb must be a positive integer" unless max_memory_mb.is_a?(Integer) && max_memory_mb.positive?
        raise InvalidInput, "timeout_seconds must be a positive number" unless timeout_seconds.is_a?(Numeric) && timeout_seconds.positive?
        raise InvalidInput, "goal_p95_seconds must be a positive number" unless goal_p95_seconds.is_a?(Numeric) && goal_p95_seconds.positive?

        @workspace = File.expand_path(workspace.to_s)
        @iterations = iterations
        @sizes = sizes.map(&:to_s).uniq.sort_by { |size| SIZES.index(size) }
        @changes = changes.map(&:to_s).uniq.sort_by { |change| CHANGE_TYPES.index(change) }
        @cache_modes = cache_modes.map(&:to_s).uniq.sort_by { |mode| CACHE_MODES.index(mode) }
        @parallelism = parallelism
        @max_memory_mb = max_memory_mb
        @timeout_seconds = timeout_seconds
        @goal_p95_seconds = goal_p95_seconds
        @seed = seed
        @check_overrides = check_overrides || {}
        @fault_injector = fault_injector
      end

      def run
        FileUtils.mkdir_p(@workspace)
        fixtures = @sizes.to_h { |size| [size, Fixture.new(size, @workspace)] }
        aggregates = []
        iteration_records = []
        @sizes.each do |size|
          fixture = fixtures.fetch(size)
          @changes.each do |change|
            @cache_modes.each do |mode|
              records = benchmark_scenario(fixture, change, mode)
              iteration_records.concat(records)
              aggregates << aggregate_records(records, size: size, change: change, mode: mode, fixture: fixture)
            end
          end
        end

        goal = Gap45DiffPerf.evaluate_pr_goal(
          aggregates, threshold_seconds: @goal_p95_seconds,
          required_sizes: @sizes, required_changes: @changes,
          minimum_iterations: MINIMUM_ITERATIONS
        )
        all_matches = iteration_records.all? { |record| record["verdict_match_full"] == true }
        all_runner_passed = iteration_records.all? { |record| record["status"] == "passed" }
        minimum_met = aggregates.all? { |row| row["iterations"].to_i >= MINIMUM_ITERATIONS }
        status = if all_matches && all_runner_passed && minimum_met && goal.fetch("passed")
          "passed"
        else
          "failed"
        end
        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => REPORT_KIND,
          "issue_id" => ISSUE_ID,
          "work_ids" => WORK_IDS.dup,
          "status" => status,
          "seed" => @seed,
          "runner" => runner_spec,
          "fixtures" => @sizes.to_h do |size|
            fixture = fixtures.fetch(size)
            [size, {
              "property_count" => fixture.properties.length,
              "check_count" => fixture.check_ids.length,
              "baseline_revision" => fixture.baseline_revision,
              "change_types" => @changes.to_h do |change|
                [change, {
                  "changed_paths" => fixture.changed_paths(change),
                  "expected_affected_check_ids" => fixture.expected_affected_check_ids(change)
                }]
              end
            }]
          end,
          "minimum_iterations" => MINIMUM_ITERATIONS,
          "benchmark" => {
            "iterations" => @iterations,
            "sizes" => @sizes,
            "change_types" => @changes,
            "cache_modes" => @cache_modes,
            "parallelism" => @parallelism,
            "max_memory_mb" => @max_memory_mb,
            "timeout_seconds" => @timeout_seconds,
            "goal_p95_seconds" => @goal_p95_seconds,
            "cold_warm_separated" => true,
            "timeouts_included_in_metrics" => true,
            "aggregates" => aggregates
          },
          "pr_goal" => goal,
          "full_vs_incremental" => {
            "all_verdicts_match" => all_matches,
            "mismatch_count" => iteration_records.count { |record| record["verdict_match_full"] != true },
            "compared_iterations" => iteration_records.length
          },
          "iteration_records" => iteration_records,
          "limitations" => [
            "Benchmarks use deterministic neutral Rails-style fixtures with real files and cache writes; they are not production Rails application timings.",
            "Peak RSS is measured from the OS for the current Ruby process via ProofCarrying.peak_rss_kb and is nil when unavailable.",
            "max_memory_mb is recorded and checked against measured peak RSS; it is not an OS cgroup kill-hard limit.",
            "The #50 goal applies to warm aggregate rows only and fails closed on any timeout, error, failure, or verdict mismatch.",
            "Verification here is the declared finite-domain semantic diff / fixture checks, not a whole-program proof."
          ]
        }
      end

      private

      def runner_spec
        {
          "id" => RUNNER_ID,
          "version" => VERSION,
          "ruby_version" => RUBY_VERSION,
          "ruby_platform" => RUBY_PLATFORM,
          "ruby_description" => RUBY_DESCRIPTION,
          "host_os" => RbConfig::CONFIG["host_os"],
          "parallelism" => @parallelism,
          "max_memory_mb" => @max_memory_mb,
          "timeout_seconds" => @timeout_seconds,
          "clock" => "Process.clock_gettime(Process::CLOCK_MONOTONIC)",
          "cache_modes" => @cache_modes,
          "memory_measurement" => "RailsFormal::ProofCarrying.peak_rss_kb (nil when OS measurement is unavailable)",
          "process_model" => "bounded worker threads; one atomic output+manifest file pair per check",
          "wait_time_definition" => "sum of per-check queue wait before worker start",
          "execution_time_definition" => "sum of per-check worker execution including cache revalidation or check computation"
        }
      end

      def benchmark_scenario(fixture, change, mode)
        cache_dir = File.join(@workspace, "cache", "#{fixture.size}-#{change}-#{mode}")
        backup_dir = File.join(@workspace, "cache", "#{fixture.size}-#{change}-warm-backup")
        FileUtils.rm_rf(cache_dir)
        if mode == "warm"
          seed_verifier = Verifier.new(
            fixture: fixture, base_dir: fixture.base_dir, head_dir: fixture.base_dir,
            cache_dir: cache_dir, parallelism: @parallelism,
            timeout_seconds: @timeout_seconds, max_memory_mb: @max_memory_mb
          )
          seed = seed_verifier.incremental_run(write_cache: true)
          raise InvalidInput, "warm cache seed failed for #{fixture.size}/#{change}: #{seed['verdict']}" unless seed["verdict"] == "passed"

          FileUtils.rm_rf(backup_dir)
          FileUtils.cp_r(cache_dir, backup_dir)
        end

        expected_affected = fixture.expected_affected_check_ids(change)
        records = []
        @iterations.times do |iteration|
          if mode == "warm"
            FileUtils.rm_rf(cache_dir)
            FileUtils.cp_r(backup_dir, cache_dir)
          else
            FileUtils.rm_rf(cache_dir)
            FileUtils.mkdir_p(cache_dir)
          end

          full_verifier = Verifier.new(
            fixture: fixture, base_dir: fixture.base_dir, head_dir: fixture.head_dir(change),
            cache_dir: nil, parallelism: @parallelism,
            timeout_seconds: @timeout_seconds, max_memory_mb: @max_memory_mb,
            check_overrides: @check_overrides
          )
          full = full_verifier.full_run
          incremental_verifier = Verifier.new(
            fixture: fixture, base_dir: fixture.base_dir, head_dir: fixture.head_dir(change),
            cache_dir: cache_dir, parallelism: @parallelism,
            timeout_seconds: @timeout_seconds, max_memory_mb: @max_memory_mb,
            fault_injector: @fault_injector, check_overrides: @check_overrides
          )
          incremental = incremental_verifier.incremental_run(write_cache: true)
          mismatch_check_ids = compare_check_verdicts(full, incremental)
          verdict_match = full["verdict"] == incremental["verdict"] && mismatch_check_ids.empty?
          status = iteration_status(incremental, verdict_match)
          unnecessary = mode == "warm" ? (incremental["rerun_check_ids"] - expected_affected) : []
          rerun_count = [incremental["rerun_check_ids"].length, 1].max
          records << {
            "iteration" => iteration + 1,
            "size" => fixture.size,
            "change_type" => change,
            "cache_mode" => mode,
            "status" => status,
            "timed_out" => incremental["timed_out"] == true,
            "timeout_count" => incremental["timeout_check_ids"].length,
            "incremental_verdict" => incremental["verdict"],
            "full_verdict" => full["verdict"],
            "verdict_match_full" => verdict_match,
            "mismatch_check_ids" => mismatch_check_ids,
            "wall_ms" => incremental["wall_ms"],
            "wait_ms" => incremental["wait_ms"],
            "execution_ms" => incremental["execution_ms"],
            "full_wall_ms" => full["wall_ms"],
            "checks_total" => incremental["checks_total"],
            "checks_executed" => incremental["checks_executed"],
            "checks_reused" => incremental["checks_reused"],
            "rerun_check_ids" => incremental["rerun_check_ids"],
            "reused_check_ids" => incremental["reused_check_ids"],
            "expected_affected_check_ids" => expected_affected,
            "unnecessary_rerun_ids" => unnecessary,
            "unnecessary_rerun_rate" => (unnecessary.length.to_f / rerun_count).round(6),
            "peak_rss_kb" => incremental["peak_rss_kb"],
            "within_max_memory" => incremental["within_max_memory"]
          }
        end
        FileUtils.rm_rf(backup_dir) if mode == "warm"
        records
      end

      def compare_check_verdicts(full, incremental)
        left = full["check_verdicts"] || {}
        right = incremental["check_verdicts"] || {}
        (left.keys | right.keys).sort.select { |check_id| left[check_id] != right[check_id] }
      end

      def iteration_status(incremental, verdict_match)
        return "timeout" if incremental["timed_out"] == true || !incremental["timeout_check_ids"].empty?
        return "error" if !incremental["error_check_ids"].empty? || !incremental["interrupted_check_ids"].empty?
        return "failed" if !incremental["verification_failed_check_ids"].empty?
        return "verdict_mismatch" unless verdict_match

        "passed"
      end

      def aggregate_records(records, size:, change:, mode:, fixture:)
        wall = records.map { |record| record["wall_ms"] }
        wait = records.map { |record| record["wait_ms"] }
        execution = records.map { |record| record["execution_ms"] }
        full_wall = records.map { |record| record["full_wall_ms"] }
        failed_count = records.count { |record| record["status"] != "passed" }
        timeout_count = records.count { |record| record["timed_out"] == true || record["timeout_count"].to_i.positive? }
        error_count = records.count { |record| record["status"] == "error" }
        mismatch_count = records.count { |record| record["verdict_match_full"] != true }
        wall_stats = Gap45DiffPerf.stats(wall)
        wait_stats = Gap45DiffPerf.stats(wait)
        execution_stats = Gap45DiffPerf.stats(execution)
        full_stats = Gap45DiffPerf.stats(full_wall)
        peak_values = records.map { |record| record["peak_rss_kb"] }.compact
        {
          "size" => size,
          "change_type" => change,
          "cache_mode" => mode,
          "cold_or_warm" => mode,
          "iterations" => records.length,
          "meets_minimum_iterations" => records.length >= MINIMUM_ITERATIONS,
          "runner" => {
            "id" => RUNNER_ID,
            "version" => VERSION,
            "ruby_version" => RUBY_VERSION,
            "parallelism" => @parallelism,
            "max_memory_mb" => @max_memory_mb,
            "timeout_seconds" => @timeout_seconds
          },
          "wall_ms" => wall_stats,
          "wait_ms" => wait_stats,
          "execution_ms" => execution_stats,
          "full_wall_ms" => full_stats,
          "wall_seconds_p50" => wall_stats["p50_seconds"],
          "wall_seconds_p95" => wall_stats["p95_seconds"],
          "wait_seconds_p50" => wait_stats["p50_seconds"],
          "wait_seconds_p95" => wait_stats["p95_seconds"],
          "execution_seconds_p50" => execution_stats["p50_seconds"],
          "execution_seconds_p95" => execution_stats["p95_seconds"],
          "failed_count" => failed_count,
          "timeout_count" => timeout_count,
          "error_count" => error_count,
          "verdict_mismatch_count" => mismatch_count,
          "failure_rate" => (failed_count.to_f / records.length).round(6),
          "timeouts_included_in_metrics" => true,
          "timeout_excluded" => false,
          "timeout_policy" => "timeouts are failures and remain in p50/p95 and failure_rate",
          "verdict_match_full" => mismatch_count.zero?,
          "expected_affected_check_ids" => fixture.expected_affected_check_ids(change),
          "checks_executed_avg" => (records.sum { |record| record["checks_executed"].to_i }.to_f / records.length).round(3),
          "checks_reused_avg" => (records.sum { |record| record["checks_reused"].to_i }.to_f / records.length).round(3),
          "unnecessary_rerun_rate_avg" => (records.sum { |record| record["unnecessary_rerun_rate"].to_f }.to_f / records.length).round(6),
          "peak_rss_kb_max" => peak_values.max,
          "within_max_memory_all" => records.all? { |record| record["within_max_memory"] != false }
        }
      end
    end

    # GAP.45.2 recovery and full-vs-incremental agreement scenarios over real
    # temporary directories and files.
    class RecoveryRunner
      attr_reader :workspace, :parallelism, :timeout_seconds, :max_memory_mb

      def initialize(workspace:, parallelism: 3, timeout_seconds: 30.0, max_memory_mb: 512)
        @workspace = File.expand_path(workspace.to_s)
        @parallelism = parallelism
        @timeout_seconds = timeout_seconds
        @max_memory_mb = max_memory_mb
        @fixtures = {}
      end

      def run
        FileUtils.mkdir_p(@workspace)
        SIZES.each { |size| @fixtures[size] = Fixture.new(size, @workspace) }
        scenarios = [
          scenario("parallel_write_interruption_resume", "parallel cache write interruption leaves one unfinished check that is rerun on resume") do |checks|
            parallel_interruption_resume(checks)
          end,
          scenario("corrupted_cache_resume", "corrupted cache manifest and output are rejected and rerun on resume") do |checks|
            corrupted_cache_resume(checks)
          end,
          scenario("stale_partial_artifact_and_local_invalidation", "stale partial outputs are rejected and local change invalidates only dependent evidence") do |checks|
            stale_partial_and_local_invalidation(checks)
          end,
          scenario("dependency_scope_and_full_agreement", "all four change types match full verification and exactly invalidate dependent checks") do |checks|
            dependency_scope_and_full_agreement(checks)
          end,
          scenario("unmapped_change_fallback_full", "unmapped change falls back to full verification without skipping checks") do |checks|
            unmapped_change_fallback(checks)
          end,
          scenario("negative_semantic_change_matches_full_and_is_not_cached", "non-equivalent contract change yields matching review_required verdicts and failed evidence is not cached") do |checks|
            negative_semantic_change_agreement(checks)
          end
        ]
        status = scenarios.all? { |item| item["status"] == "passed" } ? "passed" : "failed"
        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => RECOVERY_KIND,
          "issue_id" => ISSUE_ID,
          "work_ids" => WORK_IDS.dup,
          "status" => status,
          "parallelism" => @parallelism,
          "timeout_seconds" => @timeout_seconds,
          "scenarios" => scenarios,
          "limitations" => [
            "Recovery scenarios use real temporary files and a file-backed cache; they simulate worker interruption/corruption but do not claim OS crash durability beyond atomic temp+rename replacement.",
            "Verification decisions are bounded by the neutral fixture contracts and finite domains.",
            "The shared CI workflow/verify_all files are intentionally not modified by this module."
          ]
        }
      end

      private

      def scenario(id, description)
        checks = []
        details = begin
          yield(checks)
        rescue StandardError => error
          checks << {
            "name" => "scenario_completed_without_exception",
            "ok" => false,
            "detail" => "#{error.class}: #{error.message}"
          }
          { "error" => "#{error.class}: #{error.message}", "backtrace" => Array(error.backtrace).first(5) }
        end
        errors = checks.reject { |item| item["ok"] == true }.map { |item| "#{item['name']}: #{item['detail']}" }
        {
          "id" => id,
          "description" => description,
          "status" => errors.empty? && checks.any? ? "passed" : "failed",
          "checks" => checks,
          "errors" => errors,
          "details" => details
        }
      end

      def add_check(checks, name, condition, detail = nil)
        checks << { "name" => name, "ok" => condition == true, "detail" => detail }
        condition == true
      end

      def scenario_dir(id)
        dir = File.join(@workspace, "recovery", id)
        FileUtils.rm_rf(dir)
        FileUtils.mkdir_p(dir)
        dir
      end

      def seed_cache(fixture, cache_dir)
        FileUtils.rm_rf(cache_dir)
        FileUtils.mkdir_p(cache_dir)
        verifier = Verifier.new(
          fixture: fixture, base_dir: fixture.base_dir, head_dir: fixture.base_dir,
          cache_dir: cache_dir, parallelism: @parallelism,
          timeout_seconds: @timeout_seconds, max_memory_mb: @max_memory_mb
        )
        verifier.incremental_run(write_cache: true)
      end

      def verifier_for(fixture, head_dir, cache_dir, **options)
        Verifier.new(
          fixture: fixture, base_dir: fixture.base_dir, head_dir: head_dir,
          cache_dir: cache_dir, parallelism: @parallelism,
          timeout_seconds: @timeout_seconds, max_memory_mb: @max_memory_mb,
          **options
        )
      end

      def full_for(fixture, head_dir, **options)
        Verifier.new(
          fixture: fixture, base_dir: fixture.base_dir, head_dir: head_dir,
          cache_dir: nil, parallelism: @parallelism,
          timeout_seconds: @timeout_seconds, max_memory_mb: @max_memory_mb,
          **options
        ).full_run
      end

      def parallel_interruption_resume(checks)
        fixture = @fixtures.fetch("small")
        dir = scenario_dir("parallel_write_interruption_resume")
        cache_dir = File.join(dir, "cache")
        interrupted_id = "property:property_02"
        fault = lambda do |phase, check_id, _path|
          if check_id == interrupted_id && phase == :after_output_before_manifest
            raise SimulatedInterruption, "injected crash before manifest write"
          end
        end
        first = verifier_for(
          fixture, fixture.head_dir("local"), cache_dir,
          parallelism: 3, fault_injector: fault
        ).incremental_run(write_cache: true)
        store = CacheStore.new(cache_dir)
        output_left = File.file?(store.output_path(interrupted_id))
        manifest_left = File.file?(store.entry_path(interrupted_id))
        add_check(checks, "interrupted_check_recorded", first["interrupted_check_ids"].include?(interrupted_id), first["interrupted_check_ids"].inspect)
        add_check(checks, "partial_output_exists_without_manifest", output_left && !manifest_left,
                  "output=#{output_left} manifest=#{manifest_left}")
        add_check(checks, "other_parallel_checks_completed", first["completed_check_ids"].length >= fixture.check_ids.length - 1,
                  first["completed_check_ids"].inspect)

        resumed = verifier_for(fixture, fixture.head_dir("local"), cache_dir).incremental_run(write_cache: true)
        full = full_for(fixture, fixture.head_dir("local"))
        add_check(checks, "resume_reruns_only_unfinished_check",
                  resumed["rerun_check_ids"] == [interrupted_id], resumed["rerun_check_ids"].inspect)
        add_check(checks, "resume_reuses_completed_checks",
                  resumed["reused_check_ids"].sort == (fixture.check_ids - [interrupted_id]).sort,
                  resumed["reused_check_ids"].inspect)
        add_check(checks, "resume_verdict_matches_full",
                  resumed["verdict"] == full["verdict"] && resumed["verdict"] == "passed",
                  "resumed=#{resumed['verdict']} full=#{full['verdict']}")
        {
          "interrupted_check_id" => interrupted_id,
          "interrupted_check_ids" => first["interrupted_check_ids"],
          "output_left_after_interruption" => output_left,
          "manifest_left_after_interruption" => manifest_left,
          "resume_rerun_check_ids" => resumed["rerun_check_ids"],
          "resume_reused_check_ids" => resumed["reused_check_ids"],
          "resume_verdict" => resumed["verdict"],
          "full_verdict" => full["verdict"]
        }
      end

      def corrupted_cache_resume(checks)
        fixture = @fixtures.fetch("small")
        dir = scenario_dir("corrupted_cache_resume")
        cache_dir = File.join(dir, "cache")
        seed = seed_cache(fixture, cache_dir)
        head_dir = fixture.head_dir("local")
        initial = verifier_for(fixture, head_dir, cache_dir).incremental_run(write_cache: true)
        store = CacheStore.new(cache_dir)
        corrupt_manifest_id = "dependency:lockfile"
        corrupt_output_id = "property:property_03"
        File.binwrite(store.entry_path(corrupt_manifest_id), "{\"schema_version\": 3, \"truncated\"")
        File.binwrite(store.output_path(corrupt_output_id), "not-json-stale-output")
        resumed = verifier_for(fixture, head_dir, cache_dir).incremental_run(write_cache: true)
        full = full_for(fixture, head_dir)
        expected_rerun = [corrupt_manifest_id, corrupt_output_id].sort
        reasons = resumed["check_records"].to_h { |record| [record["check_id"], record["cache_reason"]] }
        add_check(checks, "seed_passed", seed["verdict"] == "passed", seed["verdict"])
        add_check(checks, "initial_passed", initial["verdict"] == "passed", initial["verdict"])
        add_check(checks, "corrupted_checks_rerun",
                  resumed["rerun_check_ids"].sort == expected_rerun, resumed["rerun_check_ids"].inspect)
        add_check(checks, "corrupt_manifest_reason_recorded",
                  reasons[corrupt_manifest_id].to_s.include?("corrupt cache manifest"),
                  reasons[corrupt_manifest_id].to_s)
        add_check(checks, "corrupt_output_rejected",
                  reasons[corrupt_output_id].to_s.include?("modified output"),
                  reasons[corrupt_output_id].to_s)
        add_check(checks, "uncorrupted_cache_reused",
                  (resumed["reused_check_ids"] | expected_rerun).sort == fixture.check_ids.sort,
                  resumed["reused_check_ids"].inspect)
        add_check(checks, "resume_verdict_matches_full",
                  resumed["verdict"] == full["verdict"] && resumed["verdict"] == "passed",
                  "resumed=#{resumed['verdict']} full=#{full['verdict']}")
        {
          "corrupt_manifest_check_id" => corrupt_manifest_id,
          "corrupt_output_check_id" => corrupt_output_id,
          "rerun_check_ids" => resumed["rerun_check_ids"],
          "reused_check_ids" => resumed["reused_check_ids"],
          "reasons" => reasons.slice(corrupt_manifest_id, corrupt_output_id),
          "resume_verdict" => resumed["verdict"],
          "full_verdict" => full["verdict"]
        }
      end

      def stale_partial_and_local_invalidation(checks)
        fixture = @fixtures.fetch("small")
        dir = scenario_dir("stale_partial_artifact_and_local_invalidation")
        cache_dir = File.join(dir, "cache")
        seed = seed_cache(fixture, cache_dir)
        store = CacheStore.new(cache_dir)
        stale_partial_id = "property:property_03"
        File.binwrite(store.output_path(stale_partial_id), "{\"old\": \"partial\"")
        head_dir = fixture.head_dir("local")
        resumed = verifier_for(fixture, head_dir, cache_dir).incremental_run(write_cache: true)
        full = full_for(fixture, head_dir)
        expected = (fixture.expected_affected_check_ids("local") + [stale_partial_id]).uniq.sort
        reasons = resumed["check_records"].to_h { |record| [record["check_id"], record["cache_reason"]] }
        add_check(checks, "seed_passed", seed["verdict"] == "passed", seed["verdict"])
        add_check(checks, "only_dependent_and_stale_rerun",
                  resumed["rerun_check_ids"].sort == expected, resumed["rerun_check_ids"].inspect)
        add_check(checks, "local_change_invalidates_property_01",
                  reasons["property:property_01"].to_s.match?(/inputs differ|key mismatch|actual inputs/i),
                  reasons["property:property_01"].to_s)
        add_check(checks, "stale_partial_output_rejected",
                  reasons[stale_partial_id].to_s.include?("modified output"),
                  reasons[stale_partial_id].to_s)
        add_check(checks, "unrelated_evidence_reused",
                  resumed["reused_check_ids"].sort == (fixture.check_ids - expected).sort,
                  resumed["reused_check_ids"].inspect)
        add_check(checks, "verdict_matches_full",
                  resumed["verdict"] == full["verdict"] && resumed["verdict"] == "passed",
                  "resumed=#{resumed['verdict']} full=#{full['verdict']}")
        {
          "expected_rerun_check_ids" => expected,
          "rerun_check_ids" => resumed["rerun_check_ids"],
          "reused_check_ids" => resumed["reused_check_ids"],
          "reasons" => reasons.slice("inventory:change-mapping", "property:property_01", stale_partial_id),
          "resume_verdict" => resumed["verdict"],
          "full_verdict" => full["verdict"]
        }
      end

      def dependency_scope_and_full_agreement(checks)
        rows = []
        SIZES.each do |size|
          fixture = @fixtures.fetch(size)
          CHANGE_TYPES.each do |change|
            dir = scenario_dir("dependency_scope_#{size}_#{change}")
            cache_dir = File.join(dir, "cache")
            seed = seed_cache(fixture, cache_dir)
            head_dir = fixture.head_dir(change)
            incremental = verifier_for(fixture, head_dir, cache_dir, parallelism: 3).incremental_run(write_cache: true)
            full = full_for(fixture, head_dir)
            expected = fixture.expected_affected_check_ids(change)
            reused_expected = (fixture.check_ids - expected).sort
            row = {
              "size" => size,
              "change_type" => change,
              "changed_paths" => fixture.changed_paths(change),
              "expected_affected_check_ids" => expected,
              "rerun_check_ids" => incremental["rerun_check_ids"],
              "reused_check_ids" => incremental["reused_check_ids"],
              "incremental_verdict" => incremental["verdict"],
              "full_verdict" => full["verdict"],
              "full_checks_executed" => full["checks_executed"],
              "seed_verdict" => seed["verdict"]
            }
            rows << row
            add_check(checks, "#{size}/#{change}:seed_passed", seed["verdict"] == "passed", seed["verdict"])
            add_check(checks, "#{size}/#{change}:full_verdict_matches_incremental",
                      incremental["verdict"] == full["verdict"] && incremental["verdict"] == "passed",
                      "incremental=#{incremental['verdict']} full=#{full['verdict']}")
            add_check(checks, "#{size}/#{change}:exact_dependent_invalidation",
                      incremental["rerun_check_ids"].sort == expected.sort,
                      "expected=#{expected.sort.inspect} actual=#{incremental['rerun_check_ids'].sort.inspect}")
            add_check(checks, "#{size}/#{change}:unrelated_evidence_reused",
                      incremental["reused_check_ids"].sort == reused_expected,
                      "expected=#{reused_expected.inspect} actual=#{incremental['reused_check_ids'].sort.inspect}")
            add_check(checks, "#{size}/#{change}:full_executes_all_checks",
                      full["checks_executed"] == fixture.check_ids.length && full["checks_reused"].zero?,
                      "executed=#{full['checks_executed']} total=#{fixture.check_ids.length}")
            add_check(checks, "#{size}/#{change}:no_timeouts",
                      incremental["timeout_check_ids"].empty? && incremental["error_check_ids"].empty?,
                      "timeout=#{incremental['timeout_check_ids'].inspect} error=#{incremental['error_check_ids'].inspect}")
          end
        end
        { "rows" => rows }
      end

      def unmapped_change_fallback(checks)
        fixture = @fixtures.fetch("small")
        dir = scenario_dir("unmapped_change_fallback_full")
        cache_dir = File.join(dir, "cache")
        seed_cache(fixture, cache_dir)
        head_dir = fixture.head_dir("local")
        unmapped = ["lib/unmapped_change.rb"]
        incremental = verifier_for(fixture, head_dir, cache_dir, changed_paths: unmapped).incremental_run(write_cache: true)
        full = full_for(fixture, head_dir, changed_paths: unmapped)
        add_check(checks, "fallback_full_set", incremental["fallback_full"] == true, incremental["fallback_full"].inspect)
        add_check(checks, "unmapped_path_reported", incremental["unmapped_changed_paths"] == unmapped, incremental["unmapped_changed_paths"].inspect)
        add_check(checks, "all_checks_executed_no_skip",
                  incremental["checks_executed"] == fixture.check_ids.length && incremental["checks_reused"].zero?,
                  "executed=#{incremental['checks_executed']} reused=#{incremental['checks_reused']}")
        add_check(checks, "verdict_matches_full_blocked",
                  incremental["verdict"] == full["verdict"] && incremental["verdict"] == "blocked_incomplete",
                  "incremental=#{incremental['verdict']} full=#{full['verdict']}")
        {
          "fallback_full" => incremental["fallback_full"],
          "unmapped_changed_paths" => incremental["unmapped_changed_paths"],
          "rerun_check_ids" => incremental["rerun_check_ids"],
          "reused_check_ids" => incremental["reused_check_ids"],
          "incremental_verdict" => incremental["verdict"],
          "full_verdict" => full["verdict"]
        }
      end

      def negative_semantic_change_agreement(checks)
        fixture = @fixtures.fetch("small")
        dir = scenario_dir("negative_semantic_change_matches_full_and_is_not_cached")
        custom_head = File.join(dir, "head_semantic_change")
        FileUtils.cp_r(fixture.head_dir("local"), custom_head)
        contract_path = File.join(custom_head, CONTRACT_PATH)
        contract = JSON.parse(File.binread(contract_path))
        target_id = "property_01"
        threshold = fixture.threshold(1)
        expression = contract.fetch("expressions").find { |row| row["id"] == target_id }
        expression["source"] = "amount < #{threshold}"
        File.binwrite(contract_path, "#{JSON.pretty_generate(contract)}\n")

        cache_dir = File.join(dir, "cache")
        FileUtils.mkdir_p(cache_dir)
        incremental = verifier_for(fixture, custom_head, cache_dir).incremental_run(write_cache: true)
        full = full_for(fixture, custom_head)
        store = CacheStore.new(cache_dir)
        failed_cached = File.exist?(store.entry_path("property:property_01"))
        add_check(checks, "full_detects_review_required",
                  full["verdict"] == "review_required", full["verdict"])
        add_check(checks, "incremental_matches_full",
                  incremental["verdict"] == full["verdict"] && incremental["verdict"] == "review_required",
                  "incremental=#{incremental['verdict']} full=#{full['verdict']}")
        add_check(checks, "failed_check_not_cached",
                  failed_cached == false, "manifest_exists=#{failed_cached}")
        property_verdict = incremental.dig("check_verdicts", "property:property_01", "verdict")
        add_check(checks, "property_check_verdict_review_required",
                  property_verdict == "review_required", property_verdict.inspect)
        {
          "full_verdict" => full["verdict"],
          "incremental_verdict" => incremental["verdict"],
          "property_01_check_verdict" => property_verdict,
          "failed_check_manifest_exists" => failed_cached,
          "property_01_record" => incremental["check_records"].find { |r| r["check_id"] == "property:property_01" }
        }
      end
    end

    def run_recovery(workspace:, parallelism: 3, timeout_seconds: 30.0, max_memory_mb: 512)
      RecoveryRunner.new(
        workspace: workspace, parallelism: parallelism,
        timeout_seconds: timeout_seconds, max_memory_mb: max_memory_mb
      ).run
    end
  end
end
