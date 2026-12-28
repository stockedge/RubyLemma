# frozen_string_literal: true

require "active_record"
require "active_support/notifications"
require "digest"
require "fileutils"
require "json"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W178 / Capability 7: Rails and ActiveRecord replay.
  #
  # The live replay runs against real Rails 8 ActiveRecord on a disposable
  # SQLite3 WAL database and captures ActiveSupport::Notifications. Five
  # supported scenarios are replayed:
  #   callback_commit_order, validation_abort, optimistic_lock_conflict,
  #   db_unique_violation, transaction_rollback_isolation.
  #
  # Any unmodeled raw SQL / trigger scenario fails closed as "unknown".
  # Generated Lean certificates are checked with GenAudit.verify (kernel
  # reduction via decide).
  module CapRailsReplay
    KIND = "rails_formal_cap_rails_replay"
    WORK_ID = "W178"
    CAPABILITY = "C7_rails_and_active_record_replay"
    CERTIFICATE_FILENAME = "certificate.lean"

    SUPPORTED_SCENARIOS = %w[
      callback_commit_order
      validation_abort
      optimistic_lock_conflict
      db_unique_violation
      transaction_rollback_isolation
    ].freeze

    UNMODELED_SCENARIOS = %w[
      raw_sql_trigger
    ].freeze

    UNKNOWN_BOUNDARIES = {
      "arbitrary_raw_sql_and_triggers" => "unknown",
      "external_db_engine_internals" => "unknown",
      "arbitrary_rails_plugins" => "unknown"
    }.freeze

    CALLBACK_NAMES = %w[
      before_validation before_save after_commit after_rollback
    ].freeze

    LEAN_CALLBACKS = {
      "before_validation" => "Callback.beforeValidation",
      "before_save" => "Callback.beforeSave",
      "after_commit" => "Callback.afterCommit",
      "after_rollback" => "Callback.afterRollback"
    }.freeze

    LEAN_OUTCOMES = {
      "committed" => "Outcome.committed",
      "invalid" => "Outcome.invalid",
      "staleObjectError" => "Outcome.staleObjectError",
      "recordNotUnique" => "Outcome.recordNotUnique",
      "rolledBack" => "Outcome.rolledBack"
    }.freeze

    # Real ActiveRecord model shared by the disposable replays. It uses the
    # real lock_version optimistic-locking column and real callback pipeline.
    class ReplayWidget < ActiveRecord::Base
      self.table_name = "widgets"

      validates :email, presence: true

      before_validation :cap_normalize_email
      before_save :cap_stamp_save
      after_commit :cap_on_commit
      after_rollback :cap_on_rollback

      attr_accessor :cap_events

      def cap_normalize_email
        (@cap_events ||= []) << "before_validation"
        self.email = email.to_s.strip.downcase
      end

      def cap_stamp_save
        (@cap_events ||= []) << "before_save"
        self.save_stamp = save_stamp.to_i + 1
      end

      def cap_on_commit
        (@cap_events ||= []) << "after_commit"
      end

      def cap_on_rollback
        (@cap_events ||= []) << "after_rollback"
      end
    end

    module_function

    def unknown_boundaries
      UNKNOWN_BOUNDARIES.dup
    end

    # ----------------------------------------------------------------
    # Public API
    # ----------------------------------------------------------------

    def analyze(scenario_path, output_dir)
      scenario, doc = load_scenario(scenario_path)
      run_scenario(scenario, doc, output_dir, source_path: File.expand_path(scenario_path.to_s))
    rescue ArgumentError, JSON::ParserError, SystemCallError => e
      report = base_report(nil, nil, source_path: scenario_path.to_s)
      finish_unknown(report, output_dir, "invalid_scenario_file:#{e.message}")
    end

    def verify_certificate(certificate_path, expected_sha256: nil)
      path = File.expand_path(certificate_path.to_s)
      return { "status" => "unknown", "reason" => "missing_certificate" } unless File.file?(path)

      bytes = File.binread(path)
      actual = Digest::SHA256.hexdigest(bytes)
      if expected_sha256 && actual != expected_sha256
        return {
          "status" => "unknown",
          "reason" => "certificate_sha256_mismatch",
          "sha256" => actual,
          "expected_sha256" => expected_sha256
        }
      end

      text = bytes.dup.force_encoding(Encoding::UTF_8)
      return { "status" => "unknown", "reason" => "invalid_utf8_certificate" } unless text.valid_encoding?

      result = GenAudit.verify(File.dirname(path), File.basename(path), text)
      result.merge("path" => path)
    rescue StandardError => e
      { "status" => "unknown", "reason" => "verify_error:#{e.class}:#{e.message}", "path" => path }
    end

    # CLI entry point for tools/cap_rails_replay.rb.
    # Returns 0 for checked_proved, 1 for unknown, 2 for bad arguments.
    def run(argv)
      args = Array(argv)
      if args.length != 2
        warn "usage: cap_rails_replay.rb <scenario_json> <output_dir>"
        return 2
      end

      scenario_path, output_dir = args
      unless File.file?(scenario_path)
        warn "scenario file not found: #{scenario_path}"
        return 2
      end
      if File.exist?(output_dir) && !File.directory?(output_dir)
        warn "output path is not a directory: #{output_dir}"
        return 2
      end

      begin
        load_scenario(scenario_path)
      rescue ArgumentError, JSON::ParserError, SystemCallError => e
        warn "cap_rails_replay: #{e.message}"
        return 2
      end

      report = analyze(scenario_path, output_dir)
      puts JSON.generate(report)
      if report["status"] == "checked_proved" && report.dig("certificate", "status") == "proved"
        0
      else
        1
      end
    rescue SystemCallError, ArgumentError => e
      warn "cap_rails_replay: #{e.message}"
      2
    end

    # ----------------------------------------------------------------
    # Scenario loading and reporting
    # ----------------------------------------------------------------

    def load_scenario(scenario_path)
      path = scenario_path.to_s
      raise ArgumentError, "scenario file not found: #{path}" unless File.file?(path)

      doc = JSON.parse(File.read(path, encoding: "UTF-8"))
      raise ArgumentError, "scenario JSON must be an object" unless doc.is_a?(Hash)

      scenario = doc["scenario"] || doc["name"]
      unless scenario.is_a?(String) && !scenario.empty?
        raise ArgumentError, "scenario JSON must contain a string scenario"
      end

      [scenario, doc]
    end

    def base_report(scenario, doc, source_path: nil)
      report = {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "capability" => CAPABILITY,
        "status" => "unknown",
        "scenario" => scenario,
        "scenario_path" => source_path,
        "scenario_input" => doc.is_a?(Hash) ? doc : nil,
        "rails_version" => ActiveRecord::VERSION::STRING,
        "active_record_version" => ActiveRecord::VERSION::STRING,
        "runtime" => nil,
        "lean_comparison" => {
          "status" => "unknown",
          "checks" => []
        },
        "certificate" => {
          "status" => "unknown",
          "reason" => "not_generated"
        },
        "reasons" => [],
        "explicit_unknown" => unknown_boundaries
      }
      report.merge!(unknown_boundaries)
      report
    end

    def finish_unknown(report, output_dir, reason)
      report["status"] = "unknown"
      report["reasons"] = Array(report["reasons"]) + Array(reason)
      report["reasons"] = report["reasons"].compact.uniq
      report["explicit_unknown"] = unknown_boundaries
      report.merge!(unknown_boundaries)
      write_report_if_possible(output_dir, report)
      report
    end

    def finish_report(report, output_dir)
      report["explicit_unknown"] = unknown_boundaries
      report.merge!(unknown_boundaries)
      write_report_if_possible(output_dir, report)
      report
    end

    def write_report_if_possible(output_dir, report)
      return unless output_dir

      FileUtils.mkdir_p(output_dir)
      File.binwrite(File.join(output_dir, "report.json"), JSON.pretty_generate(report))
    rescue StandardError
      nil
    end

    # ----------------------------------------------------------------
    # Scenario dispatch
    # ----------------------------------------------------------------

    def run_scenario(scenario, doc, output_dir, source_path: nil)
      report = base_report(scenario, doc, source_path: source_path)

      if UNMODELED_SCENARIOS.include?(scenario)
        return finish_unknown(report, output_dir, "unmodeled_raw_sql_or_trigger")
      end

      unless SUPPORTED_SCENARIOS.include?(scenario)
        return finish_unknown(report, output_dir, "unsupported_scenario:#{scenario}")
      end

      inputs = doc["inputs"].is_a?(Hash) ? doc["inputs"] : {}
      live = execute_live_scenario(scenario, inputs)
      report["runtime"] = live.fetch("runtime")
      checks = live.fetch("checks")
      reasons = live.fetch("reasons")
      report["lean_comparison"] = {
        "status" => reasons.empty? ? "matched" : "mismatched",
        "checks" => checks,
        "reasons" => reasons
      }

      if !reasons.empty?
        report["status"] = "unknown"
        report["reasons"] = reasons.uniq
        report["certificate"] = { "status" => "unknown", "reason" => "runtime_mismatch" }
        return finish_report(report, output_dir)
      end

      FileUtils.mkdir_p(output_dir)
      certificate_text = build_certificate(live.fetch("lean"))
      certificate = GenAudit.verify(output_dir, CERTIFICATE_FILENAME, certificate_text)
      report["certificate"] = certificate

      if certificate["status"] == "proved"
        report["status"] = "checked_proved"
        report["reasons"] = []
      else
        report["status"] = "unknown"
        report["reasons"] = ["certificate_#{certificate['status']}"]
      end

      finish_report(report, output_dir)
    rescue ArgumentError => e
      finish_unknown(report || base_report(scenario, doc, source_path: source_path), output_dir, e.message)
    end

    def execute_live_scenario(scenario, inputs)
      case scenario
      when "callback_commit_order"
        scenario_callback_commit_order(inputs)
      when "validation_abort"
        scenario_validation_abort(inputs)
      when "optimistic_lock_conflict"
        scenario_optimistic_lock_conflict(inputs)
      when "db_unique_violation"
        scenario_db_unique_violation(inputs)
      when "transaction_rollback_isolation"
        scenario_transaction_rollback_isolation(inputs)
      else
        raise ArgumentError, "unsupported_scenario:#{scenario}"
      end
    end

    # ----------------------------------------------------------------
    # Disposable Rails 8 ActiveRecord + SQLite3 WAL harness
    # ----------------------------------------------------------------

    def with_live_replay
      dir = Dir.mktmpdir("cap-rails-replay-w178")
      db_path = File.join(dir, "replay.sqlite3")
      events = []
      phase = { "value" => "setup" }
      subscribers = []

      begin
        ActiveRecord::Base.logger = nil
        ActiveRecord::Migration.verbose = false

        subscribers << ActiveSupport::Notifications.subscribe("sql.active_record") do |name, start, finish, _id, payload|
          events << {
            "phase" => phase["value"],
            "name" => name,
            "duration_ms" => ((finish - start) * 1000.0).round(3),
            "payload_name" => payload[:name].to_s,
            "cached" => payload[:cached] == true
          }
        end
        subscribers << ActiveSupport::Notifications.subscribe("transaction.active_record") do |name, start, finish, _id, payload|
          events << {
            "phase" => phase["value"],
            "name" => name,
            "duration_ms" => ((finish - start) * 1000.0).round(3),
            "outcome" => payload[:outcome].to_s
          }
        end

        ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: db_path)
        connection = ActiveRecord::Base.connection
        connection.execute("PRAGMA journal_mode = WAL")
        journal_mode = connection.select_value("PRAGMA journal_mode").to_s.downcase

        phase["value"] = "schema"
        ActiveRecord::Schema.define do
          create_table :widgets, force: true do |t|
            t.string :email, null: false
            t.string :label, null: false, default: ""
            t.integer :lock_version, null: false, default: 0
            t.integer :save_stamp, null: false, default: 0
          end
          add_index :widgets, :email, unique: true
        end
        ReplayWidget.reset_column_information

        phase["value"] = "scenario"
        result = yield(ReplayWidget, phase)

        meta = {
          "adapter" => connection.adapter_name,
          "journal_mode" => journal_mode,
          "database_disposable" => true,
          "database_file" => File.basename(db_path),
          "rails_version" => ActiveRecord::VERSION::STRING,
          "active_record_version" => ActiveRecord::VERSION::STRING,
          "sqlite3_gem_version" => defined?(SQLite3::VERSION) ? SQLite3::VERSION : nil,
          "sqlite3_library_version" => defined?(SQLite3::SQLITE_VERSION) ? SQLite3::SQLITE_VERSION : nil,
          "notifications" => summarize_notifications(events)
        }
        result.merge("meta" => meta)
      ensure
        subscribers.each do |subscriber|
          begin
            ActiveSupport::Notifications.unsubscribe(subscriber)
          rescue StandardError
            nil
          end
        end
        begin
          ActiveRecord::Base.connection_pool.disconnect!
        rescue StandardError
          nil
        end
        cleanup_temp_dir(dir)
      end
    end

    def cleanup_temp_dir(dir)
      return unless dir

      6.times do
        begin
          FileUtils.rm_rf(dir)
        rescue StandardError
          nil
        end
        break unless File.exist?(dir)

        sleep 0.05
      end
    end

    def summarize_notifications(events)
      by_name = events.group_by { |event| event["name"] }.transform_values(&:length)
      by_phase = events.group_by { |event| event["phase"] }.transform_values(&:length)
      transaction_events = events.select { |event| event["name"] == "transaction.active_record" }
      {
        "subscriber" => "ActiveSupport::Notifications",
        "total_event_count" => events.length,
        "event_names" => by_name,
        "phase_counts" => by_phase,
        "sql_event_count" => events.count { |event| event["name"] == "sql.active_record" },
        "transaction_event_count" => transaction_events.length,
        "transaction_events" => transaction_events,
        "events" => events.first(200)
      }
    end

    # ----------------------------------------------------------------
    # Five live scenarios
    # ----------------------------------------------------------------

    def input_string(inputs, key, default)
      return default unless inputs.is_a?(Hash) && inputs.key?(key)

      value = inputs[key]
      raise ArgumentError, "input #{key} must be a string" unless value.is_a?(String)

      value
    end

    def runtime_row(record)
      return nil unless record

      {
        "id" => record.id,
        "email" => record.email,
        "label" => record.label,
        "lock_version" => record.lock_version,
        "save_stamp" => record.save_stamp
      }
    end

    def model_row(record)
      {
        "id" => record.id,
        "key" => record.email,
        "value" => record.label,
        "lock_version" => record.lock_version,
        "save_stamp" => record.save_stamp
      }
    end

    def add_check(checks, name, passed, observed, expected = true)
      checks << {
        "name" => name,
        "passed" => passed == true,
        "observed" => observed,
        "expected" => expected
      }
      passed == true
    end

    def reasons_from_checks(checks)
      checks.reject { |check| check["passed"] }.map { |check| "check_failed:#{check['name']}" }
    end

    def scenario_callback_commit_order(inputs)
      raw = input_string(inputs, "raw_email", "  Alice@Example.COM ")
      label = input_string(inputs, "label", "alpha")
      expected_key = raw.strip.downcase

      live = with_live_replay do |widget, _phase|
        before = widget.count
        record = widget.new(email: raw, label: label)
        record.cap_events = []
        saved = record.save
        callbacks = Array(record.cap_events).dup
        after = widget.count
        reloaded = record.id ? widget.find_by(id: record.id) : nil

        checks = []
        add_check(checks, "save_succeeded", saved == true, saved)
        add_check(checks, "rows_inserted", after == before + 1, { "before" => before, "after" => after }, before + 1)
        add_check(checks, "callbacks_exact_order",
                  callbacks == %w[before_validation before_save after_commit],
                  callbacks, %w[before_validation before_save after_commit])
        add_check(checks, "normalized_email", reloaded && reloaded.email == expected_key,
                  reloaded&.email, expected_key)
        add_check(checks, "label_persisted", reloaded && reloaded.label == label, reloaded&.label, label)
        add_check(checks, "lock_version_initial", reloaded && reloaded.lock_version == 0,
                  reloaded&.lock_version, 0)
        add_check(checks, "save_stamp_incremented", reloaded && reloaded.save_stamp == 1,
                  reloaded&.save_stamp, 1)

        stored = {
          "id" => reloaded&.id || record.id || 1,
          "key" => expected_key,
          "value" => label,
          "lock_version" => 0,
          "save_stamp" => 1
        }
        runtime = {
          "scenario" => "callback_commit_order",
          "outcome" => saved ? "committed" : "invalid",
          "callbacks" => callbacks,
          "saved" => saved,
          "normalized_email" => record.email,
          "expected_normalized_email" => expected_key,
          "rows_before" => before,
          "rows_after" => after,
          "row" => runtime_row(reloaded),
          "record_row" => runtime_row(record),
          "errors" => record.errors.full_messages
        }
        lean = {
          "kind" => "save",
          "normalize_key" => expected_key,
          "validate" => true,
          "db_rows" => [],
          "op" => {
            "id" => stored["id"],
            "raw_key" => raw,
            "value" => label,
            "expected_lock_version" => 0,
            "is_insert" => true
          },
          "expected" => {
            "outcome" => "committed",
            "callbacks" => %w[before_validation before_save after_commit],
            "rows" => [stored],
            "persisted" => stored
          }
        }
        { "runtime" => runtime, "lean" => lean, "checks" => checks, "reasons" => reasons_from_checks(checks) }
      end
      live.merge("runtime" => live["runtime"].merge(live["meta"]))
    end

    def scenario_validation_abort(inputs)
      raw = input_string(inputs, "raw_email", "   ")
      label = input_string(inputs, "label", "invalid")
      expected_key = raw.strip.downcase

      live = with_live_replay do |widget, _phase|
        before = widget.count
        record = widget.new(email: raw, label: label)
        record.cap_events = []
        saved = record.save
        callbacks = Array(record.cap_events).dup
        after = widget.count

        checks = []
        add_check(checks, "save_returned_false", saved == false, saved, false)
        add_check(checks, "started_empty", before == 0, before, 0)
        add_check(checks, "rows_unchanged", after == before, { "before" => before, "after" => after }, before)
        add_check(checks, "callbacks_before_validation_only",
                  callbacks == %w[before_validation], callbacks, %w[before_validation])
        add_check(checks, "no_before_save", !callbacks.include?("before_save"), callbacks, "absent")
        add_check(checks, "no_after_commit", !callbacks.include?("after_commit"), callbacks, "absent")
        add_check(checks, "normalized_email", record.email == expected_key, record.email, expected_key)
        add_check(checks, "validation_errors_present", record.errors.any?, record.errors.full_messages, "non-empty")

        runtime = {
          "scenario" => "validation_abort",
          "outcome" => "invalid",
          "saved" => saved,
          "callbacks" => callbacks,
          "normalized_email" => record.email,
          "expected_normalized_email" => expected_key,
          "validation_errors" => record.errors.full_messages,
          "rows_before" => before,
          "rows_after" => after,
          "row" => runtime_row(record.id ? widget.find_by(id: record.id) : nil),
          "record_row" => runtime_row(record)
        }
        lean = {
          "kind" => "save",
          "normalize_key" => expected_key,
          "validate" => false,
          "db_rows" => [],
          "op" => {
            "id" => 1,
            "raw_key" => raw,
            "value" => label,
            "expected_lock_version" => 0,
            "is_insert" => true
          },
          "expected" => {
            "outcome" => "invalid",
            "callbacks" => %w[before_validation],
            "rows" => [],
            "persisted" => nil
          }
        }
        { "runtime" => runtime, "lean" => lean, "checks" => checks, "reasons" => reasons_from_checks(checks) }
      end
      live.merge("runtime" => live["runtime"].merge(live["meta"]))
    end

    def scenario_optimistic_lock_conflict(inputs)
      seed_email = input_string(inputs, "seed_email", "seed@example.com")
      raw_key = input_string(inputs, "raw_email", " Seed@Example.COM ")
      first_label = input_string(inputs, "first_label", "writer-one")
      second_label = input_string(inputs, "second_label", "writer-two")
      normalized_key = raw_key.strip.downcase
      seed_key = seed_email.strip.downcase

      live = with_live_replay do |widget, phase|
        phase["value"] = "seed"
        seed = widget.create!(email: seed_key, label: "seed")
        row_id = seed.id
        phase["value"] = "scenario"

        w1 = widget.find(row_id)
        w2 = widget.find(row_id)
        v0 = w1.lock_version
        w1.cap_events = []
        w2.cap_events = []
        w1.label = first_label
        first_saved = w1.save
        first_callbacks = Array(w1.cap_events).dup
        first_lock_after = w1.lock_version

        w2.label = second_label
        stale_exception = nil
        begin
          w2.save
        rescue StandardError => e
          stale_exception = e
        end
        second_callbacks = Array(w2.cap_events).dup
        reloaded = widget.find(row_id)
        after = widget.count

        checks = []
        add_check(checks, "initial_lock_version", v0 == 0, v0, 0)
        add_check(checks, "first_save_succeeded", first_saved == true, first_saved, true)
        add_check(checks, "first_callbacks_exact_order",
                  first_callbacks == %w[before_validation before_save after_commit],
                  first_callbacks, %w[before_validation before_save after_commit])
        add_check(checks, "first_lock_version_bumped", first_lock_after == v0 + 1, first_lock_after, v0 + 1)
        add_check(checks, "stale_writer_exception",
                  stale_exception.is_a?(ActiveRecord::StaleObjectError),
                  stale_exception&.class&.name, "ActiveRecord::StaleObjectError")
        add_check(checks, "second_callbacks_before_failure",
                  second_callbacks == %w[before_validation before_save],
                  second_callbacks, %w[before_validation before_save])
        add_check(checks, "first_write_intact", reloaded.label == first_label, reloaded.label, first_label)
        add_check(checks, "lock_version_after", reloaded.lock_version == v0 + 1,
                  reloaded.lock_version, v0 + 1)
        add_check(checks, "save_stamp_incremented", reloaded.save_stamp == 2,
                  reloaded.save_stamp, 2)
        add_check(checks, "row_count_unchanged", after == 1, after, 1)

        seed_row = {
          "id" => row_id,
          "key" => seed_key,
          "value" => "seed",
          "lock_version" => 0,
          "save_stamp" => 1
        }
        expected_row = {
          "id" => row_id,
          "key" => normalized_key,
          "value" => first_label,
          "lock_version" => v0 + 1,
          "save_stamp" => 2
        }
        op1 = {
          "id" => row_id,
          "raw_key" => raw_key,
          "value" => first_label,
          "expected_lock_version" => v0,
          "is_insert" => false
        }
        op2 = {
          "id" => row_id,
          "raw_key" => raw_key,
          "value" => second_label,
          "expected_lock_version" => v0,
          "is_insert" => false
        }
        runtime = {
          "scenario" => "optimistic_lock_conflict",
          "outcome" => "staleObjectError",
          "first_outcome" => first_saved ? "committed" : "failed",
          "first_callbacks" => first_callbacks,
          "first_lock_version_after" => first_lock_after,
          "second_callbacks" => second_callbacks,
          "second_exception_class" => stale_exception&.class&.name,
          "second_exception_message" => stale_exception&.message,
          "initial_lock_version" => v0,
          "rows_before" => 1,
          "rows_after" => after,
          "row" => runtime_row(reloaded)
        }
        lean = {
          "kind" => "lock",
          "normalize_key" => normalized_key,
          "validate" => true,
          "db_rows" => [seed_row],
          "op1" => op1,
          "op2" => op2,
          "expected1" => {
            "outcome" => "committed",
            "callbacks" => %w[before_validation before_save after_commit],
            "rows" => [expected_row],
            "persisted" => expected_row
          },
          "expected2" => {
            "outcome" => "staleObjectError",
            "callbacks" => %w[before_validation before_save],
            "rows" => [expected_row],
            "persisted" => nil
          }
        }
        { "runtime" => runtime, "lean" => lean, "checks" => checks, "reasons" => reasons_from_checks(checks) }
      end
      live.merge("runtime" => live["runtime"].merge(live["meta"]))
    end

    def scenario_db_unique_violation(inputs)
      seed_email = input_string(inputs, "seed_email", "unique@example.com")
      raw_dup = input_string(inputs, "raw_email", " UNIQUE@Example.COM ")
      label = input_string(inputs, "label", "duplicate")
      seed_key = seed_email.strip.downcase
      normalized_key = raw_dup.strip.downcase

      live = with_live_replay do |widget, phase|
        phase["value"] = "seed"
        seed = widget.create!(email: seed_key, label: "seed")
        row_id = seed.id
        phase["value"] = "scenario"

        before = widget.count
        duplicate = widget.new(email: raw_dup, label: label)
        duplicate.cap_events = []
        exception = nil
        begin
          duplicate.save
        rescue StandardError => e
          exception = e
        end
        callbacks = Array(duplicate.cap_events).dup
        after = widget.count
        remaining = widget.find(row_id)
        duplicate_count = widget.where(email: normalized_key).count

        checks = []
        add_check(checks, "exception_record_not_unique",
                  exception.is_a?(ActiveRecord::RecordNotUnique),
                  exception&.class&.name, "ActiveRecord::RecordNotUnique")
        add_check(checks, "callbacks_before_failure",
                  callbacks == %w[before_validation before_save],
                  callbacks, %w[before_validation before_save])
        add_check(checks, "no_after_commit", !callbacks.include?("after_commit"), callbacks, "absent")
        add_check(checks, "rows_unchanged", before == 1 && after == 1,
                  { "before" => before, "after" => after }, 1)
        add_check(checks, "existing_row_intact", remaining.label == "seed", remaining.label, "seed")
        add_check(checks, "unique_key_count_preserved", duplicate_count == 1,
                  duplicate_count, 1)

        seed_row = {
          "id" => row_id,
          "key" => seed_key,
          "value" => "seed",
          "lock_version" => 0,
          "save_stamp" => 1
        }
        runtime = {
          "scenario" => "db_unique_violation",
          "outcome" => "recordNotUnique",
          "exception_class" => exception&.class&.name,
          "exception_message" => exception&.message,
          "callbacks" => callbacks,
          "normalized_duplicate_key" => duplicate.email,
          "rows_before" => before,
          "rows_after" => after,
          "row" => runtime_row(remaining)
        }
        lean = {
          "kind" => "save",
          "normalize_key" => normalized_key,
          "validate" => true,
          "db_rows" => [seed_row],
          "op" => {
            "id" => row_id + 1,
            "raw_key" => raw_dup,
            "value" => label,
            "expected_lock_version" => 0,
            "is_insert" => true
          },
          "expected" => {
            "outcome" => "recordNotUnique",
            "callbacks" => %w[before_validation before_save],
            "rows" => [seed_row],
            "persisted" => nil
          }
        }
        { "runtime" => runtime, "lean" => lean, "checks" => checks, "reasons" => reasons_from_checks(checks) }
      end
      live.merge("runtime" => live["runtime"].merge(live["meta"]))
    end

    def scenario_transaction_rollback_isolation(inputs)
      raw = input_string(inputs, "raw_email", " Rollback@Example.COM ")
      label = input_string(inputs, "label", "rolled-back")
      expected_key = raw.strip.downcase

      live = with_live_replay do |widget, _phase|
        before = widget.count
        record = widget.new(email: raw, label: label)
        record.cap_events = []
        ActiveRecord::Base.transaction do
          record.save!
          raise ActiveRecord::Rollback
        end
        callbacks = Array(record.cap_events).dup
        after = widget.count
        persisted = widget.where(email: expected_key).count

        checks = []
        add_check(checks, "started_empty", before == 0, before, 0)
        add_check(checks, "callbacks_include_after_rollback",
                  callbacks == %w[before_validation before_save after_rollback],
                  callbacks, %w[before_validation before_save after_rollback])
        add_check(checks, "after_commit_suppressed",
                  !callbacks.include?("after_commit"), callbacks, "absent")
        add_check(checks, "rows_unchanged", after == before, { "before" => before, "after" => after }, before)
        add_check(checks, "row_not_persisted", persisted == 0, persisted, 0)
        add_check(checks, "normalized_in_memory", record.email == expected_key, record.email, expected_key)

        runtime = {
          "scenario" => "transaction_rollback_isolation",
          "outcome" => "rolledBack",
          "callbacks" => callbacks,
          "raised_active_record_rollback" => true,
          "normalized_email" => record.email,
          "expected_normalized_email" => expected_key,
          "rows_before" => before,
          "rows_after" => after,
          "persisted_matching_rows" => persisted,
          "row" => runtime_row(record.id ? widget.find_by(id: record.id) : nil),
          "record_row" => runtime_row(record)
        }
        lean = {
          "kind" => "transaction",
          "normalize_key" => expected_key,
          "validate" => true,
          "db_rows" => [],
          "op" => {
            "id" => 1,
            "raw_key" => raw,
            "value" => label,
            "expected_lock_version" => 0,
            "is_insert" => true
          },
          "expected" => {
            "outcome" => "rolledBack",
            "callbacks" => %w[before_validation before_save after_rollback],
            "rows" => [],
            "persisted" => nil
          }
        }
        { "runtime" => runtime, "lean" => lean, "checks" => checks, "reasons" => reasons_from_checks(checks) }
      end
      live.merge("runtime" => live["runtime"].merge(live["meta"]))
    end

    # ----------------------------------------------------------------
    # Lean certificate generation
    # ----------------------------------------------------------------

    def build_certificate(lean)
      base = GenAudit.base("CapRailsReplay")
      common = <<~LEAN
        #{base}

        open CapRailsReplay

        def replayTwo (cfg : Config) (db : DbState) (op1 op2 : SaveOp) :
            Option (Prod SaveResult SaveResult) :=
          match runSave cfg db op1 with
          | none => none
          | some r1 =>
              match runSave cfg r1.db op2 with
              | none => none
              | some r2 => some (Prod.mk r1 r2)
      LEAN

      case lean.fetch("kind")
      when "save"
        <<~LEAN
          #{common}

          def certificateConfig : Config := #{lean_config(lean)}
          def certificateDb : DbState := { rows := #{lean_rows(lean.fetch('db_rows'))} }
          def certificateOp : SaveOp := #{lean_op(lean.fetch('op'))}
          def certificateExpected : SaveResult := #{lean_result(lean.fetch('expected'))}

          theorem certificateReplay :
              runSave certificateConfig certificateDb certificateOp = some certificateExpected := by
            decide
        LEAN
      when "lock"
        <<~LEAN
          #{common}

          def certificateConfig : Config := #{lean_config(lean)}
          def certificateDb : DbState := { rows := #{lean_rows(lean.fetch('db_rows'))} }
          def certificateOp1 : SaveOp := #{lean_op(lean.fetch('op1'))}
          def certificateOp2 : SaveOp := #{lean_op(lean.fetch('op2'))}
          def certificateExpected1 : SaveResult := #{lean_result(lean.fetch('expected1'))}
          def certificateExpected2 : SaveResult := #{lean_result(lean.fetch('expected2'))}

          theorem certificateReplay :
              replayTwo certificateConfig certificateDb certificateOp1 certificateOp2 =
                some (Prod.mk certificateExpected1 certificateExpected2) := by
            decide
        LEAN
      when "transaction"
        <<~LEAN
          #{common}

          def certificateConfig : Config := #{lean_config(lean)}
          def certificateDb : DbState := { rows := #{lean_rows(lean.fetch('db_rows'))} }
          def certificateOp : SaveOp := #{lean_op(lean.fetch('op'))}
          def certificateExpected : SaveResult := #{lean_result(lean.fetch('expected'))}

          theorem certificateReplay :
              runTransaction certificateConfig certificateDb certificateOp true =
                some certificateExpected := by
            decide
        LEAN
      else
        raise ArgumentError, "unknown certificate kind: #{lean['kind']}"
      end
    end

    def lean_config(lean)
      "{ normalize := fun _ => #{lean_string(lean.fetch('normalize_key'))}, " \
        "validate := fun _ => #{lean_bool(lean.fetch('validate'))}, " \
        "hasUnmodeledRawSql := false, hasUnmodeledTrigger := false }"
    end

    def lean_op(op)
      "{ id := #{Integer(op.fetch('id'))}, " \
        "rawKey := #{lean_string(op.fetch('raw_key'))}, " \
        "value := #{lean_string(op.fetch('value'))}, " \
        "expectedLockVersion := #{Integer(op.fetch('expected_lock_version'))}, " \
        "isInsert := #{lean_bool(op.fetch('is_insert'))} }"
    end

    def lean_result(result)
      persisted = result["persisted"]
      persisted_text = persisted ? "some #{lean_row(persisted)}" : "none"
      callbacks = Array(result.fetch("callbacks")).map do |name|
        LEAN_CALLBACKS.fetch(name)
      end.join(", ")
      "{ outcome := #{LEAN_OUTCOMES.fetch(result.fetch('outcome'))}, " \
        "callbacks := [#{callbacks}], " \
        "db := { rows := #{lean_rows(result.fetch('rows'))} }, " \
        "persisted := #{persisted_text} }"
    end

    def lean_rows(rows)
      "[" + Array(rows).map { |row| lean_row(row) }.join(", ") + "]"
    end

    def lean_row(row)
      "{ id := #{Integer(row.fetch('id'))}, " \
        "key := #{lean_string(row.fetch('key'))}, " \
        "value := #{lean_string(row.fetch('value'))}, " \
        "lockVersion := #{Integer(row.fetch('lock_version'))}, " \
        "saveStamp := #{Integer(row.fetch('save_stamp'))} }"
    end

    def lean_bool(value)
      value == true ? "true" : "false"
    end

    def lean_string(value)
      escaped = value.to_s.each_char.map do |ch|
        case ch
        when "\\" then "\\\\"
        when "\"" then "\\\""
        when "\n" then "\\n"
        when "\r" then "\\r"
        when "\t" then "\\t"
        else
          if ch.ord < 128
            ch
          else
            format("\\u%04x", ch.ord)
          end
        end
      end.join
      "\"#{escaped}\""
    end
  end
end
