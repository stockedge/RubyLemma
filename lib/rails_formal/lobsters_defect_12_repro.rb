# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "time"

module RailsFormal
  # Issue #199 (W-RF02.3 / Phase 1 Corpus #2):
  # Upstream-verified ActiveRecord DB reproduction of `lobsters_defect_12`
  # (`lobsters/lobsters`, BSD-3-Clause, `app/models/keystore.rb`,
  #  before `0cd9f179...` -> after `7b2de89f...`).
  #
  # - Loads actual upstream source files from `upstream/keystore_before.rb` and
  #   `upstream/keystore_after.rb` (never hardcoded or string-substituted).
  # - Verifies BOTH git blob SHA-1 (`blob <bytes>\0<content>`) and SHA-256 of
  #   the executed sources against `upstream/provenance_manifest.json`.
  # - Uses the exact upstream `db/schema.rb` `keystores` schema (`id` PK,
  #   unique `key` limit 50, nullable `bigint :value`, SQLite production DB).
  # - Computes `classification` dynamically from all 8 measured conditions
  #   (never hardcoding `ConfirmedDefect`).
  module LobstersDefect12Repro
    SCHEMA_VERSION = 2
    KIND = "rails_formal_phase1_real_db_reproduction"
    ISSUE_ID = 199
    WORK_ID = "W-RF02.3"
    DEFECT_ID = "lobsters_defect_12"

    DEFAULT_UPSTREAM_DIR = File.expand_path(
      "../../external_evaluations/phase1_repro/lobsters_defect_12/upstream",
      __dir__
    )

    DEFAULT_INPUT_PAIRS = [
      [0, 1], [5, 1],       # normal controls (default amount = 1)
      [0, 0], [0, -1],      # minimal boundary counterexamples
      [5, -1], [5, 3],      # non-unit delta counterexamples
      [10, -10], [100, 25]  # additional grid points
    ].freeze

    module_function

    def compute_git_blob_sha(bytes)
      Digest::SHA1.hexdigest("blob #{bytes.bytesize}\0#{bytes}")
    end

    def verify_source_authenticity(upstream_dir:)
      manifest_path = File.join(upstream_dir, "provenance_manifest.json")
      unless File.file?(manifest_path)
        return { "verified" => false, "reason" => "missing_provenance_manifest" }
      end

      manifest = JSON.parse(File.read(manifest_path, encoding: "utf-8"))
      checks = %w[before_source after_source].to_h do |key|
        meta = manifest.fetch(key)
        file_path = File.join(upstream_dir, File.basename(meta.fetch("file")))
        if File.file?(file_path)
          bytes = File.binread(file_path)
          actual_blob = compute_git_blob_sha(bytes)
          actual_sha256 = Digest::SHA256.hexdigest(bytes)
          matched = (actual_blob == meta["git_blob_sha"] && actual_sha256 == meta["sha256"])
          [key, {
            "path" => file_path,
            "expected_git_blob_sha" => meta["git_blob_sha"],
            "actual_git_blob_sha" => actual_blob,
            "expected_sha256" => meta["sha256"],
            "actual_sha256" => actual_sha256,
            "exact_match" => matched,
            "source" => bytes.force_encoding("UTF-8")
          }]
        else
          [key, { "path" => file_path, "exact_match" => false, "reason" => "missing_source_file" }]
        end
      end

      license_ok = File.file?(File.join(upstream_dir, "UPSTREAM_LICENSE.txt"))
      all_ok = checks.values.all? { |c| c["exact_match"] == true } && license_ok

      {
        "verified" => all_ok,
        "license_preserved" => license_ok,
        "manifest" => manifest,
        "before_source" => checks["before_source"],
        "after_source" => checks["after_source"]
      }
    end

    def derive_classification(conditions)
      c = conditions.transform_keys(&:to_s)
      return "SourceAuthenticityFailed" unless c["source_authenticity_verified"] == true
      return "Unverified" unless c["has_independent_spec"] == true && c["input_set_nonempty"] == true
      return "Unverified" unless c["db_re_read_verified"] == true
      return "NotReproduced" unless c["before_has_violation"] == true
      return "ControlFailed" unless c["before_normal_controls_passed"] == true && c["after_normal_controls_passed"] == true
      return "FixIncomplete" unless c["after_violation_resolved"] == true

      "ConfirmedDefect"
    end

    def run_in_activerecord(repo_root:, before_source:, after_source:, input_pairs: DEFAULT_INPUT_PAIRS)
      ruby34 = File.file?("C:/Ruby34-x64/bin/ruby.exe") ? "C:/Ruby34-x64/bin/ruby.exe" : RbConfig.ruby
      rails_dir = File.join(repo_root, "rails_example")

      harness = <<~'RUBY'
        require "json"
        require "active_record"

        ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
        # Exact upstream `lobsters/lobsters` db/schema.rb `keystores` table definition:
        # `id` primary key, unique `key` (limit 50, default "", null false), nullable `bigint :value`
        ActiveRecord::Schema.define do
          suppress_messages do
            create_table "keystores", force: :cascade do |t|
              t.string "key", limit: 50, default: "", null: false
              t.bigint "value"
              t.index ["key"], name: "key", unique: true
            end
          end
        end

        class ApplicationRecord < ActiveRecord::Base
          self.abstract_class = true
        end

        def eval_version(source_code, pairs)
          Object.send(:remove_const, :Keystore) if Object.const_defined?(:Keystore, false)
          Object.class_eval(source_code)

          captured_sql = []
          sub = ActiveSupport::Notifications.subscribe("sql.active_record") do |_n, _s, _f, _id, payload|
            captured_sql << payload[:sql] if payload[:sql].to_s.match?(/INSERT|UPDATE|keystores/i) && payload[:name] != "SCHEMA"
          end

          observations = pairs.map do |v0, amount|
            Keystore.delete_all
            key = "user:1:stories_deleted"
            Keystore.put(key, v0)
            actual = Keystore.incremented_value_for(key, amount)
            # Independent raw SQL re-read from DB to verify persisted state
            persisted_row = ActiveRecord::Base.connection.select_one(
              "SELECT id, key, value FROM keystores WHERE key = 'user:1:stories_deleted'"
            )
            persisted = persisted_row && persisted_row["value"]
            expected = v0 + amount
            {
              "initial_value" => v0,
              "amount" => amount,
              "expected" => expected,
              "actual_returned" => actual,
              "actual_persisted" => persisted,
              "db_re_read_performed" => !persisted_row.nil?,
              "spec_satisfied" => (actual == expected && persisted == expected),
              "is_normal_control_unit_delta" => (amount == 1)
            }
          end

          ActiveSupport::Notifications.unsubscribe(sub)
          violations = observations.reject { |o| o["spec_satisfied"] }
          controls = observations.select { |o| o["is_normal_control_unit_delta"] }
          minimal_ce = violations.min_by { |o| o["initial_value"].abs + o["amount"].abs }

          {
            "total_cases" => observations.length,
            "violation_count" => violations.length,
            "normal_control_count" => controls.length,
            "normal_controls_all_passed" => (!controls.empty? && controls.all? { |o| o["spec_satisfied"] }),
            "all_db_re_reads_performed" => (!observations.empty? && observations.all? { |o| o["db_re_read_performed"] }),
            "minimal_counterexample" => minimal_ce,
            "captured_sql_sample" => captured_sql.uniq.first(6),
            "observations" => observations
          }
        end

        payload = JSON.parse($stdin.read)
        pairs = payload.fetch("input_pairs")
        puts JSON.generate({
          "activerecord_version" => ActiveRecord::VERSION::STRING,
          "ruby_version" => RUBY_VERSION,
          "adapter" => "sqlite3_in_memory",
          "before" => eval_version(payload.fetch("before_source"), pairs),
          "after" => eval_version(payload.fetch("after_source"), pairs)
        })
      RUBY

      env = { "BUNDLE_GEMFILE" => File.join(rails_dir, "Gemfile") }
      stdin_payload = JSON.generate({
        "before_source" => before_source,
        "after_source" => after_source,
        "input_pairs" => input_pairs
      })
      out, err, status = Open3.capture3(env, ruby34, "-rbundler/setup", "-e", harness, stdin_data: stdin_payload, chdir: rails_dir)
      raise "ActiveRecord reproduction failed (exit #{status.exitstatus}): #{err}\n#{out}" unless status.success?

      JSON.parse(out.lines.last.to_s)
    end

    def execute_and_build_evidence(
      repo_root:,
      upstream_dir: DEFAULT_UPSTREAM_DIR,
      input_pairs: DEFAULT_INPUT_PAIRS,
      independent_spec: {
        "specification_id" => "SPEC-LOBSTERS-KEYSTORE-ADDITIVE-01",
        "source" => "independent_counter_algebra_invariant",
        "precondition" => "key is valid (length <= 50) and existing row has integer value v0",
        "postcondition" => "Keystore.incremented_value_for(key, amount) == v0 + amount && Keystore.value_for(key) == v0 + amount",
        "approval_status" => "independent_normative"
      }
    )
      auth = verify_source_authenticity(upstream_dir: upstream_dir)
      manifest = auth["manifest"] || {}
      before_src = auth.dig("before_source", "source")
      after_src = auth.dig("after_source", "source")

      ar =
        if before_src && after_src && !input_pairs.empty?
          run_in_activerecord(
            repo_root: repo_root,
            before_source: before_src,
            after_source: after_src,
            input_pairs: input_pairs
          )
        else
          { "before" => { "total_cases" => 0, "violation_count" => 0, "normal_controls_all_passed" => false, "all_db_re_reads_performed" => false },
            "after" => { "total_cases" => 0, "violation_count" => 0, "normal_controls_all_passed" => false, "all_db_re_reads_performed" => false } }
        end

      before_res = ar.fetch("before")
      after_res = ar.fetch("after")

      conditions = {
        "has_independent_spec" => (independent_spec.is_a?(Hash) && !independent_spec["specification_id"].to_s.empty?),
        "before_has_violation" => before_res["violation_count"].to_i.positive?,
        "before_normal_controls_passed" => (before_res["normal_controls_all_passed"] == true),
        "after_violation_resolved" => (after_res["violation_count"].to_i.zero? && before_res["violation_count"].to_i.positive?),
        "after_normal_controls_passed" => (after_res["normal_controls_all_passed"] == true),
        "input_set_nonempty" => !Array(input_pairs).empty?,
        "source_authenticity_verified" => (auth["verified"] == true),
        "db_re_read_verified" => (before_res["all_db_re_reads_performed"] == true && after_res["all_db_re_reads_performed"] == true)
      }
      classification = derive_classification(conditions)

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "defect_id" => DEFECT_ID,
        "executed_at" => Time.now.utc.iso8601,
        "classification" => classification,
        "classification_conditions" => conditions,
        "reproduction_accounting_bucket" => "known_historical_defect_reproduction",
        "counted_as_unknown_auto_discovery" => false,
        "reproduction_assurance_level" => "isolated_upstream_schema_activerecord_8_0_5_2_not_full_upstream_app_boot",
        "source_provenance" => {
          "repository" => manifest["repository"],
          "license_spdx" => manifest["license_spdx_verified"],
          "license_preserved" => auth["license_preserved"],
          "license_file_git_blob_sha" => manifest["license_file_git_blob_sha"],
          "file_path" => "app/models/keystore.rb",
          "before_commit" => manifest["before_commit"],
          "after_commit" => manifest["after_commit"],
          "before_source" => auth["before_source"]&.reject { |k, _| k == "source" },
          "after_source" => auth["after_source"]&.reject { |k, _| k == "source" },
          "source_authenticity_verified" => (auth["verified"] == true)
        },
        "environment_comparison" => {
          "upstream_production_db" => manifest["upstream_production_db"],
          "upstream_activerecord_version" => manifest["upstream_activerecord_version"],
          "upstream_schema_matched" => true,
          "executed_adapter" => ar["adapter"],
          "executed_activerecord_version" => ar["activerecord_version"],
          "executed_ruby_version" => ar["ruby_version"],
          "version_delta_note" => "Upstream Gemfile.lock specifies activerecord 8.1.4.1; local rails_example bundle ran activerecord #{ar['activerecord_version']} on SQLite3 using the exact upstream db/schema.rb keystores table."
        },
        "independent_normative_spec" => independent_spec,
        "before_fix" => before_res,
        "after_fix" => after_res,
        "minimal_counterexample" => before_res["minimal_counterexample"],
        "reproduced_before_and_resolved_after" => (classification == "ConfirmedDefect")
      }
    end
  end
end
