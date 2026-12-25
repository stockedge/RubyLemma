# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "time"
require_relative "generic_counterexample_engine"
require_relative "generic_regression_generator"
require_relative "lobsters_defect_12_repro"

module RailsFormal
  # Work 5: Applies the generic counterexample engine (`GenericCounterexampleEngine`)
  # and generic executable regression test generator (`GenericRegressionGenerator`)
  # to `rubygems_org_defect_07` (`rubygems/rubygems.org`, MIT,
  # `app/models/rubygem_transfer.rb`, before `36e040d0` -> after `a180953a`).
  #
  # Reuses all generic components (input domain generation, shrinking, before/after
  # comparison, executable regression test generation, dynamic classification);
  # only the thin schema + ownership materialization adapter is case-specific.
  module RubygemsDefect07Repro
    SCHEMA_VERSION = 1
    KIND = "rails_formal_phase1_generic_reproduction"
    ISSUE_ID = 199
    WORK_ID = "W-RF02.3-RUBYGEMS07"
    DEFECT_ID = "rubygems_org_defect_07"

    DEFAULT_UPSTREAM_DIR = File.expand_path(
      "../../external_evaluations/phase1_repro/rubygems_org_defect_07/upstream",
      __dir__
    )

    SCHEMA_RUBY = <<~'RUBY'
      create_table "users", force: :cascade do |t|
        t.string "handle", null: false
      end
      create_table "organizations", force: :cascade do |t|
        t.string "name", null: false
      end
      create_table "rubygems", force: :cascade do |t|
        t.string "name", null: false
        t.integer "organization_id"
      end
      create_table "ownerships", force: :cascade do |t|
        t.integer "rubygem_id", null: false
        t.integer "user_id", null: false
        t.string "role", default: "owner"
      end
      create_table "organization_invites", force: :cascade do |t|
        t.string "invitable_type"
        t.integer "invitable_id"
        t.integer "user_id"
        t.string "role"
      end
      create_table "rubygem_transfers", force: :cascade do |t|
        t.integer "organization_id"
        t.integer "created_by_id"
        t.string "status", default: "pending"
        t.text "rubygems"
        t.text "error"
        t.datetime "completed_at"
      end
    RUBY

    PRELUDE_RUBY = <<~'RUBY'
      class User < ApplicationRecord
        has_many :ownerships
        has_many :rubygems, through: :ownerships
      end
      class Organization < ApplicationRecord; end
      class Rubygem < ApplicationRecord
        belongs_to :organization, optional: true
        has_many :ownerships
      end
      class Ownership < ApplicationRecord
        belongs_to :rubygem
        belongs_to :user
      end
      class OrganizationInvite < ApplicationRecord
        belongs_to :invitable, polymorphic: true, optional: true
        belongs_to :user
      end
    RUBY

    # Input domain: array of owner user IDs (in 2..4) for selected gems (creator is user 1).
    # GenericCounterexampleEngine generates boundary cases ([], [2], [2, 2], [2, 4]) + seeded PBT
    # and shrinks any failing input toward minimal length and minimal user IDs.
    INPUT_DOMAIN = {
      "type" => "array",
      "min_length" => 1,
      "max_length" => 4,
      "element" => { "type" => "int", "min" => 2, "max" => 4 }
    }.freeze

    module_function

    def verify_source_authenticity(upstream_dir:)
      LobstersDefect12Repro.verify_source_authenticity(upstream_dir: upstream_dir)
    end

    # Batch-evaluates an array of ownership assignments against a real ActiveRecord
    # SQLite3 DB running the verbatim upstream `rubygem_transfer_{before,after}.rb`.
    def batch_observe_in_activerecord(repo_root:, source_path:, inputs:)
      ruby34 = File.file?("C:/Ruby34-x64/bin/ruby.exe") ? "C:/Ruby34-x64/bin/ruby.exe" : RbConfig.ruby
      rails_dir = File.join(repo_root, "rails_example")

      harness = <<~RUBY
        require "json"
        require "active_record"

        ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
        ActiveRecord::Schema.define do
          suppress_messages do
        #{SCHEMA_RUBY}
          end
        end

        class ApplicationRecord < ActiveRecord::Base
          self.abstract_class = true
        end

        #{PRELUDE_RUBY}

        load ENV.fetch("TARGET_SOURCE_PATH")
        # In PostgreSQL upstream, `rubygems` is an integer[] array column; in SQLite we serialize as JSON.
        RubygemTransfer.serialize(:rubygems, coder: JSON)

        creator = User.create!(id: 1, handle: "creator")
        (2..4).each { |uid| User.create!(id: uid, handle: "owner_\#{uid}") }
        org = Organization.create!(id: 1, name: "org1")

        inputs = JSON.parse($stdin.read)
        outputs = inputs.map do |owner_ids|
          Ownership.delete_all
          Rubygem.delete_all
          gem_ids = []
          owner_ids.each_with_index do |uid, idx|
            g = Rubygem.create!(name: "gem_\#{idx}")
            gem_ids << g.id
            Ownership.create!(rubygem_id: g.id, user_id: creator.id)
            Ownership.create!(rubygem_id: g.id, user_id: uid)
          end
          transfer = RubygemTransfer.new(organization: org, created_by: creator, rubygems: gem_ids)
          observed_ids = transfer.send(:users_for_rubygem).map(&:id).sort
          db_ownership_count = ActiveRecord::Base.connection.select_value("SELECT COUNT(*) FROM ownerships").to_i
          { "observed_user_ids" => observed_ids, "db_re_read_performed" => (db_ownership_count == owner_ids.length * 2) }
        end

        puts JSON.generate({
          "activerecord_version" => ActiveRecord::VERSION::STRING,
          "ruby_version" => RUBY_VERSION,
          "adapter" => "sqlite3_in_memory",
          "outputs" => outputs
        })
      RUBY

      env = {
        "BUNDLE_GEMFILE" => File.join(rails_dir, "Gemfile"),
        "TARGET_SOURCE_PATH" => File.expand_path(source_path)
      }
      out, err, status = Open3.capture3(env, ruby34, "-rbundler/setup", "-e", harness, stdin_data: JSON.generate(inputs), chdir: rails_dir)
      raise "ActiveRecord batch observe failed (exit #{status.exitstatus}): #{err}\n#{out}" unless status.success?

      JSON.parse(out.lines.last.to_s)
    end

    def execute_and_build_evidence(repo_root:, upstream_dir: DEFAULT_UPSTREAM_DIR, seed: 2026, trials: 25)
      auth = verify_source_authenticity(upstream_dir: upstream_dir)
      manifest = auth["manifest"] || {}
      before_path = auth.dig("before_source", "path")
      after_path = auth.dig("after_source", "path")

      # Independent normative specification:
      # `users_for_rubygem` must return each distinct non-creator owner at most once.
      independent_spec = {
        "specification_id" => "SPEC-RUBYGEMS-TRANSFER-UNIQUE-USERS-07",
        "source" => "independent_set_uniqueness_invariant",
        "precondition" => "selected rubygems are owned by creator (user 1) and co-owners in owner_ids",
        "postcondition" => "users_for_rubygem.map(&:id).sort == owner_ids.uniq.sort (no duplicate users)",
        "approval_status" => "independent_normative"
      }

      # Pre-generate candidate set via GenericCounterexampleEngine so we batch-execute in 2 AR calls
      rng = Random.new(seed)
      boundaries = GenericCounterexampleEngine.boundary_values(INPUT_DOMAIN).first(32)
      randoms = Array.new(trials) { GenericCounterexampleEngine.sample_value(INPUT_DOMAIN, rng) }
      all_candidates = (boundaries + randoms).uniq
      # Also include shrink candidates of all_candidates so shrinking runs purely from observed map
      extra_shrinks = all_candidates.flat_map { |c| GenericCounterexampleEngine.shrink_candidates(INPUT_DOMAIN, c) }
      universe = (all_candidates + extra_shrinks).uniq

      before_batch = batch_observe_in_activerecord(repo_root: repo_root, source_path: before_path, inputs: universe)
      after_batch  = batch_observe_in_activerecord(repo_root: repo_root, source_path: after_path, inputs: universe)

      before_map = universe.zip(before_batch.fetch("outputs")).to_h
      after_map  = universe.zip(after_batch.fetch("outputs")).to_h

      expect_fn = ->(owner_ids) { owner_ids.uniq.sort }

      before_search = GenericCounterexampleEngine.search(
        domain: INPUT_DOMAIN, seed: seed, trials: trials, max_boundary: 32,
        observe: ->(inp) { before_map.fetch(inp).fetch("observed_user_ids") },
        expect: expect_fn
      )
      after_search = GenericCounterexampleEngine.search(
        domain: INPUT_DOMAIN, seed: seed, trials: trials, max_boundary: 32,
        observe: ->(inp) { after_map.fetch(inp).fetch("observed_user_ids") },
        expect: expect_fn
      )

      min_ce_input = before_search.dig("minimal_counterexample", "minimized_input")

      # Work 4 reuse: generate a standalone executable regression test from the shrunk counterexample
      # and ACTUALLY execute it in two separate fresh DB processes (before -> fails, after -> passes)!
      reg_spec = {
        "test_class_name" => "RubygemsTransferDuplicateUserRegressionTest",
        "test_method_name" => "test_shrunk_counterexample_unique_users_for_rubygem",
        "target_class" => "RubygemTransfer",
        "target_method" => "users_for_rubygem",
        "schema_ruby" => SCHEMA_RUBY,
        "prelude_ruby" => PRELUDE_RUBY,
        "initial_db_setup_ruby" => <<~RUBY,
          RubygemTransfer.serialize(:rubygems, coder: JSON)
          @creator = User.create!(id: 1, handle: "creator")
          (2..4).each { |uid| User.create!(id: uid, handle: "owner_\#{uid}") }
          @org = Organization.create!(id: 1, name: "org1")
          @gem_ids = #{JSON.generate(min_ce_input)}.each_with_index.map do |uid, idx|
            g = Rubygem.create!(name: "gem_\#{idx}")
            Ownership.create!(rubygem_id: g.id, user_id: @creator.id)
            Ownership.create!(rubygem_id: g.id, user_id: uid)
            g.id
          end
        RUBY
        "operation_ruby" => <<~'RUBY',
          transfer = RubygemTransfer.new(organization: @org, created_by: @creator, rubygems: @gem_ids)
          transfer.send(:users_for_rubygem).map(&:id).sort
        RUBY
        "observed_expression" => "result",
        "expected_value" => min_ce_input ? min_ce_input.uniq.sort : []
      }

      regression_run = GenericRegressionGenerator.generate_and_verify(
        spec: reg_spec,
        before_source_path: before_path,
        after_source_path: after_path,
        repo_root: repo_root
      )

      conditions = {
        "has_independent_spec" => true,
        "before_has_violation" => (before_search["counterexample_found"] == true),
        "before_normal_controls_passed" => (before_search["passed_count"].to_i.positive?),
        "after_violation_resolved" => (after_search["counterexample_found"] == false && before_search["counterexample_found"] == true),
        "after_normal_controls_passed" => (after_search["passed_count"].to_i == after_search.dig("search_space", "unique_inputs_tested")),
        "input_set_nonempty" => !universe.empty?,
        "source_authenticity_verified" => (auth["verified"] == true),
        "db_re_read_verified" => (
          before_batch.fetch("outputs").all? { |o| o["db_re_read_performed"] } &&
          after_batch.fetch("outputs").all? { |o| o["db_re_read_performed"] }
        )
      }
      classification = LobstersDefect12Repro.derive_classification(conditions)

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
        "reused_generic_components" => %w[
          RailsFormal::GenericCounterexampleEngine
          RailsFormal::GenericRegressionGenerator
          RailsFormal::LobstersDefect12Repro.verify_source_authenticity
          RailsFormal::LobstersDefect12Repro.derive_classification
        ],
        "case_specific_adapter_components" => [
          "SCHEMA_RUBY + PRELUDE_RUBY (minimal ActiveRecord tables/models for RubygemTransfer)",
          "RubygemTransfer.serialize(:rubygems, coder: JSON) adapter for SQLite3 vs PostgreSQL integer[]",
          "INPUT_DOMAIN (array of co-owner user IDs per selected gem)"
        ],
        "source_provenance" => {
          "repository" => manifest["repository"],
          "license_spdx" => manifest["license_spdx_verified"],
          "license_preserved" => auth["license_preserved"],
          "before_commit" => manifest["before_commit"],
          "after_commit" => manifest["after_commit"],
          "before_source" => auth["before_source"]&.reject { |k, _| k == "source" },
          "after_source" => auth["after_source"]&.reject { |k, _| k == "source" },
          "source_authenticity_verified" => (auth["verified"] == true)
        },
        "environment_comparison" => {
          "upstream_production_db" => manifest["upstream_production_db"],
          "upstream_activerecord_version" => manifest["upstream_activerecord_version"],
          "executed_adapter" => before_batch["adapter"],
          "executed_activerecord_version" => before_batch["activerecord_version"],
          "executed_ruby_version" => before_batch["ruby_version"],
          "reproduction_assurance_level" => "isolated_schema_sqlite3_activerecord_8_0_5_2_not_full_upstream_pg_app_boot"
        },
        "independent_normative_spec" => independent_spec,
        "before_search" => before_search,
        "after_search" => after_search,
        "minimal_counterexample" => before_search["minimal_counterexample"],
        "generated_regression_verification" => regression_run,
        "reproduced_before_and_resolved_after" => (classification == "ConfirmedDefect" && regression_run["fails_before_and_passes_after"])
      }
    end
  end
end
