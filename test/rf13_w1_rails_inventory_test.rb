# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/evidence"
require_relative "../lib/rails_formal/evidence_audit"
require_relative "../lib/rails_formal/validation"

class Rf13W1RailsInventoryTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def write_file(root, relative, content)
    path = File.join(root, relative)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, content)
  end

  def fixture_files
    {
      "config/routes.rb" => <<~RUBY,
        Rails.application.routes.draw do
          get "/widgets", to: "widgets#index"
          root "home#index"
        end
      RUBY
      "app/jobs/sync_job.rb" => <<~RUBY,
        class SyncJob < ApplicationJob
          queue_as :default

          def perform(record)
            record.sync!
          end
        end
      RUBY
      "app/models/widget.rb" => <<~RUBY,
        class Widget < ApplicationRecord
          has_many :widget_events
          belongs_to :owner
          before_save :normalize
          validates :name, presence: true

          def normalize
            self.name = name.strip
          end
        end
      RUBY
      "app/controllers/widgets_controller.rb" => <<~RUBY,
        class WidgetsController < ApplicationController
          before_action :load_widget
          after_action :log_access
          rescue_from StandardError, with: :handle_error

          def index
            render json: widgets
          end
        end
      RUBY
      "app/helpers/widgets_helper.rb" => <<~RUBY,
        module WidgetsHelper
          def widget_label(widget)
            widget.name
          end
        end
      RUBY
      "db/migrate/20261215000001_create_widgets.rb" => <<~RUBY,
        class CreateWidgets < ActiveRecord::Migration[8.0]
          def change
            create_table :widgets do |t|
              t.string :name, null: false
              t.references :owner, null: false, foreign_key: true
              t.timestamps
            end
            add_index :widgets, [:name], unique: true
          end
        end
      RUBY
      "db/schema.rb" => <<~RUBY,
        ActiveRecord::Schema[8.0].define(version: 2026_12_15_000001) do
          create_table "widgets", force: :cascade do |t|
            t.string "name", null: false
            t.integer "owner_id", null: false
            t.datetime "created_at", null: false
            t.index ["name"], name: "index_widgets_on_name", unique: true
          end
        end
      RUBY
      "sig/widget.rbs" => <<~RBS,
        module WidgetSig
          type status = Integer
          def self.ok?: () -> bool
          attr_reader name: String
        end
      RBS
      "app/effects/widget_events.rbs" => <<~RBS,
        module WidgetEvents
          def self.emit: (String event) -> void
        end
      RBS
      "spec/widget_spec.rb" => <<~RUBY,
        RSpec.describe "Widget" do
          it "works" do
            expect(1).to eq(1)
          end
        end
      RUBY
      "test/widget_test.rb" => <<~RUBY,
        class WidgetTest < Minitest::Test
          def test_ok
            assert_equal 1, 1
          end
        end
      RUBY
      "spec/rails_helper.rb" => <<~RUBY,
        require "rspec"
        RSpec.configure do |config|
          config.expect_with(:rspec)
        end
      RUBY
      "test/test_helper.rb" => "require \"minitest/autorun\"\n",
      "Gemfile.lock" => <<~LOCK
        GEM
          remote: https://rubygems.org/
          specs:
            rails (8.0.5.2)
              actionpack (= 8.0.5.2)
            actionpack (8.0.5.2)
              rack (>= 2.2.4)
            rack (3.2.9)

        PLATFORMS
          x86_64-linux

        DEPENDENCIES
          rails (~> 8.0.5)

        RUBY VERSION
           ruby 3.4.13p195

        BUNDLED WITH
           2.4.19
      LOCK
    }
  end

  def fixture_paths
    fixture_files.keys
  end

  def test_inventories_route_job_callback_association_migration_schema_rbs_spec_helper_and_lockfile
    Dir.mktmpdir("rf13-w1-") do |root|
      fixture_files.each { |relative, content| write_file(root, relative, content) }

      document = RailsFormal::EvidenceExtractor.new(root: root).extract(fixture_paths)
      assert_same document, RailsFormal::Validation.evidence!(document)
      audit = RailsFormal::EvidenceAudit.audit_evidence(document, root: root)
      assert_equal "valid", audit.fetch("status"), audit.fetch("issues").join("\n")

      coverage = document.fetch("coverage").to_h { |row| [row.fetch("source"), row] }
      fixture_paths.each do |relative|
        row = coverage.fetch(relative)
        refute_equal "not_scanned", row.fetch("disposition"), relative
        refute_equal "no_extractor", row["reason"], relative
      end

      source_classes = document.fetch("sources").to_h { |source| [source.fetch("path"), source.fetch("source_class")] }
      assert_equal "configuration", source_classes.fetch("config/routes.rb")
      assert_equal "implementation", source_classes.fetch("app/jobs/sync_job.rb")
      assert_equal "implementation", source_classes.fetch("app/models/widget.rb")
      assert_equal "implementation", source_classes.fetch("app/controllers/widgets_controller.rb")
      assert_equal "implementation", source_classes.fetch("app/helpers/widgets_helper.rb")
      assert_equal "database", source_classes.fetch("db/migrate/20261215000001_create_widgets.rb")
      assert_equal "database", source_classes.fetch("db/schema.rb")
      assert_equal "rbs", source_classes.fetch("sig/widget.rbs")
      assert_equal "rbs", source_classes.fetch("app/effects/widget_events.rbs")
      assert_equal "rspec", source_classes.fetch("spec/widget_spec.rb")
      assert_equal "minitest", source_classes.fetch("test/widget_test.rb")
      assert_equal "configuration", source_classes.fetch("spec/rails_helper.rb")
      assert_equal "configuration", source_classes.fetch("test/test_helper.rb")
      assert_equal "configuration", source_classes.fetch("Gemfile.lock")

      evidence = document.fetch("evidence")
      by_source = evidence.group_by { |item| item.dig("source", "path") }

      routes = by_source.fetch("config/routes.rb").select { |item| item.fetch("kind") == "route" }
      assert_equal 2, routes.length
      get_route = routes.find { |item| item.dig("data", "verb") == "GET" && item.dig("data", "path") == "/widgets" }
      refute_nil get_route
      assert_equal "widgets#index", get_route.dig("data", "target")
      assert_equal "widgets", get_route.dig("data", "controller")
      assert_equal "index", get_route.dig("data", "action")
      root_route = routes.find { |item| item.dig("data", "path") == "/" }
      refute_nil root_route
      assert_equal "home#index", root_route.dig("data", "target")

      jobs = by_source.fetch("app/jobs/sync_job.rb")
      assert_equal "SyncJob", jobs.find { |item| item.fetch("kind") == "job_class" }.dig("data", "name")
      assert_equal "ApplicationJob", jobs.find { |item| item.fetch("kind") == "job_class" }.dig("data", "superclass")
      assert_equal "queue_as", jobs.find { |item| item.fetch("kind") == "job_configuration" }.dig("data", "call")
      assert jobs.any? { |item| item.fetch("kind") == "method_source" && item.dig("data", "name") == "perform" }

      model_kinds = by_source.fetch("app/models/widget.rb")
      assert_equal "before_save", model_kinds.find { |item| item.fetch("kind") == "callback" }.dig("data", "callback")
      association_names = model_kinds.select { |item| item.fetch("kind") == "association" }
                                     .map { |item| item.fetch("statement")[/\A(?:belongs_to|has_one|has_many|has_and_belongs_to_many)\s+:([a-z_]+)/, 1] }
      assert_equal %w[widget_events owner].sort, association_names.sort
      assert model_kinds.any? { |item| item.fetch("kind") == "validation" }

      controller_callbacks = by_source.fetch("app/controllers/widgets_controller.rb")
        .select { |item| item.fetch("kind") == "callback" }
        .map { |item| item.dig("data", "callback") }
      assert_equal %w[after_action before_action rescue_from].sort, controller_callbacks.sort

      helper = by_source.fetch("app/helpers/widgets_helper.rb")
      assert_equal "WidgetsHelper", helper.find { |item| item.fetch("kind") == "helper_module" }.dig("data", "name")
      assert helper.any? { |item| item.fetch("kind") == "method_source" && item.dig("data", "name") == "widget_label" }
      spec_helper = by_source.fetch("spec/rails_helper.rb")
      assert spec_helper.any? { |item| item.fetch("kind") == "helper_configuration" && item.dig("data", "call") == "configure" }
      assert by_source.fetch("test/test_helper.rb").any? { |item| item.fetch("kind") == "helper_configuration" }

      migration = by_source.fetch("db/migrate/20261215000001_create_widgets.rb")
      assert_equal "CreateWidgets", migration.find { |item| item.fetch("kind") == "migration" }.dig("data", "name")
      assert_equal "20261215000001", migration.find { |item| item.fetch("kind") == "migration" }.dig("data", "version")
      assert_equal "widgets", migration.find { |item| item.fetch("kind") == "table" }.dig("data", "table")
      name_column = migration.find { |item| item.fetch("kind") == "column" && item.dig("data", "column") == "name" }
      assert_equal "string", name_column.dig("data", "type")
      assert_equal false, name_column.dig("data", "null")
      assert migration.any? { |item| item.fetch("kind") == "column" && item.dig("data", "column") == "owner_id" }
      assert_equal "owner", migration.find { |item| item.fetch("kind") == "foreign_key" }.dig("data", "references")
      assert_equal ["name"], migration.find { |item| item.fetch("kind") == "index" }.dig("data", "columns")
      add_index = migration.find { |item| item.dig("data", "operation") == "add_index" }
      refute_nil add_index
      assert_equal true, add_index.dig("data", "unique")

      schema = by_source.fetch("db/schema.rb")
      assert_equal "widgets", schema.find { |item| item.fetch("kind") == "table" }.dig("data", "table")
      schema_column = schema.find { |item| item.fetch("kind") == "column" && item.dig("data", "column") == "name" }
      refute_nil schema_column
      assert_equal "string", schema_column.dig("data", "type")
      schema_index = schema.find { |item| item.fetch("kind") == "index" }
      assert_equal ["name"], schema_index.dig("data", "columns")
      assert_equal true, schema_index.dig("data", "unique")
      assert_equal "supported", coverage.fetch("db/schema.rb").fetch("status")

      rbs_kinds = by_source.fetch("sig/widget.rbs").map { |item| item.fetch("kind") }
      assert_includes rbs_kinds, "signature"
      assert_includes coverage.fetch("sig/widget.rbs").fetch("construct_inventory").keys, "rbs_declaration"
      assert by_source.fetch("app/effects/widget_events.rbs").any? { |item| item.fetch("kind") == "signature" }

      spec_assertions = by_source.fetch("spec/widget_spec.rb").select { |item| item.fetch("class") == "test_expectation" }
      assert_equal 1, spec_assertions.length
      assert_equal 1, coverage.fetch("spec/widget_spec.rb").fetch("assertion_count")
      minitest_assertions = by_source.fetch("test/widget_test.rb").select { |item| item.fetch("class") == "test_expectation" }
      assert_equal 1, minitest_assertions.length
      assert_equal 1, coverage.fetch("test/widget_test.rb").fetch("assertion_count")

      lockfile = by_source.fetch("Gemfile.lock")
      rails_dependency = lockfile.find { |item| item.fetch("kind") == "lockfile_dependency" && item.dig("data", "name") == "rails" }
      assert_equal "8.0.5.2", rails_dependency.dig("data", "version")
      actionpack_edge = lockfile.find do |item|
        item.fetch("kind") == "lockfile_dependency_edge" && item.dig("data", "name") == "actionpack"
      end
      assert_equal "= 8.0.5.2", actionpack_edge.dig("data", "constraint")
      assert_equal "x86_64-linux", lockfile.find { |item| item.fetch("kind") == "lockfile_platform" }.dig("data", "platform")
      top_level = lockfile.find { |item| item.fetch("kind") == "lockfile_top_level_dependency" }
      assert_equal "rails", top_level.dig("data", "name")
      assert_equal "~> 8.0.5", top_level.dig("data", "constraint")
      bundled = lockfile.find { |item| item.fetch("kind") == "lockfile_metadata" && item.dig("data", "key") == "bundled_with" }
      assert_equal "2.4.19", bundled.dig("data", "value")
      assert_equal "supported", coverage.fetch("Gemfile.lock").fetch("status")

      evidence.each do |item|
        source = item.fetch("source")
        path = File.join(root, source.fetch("path"))
        line_count = File.foreach(path).count
        assert_operator source.fetch("line"), :>=, 1
        assert_operator source.fetch("line"), :<=, line_count
        assert_equal Digest::SHA256.file(path).hexdigest, source.fetch("sha256")
        assert_match(/\A[0-9a-f]{24}\z/, item.fetch("id"))
      end
    end
  end

  def test_unsupported_and_dynamic_constructs_fail_closed_for_new_inventories
    Dir.mktmpdir("rf13-w1-negative-") do |root|
      files = {
        "config/routes.rb" => <<~RUBY,
          Rails.application.routes.draw do
            resources :widgets
            get dynamic_path, to: dynamic_target
          end
        RUBY
        "app/jobs/bad_job.rb" => <<~RUBY,
          class BadJob < ApplicationJob
            unknown_macro :thing
          end
        RUBY
        "app/helpers/broken_helper.rb" => "module BrokenHelper\n  def broken(\nend\n",
        "db/migrate/20261215000002_execute_sql.rb" => <<~RUBY,
          class ExecuteSql < ActiveRecord::Migration[8.0]
            def up
              execute "DROP TABLE widgets"
            end
          end
        RUBY
        "db/schema.rb" => <<~RUBY,
          ActiveRecord::Schema[8.0].define(version: 2026_12_15_000002) do
            create_table "widgets" do |t|
              t.string "name"
              t.virtual "computed"
            end
          end
        RUBY
        "Gemfile.lock" => <<~LOCK
          GEM
            specs:
              rack (3.2.9)
            mystery line

          PLATFORMS
            x86_64-linux
        LOCK
      }
      files.each { |relative, content| write_file(root, relative, content) }

      document = RailsFormal::EvidenceExtractor.new(root: root).extract(files.keys)
      assert_same document, RailsFormal::Validation.evidence!(document)
      coverage = document.fetch("coverage").to_h { |row| [row.fetch("source"), row] }

      routes = coverage.fetch("config/routes.rb")
      assert_equal "partial", routes.fetch("status")
      assert_equal "unsupported", routes.fetch("disposition")
      constructs = routes.fetch("unsupported_constructs")
      assert constructs.any? { |item| item.fetch("construct") == "route_group:resources" && item.fetch("disposition") == "unsupported" }
      assert constructs.any? { |item| item.fetch("construct") == "dynamic_route_path" && item.fetch("disposition") == "unsupported" }

      job = coverage.fetch("app/jobs/bad_job.rb")
      assert_equal "unsupported", job.fetch("disposition")
      assert job.fetch("unsupported_constructs").any? { |item| item.fetch("construct") == "call:unknown_macro" }

      broken = coverage.fetch("app/helpers/broken_helper.rb")
      assert_equal "failed_closed", broken.fetch("status")
      assert_equal "unsupported", broken.fetch("disposition")
      assert_match(/Prism syntax errors/, broken.fetch("reason"))
      assert_equal 0, broken.fetch("evidence_count")

      migration = coverage.fetch("db/migrate/20261215000002_execute_sql.rb")
      assert_equal "unsupported", migration.fetch("disposition")
      assert migration.fetch("unsupported_constructs").any? do |item|
        item.fetch("construct") == "migration_operation:execute" && item.fetch("disposition") == "unsupported"
      end

      schema = coverage.fetch("db/schema.rb")
      assert_equal "unsupported", schema.fetch("disposition")
      assert schema.fetch("unsupported_constructs").any? { |item| item.fetch("reason") == "unsupported schema DSL call" }

      lockfile = coverage.fetch("Gemfile.lock")
      assert_equal "unsupported", lockfile.fetch("disposition")
      assert lockfile.fetch("unsupported_constructs").any? { |item| item.fetch("construct") == "unsupported_lockfile_line" }

      files.keys.each do |relative|
        row = coverage.fetch(relative)
        refute_equal "not_scanned", row.fetch("disposition"), relative
        refute_equal "extracted", row.fetch("disposition"), relative
      end
    end
  end

  def test_evaluate_repository_selects_existing_targets_and_new_inventory_kinds_without_dropping_files
    Dir.mktmpdir("rf13-w1-eval-") do |root|
      files = {
        "Gemfile" => "source 'https://rubygems.org'\n",
        "Gemfile.lock" => "GEM\n  specs:\n    rails (8.0.5.2)\n\nPLATFORMS\n  x86_64-linux\n\nDEPENDENCIES\n  rails (~> 8.0.5)\n",
        "config/application.rb" => "module Demo\n  class Application < Rails::Application\n  end\nend\n",
        "config/routes.rb" => "Rails.application.routes.draw do\n  get \"/health\", to: \"health#show\"\nend\n",
        "db/structure.sql" => "CREATE TABLE widgets (id INTEGER PRIMARY KEY, name TEXT);\n",
        "db/schema.rb" => "ActiveRecord::Schema[8.0].define(version: 1) do\n  create_table \"widgets\" do |t|\n    t.string \"name\"\n  end\nend\n",
        "db/migrate/20261215000001_create_widgets.rb" => fixture_files.fetch("db/migrate/20261215000001_create_widgets.rb"),
        "app/models/widget.rb" => fixture_files.fetch("app/models/widget.rb"),
        "app/policies/widget_policy.rb" => "class WidgetPolicy\n  def allowed?\n    true\n  end\nend\n",
        "app/controllers/widgets_controller.rb" => fixture_files.fetch("app/controllers/widgets_controller.rb"),
        "app/services/widget_service.rb" => "class WidgetService\n  def call\n    true\n  end\nend\n",
        "app/jobs/sync_job.rb" => fixture_files.fetch("app/jobs/sync_job.rb"),
        "app/helpers/widgets_helper.rb" => fixture_files.fetch("app/helpers/widgets_helper.rb"),
        "spec/widget_spec.rb" => fixture_files.fetch("spec/widget_spec.rb"),
        "spec/rails_helper.rb" => fixture_files.fetch("spec/rails_helper.rb"),
        "spec/support/example_support.rb" => "module ExampleSupport\n  def helper_value\n    1\n  end\nend\n",
        "test/widget_test.rb" => fixture_files.fetch("test/widget_test.rb"),
        "test/test_helper.rb" => fixture_files.fetch("test/test_helper.rb"),
        "sig/widget.rbs" => fixture_files.fetch("sig/widget.rbs"),
        "app/effects/widget_events.rbs" => fixture_files.fetch("app/effects/widget_events.rbs")
      }
      files.each { |relative, content| write_file(root, relative, content) }

      summary_path = File.join(root, "summary.json")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/evaluate_rails_repository.rb"),
        "--root", root, "--summary", summary_path, "--repository", "rf13-neutral"
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      summary = JSON.parse(File.read(summary_path))

      expected_paths = files.keys.sort
      assert_equal expected_paths.length, summary.dig("scope", "selected_source_count")
      assert_equal Digest::SHA256.hexdigest(expected_paths.join("\n")),
                   summary.dig("scope", "source_paths_sha256")
      source_classes = summary.dig("scope", "source_classes")
      assert_equal 1, source_classes.fetch("models")
      assert_equal 1, source_classes.fetch("controllers")
      assert_equal 2, source_classes.fetch("services_and_policies")
      assert_equal 1, source_classes.fetch("rspec")
      assert_equal 1, source_classes.fetch("minitest")
      assert_equal 1, source_classes.fetch("routes")
      assert_equal 1, source_classes.fetch("jobs")
      assert_equal 4, source_classes.fetch("helpers")
      assert_equal 1, source_classes.fetch("migrations")
      assert_equal 2, source_classes.fetch("rbs")
      assert_equal 1, source_classes.fetch("lockfiles")
      assert_operator source_classes.fetch("schema_and_config"), :>=, 4

      kinds = summary.dig("results", "evidence_by_kind")
      %w[route job_class job_configuration callback association migration table column index signature lockfile_dependency helper_module method_source].each do |kind|
        assert_operator kinds.fetch(kind, 0), :>, 0, "expected inventory kind #{kind}"
      end
    end
  end

  def test_rails_formal_extract_default_globs_keep_existing_files_and_include_new_inventory_kinds
    Dir.mktmpdir("rf13-w1-cli-") do |directory|
      output = File.join(directory, "evidence.json")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/rails_formal.rb"), "extract",
        "--root", ROOT, "--output", output,
        chdir: ROOT
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      document = JSON.parse(File.read(output))
      assert_same document, RailsFormal::Validation.evidence!(document)
      sources = document.fetch("coverage").map { |row| row.fetch("source") }
      %w[
        rails_example/spec/leave_approval_spec.rb
        rails_example/config/application.rb
        rails_example/config/routes.rb
        rails_example/app/models/leave_request_record.rb
        rails_example/app/controllers/rails_leave_requests_controller.rb
        rails_example/app/effects/leave_sql_effects.rbs
        rails_example/test/replay_rails_scenario.rb
        rails_example/Gemfile.lock
      ].each do |path|
        assert_includes sources, path
      end
      kinds = document.fetch("evidence").group_by { |item| item.fetch("kind") }.transform_values(&:length)
      %w[route callback association signature lockfile_dependency rspec_expect_status minitest_assert_equal].each do |kind|
        assert_operator kinds.fetch(kind, 0), :>, 0, "expected default extraction kind #{kind}"
      end
    end
  end
end
