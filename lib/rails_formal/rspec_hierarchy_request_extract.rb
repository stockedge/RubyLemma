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
  # W232: Track C - RSpec Hierarchy (shared_examples / subject / before(:each) /
  # after(:each)) and Rails Request/Controller Spec Extraction.
  #
  # Executes REAL Prism 2.1.0 AST extraction, REAL RSpec 3.13 execution, and
  # REAL Rails 8.0.5.2 ActiveRecord + ActionController/ActionDispatch backed by
  # a disposable SQLite3 WAL database (cleaned up in ensure) across 5 live
  # scenarios, each paired with a Lean 4 certificate verified through
  # RailsFormal::GenAudit.verify (`import Rails.RspecHierarchyRequestExtract`):
  #
  #   1. rspec_shared_examples_subject_before_hooks  -> status: "checked", cert: "proved"
  #   2. rails_request_spec_status_json_db_change    -> status: "checked", cert: "proved"
  #   3. rspec_before_hook_mutation_counterexample   -> status: "refuted", cert: "proved"
  #   4. rails_request_auth_bypass_counterexample    -> status: "refuted", cert: "proved"
  #   5. rspec_dynamic_shared_examples_fail_closed   -> status: "unknown", cert: "proved"
  #
  # Report JSON contains zero PII and zero user-home paths, and enforces honest
  # fail-closed boundaries (user_paths_redacted: true, normative_approved: false,
  # human_understanding_evaluation: "not_run",
  # whole_program_unconditional_decision: "unknown").
  module RspecHierarchyRequestExtract
    KIND = "rails_formal_rspec_hierarchy_request_extract"
    WORK_ID = "W232"
    CERT_FILENAME = "rspec_hierarchy_request_extract.lean"
    TRACE_FORMATTER_NAME = "W232RspecTraceFormatter"
    RSPEC_TIMEOUT_SECONDS = 90

    SCENARIOS = %w[
      rspec_shared_examples_subject_before_hooks
      rails_request_spec_status_json_db_change
      rspec_before_hook_mutation_counterexample
      rails_request_auth_bypass_counterexample
      rspec_dynamic_shared_examples_fail_closed
    ].freeze

    LEAN_MODULE = "Rails.RspecHierarchyRequestExtract"

    LEAN_THEOREMS = %w[
      RspecHierarchyRequestExtract.before_hooks_outer_to_inner_and_after_inner_to_outer
      RspecHierarchyRequestExtract.shared_examples_static_expansion_preserves_expectations
      RspecHierarchyRequestExtract.subject_and_let_override_innermost_wins
      RspecHierarchyRequestExtract.request_spec_status_and_db_count_change_sound
      RspecHierarchyRequestExtract.hook_order_mutation_and_auth_bypass_counterexample
      RspecHierarchyRequestExtract.dynamic_shared_examples_or_runtime_loop_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "rspec_shared_examples_subject_before_hooks" => "concreteRspecHierarchySharedExamplesHooks",
      "rails_request_spec_status_json_db_change" => "concreteRailsRequestSpecStatusJsonDbChange",
      "rspec_before_hook_mutation_counterexample" => "concreteRspecBeforeHookMutationCounterexample",
      "rails_request_auth_bypass_counterexample" => "concreteRailsRequestAuthBypassCounterexample",
      "rspec_dynamic_shared_examples_fail_closed" => "concreteRspecDynamicSharedExamplesFailClosed"
    }.freeze

    ALWAYS_UNKNOWN = {
      "dynamic_shared_examples_metaprogramming" => "unknown",
      "runtime_generated_it_loops" => "unknown",
      "arbitrary_external_rack_middleware" => "unknown",
      "open_world_rails_callbacks_and_monkey_patching" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    HONEST_BOUNDARIES = ALWAYS_UNKNOWN.merge(
      "user_paths_redacted" => true,
      "normative_approved" => false,
      "human_understanding_evaluation" => "not_run"
    ).freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    DYNAMIC_METAPROGRAMMING_CALLS = %i[
      eval instance_eval class_eval module_eval send __send__ public_send
      define_method define_singleton_method method_missing const_set
    ].freeze

    ITERATOR_CALLS = %i[each each_with_index times upto downto map collect].freeze

    # ------------------------------------------------------------------
    # Live RSpec / Rails scenario sources
    # ------------------------------------------------------------------

    SCENARIO_1_RSPEC_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true
      require "json"

      HOOK_TRACE_OUT = ENV["W232_HOOK_TRACE_OUT"]
      HOOK_LOG = []

      def record_hook(tag)
        HOOK_LOG << tag
      end

      RSpec.configure do |config|
        config.after(:suite) do
          if HOOK_TRACE_OUT && !HOOK_TRACE_OUT.empty?
            File.write(HOOK_TRACE_OUT, JSON.generate("hook_trace" => HOOK_LOG), encoding: "UTF-8")
          end
        end
      end

      RSpec.shared_examples "pricing_tier" do |expected_total|
        it "matches expected pricing total" do
          expect(subject).to eq(expected_total)
        end

        it "retains positive tier multiplier" do
          expect(multiplier).to eq(2)
        end
      end

      RSpec.describe "Billing hierarchy" do
        let(:base_rate) { 100 }
        let(:multiplier) { 2 }
        subject { 100 }

        before(:each) do
          @trace_amount = 100
          record_hook("outer_before_1")
        end

        before(:each) do
          @trace_amount += 50
          record_hook("outer_before_2")
        end

        after(:each) do
          record_hook("outer_after_1")
        end

        after(:each) do
          record_hook("outer_after_2")
        end

        context "premium tier" do
          let(:base_rate) { 150 }
          subject { 150 }

          before(:each) do
            @trace_amount *= 2
            record_hook("inner_before_1")
          end

          after(:each) do
            record_hook("inner_after_1")
          end

          it "overrides outer let and subject while keeping inherited let" do
            record_hook("example_override")
            expect(base_rate).to eq(150)
            expect(subject).to eq(150)
            expect(multiplier).to eq(2)
            expect(@trace_amount).to eq(300)
          end

          it_behaves_like "pricing_tier", 150
        end

        context "standard tier" do
          it "inherits outer let and subject without inner override" do
            expect(base_rate).to eq(100)
            expect(subject).to eq(100)
            expect(@trace_amount).to eq(150)
          end
        end
      end
    RUBY

    SCENARIO_2_RAILS_REQUEST_SPEC_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true
      require "json"
      require "active_record"
      require "action_controller"
      require "action_dispatch"
      require "action_pack"
      require "rack/test"
      require "sqlite3"

      DB_PATH = ENV.fetch("W232_SQLITE_DB_PATH")
      OBS_PATH = ENV.fetch("W232_RAILS_OBS_OUT")

      ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: DB_PATH)
      JOURNAL_MODE = ActiveRecord::Base.connection.select_value("PRAGMA journal_mode=WAL;").to_s.downcase

      ActiveRecord::Schema.define do
        self.verbose = false
        create_table :orders, force: true do |t|
          t.string :item_name, null: false
          t.integer :amount_cents, null: false
          t.string :actor_role, null: false
        end
      end

      class Order < ActiveRecord::Base
        validates :item_name, presence: true
        validates :amount_cents, numericality: { only_integer: true, greater_than: 0 }
      end

      class OrdersController < ActionController::API
        def create
          role = request.headers["X-Role"].to_s
          if role == "guest" || role.empty?
            render json: { status: "forbidden", error: "unauthorized" }, status: :forbidden
            return
          end

          order = Order.new(
            item_name: params[:item_name].to_s,
            amount_cents: params[:amount_cents].to_i,
            actor_role: role
          )
          if order.save
            render json: { status: "created", id: order.id, amount_cents: order.amount_cents }, status: :created
          else
            render json: { status: "unprocessable_entity", errors: order.errors.full_messages }, status: :unprocessable_entity
          end
        end
      end

      APP_ROUTES = ActionDispatch::Routing::RouteSet.new
      APP_ROUTES.draw do
        post "/orders" => "orders#create"
      end

      RSpec::Matchers.define :have_http_status do |expected_code|
        match do |response|
          response.status == expected_code
        end
        failure_message do |response|
          "expected HTTP status #{expected_code}, got #{response.status}"
        end
      end

      REQUEST_OBSERVATIONS = []

      RSpec.configure do |config|
        config.after(:suite) do
          File.write(
            OBS_PATH,
            JSON.generate(
              "active_record_version" => ActiveRecord.version.to_s,
              "action_pack_version" => ActionPack.version.to_s,
              "sqlite3_version" => SQLite3::VERSION.to_s,
              "journal_mode" => JOURNAL_MODE,
              "observations" => REQUEST_OBSERVATIONS
            ),
            encoding: "UTF-8"
          )
          ActiveRecord::Base.connection_pool.disconnect!
        end
      end

      RSpec.describe "OrdersController POST /orders" do
        include Rack::Test::Methods

        def app
          APP_ROUTES
        end

        before(:each) do
          Order.delete_all
        end

        context "authorized member with valid order" do
          it "returns 201 created and increments Order count by 1" do
            before_count = Order.count
            expect {
              post "/orders", { item_name: "widget", amount_cents: 2500 }, { "HTTP_X_ROLE" => "member" }
            }.to change(Order, :count).by(1)
            after_count = Order.count
            body = JSON.parse(last_response.body)
            REQUEST_OBSERVATIONS << {
              "case" => "authorized_valid",
              "http_status" => last_response.status,
              "json_status" => body["status"],
              "json_amount" => body["amount_cents"],
              "db_delta" => after_count - before_count
            }
            expect(last_response).to have_http_status(201)
            expect(body["status"]).to eq("created")
            expect(body["amount_cents"]).to eq(2500)
          end
        end

        context "guest user" do
          it "returns 403 forbidden and keeps Order count unchanged" do
            before_count = Order.count
            expect {
              post "/orders", { item_name: "widget", amount_cents: 2500 }, { "HTTP_X_ROLE" => "guest" }
            }.to change(Order, :count).by(0)
            after_count = Order.count
            body = JSON.parse(last_response.body)
            REQUEST_OBSERVATIONS << {
              "case" => "guest_forbidden",
              "http_status" => last_response.status,
              "json_status" => body["status"],
              "json_amount" => body["amount_cents"],
              "db_delta" => after_count - before_count
            }
            expect(last_response).to have_http_status(403)
            expect(body["status"]).to eq("forbidden")
          end
        end

        context "authorized member with invalid amount" do
          it "returns 422 unprocessable_entity and keeps Order count unchanged" do
            before_count = Order.count
            expect {
              post "/orders", { item_name: "widget", amount_cents: 0 }, { "HTTP_X_ROLE" => "member" }
            }.to change(Order, :count).by(0)
            after_count = Order.count
            body = JSON.parse(last_response.body)
            REQUEST_OBSERVATIONS << {
              "case" => "invalid_amount",
              "http_status" => last_response.status,
              "json_status" => body["status"],
              "json_amount" => body["amount_cents"],
              "db_delta" => after_count - before_count
            }
            expect(last_response).to have_http_status(422)
            expect(body["status"]).to eq("unprocessable_entity")
          end
        end
      end
    RUBY

    SCENARIO_3_HOOK_MUTATION_BUG_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true
      require "json"

      HOOK_TRACE_OUT = ENV["W232_HOOK_TRACE_OUT"]
      HOOK_EVENTS = []

      RSpec.configure do |config|
        config.after(:suite) do
          if HOOK_TRACE_OUT && !HOOK_TRACE_OUT.empty?
            File.write(HOOK_TRACE_OUT, JSON.generate("events" => HOOK_EVENTS), encoding: "UTF-8")
          end
        end
      end

      RSpec.describe "Before hook mutation ordering" do
        context "correct outer-to-inner bonus before doubling" do
          before(:each) do
            @amount = 100
            @trace = ["set_base_100"]
          end

          before(:each) do
            @amount += 50
            @trace << "add_bonus_50"
          end

          context "doubling applied in inner scope" do
            before(:each) do
              @amount *= 2
              @trace << "apply_double_x2"
            end

            it "computes 300 in correct hook order" do
              HOOK_EVENTS << { "case" => "correct", "amount" => @amount, "trace" => @trace.dup }
              expect(@amount).to eq(300)
            end
          end
        end

        context "buggy hook ordering doubles before bonus" do
          before(:each) do
            @amount = 100
            @trace = ["set_base_100"]
          end

          before(:each) do
            @amount *= 2
            @trace << "apply_double_x2"
          end

          context "bonus applied too late in inner scope" do
            before(:each) do
              @amount += 50
              @trace << "add_bonus_50"
            end

            it "fails expectation 300 because buggy hook order yields 250" do
              HOOK_EVENTS << { "case" => "buggy", "amount" => @amount, "trace" => @trace.dup }
              expect(@amount).to eq(300)
            end
          end
        end
      end
    RUBY

    SCENARIO_4_AUTH_BYPASS_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true
      require "json"
      require "active_record"
      require "action_controller"
      require "action_dispatch"
      require "action_pack"
      require "rack/test"
      require "sqlite3"

      DB_PATH = ENV.fetch("W232_SQLITE_DB_PATH")
      OBS_PATH = ENV.fetch("W232_RAILS_OBS_OUT")

      ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: DB_PATH)
      JOURNAL_MODE = ActiveRecord::Base.connection.select_value("PRAGMA journal_mode=WAL;").to_s.downcase

      ActiveRecord::Schema.define do
        self.verbose = false
        create_table :orders, force: true do |t|
          t.string :item_name, null: false
          t.integer :amount_cents, null: false
          t.string :actor_role, null: false
        end
      end

      class Order < ActiveRecord::Base
        validates :item_name, presence: true
        validates :amount_cents, numericality: { only_integer: true, greater_than: 0 }
      end

      # Buggy controller: missing authorization guard for guest role!
      class BuggyOrdersController < ActionController::API
        def create
          role = request.headers["X-Role"].to_s
          order = Order.create!(
            item_name: params[:item_name].to_s,
            amount_cents: params[:amount_cents].to_i,
            actor_role: role.empty? ? "guest" : role
          )
          render json: { status: "ok", id: order.id, amount_cents: order.amount_cents }, status: :ok
        end
      end

      APP_ROUTES = ActionDispatch::Routing::RouteSet.new
      APP_ROUTES.draw do
        post "/orders" => "buggy_orders#create"
      end

      RSpec::Matchers.define :have_http_status do |expected_code|
        match do |response|
          response.status == expected_code
        end
        failure_message do |response|
          "expected HTTP status #{expected_code}, got #{response.status}"
        end
      end

      BYPASS_OBSERVATIONS = []

      RSpec.configure do |config|
        config.after(:suite) do
          File.write(
            OBS_PATH,
            JSON.generate(
              "active_record_version" => ActiveRecord.version.to_s,
              "action_pack_version" => ActionPack.version.to_s,
              "sqlite3_version" => SQLite3::VERSION.to_s,
              "journal_mode" => JOURNAL_MODE,
              "observations" => BYPASS_OBSERVATIONS
            ),
            encoding: "UTF-8"
          )
          ActiveRecord::Base.connection_pool.disconnect!
        end
      end

      RSpec.describe "BuggyOrdersController auth bypass counterexample" do
        include Rack::Test::Methods

        def app
          APP_ROUTES
        end

        before(:each) do
          Order.delete_all
        end

        context "unauthorized guest POST /orders" do
          it "must reject guest with 403 and zero DB writes (fails on buggy controller)" do
            before_count = Order.count
            post "/orders", { item_name: "widget", amount_cents: 2500 }, { "HTTP_X_ROLE" => "guest" }
            after_count = Order.count
            body = JSON.parse(last_response.body)
            BYPASS_OBSERVATIONS << {
              "http_status" => last_response.status,
              "json_status" => body["status"],
              "db_count_before" => before_count,
              "db_count_after" => after_count,
              "db_delta" => after_count - before_count
            }
            expect(last_response).to have_http_status(403)
            expect(after_count - before_count).to eq(0)
          end
        end
      end
    RUBY

    SCENARIO_5_DYNAMIC_FAIL_CLOSED_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true

      RSpec.describe "Dynamic shared examples and runtime loops" do
        use ExternalAuditMiddleware

        let(:name_var) { "dynamic_tier" }
        include_examples(name_var)

        %w[alpha beta].each do |case_name|
          it "dynamically generates #{case_name}" do
            expect(case_name).to eq(case_name)
          end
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
      dir = output_dir ? File.expand_path(output_dir.to_s) : Dir.mktmpdir("w232_rspec_")
      FileUtils.mkdir_p(dir)

      document = parse_spec(spec)
      unless document.is_a?(Hash)
        res = sanitize_value(unknown_document("spec_must_be_a_json_object"))
        write_report_files(dir, res) unless created_tmp
        return res
      end

      scenario = fetch_any(document, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        res = sanitize_value(unknown_document("unsupported_scenario", scenario: scenario))
        write_report_files(dir, res) unless created_tmp
        return res
      end

      fixture =
        begin
          run_live_scenario(scenario, document, dir)
        rescue StandardError => error
          res = sanitize_value(
            unknown_document(
              "live_scenario_failed: #{error.class}: #{redact(error.message)}",
              scenario: scenario
            )
          )
          write_report_files(dir, res) unless created_tmp
          return res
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
      sanitized = sanitize_value(result)
      write_report_files(dir, sanitized) unless created_tmp
      sanitized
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

    # CLI entry point for tools/rspec_hierarchy_request_extract.rb.
    # Exits 0 on checked + proved, 1 on refuted/unknown/failed, 2 on bad args.
    def cli(argv)
      args = Array(argv)
      if args.length != 2
        warn "usage: ruby tools/rspec_hierarchy_request_extract.rb <scenario_json> <output_dir>"
        return 2
      end

      scenario_path, output_dir = args
      unless File.file?(scenario_path)
        warn "scenario_json not found"
        return 2
      end
      if File.exist?(output_dir) && !File.directory?(output_dir)
        warn "output path is not a directory"
        return 2
      end

      begin
        spec = JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
        raise ArgumentError, "scenario_json must be a JSON object" unless spec.is_a?(Hash)
      rescue JSON::ParserError, SystemCallError, ArgumentError => error
        warn "invalid scenario_json: #{redact(error.message)}"
        return 2
      end

      result = analyze(spec, output_dir)
      puts JSON.pretty_generate(result)
      ok = result["status"] == "checked" &&
           result["checked"] == true &&
           result.dig("certificate", "status") == "proved"
      ok ? 0 : 1
    rescue StandardError => error
      warn "rspec_hierarchy_request_extract: #{redact(error.message)}"
      2
    end

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
      JSON.parse(text)
    end

    def fetch_any(hash, *keys)
      keys.each do |key|
        return hash[key] if hash.key?(key)

        sym = key.to_sym
        return hash[sym] if hash.key?(sym)
      end
      nil
    end

    def redact(text)
      value = text.to_s.dup
      value.gsub!(/[A-Za-z]:[\\\/]Users[\\\/][^\\\/\s"'`<>|]+(?:[\\\/][^\\\/\s"'`<>|]*)*/i, "<redacted-path>")
      value.gsub!(/\/Users\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/\/home\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "<redacted-email>")
      value.gsub!(/Bearer\s+[A-Za-z0-9._-]+/i, "Bearer <redacted-token>")
      value
    end

    def sanitize_value(obj)
      case obj
      when Hash
        obj.each_with_object({}) do |(k, v), acc|
          acc[k.to_s] = sanitize_value(v)
        end
      when Array
        obj.map { |item| sanitize_value(item) }
      when String
        redact(obj)
      else
        obj
      end
    end

    def runtime_info(extra = {})
      {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "prism_version" => Prism::VERSION.to_s
      }.merge(extra)
    end

    def unknown_document(reason, scenario: nil)
      {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "verify_outcome" => "unknown",
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => true,
        "reason" => redact(reason),
        "runtime" => runtime_info,
        "certificate" => { "file" => CERT_FILENAME, "status" => "unknown", "reason" => redact(reason) },
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_module" => LEAN_MODULE,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(HONEST_BOUNDARIES)
    end

    def write_report_files(dir, report)
      FileUtils.mkdir_p(dir)
      json = JSON.pretty_generate(report)
      File.binwrite(File.join(dir, "rspec_hierarchy_request_extract_result.json"), json)
      File.binwrite(File.join(dir, "result.json"), json)
    end

    # ------------------------------------------------------------------
    # Prism 2.1.0 Static AST Extraction (Hierarchy + Request Specs)
    # ------------------------------------------------------------------

    def extract_hierarchy_ast(source)
      parsed = Prism.parse(source)
      unless parsed.success? && parsed.errors.empty?
        return {
          "status" => "unknown",
          "parse_errors" => parsed.errors.map(&:message),
          "dynamic_sites" => ["parse_error"],
          "shared_examples" => {},
          "expanded_examples" => [],
          "hooks" => [],
          "let_bindings" => [],
          "subject_bindings" => []
        }
      end

      root = parsed.value
      dynamic_sites = []
      detect_dynamic_sites(root, dynamic_sites)

      registry = {}
      collect_shared_examples(root, registry, dynamic_sites)

      expanded = []
      hooks = []
      let_bindings = []
      subject_bindings = []

      walk_top_groups(
        root,
        registry,
        [],
        { lets: {}, subject: nil, before_hooks: [], after_hooks: [] },
        expanded,
        hooks,
        let_bindings,
        subject_bindings,
        dynamic_sites
      )

      {
        "status" => dynamic_sites.empty? ? "extracted" : "unknown",
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "prism_version" => Prism::VERSION.to_s,
        "dynamic_sites" => dynamic_sites.uniq,
        "shared_examples" => registry.transform_values do |entry|
          {
            "params" => entry[:params],
            "example_count" => entry[:examples].length,
            "examples" => entry[:examples].map { |e| e[:name] }
          }
        end,
        "expanded_examples" => expanded,
        "hooks" => hooks,
        "let_bindings" => let_bindings,
        "subject_bindings" => subject_bindings
      }
    end

    def detect_dynamic_sites(node, dynamic_sites, in_loop: false)
      return unless node

      if node.is_a?(Prism::CallNode)
        if DYNAMIC_METAPROGRAMMING_CALLS.include?(node.name)
          dynamic_sites << "dynamic_metaprogramming:#{node.name}"
        end

        if %i[include_examples it_behaves_like].include?(node.name)
          args = call_arguments(node)
          if args.empty? || literal_name(args.first).nil?
            dynamic_sites << "dynamic_include_examples:#{node.name}"
          end
        end

        if node.name == :use && node.receiver.nil?
          args = call_arguments(node)
          mw = args.first ? args.first.slice : "unknown"
          dynamic_sites << "external_rack_middleware:#{mw}"
        end

        if in_loop && %i[it example specify describe context].include?(node.name)
          dynamic_sites << "runtime_it_loop:#{node.name}"
        end

        if ITERATOR_CALLS.include?(node.name) && node.block
          detect_dynamic_sites(node.block, dynamic_sites, in_loop: true)
          node.compact_child_nodes.each do |child|
            next if child.equal?(node.block)

            detect_dynamic_sites(child, dynamic_sites, in_loop: in_loop)
          end
          return
        end
      elsif node.is_a?(Prism::ForNode) || node.is_a?(Prism::WhileNode) || node.is_a?(Prism::UntilNode)
        node.compact_child_nodes.each { |child| detect_dynamic_sites(child, dynamic_sites, in_loop: true) }
        return
      end

      node.compact_child_nodes.each { |child| detect_dynamic_sites(child, dynamic_sites, in_loop: in_loop) }
    end

    def collect_shared_examples(node, registry, dynamic_sites)
      return unless node

      if node.is_a?(Prism::CallNode) && %i[shared_examples shared_examples_for].include?(node.name)
        args = call_arguments(node)
        name = args.first && literal_name(args.first)
        if name.nil? || !node.block.is_a?(Prism::BlockNode)
          dynamic_sites << "dynamic_shared_examples_def"
          return
        end
        params = extract_block_param_names(node.block)
        examples = []
        block_statements(node.block).each do |stmt|
          next unless stmt.is_a?(Prism::CallNode) && %i[it example specify].include?(stmt.name)

          ex_args = call_arguments(stmt)
          ex_name = ex_args.first ? literal_name(ex_args.first) : ""
          examples << {
            name: ex_name.to_s,
            line: stmt.location.start_line
          }
        end
        registry[name] = { params: params, examples: examples }
        return
      end

      node.compact_child_nodes.each { |child| collect_shared_examples(child, registry, dynamic_sites) }
    end

    def walk_top_groups(node, registry, scope, env, expanded, hooks, let_bindings, subject_bindings, dynamic_sites)
      return unless node

      if node.is_a?(Prism::CallNode) && %i[describe context].include?(node.name) && valid_group_receiver?(node.receiver)
        walk_group_node(node, registry, scope, env, expanded, hooks, let_bindings, subject_bindings, dynamic_sites)
        return
      end

      node.compact_child_nodes.each do |child|
        walk_top_groups(child, registry, scope, env, expanded, hooks, let_bindings, subject_bindings, dynamic_sites)
      end
    end

    def walk_group_node(node, registry, scope, env, expanded, hooks, let_bindings, subject_bindings, dynamic_sites)
      args = call_arguments(node)
      group_name = args.first && literal_name(args.first)
      return unless group_name && node.block.is_a?(Prism::BlockNode)

      new_scope = scope + [group_name]
      new_env = {
        lets: env[:lets].dup,
        subject: env[:subject],
        before_hooks: env[:before_hooks].dup,
        after_hooks: env[:after_hooks].dup
      }

      stmts = block_statements(node.block)
      # First pass: collect declarations (let, subject, before, after) for this scope
      stmts.each do |stmt|
        next unless stmt.is_a?(Prism::CallNode)

        case stmt.name
        when :let
          l_args = call_arguments(stmt)
          l_name = l_args.first && literal_name(l_args.first)
          val = stmt.block && extract_simple_literal(stmt.block)
          if l_name
            new_env[:lets][l_name] = val
            let_bindings << { "scope" => new_scope.dup, "name" => l_name, "value" => val }
          end
        when :subject
          val = stmt.block && extract_simple_literal(stmt.block)
          new_env[:subject] = val
          subject_bindings << { "scope" => new_scope.dup, "value" => val }
        when :before
          hook_tag = extract_hook_tag(stmt.block) || "#{group_name}_before_L#{stmt.location.start_line}"
          new_env[:before_hooks] << hook_tag
          hooks << { "kind" => "before", "scope" => new_scope.dup, "tag" => hook_tag, "line" => stmt.location.start_line }
        when :after
          hook_tag = extract_hook_tag(stmt.block) || "#{group_name}_after_L#{stmt.location.start_line}"
          new_env[:after_hooks] << hook_tag
          hooks << { "kind" => "after", "scope" => new_scope.dup, "tag" => hook_tag, "line" => stmt.location.start_line }
        end
      end

      # Second pass: walk examples, shared example inclusions, and nested groups in order
      stmts.each do |stmt|
        next unless stmt.is_a?(Prism::CallNode)

        case stmt.name
        when :describe, :context
          walk_group_node(stmt, registry, new_scope, new_env, expanded, hooks, let_bindings, subject_bindings, dynamic_sites)
        when :it, :example, :specify
          ex_args = call_arguments(stmt)
          ex_name = ex_args.first ? literal_name(ex_args.first) : ""
          next if ex_name.nil?

          req_meta = extract_request_expectation_meta(stmt.block)
          expanded << {
            "id" => expanded.length,
            "scope" => new_scope.dup,
            "example_name" => ex_name,
            "full_description" => (new_scope + [ex_name]).join(" "),
            "source" => "direct",
            "line" => stmt.location.start_line,
            "resolved_lets" => new_env[:lets].dup,
            "resolved_subject" => new_env[:subject],
            "before_hooks" => new_env[:before_hooks].dup,
            "after_hooks" => new_env[:after_hooks].reverse,
            "request_meta" => req_meta
          }
        when :it_behaves_like, :include_examples
          inc_args = call_arguments(stmt)
          shared_name = inc_args.first && literal_name(inc_args.first)
          next unless shared_name

          shared_def = registry[shared_name]
          unless shared_def
            dynamic_sites << "missing_shared_examples:#{shared_name}"
            next
          end
          arg_vals = inc_args.drop(1).map { |arg| parse_literal_node(arg) }
          if shared_def[:params].length != arg_vals.length
            dynamic_sites << "shared_examples_arity_mismatch:#{shared_name}"
            next
          end
          param_bindings = shared_def[:params].zip(arg_vals).to_h
          shared_scope =
            if stmt.name == :it_behaves_like
              new_scope + ["behaves like #{shared_name}"]
            else
              new_scope.dup
            end
          shared_def[:examples].each do |ex|
            expanded << {
              "id" => expanded.length,
              "scope" => shared_scope.dup,
              "example_name" => ex[:name],
              "full_description" => (shared_scope + [ex[:name]]).join(" "),
              "source" => "shared_examples:#{shared_name}",
              "shared_params" => param_bindings,
              "line" => ex[:line],
              "resolved_lets" => new_env[:lets].dup,
              "resolved_subject" => new_env[:subject],
              "before_hooks" => new_env[:before_hooks].dup,
              "after_hooks" => new_env[:after_hooks].reverse,
              "request_meta" => nil
            }
          end
        end
      end
    end

    def extract_request_expectation_meta(block)
      return nil unless block.is_a?(Prism::BlockNode)

      meta = { "http_method" => nil, "path" => nil, "expected_status" => nil, "expected_db_delta" => nil }
      walk_all_nodes(block) do |n|
        next unless n.is_a?(Prism::CallNode)

        if %i[get post patch delete].include?(n.name) && n.receiver.nil?
          args = call_arguments(n)
          path = args.first && literal_name(args.first)
          if path && path.start_with?("/")
            meta["http_method"] = n.name.to_s.upcase
            meta["path"] = path
          end
        elsif n.name == :have_http_status
          args = call_arguments(n)
          val = args.first && parse_literal_node(args.first)
          meta["expected_status"] = val if val.is_a?(Integer)
        elsif n.name == :by && n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :change
          args = call_arguments(n)
          val = args.first && parse_literal_node(args.first)
          meta["expected_db_delta"] = val if val.is_a?(Integer)
        end
      end
      meta.values.any? ? meta : nil
    end

    def extract_hook_tag(block)
      return nil unless block.is_a?(Prism::BlockNode)

      tag = nil
      walk_all_nodes(block) do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :record_hook

        args = call_arguments(n)
        tag = literal_name(args.first) if args.first
      end
      tag
    end

    def extract_simple_literal(block)
      stmts = block_statements(block)
      return nil unless stmts.length == 1

      parse_literal_node(stmts.first)
    end

    def parse_literal_node(node)
      case node
      when Prism::IntegerNode then node.value
      when Prism::StringNode then node.unescaped
      when Prism::SymbolNode then node.unescaped
      when Prism::TrueNode then true
      when Prism::FalseNode then false
      when Prism::NilNode then nil
      else nil
      end
    end

    def literal_name(node)
      case node
      when Prism::StringNode then node.unescaped
      when Prism::SymbolNode then node.unescaped
      else nil
      end
    end

    def valid_group_receiver?(receiver)
      return true if receiver.nil?

      receiver.is_a?(Prism::ConstantReadNode) && receiver.name == :RSpec
    end

    def extract_block_param_names(block)
      params = block&.parameters
      return [] unless params.is_a?(Prism::BlockParametersNode) && params.parameters

      params.parameters.requireds.filter_map do |req|
        req.respond_to?(:name) ? req.name.to_s : nil
      end
    end

    def block_statements(block)
      body = block&.body
      return [] unless body.is_a?(Prism::StatementsNode)

      body.body
    end

    def call_arguments(node)
      return [] unless node.respond_to?(:arguments) && node.arguments

      args = node.arguments.arguments
      args.is_a?(Array) ? args : []
    end

    def walk_all_nodes(node, &blk)
      return unless node

      yield node
      node.compact_child_nodes.each { |child| walk_all_nodes(child, &blk) }
    end

    # ------------------------------------------------------------------
    # Isolated Live RSpec 3.13 Execution with Trace Formatter
    # ------------------------------------------------------------------

    def run_rspec_isolated(spec_source, spec_filename: "live_spec.rb", extra_env: {})
      Dir.mktmpdir("w232_rspec_run_") do |run_dir|
        spec_path = File.join(run_dir, spec_filename)
        trace_path = File.join(run_dir, "trace.jsonl")
        formatter_path = File.join(run_dir, "w232_trace_formatter.rb")
        options_path = File.join(run_dir, "empty_rspec_options")

        File.binwrite(spec_path, spec_source)
        File.binwrite(options_path, "")
        File.binwrite(formatter_path, trace_formatter_source)

        env = {
          "W232_RSPEC_TRACE_OUT" => trace_path,
          "SPEC_OPTS" => nil,
          "RUBYOPT" => nil,
          "RUBYLIB" => nil,
          "BUNDLE_GEMFILE" => nil,
          "RSPEC_CONFIG_PATH" => nil
        }.merge(extra_env)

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
          st_name = ev["status"].to_s
          verdict =
            case st_name
            when "passed" then true
            when "failed" then false
            else nil
            end
          {
            "id" => idx,
            "description" => ev["description"],
            "full_description" => ev["full_description"],
            "line_number" => ev["line_number"],
            "status" => st_name,
            "passed" => verdict,
            "exception_class" => ev["exception_class"],
            "exception_message" => redact(ev["exception_message"])
          }
        end
        summary = raw_events.reverse.find { |ev| ev["kind"] == "suite_finished" } || {}
        {
          "exit_code" => status ? status.exitstatus : nil,
          "timed_out" => timed_out,
          "rspec_core_version" => summary["rspec_core_version"],
          "rspec_expectations_version" => summary["rspec_expectations_version"],
          "events" => events,
          "passed_count" => events.count { |e| e["passed"] == true },
          "failed_count" => events.count { |e| e["passed"] == false },
          "stdout" => redact(stdout.to_s[0, 2000]),
          "stderr" => redact(stderr.to_s[0, 2000])
        }
      end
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

    def trace_formatter_source
      <<~'RUBY'
        # frozen_string_literal: true
        require "json"

        class W232RspecTraceFormatter
          RSpec::Core::Formatters.register self,
            :example_passed, :example_failed, :example_pending, :example_skipped, :close

          def initialize(_output)
            @path = ENV.fetch("W232_RSPEC_TRACE_OUT")
            @file = File.open(@path, "w")
            @seq = 0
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

          def record_terminal(kind, notification, status)
            ex = notification.example
            exc = ex.execution_result.exception
            record(
              "kind" => kind,
              "description" => ex.description,
              "full_description" => ex.full_description,
              "line_number" => ex.metadata[:line_number],
              "status" => status,
              "exception_class" => exc ? exc.class.name : nil,
              "exception_message" => exc ? exc.message.to_s[0, 500] : nil
            )
          end

          def record(payload)
            @seq += 1
            @file.puts(JSON.generate(payload.merge("seq" => @seq)))
            @file.flush
          end
        end
      RUBY
    end

    def check_one_to_one_binding(ast_examples, trace_events)
      reasons = []
      if ast_examples.length != trace_events.length
        reasons << "count_mismatch:ast=#{ast_examples.length}:trace=#{trace_events.length}"
      end

      bindings = []
      if ast_examples.length == trace_events.length
        ast_examples.each_with_index do |ast_ex, idx|
          tr = trace_events[idx]
          if ast_ex["full_description"] != tr["full_description"]
            reasons << "full_description_mismatch:#{idx}:#{ast_ex['full_description']}!=#{tr['full_description']}"
          end
          if ast_ex["example_name"] != tr["description"]
            reasons << "example_name_mismatch:#{idx}:#{ast_ex['example_name']}!=#{tr['description']}"
          end
          bindings << {
            "spec_id" => idx,
            "trace_id" => idx,
            "example_name" => ast_ex["example_name"],
            "source" => ast_ex["source"],
            "passed" => tr["passed"]
          }
        end
      end

      {
        "strict_one_to_one" => reasons.empty? && !bindings.empty?,
        "ast_count" => ast_examples.length,
        "trace_count" => trace_events.length,
        "bindings" => bindings,
        "reasons" => reasons
      }
    end

    # ------------------------------------------------------------------
    # Live Scenarios 1..5
    # ------------------------------------------------------------------

    def run_live_scenario(scenario, document, dir)
      case scenario
      when "rspec_shared_examples_subject_before_hooks"
        scenario_1_shared_examples_subject_hooks(document, dir)
      when "rails_request_spec_status_json_db_change"
        scenario_2_rails_request_spec(document, dir)
      when "rspec_before_hook_mutation_counterexample"
        scenario_3_hook_mutation_counterexample(document, dir)
      when "rails_request_auth_bypass_counterexample"
        scenario_4_auth_bypass_counterexample(document, dir)
      when "rspec_dynamic_shared_examples_fail_closed"
        scenario_5_dynamic_fail_closed(document, dir)
      else
        raise ArgumentError, "unsupported_scenario"
      end
    end

    # Scenario 1: Nested describe/context + before/after hooks + static shared_examples + subject/let override
    def scenario_1_shared_examples_subject_hooks(_document, dir)
      ast = extract_hierarchy_ast(SCENARIO_1_RSPEC_SOURCE)
      hook_trace_path = File.join(dir, "s1_hook_trace.json")
      rspec = run_rspec_isolated(
        SCENARIO_1_RSPEC_SOURCE,
        spec_filename: "hierarchy_shared_examples_spec.rb",
        extra_env: { "W232_HOOK_TRACE_OUT" => hook_trace_path }
      )
      hook_data = File.file?(hook_trace_path) ? JSON.parse(File.read(hook_trace_path, encoding: "UTF-8")) : {}
      FileUtils.rm_f(hook_trace_path)

      hook_trace = Array(hook_data["hook_trace"])
      # First example ("overrides outer let and subject...") produces 7 hook/body events:
      expected_first_slice = %w[
        outer_before_1
        outer_before_2
        inner_before_1
        example_override
        inner_after_1
        outer_after_2
        outer_after_1
      ]
      hook_order_verified = hook_trace.first(expected_first_slice.length) == expected_first_slice

      correspondence = check_one_to_one_binding(ast["expanded_examples"], rspec["events"])
      override_ex = ast["expanded_examples"].find { |e| e["example_name"].include?("overrides outer let") }
      inherit_ex = ast["expanded_examples"].find { |e| e["example_name"].include?("inherits outer let") }

      override_verified =
        override_ex &&
        override_ex.dig("resolved_lets", "base_rate") == 150 &&
        override_ex.dig("resolved_lets", "multiplier") == 2 &&
        override_ex["resolved_subject"] == 150 &&
        inherit_ex &&
        inherit_ex.dig("resolved_lets", "base_rate") == 100 &&
        inherit_ex["resolved_subject"] == 100

      shared_expanded_count = ast["expanded_examples"].count { |e| e["source"] == "shared_examples:pricing_tier" }
      all_ok =
        ast["status"] == "extracted" &&
        rspec["exit_code"] == 0 &&
        rspec["failed_count"] == 0 &&
        rspec["passed_count"] == 4 &&
        correspondence["strict_one_to_one"] == true &&
        hook_order_verified &&
        override_verified &&
        shared_expanded_count == 2

      {
        "initial_status" => all_ok ? "checked" : "unknown",
        "ast" => ast,
        "rspec" => rspec,
        "correspondence" => correspondence,
        "hook_order" => {
          "expected_first_example_trace" => expected_first_slice,
          "observed_first_example_trace" => hook_trace.first(expected_first_slice.length),
          "total_hook_events" => hook_trace.length,
          "verified" => hook_order_verified
        },
        "override_verified" => override_verified,
        "shared_examples_expanded_count" => shared_expanded_count,
        "reason" => (all_ok ? nil : "hierarchy_extraction_or_trace_mismatch"),
        "runtime" => runtime_info(
          "rspec_core_version" => rspec["rspec_core_version"],
          "rspec_expectations_version" => rspec["rspec_expectations_version"]
        )
      }
    end

    # Scenario 2: Live Rails 8 ActiveRecord SQLite WAL + ActionController/ActionDispatch request spec
    def scenario_2_rails_request_spec(_document, _dir)
      ast = extract_hierarchy_ast(SCENARIO_2_RAILS_REQUEST_SPEC_SOURCE)
      db_dir = Dir.mktmpdir("w232_s2_sqlite_")
      db_path = File.join(db_dir, "orders_s2.sqlite3")
      obs_path = File.join(db_dir, "rails_obs.json")
      obs = {}
      rspec = nil
      begin
        rspec = run_rspec_isolated(
          SCENARIO_2_RAILS_REQUEST_SPEC_SOURCE,
          spec_filename: "orders_request_spec.rb",
          extra_env: {
            "W232_SQLITE_DB_PATH" => db_path,
            "W232_RAILS_OBS_OUT" => obs_path
          }
        )
        obs = File.file?(obs_path) ? JSON.parse(File.read(obs_path, encoding: "UTF-8")) : {}
      ensure
        FileUtils.rm_rf(db_dir) if db_dir && File.directory?(db_dir)
      end

      cleaned_up = !File.exist?(db_path) && !File.directory?(db_dir)
      correspondence = check_one_to_one_binding(ast["expanded_examples"], rspec["events"])
      rows = Array(obs["observations"])
      c201 = rows.find { |r| r["case"] == "authorized_valid" }
      c403 = rows.find { |r| r["case"] == "guest_forbidden" }
      c422 = rows.find { |r| r["case"] == "invalid_amount" }

      rails_verified =
        obs["journal_mode"] == "wal" &&
        c201 && c201["http_status"] == 201 && c201["json_status"] == "created" && c201["db_delta"] == 1 &&
        c403 && c403["http_status"] == 403 && c403["json_status"] == "forbidden" && c403["db_delta"] == 0 &&
        c422 && c422["http_status"] == 422 && c422["json_status"] == "unprocessable_entity" && c422["db_delta"] == 0

      all_ok =
        ast["status"] == "extracted" &&
        rspec["exit_code"] == 0 &&
        rspec["passed_count"] == 3 &&
        rspec["failed_count"] == 0 &&
        correspondence["strict_one_to_one"] == true &&
        rails_verified &&
        cleaned_up

      {
        "initial_status" => all_ok ? "checked" : "unknown",
        "ast" => ast,
        "rspec" => rspec,
        "correspondence" => correspondence,
        "rails_request_verification" => {
          "journal_mode" => obs["journal_mode"],
          "observations" => rows,
          "verified" => rails_verified,
          "sqlite_wal_cleaned_up" => cleaned_up
        },
        "reason" => (all_ok ? nil : "rails_request_spec_conditions_not_met"),
        "runtime" => runtime_info(
          "rspec_core_version" => rspec["rspec_core_version"],
          "rspec_expectations_version" => rspec["rspec_expectations_version"],
          "active_record_version" => obs["active_record_version"],
          "action_pack_version" => obs["action_pack_version"],
          "sqlite3_version" => obs["sqlite3_version"]
        )
      }
    end

    # Scenario 3: Live RSpec before(:each) hook mutation ordering counterexample
    def scenario_3_hook_mutation_counterexample(_document, dir)
      ast = extract_hierarchy_ast(SCENARIO_3_HOOK_MUTATION_BUG_SOURCE)
      hook_trace_path = File.join(dir, "s3_hook_events.json")
      rspec = run_rspec_isolated(
        SCENARIO_3_HOOK_MUTATION_BUG_SOURCE,
        spec_filename: "hook_mutation_bug_spec.rb",
        extra_env: { "W232_HOOK_TRACE_OUT" => hook_trace_path }
      )
      hook_data = File.file?(hook_trace_path) ? JSON.parse(File.read(hook_trace_path, encoding: "UTF-8")) : {}
      FileUtils.rm_f(hook_trace_path)

      events = Array(hook_data["events"])
      correct_ev = events.find { |e| e["case"] == "correct" }
      buggy_ev = events.find { |e| e["case"] == "buggy" }

      reproduced =
        rspec["exit_code"] == 1 &&
        rspec["passed_count"] == 1 &&
        rspec["failed_count"] == 1 &&
        correct_ev && correct_ev["amount"] == 300 &&
        buggy_ev && buggy_ev["amount"] == 250 &&
        buggy_ev["trace"] == %w[set_base_100 apply_double_x2 add_bonus_50]

      {
        "initial_status" => reproduced ? "refuted" : "unknown",
        "ast" => ast,
        "rspec" => rspec,
        "hook_mutation_counterexample" => {
          "correct_amount" => correct_ev && correct_ev["amount"],
          "correct_trace" => correct_ev && correct_ev["trace"],
          "buggy_amount" => buggy_ev && buggy_ev["amount"],
          "buggy_trace" => buggy_ev && buggy_ev["trace"],
          "expected_amount" => 300,
          "reproduced" => reproduced
        },
        "counterexample_reproduced" => reproduced,
        "fail_closed" => false,
        "reason" => (reproduced ? "before_hook_mutation_ordering_bug_250_vs_300" : "counterexample_not_reproduced"),
        "runtime" => runtime_info(
          "rspec_core_version" => rspec["rspec_core_version"],
          "rspec_expectations_version" => rspec["rspec_expectations_version"]
        )
      }
    end

    # Scenario 4: Live Rails 8 + RSpec missing authorization guard counterexample
    def scenario_4_auth_bypass_counterexample(_document, _dir)
      ast = extract_hierarchy_ast(SCENARIO_4_AUTH_BYPASS_SOURCE)
      db_dir = Dir.mktmpdir("w232_s4_sqlite_")
      db_path = File.join(db_dir, "orders_s4.sqlite3")
      obs_path = File.join(db_dir, "bypass_obs.json")
      obs = {}
      rspec = nil
      begin
        rspec = run_rspec_isolated(
          SCENARIO_4_AUTH_BYPASS_SOURCE,
          spec_filename: "auth_bypass_spec.rb",
          extra_env: {
            "W232_SQLITE_DB_PATH" => db_path,
            "W232_RAILS_OBS_OUT" => obs_path
          }
        )
        obs = File.file?(obs_path) ? JSON.parse(File.read(obs_path, encoding: "UTF-8")) : {}
      ensure
        FileUtils.rm_rf(db_dir) if db_dir && File.directory?(db_dir)
      end

      cleaned_up = !File.exist?(db_path) && !File.directory?(db_dir)
      first_obs = Array(obs["observations"]).first || {}
      reproduced =
        obs["journal_mode"] == "wal" &&
        rspec["exit_code"] == 1 &&
        rspec["failed_count"] == 1 &&
        first_obs["http_status"] == 200 &&
        first_obs["db_delta"] == 1 &&
        cleaned_up

      {
        "initial_status" => reproduced ? "refuted" : "unknown",
        "ast" => ast,
        "rspec" => rspec,
        "auth_bypass_counterexample" => {
          "journal_mode" => obs["journal_mode"],
          "expected_http_status" => 403,
          "observed_http_status" => first_obs["http_status"],
          "expected_db_delta" => 0,
          "observed_db_delta" => first_obs["db_delta"],
          "observed_json_status" => first_obs["json_status"],
          "sqlite_wal_cleaned_up" => cleaned_up,
          "reproduced" => reproduced
        },
        "counterexample_reproduced" => reproduced,
        "fail_closed" => false,
        "reason" => (reproduced ? "missing_auth_guard_http_200_and_db_write_instead_of_403" : "counterexample_not_reproduced"),
        "runtime" => runtime_info(
          "rspec_core_version" => rspec["rspec_core_version"],
          "rspec_expectations_version" => rspec["rspec_expectations_version"],
          "active_record_version" => obs["active_record_version"],
          "action_pack_version" => obs["action_pack_version"],
          "sqlite3_version" => obs["sqlite3_version"]
        )
      }
    end

    # Scenario 5: Fail-closed dynamic include_examples(var) + runtime it loop + external Rack middleware
    def scenario_5_dynamic_fail_closed(_document, _dir)
      ast = extract_hierarchy_ast(SCENARIO_5_DYNAMIC_FAIL_CLOSED_SOURCE)
      sites = Array(ast["dynamic_sites"])
      has_dynamic_include = sites.any? { |s| s.start_with?("dynamic_include_examples:") }
      has_runtime_loop = sites.any? { |s| s.start_with?("runtime_it_loop:") }
      has_external_mw = sites.any? { |s| s.start_with?("external_rack_middleware:") }

      {
        "initial_status" => "unknown",
        "fail_closed" => true,
        "ast" => ast,
        "dynamic_detection" => {
          "detected_sites" => sites,
          "dynamic_include_examples_detected" => has_dynamic_include,
          "runtime_it_loop_detected" => has_runtime_loop,
          "external_rack_middleware_detected" => has_external_mw,
          "dynamic_spec_executed" => false,
          "status" => "unknown"
        },
        "reason" => "dynamic_shared_examples_runtime_it_loop_and_external_middleware_fail_closed",
        "runtime" => runtime_info
      }
    end

    # ------------------------------------------------------------------
    # Result Assembly
    # ------------------------------------------------------------------

    def build_result(scenario, initial_status, fixture, document)
      result = {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "verify_outcome" => outcome_for_status(initial_status),
        "checked" => initial_status == "checked",
        "refuted" => initial_status == "refuted",
        "proved" => false,
        "fail_closed" => fixture["fail_closed"] == true,
        "spec_scenario" => fetch_any(document, "scenario"),
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_module" => LEAN_MODULE,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(fixture)
      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["model_status"] = result["status"]
      result["verify_outcome"] = outcome_for_status(result["status"])
      result.merge(HONEST_BOUNDARIES)
    end

    def outcome_for_status(status)
      case status
      when "checked" then "checked"
      when "refuted" then "refuted"
      else "unknown"
      end
    end

    def apply_certificate_status!(result, certificate)
      initial = result["model_status"]
      cert_status = certificate["status"]
      if initial == "unknown"
        result["status"] = "unknown"
      elsif cert_status == "proved"
        result["status"] = initial
      elsif cert_status == "blocked"
        result["status"] = "blocked"
      else
        result["status"] = "unknown"
      end

      if result["scenario"] == "rspec_dynamic_shared_examples_fail_closed"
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

    def certificate_source(scenario, result)
      body =
        case scenario
        when "rspec_shared_examples_subject_before_hooks"
          lean_cert_s1_hierarchy(result)
        when "rails_request_spec_status_json_db_change"
          lean_cert_s2_rails_request(result)
        when "rspec_before_hook_mutation_counterexample"
          lean_cert_s3_hook_mutation(result)
        when "rails_request_auth_bypass_counterexample"
          lean_cert_s4_auth_bypass(result)
        when "rspec_dynamic_shared_examples_fail_closed"
          lean_cert_s5_dynamic_fail_closed(result)
        else
          raise ArgumentError, "unsupported scenario"
        end
      "import #{LEAN_MODULE}\n\nopen RspecHierarchyRequestExtract\n\n#{body.rstrip}\n"
    end

    def lean_cert_s1_hierarchy(result)
      bindings = Array(result.dig("correspondence", "bindings"))
      spec_entries = bindings.map do |b|
        "{ id := #{b['spec_id']}, scopePath := [], exampleName := #{lean_string(b['example_name'])}, passed := #{b['passed'] ? 'true' : 'false'} }"
      end.join(",\n  ")
      trace_entries = bindings.map do |b|
        "{ id := #{b['trace_id']}, exampleName := #{lean_string(b['example_name'])}, passed := #{b['passed'] ? 'true' : 'false'} }"
      end.join(",\n  ")
      bind_entries = bindings.map do |b|
        "{ specId := #{b['spec_id']}, traceId := #{b['trace_id']}, exampleName := #{lean_string(b['example_name'])}, passed := #{b['passed'] ? 'true' : 'false'} }"
      end.join(",\n  ")

      <<~LEAN
        def concreteOuterFrame : ScopeFrame := {
          label := "Billing hierarchy"
          beforeHooks := [
            { tag := "outer_before_1", key := "amount", op := HookOp.set (RspecVal.int 100) },
            { tag := "outer_before_2", key := "amount", op := HookOp.add 50 }
          ]
          afterHooks := [
            { tag := "outer_after_1", key := "amount", op := HookOp.noop },
            { tag := "outer_after_2", key := "amount", op := HookOp.noop }
          ]
          lets := [("base_rate", RspecVal.int 100), ("multiplier", RspecVal.int 2)]
          subject := some (RspecVal.int 100)
        }

        def concreteInnerFrame : ScopeFrame := {
          label := "premium tier"
          beforeHooks := [
            { tag := "inner_before_1", key := "amount", op := HookOp.mul 2 }
          ]
          afterHooks := [
            { tag := "inner_after_1", key := "amount", op := HookOp.noop }
          ]
          lets := [("base_rate", RspecVal.int 150)]
          subject := some (RspecVal.int 150)
        }

        def concretePricingShared : SharedExamplesDef := {
          groupName := "pricing_tier"
          params := ["expected_total"]
          examples := [
            { exampleName := "matches expected pricing total"
              actual := ExpectExpr.subjectRef
              matcher := ExpectMatcher.eq (ExpectExpr.paramRef "expected_total") },
            { exampleName := "retains positive tier multiplier"
              actual := ExpectExpr.letRef "multiplier"
              matcher := ExpectMatcher.eq (ExpectExpr.lit (RspecVal.int 2)) }
          ]
        }

        def concreteSpecs : List InstantiatedExample := [
          #{spec_entries}
        ]

        def concreteTraces : List TraceRecord := [
          #{trace_entries}
        ]

        def concreteBindings : List TraceBinding := [
          #{bind_entries}
        ]

        theorem concreteRspecHierarchySharedExamplesHooks :
            (runExampleWithHooks [concreteOuterFrame, concreteInnerFrame]
              "example_override" emptyHookState).trace =
              ["outer_before_1", "outer_before_2", "inner_before_1",
               "example_override", "inner_after_1", "outer_after_2", "outer_after_1"] /\\
            lookupAssoc "base_rate" (resolveEnv [concreteOuterFrame, concreteInnerFrame]).lets =
              some (RspecVal.int 150) /\\
            lookupAssoc "multiplier" (resolveEnv [concreteOuterFrame, concreteInnerFrame]).lets =
              some (RspecVal.int 2) /\\
            (resolveEnv [concreteOuterFrame, concreteInnerFrame]).subject =
              some (RspecVal.int 150) /\\
            concreteBindings.length = concreteSpecs.length /\\
            concreteBindings.length = concreteTraces.length := by
          have hHook := (before_hooks_outer_to_inner_and_after_inner_to_outer
            [concreteOuterFrame, concreteInnerFrame] concreteOuterFrame concreteInnerFrame
            "example_override" emptyHookState).2.2.2
          have hLet := subject_and_let_override_innermost_wins emptyEnv "base_rate" "multiplier"
            (by decide) (RspecVal.int 100) (RspecVal.int 150) (RspecVal.int 2)
            (RspecVal.int 100) (RspecVal.int 150)
          have hBind : bindExampleTraces concreteSpecs concreteTraces = some concreteBindings := by
            decide
          have hShared := shared_examples_static_expansion_preserves_expectations
            [concretePricingShared] concretePricingShared [RspecVal.int 150]
            (resolveEnv [concreteOuterFrame, concreteInnerFrame]) emptyHookState
            rfl rfl concreteSpecs concreteTraces concreteBindings hBind
          refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro hShared.2.1 hShared.2.2.1))))
          . simpa [concreteOuterFrame, concreteInnerFrame, emptyHookState] using hHook
          . exact hLet.2.2.1
          . exact hLet.2.2.2.1
          . exact hLet.2.2.2.2.1
      LEAN
    end

    def lean_cert_s2_rails_request(_result)
      <<~LEAN
        def reqValidMember : RequestSpecInput := {
          method := HttpMethod.post
          path := "/orders"
          role := UserRole.member
          amountCents := 2500
          itemName := "widget"
        }

        def reqGuest : RequestSpecInput := {
          method := HttpMethod.post
          path := "/orders"
          role := UserRole.guest
          amountCents := 2500
          itemName := "widget"
        }

        def reqInvalidAmount : RequestSpecInput := {
          method := HttpMethod.post
          path := "/orders"
          role := UserRole.member
          amountCents := 0
          itemName := "widget"
        }

        theorem concreteRailsRequestSpecStatusJsonDbChange :
            verifyRequestSpec (evalOrdersCreate true reqValidMember)
              { expectedStatus := 201, expectedJsonStatus := "created", expectedDbDelta := 1 } = true /\\
            verifyRequestSpec (evalOrdersCreate true reqGuest)
              { expectedStatus := 403, expectedJsonStatus := "forbidden", expectedDbDelta := 0 } = true /\\
            verifyRequestSpec (evalOrdersCreate true reqInvalidAmount)
              { expectedStatus := 422, expectedJsonStatus := "unprocessable_entity", expectedDbDelta := 0 } = true := by
          have h1 := (request_spec_status_and_db_count_change_sound reqValidMember).1
            (by decide) (by decide) (by decide)
          have h2 := (request_spec_status_and_db_count_change_sound reqGuest).2.1 rfl
          have h3 := (request_spec_status_and_db_count_change_sound reqInvalidAmount).2.2.1
            (by decide) (by decide)
          exact And.intro h1.2.2 (And.intro h2.2.2 h3.2.2)
      LEAN
    end

    def lean_cert_s3_hook_mutation(_result)
      <<~LEAN
        theorem concreteRspecBeforeHookMutationCounterexample :
            lookupAssoc "amount" (runExampleWithHooks correctHookFrames "expect_amount" emptyHookState).store =
              some (RspecVal.int 300) /\\
            lookupAssoc "amount" (runExampleWithHooks buggyHookFrames "expect_amount" emptyHookState).store =
              some (RspecVal.int 250) /\\
            hookExpectationStatus correctHookFrames 300 = VerifyStatus.checked /\\
            hookExpectationStatus buggyHookFrames 300 = VerifyStatus.refuted := by
          have h := hook_order_mutation_and_auth_bypass_counterexample
          exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.1))
      LEAN
    end

    def lean_cert_s4_auth_bypass(_result)
      <<~LEAN
        theorem concreteRailsRequestAuthBypassCounterexample :
            (evalOrdersCreate true guestBypassRequest).httpStatus = 403 /\\
            (evalOrdersCreate true guestBypassRequest).dbRowCountDelta = 0 /\\
            (evalOrdersCreate false guestBypassRequest).httpStatus = 200 /\\
            (evalOrdersCreate false guestBypassRequest).dbRowCountDelta = 1 /\\
            authCheckVerdict true guestBypassRequest = VerifyStatus.checked /\\
            authCheckVerdict false guestBypassRequest = VerifyStatus.refuted := by
          have h := hook_order_mutation_and_auth_bypass_counterexample
          exact And.intro h.2.2.2.2.1
            (And.intro h.2.2.2.2.2.1
              (And.intro h.2.2.2.2.2.2.1
                (And.intro h.2.2.2.2.2.2.2.1
                  (And.intro h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2))))
      LEAN
    end

    def lean_cert_s5_dynamic_fail_closed(_result)
      <<~LEAN
        theorem concreteRspecDynamicSharedExamplesFailClosed :
            classifySpecSite (DynamicSpecSite.dynamicIncludeExamples "name_var") =
              { status := VerifyStatus.unknown, normativeApproved := false } /\\
            classifySpecSite (DynamicSpecSite.runtimeItLoop "each") =
              { status := VerifyStatus.unknown, normativeApproved := false } /\\
            classifySpecSite (DynamicSpecSite.externalRackMiddleware "ExternalAuditMiddleware") =
              { status := VerifyStatus.unknown, normativeApproved := false } /\\
            extractHierarchyNode [] (HierarchyNode.dynamicSite (DynamicSpecSite.dynamicIncludeExamples "name_var")) = none := by
          have h1 := dynamic_shared_examples_or_runtime_loop_fails_closed [] "name_var"
            (DynamicSpecSite.dynamicIncludeExamples "name_var")
          have h2 := dynamic_shared_examples_or_runtime_loop_fails_closed [] "each"
            (DynamicSpecSite.runtimeItLoop "each")
          have h3 := dynamic_shared_examples_or_runtime_loop_fails_closed [] "ExternalAuditMiddleware"
            (DynamicSpecSite.externalRackMiddleware "ExternalAuditMiddleware")
          exact And.intro h1.1 (And.intro h2.2.1 (And.intro h3.2.2.1 h1.2.2.2.1))
      LEAN
    end
  end
end
