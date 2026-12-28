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
  # W237: Zenn P3 - FactoryBot / Fixtures / `let!` / Bounded Stub Assumptions Extractor.
  #
  # Executes REAL Prism 2.1.0 AST extraction, REAL RSpec 3.13 execution (with
  # rspec-mocks), and REAL Rails 8.0.5.2 ActiveRecord backed by a disposable
  # SQLite3 WAL database (cleaned up in ensure) across 5 live scenarios, each
  # paired with a Lean 4 certificate verified through RailsFormal::GenAudit.verify
  # (`import Rails.RspecFactoryStubAssumptions`):
  #
  #   1. factory_traits_and_let_bang_extraction             -> status: "checked", cert: "proved"
  #   2. bounded_stub_extracted_as_explicit_assumption      -> status: "checked", cert: "proved"
  #   3. stub_vs_real_collaborator_drift_counterexample     -> status: "refuted", cert: "proved"
  #   4. factory_trait_override_collision_counterexample    -> status: "refuted", cert: "proved"
  #   5. any_instance_and_message_chain_fail_closed         -> status: "unknown", cert: "proved"
  #
  # Report JSON contains zero PII and zero user-home paths, and enforces honest
  # fail-closed boundaries (user_paths_redacted: true, normative_approved: false,
  # human_understanding_evaluation: "not_run",
  # whole_program_unconditional_decision: "unknown").
  module RspecFactoryStubAssumptions
    KIND = "rails_formal_rspec_factory_stub_assumptions"
    WORK_ID = "W237"
    CERT_FILENAME = "rspec_factory_stub_assumptions.lean"
    TRACE_FORMATTER_NAME = "W237RspecTraceFormatter"
    RSPEC_TIMEOUT_SECONDS = 90

    SCENARIOS = %w[
      factory_traits_and_let_bang_extraction
      bounded_stub_extracted_as_explicit_assumption
      stub_vs_real_collaborator_drift_counterexample
      factory_trait_override_collision_counterexample
      any_instance_and_message_chain_fail_closed
    ].freeze

    LEAN_MODULE = "Rails.RspecFactoryStubAssumptions"

    LEAN_THEOREMS = %w[
      RspecFactoryStubAssumptions.factory_trait_and_override_precedence_exact
      RspecFactoryStubAssumptions.let_bang_persists_record_before_example
      RspecFactoryStubAssumptions.bounded_stub_yields_conditional_assumed_property
      RspecFactoryStubAssumptions.stub_assumption_does_not_imply_unconditional_truth
      RspecFactoryStubAssumptions.stub_vs_real_collaborator_divergence_counterexample
      RspecFactoryStubAssumptions.any_instance_or_message_chain_mock_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "factory_traits_and_let_bang_extraction" => "concreteFactoryTraitsAndLetBangExtraction",
      "bounded_stub_extracted_as_explicit_assumption" => "concreteBoundedStubExtractedAsExplicitAssumption",
      "stub_vs_real_collaborator_drift_counterexample" => "concreteStubVsRealCollaboratorDriftCounterexample",
      "factory_trait_override_collision_counterexample" => "concreteFactoryTraitOverrideCollisionCounterexample",
      "any_instance_and_message_chain_fail_closed" => "concreteAnyInstanceAndMessageChainFailClosed"
    }.freeze

    ALWAYS_UNKNOWN = {
      "any_instance_of_stubs" => "unknown",
      "receive_message_chain_stubs" => "unknown",
      "dynamic_runtime_stubbing" => "unknown",
      "unverified_external_collaborators" => "unknown",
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

    # ------------------------------------------------------------------
    # Minimal faithful FactoryBot runtime helper embedded in live specs
    # (backed directly by real Rails 8 ActiveRecord models)
    # ------------------------------------------------------------------

    LIVE_FACTORY_BOT_RUNTIME = <<~'RUBY'.freeze
      module FactoryBot
        class Definition
          attr_reader :name, :base_attrs, :traits

          def initialize(name)
            @name = name.to_sym
            @base_attrs = {}
            @traits = {}
          end

          def trait(trait_name, &block)
            tdef = Definition.new(trait_name)
            tdef.instance_eval(&block)
            @traits[trait_name.to_sym] = tdef.base_attrs
          end

          def method_missing(attr_name, *args, &block)
            if block
              @base_attrs[attr_name.to_sym] = block.call
            elsif args.length == 1
              @base_attrs[attr_name.to_sym] = args.first
            else
              super
            end
          end

          def respond_to_missing?(_name, _include_private = false)
            true
          end
        end

        class Registry
          def initialize
            @factories = {}
          end

          def factory(name, &block)
            defn = Definition.new(name)
            defn.instance_eval(&block)
            @factories[name.to_sym] = defn
          end

          def fetch(name)
            @factories.fetch(name.to_sym)
          end
        end

        def self.registry
          @registry ||= Registry.new
        end

        def self.define(&block)
          registry.instance_eval(&block)
        end

        def self.resolve_attributes(name, *traits, **overrides)
          defn = registry.fetch(name)
          attrs = defn.base_attrs.dup
          traits.each do |trait_name|
            t_attrs = defn.traits.fetch(trait_name.to_sym)
            attrs.merge!(t_attrs)
          end
          attrs.merge!(overrides)
        end

        def self.model_class_for(name)
          const_name = name.to_s.split("_").map(&:capitalize).join
          Object.const_get(const_name)
        end

        def self.create(name, *traits, **overrides)
          attrs = resolve_attributes(name, *traits, **overrides)
          model_class_for(name).create!(attrs)
        end

        def self.build(name, *traits, **overrides)
          attrs = resolve_attributes(name, *traits, **overrides)
          model_class_for(name).new(attrs)
        end
      end
    RUBY

    # ------------------------------------------------------------------
    # Live RSpec / ActiveRecord scenario sources
    # ------------------------------------------------------------------

    SCENARIO_1_FACTORY_LET_BANG_SOURCE = <<~RUBY.freeze
      # frozen_string_literal: true
      require "json"
      require "active_record"
      require "sqlite3"

      DB_PATH = ENV.fetch("W237_SQLITE_DB_PATH")
      OBS_PATH = ENV.fetch("W237_OBS_OUT")

      ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: DB_PATH)
      JOURNAL_MODE = ActiveRecord::Base.connection.select_value("PRAGMA journal_mode=WAL;").to_s.downcase

      ActiveRecord::Schema.define do
        self.verbose = false
        create_table :accounts, force: true do |t|
          t.string :tier, null: false
          t.string :status, null: false
          t.integer :balance, null: false
          t.integer :credit_limit, null: false
        end
      end

      class Account < ActiveRecord::Base
        validates :tier, :status, presence: true
        validates :balance, :credit_limit, numericality: { only_integer: true }
      end

      #{LIVE_FACTORY_BOT_RUNTIME}

      FactoryBot.define do
        factory :account do
          tier { "standard" }
          status { "active" }
          balance { 100 }
          credit_limit { 1000 }

          trait :vip do
            tier { "vip" }
            balance { 1000 }
            credit_limit { 5000 }
          end

          trait :suspended do
            status { "suspended" }
          end

          trait :high_limit do
            credit_limit { 20000 }
          end
        end
      end

      OBSERVATIONS = {}

      RSpec.configure do |config|
        config.after(:suite) do
          File.write(
            OBS_PATH,
            JSON.generate(
              "active_record_version" => ActiveRecord.version.to_s,
              "sqlite3_version" => SQLite3::VERSION.to_s,
              "journal_mode" => JOURNAL_MODE,
              "observations" => OBSERVATIONS
            ),
            encoding: "UTF-8"
          )
          ActiveRecord::Base.connection_pool.disconnect!
        end
      end

      RSpec.describe "FactoryBot traits, overrides, and let! persistence" do
        before(:each) do
          Account.delete_all
        end

        let!(:vip_account) { FactoryBot.create(:account, :vip, balance: 500) }
        let!(:suspended_high_limit) { FactoryBot.create(:account, :suspended, :high_limit) }
        let(:lazy_account) { FactoryBot.create(:account) }

        it "persists let! records prior to example body and applies override > trait > base precedence" do
          pre_example_count = Account.count
          vip_row = Account.find(vip_account.id)
          susp_row = Account.find(suspended_high_limit.id)

          OBSERVATIONS["pre_example_count"] = pre_example_count
          OBSERVATIONS["vip_account"] = {
            "id" => vip_row.id,
            "tier" => vip_row.tier,
            "status" => vip_row.status,
            "balance" => vip_row.balance,
            "credit_limit" => vip_row.credit_limit
          }
          OBSERVATIONS["suspended_high_limit"] = {
            "id" => susp_row.id,
            "tier" => susp_row.tier,
            "status" => susp_row.status,
            "balance" => susp_row.balance,
            "credit_limit" => susp_row.credit_limit
          }

          expect(pre_example_count).to eq(2)
          expect(vip_row.tier).to eq("vip")
          expect(vip_row.status).to eq("active")
          expect(vip_row.balance).to eq(500)
          expect(vip_row.credit_limit).to eq(5000)

          expect(susp_row.tier).to eq("standard")
          expect(susp_row.status).to eq("suspended")
          expect(susp_row.balance).to eq(100)
          expect(susp_row.credit_limit).to eq(20000)

          # Accessing lazy_account creates a third row only on demand
          expect(lazy_account.tier).to eq("standard")
          expect(Account.count).to eq(3)
          OBSERVATIONS["post_lazy_count"] = Account.count
        end
      end
    RUBY

    SCENARIO_2_BOUNDED_STUB_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true
      require "json"

      OBS_PATH = ENV.fetch("W237_OBS_OUT")

      class FxClient
        def rate_for(_currency)
          raise "network call not allowed in unit spec"
        end
      end

      class PriceConverter
        def initialize(fx_client)
          @fx_client = fx_client
        end

        def convert(currency, units)
          units * @fx_client.rate_for(currency)
        end
      end

      OBSERVATIONS = {}

      RSpec.configure do |config|
        config.after(:suite) do
          File.write(OBS_PATH, JSON.generate(OBSERVATIONS), encoding: "UTF-8")
        end
      end

      RSpec.describe PriceConverter do
        let(:fx_client) { FxClient.new }

        it "converts JPY amount conditionally under bounded stub assumption" do
          allow(fx_client).to receive(:rate_for).with(:jpy).and_return(150)
          converter = PriceConverter.new(fx_client)
          total = converter.convert(:jpy, 10)
          OBSERVATIONS["observed_rate"] = fx_client.rate_for(:jpy)
          OBSERVATIONS["observed_total"] = total
          expect(total).to eq(1500)
        end
      end
    RUBY

    SCENARIO_3_STUB_DRIFT_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true
      require "json"

      OBS_PATH = ENV.fetch("W237_OBS_OUT")

      class RealFxClient
        def rate_for(currency)
          case currency
          when :jpy then 160
          when :usd then 25
          else raise ArgumentError, "unknown currency"
          end
        end
      end

      class PriceConverter
        def initialize(fx_client)
          @fx_client = fx_client
        end

        def convert(currency, units)
          units * @fx_client.rate_for(currency)
        end
      end

      OBSERVATIONS = {}

      RSpec.configure do |config|
        config.after(:suite) do
          File.write(OBS_PATH, JSON.generate(OBSERVATIONS), encoding: "UTF-8")
        end
      end

      RSpec.describe "Stub vs real collaborator drift" do
        it "passes under stale bounded stub returning 150" do
          fx_client = RealFxClient.new
          allow(fx_client).to receive(:rate_for).with(:jpy).and_return(150)
          converter = PriceConverter.new(fx_client)
          stub_rate = fx_client.rate_for(:jpy)
          stub_total = converter.convert(:jpy, 10)
          OBSERVATIONS["stub_rate"] = stub_rate
          OBSERVATIONS["stub_total"] = stub_total
          expect(stub_total).to eq(1500)
        end

        it "fails against live real collaborator returning 160" do
          real_client = RealFxClient.new
          converter = PriceConverter.new(real_client)
          real_rate = real_client.rate_for(:jpy)
          real_total = converter.convert(:jpy, 10)
          OBSERVATIONS["real_rate"] = real_rate
          OBSERVATIONS["real_total"] = real_total
          expect(real_total).to eq(1500)
        end
      end
    RUBY

    SCENARIO_4_TRAIT_OVERRIDE_COLLISION_SOURCE = <<~RUBY.freeze
      # frozen_string_literal: true
      require "json"
      require "active_record"
      require "sqlite3"

      DB_PATH = ENV.fetch("W237_SQLITE_DB_PATH")
      OBS_PATH = ENV.fetch("W237_OBS_OUT")

      ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: DB_PATH)
      JOURNAL_MODE = ActiveRecord::Base.connection.select_value("PRAGMA journal_mode=WAL;").to_s.downcase

      ActiveRecord::Schema.define do
        self.verbose = false
        create_table :accounts, force: true do |t|
          t.string :tier, null: false
          t.string :status, null: false
          t.integer :balance, null: false
          t.integer :credit_limit, null: false
        end
      end

      class Account < ActiveRecord::Base
      end

      #{LIVE_FACTORY_BOT_RUNTIME}

      FactoryBot.define do
        factory :account do
          tier { "standard" }
          status { "active" }
          balance { 100 }
          credit_limit { 1000 }

          trait :vip do
            tier { "vip" }
            balance { 1000 }
            credit_limit { 5000 }
          end
        end
      end

      OBSERVATIONS = {}

      RSpec.configure do |config|
        config.after(:suite) do
          File.write(
            OBS_PATH,
            JSON.generate(
              "active_record_version" => ActiveRecord.version.to_s,
              "sqlite3_version" => SQLite3::VERSION.to_s,
              "journal_mode" => JOURNAL_MODE,
              "observations" => OBSERVATIONS
            ),
            encoding: "UTF-8"
          )
          ActiveRecord::Base.connection_pool.disconnect!
        end
      end

      RSpec.describe "Factory trait override collision counterexample" do
        before(:each) do
          Account.delete_all
        end

        let!(:vip_account) { FactoryBot.create(:account, :vip, balance: 500) }

        it "mistakenly expects the :vip trait balance 1000 despite call-site override balance: 500" do
          persisted = Account.find(vip_account.id)
          OBSERVATIONS["observed_balance"] = persisted.balance
          OBSERVATIONS["expected_trait_balance"] = 1000
          OBSERVATIONS["observed_tier"] = persisted.tier
          expect(persisted.balance).to eq(1000)
        end
      end
    RUBY

    SCENARIO_5_UNSAFE_STUB_FAIL_CLOSED_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: true

      RSpec.describe "Unsafe stub patterns must fail closed" do
        let(:dynamic_method) { :rate_for }
        let(:fx_client) { Object.new }

        it "uses allow_any_instance_of, receive_message_chain, and dynamic runtime stubbing" do
          allow_any_instance_of(FxClient).to receive(:rate_for).and_return(150)
          allow(fx_client).to receive_message_chain(:quotes, :latest, :jpy).and_return(150)
          allow(fx_client).to receive(dynamic_method).and_return(150)
          expect(true).to eq(true)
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
      dir = output_dir ? File.expand_path(output_dir.to_s) : Dir.mktmpdir("w237_factory_")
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

    # CLI entry point for tools/rspec_factory_stub_assumptions.rb.
    # Exits 0 on checked + proved, 1 on refuted/unknown/failed, 2 on bad args.
    def cli(argv)
      args = Array(argv)
      if args.length != 2
        warn "usage: ruby tools/rspec_factory_stub_assumptions.rb <scenario_json> <output_dir>"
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
      warn "rspec_factory_stub_assumptions: #{redact(error.message)}"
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
        "unconditional_proved" => false,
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
      File.binwrite(File.join(dir, "rspec_factory_stub_assumptions_result.json"), json)
      File.binwrite(File.join(dir, "result.json"), json)
    end

    # ------------------------------------------------------------------
    # Prism 2.1.0 Static AST Extraction:
    #   - FactoryBot.define / factory / trait / base attributes
    #   - FactoryBot.create / build calls with traits & overrides
    #   - let! vs let declarations
    #   - Bounded stub assumptions: allow(x).to receive(:m).with(a).and_return(v)
    #   - Unsafe stub fail-closed detection: allow_any_instance_of,
    #     receive_message_chain, dynamic runtime stubbing
    # ------------------------------------------------------------------

    def extract_factory_and_stub_ast(source)
      parsed = Prism.parse(source)
      unless parsed.success? && parsed.errors.empty?
        return {
          "status" => "unknown",
          "parse_errors" => parsed.errors.map(&:message),
          "factories" => {},
          "factory_calls" => [],
          "let_declarations" => [],
          "assumptions" => [],
          "unsafe_stub_sites" => ["parse_error"]
        }
      end

      root = parsed.value
      factories = {}
      factory_calls = []
      let_declarations = []
      assumptions = []
      unsafe_stub_sites = []

      collect_factory_definitions(root, factories)
      collect_let_declarations(root, factories, let_declarations)
      collect_factory_calls(root, factories, factory_calls)
      collect_stubs_and_unsafe_sites(root, assumptions, unsafe_stub_sites)

      {
        "status" => unsafe_stub_sites.empty? ? "extracted" : "unknown",
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "prism_version" => Prism::VERSION.to_s,
        "factories" => factories,
        "factory_calls" => factory_calls,
        "let_declarations" => let_declarations,
        "assumptions" => assumptions,
        "unsafe_stub_sites" => unsafe_stub_sites.uniq
      }
    end

    def collect_factory_definitions(node, factories)
      return unless node

      if node.is_a?(Prism::CallNode) && node.name == :define &&
         const_name(node.receiver) == "FactoryBot" && node.block.is_a?(Prism::BlockNode)
        block_statements(node.block).each do |stmt|
          next unless stmt.is_a?(Prism::CallNode) && stmt.name == :factory && stmt.block.is_a?(Prism::BlockNode)

          f_args = call_arguments(stmt)
          f_name = f_args.first && literal_name(f_args.first)
          next unless f_name

          base_attrs = {}
          traits = {}
          block_statements(stmt.block).each do |f_stmt|
            next unless f_stmt.is_a?(Prism::CallNode)

            if f_stmt.name == :trait && f_stmt.block.is_a?(Prism::BlockNode)
              t_args = call_arguments(f_stmt)
              t_name = t_args.first && literal_name(t_args.first)
              next unless t_name

              t_attrs = {}
              block_statements(f_stmt.block).each do |t_stmt|
                attr_k, attr_v = extract_factory_attr_stmt(t_stmt)
                t_attrs[attr_k] = attr_v if attr_k
              end
              traits[t_name] = t_attrs
            else
              attr_k, attr_v = extract_factory_attr_stmt(f_stmt)
              base_attrs[attr_k] = attr_v if attr_k
            end
          end

          factories[f_name] = {
            "base_attributes" => base_attrs,
            "traits" => traits
          }
        end
        return
      end

      node.compact_child_nodes.each { |child| collect_factory_definitions(child, factories) }
    end

    def extract_factory_attr_stmt(stmt)
      return [nil, nil] unless stmt.is_a?(Prism::CallNode) && stmt.receiver.nil?
      return [nil, nil] if %i[trait factory].include?(stmt.name)

      if stmt.block.is_a?(Prism::BlockNode)
        val = extract_simple_literal(stmt.block)
        return [stmt.name.to_s, val] unless val.nil?
      else
        args = call_arguments(stmt)
        if args.length == 1
          val = parse_literal_node(args.first)
          return [stmt.name.to_s, val] unless val.nil?
        end
      end
      [nil, nil]
    end

    def collect_let_declarations(node, factories, let_declarations)
      return unless node

      if node.is_a?(Prism::CallNode) && %i[let let!].include?(node.name) && node.receiver.nil?
        args = call_arguments(node)
        binding_name = args.first && literal_name(args.first)
        if binding_name
          fcall = nil
          if node.block.is_a?(Prism::BlockNode)
            walk_all_nodes(node.block) do |sub|
              next if fcall
              parsed_call = parse_factory_call_node(sub, factories)
              fcall = parsed_call if parsed_call
            end
          end
          let_declarations << {
            "kind" => node.name.to_s,
            "eager" => node.name == :let!,
            "name" => binding_name,
            "line" => node.location.start_line,
            "factory_call" => fcall
          }
        end
      end

      node.compact_child_nodes.each { |child| collect_let_declarations(child, factories, let_declarations) }
    end

    def collect_factory_calls(node, factories, factory_calls)
      return unless node

      parsed_call = parse_factory_call_node(node, factories)
      factory_calls << parsed_call if parsed_call

      node.compact_child_nodes.each { |child| collect_factory_calls(child, factories, factory_calls) }
    end

    def parse_factory_call_node(node, factories)
      return nil unless node.is_a?(Prism::CallNode)
      return nil unless %i[create build attributes_for].include?(node.name)
      return nil unless const_name(node.receiver) == "FactoryBot"

      args = call_arguments(node)
      return nil if args.empty?

      factory_name = literal_name(args.first)
      return nil unless factory_name

      traits = []
      overrides = {}

      args.drop(1).each do |arg|
        if arg.is_a?(Prism::KeywordHashNode) || arg.is_a?(Prism::HashNode)
          arg.elements.each do |assoc|
            next unless assoc.is_a?(Prism::AssocNode)

            k = literal_name(assoc.key)
            v = parse_literal_node(assoc.value)
            overrides[k] = v if k
          end
        else
          t = literal_name(arg)
          traits << t if t
        end
      end

      resolved, collisions = resolve_factory_attributes(factories, factory_name, traits, overrides)
      {
        "strategy" => node.name.to_s,
        "factory" => factory_name,
        "traits" => traits,
        "overrides" => overrides,
        "resolved_attributes" => resolved,
        "trait_override_collisions" => collisions,
        "line" => node.location.start_line
      }
    end

    def resolve_factory_attributes(factories, factory_name, traits, overrides)
      defn = factories[factory_name]
      return [{}, []] unless defn

      merged = defn["base_attributes"].dup
      trait_sources = {}
      traits.each do |t_name|
        t_attrs = defn.dig("traits", t_name)
        next unless t_attrs.is_a?(Hash)

        t_attrs.each do |k, v|
          merged[k] = v
          trait_sources[k] = { "trait" => t_name, "trait_value" => v }
        end
      end

      collisions = []
      overrides.each do |k, v|
        if trait_sources.key?(k) && trait_sources[k]["trait_value"] != v
          collisions << {
            "attribute" => k,
            "trait" => trait_sources[k]["trait"],
            "trait_value" => trait_sources[k]["trait_value"],
            "override_value" => v
          }
        end
        merged[k] = v
      end

      [merged, collisions]
    end

    def collect_stubs_and_unsafe_sites(node, assumptions, unsafe_stub_sites)
      return unless node

      if node.is_a?(Prism::CallNode)
        # Detect unsafe metaprogramming outside the embedded FactoryBot runtime helper
        if node.name == :allow_any_instance_of || node.name == :expect_any_instance_of
          args = call_arguments(node)
          cls = args.first ? (const_name(args.first) || args.first.slice) : "unknown"
          unsafe_stub_sites << "allow_any_instance_of:#{cls}"
        end

        if node.name == :receive_message_chain
          args = call_arguments(node)
          chain = args.map { |a| literal_name(a) || a.slice }.join(".")
          unsafe_stub_sites << "receive_message_chain:#{chain}"
        end

        # Inspect `allow(target).to <matcher_chain>`
        if node.name == :to && node.receiver.is_a?(Prism::CallNode)
          recv = node.receiver
          if recv.name == :allow
            target_args = call_arguments(recv)
            collaborator = target_args.first ? extract_target_name(target_args.first) : "unknown"
            matcher_node = call_arguments(node).first
            extract_bounded_stub_chain(collaborator, matcher_node, node.location.start_line, assumptions, unsafe_stub_sites)
          elsif recv.name == :allow_any_instance_of || recv.name == :expect_any_instance_of
            args = call_arguments(recv)
            cls = args.first ? (const_name(args.first) || args.first.slice) : "unknown"
            unsafe_stub_sites << "allow_any_instance_of:#{cls}"
          end
        end
      end

      node.compact_child_nodes.each { |child| collect_stubs_and_unsafe_sites(child, assumptions, unsafe_stub_sites) }
    end

    def extract_bounded_stub_chain(collaborator, matcher_node, line, assumptions, unsafe_stub_sites)
      return unless matcher_node.is_a?(Prism::CallNode)

      chain = []
      cur = matcher_node
      while cur.is_a?(Prism::CallNode)
        chain.unshift(cur)
        cur = cur.receiver
      end

      root_call = chain.first
      return unless root_call

      if root_call.name == :receive_message_chain
        args = call_arguments(root_call)
        desc = args.map { |a| literal_name(a) || a.slice }.join(".")
        unsafe_stub_sites << "receive_message_chain:#{desc}"
        return
      end

      return unless root_call.name == :receive

      # Check method name is static literal
      recv_args = call_arguments(root_call)
      method_name = recv_args.first && literal_name(recv_args.first)
      if method_name.nil?
        expr_tag = recv_args.first ? recv_args.first.slice : "missing"
        unsafe_stub_sites << "dynamic_runtime_stub:non_literal_method:#{expr_tag}"
        return
      end

      # Dynamic block stubbing is not bounded
      if chain.any? { |c| c.block }
        unsafe_stub_sites << "dynamic_runtime_stub:block_stub:#{method_name}"
        return
      end

      arg_pred = { "kind" => "any" }
      has_return = false
      return_val = nil

      chain.drop(1).each do |step|
        case step.name
        when :with
          w_args = call_arguments(step)
          if w_args.length == 1
            lit = parse_literal_with_kind(w_args.first)
            if lit
              arg_pred = { "kind" => "eq", "value_kind" => lit["kind"], "value" => lit["value"] }
            else
              unsafe_stub_sites << "dynamic_runtime_stub:non_literal_with:#{method_name}"
              return
            end
          else
            unsafe_stub_sites << "dynamic_runtime_stub:multi_arg_with:#{method_name}"
            return
          end
        when :and_return
          r_args = call_arguments(step)
          if r_args.length == 1
            lit = parse_literal_with_kind(r_args.first)
            if lit
              has_return = true
              return_val = lit["value"]
            else
              unsafe_stub_sites << "dynamic_runtime_stub:non_literal_return:#{method_name}"
              return
            end
          else
            unsafe_stub_sites << "dynamic_runtime_stub:multi_return:#{method_name}"
            return
          end
        else
          unsafe_stub_sites << "dynamic_runtime_stub:unsupported_chain_#{step.name}"
          return
        end
      end

      unless has_return
        unsafe_stub_sites << "dynamic_runtime_stub:missing_and_return:#{method_name}"
        return
      end

      assumptions << {
        "collaborator" => collaborator,
        "method" => method_name,
        "arg_pred" => arg_pred,
        "return_value" => return_val,
        "formal_form" => "AssumedContract -> Property",
        "unconditional_proved" => false,
        "line" => line
      }
    end

    def extract_target_name(node)
      case node
      when Prism::LocalVariableReadNode then node.name.to_s
      when Prism::CallNode then node.name.to_s
      when Prism::ConstantReadNode then node.name.to_s
      when Prism::ConstantPathNode then node.slice
      else node.slice
      end
    end

    def const_name(node)
      case node
      when Prism::ConstantReadNode then node.name.to_s
      when Prism::ConstantPathNode then node.slice
      else nil
      end
    end

    def extract_simple_literal(block)
      stmts = block_statements(block)
      return nil unless stmts.length == 1

      parse_literal_node(stmts.first)
    end

    def parse_literal_with_kind(node)
      case node
      when Prism::IntegerNode then { "kind" => "int", "value" => node.value }
      when Prism::StringNode then { "kind" => "str", "value" => node.unescaped }
      when Prism::SymbolNode then { "kind" => "sym", "value" => node.unescaped }
      when Prism::TrueNode then { "kind" => "bool", "value" => true }
      when Prism::FalseNode then { "kind" => "bool", "value" => false }
      when Prism::NilNode then { "kind" => "nil", "value" => nil }
      else nil
      end
    end

    def parse_literal_node(node)
      info = parse_literal_with_kind(node)
      info ? info["value"] : nil
    end

    def literal_name(node)
      case node
      when Prism::StringNode then node.unescaped
      when Prism::SymbolNode then node.unescaped
      else nil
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
      Dir.mktmpdir("w237_rspec_run_") do |run_dir|
        spec_path = File.join(run_dir, spec_filename)
        trace_path = File.join(run_dir, "trace.jsonl")
        formatter_path = File.join(run_dir, "w237_trace_formatter.rb")
        options_path = File.join(run_dir, "empty_rspec_options")

        File.binwrite(spec_path, spec_source)
        File.binwrite(options_path, "")
        File.binwrite(formatter_path, trace_formatter_source)

        env = {
          "W237_RSPEC_TRACE_OUT" => trace_path,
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
          "rspec_mocks_version" => summary["rspec_mocks_version"],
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

        class W237RspecTraceFormatter
          RSpec::Core::Formatters.register self,
            :example_passed, :example_failed, :example_pending, :example_skipped, :close

          def initialize(_output)
            @path = ENV.fetch("W237_RSPEC_TRACE_OUT")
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
              "rspec_expectations_version" => defined?(RSpec::Expectations::Version::STRING) ? RSpec::Expectations::Version::STRING : nil,
              "rspec_mocks_version" => defined?(RSpec::Mocks::Version::STRING) ? RSpec::Mocks::Version::STRING : nil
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

    # ------------------------------------------------------------------
    # Live Scenarios (1 through 5)
    # ------------------------------------------------------------------

    def run_live_scenario(scenario, document, dir)
      case scenario
      when "factory_traits_and_let_bang_extraction"
        scenario_1_factory_traits_and_let_bang(document, dir)
      when "bounded_stub_extracted_as_explicit_assumption"
        scenario_2_bounded_stub_explicit_assumption(document, dir)
      when "stub_vs_real_collaborator_drift_counterexample"
        scenario_3_stub_vs_real_drift_counterexample(document, dir)
      when "factory_trait_override_collision_counterexample"
        scenario_4_factory_trait_override_collision(document, dir)
      when "any_instance_and_message_chain_fail_closed"
        scenario_5_unsafe_stub_fail_closed(document, dir)
      else
        raise ArgumentError, "unsupported scenario"
      end
    end

    # Scenario 1: FactoryBot traits + call-site override + let! eager ActiveRecord SQLite WAL
    def scenario_1_factory_traits_and_let_bang(_document, _dir)
      ast = extract_factory_and_stub_ast(SCENARIO_1_FACTORY_LET_BANG_SOURCE)
      db_dir = Dir.mktmpdir("w237_s1_sqlite_")
      db_path = File.join(db_dir, "accounts_s1.sqlite3")
      obs_path = File.join(db_dir, "s1_obs.json")
      obs_payload = {}
      rspec = nil
      begin
        rspec = run_rspec_isolated(
          SCENARIO_1_FACTORY_LET_BANG_SOURCE,
          spec_filename: "factory_let_bang_spec.rb",
          extra_env: {
            "W237_SQLITE_DB_PATH" => db_path,
            "W237_OBS_OUT" => obs_path
          }
        )
        obs_payload = File.file?(obs_path) ? JSON.parse(File.read(obs_path, encoding: "UTF-8")) : {}
      ensure
        FileUtils.rm_rf(db_dir) if db_dir && File.directory?(db_dir)
      end

      cleaned_up = !File.exist?(db_path) &&
                   !File.exist?("#{db_path}-wal") &&
                   !File.exist?("#{db_path}-shm") &&
                   !File.directory?(db_dir)

      obs = obs_payload["observations"] || {}
      vip_obs = obs["vip_account"] || {}
      susp_obs = obs["suspended_high_limit"] || {}

      eager_lets = ast["let_declarations"].select { |d| d["eager"] == true }
      lazy_lets = ast["let_declarations"].select { |d| d["eager"] == false }
      vip_call = ast["factory_calls"].find { |c| c["traits"] == ["vip"] && c.dig("overrides", "balance") == 500 }

      ast_matches_runtime =
        !vip_call.nil? &&
        vip_call.dig("resolved_attributes", "tier") == vip_obs["tier"] &&
        vip_call.dig("resolved_attributes", "status") == vip_obs["status"] &&
        vip_call.dig("resolved_attributes", "balance") == vip_obs["balance"] &&
        vip_call.dig("resolved_attributes", "credit_limit") == vip_obs["credit_limit"] &&
        vip_obs["tier"] == "vip" &&
        vip_obs["status"] == "active" &&
        vip_obs["balance"] == 500 &&
        vip_obs["credit_limit"] == 5000 &&
        susp_obs["tier"] == "standard" &&
        susp_obs["status"] == "suspended" &&
        susp_obs["balance"] == 100 &&
        susp_obs["credit_limit"] == 20000

      let_bang_verified =
        eager_lets.length == 2 &&
        lazy_lets.length == 1 &&
        obs["pre_example_count"] == 2 &&
        obs["post_lazy_count"] == 3

      all_ok =
        ast["status"] == "extracted" &&
        obs_payload["journal_mode"] == "wal" &&
        rspec["exit_code"] == 0 &&
        rspec["passed_count"] == 1 &&
        rspec["failed_count"] == 0 &&
        ast_matches_runtime &&
        let_bang_verified &&
        cleaned_up

      {
        "initial_status" => all_ok ? "checked" : "unknown",
        "ast" => ast,
        "rspec" => rspec,
        "assumptions" => ast["assumptions"],
        "unconditional_proved" => false,
        "factory_verification" => {
          "journal_mode" => obs_payload["journal_mode"],
          "pre_example_let_bang_count" => obs["pre_example_count"],
          "post_lazy_let_count" => obs["post_lazy_count"],
          "vip_account_observed" => vip_obs,
          "suspended_high_limit_observed" => susp_obs,
          "ast_matches_runtime" => ast_matches_runtime,
          "let_bang_verified" => let_bang_verified,
          "sqlite_wal_cleaned_up" => cleaned_up
        },
        "reason" => (all_ok ? nil : "factory_or_let_bang_verification_mismatch"),
        "runtime" => runtime_info(
          "rspec_core_version" => rspec["rspec_core_version"],
          "rspec_expectations_version" => rspec["rspec_expectations_version"],
          "rspec_mocks_version" => rspec["rspec_mocks_version"],
          "active_record_version" => obs_payload["active_record_version"],
          "sqlite3_version" => obs_payload["sqlite3_version"]
        )
      }
    end

    # Scenario 2: Bounded stub extracted as explicit formal assumption (never unconditional)
    def scenario_2_bounded_stub_explicit_assumption(_document, dir)
      ast = extract_factory_and_stub_ast(SCENARIO_2_BOUNDED_STUB_SOURCE)
      obs_path = File.join(dir, "s2_obs.json")
      rspec = run_rspec_isolated(
        SCENARIO_2_BOUNDED_STUB_SOURCE,
        spec_filename: "bounded_stub_spec.rb",
        extra_env: { "W237_OBS_OUT" => obs_path }
      )
      obs = File.file?(obs_path) ? JSON.parse(File.read(obs_path, encoding: "UTF-8")) : {}
      FileUtils.rm_f(obs_path)

      assumptions = Array(ast["assumptions"])
      fx_stub = assumptions.find do |a|
        a["collaborator"] == "fx_client" &&
          a["method"] == "rate_for" &&
          a.dig("arg_pred", "kind") == "eq" &&
          a.dig("arg_pred", "value") == "jpy" &&
          a["return_value"] == 150
      end

      all_ok =
        ast["status"] == "extracted" &&
        !fx_stub.nil? &&
        assumptions.length == 1 &&
        rspec["exit_code"] == 0 &&
        rspec["passed_count"] == 1 &&
        rspec["failed_count"] == 0 &&
        obs["observed_rate"] == 150 &&
        obs["observed_total"] == 1500

      {
        "initial_status" => all_ok ? "checked" : "unknown",
        "ast" => ast,
        "rspec" => rspec,
        "assumptions" => assumptions,
        "assumptions_count" => assumptions.length,
        "conditional_on_assumptions" => true,
        "unconditional_proved" => false,
        "stub_verification" => {
          "observed_rate" => obs["observed_rate"],
          "observed_total" => obs["observed_total"],
          "formal_contract_shape" => "AssumedContract -> Property",
          "unconditional_proved" => false,
          "verified" => all_ok
        },
        "reason" => (all_ok ? nil : "bounded_stub_extraction_failed"),
        "runtime" => runtime_info(
          "rspec_core_version" => rspec["rspec_core_version"],
          "rspec_expectations_version" => rspec["rspec_expectations_version"],
          "rspec_mocks_version" => rspec["rspec_mocks_version"]
        )
      }
    end

    # Scenario 3: Stubbed collaborator (150) vs live real collaborator (160) drift counterexample
    def scenario_3_stub_vs_real_drift_counterexample(_document, dir)
      ast = extract_factory_and_stub_ast(SCENARIO_3_STUB_DRIFT_SOURCE)
      obs_path = File.join(dir, "s3_obs.json")
      rspec = run_rspec_isolated(
        SCENARIO_3_STUB_DRIFT_SOURCE,
        spec_filename: "stub_drift_spec.rb",
        extra_env: { "W237_OBS_OUT" => obs_path }
      )
      obs = File.file?(obs_path) ? JSON.parse(File.read(obs_path, encoding: "UTF-8")) : {}
      FileUtils.rm_f(obs_path)

      events = Array(rspec["events"])
      stub_ev = events[0]
      real_ev = events[1]

      reproduced =
        ast["status"] == "extracted" &&
        ast["assumptions"].length == 1 &&
        rspec["exit_code"] == 1 &&
        rspec["passed_count"] == 1 &&
        rspec["failed_count"] == 1 &&
        stub_ev && stub_ev["passed"] == true &&
        real_ev && real_ev["passed"] == false &&
        obs["stub_rate"] == 150 &&
        obs["real_rate"] == 160 &&
        obs["stub_total"] == 1500 &&
        obs["real_total"] == 1600

      {
        "initial_status" => reproduced ? "refuted" : "unknown",
        "ast" => ast,
        "rspec" => rspec,
        "assumptions" => ast["assumptions"],
        "unconditional_proved" => false,
        "stub_drift_counterexample" => {
          "collaborator" => "fx_client",
          "method" => "rate_for",
          "currency" => "jpy",
          "units" => 10,
          "stub_rate" => obs["stub_rate"],
          "real_rate" => obs["real_rate"],
          "stub_total" => obs["stub_total"],
          "real_total" => obs["real_total"],
          "stub_example_passed" => stub_ev && stub_ev["passed"],
          "real_example_passed" => real_ev && real_ev["passed"],
          "reproduced" => reproduced
        },
        "counterexample_reproduced" => reproduced,
        "fail_closed" => false,
        "reason" => (reproduced ? "stub_vs_real_collaborator_drift_150_vs_160" : "counterexample_not_reproduced"),
        "runtime" => runtime_info(
          "rspec_core_version" => rspec["rspec_core_version"],
          "rspec_expectations_version" => rspec["rspec_expectations_version"],
          "rspec_mocks_version" => rspec["rspec_mocks_version"]
        )
      }
    end

    # Scenario 4: Factory trait-override collision counterexample
    def scenario_4_factory_trait_override_collision(_document, _dir)
      ast = extract_factory_and_stub_ast(SCENARIO_4_TRAIT_OVERRIDE_COLLISION_SOURCE)
      db_dir = Dir.mktmpdir("w237_s4_sqlite_")
      db_path = File.join(db_dir, "accounts_s4.sqlite3")
      obs_path = File.join(db_dir, "s4_obs.json")
      obs_payload = {}
      rspec = nil
      begin
        rspec = run_rspec_isolated(
          SCENARIO_4_TRAIT_OVERRIDE_COLLISION_SOURCE,
          spec_filename: "trait_override_collision_spec.rb",
          extra_env: {
            "W237_SQLITE_DB_PATH" => db_path,
            "W237_OBS_OUT" => obs_path
          }
        )
        obs_payload = File.file?(obs_path) ? JSON.parse(File.read(obs_path, encoding: "UTF-8")) : {}
      ensure
        FileUtils.rm_rf(db_dir) if db_dir && File.directory?(db_dir)
      end

      cleaned_up = !File.exist?(db_path) &&
                   !File.exist?("#{db_path}-wal") &&
                   !File.exist?("#{db_path}-shm") &&
                   !File.directory?(db_dir)

      obs = obs_payload["observations"] || {}
      fcall = ast["factory_calls"].first || {}
      collisions = Array(fcall["trait_override_collisions"])
      bal_collision = collisions.find do |c|
        c["attribute"] == "balance" &&
          c["trait"] == "vip" &&
          c["trait_value"] == 1000 &&
          c["override_value"] == 500
      end

      reproduced =
        ast["status"] == "extracted" &&
        !bal_collision.nil? &&
        obs_payload["journal_mode"] == "wal" &&
        rspec["exit_code"] == 1 &&
        rspec["passed_count"] == 0 &&
        rspec["failed_count"] == 1 &&
        obs["observed_balance"] == 500 &&
        obs["expected_trait_balance"] == 1000 &&
        cleaned_up

      {
        "initial_status" => reproduced ? "refuted" : "unknown",
        "ast" => ast,
        "rspec" => rspec,
        "assumptions" => [],
        "unconditional_proved" => false,
        "trait_override_collision_counterexample" => {
          "journal_mode" => obs_payload["journal_mode"],
          "attribute" => "balance",
          "trait" => "vip",
          "trait_value" => 1000,
          "override_value" => 500,
          "observed_persisted_balance" => obs["observed_balance"],
          "expected_trait_balance" => obs["expected_trait_balance"],
          "collisions_detected" => collisions,
          "sqlite_wal_cleaned_up" => cleaned_up,
          "reproduced" => reproduced
        },
        "counterexample_reproduced" => reproduced,
        "fail_closed" => false,
        "reason" => (reproduced ? "factory_trait_override_collision_balance_500_vs_1000" : "counterexample_not_reproduced"),
        "runtime" => runtime_info(
          "rspec_core_version" => rspec["rspec_core_version"],
          "rspec_expectations_version" => rspec["rspec_expectations_version"],
          "rspec_mocks_version" => rspec["rspec_mocks_version"],
          "active_record_version" => obs_payload["active_record_version"],
          "sqlite3_version" => obs_payload["sqlite3_version"]
        )
      }
    end

    # Scenario 5: Fail-closed unknown on allow_any_instance_of, receive_message_chain, and dynamic stubbing
    def scenario_5_unsafe_stub_fail_closed(_document, _dir)
      ast = extract_factory_and_stub_ast(SCENARIO_5_UNSAFE_STUB_FAIL_CLOSED_SOURCE)
      sites = Array(ast["unsafe_stub_sites"])
      has_any_instance = sites.any? { |s| s.start_with?("allow_any_instance_of:") }
      has_msg_chain = sites.any? { |s| s.start_with?("receive_message_chain:") }
      has_dynamic_stub = sites.any? { |s| s.start_with?("dynamic_runtime_stub:") }

      {
        "initial_status" => "unknown",
        "fail_closed" => true,
        "ast" => ast,
        "assumptions" => [],
        "unconditional_proved" => false,
        "unsafe_stub_detection" => {
          "detected_sites" => sites,
          "allow_any_instance_of_detected" => has_any_instance,
          "receive_message_chain_detected" => has_msg_chain,
          "dynamic_runtime_stub_detected" => has_dynamic_stub,
          "unsafe_spec_executed" => false,
          "status" => "unknown"
        },
        "reason" => "allow_any_instance_of_receive_message_chain_and_dynamic_stub_fail_closed",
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
        "unconditional_proved" => false,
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

      if result["scenario"] == "any_instance_and_message_chain_fail_closed"
        result["status"] = "unknown"
        result["fail_closed"] = true
      end

      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["verify_outcome"] = outcome_for_status(result["status"])
      result["proved"] = cert_status == "proved"
      result["model_status"] = result["status"]
      result["unconditional_proved"] = false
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

    def certificate_source(scenario, result)
      body =
        case scenario
        when "factory_traits_and_let_bang_extraction"
          lean_cert_s1_factory_let_bang(result)
        when "bounded_stub_extracted_as_explicit_assumption"
          lean_cert_s2_bounded_stub(result)
        when "stub_vs_real_collaborator_drift_counterexample"
          lean_cert_s3_stub_drift(result)
        when "factory_trait_override_collision_counterexample"
          lean_cert_s4_trait_override_collision(result)
        when "any_instance_and_message_chain_fail_closed"
          lean_cert_s5_unsafe_stub_fail_closed(result)
        else
          raise ArgumentError, "unsupported scenario"
        end
      "import #{LEAN_MODULE}\n\nopen RspecFactoryStubAssumptions\n\n#{body.rstrip}\n"
    end

    def lean_cert_s1_factory_let_bang(_result)
      <<~LEAN
        def concreteVipTraitAttrs : AttrMap := [
          ("tier", AttrVal.str "vip"),
          ("balance", AttrVal.int 1000),
          ("credit_limit", AttrVal.int 5000)
        ]

        def concreteVipOverrides : AttrMap := [
          ("balance", AttrVal.int 500)
        ]

        def concreteVipLetBang : LetDecl := {
          kind := LetKind.eagerBang
          bindingName := "vip_account"
          factoryName := "account"
          traits := ["vip"]
          overrides := concreteVipOverrides
        }

        def concreteLazyLet : LetDecl := {
          kind := LetKind.lazy
          bindingName := "lazy_account"
          factoryName := "account"
          traits := []
          overrides := []
        }

        theorem concreteFactoryTraitsAndLetBangExtraction :
            Exists (fun merged =>
              instantiateFactory accountFactory ["vip"] concreteVipOverrides = some merged /\\
              lookupAttr "balance" merged = some (AttrVal.int 500) /\\
              lookupAttr "tier" merged = some (AttrVal.str "vip") /\\
              lookupAttr "status" merged = some (AttrVal.str "active") /\\
              lookupAttr "credit_limit" merged = some (AttrVal.int 5000) /\\
              Exists (fun preState =>
                runSetupPhase [accountFactory] [concreteVipLetBang] emptySetupState = some preState /\\
                preState.records.length = 1 /\\
                runExampleLifecycle [accountFactory] [concreteVipLetBang] "example_body" emptySetupState =
                  some { preState with trace := ["let!:vip_account", "example_body"] } /\\
                runSetupPhase [accountFactory] [concreteLazyLet] emptySetupState = some emptySetupState)) := by
          have hBal := factory_trait_and_override_precedence_exact
            accountFactory "vip" concreteVipTraitAttrs concreteVipOverrides rfl "balance"
          have hTier := factory_trait_and_override_precedence_exact
            accountFactory "vip" concreteVipTraitAttrs concreteVipOverrides rfl "tier"
          have hStatus := factory_trait_and_override_precedence_exact
            accountFactory "vip" concreteVipTraitAttrs concreteVipOverrides rfl "status"
          have hLimit := factory_trait_and_override_precedence_exact
            accountFactory "vip" concreteVipTraitAttrs concreteVipOverrides rfl "credit_limit"
          cases hBal with
          | intro merged hBalBody =>
            cases hTier with
            | intro mergedT hTierBody =>
              cases hStatus with
              | intro mergedS hStatusBody =>
                cases hLimit with
                | intro mergedL hLimitBody =>
                  have hInst := hBalBody.1
                  have hEqT : mergedT = merged := Option.some.inj (hTierBody.1.symm.trans hInst)
                  have hEqS : mergedS = merged := Option.some.inj (hStatusBody.1.symm.trans hInst)
                  have hEqL : mergedL = merged := Option.some.inj (hLimitBody.1.symm.trans hInst)
                  rw [hEqT] at hTierBody
                  rw [hEqS] at hStatusBody
                  rw [hEqL] at hLimitBody
                  have hLet := let_bang_persists_record_before_example
                    [accountFactory] accountFactory concreteVipLetBang concreteLazyLet
                    merged "example_body" emptySetupState rfl rfl rfl hInst
                  cases hLet with
                  | intro preState hLetBody =>
                    refine Exists.intro merged ?_
                    refine And.intro hInst (And.intro (hBalBody.2.2.1 (AttrVal.int 500) rfl) ?_)
                    refine And.intro (hTierBody.2.2.2.1 (AttrVal.str "vip") rfl rfl) ?_
                    refine And.intro (hStatusBody.2.2.2.2 rfl rfl) ?_
                    refine And.intro (hLimitBody.2.2.2.1 (AttrVal.int 5000) rfl rfl) ?_
                    exact Exists.intro preState
                      (And.intro hLetBody.1 (And.intro hLetBody.2.1 (And.intro hLetBody.2.2.2.1 hLetBody.2.2.2.2)))
      LEAN
    end

    def lean_cert_s2_bounded_stub(_result)
      <<~LEAN
        def concreteFxJpyStub : StubAssumption := {
          collaborator := "fx_client"
          methodName := "rate_for"
          argPred := ArgPred.eqVal (AttrVal.sym "jpy")
          returnVal := AttrVal.int 150
        }

        theorem concreteBoundedStubExtractedAsExplicitAssumption :
            (forall env : CollaboratorEnv,
              AssumedContract [concreteFxJpyStub] env ->
              convertAmountWithCollaborator env "fx_client" "rate_for" (AttrVal.sym "jpy") 10 =
                some 1500) /\\
            Not (forall env : CollaboratorEnv,
              convertAmountWithCollaborator env "fx_client" "rate_for" (AttrVal.sym "jpy") 10 =
                some 1500) /\\
            (classifyStubSite (StubSiteKind.boundedStub concreteFxJpyStub)).unconditionalProved = false := by
          have hCond :
              forall env : CollaboratorEnv,
                AssumedContract [concreteFxJpyStub] env ->
                convertAmountWithCollaborator env "fx_client" "rate_for" (AttrVal.sym "jpy") 10 =
                  some 1500 := by
            intro env hContract
            have hStep := bounded_stub_yields_conditional_assumed_property
              [concreteFxJpyStub] concreteFxJpyStub (AttrVal.sym "jpy") 150 10
              (Or.inl rfl) rfl rfl env hContract
            exact hStep.2
          have hNotUncond :=
            (stub_assumption_does_not_imply_unconditional_truth
              concreteFxJpyStub (AttrVal.sym "jpy") 150 160 10
              rfl rfl (by decide) (by decide)).2.2
          have hFlag :=
            (any_instance_or_message_chain_mock_fails_closed
              "FxClient" "rate_for" "dynamic" []
              (StubSiteKind.boundedStub concreteFxJpyStub)).2.2.2.1
          exact And.intro hCond (And.intro hNotUncond hFlag)
      LEAN
    end

    def lean_cert_s3_stub_drift(_result)
      <<~LEAN
        def concreteFxStubEnv : CollaboratorEnv :=
          singleCallEnv "fx_client" "rate_for" (AttrVal.sym "jpy") (AttrVal.int 150)

        def concreteFxRealEnv : CollaboratorEnv :=
          singleCallEnv "fx_client" "rate_for" (AttrVal.sym "jpy") (AttrVal.int 160)

        theorem concreteStubVsRealCollaboratorDriftCounterexample :
            convertAmountWithCollaborator pricingStubEnv "pricing_service" "rate_for"
              (AttrVal.sym "usd") 10 = some 100 /\\
            convertAmountWithCollaborator pricingRealEnv "pricing_service" "rate_for"
              (AttrVal.sym "usd") 10 = some 250 /\\
            stubDriftVerdict pricingStubEnv pricingRealEnv "pricing_service" "rate_for"
              (AttrVal.sym "usd") 10 100 = VerifyStatus.refuted /\\
            stubDriftVerdict concreteFxStubEnv concreteFxRealEnv "fx_client" "rate_for"
              (AttrVal.sym "jpy") 10 1500 = VerifyStatus.refuted := by
          have h := stub_vs_real_collaborator_divergence_counterexample
            "fx_client" "rate_for" (AttrVal.sym "jpy") 150 160 10 (by decide) (by decide)
          exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2))
      LEAN
    end

    def lean_cert_s4_trait_override_collision(_result)
      <<~LEAN
        def concreteCollisionVipTrait : AttrMap := [
          ("tier", AttrVal.str "vip"),
          ("balance", AttrVal.int 1000),
          ("credit_limit", AttrVal.int 5000)
        ]

        def concreteCollisionOverrides : AttrMap := [
          ("balance", AttrVal.int 500)
        ]

        theorem concreteFactoryTraitOverrideCollisionCounterexample :
            factoryExpectationStatus accountFactory ["vip"] concreteCollisionOverrides
              "balance" (AttrVal.int 1000) = VerifyStatus.refuted /\\
            factoryExpectationStatus accountFactory ["vip"] concreteCollisionOverrides
              "balance" (AttrVal.int 500) = VerifyStatus.checked /\\
            Exists (fun merged =>
              instantiateFactory accountFactory ["vip"] concreteCollisionOverrides = some merged /\\
              lookupAttr "balance" merged = some (AttrVal.int 500)) := by
          have hPrec := factory_trait_and_override_precedence_exact
            accountFactory "vip" concreteCollisionVipTrait concreteCollisionOverrides rfl "balance"
          cases hPrec with
          | intro merged hPrecBody =>
            have hInst := hPrecBody.1
            have hVal : lookupAttr "balance" merged = some (AttrVal.int 500) :=
              hPrecBody.2.2.1 (AttrVal.int 500) rfl
            have hRef :
                factoryExpectationStatus accountFactory ["vip"] concreteCollisionOverrides
                  "balance" (AttrVal.int 1000) = VerifyStatus.refuted := by
              simp [factoryExpectationStatus, hInst, hVal]
              decide
            have hChk :
                factoryExpectationStatus accountFactory ["vip"] concreteCollisionOverrides
                  "balance" (AttrVal.int 500) = VerifyStatus.checked := by
              simp [factoryExpectationStatus, hInst, hVal]
              decide
            exact And.intro hRef (And.intro hChk (Exists.intro merged (And.intro hInst hVal)))
      LEAN
    end

    def lean_cert_s5_unsafe_stub_fail_closed(_result)
      <<~LEAN
        theorem concreteAnyInstanceAndMessageChainFailClosed :
            classifyStubSite (StubSiteKind.allowAnyInstanceOf "FxClient" "rate_for") = {
              status := VerifyStatus.unknown
              assumptions := none
              unconditionalProved := false
              normativeApproved := false
            } /\\
            classifyStubSite (StubSiteKind.receiveMessageChain ["quotes", "latest", "jpy"]) = {
              status := VerifyStatus.unknown
              assumptions := none
              unconditionalProved := false
              normativeApproved := false
            } /\\
            classifyStubSite (StubSiteKind.dynamicRuntimeStub "dynamic_method") = {
              status := VerifyStatus.unknown
              assumptions := none
              unconditionalProved := false
              normativeApproved := false
            } := by
          have h := any_instance_or_message_chain_mock_fails_closed
            "FxClient" "rate_for" "dynamic_method" ["quotes", "latest", "jpy"]
            (StubSiteKind.allowAnyInstanceOf "FxClient" "rate_for")
          exact And.intro h.1 (And.intro h.2.1 h.2.2.1)
      LEAN
    end
  end
end
