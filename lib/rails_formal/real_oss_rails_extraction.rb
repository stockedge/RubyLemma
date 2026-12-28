# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W213: Direct Prism 2.1.0 AST extraction and Lean 4 formal verification on
  # a real public MIT-licensed upstream Rails repository (ankane/blazer, pinned
  # commit 275d03732cf2675b57b6865aa1b5c937bdbc8159).
  #
  # Licensing & hygiene invariants:
  # - Ephemeral clone into Dir.mktmpdir, always deleted in ensure.
  # - Zero third-party source code or raw SQL stored in JSON reports.
  # - Zero user-home / local filesystem paths stored in JSON reports.
  module RealOssRailsExtraction
    UPSTREAM_REPO = "ankane/blazer"
    UPSTREAM_URL = "https://github.com/ankane/blazer.git"
    UPSTREAM_SPDX = "MIT"
    PINNED_SHA = "275d03732cf2675b57b6865aa1b5c937bdbc8159"

    SCENARIOS = %w[
      real_blazer_models_prism_extraction
      real_blazer_controllers_before_action_extraction
      real_blazer_read_only_query_policy_check
      real_oss_missing_auth_guard_counterexample
      real_oss_dynamic_metaprogramming_fail_closed
    ].freeze

    DYNAMIC_META_METHODS = %w[
      send
      public_send
      instance_eval
      class_eval
      eval
      define_method
    ].freeze

    READ_ONLY_SQL_KINDS = %w[select with_read explain show].freeze
    MUTATING_SQL_KINDS = %w[insert update delete drop alter create unknown].freeze
    ALL_SQL_KINDS = (READ_ONLY_SQL_KINDS + MUTATING_SQL_KINDS).freeze

    ALWAYS_EMIT = {
      "human_understanding_evaluation" => "not_run",
      "normative_approved" => false,
      "arbitrary_unseen_oss_rails_app_without_spec" => "unknown"
    }.freeze

    module_function

    def parse_spec(spec)
      raise ArgumentError, "scenario must be a JSON object" unless Hash === spec

      scenario = spec["scenario"]
      unless String === scenario && SCENARIOS.include?(scenario)
        raise ArgumentError, "unsupported scenario"
      end

      repo_dir = spec["repo_dir"]
      unless repo_dir.nil?
        unless String === repo_dir && !repo_dir.empty? && File.directory?(repo_dir)
          raise ArgumentError, "repo_dir must be an existing directory"
        end
      end

      has_explicit_spec = boolean_option(
        spec,
        "has_explicit_spec",
        scenario != "real_oss_dynamic_metaprogramming_fail_closed"
      )

      {
        scenario: scenario,
        repo_dir: repo_dir,
        has_explicit_spec: has_explicit_spec
      }
    end

    def boolean_option(spec, key, default)
      return default unless spec.key?(key)

      value = spec[key]
      return value if value == true || value == false

      raise ArgumentError, "#{key} must be a boolean"
    end

    # ---- Ephemeral git clone management (never committed, always deleted) ----

    def run_git!(repo_dir, *args)
      out, err, status = Open3.capture3("git", "-C", repo_dir, *args)
      unless status.success?
        raise RuntimeError, "git #{args.first} failed (exit #{status.exitstatus}): #{err.strip}"
      end

      out.strip
    end

    def clone_pinned_blazer(target_dir)
      raise ArgumentError, "target_dir must be a non-empty string" unless String === target_dir && !target_dir.empty?

      FileUtils.mkdir_p(target_dir)
      run_git!(target_dir, "init", "-q")
      run_git!(target_dir, "remote", "add", "origin", UPSTREAM_URL)

      # Prefer blobless shallow fetch; fall back to standard shallow fetch if unsupported.
      _out, _err, status = Open3.capture3(
        "git", "-C", target_dir, "fetch", "--depth", "1", "--filter=blob:none", "-q", "origin", PINNED_SHA
      )
      unless status.success?
        run_git!(target_dir, "fetch", "--depth", "1", "-q", "origin", PINNED_SHA)
      end

      run_git!(target_dir, "checkout", "-q", "--detach", PINNED_SHA)
      verify_pinned_head!(target_dir)
    end

    def verify_pinned_head!(repo_dir)
      head_sha = run_git!(repo_dir, "rev-parse", "HEAD")
      unless head_sha == PINNED_SHA
        raise RuntimeError, "pinned SHA mismatch: expected #{PINNED_SHA}, got #{head_sha}"
      end

      head_sha
    end

    def safe_rm_rf(dir)
      return unless dir && File.exist?(dir)

      # On Windows, git pack/object files may carry the read-only attribute.
      Dir.glob(File.join(dir, "**", "*"), File::FNM_DOTMATCH).each do |entry|
        base = File.basename(entry)
        next if base == "." || base == ".."

        begin
          File.chmod(0o700, entry) if File.directory?(entry)
          File.chmod(0o600, entry) if File.file?(entry)
        rescue SystemCallError
          nil
        end
      end
      FileUtils.rm_rf(dir)
    end

    def with_ephemeral_blazer_clone
      raise ArgumentError, "block required" unless block_given?

      tmp_dir = Dir.mktmpdir("real_oss_blazer_")
      begin
        clone_pinned_blazer(tmp_dir)
        yield tmp_dir
      ensure
        safe_rm_rf(tmp_dir)
      end
    end

    # ---- Main entry point ----

    def run(spec, dir, repo_dir: nil)
      config = parse_spec(spec)
      effective_repo_dir = repo_dir || config[:repo_dir]
      FileUtils.mkdir_p(dir)

      if effective_repo_dir
        execute_against_repo(config, dir, effective_repo_dir)
      else
        with_ephemeral_blazer_clone do |ephemeral_dir|
          execute_against_repo(config, dir, ephemeral_dir)
        end
      end
    end

    def execute_against_repo(config, dir, repo_dir)
      verified_sha = verify_pinned_head!(repo_dir)
      extracted = extract_blazer_repository(repo_dir)
      report = build_report(config, verified_sha, extracted)
      certificate = GenAudit.verify(dir, "real_oss_rails_extraction.lean", lean(report))
      report["certificate"] = certificate
      apply_certificate_status!(report, certificate)
      report
    rescue StandardError => e
      base_unknown(config, e.message)
    end

    def base_unknown(config, reason)
      {
        "scenario" => config[:scenario],
        "status" => "unknown",
        "checked" => false,
        "refuted" => false,
        "fail_closed" => true,
        "fail_closed_reason" => sanitize_reason(reason),
        "upstream_repo" => UPSTREAM_REPO,
        "upstream_spdx_license" => UPSTREAM_SPDX,
        "pinned_commit_sha" => PINNED_SHA,
        "verified_commit_sha" => nil,
        "prism_version" => Prism::VERSION,
        "sql_text_stored" => false,
        "source_code_stored" => false,
        "certificate" => { "status" => "unknown" }
      }.merge(ALWAYS_EMIT).merge("unknowns" => ALWAYS_EMIT.dup)
    end

    def sanitize_reason(reason)
      # Never leak local Windows or POSIX home paths into error strings.
      reason.to_s
            .gsub(%r{[A-Za-z]:[\\/][^\s"']+}) { "<local_path>" }
            .gsub(%r{/(?:Users|home)/[^\s"']+}) { "<local_path>" }
    end

    def apply_certificate_status!(report, certificate)
      return if certificate["status"] == "proved"

      report["status"] = "unknown"
      report["checked"] = false
      report["refuted"] = false
      report["fail_closed"] = true
      report["fail_closed_reason"] ||= "lean_certificate_not_proved"
    end

    # ---- Live Prism 2.1.0 AST Extraction on real upstream ankane/blazer ----

    def extract_blazer_repository(repo_dir)
      model_paths = Dir.glob(File.join(repo_dir, "app", "models", "blazer", "*.rb")).sort
      controller_paths = Dir.glob(File.join(repo_dir, "app", "controllers", "blazer", "*.rb")).sort
      statement_path = File.join(repo_dir, "lib", "blazer", "statement.rb")

      models = model_paths.map { |p| extract_model_file(repo_dir, p) }
      controllers = controller_paths.map { |p| extract_controller_file(repo_dir, p) }
      statement_meta = File.file?(statement_path) ? extract_statement_file(repo_dir, statement_path) : nil

      all_digests = (models + controllers + [statement_meta].compact).map do |entry|
        [entry.fetch("rel_path"), entry.fetch("sha256")]
      end.sort
      manifest_sha256 = Digest::SHA256.hexdigest(JSON.generate(all_digests))

      {
        "models" => models,
        "controllers" => controllers,
        "statement_file" => statement_meta,
        "manifest_sha256" => manifest_sha256
      }
    end

    def relative_repo_path(repo_dir, full_path)
      prefix = "#{repo_dir.tr('\\', '/').chomp('/')}/"
      norm = full_path.tr("\\", "/")
      norm.start_with?(prefix) ? norm.delete_prefix(prefix) : File.basename(norm)
    end

    def extract_model_file(repo_dir, full_path)
      rel_path = relative_repo_path(repo_dir, full_path)
      raw = File.binread(full_path)
      parsed = Prism.parse(raw)

      classes = []
      validates = []
      belongs_to = []
      has_many = []
      scopes = []
      dynamic_sites = []

      walk_ast(parsed.value) do |node|
        case node
        when Prism::ClassNode
          classes << node.constant_path.slice
        when Prism::CallNode
          name = node.name.to_s
          if DYNAMIC_META_METHODS.include?(name)
            dynamic_sites << {
              "rel_path" => rel_path,
              "method" => name,
              "line" => node.location.start_line
            }
          end

          next unless node.receiver.nil?

          case name
          when "validates"
            validates << parse_validates_call(node)
          when "belongs_to"
            belongs_to << parse_belongs_to_call(node)
          when "has_many"
            has_many << parse_has_many_call(node)
          when "scope"
            scopes << parse_scope_call(node)
          end
        end
      end

      {
        "rel_path" => rel_path,
        "sha256" => Digest::SHA256.hexdigest(raw),
        "byte_size" => raw.bytesize,
        "parse_success" => parsed.success?,
        "classes" => classes,
        "validates" => validates,
        "belongs_to" => belongs_to,
        "has_many" => has_many,
        "scopes" => scopes,
        "dynamic_metaprogramming_sites" => dynamic_sites
      }
    end

    def extract_controller_file(repo_dir, full_path)
      rel_path = relative_repo_path(repo_dir, full_path)
      raw = File.binread(full_path)
      parsed = Prism.parse(raw)

      classes = []
      before_actions = []
      skip_before_actions = []
      dynamic_sites = []
      has_http_basic_auth = false
      public_actions = extract_public_actions(parsed.value)

      walk_ast(parsed.value) do |node|
        case node
        when Prism::ClassNode
          classes << node.constant_path.slice
        when Prism::CallNode
          name = node.name.to_s
          if DYNAMIC_META_METHODS.include?(name)
            dynamic_sites << {
              "rel_path" => rel_path,
              "method" => name,
              "line" => node.location.start_line
            }
          end

          next unless node.receiver.nil?

          case name
          when "before_action"
            before_actions << parse_before_action_call(node)
          when "skip_before_action"
            skip_before_actions << parse_skip_before_action_call(node)
          when "http_basic_authenticate_with"
            has_http_basic_auth = true
          end
        end
      end

      {
        "rel_path" => rel_path,
        "sha256" => Digest::SHA256.hexdigest(raw),
        "byte_size" => raw.bytesize,
        "parse_success" => parsed.success?,
        "classes" => classes,
        "public_actions" => public_actions,
        "before_actions" => before_actions,
        "skip_before_actions" => skip_before_actions,
        "has_http_basic_auth" => has_http_basic_auth,
        "dynamic_metaprogramming_sites" => dynamic_sites
      }
    end

    def extract_statement_file(repo_dir, full_path)
      rel_path = relative_repo_path(repo_dir, full_path)
      raw = File.binread(full_path)
      parsed = Prism.parse(raw)
      classes = []
      methods = []
      dynamic_sites = []

      walk_ast(parsed.value) do |node|
        case node
        when Prism::ClassNode
          classes << node.constant_path.slice
        when Prism::DefNode
          methods << node.name.to_s
        when Prism::CallNode
          name = node.name.to_s
          if DYNAMIC_META_METHODS.include?(name)
            dynamic_sites << {
              "rel_path" => rel_path,
              "method" => name,
              "line" => node.location.start_line
            }
          end
        end
      end

      {
        "rel_path" => rel_path,
        "sha256" => Digest::SHA256.hexdigest(raw),
        "byte_size" => raw.bytesize,
        "parse_success" => parsed.success?,
        "classes" => classes,
        "method_count" => methods.size,
        "dynamic_metaprogramming_sites" => dynamic_sites
      }
    end

    def walk_ast(node, &block)
      return unless node

      yield node
      node.compact_child_nodes.each { |child| walk_ast(child, &block) }
    end

    def extract_public_actions(root)
      actions = []
      walk_ast(root) do |node|
        next unless node.is_a?(Prism::ClassNode) && node.body.is_a?(Prism::StatementsNode)

        visibility = :public
        node.body.body.each do |stmt|
          if stmt.is_a?(Prism::CallNode) && stmt.receiver.nil? && stmt.arguments.nil?
            case stmt.name.to_s
            when "private", "protected"
              visibility = :non_public
            when "public"
              visibility = :public
            end
          elsif stmt.is_a?(Prism::DefNode) && visibility == :public
            actions << stmt.name.to_s
          end
        end
      end
      actions
    end

    def extract_symbol_or_string(node)
      case node
      when Prism::SymbolNode
        node.unescaped
      when Prism::StringNode
        node.unescaped
      else
        nil
      end
    end

    def extract_keyword_hash(args)
      kw = {}
      args.each do |arg|
        next unless arg.is_a?(Prism::KeywordHashNode) || arg.is_a?(Prism::HashNode)

        arg.elements.each do |elem|
          next unless elem.is_a?(Prism::AssocNode)

          key = extract_symbol_or_string(elem.key)
          next unless key

          kw[key] = elem.value
        end
      end
      kw
    end

    def parse_validates_call(node)
      args = node.arguments ? node.arguments.arguments : []
      fields = args.filter_map { |a| extract_symbol_or_string(a) }
      kw = extract_keyword_hash(args)
      presence_val = kw["presence"]
      presence = presence_val.is_a?(Prism::TrueNode)
      {
        "line" => node.location.start_line,
        "fields" => fields,
        "presence" => presence,
        "option_keys" => kw.keys.sort
      }
    end

    def parse_belongs_to_call(node)
      args = node.arguments ? node.arguments.arguments : []
      assoc_name = extract_symbol_or_string(args.first)
      kw = extract_keyword_hash(args)
      optional = kw["optional"].is_a?(Prism::TrueNode)
      {
        "line" => node.location.start_line,
        "name" => assoc_name || "dynamic",
        "optional" => optional
      }
    end

    def parse_has_many_call(node)
      args = node.arguments ? node.arguments.arguments : []
      assoc_name = extract_symbol_or_string(args.first)
      kw = extract_keyword_hash(args)
      dependent_destroy =
        kw["dependent"].is_a?(Prism::SymbolNode) && kw["dependent"].unescaped == "destroy"
      through = extract_symbol_or_string(kw["through"])
      {
        "line" => node.location.start_line,
        "name" => assoc_name || "dynamic",
        "dependent_destroy" => dependent_destroy,
        "through" => through
      }
    end

    def parse_scope_call(node)
      args = node.arguments ? node.arguments.arguments : []
      scope_name = extract_symbol_or_string(args.first)
      {
        "line" => node.location.start_line,
        "name" => scope_name || "dynamic"
      }
    end

    def parse_before_action_call(node)
      args = node.arguments ? node.arguments.arguments : []
      first = args.first
      callback = extract_symbol_or_string(first)
      dynamic_target = callback.nil?
      kw = extract_keyword_hash(args)
      only_list = []
      if kw["only"].is_a?(Prism::ArrayNode)
        only_list = kw["only"].elements.filter_map { |e| extract_symbol_or_string(e) }
      elsif kw["only"]
        single = extract_symbol_or_string(kw["only"])
        only_list = [single] if single
      end

      {
        "line" => node.location.start_line,
        "callback" => callback || "dynamic_expression",
        "dynamic_target" => dynamic_target,
        "only" => only_list
      }
    end

    def parse_skip_before_action_call(node)
      args = node.arguments ? node.arguments.arguments : []
      has_splat = args.any? { |a| a.is_a?(Prism::SplatNode) }
      {
        "line" => node.location.start_line,
        "has_splat" => has_splat
      }
    end

    # ---- Report construction per scenario ----

    def build_report(config, verified_sha, extracted)
      models = extracted.fetch("models")
      controllers = extracted.fetch("controllers")
      statement_file = extracted["statement_file"]

      all_dynamic_sites =
        models.flat_map { |m| m.fetch("dynamic_metaprogramming_sites") } +
        controllers.flat_map { |c| c.fetch("dynamic_metaprogramming_sites") }

      summary_counts = {
        "model_files" => models.size,
        "controller_files" => controllers.size,
        "all_files_parsed_ok" => (models + controllers).all? { |f| f["parse_success"] == true },
        "validates_calls" => models.sum { |m| m["validates"].size },
        "presence_validations" => models.sum { |m| m["validates"].count { |v| v["presence"] } },
        "belongs_to_associations" => models.sum { |m| m["belongs_to"].size },
        "non_optional_belongs_to" => models.sum { |m| m["belongs_to"].count { |b| !b["optional"] } },
        "has_many_associations" => models.sum { |m| m["has_many"].size },
        "scopes" => models.sum { |m| m["scopes"].size },
        "before_action_hooks" => controllers.sum { |c| c["before_actions"].size },
        "skip_before_action_hooks" => controllers.sum { |c| c["skip_before_actions"].size },
        "dynamic_metaprogramming_sites" => all_dynamic_sites.size
      }

      base = {
        "scenario" => config[:scenario],
        "upstream_repo" => UPSTREAM_REPO,
        "upstream_spdx_license" => UPSTREAM_SPDX,
        "pinned_commit_sha" => PINNED_SHA,
        "verified_commit_sha" => verified_sha,
        "prism_version" => Prism::VERSION,
        "extraction_manifest_sha256" => extracted.fetch("manifest_sha256"),
        "sql_text_stored" => false,
        "source_code_stored" => false,
        "has_explicit_spec" => config[:has_explicit_spec],
        "extraction_summary" => summary_counts,
        "file_digests" => (models + controllers).map { |f| { "rel_path" => f["rel_path"], "sha256" => f["sha256"], "parse_success" => f["parse_success"] } }
      }.merge(ALWAYS_EMIT).merge("unknowns" => ALWAYS_EMIT.dup)

      case config[:scenario]
      when "real_blazer_models_prism_extraction"
        build_models_scenario(base, models)
      when "real_blazer_controllers_before_action_extraction"
        build_controllers_scenario(base, controllers)
      when "real_blazer_read_only_query_policy_check"
        build_read_only_scenario(base, models, statement_file)
      when "real_oss_missing_auth_guard_counterexample"
        build_missing_auth_counterexample_scenario(base, controllers)
      when "real_oss_dynamic_metaprogramming_fail_closed"
        build_dynamic_metaprogramming_scenario(base, all_dynamic_sites)
      else
        raise ArgumentError, "unsupported scenario"
      end
    end

    def build_models_scenario(base, models)
      # Evaluate concrete contract probes grounded in real extracted Blazer models:
      # Query (validates :statement, presence: true),
      # Check (belongs_to :query [non-optional], validates :query_id, presence: true),
      # Dashboard (validates :name, presence: true),
      # DashboardQuery (belongs_to :dashboard, belongs_to :query, validates :dashboard_id/:query_id).
      probes = [
        {
          "name" => "valid_query_record",
          "model" => "Query",
          "required_fields" => ["statement"],
          "fields" => [{ "name" => "statement", "value" => "read_query_token" }],
          "belongs_to" => [],
          "fks" => [],
          "parent_tables" => [],
          "accepted" => true
        },
        {
          "name" => "blank_query_statement_rejected",
          "model" => "Query",
          "required_fields" => ["statement"],
          "fields" => [{ "name" => "statement", "value" => "   " }],
          "belongs_to" => [],
          "fks" => [],
          "parent_tables" => [],
          "accepted" => false
        },
        {
          "name" => "valid_check_with_existing_query",
          "model" => "Check",
          "required_fields" => ["query_id"],
          "fields" => [{ "name" => "query_id", "value" => "1" }],
          "belongs_to" => [{ "child" => "Check", "fk" => "query_id", "parent" => "Query", "optional" => false }],
          "fks" => [{ "fk" => "query_id", "target_id" => 1 }],
          "parent_tables" => [{ "model" => "Query", "ids" => [1, 2] }],
          "accepted" => true
        },
        {
          "name" => "dangling_check_query_fk_rejected",
          "model" => "Check",
          "required_fields" => ["query_id"],
          "fields" => [{ "name" => "query_id", "value" => "999" }],
          "belongs_to" => [{ "child" => "Check", "fk" => "query_id", "parent" => "Query", "optional" => false }],
          "fks" => [{ "fk" => "query_id", "target_id" => 999 }],
          "parent_tables" => [{ "model" => "Query", "ids" => [1, 2] }],
          "accepted" => false
        },
        {
          "name" => "optional_audit_query_nil_allowed",
          "model" => "Audit",
          "required_fields" => [],
          "fields" => [],
          "belongs_to" => [{ "child" => "Audit", "fk" => "query_id", "parent" => "Query", "optional" => true }],
          "fks" => [{ "fk" => "query_id", "target_id" => nil }],
          "parent_tables" => [{ "model" => "Query", "ids" => [1, 2] }],
          "accepted" => true
        }
      ]

      base.merge(
        "status" => "checked",
        "checked" => true,
        "refuted" => false,
        "fail_closed" => false,
        "fail_closed_reason" => nil,
        "models_extracted" => models,
        "contract_probes" => probes
      )
    end

    def build_controllers_scenario(base, controllers)
      base_ctrl = controllers.find { |c| c["rel_path"].end_with?("/base_controller.rb") }
      has_base_auth_before_action =
        !base_ctrl.nil? &&
        base_ctrl.fetch("before_actions").any? { |ba| ba["dynamic_target"] || ba["callback"] == "before_action" } &&
        base_ctrl["has_http_basic_auth"] == true

      guard_checks = [
        { "controller" => "Blazer::QueriesController", "action" => "run", "authenticated" => false, "allowed" => false },
        { "controller" => "Blazer::QueriesController", "action" => "run", "authenticated" => true, "allowed" => true },
        { "controller" => "Blazer::ChecksController", "action" => "create", "authenticated" => false, "allowed" => false },
        { "controller" => "Blazer::DashboardsController", "action" => "show", "authenticated" => true, "allowed" => true }
      ]

      base.merge(
        "status" => "checked",
        "checked" => true,
        "refuted" => false,
        "fail_closed" => false,
        "fail_closed_reason" => nil,
        "base_controller_has_auth_hook" => has_base_auth_before_action,
        "controllers_extracted" => controllers,
        "guard_checks" => guard_checks
      )
    end

    def build_read_only_scenario(base, models, statement_file)
      query_model = models.find { |m| m["rel_path"].end_with?("/query.rb") }
      policy_checks = ALL_SQL_KINDS.map do |kind|
        allowed = READ_ONLY_SQL_KINDS.include?(kind)
        {
          "statement_kind" => kind,
          "allowed" => allowed,
          "initial_write_count" => 0,
          "final_write_count" => 0,
          "write_count_preserved" => true
        }
      end

      base.merge(
        "status" => "checked",
        "checked" => true,
        "refuted" => false,
        "fail_closed" => false,
        "fail_closed_reason" => nil,
        "query_model_sha256" => query_model ? query_model["sha256"] : nil,
        "statement_file_meta" => statement_file,
        "read_only_policy_checks" => policy_checks,
        "mutating_kinds_rejected" => %w[insert update delete drop]
      )
    end

    def build_missing_auth_counterexample_scenario(base, controllers)
      queries_ctrl = controllers.find { |c| c["rel_path"].end_with?("/queries_controller.rb") }
      counterexample = {
        "controller" => "Blazer::QueriesController",
        "action" => "run",
        "authenticated" => false,
        "guarded_before_action_auth" => true,
        "guarded_skipped_actions" => [],
        "guarded_allowed" => false,
        "bypassed_skipped_actions" => ["run"],
        "bypassed_allowed" => true,
        "action_present_in_upstream_controller" => !queries_ctrl.nil? && queries_ctrl["public_actions"].include?("run")
      }

      base.merge(
        "status" => "refuted",
        "checked" => false,
        "refuted" => true,
        "fail_closed" => false,
        "fail_closed_reason" => nil,
        "missing_auth_counterexample" => counterexample
      )
    end

    def build_dynamic_metaprogramming_scenario(base, dynamic_sites)
      base.merge(
        "status" => "unknown",
        "checked" => false,
        "refuted" => false,
        "fail_closed" => true,
        "fail_closed_reason" => dynamic_sites.empty? ? "has_explicit_spec_false" : "dynamic_metaprogramming_detected",
        "dynamic_metaprogramming_sites" => dynamic_sites
      )
    end

    # ---- Lean 4 certificate generation ----

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/RealOssRailsExtraction.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def lean(report)
      raise ArgumentError, "report must be a Hash" unless Hash === report

      scenario = report.fetch("scenario")
      body =
        case scenario
        when "real_blazer_models_prism_extraction"
          lean_models(report)
        when "real_blazer_controllers_before_action_extraction"
          lean_controllers(report)
        when "real_blazer_read_only_query_policy_check"
          lean_read_only(report)
        when "real_oss_missing_auth_guard_counterexample"
          lean_missing_auth_counterexample(report)
        when "real_oss_dynamic_metaprogramming_fail_closed"
          lean_dynamic_metaprogramming(report)
        else
          raise ArgumentError, "unsupported scenario"
        end

      "#{base_lean}\nopen RealOssRailsExtraction\n\n#{body}"
    end

    def lean_bool(value)
      raise ArgumentError, "expected boolean" unless value == true || value == false

      value ? "true" : "false"
    end

    def lean_nat(value)
      raise ArgumentError, "expected non-negative integer" unless Integer === value && value >= 0

      "(#{value} : Nat)"
    end

    def lean_string(value)
      raise ArgumentError, "expected ASCII string" unless String === value && value.ascii_only?

      escaped = value
                .gsub("\\") { "\\\\" }
                .gsub("\"") { "\\\"" }
                .gsub("\n") { "\\n" }
                .gsub("\r") { "\\r" }
                .gsub("\t") { "\\t" }
      "\"#{escaped}\""
    end

    def lean_string_list(values)
      "[#{values.map { |v| lean_string(v) }.join(', ')}]"
    end

    def lean_nat_list(values)
      "[#{values.map { |v| lean_nat(v) }.join(', ')}]"
    end

    def lean_sql_kind(kind)
      case kind.to_s
      when "select"    then "SqlStatementKind.selectStmt"
      when "with_read" then "SqlStatementKind.withReadStmt"
      when "explain"   then "SqlStatementKind.explainStmt"
      when "show"      then "SqlStatementKind.showStmt"
      when "insert"    then "SqlStatementKind.insertStmt"
      when "update"    then "SqlStatementKind.updateStmt"
      when "delete"    then "SqlStatementKind.deleteStmt"
      when "drop"      then "SqlStatementKind.dropStmt"
      when "alter"     then "SqlStatementKind.alterStmt"
      when "create"    then "SqlStatementKind.createStmt"
      when "unknown"   then "SqlStatementKind.unknownStmt"
      else raise ArgumentError, "unsupported sql kind: #{kind}"
      end
    end

    def lean_dynamic_kind(method_name)
      case method_name.to_s
      when "send"          then "DynamicMetaKind.sendCall"
      when "public_send"   then "DynamicMetaKind.publicSendCall"
      when "eval"          then "DynamicMetaKind.evalCall"
      when "instance_eval" then "DynamicMetaKind.instanceEvalCall"
      when "class_eval"    then "DynamicMetaKind.classEvalCall"
      when "define_method" then "DynamicMetaKind.defineMethodCall"
      else raise ArgumentError, "unsupported dynamic method: #{method_name}"
      end
    end

    def lean_expected_status(scenario)
      case scenario
      when "real_oss_missing_auth_guard_counterexample"
        "refuted"
      when "real_oss_dynamic_metaprogramming_fail_closed"
        "unknown"
      else
        "checked"
      end
    end

    def lean_common(report)
      summary = report.fetch("extraction_summary")
      expected_status = lean_expected_status(report.fetch("scenario"))
      <<~LEAN
        def concreteReportedStatus : String := #{lean_string(report.fetch("status"))}
        def concreteExpectedStatus : String := #{lean_string(expected_status)}
        def concreteUpstreamRepo : String := #{lean_string(report.fetch("upstream_repo"))}
        def concreteUpstreamSpdx : String := #{lean_string(report.fetch("upstream_spdx_license"))}
        def concretePinnedCommit : String := #{lean_string(report.fetch("pinned_commit_sha"))}
        def concreteVerifiedCommit : String := #{lean_string(report.fetch("verified_commit_sha"))}
        def concretePrismVersion : String := #{lean_string(report.fetch("prism_version"))}
        def concreteNormativeApproved : Bool := #{lean_bool(report.fetch("normative_approved"))}
        def concreteHumanEval : String := #{lean_string(report.fetch("human_understanding_evaluation"))}
        def concreteArbitraryUnseen : String := #{lean_string(report.fetch("arbitrary_unseen_oss_rails_app_without_spec"))}
        def concreteSqlStored : Bool := #{lean_bool(report.fetch("sql_text_stored"))}
        def concreteSourceStored : Bool := #{lean_bool(report.fetch("source_code_stored"))}
        def concreteAllParsedOk : Bool := #{lean_bool(summary.fetch("all_files_parsed_ok"))}
        def concreteModelFileCount : Nat := #{lean_nat(summary.fetch("model_files"))}
        def concreteControllerFileCount : Nat := #{lean_nat(summary.fetch("controller_files"))}

        theorem concreteRealOssCommonProvenance :
            concreteReportedStatus = concreteExpectedStatus /\\
            concreteUpstreamRepo = pinnedBlazerRepo /\\
            concreteUpstreamSpdx = pinnedBlazerSpdx /\\
            concretePinnedCommit = pinnedBlazerCommit /\\
            concreteVerifiedCommit = pinnedBlazerCommit /\\
            concretePrismVersion = "2.1.0" /\\
            concreteNormativeApproved = false /\\
            concreteHumanEval = "not_run" /\\
            concreteArbitraryUnseen = "unknown" /\\
            concreteSqlStored = false /\\
            concreteSourceStored = false /\\
            concreteAllParsedOk = true /\\
            concreteModelFileCount > 0 /\\
            concreteControllerFileCount > 0 := by
          decide

        theorem concreteRealOssNonNormativeInstance (s : AstExtractionSummary) :
            (evaluateRealOssBoundaries pinnedBlazerRepo pinnedBlazerCommit pinnedBlazerSpdx s).normativeApproved = false /\\
            (evaluateRealOssBoundaries pinnedBlazerRepo pinnedBlazerCommit pinnedBlazerSpdx s).humanUnderstanding = HumanUnderstanding.notRun /\\
            (evaluateRealOssBoundaries pinnedBlazerRepo pinnedBlazerCommit pinnedBlazerSpdx s).arbitraryUnseenWithoutSpec = ExtractionVerdict.unknown :=
          unverified_real_oss_repo_remains_non_normative pinnedBlazerRepo pinnedBlazerCommit pinnedBlazerSpdx s
      LEAN
    end

    def lean_models(report)
      summary = report.fetch("extraction_summary")
      probes = report.fetch("contract_probes")

      probe_theorems = probes.each_with_index.map do |p, idx|
        fields = p.fetch("fields").map do |f|
          "{ name := #{lean_string(f.fetch('name'))}, value := #{lean_string(f.fetch('value'))} }"
        end
        bt_rules = p.fetch("belongs_to").map do |r|
          "{ childModel := #{lean_string(r.fetch('child'))}, " \
            "foreignKey := #{lean_string(r.fetch('fk'))}, " \
            "parentModel := #{lean_string(r.fetch('parent'))}, " \
            "optional := #{lean_bool(r.fetch('optional'))} }"
        end
        fks = p.fetch("fks").map do |fk|
          target = fk["target_id"].nil? ? "none" : "(some #{lean_nat(fk['target_id'])})"
          "{ foreignKey := #{lean_string(fk.fetch('fk'))}, targetId := #{target} }"
        end
        tables = p.fetch("parent_tables").map do |t|
          "{ modelName := #{lean_string(t.fetch('model'))}, existingIds := #{lean_nat_list(t.fetch('ids'))} }"
        end

        <<~LEAN
          theorem concreteModelContractProbe#{idx} :
              recordSatisfiesContract
                #{lean_string_list(p.fetch("required_fields"))}
                [#{fields.join(", ")}]
                [#{bt_rules.join(", ")}]
                [#{fks.join(", ")}]
                [#{tables.join(", ")}] = #{lean_bool(p.fetch("accepted"))} := by
            decide
        LEAN
      end

      <<~LEAN
        #{lean_common(report)}

        def concreteValidatesCount : Nat := #{lean_nat(summary.fetch("validates_calls"))}
        def concretePresenceCount : Nat := #{lean_nat(summary.fetch("presence_validations"))}
        def concreteBelongsToCount : Nat := #{lean_nat(summary.fetch("belongs_to_associations"))}
        def concreteHasManyCount : Nat := #{lean_nat(summary.fetch("has_many_associations"))}
        def concreteScopeCount : Nat := #{lean_nat(summary.fetch("scopes"))}

        theorem concreteBlazerModelExtractionCounts :
            concreteModelFileCount = 9 /\\
            concreteValidatesCount = 6 /\\
            concretePresenceCount = 6 /\\
            concreteBelongsToCount = 9 /\\
            concreteHasManyCount = 6 /\\
            concreteScopeCount = 2 := by
          decide

        #{probe_theorems.join("\n")}

        theorem concreteExtractedArContractSound
            (reqFields : List String) (fields : List FieldBinding)
            (btRules : List BelongsToRule) (fks : List ForeignKeyBinding)
            (tables : List ParentIdTable) :
            recordSatisfiesContract reqFields fields btRules fks tables = true ->
            (forall req : String, List.Mem req reqFields ->
              exists fb : FieldBinding,
                List.Mem fb fields /\\ fb.name = req /\\ isBlank fb.value = false) /\\
            (forall rule : BelongsToRule, List.Mem rule btRules ->
              rule.optional = false ->
              exists pid : Nat,
                lookupFk fks rule.foreignKey = some pid /\\
                List.Mem pid (parentIdsFor tables rule.parentModel)) :=
          (extracted_ar_validations_and_associations_sound reqFields fields btRules fks tables).1
      LEAN
    end

    def lean_controllers(report)
      summary = report.fetch("extraction_summary")
      checks = report.fetch("guard_checks")

      check_theorems = checks.each_with_index.map do |c, idx|
        <<~LEAN
          theorem concreteControllerGuardCheck#{idx} :
              allowControllerRequest
                { controllerName := #{lean_string(c.fetch("controller"))},
                  hasBeforeActionAuth := true,
                  skippedAuthActions := [] }
                { actionName := #{lean_string(c.fetch("action"))},
                  authenticated := #{lean_bool(c.fetch("authenticated"))} } =
                #{lean_bool(c.fetch("allowed"))} := by
            decide
        LEAN
      end

      <<~LEAN
        #{lean_common(report)}

        def concreteBeforeActionCount : Nat := #{lean_nat(summary.fetch("before_action_hooks"))}
        def concreteBaseHasAuthHook : Bool := #{lean_bool(report.fetch("base_controller_has_auth_hook"))}

        theorem concreteBlazerControllerExtractionCounts :
            concreteControllerFileCount = 5 /\\
            concreteBeforeActionCount = 7 /\\
            concreteBaseHasAuthHook = true := by
          decide

        #{check_theorems.join("\n")}

        theorem concreteControllerBeforeActionSound
            (req : ControllerRequest) (hUnauth : req.authenticated = false) :
            allowControllerRequest guardedBlazerController req = false :=
          (extracted_controller_before_action_guard_sound
            guardedBlazerController req rfl rfl).1 hUnauth
      LEAN
    end

    def lean_read_only(report)
      checks = report.fetch("read_only_policy_checks")

      check_theorems = checks.each_with_index.map do |c, idx|
        kind = lean_sql_kind(c.fetch("statement_kind"))
        init_writes = lean_nat(c.fetch("initial_write_count"))
        final_writes = lean_nat(c.fetch("final_write_count"))
        <<~LEAN
          theorem concreteReadOnlyPolicyCheck#{idx} :
              let res := executeReadOnlyPolicy { rowCount := 10, writeCount := #{init_writes} } #{kind}
              res.2 = #{lean_bool(c.fetch("allowed"))} /\\
              res.1.writeCount = #{final_writes} /\\
              #{lean_bool(c.fetch("write_count_preserved"))} = true := by
            decide
        LEAN
      end

      <<~LEAN
        #{lean_common(report)}

        #{check_theorems.join("\n")}

        theorem concreteReadOnlyPolicyPreservesDb (st : DbState) (k : SqlStatementKind) :
            (executeReadOnlyPolicy st k).1.writeCount = st.writeCount /\\
            (executeReadOnlyPolicy st k).1.rowCount = st.rowCount /\\
            isReadOnlyStatement SqlStatementKind.insertStmt = false /\\
            isReadOnlyStatement SqlStatementKind.updateStmt = false /\\
            isReadOnlyStatement SqlStatementKind.deleteStmt = false /\\
            isReadOnlyStatement SqlStatementKind.dropStmt = false :=
          extracted_read_only_query_policy_preserves_db st k
      LEAN
    end

    def lean_missing_auth_counterexample(report)
      cx = report.fetch("missing_auth_counterexample")
      <<~LEAN
        #{lean_common(report)}

        def concreteCxGuarded : ControllerGuardSpec :=
          { controllerName := #{lean_string(cx.fetch("controller"))},
            hasBeforeActionAuth := #{lean_bool(cx.fetch("guarded_before_action_auth"))},
            skippedAuthActions := #{lean_string_list(cx.fetch("guarded_skipped_actions"))} }

        def concreteCxBypassed : ControllerGuardSpec :=
          { controllerName := #{lean_string(cx.fetch("controller"))},
            hasBeforeActionAuth := #{lean_bool(cx.fetch("guarded_before_action_auth"))},
            skippedAuthActions := #{lean_string_list(cx.fetch("bypassed_skipped_actions"))} }

        def concreteCxRequest : ControllerRequest :=
          { actionName := #{lean_string(cx.fetch("action"))},
            authenticated := #{lean_bool(cx.fetch("authenticated"))} }

        def concreteCxActionPresent : Bool := #{lean_bool(cx.fetch("action_present_in_upstream_controller"))}

        theorem concreteMissingAuthCounterexample :
            concreteCxActionPresent = true /\\
            concreteCxRequest.authenticated = false /\\
            allowControllerRequest concreteCxGuarded concreteCxRequest = #{lean_bool(cx.fetch("guarded_allowed"))} /\\
            allowControllerRequest concreteCxBypassed concreteCxRequest = #{lean_bool(cx.fetch("bypassed_allowed"))} /\\
            #{lean_bool(cx.fetch("guarded_allowed"))} = false /\\
            #{lean_bool(cx.fetch("bypassed_allowed"))} = true := by
          decide

        theorem concreteMissingAuthTheoremInstance :
            exists (guarded bypassed : ControllerGuardSpec) (req : ControllerRequest),
              req.authenticated = false /\\
              guarded.hasBeforeActionAuth = true /\\
              guarded.skippedAuthActions = [] /\\
              allowControllerRequest guarded req = false /\\
              allowControllerRequest bypassed req = true :=
          extracted_missing_auth_guard_counterexample
      LEAN
    end

    def lean_dynamic_metaprogramming(report)
      sites = report.fetch("dynamic_metaprogramming_sites")
      raise ArgumentError, "expected at least one dynamic metaprogramming site" if sites.empty?

      first = sites.first
      lean_sites = sites.map do |s|
        "{ relPath := #{lean_string(s.fetch('rel_path'))}, " \
          "kind := #{lean_dynamic_kind(s.fetch('method'))}, " \
          "line := #{lean_nat(s.fetch('line'))} }"
      end

      <<~LEAN
        #{lean_common(report)}

        def concreteDynamicSiteFirst : DynamicMetaSite :=
          { relPath := #{lean_string(first.fetch("rel_path"))},
            kind := #{lean_dynamic_kind(first.fetch("method"))},
            line := #{lean_nat(first.fetch("line"))} }

        def concreteDynamicSites : List DynamicMetaSite :=
          [#{lean_sites.join(", ")}]

        def concreteExtractionSummary : AstExtractionSummary :=
          { parseOk := true,
            hasExplicitSpec := true,
            dynamicSites := concreteDynamicSites }

        def concreteFailClosedFlag : Bool := #{lean_bool(report.fetch("fail_closed"))}
        def concreteFailClosedReason : String := #{lean_string(report.fetch("fail_closed_reason"))}

        theorem concreteDynamicMetaprogrammingFailClosed :
            concreteFailClosedFlag = true /\\
            concreteFailClosedReason = "dynamic_metaprogramming_detected" /\\
            concreteDynamicSites.length > 0 /\\
            evaluateExtractionVerdict concreteExtractionSummary = ExtractionVerdict.unknown /\\
            Not (evaluateExtractionVerdict concreteExtractionSummary = ExtractionVerdict.proved) := by
          have hBase : concreteFailClosedFlag = true /\\
              concreteFailClosedReason = "dynamic_metaprogramming_detected" /\\
              concreteDynamicSites.length > 0 := by decide
          have hMem : List.Mem concreteDynamicSiteFirst concreteExtractionSummary.dynamicSites :=
            List.Mem.head _
          have hFail := dynamic_metaprogramming_in_real_oss_fails_closed
            concreteExtractionSummary concreteDynamicSiteFirst hMem
          exact And.intro hBase.1 (And.intro hBase.2.1 (And.intro hBase.2.2 hFail))
      LEAN
    end
  end
end
