# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W220: Direct Prism 2.1.0 AST extraction and Lean 4 formal verification on
  # two real public MIT-licensed upstream Rails repositories:
  #   1. varvet/pundit (SPDX: MIT, commit ea9e31a2d7993f038ee52b94ccc9c7411637ba89)
  #   2. heartcombo/devise (SPDX: MIT, commit 05811fb8366edd08874111d0f6fb44543e1c91ef)
  #
  # Licensing & hygiene invariants:
  # - Ephemeral clones into Dir.mktmpdir, always deleted in ensure.
  # - Zero third-party source code or raw SQL stored in JSON reports.
  # - Zero user-home / local filesystem paths stored in JSON reports.
  module RealOssPunditDeviseExtraction
    PUNDIT_REPO = "varvet/pundit"
    PUNDIT_URL = "https://github.com/varvet/pundit.git"
    PUNDIT_SPDX = "MIT"
    PUNDIT_PINNED_SHA = "ea9e31a2d7993f038ee52b94ccc9c7411637ba89"

    DEVISE_REPO = "heartcombo/devise"
    DEVISE_URL = "https://github.com/heartcombo/devise.git"
    DEVISE_SPDX = "MIT"
    DEVISE_PINNED_SHA = "05811fb8366edd08874111d0f6fb44543e1c91ef"

    SCENARIOS = %w[
      real_pundit_authorization_prism_extraction
      real_devise_authentication_prism_extraction
      pundit_missing_verify_authorized_counterexample
      devise_locked_or_unconfirmed_account_guard_check
      real_pundit_devise_dynamic_metaprog_fail_closed
    ].freeze

    DYNAMIC_META_METHODS = %w[
      send
      public_send
      define_method
      class_eval
      instance_eval
      eval
    ].freeze

    VALIDATES_METHODS = %w[
      validates
      validates_presence_of
      validates_uniqueness_of
      validates_format_of
      validates_confirmation_of
      validates_length_of
    ].freeze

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

      pundit_dir = spec["pundit_dir"]
      devise_dir = spec["devise_dir"]

      if pundit_dir.nil? != devise_dir.nil?
        raise ArgumentError, "pundit_dir and devise_dir must both be provided or both omitted"
      end

      unless pundit_dir.nil?
        unless String === pundit_dir && !pundit_dir.empty? && File.directory?(pundit_dir)
          raise ArgumentError, "pundit_dir must be an existing directory"
        end
        unless String === devise_dir && !devise_dir.empty? && File.directory?(devise_dir)
          raise ArgumentError, "devise_dir must be an existing directory"
        end
      end

      has_explicit_spec = boolean_option(
        spec,
        "has_explicit_spec",
        scenario != "real_pundit_devise_dynamic_metaprog_fail_closed"
      )

      {
        scenario: scenario,
        pundit_dir: pundit_dir,
        devise_dir: devise_dir,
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

    def clone_pinned_repo(target_dir, url, pinned_sha)
      raise ArgumentError, "target_dir must be a non-empty string" unless String === target_dir && !target_dir.empty?

      FileUtils.mkdir_p(target_dir)
      run_git!(target_dir, "init", "-q")
      run_git!(target_dir, "remote", "add", "origin", url)

      _out, _err, status = Open3.capture3(
        "git", "-C", target_dir, "fetch", "--depth", "1", "--filter=blob:none", "-q", "origin", pinned_sha
      )
      unless status.success?
        run_git!(target_dir, "fetch", "--depth", "1", "-q", "origin", pinned_sha)
      end

      run_git!(target_dir, "checkout", "-q", "--detach", pinned_sha)
      verify_pinned_head!(target_dir, pinned_sha)
    end

    def verify_pinned_head!(repo_dir, expected_sha)
      head_sha = run_git!(repo_dir, "rev-parse", "HEAD")
      unless head_sha == expected_sha
        raise RuntimeError, "pinned SHA mismatch: expected #{expected_sha}, got #{head_sha}"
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

    def with_ephemeral_repos
      raise ArgumentError, "block required" unless block_given?

      pundit_dir = Dir.mktmpdir("real_oss_pundit_")
      devise_dir = Dir.mktmpdir("real_oss_devise_")
      begin
        clone_pinned_repo(pundit_dir, PUNDIT_URL, PUNDIT_PINNED_SHA)
        clone_pinned_repo(devise_dir, DEVISE_URL, DEVISE_PINNED_SHA)
        yield pundit_dir, devise_dir
      ensure
        safe_rm_rf(pundit_dir)
        safe_rm_rf(devise_dir)
      end
    end

    # ---- Main entry point ----

    def run(spec, dir, pundit_dir: nil, devise_dir: nil)
      config = parse_spec(spec)
      effective_pundit_dir = pundit_dir || config[:pundit_dir]
      effective_devise_dir = devise_dir || config[:devise_dir]
      FileUtils.mkdir_p(dir)

      if effective_pundit_dir && effective_devise_dir
        execute_against_repos(config, dir, effective_pundit_dir, effective_devise_dir)
      elsif effective_pundit_dir || effective_devise_dir
        raise ArgumentError, "pundit_dir and devise_dir must both be provided or both omitted"
      else
        with_ephemeral_repos do |ephemeral_pundit, ephemeral_devise|
          execute_against_repos(config, dir, ephemeral_pundit, ephemeral_devise)
        end
      end
    end

    def execute_against_repos(config, dir, pundit_dir, devise_dir)
      verified_pundit_sha = verify_pinned_head!(pundit_dir, PUNDIT_PINNED_SHA)
      verified_devise_sha = verify_pinned_head!(devise_dir, DEVISE_PINNED_SHA)
      extracted = extract_both_repositories(pundit_dir, devise_dir)
      report = build_report(config, verified_pundit_sha, verified_devise_sha, extracted)
      certificate = GenAudit.verify(dir, "real_oss_pundit_devise_extraction.lean", lean(report))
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
        "upstream_repos" => {
          "pundit" => {
            "repo" => PUNDIT_REPO,
            "spdx_license" => PUNDIT_SPDX,
            "pinned_commit_sha" => PUNDIT_PINNED_SHA,
            "verified_commit_sha" => nil
          },
          "devise" => {
            "repo" => DEVISE_REPO,
            "spdx_license" => DEVISE_SPDX,
            "pinned_commit_sha" => DEVISE_PINNED_SHA,
            "verified_commit_sha" => nil
          }
        },
        "prism_version" => Prism::VERSION,
        "sql_text_stored" => false,
        "source_code_stored" => false,
        "certificate" => { "status" => "unknown" }
      }.merge(ALWAYS_EMIT).merge("unknowns" => ALWAYS_EMIT.dup)
    end

    def sanitize_reason(reason)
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

    # ---- Live Prism 2.1.0 AST Extraction on varvet/pundit and heartcombo/devise ----

    def extract_both_repositories(pundit_dir, devise_dir)
      pundit_paths = Dir.glob(File.join(pundit_dir, "lib", "pundit", "**", "*.rb")).sort
      devise_controller_paths = Dir.glob(File.join(devise_dir, "app", "controllers", "devise", "*.rb")).sort
      devise_model_paths = Dir.glob(File.join(devise_dir, "lib", "devise", "models", "*.rb")).sort

      pundit_files = pundit_paths.map { |p| extract_ruby_file(PUNDIT_REPO, pundit_dir, p) }
      devise_controllers = devise_controller_paths.map { |p| extract_ruby_file(DEVISE_REPO, devise_dir, p) }
      devise_models = devise_model_paths.map { |p| extract_ruby_file(DEVISE_REPO, devise_dir, p) }

      all_entries = pundit_files + devise_controllers + devise_models
      all_digests = all_entries.map do |entry|
        [entry.fetch("repo"), entry.fetch("rel_path"), entry.fetch("sha256")]
      end.sort
      manifest_sha256 = Digest::SHA256.hexdigest(JSON.generate(all_digests))

      {
        "pundit_files" => pundit_files,
        "devise_controllers" => devise_controllers,
        "devise_models" => devise_models,
        "manifest_sha256" => manifest_sha256
      }
    end

    def relative_repo_path(repo_dir, full_path)
      prefix = "#{repo_dir.tr('\\', '/').chomp('/')}/"
      norm = full_path.tr("\\", "/")
      norm.start_with?(prefix) ? norm.delete_prefix(prefix) : File.basename(norm)
    end

    def extract_ruby_file(repo_slug, repo_dir, full_path)
      rel_path = relative_repo_path(repo_dir, full_path)
      raw = File.binread(full_path)
      parsed = Prism.parse(raw)

      classes = []
      modules = []
      methods = []
      before_actions = []
      prepend_before_actions = []
      validates = []
      dynamic_sites = []

      walk_ast(parsed.value) do |node|
        case node
        when Prism::ClassNode
          classes << node.constant_path.slice
        when Prism::ModuleNode
          modules << node.constant_path.slice
        when Prism::DefNode
          methods << node.name.to_s
        when Prism::CallNode
          name = node.name.to_s
          if DYNAMIC_META_METHODS.include?(name)
            dynamic_sites << {
              "repo_slug" => repo_slug,
              "rel_path" => rel_path,
              "method" => name,
              "line" => node.location.start_line
            }
          end

          next unless node.receiver.nil?

          case name
          when "before_action"
            before_actions << parse_before_action_call(node, "before_action")
          when "prepend_before_action"
            prepend_before_actions << parse_before_action_call(node, "prepend_before_action")
          when *VALIDATES_METHODS
            validates << parse_validates_call(node, name)
          end
        end
      end

      {
        "repo" => repo_slug,
        "rel_path" => rel_path,
        "sha256" => Digest::SHA256.hexdigest(raw),
        "byte_size" => raw.bytesize,
        "parse_success" => parsed.success?,
        "classes" => classes,
        "modules" => modules,
        "methods" => methods.uniq,
        "before_actions" => before_actions,
        "prepend_before_actions" => prepend_before_actions,
        "validates" => validates,
        "dynamic_metaprogramming_sites" => dynamic_sites
      }
    end

    def walk_ast(node, &block)
      return unless node

      yield node
      node.compact_child_nodes.each { |child| walk_ast(child, &block) }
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

    def parse_before_action_call(node, hook_kind)
      args = node.arguments ? node.arguments.arguments : []
      first = args.first
      callback = extract_symbol_or_string(first)
      kw = extract_keyword_hash(args)
      only_list = extract_action_list(kw["only"])
      except_list = extract_action_list(kw["except"])

      {
        "hook" => hook_kind,
        "line" => node.location.start_line,
        "callback" => callback || "block_or_dynamic",
        "only" => only_list,
        "except" => except_list
      }
    end

    def extract_action_list(node)
      return [] if node.nil?

      if node.is_a?(Prism::ArrayNode)
        node.elements.filter_map { |e| extract_symbol_or_string(e) }
      else
        single = extract_symbol_or_string(node)
        single ? [single] : []
      end
    end

    def parse_validates_call(node, macro_name)
      args = node.arguments ? node.arguments.arguments : []
      fields = args.filter_map { |a| extract_symbol_or_string(a) }
      kw = extract_keyword_hash(args)
      {
        "macro" => macro_name,
        "line" => node.location.start_line,
        "fields" => fields,
        "option_keys" => kw.keys.sort
      }
    end

    # ---- Report construction per scenario ----

    def build_report(config, verified_pundit_sha, verified_devise_sha, extracted)
      pundit_files = extracted.fetch("pundit_files")
      devise_controllers = extracted.fetch("devise_controllers")
      devise_models = extracted.fetch("devise_models")

      pundit_dynamic_sites = pundit_files.flat_map { |f| f.fetch("dynamic_metaprogramming_sites") }
      devise_dynamic_sites =
        devise_controllers.flat_map { |f| f.fetch("dynamic_metaprogramming_sites") } +
        devise_models.flat_map { |f| f.fetch("dynamic_metaprogramming_sites") }
      all_dynamic_sites = pundit_dynamic_sites + devise_dynamic_sites

      all_files = pundit_files + devise_controllers + devise_models
      devise_before = devise_controllers.sum { |c| c["before_actions"].size }
      devise_prepend_before = devise_controllers.sum { |c| c["prepend_before_actions"].size }

      summary_counts = {
        "pundit_files" => pundit_files.size,
        "pundit_classes" => pundit_files.sum { |f| f["classes"].size },
        "pundit_modules" => pundit_files.sum { |f| f["modules"].size },
        "pundit_dynamic_metaprogramming_sites" => pundit_dynamic_sites.size,
        "devise_controller_files" => devise_controllers.size,
        "devise_model_files" => devise_models.size,
        "devise_classes" => (devise_controllers + devise_models).sum { |f| f["classes"].size },
        "devise_modules" => (devise_controllers + devise_models).sum { |f| f["modules"].size },
        "devise_before_action_hooks" => devise_before,
        "devise_prepend_before_action_hooks" => devise_prepend_before,
        "devise_total_before_action_hooks" => devise_before + devise_prepend_before,
        "devise_validates_calls" => devise_models.sum { |m| m["validates"].size },
        "devise_dynamic_metaprogramming_sites" => devise_dynamic_sites.size,
        "total_files_parsed" => all_files.size,
        "all_files_parsed_ok" => all_files.all? { |f| f["parse_success"] == true },
        "total_dynamic_metaprogramming_sites" => all_dynamic_sites.size
      }

      base = {
        "scenario" => config[:scenario],
        "upstream_repos" => {
          "pundit" => {
            "repo" => PUNDIT_REPO,
            "spdx_license" => PUNDIT_SPDX,
            "pinned_commit_sha" => PUNDIT_PINNED_SHA,
            "verified_commit_sha" => verified_pundit_sha
          },
          "devise" => {
            "repo" => DEVISE_REPO,
            "spdx_license" => DEVISE_SPDX,
            "pinned_commit_sha" => DEVISE_PINNED_SHA,
            "verified_commit_sha" => verified_devise_sha
          }
        },
        "prism_version" => Prism::VERSION,
        "extraction_manifest_sha256" => extracted.fetch("manifest_sha256"),
        "sql_text_stored" => false,
        "source_code_stored" => false,
        "has_explicit_spec" => config[:has_explicit_spec],
        "extraction_summary" => summary_counts,
        "file_digests" => all_files.map do |f|
          {
            "repo" => f["repo"],
            "rel_path" => f["rel_path"],
            "sha256" => f["sha256"],
            "parse_success" => f["parse_success"]
          }
        end
      }.merge(ALWAYS_EMIT).merge("unknowns" => ALWAYS_EMIT.dup)

      case config[:scenario]
      when "real_pundit_authorization_prism_extraction"
        build_pundit_authorization_scenario(base, pundit_files)
      when "real_devise_authentication_prism_extraction"
        build_devise_authentication_scenario(base, devise_controllers, devise_models)
      when "pundit_missing_verify_authorized_counterexample"
        build_pundit_bypass_counterexample_scenario(base, pundit_files)
      when "devise_locked_or_unconfirmed_account_guard_check"
        build_devise_lockable_confirmable_scenario(base, devise_models)
      when "real_pundit_devise_dynamic_metaprog_fail_closed"
        build_dynamic_metaprogramming_scenario(base, pundit_dynamic_sites, devise_dynamic_sites)
      else
        raise ArgumentError, "unsupported scenario"
      end
    end

    def build_pundit_authorization_scenario(base, pundit_files)
      auth_file = pundit_files.find { |f| f["rel_path"] == "lib/pundit/authorization.rb" }
      err_file = pundit_files.find { |f| f["rel_path"] == "lib/pundit/error.rb" }

      has_authorize = !auth_file.nil? && auth_file["methods"].include?("authorize")
      has_verify_authorized = !auth_file.nil? && auth_file["methods"].include?("verify_authorized")
      has_not_authorized_error = !err_file.nil? && err_file["classes"].include?("NotAuthorizedError")
      has_auth_not_performed_error = !err_file.nil? && err_file["classes"].include?("AuthorizationNotPerformedError")

      probes = [
        {
          "name" => "owner_authorized_mutation_allowed",
          "actor_id" => 10,
          "actor_is_admin" => false,
          "record_owner_id" => 10,
          "action" => "update",
          "calls_authorize" => true,
          "enforces_verify_authorized" => true,
          "initial_version" => 1,
          "final_version" => 2,
          "outcome" => "allowed_mutated"
        },
        {
          "name" => "admin_authorized_mutation_allowed",
          "actor_id" => 1,
          "actor_is_admin" => true,
          "record_owner_id" => 10,
          "action" => "destroy",
          "calls_authorize" => true,
          "enforces_verify_authorized" => true,
          "initial_version" => 1,
          "final_version" => 2,
          "outcome" => "allowed_mutated"
        },
        {
          "name" => "unauthorized_actor_rejected_with_not_authorized_error",
          "actor_id" => 42,
          "actor_is_admin" => false,
          "record_owner_id" => 10,
          "action" => "update",
          "calls_authorize" => true,
          "enforces_verify_authorized" => true,
          "initial_version" => 1,
          "final_version" => 1,
          "outcome" => "not_authorized_error"
        },
        {
          "name" => "skipped_authorize_caught_by_verify_authorized",
          "actor_id" => 42,
          "actor_is_admin" => false,
          "record_owner_id" => 10,
          "action" => "update",
          "calls_authorize" => false,
          "enforces_verify_authorized" => true,
          "initial_version" => 1,
          "final_version" => 1,
          "outcome" => "authorization_not_performed_error"
        }
      ]

      base.merge(
        "status" => "checked",
        "checked" => true,
        "refuted" => false,
        "fail_closed" => false,
        "fail_closed_reason" => nil,
        "pundit_symbols_verified" => {
          "authorize_method_extracted" => has_authorize,
          "verify_authorized_method_extracted" => has_verify_authorized,
          "not_authorized_error_class_extracted" => has_not_authorized_error,
          "authorization_not_performed_error_class_extracted" => has_auth_not_performed_error
        },
        "pundit_files_extracted" => pundit_files,
        "pundit_authorization_probes" => probes
      )
    end

    def build_devise_authentication_scenario(base, devise_controllers, devise_models)
      reg_ctrl = devise_controllers.find { |c| c["rel_path"] == "app/controllers/devise/registrations_controller.rb" }
      validatable_mod = devise_models.find { |m| m["rel_path"] == "lib/devise/models/validatable.rb" }

      has_authenticate_scope_hook =
        !reg_ctrl.nil? &&
        reg_ctrl["prepend_before_actions"].any? { |h| h["callback"] == "authenticate_scope!" }
      has_validatable_macros = !validatable_mod.nil? && !validatable_mod["validates"].empty?

      guard_checks = [
        { "controller" => "Devise::RegistrationsController", "action" => "edit", "authenticated" => false, "allowed" => false },
        { "controller" => "Devise::RegistrationsController", "action" => "edit", "authenticated" => true, "allowed" => true },
        { "controller" => "Devise::RegistrationsController", "action" => "update", "authenticated" => false, "allowed" => false },
        { "controller" => "Devise::RegistrationsController", "action" => "destroy", "authenticated" => true, "allowed" => true }
      ]

      base.merge(
        "status" => "checked",
        "checked" => true,
        "refuted" => false,
        "fail_closed" => false,
        "fail_closed_reason" => nil,
        "devise_hooks_verified" => {
          "registrations_authenticate_scope_hook_extracted" => has_authenticate_scope_hook,
          "validatable_model_macros_extracted" => has_validatable_macros
        },
        "devise_controllers_extracted" => devise_controllers,
        "devise_models_extracted" => devise_models,
        "devise_auth_guard_checks" => guard_checks
      )
    end

    def build_pundit_bypass_counterexample_scenario(base, pundit_files)
      auth_file = pundit_files.find { |f| f["rel_path"] == "lib/pundit/authorization.rb" }
      verify_present = !auth_file.nil? && auth_file["methods"].include?("verify_authorized")

      counterexample = {
        "record_owner_id" => 10,
        "initial_version" => 1,
        "actor_id" => 42,
        "actor_is_admin" => false,
        "action" => "update",
        "calls_authorize" => false,
        "guarded_enforces_verify_authorized" => true,
        "guarded_outcome" => "authorization_not_performed_error",
        "guarded_final_version" => 1,
        "bypassed_enforces_verify_authorized" => false,
        "bypassed_outcome" => "allowed_mutated",
        "bypassed_final_version" => 2,
        "verify_authorized_present_in_upstream_pundit" => verify_present
      }

      base.merge(
        "status" => "refuted",
        "checked" => false,
        "refuted" => true,
        "fail_closed" => false,
        "fail_closed_reason" => nil,
        "pundit_bypass_counterexample" => counterexample
      )
    end

    def build_devise_lockable_confirmable_scenario(base, devise_models)
      lockable = devise_models.find { |m| m["rel_path"] == "lib/devise/models/lockable.rb" }
      confirmable = devise_models.find { |m| m["rel_path"] == "lib/devise/models/confirmable.rb" }
      db_auth = devise_models.find { |m| m["rel_path"] == "lib/devise/models/database_authenticatable.rb" }

      symbols_verified = {
        "lockable_access_locked_extracted" => !lockable.nil? && lockable["methods"].include?("access_locked?"),
        "lockable_active_for_authentication_extracted" => !lockable.nil? && lockable["methods"].include?("active_for_authentication?"),
        "confirmable_confirmed_extracted" => !confirmable.nil? && confirmable["methods"].include?("confirmed?"),
        "confirmable_active_for_authentication_extracted" => !confirmable.nil? && confirmable["methods"].include?("active_for_authentication?"),
        "database_authenticatable_valid_password_extracted" => !db_auth.nil? && db_auth["methods"].include?("valid_password?")
      }

      checks = [
        {
          "name" => "valid_unlocked_confirmed_account_allowed",
          "password_matches" => true,
          "access_locked" => false,
          "confirmed" => true,
          "confirmation_required" => true,
          "authenticated" => true
        },
        {
          "name" => "locked_account_blocked_despite_matching_password",
          "password_matches" => true,
          "access_locked" => true,
          "confirmed" => true,
          "confirmation_required" => true,
          "authenticated" => false
        },
        {
          "name" => "unconfirmed_account_blocked_despite_matching_password",
          "password_matches" => true,
          "access_locked" => false,
          "confirmed" => false,
          "confirmation_required" => true,
          "authenticated" => false
        },
        {
          "name" => "locked_and_unconfirmed_account_blocked",
          "password_matches" => true,
          "access_locked" => true,
          "confirmed" => false,
          "confirmation_required" => true,
          "authenticated" => false
        },
        {
          "name" => "wrong_password_rejected",
          "password_matches" => false,
          "access_locked" => false,
          "confirmed" => true,
          "confirmation_required" => true,
          "authenticated" => false
        },
        {
          "name" => "unlocked_account_when_confirmation_not_required_allowed",
          "password_matches" => true,
          "access_locked" => false,
          "confirmed" => false,
          "confirmation_required" => false,
          "authenticated" => true
        }
      ]

      base.merge(
        "status" => "checked",
        "checked" => true,
        "refuted" => false,
        "fail_closed" => false,
        "fail_closed_reason" => nil,
        "devise_guard_symbols_verified" => symbols_verified,
        "account_guard_checks" => checks
      )
    end

    def build_dynamic_metaprogramming_scenario(base, pundit_sites, devise_sites)
      all_sites = pundit_sites + devise_sites
      base.merge(
        "status" => "unknown",
        "checked" => false,
        "refuted" => false,
        "fail_closed" => true,
        "fail_closed_reason" => all_sites.empty? ? "has_explicit_spec_false" : "dynamic_metaprogramming_detected",
        "pundit_dynamic_metaprogramming_sites" => pundit_sites,
        "devise_dynamic_metaprogramming_sites" => devise_sites,
        "dynamic_metaprogramming_sites" => all_sites
      )
    end

    # ---- Lean 4 certificate generation ----

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/RealOssPunditDeviseExtraction.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def lean(report)
      raise ArgumentError, "report must be a Hash" unless Hash === report

      scenario = report.fetch("scenario")
      body =
        case scenario
        when "real_pundit_authorization_prism_extraction"
          lean_pundit_authorization(report)
        when "real_devise_authentication_prism_extraction"
          lean_devise_authentication(report)
        when "pundit_missing_verify_authorized_counterexample"
          lean_pundit_bypass_counterexample(report)
        when "devise_locked_or_unconfirmed_account_guard_check"
          lean_devise_lockable_confirmable(report)
        when "real_pundit_devise_dynamic_metaprog_fail_closed"
          lean_dynamic_metaprogramming(report)
        else
          raise ArgumentError, "unsupported scenario"
        end

      "#{base_lean}\nopen RealOssPunditDeviseExtraction\n\n#{body}"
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

    def lean_pundit_outcome(outcome)
      case outcome.to_s
      when "allowed_mutated"
        "PunditOutcome.allowedMutated"
      when "not_authorized_error"
        "PunditOutcome.notAuthorizedError"
      when "authorization_not_performed_error"
        "PunditOutcome.authorizationNotPerformedError"
      else
        raise ArgumentError, "unsupported pundit outcome: #{outcome}"
      end
    end

    def lean_dynamic_kind(method_name)
      case method_name.to_s
      when "send"          then "DynamicMetaKind.sendCall"
      when "public_send"   then "DynamicMetaKind.publicSendCall"
      when "define_method" then "DynamicMetaKind.defineMethodCall"
      when "class_eval"    then "DynamicMetaKind.classEvalCall"
      when "instance_eval" then "DynamicMetaKind.instanceEvalCall"
      when "eval"          then "DynamicMetaKind.evalCall"
      else raise ArgumentError, "unsupported dynamic method: #{method_name}"
      end
    end

    def lean_expected_status(scenario)
      case scenario
      when "pundit_missing_verify_authorized_counterexample"
        "refuted"
      when "real_pundit_devise_dynamic_metaprog_fail_closed"
        "unknown"
      else
        "checked"
      end
    end

    def lean_common(report)
      summary = report.fetch("extraction_summary")
      repos = report.fetch("upstream_repos")
      pundit = repos.fetch("pundit")
      devise = repos.fetch("devise")
      expected_status = lean_expected_status(report.fetch("scenario"))

      <<~LEAN
        def concreteReportedStatus : String := #{lean_string(report.fetch("status"))}
        def concreteExpectedStatus : String := #{lean_string(expected_status)}
        def concretePunditRepo : String := #{lean_string(pundit.fetch("repo"))}
        def concretePunditSpdx : String := #{lean_string(pundit.fetch("spdx_license"))}
        def concretePunditPinnedCommit : String := #{lean_string(pundit.fetch("pinned_commit_sha"))}
        def concretePunditVerifiedCommit : String := #{lean_string(pundit.fetch("verified_commit_sha"))}
        def concreteDeviseRepo : String := #{lean_string(devise.fetch("repo"))}
        def concreteDeviseSpdx : String := #{lean_string(devise.fetch("spdx_license"))}
        def concreteDevisePinnedCommit : String := #{lean_string(devise.fetch("pinned_commit_sha"))}
        def concreteDeviseVerifiedCommit : String := #{lean_string(devise.fetch("verified_commit_sha"))}
        def concretePrismVersion : String := #{lean_string(report.fetch("prism_version"))}
        def concreteNormativeApproved : Bool := #{lean_bool(report.fetch("normative_approved"))}
        def concreteHumanEval : String := #{lean_string(report.fetch("human_understanding_evaluation"))}
        def concreteArbitraryUnseen : String := #{lean_string(report.fetch("arbitrary_unseen_oss_rails_app_without_spec"))}
        def concreteSqlStored : Bool := #{lean_bool(report.fetch("sql_text_stored"))}
        def concreteSourceStored : Bool := #{lean_bool(report.fetch("source_code_stored"))}
        def concreteAllParsedOk : Bool := #{lean_bool(summary.fetch("all_files_parsed_ok"))}
        def concretePunditFileCount : Nat := #{lean_nat(summary.fetch("pundit_files"))}
        def concreteDeviseControllerCount : Nat := #{lean_nat(summary.fetch("devise_controller_files"))}
        def concreteDeviseModelCount : Nat := #{lean_nat(summary.fetch("devise_model_files"))}

        theorem concreteRealOssPunditDeviseCommonProvenance :
            concreteReportedStatus = concreteExpectedStatus /\\
            concretePunditRepo = pinnedPunditRepo /\\
            concretePunditSpdx = pinnedPunditSpdx /\\
            concretePunditPinnedCommit = pinnedPunditCommit /\\
            concretePunditVerifiedCommit = pinnedPunditCommit /\\
            concreteDeviseRepo = pinnedDeviseRepo /\\
            concreteDeviseSpdx = pinnedDeviseSpdx /\\
            concreteDevisePinnedCommit = pinnedDeviseCommit /\\
            concreteDeviseVerifiedCommit = pinnedDeviseCommit /\\
            concretePrismVersion = "2.1.0" /\\
            concreteNormativeApproved = false /\\
            concreteHumanEval = "not_run" /\\
            concreteArbitraryUnseen = "unknown" /\\
            concreteSqlStored = false /\\
            concreteSourceStored = false /\\
            concreteAllParsedOk = true /\\
            concretePunditFileCount > 0 /\\
            concreteDeviseControllerCount > 0 /\\
            concreteDeviseModelCount > 0 := by
          decide

        theorem concreteRealOssNonNormativeInstance (s : AstExtractionSummary) :
            (evaluateRealOssPairBoundaries s).normativeApproved = false /\\
            (evaluateRealOssPairBoundaries s).humanUnderstanding = HumanUnderstanding.notRun /\\
            (evaluateRealOssPairBoundaries s).arbitraryUnseenWithoutSpec = ExtractionVerdict.unknown :=
          real_oss_pundit_devise_extraction_remains_non_normative s
      LEAN
    end

    def lean_pundit_authorization(report)
      summary = report.fetch("extraction_summary")
      syms = report.fetch("pundit_symbols_verified")
      probes = report.fetch("pundit_authorization_probes")

      probe_theorems = probes.each_with_index.map do |p, idx|
        <<~LEAN
          theorem concretePunditAuthorizationProbe#{idx} :
              let res := executePunditMutation
                { ownerId := #{lean_nat(p.fetch("record_owner_id"))},
                  version := #{lean_nat(p.fetch("initial_version"))} }
                { actorId := #{lean_nat(p.fetch("actor_id"))},
                  actorIsAdmin := #{lean_bool(p.fetch("actor_is_admin"))},
                  recordOwnerId := #{lean_nat(p.fetch("record_owner_id"))},
                  actionName := #{lean_string(p.fetch("action"))},
                  callsAuthorize := #{lean_bool(p.fetch("calls_authorize"))},
                  enforcesVerifyAuthorized := #{lean_bool(p.fetch("enforces_verify_authorized"))} }
              res.2 = #{lean_pundit_outcome(p.fetch("outcome"))} /\\
              res.1.version = #{lean_nat(p.fetch("final_version"))} := by
            decide
        LEAN
      end

      <<~LEAN
        #{lean_common(report)}

        def concretePunditClassCount : Nat := #{lean_nat(summary.fetch("pundit_classes"))}
        def concretePunditModuleCount : Nat := #{lean_nat(summary.fetch("pundit_modules"))}
        def concretePunditAuthorizeExtracted : Bool := #{lean_bool(syms.fetch("authorize_method_extracted"))}
        def concretePunditVerifyAuthorizedExtracted : Bool := #{lean_bool(syms.fetch("verify_authorized_method_extracted"))}
        def concretePunditNotAuthorizedErrorExtracted : Bool := #{lean_bool(syms.fetch("not_authorized_error_class_extracted"))}
        def concretePunditAuthNotPerformedErrorExtracted : Bool := #{lean_bool(syms.fetch("authorization_not_performed_error_class_extracted"))}

        theorem concretePunditExtractionCounts :
            concretePunditFileCount = 11 /\\
            concretePunditClassCount = 11 /\\
            concretePunditModuleCount = 20 /\\
            concretePunditAuthorizeExtracted = true /\\
            concretePunditVerifyAuthorizedExtracted = true /\\
            concretePunditNotAuthorizedErrorExtracted = true /\\
            concretePunditAuthNotPerformedErrorExtracted = true := by
          decide

        #{probe_theorems.join("\n")}

        theorem concretePunditEnforcesPolicyInstance
            (st : RecordState) (req : PunditRequest)
            (hVerify : req.enforcesVerifyAuthorized = true) :
            (req.callsAuthorize = true -> punditPolicyPermits req = false ->
              (executePunditMutation st req).2 = PunditOutcome.notAuthorizedError /\\
              (executePunditMutation st req).1 = st) /\\
            (req.callsAuthorize = false ->
              (executePunditMutation st req).2 = PunditOutcome.authorizationNotPerformedError /\\
              (executePunditMutation st req).1 = st) /\\
            ((executePunditMutation st req).2 = PunditOutcome.allowedMutated ->
              req.callsAuthorize = true /\\ punditPolicyPermits req = true) :=
          pundit_authorize_and_verify_authorized_enforces_policy st req hVerify
      LEAN
    end

    def lean_devise_authentication(report)
      summary = report.fetch("extraction_summary")
      hooks = report.fetch("devise_hooks_verified")
      checks = report.fetch("devise_auth_guard_checks")

      check_theorems = checks.each_with_index.map do |c, idx|
        <<~LEAN
          theorem concreteDeviseAuthGuardCheck#{idx} :
              allowDeviseControllerRequest
                { controllerName := #{lean_string(c.fetch("controller"))},
                  hasAuthenticateUserBeforeAction := true,
                  skippedAuthActions := [] }
                { actionName := #{lean_string(c.fetch("action"))},
                  authenticated := #{lean_bool(c.fetch("authenticated"))} } =
                #{lean_bool(c.fetch("allowed"))} := by
            decide
        LEAN
      end

      <<~LEAN
        #{lean_common(report)}

        def concreteDeviseClassCount : Nat := #{lean_nat(summary.fetch("devise_classes"))}
        def concreteDeviseModuleCount : Nat := #{lean_nat(summary.fetch("devise_modules"))}
        def concreteDeviseTotalBeforeHooks : Nat := #{lean_nat(summary.fetch("devise_total_before_action_hooks"))}
        def concreteDeviseValidatesCount : Nat := #{lean_nat(summary.fetch("devise_validates_calls"))}
        def concreteDeviseAuthScopeExtracted : Bool := #{lean_bool(hooks.fetch("registrations_authenticate_scope_hook_extracted"))}
        def concreteDeviseValidatableMacrosExtracted : Bool := #{lean_bool(hooks.fetch("validatable_model_macros_extracted"))}

        theorem concreteDeviseExtractionCounts :
            concreteDeviseControllerCount = 6 /\\
            concreteDeviseModelCount = 11 /\\
            concreteDeviseClassCount = 6 /\\
            concreteDeviseModuleCount = 43 /\\
            concreteDeviseTotalBeforeHooks = 10 /\\
            concreteDeviseValidatesCount = 6 /\\
            concreteDeviseAuthScopeExtracted = true /\\
            concreteDeviseValidatableMacrosExtracted = true := by
          decide

        #{check_theorems.join("\n")}

        theorem concreteDeviseBlocksAnonymousInstance
            (req : DeviseHttpRequest) (hAnon : req.authenticated = false) :
            allowDeviseControllerRequest guardedDeviseController req = false :=
          (devise_before_action_authenticate_user_blocks_anonymous
            guardedDeviseController req rfl rfl).1 hAnon
      LEAN
    end

    def lean_pundit_bypass_counterexample(report)
      cx = report.fetch("pundit_bypass_counterexample")

      <<~LEAN
        #{lean_common(report)}

        def concreteCxState : RecordState :=
          { ownerId := #{lean_nat(cx.fetch("record_owner_id"))},
            version := #{lean_nat(cx.fetch("initial_version"))} }

        def concreteCxGuardedReq : PunditRequest :=
          { actorId := #{lean_nat(cx.fetch("actor_id"))},
            actorIsAdmin := #{lean_bool(cx.fetch("actor_is_admin"))},
            recordOwnerId := #{lean_nat(cx.fetch("record_owner_id"))},
            actionName := #{lean_string(cx.fetch("action"))},
            callsAuthorize := #{lean_bool(cx.fetch("calls_authorize"))},
            enforcesVerifyAuthorized := #{lean_bool(cx.fetch("guarded_enforces_verify_authorized"))} }

        def concreteCxBypassedReq : PunditRequest :=
          { actorId := #{lean_nat(cx.fetch("actor_id"))},
            actorIsAdmin := #{lean_bool(cx.fetch("actor_is_admin"))},
            recordOwnerId := #{lean_nat(cx.fetch("record_owner_id"))},
            actionName := #{lean_string(cx.fetch("action"))},
            callsAuthorize := #{lean_bool(cx.fetch("calls_authorize"))},
            enforcesVerifyAuthorized := #{lean_bool(cx.fetch("bypassed_enforces_verify_authorized"))} }

        def concreteCxVerifyPresent : Bool := #{lean_bool(cx.fetch("verify_authorized_present_in_upstream_pundit"))}

        theorem concretePunditMissingVerifyAuthorizedCounterexample :
            concreteCxVerifyPresent = true /\\
            punditPolicyPermits concreteCxBypassedReq = false /\\
            (executePunditMutation concreteCxState concreteCxGuardedReq).2 = #{lean_pundit_outcome(cx.fetch("guarded_outcome"))} /\\
            (executePunditMutation concreteCxState concreteCxGuardedReq).1.version = #{lean_nat(cx.fetch("guarded_final_version"))} /\\
            (executePunditMutation concreteCxState concreteCxBypassedReq).2 = #{lean_pundit_outcome(cx.fetch("bypassed_outcome"))} /\\
            (executePunditMutation concreteCxState concreteCxBypassedReq).1.version = #{lean_nat(cx.fetch("bypassed_final_version"))} /\\
            #{lean_pundit_outcome(cx.fetch("guarded_outcome"))} = PunditOutcome.authorizationNotPerformedError /\\
            #{lean_pundit_outcome(cx.fetch("bypassed_outcome"))} = PunditOutcome.allowedMutated := by
          decide

        theorem concretePunditBypassTheoremInstance :
            exists (st : RecordState) (guarded bypassed : PunditRequest),
              punditPolicyPermits bypassed = false /\\
              bypassed.callsAuthorize = false /\\
              bypassed.enforcesVerifyAuthorized = false /\\
              guarded.enforcesVerifyAuthorized = true /\\
              (executePunditMutation st guarded).2 = PunditOutcome.authorizationNotPerformedError /\\
              (executePunditMutation st guarded).1.version = st.version /\\
              (executePunditMutation st bypassed).2 = PunditOutcome.allowedMutated /\\
              (executePunditMutation st bypassed).1.version = st.version + 1 :=
          pundit_missing_verify_authorized_bypass_counterexample
      LEAN
    end

    def lean_devise_lockable_confirmable(report)
      syms = report.fetch("devise_guard_symbols_verified")
      checks = report.fetch("account_guard_checks")

      check_theorems = checks.each_with_index.map do |c, idx|
        <<~LEAN
          theorem concreteDeviseAccountGuardCheck#{idx} :
              authenticateDeviseAccount
                { passwordMatches := #{lean_bool(c.fetch("password_matches"))},
                  accessLocked := #{lean_bool(c.fetch("access_locked"))},
                  confirmed := #{lean_bool(c.fetch("confirmed"))},
                  confirmationRequired := #{lean_bool(c.fetch("confirmation_required"))} } =
                #{lean_bool(c.fetch("authenticated"))} := by
            decide
        LEAN
      end

      <<~LEAN
        #{lean_common(report)}

        def concreteLockableAccessLocked : Bool := #{lean_bool(syms.fetch("lockable_access_locked_extracted"))}
        def concreteLockableActiveForAuth : Bool := #{lean_bool(syms.fetch("lockable_active_for_authentication_extracted"))}
        def concreteConfirmableConfirmed : Bool := #{lean_bool(syms.fetch("confirmable_confirmed_extracted"))}
        def concreteConfirmableActiveForAuth : Bool := #{lean_bool(syms.fetch("confirmable_active_for_authentication_extracted"))}
        def concreteDbAuthValidPassword : Bool := #{lean_bool(syms.fetch("database_authenticatable_valid_password_extracted"))}

        theorem concreteDeviseLockableConfirmableExtracted :
            concreteLockableAccessLocked = true /\\
            concreteLockableActiveForAuth = true /\\
            concreteConfirmableConfirmed = true /\\
            concreteConfirmableActiveForAuth = true /\\
            concreteDbAuthValidPassword = true := by
          decide

        #{check_theorems.join("\n")}

        theorem concreteDeviseLockableConfirmableInstance (acct : DeviseAccount) :
            (acct.accessLocked = true -> authenticateDeviseAccount acct = false) /\\
            (acct.confirmationRequired = true -> acct.confirmed = false ->
              authenticateDeviseAccount acct = false) /\\
            (authenticateDeviseAccount acct = true ->
              acct.passwordMatches = true /\\
              acct.accessLocked = false /\\
              (acct.confirmationRequired = true -> acct.confirmed = true)) :=
          devise_lockable_and_confirmable_guards_block_locked_account acct
      LEAN
    end

    def lean_dynamic_metaprogramming(report)
      pundit_sites = report.fetch("pundit_dynamic_metaprogramming_sites")
      devise_sites = report.fetch("devise_dynamic_metaprogramming_sites")
      sites = report.fetch("dynamic_metaprogramming_sites")
      raise ArgumentError, "expected dynamic metaprogramming sites in both repos" if pundit_sites.empty? || devise_sites.empty?

      first = sites.first
      lean_sites = sites.map do |s|
        "{ repoSlug := #{lean_string(s.fetch('repo_slug'))}, " \
          "relPath := #{lean_string(s.fetch('rel_path'))}, " \
          "kind := #{lean_dynamic_kind(s.fetch('method'))}, " \
          "line := #{lean_nat(s.fetch('line'))} }"
      end

      <<~LEAN
        #{lean_common(report)}

        def concreteDynamicSiteFirst : DynamicMetaSite :=
          { repoSlug := #{lean_string(first.fetch("repo_slug"))},
            relPath := #{lean_string(first.fetch("rel_path"))},
            kind := #{lean_dynamic_kind(first.fetch("method"))},
            line := #{lean_nat(first.fetch("line"))} }

        def concreteDynamicSites : List DynamicMetaSite :=
          [#{lean_sites.join(", ")}]

        def concretePunditDynamicCount : Nat := #{lean_nat(pundit_sites.size)}
        def concreteDeviseDynamicCount : Nat := #{lean_nat(devise_sites.size)}

        def concreteExtractionSummary : AstExtractionSummary :=
          { parseOk := true,
            hasExplicitSpec := true,
            dynamicSites := concreteDynamicSites }

        def concreteFailClosedFlag : Bool := #{lean_bool(report.fetch("fail_closed"))}
        def concreteFailClosedReason : String := #{lean_string(report.fetch("fail_closed_reason"))}

        theorem concreteDynamicMetaprogrammingFailClosed :
            concreteFailClosedFlag = true /\\
            concreteFailClosedReason = "dynamic_metaprogramming_detected" /\\
            concretePunditDynamicCount > 0 /\\
            concreteDeviseDynamicCount > 0 /\\
            concreteDynamicSites.length > 0 /\\
            evaluateExtractionVerdict concreteExtractionSummary = ExtractionVerdict.unknown /\\
            Not (evaluateExtractionVerdict concreteExtractionSummary = ExtractionVerdict.proved) := by
          have hBase : concreteFailClosedFlag = true /\\
              concreteFailClosedReason = "dynamic_metaprogramming_detected" /\\
              concretePunditDynamicCount > 0 /\\
              concreteDeviseDynamicCount > 0 /\\
              concreteDynamicSites.length > 0 := by decide
          have hMem : List.Mem concreteDynamicSiteFirst concreteExtractionSummary.dynamicSites :=
            List.Mem.head _
          have hFail := dynamic_metaprogramming_in_pundit_devise_fails_closed
            concreteExtractionSummary concreteDynamicSiteFirst hMem
          exact And.intro hBase.1
            (And.intro hBase.2.1
              (And.intro hBase.2.2.1
                (And.intro hBase.2.2.2.1
                  (And.intro hBase.2.2.2.2 hFail))))
      LEAN
    end
  end
end
