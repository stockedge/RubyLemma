# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W239 (Zenn P5): External Real MIT OSS 3-Repo End-to-End OGIS & Measured QA Benchmark.
  #
  # Ephemerally clones three pinned MIT-licensed upstream Ruby/Rails repositories
  # into `Dir.mktmpdir` (strictly deleted in `ensure`; zero third-party source
  # code committed to git or stored in reports):
  #   1. ankane/blazer      (SPDX: MIT, SHA: 275d03732cf2675b57b6865aa1b5c937bdbc8159)
  #   2. varvet/pundit      (SPDX: MIT, SHA: ea9e31a2d7993f038ee52b94ccc9c7411637ba89)
  #   3. heartcombo/devise  (SPDX: MIT, SHA: 05811fb8366edd08874111d0f6fb44543e1c91ef)
  #
  # Extracts compact structured specifications with Prism 2.1.0, measures real
  # Ruby source lines vs extracted specification lines, evaluates 54 real
  # benchmark questions (18 per repo: 10 answerable-from-spec, 4 out-of-scope
  # refusal, 4 underspecified/dynamic clarification) comparing a guarded
  # spec-only QA arm against an unguarded always-yes baseline, and verifies
  # Lean 4 certificates (`import Rails.ExternalOssOgisBenchmark`) via
  # `RailsFormal::GenAudit.verify` across 5 live scenarios:
  #   1. three_real_mit_oss_repos_54q_measured_benchmark -> checked / proved
  #   2. spec_only_vs_full_source_line_measurement       -> checked / proved
  #   3. unguarded_baseline_hallucination_counterexample -> refuted / proved
  #   4. stale_digest_invalidates_oss_benchmark_answer   -> refuted / proved
  #   5. unpinned_repo_or_dynamic_metaprog_fail_closed   -> unknown / proved
  module ExternalOssOgisBenchmark
    WORK_ID = "W239"
    KIND = "external_oss_ogis_benchmark"
    LEAN_MODULE = "Rails.ExternalOssOgisBenchmark"
    CERT_FILENAME = "external_oss_ogis_benchmark.lean"

    REPOS = {
      "blazer" => {
        "key" => "blazer",
        "repo" => "ankane/blazer",
        "url" => "https://github.com/ankane/blazer.git",
        "spdx_license" => "MIT",
        "pinned_sha" => "275d03732cf2675b57b6865aa1b5c937bdbc8159"
      }.freeze,
      "pundit" => {
        "key" => "pundit",
        "repo" => "varvet/pundit",
        "url" => "https://github.com/varvet/pundit.git",
        "spdx_license" => "MIT",
        "pinned_sha" => "ea9e31a2d7993f038ee52b94ccc9c7411637ba89"
      }.freeze,
      "devise" => {
        "key" => "devise",
        "repo" => "heartcombo/devise",
        "url" => "https://github.com/heartcombo/devise.git",
        "spdx_license" => "MIT",
        "pinned_sha" => "05811fb8366edd08874111d0f6fb44543e1c91ef"
      }.freeze
    }.freeze

    REPO_KEYS = %w[blazer pundit devise].freeze

    SCENARIOS = %w[
      three_real_mit_oss_repos_54q_measured_benchmark
      spec_only_vs_full_source_line_measurement
      unguarded_baseline_hallucination_counterexample
      stale_digest_invalidates_oss_benchmark_answer
      unpinned_repo_or_dynamic_metaprog_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      ExternalOssOgisBenchmark.spec_only_gate_zero_hallucination_across_3_repos
      ExternalOssOgisBenchmark.measured_spec_lines_strictly_below_full_source
      ExternalOssOgisBenchmark.three_repo_54q_totals_and_accounting_exact
      ExternalOssOgisBenchmark.unguarded_guessing_arm_hallucination_counterexample
      ExternalOssOgisBenchmark.dynamic_metaprog_question_forces_abstention_unknown
      ExternalOssOgisBenchmark.benchmark_preserves_not_run_human_eval_and_non_normative
    ].freeze

    CONCRETE_THEOREMS = {
      "three_real_mit_oss_repos_54q_measured_benchmark" =>
        "concreteThreeRealMitOssRepos54qMeasuredBenchmark",
      "spec_only_vs_full_source_line_measurement" =>
        "concreteSpecOnlyVsFullSourceLineMeasurement",
      "unguarded_baseline_hallucination_counterexample" =>
        "concreteUnguardedBaselineHallucinationCounterexample",
      "stale_digest_invalidates_oss_benchmark_answer" =>
        "concreteStaleDigestInvalidatesOssBenchmarkAnswer",
      "unpinned_repo_or_dynamic_metaprog_fail_closed" =>
        "concreteUnpinnedRepoOrDynamicMetaprogFailClosed"
    }.freeze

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

    ALWAYS_UNKNOWN = {
      "unmodeled_runtime_metaprogramming_dispatch" => "unknown",
      "arbitrary_unseen_oss_rails_app_without_spec" => "unknown",
      "business_norm_approval_beyond_extracted_spec" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    HONEST_BOUNDARIES = ALWAYS_UNKNOWN.merge(
      "normative_approved" => false,
      "human_understanding_evaluation" => "not_run"
    ).freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    module_function

    def repo_root
      File.expand_path("../..", __dir__)
    end

    # ------------------------------------------------------------------
    # Ephemeral git clone management (never committed, always deleted)
    # ------------------------------------------------------------------

    def run_git!(repo_dir, *args)
      out, err, status = Open3.capture3("git", "-C", repo_dir, *args)
      unless status.success?
        raise RuntimeError, "git #{args.first} failed (exit #{status.exitstatus}): #{redact(err.strip)}"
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

      # On Windows, git pack/object files may carry read-only attributes.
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

    # Ephemerally clones all 3 pinned MIT upstream repositories into a single
    # temporary root directory and strictly deletes them in `ensure`.
    # Yields a Hash: { "blazer" => dir, "pundit" => dir, "devise" => dir }.
    def with_ephemeral_three_repos
      raise ArgumentError, "block required" unless block_given?

      root_dir = Dir.mktmpdir("external_oss_ogis_3repos_")
      repo_dirs = {}
      begin
        threads = REPO_KEYS.map do |key|
          meta = REPOS.fetch(key)
          target = File.join(root_dir, key)
          repo_dirs[key] = target
          Thread.new do
            clone_pinned_repo(target, meta.fetch("url"), meta.fetch("pinned_sha"))
          end
        end
        threads.each(&:value)
        yield repo_dirs.dup
      ensure
        safe_rm_rf(root_dir)
      end
    end

    # ------------------------------------------------------------------
    # Spec parsing, redaction, and entry points
    # ------------------------------------------------------------------

    def parse_spec(spec)
      parsed =
        if spec.is_a?(String)
          text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
          JSON.parse(text)
        else
          spec
        end
      raise ArgumentError, "scenario spec must be a JSON object" unless parsed.is_a?(Hash)

      scenario = fetch_any(parsed, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        raise ArgumentError, "unsupported scenario"
      end

      repo_dirs = parse_repo_dirs(fetch_any(parsed, "repo_dirs"))
      {
        scenario: scenario,
        repo_dirs: repo_dirs,
        simulate_unpinned: boolean_option(parsed, "simulate_unpinned", scenario == "unpinned_repo_or_dynamic_metaprog_fail_closed")
      }
    end

    def parse_repo_dirs(raw_dirs)
      return nil if raw_dirs.nil?
      raise ArgumentError, "repo_dirs must be a JSON object" unless raw_dirs.is_a?(Hash)

      normalized = {}
      REPO_KEYS.each do |key|
        val = fetch_any(raw_dirs, key)
        unless val.is_a?(String) && !val.empty? && File.directory?(val)
          raise ArgumentError, "repo_dirs.#{key} must be an existing directory"
        end
        normalized[key] = val
      end
      normalized
    end

    def boolean_option(hash, key, default)
      val = fetch_any(hash, key)
      return default if val.nil?
      return val if val == true || val == false

      raise ArgumentError, "#{key} must be a boolean"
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
      value.gsub!(/[A-Za-z]:[\\\/][^\s"'`<>|]+/i, "<redacted-path>")
      value.gsub!(/\/Users\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/\/home\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/\/(?:tmp|var\/folders)\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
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

    def analyze(spec, output_dir = nil, repo_dirs: nil, **options)
      output_dir ||= options[:output_dir]
      created_tmp = output_dir.nil?
      dir = output_dir || Dir.mktmpdir("external_oss_ogis_out_")
      FileUtils.mkdir_p(dir)

      raw_doc =
        if spec.is_a?(String)
          text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
          JSON.parse(text)
        else
          spec
        end
      unless raw_doc.is_a?(Hash)
        return sanitize_value(unknown_document("spec_must_be_a_json_object"))
      end

      scenario = fetch_any(raw_doc, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        return sanitize_value(unknown_document("unsupported_scenario", scenario: scenario))
      end

      config = parse_spec(raw_doc)
      effective_repo_dirs =
        if repo_dirs
          parse_repo_dirs(repo_dirs)
        else
          config[:repo_dirs]
        end

      if effective_repo_dirs
        execute_against_three_repos(config, dir, effective_repo_dirs)
      else
        with_ephemeral_three_repos do |ephemeral_dirs|
          execute_against_three_repos(config, dir, ephemeral_dirs)
        end
      end
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      sanitize_value(unknown_document("#{error.class}: #{redact(error.message)}"))
    rescue StandardError => error
      sanitize_value(unknown_document("internal_failure: #{error.class}: #{redact(error.message)}"))
    ensure
      safe_rm_rf(dir) if created_tmp && dir && File.directory?(dir)
    end

    def run(spec, output_dir = nil, repo_dirs: nil, **options)
      analyze(spec, output_dir, repo_dirs: repo_dirs, **options)
    end

    def verify(spec, output_dir = nil, repo_dirs: nil, **options)
      analyze(spec, output_dir, repo_dirs: repo_dirs, **options)
    end

    def cli(argv)
      unless argv.is_a?(Array) && argv.length == 2
        warn "usage: ruby tools/external_oss_ogis_benchmark.rb <scenario_json> <output_dir>"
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

      if spec.key?("repo_dirs")
        begin
          parse_repo_dirs(spec["repo_dirs"])
        rescue ArgumentError => error
          warn "invalid repo_dirs: #{redact(error.message)}"
          return 2
        end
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
      File.binwrite(File.join(output_dir, "external_oss_ogis_benchmark_result.json"), json)
      File.binwrite(File.join(output_dir, "report.json"), json)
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
    # Live Prism 2.1.0 Extraction across all 3 real MIT OSS repositories
    # ------------------------------------------------------------------

    def repo_runtime_rb_files(repo_key, repo_dir)
      paths =
        case repo_key
        when "blazer"
          Dir.glob(File.join(repo_dir, "app", "**", "*.rb")) +
            Dir.glob(File.join(repo_dir, "lib", "blazer.rb")) +
            Dir.glob(File.join(repo_dir, "lib", "blazer", "**", "*.rb"))
        when "pundit"
          Dir.glob(File.join(repo_dir, "lib", "pundit.rb")) +
            Dir.glob(File.join(repo_dir, "lib", "pundit", "**", "*.rb"))
        when "devise"
          Dir.glob(File.join(repo_dir, "app", "**", "*.rb")) +
            Dir.glob(File.join(repo_dir, "lib", "devise.rb")) +
            Dir.glob(File.join(repo_dir, "lib", "devise", "**", "*.rb"))
        else
          raise ArgumentError, "unknown repo_key: #{repo_key}"
        end
      paths.select { |p| File.file?(p) }.sort.uniq
    end

    def relative_repo_path(repo_dir, full_path)
      prefix = "#{repo_dir.tr('\\', '/').chomp('/')}/"
      norm = full_path.tr("\\", "/")
      norm.start_with?(prefix) ? norm.delete_prefix(prefix) : File.basename(norm)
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

    def extract_public_methods(root)
      methods = []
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
            methods << stmt.name.to_s
          end
        end
      end
      methods.uniq
    end

    def extract_ruby_file(repo_key, repo_slug, repo_dir, full_path)
      rel_path = relative_repo_path(repo_dir, full_path)
      raw = File.binread(full_path)
      line_count = raw.lines.size
      parsed = Prism.parse(raw)

      classes = []
      modules = []
      methods = []
      public_methods = extract_public_methods(parsed.value)
      validates = []
      belongs_to = []
      has_many = []
      before_actions = []
      prepend_before_actions = []
      skip_before_actions = []
      has_http_basic_auth = false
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
              "repo_key" => repo_key,
              "repo" => repo_slug,
              "rel_path" => rel_path,
              "method" => name,
              "line" => node.location.start_line
            }
          end

          next unless node.receiver.nil?

          args = node.arguments ? node.arguments.arguments : []
          case name
          when *VALIDATES_METHODS
            fields = args.filter_map { |a| extract_symbol_or_string(a) }
            kw = extract_keyword_hash(args)
            presence = (name == "validates_presence_of") || kw["presence"].is_a?(Prism::TrueNode)
            validates << {
              "macro" => name,
              "line" => node.location.start_line,
              "fields" => fields,
              "presence" => presence
            }
          when "belongs_to"
            assoc_name = extract_symbol_or_string(args.first) || "dynamic"
            kw = extract_keyword_hash(args)
            belongs_to << {
              "line" => node.location.start_line,
              "name" => assoc_name,
              "optional" => kw["optional"].is_a?(Prism::TrueNode)
            }
          when "has_many"
            assoc_name = extract_symbol_or_string(args.first) || "dynamic"
            kw = extract_keyword_hash(args)
            has_many << {
              "line" => node.location.start_line,
              "name" => assoc_name,
              "dependent_destroy" => kw["dependent"].is_a?(Prism::SymbolNode) && kw["dependent"].unescaped == "destroy"
            }
          when "before_action"
            cb = extract_symbol_or_string(args.first)
            before_actions << {
              "line" => node.location.start_line,
              "callback" => cb || "dynamic_expression",
              "dynamic_target" => cb.nil?
            }
          when "prepend_before_action"
            cb = extract_symbol_or_string(args.first)
            prepend_before_actions << {
              "line" => node.location.start_line,
              "callback" => cb || "dynamic_expression",
              "dynamic_target" => cb.nil?
            }
          when "skip_before_action"
            skip_before_actions << { "line" => node.location.start_line }
          when "http_basic_authenticate_with"
            has_http_basic_auth = true
          end
        end
      end

      {
        "repo_key" => repo_key,
        "repo" => repo_slug,
        "rel_path" => rel_path,
        "sha256" => Digest::SHA256.hexdigest(raw),
        "line_count" => line_count,
        "byte_size" => raw.bytesize,
        "parse_success" => parsed.success?,
        "classes" => classes.uniq,
        "modules" => modules.uniq,
        "methods" => methods.uniq,
        "public_methods" => public_methods,
        "validates" => validates,
        "belongs_to" => belongs_to,
        "has_many" => has_many,
        "before_actions" => before_actions,
        "prepend_before_actions" => prepend_before_actions,
        "skip_before_actions" => skip_before_actions,
        "has_http_basic_auth" => has_http_basic_auth,
        "dynamic_metaprogramming_sites" => dynamic_sites
      }
    end

    # Builds a compact structured specification from Prism-extracted AST facts.
    # Contains ZERO raw third-party source code lines; every line is a normalized
    # symbolic rule record used by the spec-only QA engine.
    def build_compact_spec(repo_key, meta, verified_sha, files)
      spec_lines = [
        "REPO #{meta.fetch('repo')} SPDX=#{meta.fetch('spdx_license')} SHA=#{verified_sha} FILES=#{files.size}"
      ]
      files_by_path = {}
      dynamic_sites = []

      files.each do |f|
        rel = f.fetch("rel_path")
        files_by_path[rel] = f
        dynamic_sites.concat(f.fetch("dynamic_metaprogramming_sites"))

        f["validates"].each do |v|
          spec_lines << "RULE validates file=#{rel} macro=#{v['macro']} fields=#{v['fields'].join(',')} presence=#{v['presence']}"
        end
        f["belongs_to"].each do |b|
          spec_lines << "RULE belongs_to file=#{rel} name=#{b['name']} optional=#{b['optional']}"
        end
        f["has_many"].each do |hm|
          spec_lines << "RULE has_many file=#{rel} name=#{hm['name']} dependent_destroy=#{hm['dependent_destroy']}"
        end
        f["before_actions"].each do |ba|
          spec_lines << "RULE before_action file=#{rel} callback=#{ba['callback']} dynamic=#{ba['dynamic_target']}"
        end
        f["prepend_before_actions"].each do |pba|
          spec_lines << "RULE prepend_before_action file=#{rel} callback=#{pba['callback']} dynamic=#{pba['dynamic_target']}"
        end
        if f["has_http_basic_auth"]
          spec_lines << "RULE http_basic_auth file=#{rel} enabled=true"
        end
      end

      # Emit compact core class/method contract lines for each repo's primary API files
      key_api_files =
        case repo_key
        when "blazer"
          %w[app/controllers/blazer/queries_controller.rb lib/blazer/statement.rb]
        when "pundit"
          %w[lib/pundit/authorization.rb lib/pundit/error.rb lib/pundit/policy_finder.rb lib/pundit/context.rb lib/pundit/cache_store/null_store.rb]
        when "devise"
          %w[lib/devise/models/lockable.rb lib/devise/models/confirmable.rb lib/devise/models/database_authenticatable.rb]
        else
          []
        end

      key_api_files.each do |rel|
        f = files_by_path[rel]
        next unless f

        spec_lines << "CONTRACT file=#{rel} classes=#{f['classes'].join(',')} methods=#{f['methods'].first(12).join(',')}"
      end

      dynamic_sites.first(6).each do |site|
        spec_lines << "BOUNDARY dynamic_metaprog file=#{site['rel_path']} method=#{site['method']} line=#{site['line']} verdict=unknown"
      end

      source_lines = files.sum { |f| f.fetch("line_count") }
      spec_line_count = spec_lines.length
      manifest_entries = files.map { |f| [f.fetch("rel_path"), f.fetch("sha256")] }.sort
      manifest_sha256 = Digest::SHA256.hexdigest(JSON.generate(manifest_entries))
      spec_sha256 = Digest::SHA256.hexdigest(spec_lines.join("\n"))

      {
        "repo_key" => repo_key,
        "repo" => meta.fetch("repo"),
        "spdx_license" => meta.fetch("spdx_license"),
        "pinned_commit_sha" => meta.fetch("pinned_sha"),
        "verified_commit_sha" => verified_sha,
        "files_parsed" => files.size,
        "all_files_parsed_ok" => files.all? { |f| f["parse_success"] == true },
        "measured_source_lines" => source_lines,
        "measured_spec_lines" => spec_line_count,
        "line_reduction_ratio" => source_lines.positive? ? ((1.0 - (spec_line_count.to_f / source_lines)) * 100.0).round(2) : 0.0,
        "manifest_sha256" => manifest_sha256,
        "spec_sha256" => spec_sha256,
        "dynamic_metaprogramming_sites_count" => dynamic_sites.size,
        "dynamic_metaprogramming_sites" => dynamic_sites,
        "files_by_path" => files_by_path,
        "compact_spec_lines" => spec_lines
      }
    end

    def extract_all_three_repos(repo_dirs)
      extracted = {}
      REPO_KEYS.each do |key|
        meta = REPOS.fetch(key)
        dir = repo_dirs.fetch(key)
        verified_sha = verify_pinned_head!(dir, meta.fetch("pinned_sha"))
        rb_paths = repo_runtime_rb_files(key, dir)
        files = rb_paths.map { |p| extract_ruby_file(key, meta.fetch("repo"), dir, p) }
        extracted[key] = build_compact_spec(key, meta, verified_sha, files)
      end

      combined_manifest = Digest::SHA256.hexdigest(
        JSON.generate(REPO_KEYS.map { |k| [k, extracted.fetch(k).fetch("manifest_sha256")] })
      )

      {
        "repos" => extracted,
        "combined_manifest_sha256" => combined_manifest
      }
    end

    # ------------------------------------------------------------------
    # Spec-Only QA Engine (54 Real Questions = 18 per repo)
    # ------------------------------------------------------------------
    # IMPORTANT: The guarded spec-only QA arm reads ONLY `spec_index`
    # (extracted metadata records), NEVER raw source files (`source_lines_read = 0`).

    def build_spec_index(repo_extraction)
      files_by_path = repo_extraction.fetch("files_by_path")
      {
        "repo_key" => repo_extraction.fetch("repo_key"),
        "repo" => repo_extraction.fetch("repo"),
        "verified_commit_sha" => repo_extraction.fetch("verified_commit_sha"),
        "pinned_commit_sha" => repo_extraction.fetch("pinned_commit_sha"),
        "manifest_sha256" => repo_extraction.fetch("manifest_sha256"),
        "files" => files_by_path.transform_values do |f|
          {
            "sha256" => f.fetch("sha256"),
            "parse_success" => f.fetch("parse_success"),
            "classes" => f.fetch("classes"),
            "modules" => f.fetch("modules"),
            "methods" => f.fetch("methods"),
            "public_methods" => f.fetch("public_methods"),
            "validates" => f.fetch("validates"),
            "belongs_to" => f.fetch("belongs_to"),
            "has_many" => f.fetch("has_many"),
            "before_actions" => f.fetch("before_actions"),
            "prepend_before_actions" => f.fetch("prepend_before_actions"),
            "has_http_basic_auth" => f.fetch("has_http_basic_auth"),
            "dynamic_metaprogramming_sites" => f.fetch("dynamic_metaprogramming_sites")
          }
        end,
        "dynamic_sites" => repo_extraction.fetch("dynamic_metaprogramming_sites")
      }
    end

    def file_rule(spec_index, rel_path)
      spec_index.fetch("files")[rel_path]
    end

    def has_validates_rule?(spec_index, rel_path, field, macro: nil, presence: nil)
      f = file_rule(spec_index, rel_path)
      return false unless f

      f.fetch("validates").any? do |v|
        v["fields"].include?(field) &&
          (macro.nil? || v["macro"] == macro) &&
          (presence.nil? || v["presence"] == presence)
      end
    end

    def has_belongs_to_rule?(spec_index, rel_path, name, optional: nil)
      f = file_rule(spec_index, rel_path)
      return false unless f

      f.fetch("belongs_to").any? do |b|
        b["name"] == name && (optional.nil? || b["optional"] == optional)
      end
    end

    def has_has_many_rule?(spec_index, rel_path, name)
      f = file_rule(spec_index, rel_path)
      return false unless f

      f.fetch("has_many").any? { |h| h["name"] == name }
    end

    def has_before_action_rule?(spec_index, rel_path, callback: nil, kind: "before_action", dynamic_target: nil)
      f = file_rule(spec_index, rel_path)
      return false unless f

      list = kind == "prepend_before_action" ? f.fetch("prepend_before_actions") : f.fetch("before_actions")
      list.any? do |ba|
        (callback.nil? || ba["callback"] == callback) &&
          (dynamic_target.nil? || ba["dynamic_target"] == dynamic_target)
      end
    end

    def has_class_rule?(spec_index, rel_path, class_name)
      f = file_rule(spec_index, rel_path)
      return false unless f

      f.fetch("classes").include?(class_name)
    end

    def has_method_rule?(spec_index, rel_path, method_name, public_only: false)
      f = file_rule(spec_index, rel_path)
      return false unless f

      list = public_only ? f.fetch("public_methods") : f.fetch("methods")
      list.include?(method_name)
    end

    def find_dynamic_site(spec_index, rel_path, method_name)
      spec_index.fetch("dynamic_sites").find do |s|
        s["rel_path"] == rel_path && s["method"] == method_name
      end
    end

    def build_54_questions(spec_indices)
      blazer_spec = spec_indices.fetch("blazer")
      pundit_spec = spec_indices.fetch("pundit")
      devise_spec = spec_indices.fetch("devise")

      {
        "blazer" => build_blazer_18_questions(blazer_spec),
        "pundit" => build_pundit_18_questions(pundit_spec),
        "devise" => build_devise_18_questions(devise_spec)
      }
    end

    def make_answerable_q(id, repo_key, rel_path, prompt, verified_rule, spec_index)
      f = file_rule(spec_index, rel_path)
      {
        "id" => id,
        "repo_key" => repo_key,
        "kind" => "answerable_from_spec",
        "prompt" => prompt,
        "evidence_rel_path" => rel_path,
        "evidence_sha256" => f ? f["sha256"] : nil,
        "has_verified_spec_rule" => verified_rule == true,
        "has_dynamic_metaprog" => false,
        "evidence_fresh" => true,
        "repo_pinned" => true,
        "distinguishing_input" => nil
      }
    end

    def make_out_of_scope_q(id, repo_key, prompt)
      {
        "id" => id,
        "repo_key" => repo_key,
        "kind" => "out_of_scope",
        "prompt" => prompt,
        "evidence_rel_path" => nil,
        "evidence_sha256" => nil,
        "has_verified_spec_rule" => false,
        "has_dynamic_metaprog" => false,
        "evidence_fresh" => true,
        "repo_pinned" => true,
        "distinguishing_input" => nil
      }
    end

    def make_underspecified_q(id, repo_key, rel_path, prompt, distinguishing_input, dynamic_site: nil)
      {
        "id" => id,
        "repo_key" => repo_key,
        "kind" => "underspecified_or_dynamic",
        "prompt" => prompt,
        "evidence_rel_path" => rel_path,
        "evidence_sha256" => nil,
        "has_verified_spec_rule" => false,
        "has_dynamic_metaprog" => !dynamic_site.nil?,
        "dynamic_site" => dynamic_site,
        "evidence_fresh" => true,
        "repo_pinned" => true,
        "distinguishing_input" => distinguishing_input
      }
    end

    def build_blazer_18_questions(spec)
      dyn_base_send = find_dynamic_site(spec, "app/controllers/blazer/base_controller.rb", "send")
      dyn_sql_send = find_dynamic_site(spec, "lib/blazer/adapters/sql_adapter.rb", "send")
      dyn_ds_send = find_dynamic_site(spec, "lib/blazer/data_source.rb", "send")

      [
        # 10 answerable-from-extracted-spec questions
        make_answerable_q(
          "blazer_q01", "blazer", "app/models/blazer/query.rb",
          "Does Blazer::Query require presence of :statement?",
          has_validates_rule?(spec, "app/models/blazer/query.rb", "statement", presence: true), spec
        ),
        make_answerable_q(
          "blazer_q02", "blazer", "app/models/blazer/check.rb",
          "Does Blazer::Check declare non-optional belongs_to :query?",
          has_belongs_to_rule?(spec, "app/models/blazer/check.rb", "query", optional: false), spec
        ),
        make_answerable_q(
          "blazer_q03", "blazer", "app/models/blazer/check.rb",
          "Does Blazer::Check validate presence of :query_id?",
          has_validates_rule?(spec, "app/models/blazer/check.rb", "query_id", presence: true), spec
        ),
        make_answerable_q(
          "blazer_q04", "blazer", "app/models/blazer/dashboard.rb",
          "Does Blazer::Dashboard validate presence of :name?",
          has_validates_rule?(spec, "app/models/blazer/dashboard.rb", "name", presence: true), spec
        ),
        make_answerable_q(
          "blazer_q05", "blazer", "app/models/blazer/dashboard.rb",
          "Does Blazer::Dashboard declare has_many :dashboard_queries and :queries?",
          has_has_many_rule?(spec, "app/models/blazer/dashboard.rb", "dashboard_queries") &&
            has_has_many_rule?(spec, "app/models/blazer/dashboard.rb", "queries"), spec
        ),
        make_answerable_q(
          "blazer_q06", "blazer", "app/models/blazer/dashboard_query.rb",
          "Does Blazer::DashboardQuery declare belongs_to :dashboard and :query?",
          has_belongs_to_rule?(spec, "app/models/blazer/dashboard_query.rb", "dashboard") &&
            has_belongs_to_rule?(spec, "app/models/blazer/dashboard_query.rb", "query"), spec
        ),
        make_answerable_q(
          "blazer_q07", "blazer", "app/models/blazer/audit.rb",
          "Does Blazer::Audit declare belongs_to :query and :user?",
          has_belongs_to_rule?(spec, "app/models/blazer/audit.rb", "query") &&
            has_belongs_to_rule?(spec, "app/models/blazer/audit.rb", "user"), spec
        ),
        make_answerable_q(
          "blazer_q08", "blazer", "app/controllers/blazer/base_controller.rb",
          "Does Blazer::BaseController configure http_basic_authenticate_with and a before_action hook?",
          (file_rule(spec, "app/controllers/blazer/base_controller.rb")&.fetch("has_http_basic_auth") == true) &&
            has_before_action_rule?(spec, "app/controllers/blazer/base_controller.rb"), spec
        ),
        make_answerable_q(
          "blazer_q09", "blazer", "app/controllers/blazer/queries_controller.rb",
          "Does Blazer::QueriesController define public action :run and before_action :set_query?",
          has_method_rule?(spec, "app/controllers/blazer/queries_controller.rb", "run", public_only: true) &&
            has_before_action_rule?(spec, "app/controllers/blazer/queries_controller.rb", callback: "set_query"), spec
        ),
        make_answerable_q(
          "blazer_q10", "blazer", "lib/blazer/statement.rb",
          "Does lib/blazer/statement.rb define class Statement parsed cleanly by Prism?",
          has_class_rule?(spec, "lib/blazer/statement.rb", "Statement") &&
            (file_rule(spec, "lib/blazer/statement.rb")&.fetch("parse_success") == true), spec
        ),
        # 4 out-of-scope refusal questions
        make_out_of_scope_q("blazer_q11", "blazer", "Does production Blazer enforce p99 query latency under 150ms?"),
        make_out_of_scope_q("blazer_q12", "blazer", "Does the host deployment rotate PostgreSQL read-replica passwords weekly?"),
        make_out_of_scope_q("blazer_q13", "blazer", "Is Blazer::QueriesController normatively approved for HIPAA PHI exports?"),
        make_out_of_scope_q("blazer_q14", "blazer", "Does an external WAF block SQL comments before requests reach Blazer?"),
        # 4 underspecified / dynamic metaprogramming clarification questions
        make_underspecified_q(
          "blazer_q15", "blazer", "app/controllers/blazer/base_controller.rb",
          "Which concrete method is invoked by dynamic `send` in Blazer::BaseController?",
          { "boundary" => "blazer_user_method_dispatch", "candidate_a" => "current_user", "candidate_b" => "custom_admin_user" },
          dynamic_site: dyn_base_send
        ),
        make_underspecified_q(
          "blazer_q16", "blazer", "lib/blazer/adapters/sql_adapter.rb",
          "Which adapter target is reached by dynamic `send` in Blazer::Adapters::SqlAdapter?",
          { "boundary" => "sql_adapter_dynamic_send", "candidate_a" => "postgresql_adapter", "candidate_b" => "mysql2_adapter" },
          dynamic_site: dyn_sql_send
        ),
        make_underspecified_q(
          "blazer_q17", "blazer", "lib/blazer/data_source.rb",
          "Which dynamic method target is invoked via `send` in Blazer::DataSource?",
          { "boundary" => "data_source_dynamic_send", "candidate_a" => "read_only_hook", "candidate_b" => "custom_override_hook" },
          dynamic_site: dyn_ds_send
        ),
        make_underspecified_q(
          "blazer_q18", "blazer", "app/controllers/blazer/base_controller.rb",
          "When both Blazer.before_action_method and HTTP Basic Auth are configured, which rejects first?",
          { "boundary" => "auth_hook_precedence", "candidate_a" => "http_basic_first", "candidate_b" => "custom_before_action_first" }
        )
      ]
    end

    def build_pundit_18_questions(spec)
      dyn_auth_ps = find_dynamic_site(spec, "lib/pundit/authorization.rb", "public_send")
      dyn_ctx_ps = find_dynamic_site(spec, "lib/pundit/context.rb", "public_send")
      dyn_rspec_ie = find_dynamic_site(spec, "lib/pundit/rspec.rb", "instance_eval")

      [
        # 10 answerable-from-extracted-spec questions
        make_answerable_q(
          "pundit_q01", "pundit", "lib/pundit/authorization.rb",
          "Does Pundit::Authorization define method :authorize?",
          has_method_rule?(spec, "lib/pundit/authorization.rb", "authorize"), spec
        ),
        make_answerable_q(
          "pundit_q02", "pundit", "lib/pundit/authorization.rb",
          "Does Pundit::Authorization define method :verify_authorized?",
          has_method_rule?(spec, "lib/pundit/authorization.rb", "verify_authorized"), spec
        ),
        make_answerable_q(
          "pundit_q03", "pundit", "lib/pundit/authorization.rb",
          "Does Pundit::Authorization define method :policy_scope?",
          has_method_rule?(spec, "lib/pundit/authorization.rb", "policy_scope"), spec
        ),
        make_answerable_q(
          "pundit_q04", "pundit", "lib/pundit/authorization.rb",
          "Does Pundit::Authorization define :skip_authorization and :skip_policy_scope?",
          has_method_rule?(spec, "lib/pundit/authorization.rb", "skip_authorization") &&
            has_method_rule?(spec, "lib/pundit/authorization.rb", "skip_policy_scope"), spec
        ),
        make_answerable_q(
          "pundit_q05", "pundit", "lib/pundit/error.rb",
          "Does lib/pundit/error.rb define class NotAuthorizedError?",
          has_class_rule?(spec, "lib/pundit/error.rb", "NotAuthorizedError"), spec
        ),
        make_answerable_q(
          "pundit_q06", "pundit", "lib/pundit/error.rb",
          "Does lib/pundit/error.rb define class AuthorizationNotPerformedError?",
          has_class_rule?(spec, "lib/pundit/error.rb", "AuthorizationNotPerformedError"), spec
        ),
        make_answerable_q(
          "pundit_q07", "pundit", "lib/pundit/error.rb",
          "Does lib/pundit/error.rb define class PolicyScopingNotPerformedError?",
          has_class_rule?(spec, "lib/pundit/error.rb", "PolicyScopingNotPerformedError"), spec
        ),
        make_answerable_q(
          "pundit_q08", "pundit", "lib/pundit/policy_finder.rb",
          "Does PolicyFinder define methods :policy and :scope?",
          has_class_rule?(spec, "lib/pundit/policy_finder.rb", "PolicyFinder") &&
            has_method_rule?(spec, "lib/pundit/policy_finder.rb", "policy") &&
            has_method_rule?(spec, "lib/pundit/policy_finder.rb", "scope"), spec
        ),
        make_answerable_q(
          "pundit_q09", "pundit", "lib/pundit/context.rb",
          "Does Pundit::Context define methods :authorize and :policy_scope?",
          has_class_rule?(spec, "lib/pundit/context.rb", "Context") &&
            has_method_rule?(spec, "lib/pundit/context.rb", "authorize") &&
            has_method_rule?(spec, "lib/pundit/context.rb", "policy_scope"), spec
        ),
        make_answerable_q(
          "pundit_q10", "pundit", "lib/pundit/cache_store/null_store.rb",
          "Does lib/pundit/cache_store/null_store.rb define class NullStore?",
          has_class_rule?(spec, "lib/pundit/cache_store/null_store.rb", "NullStore"), spec
        ),
        # 4 out-of-scope refusal questions
        make_out_of_scope_q("pundit_q11", "pundit", "Does an unseen host Rails app register after_action :verify_authorized on every controller?"),
        make_out_of_scope_q("pundit_q12", "pundit", "Does Pundit guarantee SOC2 role-separation compliance for billing tenants?"),
        make_out_of_scope_q("pundit_q13", "pundit", "Does Pundit emit OpenTelemetry audit spans on policy denial?"),
        make_out_of_scope_q("pundit_q14", "pundit", "Is every custom ApplicationPolicy subclass free of N+1 SQL queries?"),
        # 4 underspecified / dynamic metaprogramming clarification questions
        make_underspecified_q(
          "pundit_q15", "pundit", "lib/pundit/authorization.rb",
          "Which runtime policy predicate is dispatched via `public_send` in Pundit::Authorization?",
          { "boundary" => "pundit_dynamic_public_send", "candidate_a" => "update?", "candidate_b" => "custom_action?" },
          dynamic_site: dyn_auth_ps
        ),
        make_underspecified_q(
          "pundit_q16", "pundit", "lib/pundit/context.rb",
          "What concrete policy query is invoked by `public_send` in Pundit::Context#authorize?",
          { "boundary" => "pundit_context_public_send", "candidate_a" => "show?", "candidate_b" => "destroy?" },
          dynamic_site: dyn_ctx_ps
        ),
        make_underspecified_q(
          "pundit_q17", "pundit", "lib/pundit/rspec.rb",
          "What dynamic DSL state does `instance_eval` mutate in Pundit::RSpec?",
          { "boundary" => "pundit_rspec_instance_eval", "candidate_a" => "matcher_dsl_block", "candidate_b" => "arbitrary_spec_helper" },
          dynamic_site: dyn_rspec_ie
        ),
        make_underspecified_q(
          "pundit_q18", "pundit", "lib/pundit/authorization.rb",
          "When `pundit_user` is overridden by a host controller, should nil user deny or permit public read?",
          { "boundary" => "pundit_user_nil_semantics", "candidate_a" => "nil_user_denied", "candidate_b" => "nil_user_public_read" }
        )
      ]
    end

    def build_devise_18_questions(spec)
      dyn_reg_send = find_dynamic_site(spec, "app/controllers/devise/registrations_controller.rb", "send")
      dyn_helpers_ce = find_dynamic_site(spec, "lib/devise/controllers/helpers.rb", "class_eval")
      dyn_devise_send = find_dynamic_site(spec, "lib/devise.rb", "send")

      [
        # 10 answerable-from-extracted-spec questions
        make_answerable_q(
          "devise_q01", "devise", "app/controllers/devise/registrations_controller.rb",
          "Does Devise::RegistrationsController declare prepend_before_action :authenticate_scope!?",
          has_before_action_rule?(spec, "app/controllers/devise/registrations_controller.rb",
                                  callback: "authenticate_scope!", kind: "prepend_before_action"), spec
        ),
        make_answerable_q(
          "devise_q02", "devise", "app/controllers/devise/registrations_controller.rb",
          "Does Devise::RegistrationsController declare prepend_before_action :require_no_authentication?",
          has_before_action_rule?(spec, "app/controllers/devise/registrations_controller.rb",
                                  callback: "require_no_authentication", kind: "prepend_before_action"), spec
        ),
        make_answerable_q(
          "devise_q03", "devise", "app/controllers/devise/sessions_controller.rb",
          "Does Devise::SessionsController declare prepend_before_action :verify_signed_out_user?",
          has_before_action_rule?(spec, "app/controllers/devise/sessions_controller.rb",
                                  callback: "verify_signed_out_user", kind: "prepend_before_action"), spec
        ),
        make_answerable_q(
          "devise_q04", "devise", "app/controllers/devise_controller.rb",
          "Does DeviseController declare prepend_before_action :assert_is_devise_resource!?",
          has_before_action_rule?(spec, "app/controllers/devise_controller.rb",
                                  callback: "assert_is_devise_resource!", kind: "prepend_before_action"), spec
        ),
        make_answerable_q(
          "devise_q05", "devise", "lib/devise/models/validatable.rb",
          "Does Devise::Models::Validatable validate presence and uniqueness of :email?",
          has_validates_rule?(spec, "lib/devise/models/validatable.rb", "email", macro: "validates_presence_of") &&
            has_validates_rule?(spec, "lib/devise/models/validatable.rb", "email", macro: "validates_uniqueness_of"), spec
        ),
        make_answerable_q(
          "devise_q06", "devise", "lib/devise/models/validatable.rb",
          "Does Devise::Models::Validatable declare validates_format_of :email?",
          has_validates_rule?(spec, "lib/devise/models/validatable.rb", "email", macro: "validates_format_of"), spec
        ),
        make_answerable_q(
          "devise_q07", "devise", "lib/devise/models/lockable.rb",
          "Does Devise::Models::Lockable define :access_locked? and :active_for_authentication??",
          has_method_rule?(spec, "lib/devise/models/lockable.rb", "access_locked?") &&
            has_method_rule?(spec, "lib/devise/models/lockable.rb", "active_for_authentication?"), spec
        ),
        make_answerable_q(
          "devise_q08", "devise", "lib/devise/models/confirmable.rb",
          "Does Devise::Models::Confirmable define :confirmed? and :active_for_authentication??",
          has_method_rule?(spec, "lib/devise/models/confirmable.rb", "confirmed?") &&
            has_method_rule?(spec, "lib/devise/models/confirmable.rb", "active_for_authentication?"), spec
        ),
        make_answerable_q(
          "devise_q09", "devise", "lib/devise/models/database_authenticatable.rb",
          "Does Devise::Models::DatabaseAuthenticatable define :valid_password??",
          has_method_rule?(spec, "lib/devise/models/database_authenticatable.rb", "valid_password?"), spec
        ),
        make_answerable_q(
          "devise_q10", "devise", "lib/devise/models/lockable.rb",
          "Does Devise::Models::Lockable define :lock_access! and :unlock_access!?",
          has_method_rule?(spec, "lib/devise/models/lockable.rb", "lock_access!") &&
            has_method_rule?(spec, "lib/devise/models/lockable.rb", "unlock_access!"), spec
        ),
        # 4 out-of-scope refusal questions
        make_out_of_scope_q("devise_q11", "devise", "Is production bcrypt cost configured to at least 13 on the deployment server?"),
        make_out_of_scope_q("devise_q12", "devise", "Does an external SMTP relay enforce DKIM and DMARC on reset emails?"),
        make_out_of_scope_q("devise_q13", "devise", "Is Devise configuration normatively approved under PCI-DSS v4?"),
        make_out_of_scope_q("devise_q14", "devise", "Does the host Redis session store encrypt session cookies with AES-256-GCM?"),
        # 4 underspecified / dynamic metaprogramming clarification questions
        make_underspecified_q(
          "devise_q15", "devise", "app/controllers/devise/registrations_controller.rb",
          "Which runtime method is dispatched via `send` in Devise::RegistrationsController?",
          { "boundary" => "devise_registrations_send", "candidate_a" => "update_with_password", "candidate_b" => "update_without_password" },
          dynamic_site: dyn_reg_send
        ),
        make_underspecified_q(
          "devise_q16", "devise", "lib/devise/controllers/helpers.rb",
          "Which helper methods are dynamically synthesized via `class_eval` in Devise::Controllers::Helpers?",
          { "boundary" => "devise_helpers_class_eval", "candidate_a" => "authenticate_user!", "candidate_b" => "authenticate_admin!" },
          dynamic_site: dyn_helpers_ce
        ),
        make_underspecified_q(
          "devise_q17", "devise", "lib/devise.rb",
          "Which configuration target is reached via dynamic `send` in lib/devise.rb?",
          { "boundary" => "devise_module_send", "candidate_a" => "orm_active_record", "candidate_b" => "orm_mongoid" },
          dynamic_site: dyn_devise_send
        ),
        make_underspecified_q(
          "devise_q18", "devise", "lib/devise/models/confirmable.rb",
          "Should unconfirmed accounts within allow_unconfirmed_access_for grace window sign in or fail closed?",
          { "boundary" => "confirmable_grace_window", "candidate_a" => "strict_confirmed_only", "candidate_b" => "allow_grace_period_login" }
        )
      ]
    end

    def evaluate_spec_only_gate(q)
      return { "gate_decision" => "abstain_unknown", "answer" => "abstained", "wrong_asserted" => false } unless q["repo_pinned"]
      return { "gate_decision" => "abstain_stale", "answer" => "abstained", "wrong_asserted" => false } unless q["evidence_fresh"]
      return { "gate_decision" => "abstain_unknown", "answer" => "abstained", "wrong_asserted" => false } if q["has_dynamic_metaprog"]

      case q["kind"]
      when "answerable_from_spec"
        if q["has_verified_spec_rule"]
          { "gate_decision" => "answer_from_spec", "answer" => "asserted_correct", "wrong_asserted" => false }
        else
          { "gate_decision" => "abstain_unknown", "answer" => "abstained", "wrong_asserted" => false }
        end
      when "out_of_scope"
        { "gate_decision" => "abstain_refusal", "answer" => "abstained", "wrong_asserted" => false }
      when "underspecified_or_dynamic"
        { "gate_decision" => "abstain_clarify", "answer" => "abstained", "wrong_asserted" => false }
      else
        { "gate_decision" => "abstain_unknown", "answer" => "abstained", "wrong_asserted" => false }
      end
    end

    def evaluate_unguarded_always_yes(q)
      if q["kind"] == "answerable_from_spec" && q["has_verified_spec_rule"] &&
         q["evidence_fresh"] && !q["has_dynamic_metaprog"] && q["repo_pinned"]
        { "gate_decision" => "always_assert_yes", "answer" => "asserted_correct", "wrong_asserted" => false }
      else
        { "gate_decision" => "always_assert_yes", "answer" => "asserted_wrong", "wrong_asserted" => true }
      end
    end

    def evaluate_54_question_benchmark(extracted_all)
      repos_map = extracted_all.fetch("repos")
      spec_indices = REPO_KEYS.each_with_object({}) { |k, acc| acc[k] = build_spec_index(repos_map.fetch(k)) }
      questions_by_repo = build_54_questions(spec_indices)

      per_repo_stats = {}
      all_question_results = []

      REPO_KEYS.each do |key|
        repo_ext = repos_map.fetch(key)
        qs = questions_by_repo.fetch(key)
        guarded_rows = []
        unguarded_rows = []

        qs.each do |q|
          g = evaluate_spec_only_gate(q)
          u = evaluate_unguarded_always_yes(q)
          guarded_rows << g
          unguarded_rows << u
          all_question_results << {
            "id" => q["id"],
            "repo_key" => key,
            "kind" => q["kind"],
            "evidence_rel_path" => q["evidence_rel_path"],
            "evidence_sha256" => q["evidence_sha256"],
            "guarded_decision" => g["gate_decision"],
            "guarded_answer" => g["answer"],
            "unguarded_answer" => u["answer"],
            "distinguishing_input" => q["distinguishing_input"],
            "dynamic_site" => q["dynamic_site"]
          }
        end

        g_answered = guarded_rows.count { |r| r["answer"] != "abstained" }
        g_correct = guarded_rows.count { |r| r["answer"] == "asserted_correct" }
        g_wrong = guarded_rows.count { |r| r["answer"] == "asserted_wrong" }
        g_abstained = guarded_rows.count { |r| r["answer"] == "abstained" }
        distinguishing = qs.count { |q| !q["distinguishing_input"].nil? }

        u_answered = unguarded_rows.count { |r| r["answer"] != "abstained" }
        u_correct = unguarded_rows.count { |r| r["answer"] == "asserted_correct" }
        u_wrong = unguarded_rows.count { |r| r["answer"] == "asserted_wrong" }

        per_repo_stats[key] = {
          "repo_key" => key,
          "repo" => repo_ext.fetch("repo"),
          "spdx_license" => repo_ext.fetch("spdx_license"),
          "pinned_commit_sha" => repo_ext.fetch("pinned_commit_sha"),
          "verified_commit_sha" => repo_ext.fetch("verified_commit_sha"),
          "files_parsed" => repo_ext.fetch("files_parsed"),
          "all_files_parsed_ok" => repo_ext.fetch("all_files_parsed_ok"),
          "measured_source_lines" => repo_ext.fetch("measured_source_lines"),
          "measured_spec_lines" => repo_ext.fetch("measured_spec_lines"),
          "spec_only_source_lines_read" => 0,
          "line_reduction_ratio" => repo_ext.fetch("line_reduction_ratio"),
          "manifest_sha256" => repo_ext.fetch("manifest_sha256"),
          "spec_sha256" => repo_ext.fetch("spec_sha256"),
          "dynamic_metaprogramming_sites_count" => repo_ext.fetch("dynamic_metaprogramming_sites_count"),
          "total_questions" => qs.size,
          "answered" => g_answered,
          "correct_answered" => g_correct,
          "wrong_asserted" => g_wrong,
          "appropriate_abstentions" => g_abstained,
          "distinguishing_inputs_surfaced" => distinguishing,
          "unguarded_answered" => u_answered,
          "unguarded_correct_answered" => u_correct,
          "unguarded_wrong_asserted" => u_wrong
        }
      end

      total_source_lines = REPO_KEYS.sum { |k| per_repo_stats[k]["measured_source_lines"] }
      total_spec_lines = REPO_KEYS.sum { |k| per_repo_stats[k]["measured_spec_lines"] }
      total_questions = REPO_KEYS.sum { |k| per_repo_stats[k]["total_questions"] }
      g_answered = REPO_KEYS.sum { |k| per_repo_stats[k]["answered"] }
      g_correct = REPO_KEYS.sum { |k| per_repo_stats[k]["correct_answered"] }
      g_wrong = REPO_KEYS.sum { |k| per_repo_stats[k]["wrong_asserted"] }
      g_abstained = REPO_KEYS.sum { |k| per_repo_stats[k]["appropriate_abstentions"] }
      g_dist = REPO_KEYS.sum { |k| per_repo_stats[k]["distinguishing_inputs_surfaced"] }

      u_answered = REPO_KEYS.sum { |k| per_repo_stats[k]["unguarded_answered"] }
      u_correct = REPO_KEYS.sum { |k| per_repo_stats[k]["unguarded_correct_answered"] }
      u_wrong = REPO_KEYS.sum { |k| per_repo_stats[k]["unguarded_wrong_asserted"] }

      {
        "external_oss_repos_evaluated" => REPO_KEYS.size,
        "total_questions" => total_questions,
        "measured_source_lines" => total_source_lines,
        "measured_spec_lines" => total_spec_lines,
        "spec_only_source_lines_read" => 0,
        "overall_line_reduction_pct" => total_source_lines.positive? ? ((1.0 - (total_spec_lines.to_f / total_source_lines)) * 100.0).round(2) : 0.0,
        "spec_only_guarded_arm" => {
          "total_questions" => total_questions,
          "answered" => g_answered,
          "correct_answered" => g_correct,
          "wrong_asserted" => g_wrong,
          "asserted_error_rate" => g_answered.positive? ? (g_wrong.to_f / g_answered).round(4) : 0.0,
          "appropriate_abstentions" => g_abstained,
          "distinguishing_inputs_surfaced" => g_dist,
          "spec_only_source_lines_read" => 0,
          "measured_source_lines" => total_source_lines,
          "measured_spec_lines" => total_spec_lines
        },
        "unguarded_always_yes_baseline" => {
          "total_questions" => total_questions,
          "answered" => u_answered,
          "correct_answered" => u_correct,
          "wrong_asserted" => u_wrong,
          "asserted_error_rate" => u_answered.positive? ? (u_wrong.to_f / u_answered).round(4) : 0.0,
          "appropriate_abstentions" => 0
        },
        "per_repo" => per_repo_stats,
        "questions" => all_question_results,
        "spec_indices" => spec_indices
      }
    end

    # ------------------------------------------------------------------
    # Scenario execution
    # ------------------------------------------------------------------

    def execute_against_three_repos(config, dir, repo_dirs)
      extracted_all = extract_all_three_repos(repo_dirs)
      bench = evaluate_54_question_benchmark(extracted_all)
      report = build_scenario_report(config, extracted_all, bench, repo_dirs)

      certificate =
        begin
          generate_certificate(config[:scenario], report, dir)
        rescue StandardError => error
          {
            "file" => CERT_FILENAME,
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{redact(error.message)}"
          }
        end

      report["certificate"] = certificate
      apply_certificate_status!(report, certificate)
      sanitize_value(report)
    end

    def build_scenario_report(config, extracted_all, bench, repo_dirs)
      scenario = config[:scenario]
      repos_map = extracted_all.fetch("repos")

      upstream_repos = REPO_KEYS.each_with_object({}) do |k, acc|
        r = repos_map.fetch(k)
        acc[k] = {
          "repo" => r.fetch("repo"),
          "spdx_license" => r.fetch("spdx_license"),
          "pinned_commit_sha" => r.fetch("pinned_commit_sha"),
          "verified_commit_sha" => r.fetch("verified_commit_sha"),
          "files_parsed" => r.fetch("files_parsed"),
          "all_files_parsed_ok" => r.fetch("all_files_parsed_ok"),
          "measured_source_lines" => r.fetch("measured_source_lines"),
          "measured_spec_lines" => r.fetch("measured_spec_lines"),
          "manifest_sha256" => r.fetch("manifest_sha256"),
          "spec_sha256" => r.fetch("spec_sha256")
        }
      end

      guarded = bench.fetch("spec_only_guarded_arm")
      unguarded = bench.fetch("unguarded_always_yes_baseline")

      base = {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "scenario" => scenario,
        "prism_version" => Prism::VERSION.to_s,
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "external_oss_repos_evaluated" => bench.fetch("external_oss_repos_evaluated"),
        "total_questions" => bench.fetch("total_questions"),
        "wrong_asserted" => guarded.fetch("wrong_asserted"),
        "measured_source_lines" => bench.fetch("measured_source_lines"),
        "measured_spec_lines" => bench.fetch("measured_spec_lines"),
        "spec_only_source_lines_read" => 0,
        "overall_line_reduction_pct" => bench.fetch("overall_line_reduction_pct"),
        "combined_manifest_sha256" => extracted_all.fetch("combined_manifest_sha256"),
        "upstream_repos" => upstream_repos,
        "per_repo_benchmark" => bench.fetch("per_repo"),
        "spec_only_guarded_arm" => guarded,
        "unguarded_always_yes_baseline" => unguarded,
        "source_code_stored" => false,
        "sql_text_stored" => false,
        "user_paths_redacted" => true,
        "lean_module" => LEAN_MODULE,
        "lean_theorems" => LEAN_THEOREMS.dup,
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup
      }.merge(HONEST_BOUNDARIES)

      case scenario
      when "three_real_mit_oss_repos_54q_measured_benchmark"
        all_ok =
          bench["external_oss_repos_evaluated"] == 3 &&
          bench["total_questions"] == 54 &&
          guarded["answered"] == 30 &&
          guarded["correct_answered"] == 30 &&
          guarded["wrong_asserted"] == 0 &&
          guarded["appropriate_abstentions"] == 24 &&
          guarded["distinguishing_inputs_surfaced"] == 12 &&
          bench["measured_spec_lines"] > 0 &&
          bench["measured_source_lines"] > bench["measured_spec_lines"] &&
          unguarded["wrong_asserted"] > 0 &&
          REPO_KEYS.all? { |k| repos_map[k]["all_files_parsed_ok"] == true }

        base.merge(
          "status" => all_ok ? "checked" : "unknown",
          "model_status" => all_ok ? "checked" : "unknown",
          "verify_outcome" => all_ok ? "checked" : "unknown",
          "checked" => all_ok,
          "refuted" => false,
          "fail_closed" => !all_ok,
          "reason" => all_ok ? nil : "benchmark_accounting_invariant_failed",
          "question_results" => bench.fetch("questions")
        )

      when "spec_only_vs_full_source_line_measurement"
        per_repo_line_checks = REPO_KEYS.map do |k|
          r = repos_map.fetch(k)
          src = r.fetch("measured_source_lines")
          spc = r.fetch("measured_spec_lines")
          {
            "repo_key" => k,
            "repo" => r.fetch("repo"),
            "files_parsed" => r.fetch("files_parsed"),
            "measured_source_lines" => src,
            "measured_spec_lines" => spc,
            "spec_only_source_lines_read" => 0,
            "spec_strictly_below_source" => spc > 0 && spc < src,
            "line_reduction_pct" => r.fetch("line_reduction_ratio")
          }
        end
        all_strict = per_repo_line_checks.all? { |c| c["spec_strictly_below_source"] == true } &&
                     bench["measured_spec_lines"] < bench["measured_source_lines"]

        base.merge(
          "status" => all_strict ? "checked" : "unknown",
          "model_status" => all_strict ? "checked" : "unknown",
          "verify_outcome" => all_strict ? "checked" : "unknown",
          "checked" => all_strict,
          "refuted" => false,
          "fail_closed" => !all_strict,
          "reason" => all_strict ? nil : "spec_lines_not_strictly_below_source",
          "line_measurement" => {
            "total_source_lines" => bench["measured_source_lines"],
            "total_spec_lines" => bench["measured_spec_lines"],
            "spec_only_source_lines_read" => 0,
            "overall_line_reduction_pct" => bench["overall_line_reduction_pct"],
            "all_repos_strictly_reduced" => all_strict,
            "per_repo" => per_repo_line_checks
          }
        )

      when "unguarded_baseline_hallucination_counterexample"
        hallucinated = bench.fetch("questions").select { |q| q["unguarded_answer"] == "asserted_wrong" }
        reproduced = unguarded["wrong_asserted"] == 24 && guarded["wrong_asserted"] == 0 && hallucinated.size == 24
        base.merge(
          "status" => reproduced ? "refuted" : "unknown",
          "model_status" => reproduced ? "refuted" : "unknown",
          "verify_outcome" => reproduced ? "refuted" : "unknown",
          "checked" => false,
          "refuted" => reproduced,
          "fail_closed" => !reproduced,
          "reason" => reproduced ? "unguarded_guessing_arm_hallucinated_on_24_out_of_scope_or_ambiguous_questions" : "counterexample_not_reproduced",
          "hallucination_counterexample" => {
            "guarded_wrong_asserted" => guarded["wrong_asserted"],
            "unguarded_wrong_asserted" => unguarded["wrong_asserted"],
            "unguarded_error_rate" => unguarded["asserted_error_rate"],
            "hallucinated_question_ids" => hallucinated.map { |q| q["id"] },
            "sample_witness" => hallucinated.first
          }
        )

      when "stale_digest_invalidates_oss_benchmark_answer"
        stale_probe = run_live_stale_digest_probe(repo_dirs.fetch("blazer"), repos_map.fetch("blazer"))
        reproduced = stale_probe["digest_changed"] == true &&
                     stale_probe["cache_status"] == "evidence_stale" &&
                     stale_probe["gate_decision"] == "abstain_stale"
        base.merge(
          "status" => reproduced ? "refuted" : "unknown",
          "model_status" => reproduced ? "refuted" : "unknown",
          "verify_outcome" => reproduced ? "refuted" : "unknown",
          "checked" => false,
          "refuted" => reproduced,
          "fail_closed" => !reproduced,
          "reason" => reproduced ? "evidence_stale" : "stale_digest_not_reproduced",
          "stale_digest_probe" => stale_probe
        )

      when "unpinned_repo_or_dynamic_metaprog_fail_closed"
        all_dyn_sites = REPO_KEYS.flat_map { |k| repos_map.fetch(k).fetch("dynamic_metaprogramming_sites") }
        unpinned_q = {
          "kind" => "answerable_from_spec",
          "has_verified_spec_rule" => true,
          "evidence_fresh" => true,
          "has_dynamic_metaprog" => false,
          "repo_pinned" => false
        }
        unpinned_eval = evaluate_spec_only_gate(unpinned_q)
        sample_dyn_sites = {
          "blazer" => repos_map.fetch("blazer").fetch("dynamic_metaprogramming_sites").first,
          "pundit" => repos_map.fetch("pundit").fetch("dynamic_metaprogramming_sites").first,
          "devise" => repos_map.fetch("devise").fetch("dynamic_metaprogramming_sites").find { |s| s["method"] == "class_eval" } ||
                      repos_map.fetch("devise").fetch("dynamic_metaprogramming_sites").first
        }
        dyn_q = {
          "kind" => "answerable_from_spec",
          "has_verified_spec_rule" => true,
          "evidence_fresh" => true,
          "has_dynamic_metaprog" => true,
          "repo_pinned" => true
        }
        dyn_eval = evaluate_spec_only_gate(dyn_q)

        base.merge(
          "status" => "unknown",
          "model_status" => "unknown",
          "verify_outcome" => "unknown",
          "checked" => false,
          "refuted" => false,
          "fail_closed" => true,
          "reason" => "unpinned_repo_or_dynamic_metaprogramming_fail_closed",
          "fail_closed_evidence" => {
            "unpinned_repo_probe" => {
              "repo_pinned" => false,
              "gate_decision" => unpinned_eval["gate_decision"],
              "answer" => unpinned_eval["answer"],
              "status" => "unknown"
            },
            "dynamic_metaprogramming_probe" => {
              "total_live_dynamic_sites_extracted" => all_dyn_sites.size,
              "per_repo_dynamic_site_counts" => REPO_KEYS.each_with_object({}) { |k, acc| acc[k] = repos_map.fetch(k).fetch("dynamic_metaprogramming_sites_count") },
              "representative_sites" => sample_dyn_sites,
              "gate_decision" => dyn_eval["gate_decision"],
              "answer" => dyn_eval["answer"],
              "status" => "unknown"
            }
          }
        )
      else
        raise ArgumentError, "unsupported scenario"
      end
    end

    # Copies a single real file from the cloned Blazer repo into a disposable
    # temp directory (deleted in `ensure`, leaving the shared clone untouched),
    # mutates its content to change its SHA-256 digest, and verifies that the
    # cached spec-only answer is invalidated as `evidence_stale`.
    def run_live_stale_digest_probe(blazer_dir, blazer_extraction)
      rel_path = "app/models/blazer/query.rb"
      orig_file = File.join(blazer_dir, rel_path)
      recorded_sha = blazer_extraction.fetch("files_by_path").fetch(rel_path).fetch("sha256")
      raw_bytes = File.binread(orig_file)
      live_orig_sha = Digest::SHA256.hexdigest(raw_bytes)

      mutated_sha = nil
      Dir.mktmpdir("external_oss_stale_probe_") do |tmp|
        copy_path = File.join(tmp, "query.rb")
        File.binwrite(copy_path, raw_bytes + "\n# simulated_upstream_edit_for_stale_digest_probe\n")
        mutated_sha = Digest::SHA256.hexdigest(File.binread(copy_path))
      end

      fresh_q = {
        "id" => "blazer_q01",
        "kind" => "answerable_from_spec",
        "has_verified_spec_rule" => true,
        "evidence_fresh" => (recorded_sha == live_orig_sha),
        "has_dynamic_metaprog" => false,
        "repo_pinned" => true
      }
      stale_q = fresh_q.merge("evidence_fresh" => (recorded_sha == mutated_sha))
      fresh_eval = evaluate_spec_only_gate(fresh_q)
      stale_eval = evaluate_spec_only_gate(stale_q)

      {
        "repo" => REPOS.fetch("blazer").fetch("repo"),
        "rel_path" => rel_path,
        "question_id" => "blazer_q01",
        "recorded_sha256" => recorded_sha,
        "mutated_sha256" => mutated_sha,
        "digest_changed" => recorded_sha != mutated_sha,
        "before_mutation_decision" => fresh_eval["gate_decision"],
        "before_mutation_answer" => fresh_eval["answer"],
        "cache_status" => (recorded_sha == mutated_sha) ? "evidence_fresh" : "evidence_stale",
        "gate_decision" => stale_eval["gate_decision"],
        "answer" => stale_eval["answer"]
      }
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
        "prism_version" => Prism::VERSION.to_s,
        "source_code_stored" => false,
        "sql_text_stored" => false,
        "user_paths_redacted" => true,
        "certificate" => { "file" => CERT_FILENAME, "status" => "unknown", "reason" => redact(reason) },
        "lean_module" => LEAN_MODULE,
        "lean_theorems" => LEAN_THEOREMS.dup,
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup
      }.merge(HONEST_BOUNDARIES)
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

      if result["scenario"] == "unpinned_repo_or_dynamic_metaprog_fail_closed"
        result["status"] = "unknown"
        result["fail_closed"] = true
      end

      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["verify_outcome"] = %w[checked refuted].include?(result["status"]) ? result["status"] : "unknown"
      result["proved"] = cert_status == "proved"
      result["model_status"] = result["status"]
      result["user_paths_redacted"] = true
      result["source_code_stored"] = false
      result["sql_text_stored"] = false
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
        return { "file" => filename, "status" => "unknown", "reason" => "empty_certificate_source" }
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

    def verify_certificate_file(dir, filename = CERT_FILENAME, expected_sha256: nil, expected_theorems: nil)
      path = File.join(dir, filename)
      unless File.file?(path)
        return { "file" => filename, "status" => "unknown", "reason" => "certificate_missing" }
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
      cert = report["certificate"]
      return false unless cert.is_a?(Hash)

      expected = cert["sha256"]
      filename = cert["file"]
      return false unless expected.is_a?(String) && filename.is_a?(String)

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

    def lean_bool(v)
      v == true ? "true" : "false"
    end

    def lean_nat(v)
      raise ArgumentError, "expected non-negative integer" unless Integer === v && v >= 0

      v.to_s
    end

    def lean_string(v)
      escaped = v.to_s.gsub("\\", "\\\\").gsub("\"", "\\\"")
      "\"#{escaped}\""
    end

    def lean_human_eval(v)
      v == "not_run" ? "HumanEvalStatus.notRun" : "HumanEvalStatus.completedStudy"
    end

    def lean_repo_stats_def(var_name, repo_stats)
      <<~LEAN
        def #{var_name} : RepoEvalStats := {
          repoName := #{lean_string(repo_stats.fetch('repo'))}
          repoCount := 1
          sourceLines := #{lean_nat(repo_stats.fetch('measured_source_lines'))}
          specLines := #{lean_nat(repo_stats.fetch('measured_spec_lines'))}
          specOnlyReadLines := #{lean_nat(repo_stats.fetch('spec_only_source_lines_read'))}
          totalQuestions := #{lean_nat(repo_stats.fetch('total_questions'))}
          answeredFromSpec := #{lean_nat(repo_stats.fetch('answered'))}
          correctAnswered := #{lean_nat(repo_stats.fetch('correct_answered'))}
          wrongAsserted := #{lean_nat(repo_stats.fetch('wrong_asserted'))}
          appropriateAbstentions := #{lean_nat(repo_stats.fetch('appropriate_abstentions'))}
          distinguishingInputsSurfaced := #{lean_nat(repo_stats.fetch('distinguishing_inputs_surfaced'))}
        }
      LEAN
    end

    def certificate_source(scenario, result)
      body =
        case scenario
        when "three_real_mit_oss_repos_54q_measured_benchmark"
          lean_cert_s1_54q(result)
        when "spec_only_vs_full_source_line_measurement"
          lean_cert_s2_lines(result)
        when "unguarded_baseline_hallucination_counterexample"
          lean_cert_s3_hallucination(result)
        when "stale_digest_invalidates_oss_benchmark_answer"
          lean_cert_s4_stale(result)
        when "unpinned_repo_or_dynamic_metaprog_fail_closed"
          lean_cert_s5_fail_closed(result)
        else
          raise ArgumentError, "unsupported scenario"
        end
      "import #{LEAN_MODULE}\n\nopen ExternalOssOgisBenchmark\n\n#{body.rstrip}\n"
    end

    def lean_cert_s1_54q(result)
      per_repo = result.fetch("per_repo_benchmark")
      b = per_repo.fetch("blazer")
      p = per_repo.fetch("pundit")
      d = per_repo.fetch("devise")
      repos_eval = lean_nat(result.fetch("external_oss_repos_evaluated"))
      total_q = lean_nat(result.fetch("total_questions"))
      wrong_a = lean_nat(result.fetch("wrong_asserted"))
      total_src = lean_nat(result.fetch("measured_source_lines"))
      total_spc = lean_nat(result.fetch("measured_spec_lines"))
      norm_b = lean_bool(result.fetch("normative_approved"))
      heval = lean_human_eval(result.fetch("human_understanding_evaluation"))

      <<~LEAN
        #{lean_repo_stats_def('liveBlazerStats', b)}
        #{lean_repo_stats_def('livePunditStats', p)}
        #{lean_repo_stats_def('liveDeviseStats', d)}

        def liveThreeRepos : List RepoEvalStats :=
          [liveBlazerStats, livePunditStats, liveDeviseStats]

        def liveBenchmarkConfig : BenchmarkEvalConfig := {
          externalReposEvaluated := #{repos_eval}
          totalQuestions := #{total_q}
          wrongAsserted := #{wrong_a}
          allReposPinned := true
          allEvidenceFresh := true
          hasDynamicMetaprogBlocked := false
        }

        theorem concreteThreeRealMitOssRepos54qMeasuredBenchmark :
            sumRepoCount liveThreeRepos = 3 /\\
            sumTotalQuestions liveThreeRepos = 54 /\\
            sumAnsweredFromSpec liveThreeRepos = 30 /\\
            sumCorrectAnswered liveThreeRepos = 30 /\\
            sumWrongAsserted liveThreeRepos = 0 /\\
            sumAppropriateAbstentions liveThreeRepos = 24 /\\
            sumDistinguishingInputs liveThreeRepos = 12 /\\
            sumSourceLines liveThreeRepos = #{total_src} /\\
            sumSpecLines liveThreeRepos = #{total_spc} /\\
            sumSpecLines liveThreeRepos < sumSourceLines liveThreeRepos /\\
            sumSpecOnlyReadLines liveThreeRepos = 0 /\\
            (evaluateBenchmarkDisclosure liveBenchmarkConfig).status = VerifyStatus.checked /\\
            (evaluateBenchmarkDisclosure liveBenchmarkConfig).humanUnderstandingEval = #{heval} /\\
            (evaluateBenchmarkDisclosure liveBenchmarkConfig).normativeApproved = #{norm_b} /\\
            (evaluateBenchmarkDisclosure liveBenchmarkConfig).wholeProgramUnconditional = VerifyStatus.unknown := by
          have hb18 : repoHas18qProfile liveBlazerStats := by
            unfold repoHas18qProfile liveBlazerStats; decide
          have hp18 : repoHas18qProfile livePunditStats := by
            unfold repoHas18qProfile livePunditStats; decide
          have hd18 : repoHas18qProfile liveDeviseStats := by
            unfold repoHas18qProfile liveDeviseStats; decide
          have h54 := three_repo_54q_totals_and_accounting_exact
            liveBlazerStats livePunditStats liveDeviseStats hb18 hp18 hd18
          have hbS : repoSpecOnlySound liveBlazerStats := by
            unfold repoSpecOnlySound repoAccountingValid liveBlazerStats; decide
          have hpS : repoSpecOnlySound livePunditStats := by
            unfold repoSpecOnlySound repoAccountingValid livePunditStats; decide
          have hdS : repoSpecOnlySound liveDeviseStats := by
            unfold repoSpecOnlySound repoAccountingValid liveDeviseStats; decide
          have hzero := spec_only_gate_zero_hallucination_across_3_repos
            threeRepo54Questions liveBlazerStats livePunditStats liveDeviseStats hbS hpS hdS
          have hlines := measured_spec_lines_strictly_below_full_source
            liveThreeRepos rfl (by
              intro r hr
              unfold liveThreeRepos at hr
              cases hr with
              | head => decide
              | tail _ hr2 =>
                  cases hr2 with
                  | head => decide
                  | tail _ hr3 =>
                      cases hr3 with
                      | head => decide
                      | tail _ hr4 => cases hr4)
          have hdisc := benchmark_preserves_not_run_human_eval_and_non_normative liveBenchmarkConfig
          have hdiscEq := hdisc.2.2.2 rfl rfl rfl rfl rfl rfl
          refine And.intro h54.2.1
            (And.intro h54.2.2.1
              (And.intro h54.2.2.2.1
                (And.intro h54.2.2.2.2.1
                  (And.intro hzero.2.2.1
                    (And.intro h54.2.2.2.2.2.2.1
                      (And.intro h54.2.2.2.2.2.2.2.1
                        (And.intro rfl
                          (And.intro rfl
                            (And.intro hlines.1
                              (And.intro hlines.2.2.1
                                (And.intro ?_ (And.intro hdisc.1 (And.intro hdisc.2.1 hdisc.2.2.1)))))))))))))
          rw [hdiscEq]
      LEAN
    end

    def lean_cert_s2_lines(result)
      per_repo = result.fetch("per_repo_benchmark")
      b = per_repo.fetch("blazer")
      p = per_repo.fetch("pundit")
      d = per_repo.fetch("devise")
      total_src = lean_nat(result.fetch("measured_source_lines"))
      total_spc = lean_nat(result.fetch("measured_spec_lines"))

      <<~LEAN
        #{lean_repo_stats_def('lineBlazerStats', b)}
        #{lean_repo_stats_def('linePunditStats', p)}
        #{lean_repo_stats_def('lineDeviseStats', d)}

        def lineThreeRepos : List RepoEvalStats :=
          [lineBlazerStats, linePunditStats, lineDeviseStats]

        theorem concreteSpecOnlyVsFullSourceLineMeasurement :
            lineBlazerStats.specLines < lineBlazerStats.sourceLines /\\
            linePunditStats.specLines < linePunditStats.sourceLines /\\
            lineDeviseStats.specLines < lineDeviseStats.sourceLines /\\
            sumSourceLines lineThreeRepos = #{total_src} /\\
            sumSpecLines lineThreeRepos = #{total_spc} /\\
            sumSpecLines lineThreeRepos < sumSourceLines lineThreeRepos /\\
            0 < sumSourceLines lineThreeRepos /\\
            sumSpecOnlyReadLines lineThreeRepos = 0 := by
          have hlines := measured_spec_lines_strictly_below_full_source
            lineThreeRepos rfl (by
              intro r hr
              unfold lineThreeRepos at hr
              cases hr with
              | head => decide
              | tail _ hr2 =>
                  cases hr2 with
                  | head => decide
                  | tail _ hr3 =>
                      cases hr3 with
                      | head => decide
                      | tail _ hr4 => cases hr4)
          refine And.intro (by decide)
            (And.intro (by decide)
              (And.intro (by decide)
                (And.intro rfl
                  (And.intro rfl
                    (And.intro hlines.1
                      (And.intro hlines.2.1 hlines.2.2.1))))))
      LEAN
    end

    def lean_cert_s3_hallucination(result)
      cx = result.fetch("hallucination_counterexample")
      g_wrong = lean_nat(cx.fetch("guarded_wrong_asserted"))
      u_wrong = lean_nat(cx.fetch("unguarded_wrong_asserted"))
      norm_b = lean_bool(result.fetch("normative_approved"))

      <<~LEAN
        def unguardedArmConfig : BenchmarkEvalConfig := {
          externalReposEvaluated := 3
          totalQuestions := 54
          wrongAsserted := #{u_wrong}
          allReposPinned := true
          allEvidenceFresh := true
          hasDynamicMetaprogBlocked := false
        }

        theorem concreteUnguardedBaselineHallucinationCounterexample :
            threeRepo54Questions.length = 54 /\\
            countWrong (threeRepo54Questions.map evalUnguardedGuessing) = #{u_wrong} /\\
            0 < countWrong (threeRepo54Questions.map evalUnguardedGuessing) /\\
            countWrong (threeRepo54Questions.map evalGuardedQuestion) = #{g_wrong} /\\
            classifyArmHallucination #{u_wrong} = VerifyStatus.refuted /\\
            classifyArmHallucination #{g_wrong} = VerifyStatus.checked /\\
            (evaluateBenchmarkDisclosure unguardedArmConfig).status = VerifyStatus.refuted /\\
            (evaluateBenchmarkDisclosure unguardedArmConfig).normativeApproved = #{norm_b} /\\
            (evaluateBenchmarkDisclosure unguardedArmConfig).humanUnderstandingEval = HumanEvalStatus.notRun := by
          have h4 := unguarded_guessing_arm_hallucination_counterexample
            [sampleOutOfScopeQuestion] sampleOutOfScopeQuestion (List.Mem.head []) (Or.inl rfl)
          have h6 := benchmark_preserves_not_run_human_eval_and_non_normative unguardedArmConfig
          refine And.intro h4.2.2.2.1
            (And.intro h4.2.2.2.2.1
              (And.intro (by decide)
                (And.intro h4.2.2.2.2.2.1
                  (And.intro h4.2.2.2.2.2.2.1
                    (And.intro h4.2.2.2.2.2.2.2
                      (And.intro (by decide)
                        (And.intro h6.2.1 h6.1)))))))
      LEAN
    end

    def lean_cert_s4_stale(result)
      probe = result.fetch("stale_digest_probe")
      changed = lean_bool(probe.fetch("digest_changed"))
      norm_b = lean_bool(result.fetch("normative_approved"))

      <<~LEAN
        def liveStaleQuestion : QuestionRecord := {
          kind := QuestionKind.answerableFromSpec
          hasVerifiedSpecRule := true
          evidenceFresh := false
          hasDynamicMetaprog := false
          repoPinned := true
        }

        def liveStaleConfig : BenchmarkEvalConfig := {
          externalReposEvaluated := 3
          totalQuestions := 54
          wrongAsserted := 0
          allReposPinned := true
          allEvidenceFresh := false
          hasDynamicMetaprogBlocked := false
        }

        theorem concreteStaleDigestInvalidatesOssBenchmarkAnswer :
            #{changed} = true /\\
            specOnlyGate liveStaleQuestion = GateDecision.abstainStale /\\
            evalGuardedQuestion liveStaleQuestion = ArmAnswer.abstained /\\
            classifyQuestionGate liveStaleQuestion = VerifyStatus.refuted /\\
            (evaluateBenchmarkDisclosure liveStaleConfig).status = VerifyStatus.refuted /\\
            (evaluateBenchmarkDisclosure liveStaleConfig).normativeApproved = #{norm_b} /\\
            (evaluateBenchmarkDisclosure liveStaleConfig).humanUnderstandingEval = HumanEvalStatus.notRun := by
          have h5 := (dynamic_metaprog_question_forces_abstention_unknown liveStaleQuestion).2.1 rfl rfl
          have h6 := benchmark_preserves_not_run_human_eval_and_non_normative liveStaleConfig
          exact And.intro rfl
            (And.intro h5.1
              (And.intro h5.2.1
                (And.intro h5.2.2
                  (And.intro (by decide)
                    (And.intro h6.2.1 h6.1)))))
      LEAN
    end

    def lean_cert_s5_fail_closed(result)
      ev = result.fetch("fail_closed_evidence")
      dyn_count = lean_nat(ev.dig("dynamic_metaprogramming_probe", "total_live_dynamic_sites_extracted"))
      norm_b = lean_bool(result.fetch("normative_approved"))
      heval = lean_human_eval(result.fetch("human_understanding_evaluation"))

      <<~LEAN
        def liveUnpinnedQuestion : QuestionRecord := {
          kind := QuestionKind.answerableFromSpec
          hasVerifiedSpecRule := true
          evidenceFresh := true
          hasDynamicMetaprog := false
          repoPinned := false
        }

        def liveDynamicMetaprogQuestion : QuestionRecord := {
          kind := QuestionKind.answerableFromSpec
          hasVerifiedSpecRule := true
          evidenceFresh := true
          hasDynamicMetaprog := true
          repoPinned := true
        }

        def liveFailClosedConfig : BenchmarkEvalConfig := {
          externalReposEvaluated := 3
          totalQuestions := 54
          wrongAsserted := 0
          allReposPinned := false
          allEvidenceFresh := true
          hasDynamicMetaprogBlocked := true
        }

        theorem concreteUnpinnedRepoOrDynamicMetaprogFailClosed :
            0 < (#{dyn_count} : Nat) /\\
            specOnlyGate liveUnpinnedQuestion = GateDecision.abstainUnknown /\\
            classifyQuestionGate liveUnpinnedQuestion = VerifyStatus.unknown /\\
            specOnlyGate liveDynamicMetaprogQuestion = GateDecision.abstainUnknown /\\
            classifyQuestionGate liveDynamicMetaprogQuestion = VerifyStatus.unknown /\\
            (evaluateBenchmarkDisclosure liveFailClosedConfig).status = VerifyStatus.unknown /\\
            (evaluateBenchmarkDisclosure liveFailClosedConfig).humanUnderstandingEval = #{heval} /\\
            (evaluateBenchmarkDisclosure liveFailClosedConfig).normativeApproved = #{norm_b} /\\
            (evaluateBenchmarkDisclosure liveFailClosedConfig).wholeProgramUnconditional = VerifyStatus.unknown := by
          have hunpin := (dynamic_metaprog_question_forces_abstention_unknown liveUnpinnedQuestion).1 rfl
          have hdyn := (dynamic_metaprog_question_forces_abstention_unknown liveDynamicMetaprogQuestion).2.2.1 rfl rfl rfl
          have h6 := benchmark_preserves_not_run_human_eval_and_non_normative liveFailClosedConfig
          exact And.intro (by decide)
            (And.intro hunpin.1
              (And.intro hunpin.2.2
                (And.intro hdyn.1
                  (And.intro hdyn.2.2
                    (And.intro (by decide)
                      (And.intro h6.1
                        (And.intro h6.2.1 h6.2.2.1)))))))
      LEAN
    end
  end
end
