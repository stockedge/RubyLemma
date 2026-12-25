# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "pathname"
require "prism"
require "psych"
require "timeout"

module RailsFormal
  # W-RF01.1 / #198 static, read-only inventory for an external Rails checkout.
  #
  # The scanner never loads, requires, evaluates, or shells out to Ruby code
  # from the target checkout. Git is invoked only for read-only revision and
  # working-tree status queries, with optional index locks disabled. Network
  # and LLM clients are not used in this module.
  module ReadOnlyInventory
    VERSION = "1.0.0"
    KIND = "rails_formal_read_only_inventory"

    REQUIRED_CATEGORIES = %w[
      route model policy service job callback schema migration spec lockfile rbs config
    ].freeze
    CATEGORIES = (REQUIRED_CATEGORIES + %w[controller]).freeze
    STATUSES = %w[analyzed unparsed dynamic out_of_scope].freeze
    DECLARATION_STATUSES = %w[analyzed unparsed dynamic].freeze

    DYNAMIC_METHODS = %w[
      eval instance_eval class_eval module_eval instance_exec class_exec module_exec
      define_method define_singleton_method method_missing send public_send __send__
      const_get const_set constantize safe_constantize
    ].freeze

    CALLBACK_MACROS = %w[
      before_action after_action around_action prepend_before_action append_after_action
      prepend_around_action append_around_action skip_before_action skip_after_action
      skip_around_action
      before_validation after_validation before_save after_save around_save
      before_create after_create around_create before_update after_update around_update
      before_destroy after_destroy around_destroy after_commit after_rollback
      after_initialize after_find after_touch
    ].freeze

    ROUTE_VERBS = %w[get post patch put delete options head].freeze
    ROUTE_MACROS = (ROUTE_VERBS + %w[root match resources resource namespace scope mount]).freeze

    SECRET_PATH_PATTERNS = [
      %r{(?:^|/)\.env\z},
      %r{(?:^|/)\.env\.(?:local|development|test|production|staging)\z},
      %r{(?:^|/)config/master\.key\z},
      %r{(?:^|/)config/credentials/[^/]+\.key\z},
      %r{(?:^|/)(?:id_rsa|id_dsa|id_ecdsa|id_ed25519)\z},
      %r{(?:^|/)\.aws/credentials\z},
      %r{(?:^|/)\.netrc\z},
      %r{\.(?:pem|p12|pfx|jks|keystore)\z}i
    ].freeze

    SECRET_CONTENT_PATTERNS = [
      ["private_key_block", /-----BEGIN (?:RSA |EC |DSA |OPENSSH |PGP )?PRIVATE KEY-----/],
      ["aws_access_key", /\b(?:AKIA|ASIA)[0-9A-Z]{16}\b/],
      ["github_token", /\bgh[pousr]_[A-Za-z0-9]{36,}\b/],
      ["slack_token", /\bxox[baprs]-[A-Za-z0-9-]{10,}\b/],
      ["openai_key", /\bsk-[A-Za-z0-9_-]{20,}\b/],
      ["google_api_key", /\bAIza[0-9A-Za-z_-]{35}\b/],
      ["gitlab_token", /\bglpat-[A-Za-z0-9_-]{20,}\b/],
      ["embedded_credential_uri", %r{\b(?:postgres(?:ql)?|mysql2?|redis|mongodb(?:\+srv)?)://[^/\s:@]+:[^/\s@]+@}]
    ].freeze

    GENERIC_SECRET_ASSIGNMENT = /\A\s*(?:password|passwd|secret|secret_key_base|api[_-]?key|access[_-]?token|auth[_-]?token|private[_-]?key)\s*[:=]\s*(['"]?)([^'"\s#]{8,})\1\s*(?:#.*)?\z/i
    SECRET_PLACEHOLDER = /\A(?:changeme|change_me|example|placeholder|dummy|test|secret|password|redacted|none|null|false|true|todo|<[^>]+>|[x*]{6,})\z/i

    class InvalidInput < StandardError; end
    class PolicyViolation < StandardError
      attr_reader :code, :path, :line, :rule

      def initialize(message, code:, path: nil, line: nil, rule: nil)
        super(message)
        @code = code
        @path = path
        @line = line
        @rule = rule
      end

      def to_h
        { "code" => code, "message" => message, "path" => path, "line" => line, "rule" => rule }.compact
      end
    end

    module_function

    def scan(root:, repository: nil, revision: nil, require_revision: false, timeout: 60)
      raise InvalidInput, "--require-revision requires --revision SHA" if require_revision && blank?(revision)
      raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?

      lexical_root = File.expand_path(root.to_s)
      raise InvalidInput, "repository checkout does not exist" unless File.exist?(lexical_root)
      raise InvalidInput, "repository checkout must be a directory" unless File.directory?(lexical_root)
      if File.lstat(lexical_root).symlink?
        raise PolicyViolation.new("repository root must not be a symlink",
                                  code: "symlink_root", path: File.basename(lexical_root))
      end

      physical_root = File.realpath(lexical_root)
      repository_info = repository_state(physical_root, repository: repository, revision: revision)
      scanner = Scanner.new(physical_root, repository_info)
      document = Timeout.timeout(timeout) { scanner.scan }
      document["tool"]["version"] = VERSION
      document["timeout_seconds"] = timeout
      validate!(document)
      document
    rescue SystemCallError => error
      raise InvalidInput, "cannot access repository checkout: #{error.class}"
    end

    def validate!(document)
      raise InvalidInput, "inventory schema_version must be 1" unless document["schema_version"] == 1
      raise InvalidInput, "inventory kind is invalid" unless document["kind"] == KIND
      raise InvalidInput, "inventory mode must be static_read_only" unless document["mode"] == "static_read_only"
      raise InvalidInput, "inventory safety policy is incomplete" unless document.dig("safety", "static_read_only") == true &&
                                                                       document.dig("safety", "target_ruby_executed") == false
      files = document.fetch("inventory").fetch("categories").values.flat_map { |entry| entry.fetch("files") } +
              document.fetch("inventory").fetch("out_of_scope")
      files.each do |entry|
        raise InvalidInput, "file path must be repository relative: #{entry['path'].inspect}" unless
          relative_path?(entry.fetch("path"))
        raise InvalidInput, "unknown file status: #{entry['status'].inspect}" unless STATUSES.include?(entry["status"])
      end
      declarations = document.fetch("inventory").fetch("categories").values.flat_map { |entry| entry.fetch("declarations") }
      declarations.each do |entry|
        raise InvalidInput, "declaration path must be repository relative" unless relative_path?(entry.fetch("path"))
        raise InvalidInput, "unknown declaration status: #{entry['status'].inspect}" unless DECLARATION_STATUSES.include?(entry["status"])
      end
      check_denominator!(document, files, declarations)
      document
    end

    def check_denominator!(document, files, declarations)
      file_denominator = document.fetch("denominators").fetch("files")
      counts = STATUSES.to_h { |status| [status, files.count { |entry| entry["status"] == status }] }
      raise InvalidInput, "file denominator total mismatch" unless file_denominator.fetch("total") == files.length
      counts.each do |status, count|
        raise InvalidInput, "file denominator #{status} mismatch" unless file_denominator.fetch(status) == count
      end
      raise InvalidInput, "file denominator is not balanced" unless counts.values.sum == files.length &&
                                                                   file_denominator.fetch("balanced") == true

      declaration_denominator = document.fetch("denominators").fetch("declarations")
      declaration_counts = DECLARATION_STATUSES.to_h { |status| [status, declarations.count { |entry| entry["status"] == status }] }
      raise InvalidInput, "declaration denominator total mismatch" unless declaration_denominator.fetch("total") == declarations.length
      declaration_counts.each do |status, count|
        raise InvalidInput, "declaration denominator #{status} mismatch" unless declaration_denominator.fetch(status) == count
      end
      raise InvalidInput, "declaration denominator is not balanced" unless
        declaration_counts.values.sum == declarations.length && declaration_denominator.fetch("balanced") == true
    end

    def repository_state(root, repository: nil, revision: nil)
      name = repository.to_s.strip
      name = File.basename(root) if name.empty?
      git_version = tool_version("git", "--version")
      stdout, _stderr, status = Open3.capture3(
        { "GIT_OPTIONAL_LOCKS" => "0" },
        "git", "--no-optional-locks", "-C", root, "rev-parse", "--is-inside-work-tree"
      )
      git_repo = status.success? && stdout.strip == "true"
      if !git_repo
        raise InvalidInput, "--revision cannot be verified outside a git repository" unless blank?(revision)
        return {
          "name" => name, "git_repository" => false, "commit" => nil, "commit_status" => "unversioned",
          "dirty" => nil, "dirty_state" => "unversioned", "dirty_entry_count" => 0, "dirty_entries" => [],
          "revision_requested" => nil, "revision_verified" => nil,
          "git_tool_version" => git_version
        }
      end

      head_out, _head_err, head_status = Open3.capture3(
        { "GIT_OPTIONAL_LOCKS" => "0" },
        "git", "--no-optional-locks", "-C", root, "rev-parse", "--verify", "HEAD"
      )
      commit = head_status.success? ? head_out.strip : nil
      commit = nil if commit == ""
      verified = nil
      unless blank?(revision)
        requested = revision.to_s.strip
        resolved, _res_err, res_status = Open3.capture3(
          { "GIT_OPTIONAL_LOCKS" => "0" },
          "git", "--no-optional-locks", "-C", root, "rev-parse", "--verify", "#{requested}^{commit}"
        )
        unless commit && res_status.success? && resolved.strip == commit
          raise InvalidInput, "checkout revision mismatch: expected #{requested}, got #{commit || 'unborn HEAD'}"
        end
        verified = true
      end

      prefix_out, _prefix_err, prefix_status = Open3.capture3(
        { "GIT_OPTIONAL_LOCKS" => "0" },
        "git", "--no-optional-locks", "-C", root, "rev-parse", "--show-prefix"
      )
      prefix = prefix_status.success? ? prefix_out.strip.tr("\\", "/") : ""
      status_out, status_err, status_status = Open3.capture3(
        { "GIT_OPTIONAL_LOCKS" => "0" },
        "git", "--no-optional-locks", "-C", root, "status", "--porcelain=v1", "-z",
        "--untracked-files=all", "--", "."
      )
      raise InvalidInput, "cannot read checkout status: #{status_err.strip}" unless status_status.success?
      dirty_entries = parse_git_status(status_out, prefix)
      {
        "name" => name, "git_repository" => true, "commit" => commit,
        "commit_status" => commit ? "resolved" : "unversioned",
        "dirty" => !dirty_entries.empty?, "dirty_state" => dirty_entries.empty? ? "clean" : "dirty",
        "dirty_entry_count" => dirty_entries.length, "dirty_entries" => dirty_entries,
        "revision_requested" => blank?(revision) ? nil : revision.to_s.strip,
        "revision_verified" => verified,
        "git_tool_version" => git_version
      }
    end

    def parse_git_status(output, prefix = "")
      tokens = output.split("\0")
      entries = []
      until tokens.empty?
        token = tokens.shift
        next if token.nil? || token.empty?
        code = token[0, 2]
        path = token[3..].to_s.tr("\\", "/")
        # With -z, rename/copy entries place the source path in the next NUL token.
        tokens.shift if code.start_with?("R", "C") && !tokens.empty?
        path = path.delete_prefix(prefix) unless prefix.empty?
        entries << { "status" => code, "path" => path } unless path.empty?
      end
      entries.sort_by { |entry| [entry.fetch("path"), entry.fetch("status")] }
    end

    def tool_version(*command)
      stdout, _stderr, status = Open3.capture3(*command)
      status.success? ? stdout.strip : "unavailable"
    rescue Errno::ENOENT
      "unavailable"
    end

    def blank?(value)
      value.nil? || value.to_s.strip.empty?
    end

    def relative_path?(path)
      path.is_a?(String) && !path.empty? && !path.start_with?("/", "\\") &&
        !path.match?(/\A[A-Za-z]:/) && !path.split(/[\\\/]/).include?("..")
    end

    def normalize_path(path)
      path.to_s.tr("\\", "/").sub(%r{/\z}, "")
    end

    def path_inside_root?(path, root)
      candidate = normalize_path(File.realpath(path))
      base = normalize_path(File.realpath(root))
      if Gem.win_platform?
        candidate = candidate.downcase
        base = base.downcase
      end
      candidate == base || candidate.start_with?("#{base}/")
    end

    class Scanner
      def initialize(root, repository_info)
        @root = root
        @repository_info = repository_info
        @categories = CATEGORIES.to_h do |category|
          [category, { "files" => [], "declarations" => [] }]
        end
        @out_of_scope = []
        @excluded_vcs_directories = 0
        @rbs_version = load_rbs_version
      end

      def scan
        walk_directory(@root, "")
        finalize_denominators
        files = @categories.values.flat_map { |entry| entry.fetch("files") } + @out_of_scope
        manifest = files.map { |entry| entry.values_at("path", "category", "status", "sha256") }
        document = {
          "schema_version" => 1,
          "kind" => KIND,
          "status" => "complete",
          "mode" => "static_read_only",
          "tool" => {
            "name" => "rails_formal_read_only_inventory",
            "version" => VERSION,
            "tool_versions" => {
              "ruby" => RUBY_VERSION,
              "prism" => Prism::VERSION,
              "psych" => Psych::VERSION,
              "rbs" => @rbs_version,
              "git" => @repository_info.fetch("git_tool_version")
            }
          },
          "repository" => @repository_info.reject { |key, _| key == "git_tool_version" },
          "safety" => {
            "static_read_only" => true,
            "target_ruby_executed" => false,
            "target_process_executions" => 0,
            "network_connections" => 0,
            "production_connections" => 0,
            "external_llm_calls" => 0,
            "symlink_policy" => "reject_all",
            "root_escape_policy" => "reject",
            "secret_policy" => "reject",
            "vcs_metadata_excluded" => ".git",
            "excluded_vcs_directory_count" => @excluded_vcs_directories
          },
          "inventory" => {
            "categories" => @categories,
            "out_of_scope" => @out_of_scope.sort_by { |entry| entry.fetch("path") }
          },
          "denominators" => @denominators,
          "input_manifest_sha256" => Digest::SHA256.hexdigest(JSON.generate(manifest.sort_by { |row| row[0] })),
          "limitations" => [
            "Static read-only inventory only; target Ruby code is never loaded or executed.",
            "File-level analysis does not prove runtime behavior or semantic equivalence.",
            "Dynamic metaprogramming is counted as dynamic and is not resolved statically.",
            "Files outside the declared categories are counted under out_of_scope and are not analyzed.",
            "VCS metadata under .git is excluded from the source denominator.",
            "No production connection, secret disclosure, or external LLM transmission is attempted."
          ]
        }
        document
      end

      def walk_directory(directory, relative_prefix)
        children = Dir.children(directory).sort
        children.each do |name|
          relative = relative_prefix.empty? ? name : "#{relative_prefix}/#{name}"
          absolute = File.join(directory, name)
          stat = File.lstat(absolute)
          if stat.symlink?
            raise PolicyViolation.new("symlink encountered in checkout", code: "symlink",
                                      path: relative, rule: "symlink_policy")
          end
          if stat.directory?
            if name == ".git"
              @excluded_vcs_directories += 1
              next
            end
            raise PolicyViolation.new("directory resolves outside repository root", code: "root_escape",
                                      path: relative, rule: "root_escape_policy") unless
              ReadOnlyInventory.path_inside_root?(absolute, @root)
            walk_directory(absolute, relative)
          elsif stat.file?
            raise PolicyViolation.new("file resolves outside repository root", code: "root_escape",
                                      path: relative, rule: "root_escape_policy") unless
              ReadOnlyInventory.path_inside_root?(absolute, @root)
            add_file(absolute, relative, stat)
          else
            raise PolicyViolation.new("non-regular file encountered in checkout", code: "non_regular_file",
                                      path: relative, rule: "symlink_policy")
          end
        end
      end

      def add_file(absolute, relative, stat)
        reject_secret_path!(relative)
        category = categorize(relative)
        if category.nil?
          @out_of_scope << {
            "path" => relative, "category" => "out_of_scope", "status" => "out_of_scope",
            "bytes" => stat.size, "reason" => "file is outside the declared read-only inventory categories"
          }
          return
        end
        entry, declarations = analyze_file(absolute, relative, category, stat)
        @categories.fetch(category).fetch("files") << entry
        declarations.each do |declaration|
          @categories.fetch(declaration.fetch("category")).fetch("declarations") << declaration
        end
      end

      def categorize(relative)
        return "rbs" if relative.end_with?(".rbs")
        return "route" if relative == "config/routes.rb" || relative.match?(%r{\Aconfig/routes/.+\.rb\z})
        return "schema" if relative.match?(%r{\Adb/(?:schema|structure)\.(?:rb|sql)\z}) ||
                           relative.match?(%r{\Adb/[^/]*schema[^/]*\.sql\z})
        return "migration" if relative.match?(%r{\Adb/migrate/.+\.rb\z})
        return "model" if relative.match?(%r{\Aapp/models/.+\.rb\z})
        return "policy" if relative.match?(%r{\Aapp/(?:policies|policy|authorization)/.+\.rb\z})
        return "service" if relative.match?(%r{\Aapp/services/.+\.rb\z})
        return "job" if relative.match?(%r{\Aapp/(?:jobs|workers)/.+\.rb\z})
        return "callback" if relative.match?(%r{\Aapp/callbacks/.+\.rb\z})
        return "controller" if relative.match?(%r{\Aapp/controllers/.+\.rb\z})
        return "spec" if relative.match?(%r{\A(?:spec|test)/.+\.rb\z})
        return "lockfile" if lockfile?(relative)
        return "config" if relative == "config.ru" || relative.start_with?("config/")
        nil
      end

      def lockfile?(relative)
        basename = File.basename(relative)
        %w[Gemfile Gemfile.lock gems.rb gems.locked package-lock.json yarn.lock pnpm-lock.yaml
           composer.lock].include?(basename)
      end

      def reject_secret_path!(relative)
        match = SECRET_PATH_PATTERNS.find { |pattern| relative.match?(pattern) }
        return unless match
        raise PolicyViolation.new("secret-bearing file path is rejected before reading",
                                  code: "secret_path", path: relative, rule: "secret_policy")
      end

      def analyze_file(absolute, relative, category, stat)
        if encrypted_config?(relative)
          return [base_entry(relative, category, "unparsed", stat,
                             reason: "encrypted config is not decrypted or parsed"), []]
        end
        bytes = File.binread(absolute)
        source = bytes.dup.force_encoding("UTF-8")
        unless source.valid_encoding?
          return [base_entry(relative, category, "unparsed", stat,
                             reason: "non-UTF-8 content cannot be statically inventoried"), []]
        end
        reject_secret_content!(relative, source, category)
        sha = Digest::SHA256.hexdigest(bytes)
        line_count = source.each_line.count

        case analysis_format(relative, category)
        when :ruby
          analyze_ruby(relative, category, source, sha, stat, line_count)
        when :yaml
          analyze_yaml(relative, category, source, sha, stat, line_count)
        when :json
          analyze_json(relative, category, source, sha, stat, line_count)
        when :rbs
          analyze_rbs(relative, category, source, sha, stat, line_count)
        when :sql
          analyze_sql(relative, category, source, sha, stat, line_count)
        when :lockfile
          analyze_lockfile(relative, category, source, sha, stat, line_count)
        else
          [base_entry(relative, category, "analyzed", stat, sha: sha, line_count: line_count,
                                                                 parser: "static_text"), []]
        end
      end

      def encrypted_config?(relative)
        relative.start_with?("config/") && relative.match?(/\.enc\z/)
      end

      def analysis_format(relative, category)
        return :ruby if relative.end_with?(".rb", ".ru")
        return :rbs if category == "rbs"
        return :yaml if relative.match?(/\.(?:ya?ml)\z/)
        return :json if relative.end_with?(".json")
        return :sql if relative.end_with?(".sql")
        return :lockfile if category == "lockfile"
        :text
      end

      def base_entry(relative, category, status, stat, sha: nil, line_count: nil, parser: nil, reason: nil)
        entry = { "path" => relative, "category" => category, "status" => status, "bytes" => stat.size }
        entry["sha256"] = sha if sha
        entry["line_count"] = line_count unless line_count.nil?
        entry["parser"] = parser if parser
        entry["reason"] = reason if reason
        entry
      end

      def reject_secret_content!(relative, source, category)
        SECRET_CONTENT_PATTERNS.each do |rule, pattern|
          match = pattern.match(source)
          next unless match
          line = source[0, match.begin(0)].count("\n") + 1
          raise PolicyViolation.new("secret material detected in checkout file",
                                    code: "secret_content", path: relative, line: line, rule: rule)
        end
        return if %w[spec].include?(category)
        return unless %w[config model policy service job callback controller route migration schema lockfile rbs].include?(category)

        source.each_line.with_index(1) do |line, index|
          match = GENERIC_SECRET_ASSIGNMENT.match(line)
          next unless match
          value = match[2].to_s
          next if value.match?(SECRET_PLACEHOLDER)
          next unless secret_like_literal?(value)
          raise PolicyViolation.new("literal secret assignment detected in checkout file",
                                    code: "secret_assignment", path: relative, line: index, rule: "secret_policy")
        end
      end

      def secret_like_literal?(value)
        return false if value.empty? || value.length < 8
        return false if value.match?(/\A(?:<|%\=|ENV|uri\.|config\.)/)

        value.match?(/[A-Za-z]/) && value.match?(/\d|[A-Za-z]{2}/) && value.chars.uniq.length >= 4
      end

      def analyze_ruby(relative, category, source, sha, stat, line_count)
        parsed = Prism.parse(source, filepath: relative)
        unless parsed.success?
          message = parsed.errors.first&.message || "Ruby syntax error"
          return [base_entry(relative, category, "unparsed", stat, sha: sha, line_count: line_count,
                             parser: "prism", reason: "prism_parse_error: #{message}"), []]
        end
        dynamic = []
        declarations = []
        walk_ast(parsed.value) do |node|
          next unless node.is_a?(Prism::CallNode)
          name = node.name.to_s
          if DYNAMIC_METHODS.include?(name)
            dynamic << { "line" => node.location.start_line, "construct" => name }
          end
          if route_file?(relative) && ROUTE_MACROS.include?(name) && node.receiver.nil?
            declarations << route_declaration(relative, node, name, sha)
          end
          if callback_host?(category) && CALLBACK_MACROS.include?(name) && node.receiver.nil?
            declarations << callback_declaration(relative, node, name, sha)
          end
        end
        dynamic.uniq!
        declarations.uniq!
        status = dynamic.empty? ? "analyzed" : "dynamic"
        entry = base_entry(relative, category, status, stat, sha: sha, line_count: line_count, parser: "prism")
        entry["dynamic_constructs"] = dynamic unless dynamic.empty?
        entry["declaration_count"] = declarations.length
        [entry, declarations]
      end

      def route_file?(relative)
        relative == "config/routes.rb" || relative.match?(%r{\Aconfig/routes/.+\.rb\z})
      end

      def callback_host?(category)
        %w[model controller job service policy callback].include?(category)
      end

      def walk_ast(node, &block)
        yield node
        node.child_nodes.compact.each { |child| walk_ast(child, &block) }
      end

      def route_declaration(relative, node, macro, sha)
        args = node.arguments&.arguments || []
        literal_path = literal_value(args[0])
        target = keyword_literal(args, "to")
        status = if literal_path
                   "analyzed"
                 else
                   "dynamic"
                 end
        declaration = {
          "category" => "route", "kind" => "route_declaration", "path" => relative,
          "line" => node.location.start_line, "column" => node.location.start_column,
          "macro" => macro, "source_sha256" => sha, "status" => status
        }
        declaration["http_method"] = macro if ROUTE_VERBS.include?(macro)
        declaration["route_path"] = literal_path if literal_path
        declaration["target"] = target if target
        declaration["reason"] = "route path/target is not a static literal" unless status == "analyzed"
        declaration
      end

      def callback_declaration(relative, node, macro, sha)
        args = node.arguments&.arguments || []
        target = literal_value(args[0])
        if target.nil? && node.block
          target = "(block)"
          status = "dynamic"
        elsif target
          status = "analyzed"
        else
          status = "dynamic"
        end
        declaration = {
          "category" => "callback", "kind" => "callback_declaration", "path" => relative,
          "line" => node.location.start_line, "column" => node.location.start_column,
          "macro" => macro, "target" => target, "source_sha256" => sha, "status" => status
        }
        declaration["reason"] = "callback target is not a static literal" unless status == "analyzed"
        declaration
      end

      def literal_value(node)
        return nil if node.nil?
        case node
        when Prism::StringNode, Prism::SymbolNode
          node.respond_to?(:unescaped) ? node.unescaped : node.slice
        else
          nil
        end
      end

      def keyword_literal(args, key)
        args.each do |argument|
          next unless argument.is_a?(Prism::KeywordHashNode) || argument.is_a?(Prism::HashNode)
          argument.elements.each do |element|
            next unless element.is_a?(Prism::AssocNode)
            key_node = element.key
            key_name = literal_value(key_node)
            next unless key_name == key
            return literal_value(element.value)
          end
        end
        nil
      end

      def analyze_yaml(relative, category, source, sha, stat, line_count)
        sanitized = source.gsub(/<%.*?%>/m) { |match| "ERB" + (" " * [match.length - 3, 0].max) }
        Psych.parse(sanitized)
        [base_entry(relative, category, "analyzed", stat, sha: sha, line_count: line_count,
                    parser: "psych_ast"), []]
      rescue Psych::SyntaxError => error
        [base_entry(relative, category, "unparsed", stat, sha: sha, line_count: line_count,
                    parser: "psych_ast", reason: "yaml_parse_error: #{error.problem}"), []]
      end

      def analyze_json(relative, category, source, sha, stat, line_count)
        JSON.parse(source)
        [base_entry(relative, category, "analyzed", stat, sha: sha, line_count: line_count,
                    parser: "json"), []]
      rescue JSON::ParserError => error
        [base_entry(relative, category, "unparsed", stat, sha: sha, line_count: line_count,
                    parser: "json", reason: "json_parse_error: #{error.message.lines.first.to_s.strip}"), []]
      end

      def analyze_rbs(relative, category, source, sha, stat, line_count)
        begin
          require "rbs"
        rescue LoadError
          return [base_entry(relative, category, "unparsed", stat, sha: sha, line_count: line_count,
                             parser: "rbs", reason: "rbs_parser_unavailable"), []]
        end
        declarations = RBS::Parser.parse_signature(source)
        entry = base_entry(relative, category, "analyzed", stat, sha: sha, line_count: line_count, parser: "rbs")
        entry["declaration_count"] = declarations.length
        [entry, []]
      rescue StandardError => error
        [base_entry(relative, category, "unparsed", stat, sha: sha, line_count: line_count,
                    parser: "rbs", reason: "rbs_parse_error: #{error.class}: #{error.message.lines.first.to_s.strip}"), []]
      end

      def analyze_sql(relative, category, source, sha, stat, line_count)
        tables = source.scan(/CREATE\s+TABLE\s+(?:IF\s+NOT\s+EXISTS\s+)?[`"\w.]+/i).length
        entry = base_entry(relative, category, "analyzed", stat, sha: sha, line_count: line_count,
                           parser: "sql_static")
        entry["table_statement_count"] = tables
        [entry, []]
      end

      def analyze_lockfile(relative, category, source, sha, stat, line_count)
        parser = if relative.end_with?(".json")
                   JSON.parse(source)
                   "json"
                 elsif relative == "Gemfile" || relative == "gems.rb"
                   parsed = Prism.parse(source, filepath: relative)
                   raise "gem manifest syntax error" unless parsed.success?
                   "prism"
                 else
                   "text_lockfile"
                 end
        entry = base_entry(relative, category, "analyzed", stat, sha: sha, line_count: line_count, parser: parser)
        entry["locked_gem_count"] = source.scan(/^    [\w.-]+ \([\w.-]+(?:-[\w.-]+)?\)$/).length if
          relative.end_with?("Gemfile.lock", "gems.locked")
        [entry, []]
      rescue StandardError => error
        [base_entry(relative, category, "unparsed", stat, sha: sha, line_count: line_count,
                    parser: "lockfile", reason: "lockfile_parse_error: #{error.message.lines.first.to_s.strip}"), []]
      end

      def load_rbs_version
        require "rbs"
        RBS::VERSION
      rescue LoadError
        "unavailable"
      end

      def finalize_denominators
        files = @categories.values.flat_map { |entry| entry.fetch("files") } + @out_of_scope
        declarations = @categories.values.flat_map { |entry| entry.fetch("declarations") }
        file_counts = STATUSES.to_h { |status| [status, files.count { |entry| entry["status"] == status }] }
        declaration_counts = DECLARATION_STATUSES.to_h do |status|
          [status, declarations.count { |entry| entry["status"] == status }]
        end
        category_counts = CATEGORIES.to_h do |category|
          category_files = @categories.fetch(category).fetch("files")
          counts = STATUSES.to_h { |status| [status, category_files.count { |entry| entry["status"] == status }] }
          [category, { "total" => category_files.length }.merge(counts)]
        end
        category_counts["out_of_scope"] = {
          "total" => @out_of_scope.length, "analyzed" => 0, "unparsed" => 0, "dynamic" => 0,
          "out_of_scope" => @out_of_scope.length
        }
        declaration_category_counts = %w[route callback].to_h do |category|
          rows = @categories.fetch(category).fetch("declarations")
          counts = DECLARATION_STATUSES.to_h { |status| [status, rows.count { |row| row["status"] == status }] }
          [category, { "total" => rows.length }.merge(counts)]
        end
        @categories.each_value do |entry|
          entry["files"].sort_by! { |row| row.fetch("path") }
          entry["declarations"].sort_by! { |row| [row.fetch("path"), row.fetch("line"), row.fetch("kind")] }
        end
        @denominators = {
          "files" => {
            "total" => files.length, "analyzed" => file_counts.fetch("analyzed"),
            "unparsed" => file_counts.fetch("unparsed"), "dynamic" => file_counts.fetch("dynamic"),
            "out_of_scope" => file_counts.fetch("out_of_scope"),
            "balanced" => file_counts.values.sum == files.length,
            "categories" => category_counts
          },
          "declarations" => {
            "total" => declarations.length, "analyzed" => declaration_counts.fetch("analyzed"),
            "unparsed" => declaration_counts.fetch("unparsed"), "dynamic" => declaration_counts.fetch("dynamic"),
            "balanced" => declaration_counts.values.sum == declarations.length,
            "categories" => declaration_category_counts
          },
          "display" => "files: analyzed=#{file_counts.fetch('analyzed')} unparsed=#{file_counts.fetch('unparsed')} " \
                       "dynamic=#{file_counts.fetch('dynamic')} out_of_scope=#{file_counts.fetch('out_of_scope')} " \
                       "total=#{files.length}; declarations: analyzed=#{declaration_counts.fetch('analyzed')} " \
                       "dynamic=#{declaration_counts.fetch('dynamic')} unparsed=#{declaration_counts.fetch('unparsed')} " \
                       "total=#{declarations.length}"
        }
      end
    end
  end
end
