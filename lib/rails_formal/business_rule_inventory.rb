# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "prism"
require "timeout"
require_relative "evidence"
require_relative "domain_synthesis"
require_relative "spec_views"
require_relative "semantic_diff"
require_relative "effect_target_extractor"

module RailsFormal
  # W-RF03.1 / #200 static business-rule inventory.
  #
  # This module reads a Rails checkout (or a neutral fixture) and extracts
  # scattered business-rule sites with source spans, static dependencies,
  # state reads/writes, effects, and explicit duplicate/contradiction/
  # unconfirmed/misidentification/dynamic-call findings.
  #
  # It reuses the existing bounded extractors instead of re-implementing them:
  # - EvidenceExtractor for typed source evidence and test-method provenance
  # - DomainSynthesis::DomainSemanticLayer for pre-state/post-outcome vocabulary
  # - SpecViews::SpecificationRegistry to keep implementation-derived
  #   descriptions separate from (unapproved) normative requirements
  # - SemanticDiff.expressions for finite-domain duplicate/conflict witnesses
  # - EffectTargetExtractor (the implementation behind
  #   tools/extract_effect_target.rb) for the bounded Rails controller target
  #
  # The scanner never loads or executes target Ruby code, never calls an LLM,
  # and never promotes an implementation description or test expectation into
  # a normative specification.
  module BusinessRuleInventory
    VERSION = "1.0.0"
    SCHEMA_VERSION = 1
    KIND = "rails_formal_business_rule_inventory"
    CATALOG_KIND = "rails_formal_business_rule_catalog"
    CATALOG_SCHEMA_VERSION = 1
    DEFAULT_CATALOG = File.expand_path("../../rails_formal/rules/catalog.json", __dir__)

    CATEGORIES = %w[route controller model policy service callback sql test].freeze
    KINDS = %w[authorization calculation approval other].freeze
    REQUIRED_RULE_KINDS = %w[authorization calculation approval].freeze
    FILE_STATUSES = %w[analyzed unparsed unsupported].freeze
    SITE_STATUSES = %w[confirmed_static unconfirmed dynamic_unresolved].freeze

    DYNAMIC_METHODS = %w[
      eval instance_eval class_eval module_eval instance_exec class_exec module_exec
      define_method define_singleton_method method_missing send public_send __send__
      const_get const_set constantize safe_constantize
    ].freeze

    CALLBACK_MACROS = %w[
      before_action after_action around_action prepend_before_action append_after_action
      prepend_around_action append_around_action skip_before_action skip_after_action
      skip_around_action rescue_from
      before_validation after_validation before_save after_save around_save
      before_create after_create around_create before_update after_update around_update
      before_destroy after_destroy around_destroy after_commit after_rollback
      after_initialize after_find after_touch
    ].freeze

    ROUTE_METHODS = %w[get post patch put delete options head].freeze

    COMPARISON_OPERATORS = %w[<= < >= > == !=].freeze
    ARITHMETIC_OPERATORS = %w[+ - * / %].freeze
    WRITE_METHODS = %w[
      create create! update update! update_columns update_attribute update_all save save!
      destroy destroy! delete delete_all insert insert_all upsert upsert_all
      mark_approved! consume_leave_days! append audit!
    ].freeze
    READ_METHODS = %w[find find_by find_by! first last where lock! reload exists? count pluck].freeze
    FIELD_NAME_PATTERN = /\A(?:[a-z_][a-z0-9_]*_(?:used|total|days|amount|fee|tax|net|gross|percent|rate|limit|count|key|id|after|at)|leave_used|requested_days|approved_by|approved\?|role_kind|department|remaining|used|total|amount|fee|net|gross|tax|days|role)\z/

    DEFAULT_PATTERNS = {
      "authorization" => [
        /\A(?:authorize|authorise|authorized\?|leave_authorized\?|leave_allowed\?|require_authenticated_user!?|authenticate_example_user!?|to_verified_role|to_verified_leave_party|supervises|role_kind)\z/i,
        /authoriz/i
      ],
      "calculation" => [
        /\A(?:calculate|compute|evaluate_leave_request|remaining_leave|carryover_days|calculate_pay_slip|gross_salary|overtime_pay|fee|compute_fee|calculate_fee|net_pay|tax_amount)\z/i,
        /(?:remaining|carryover|calculate_|evaluate_leave|fee|tax|gross|net_pay|payroll|paids|leavepolicy)/i
      ],
      "approval" => [
        /\A(?:approve|approved\?|approval|mark_approved!?|leave_approved|leave_approval_rejected|ensure_same_payload!?|approved_by)\z/i,
        /(?:approve|approved|approval|idempot|replay|ensure_same_payload)/i
      ],
      "other" => []
    }.freeze

    IDENTIFIER_PATTERN = /\A(?:id|uuid|key|token|ref|reference|external_ref|tenant_id|user_id|[a-z_]+_(?:id|uuid|ref|key))\z/i

    class InvalidInput < ArgumentError; end
    class InvalidCatalog < ArgumentError; end

    module_function

    def load_catalog(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue Errno::ENOENT
      raise InvalidInput, "business rule catalog not found: #{File.basename(path)}"
    rescue JSON::ParserError => error
      raise InvalidInput, "invalid business rule catalog JSON: #{error.message}"
    end

    def validate_catalog!(document)
      raise InvalidCatalog, "catalog must be an object" unless document.is_a?(Hash)
      raise InvalidCatalog, "unsupported catalog schema_version" unless document["schema_version"] == CATALOG_SCHEMA_VERSION
      raise InvalidCatalog, "catalog kind is invalid" unless document["kind"] == CATALOG_KIND
      raise InvalidCatalog, "catalog_version must be a nonempty string" unless document["catalog_version"].is_a?(String) && !document["catalog_version"].strip.empty?
      rules = document["rules"]
      raise InvalidCatalog, "catalog rules must be a nonempty array" unless rules.is_a?(Array) && !rules.empty?

      seen = {}
      rules.each_with_index do |rule, index|
        raise InvalidCatalog, "rule #{index} must be an object" unless rule.is_a?(Hash)
        id = rule["id"]
        raise InvalidCatalog, "rule #{index} id must match RF-RULE-... pattern" unless id.is_a?(String) && id.match?(/\A[A-Z][A-Z0-9-]{2,}\z/)
        raise InvalidCatalog, "duplicate rule id #{id}" if seen[id]
        seen[id] = true
        raise InvalidCatalog, "#{id}: unknown rule kind #{rule['kind'].inspect}" unless KINDS.include?(rule["kind"])
        %w[title description].each do |key|
          value = rule[key]
          raise InvalidCatalog, "#{id}: #{key} must be a nonempty string" unless value.is_a?(String) && !value.strip.empty?
        end
        %w[keywords call_patterns callback_patterns constant_patterns state_fields effect_kinds].each do |key|
          next unless rule.key?(key)
          values = rule[key]
          raise InvalidCatalog, "#{id}: #{key} must be an array of nonempty strings" unless
            values.is_a?(Array) && values.all? { |value| value.is_a?(String) && !value.strip.empty? }
        end
        Array(rule["call_patterns"]).each do |pattern|
          begin
            Regexp.new(pattern, Regexp::IGNORECASE)
          rescue RegexpError => error
            raise InvalidCatalog, "#{id}: invalid call pattern #{pattern.inspect}: #{error.message}"
          end
        end
        Array(rule["callback_patterns"]).each do |pattern|
          begin
            Regexp.new(pattern, Regexp::IGNORECASE)
          rescue RegexpError => error
            raise InvalidCatalog, "#{id}: invalid callback pattern #{pattern.inspect}: #{error.message}"
          end
        end
        next unless rule.key?("domains")
        domains = rule["domains"]
        raise InvalidCatalog, "#{id}: domains must be an object of nonempty arrays" unless domains.is_a?(Hash) && domains.all? { |key, values| key.is_a?(String) && values.is_a?(Array) && !values.empty? }
      end
      document
    end

    def scan(root:, rules_path: nil, rules_document: nil, repository: nil, timeout: 60)
      raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?

      root = File.expand_path(root.to_s)
      raise InvalidInput, "scanned root does not exist: #{File.basename(root)}" unless File.directory?(root)

      catalog_document = if rules_document
        validate_catalog!(rules_document)
      else
        validate_catalog!(load_catalog(File.expand_path(rules_path || DEFAULT_CATALOG)))
      end
      catalog_sha256 = Digest::SHA256.hexdigest(JSON.generate(catalog_document))
      scanner = Scanner.new(root: root, catalog: catalog_document, catalog_sha256: catalog_sha256,
                            repository: repository)
      document = Timeout.timeout(timeout) { scanner.scan }
      validate!(document)
      document
    rescue Timeout::Error
      raise InvalidInput, "business rule inventory scan timed out; no partial result accepted"
    rescue SystemCallError => error
      raise InvalidInput, "cannot read scanned checkout: #{error.class}: #{error.message}"
    end

    def validate!(document)
      raise InvalidInput, "inventory must be an object" unless document.is_a?(Hash)
      raise InvalidInput, "unsupported inventory schema_version" unless document["schema_version"] == SCHEMA_VERSION
      raise InvalidInput, "inventory kind is invalid" unless document["kind"] == KIND
      raise InvalidInput, "inventory mode must be static_read_only" unless document["mode"] == "static_read_only"
      raise InvalidInput, "external LLM use is forbidden" unless document.dig("governance", "normative_specification", "llm_used") == false
      raise InvalidInput, "LLM summary cannot be normative" unless document.dig("governance", "normative_specification", "llm_summary_is_normative") == false

      rules = document.fetch("rules")
      rule_ids = rules.map { |rule| rule.fetch("id") }
      raise InvalidInput, "rule ids must be unique" unless rule_ids.uniq == rule_ids
      raise InvalidInput, "at least one rule is required" if rule_ids.empty?

      sites = document.fetch("sites")
      site_ids = sites.map { |site| site.fetch("site_id") }
      raise InvalidInput, "site ids must be unique" unless site_ids.uniq == site_ids
      sites.each do |site|
        raise InvalidInput, "site #{site['site_id']} references unknown rule #{site['rule_id']}" unless rule_ids.include?(site.fetch("rule_id"))
        raise InvalidInput, "site #{site['site_id']} status is unknown" unless SITE_STATUSES.include?(site.fetch("status"))
        source = site.fetch("source")
        path = source.fetch("path")
        raise InvalidInput, "site source path must be repository relative: #{path.inspect}" if absolute_or_parent_path?(path)
        %w[line column end_line end_column].each do |key|
          value = source.fetch(key)
          raise InvalidInput, "site source #{key} must be a nonnegative integer" unless value.is_a?(Integer) && value >= (key == "line" || key == "end_line" ? 1 : 0)
        end
        raise InvalidInput, "site source end_line precedes line" if source.fetch("end_line") < source.fetch("line")
        raise InvalidInput, "site source digest is malformed" unless source.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
        raise InvalidInput, "site category is unknown" unless CATEGORIES.include?(site.fetch("category"))
      end

      sites_by_rule = sites.group_by { |site| site.fetch("rule_id") }
      sites_by_category = sites.group_by { |site| site.fetch("category") }
      rules.each do |rule|
        expected = sites_by_rule.fetch(rule.fetch("id"), []).length
        raise InvalidInput, "rule #{rule['id']} site_count mismatch" unless rule.fetch("site_count") == expected
      end

      verify_scan_denominators!(document, sites, sites_by_category)

      governance = document.fetch("governance")
      raise InvalidInput, "unconfirmed and misidentification lists are required" unless document.fetch("analysis").is_a?(Hash)
      raise InvalidInput, "spec registry status is missing" unless governance.dig("spec_registry", "status")
      document
    end

    def verify_scan_denominators!(document, sites, sites_by_category)
      scan = document.fetch("scan")
      categories = scan.fetch("categories")
      raise InvalidInput, "scan categories are incomplete" unless (CATEGORIES - categories.keys).empty?
      files = categories.values.flat_map { |entry| entry.fetch("files") }
      status_counts = FILE_STATUSES.to_h { |status| [status, files.count { |file| file.fetch("status") == status }] }
      files_denominator = scan.dig("denominators", "files")
      raise InvalidInput, "file denominator total mismatch" unless files_denominator.fetch("total") == files.length
      status_counts.each do |status, count|
        raise InvalidInput, "file denominator #{status} mismatch" unless files_denominator.fetch(status) == count
      end
      raise InvalidInput, "file denominator is not balanced" unless status_counts.values.sum == files.length && files_denominator.fetch("balanced") == true

      site_denominator = scan.dig("denominators", "sites")
      raise InvalidInput, "site denominator total mismatch" unless site_denominator.fetch("total") == sites.length
      CATEGORIES.each do |category|
        expected = sites_by_category.fetch(category, []).length
        raise InvalidInput, "site denominator category #{category} mismatch" unless site_denominator.fetch("by_category").fetch(category) == expected
      end
      document.fetch("rules").each do |rule|
        expected = sites.count { |site| site.fetch("rule_id") == rule.fetch("id") }
        raise InvalidInput, "site denominator rule #{rule['id']} mismatch" unless site_denominator.fetch("by_rule").fetch(rule.fetch("id")) == expected
      end
      sum = site_denominator.fetch("by_category").values.sum
      raise InvalidInput, "site denominator is not balanced" unless sum == sites.length && site_denominator.fetch("balanced") == true
    end

    def absolute_or_parent_path?(path)
      path.start_with?("/", "\\") || path.match?(/\A[A-Za-z]:[\\\/]/) || path.split(/[\\\/]/).include?("..")
    end

    class Scanner
      attr_reader :root

      def initialize(root:, catalog:, catalog_sha256:, repository: nil)
        @root = root
        @catalog = catalog
        @catalog_sha256 = catalog_sha256
        @repository_label = repository.to_s.strip.empty? ? File.basename(root) : repository.to_s.strip
        @rules = catalog.fetch("rules")
        @rule_by_id = @rules.to_h { |rule| [rule.fetch("id"), rule] }
        @known_fields = @rules.flat_map { |rule| Array(rule["state_fields"]) }.uniq
        @files = []
        @sites = []
        @site_context = {}
        @site_references = {}
        @site_predicates = {}
        @dynamic_calls = []
        @misidentifications = []
        @route_records = []
        @defs = []
        @defs_by_name = Hash.new { |hash, key| hash[key] = [] }
        @method_contexts = {}
        @method_context_by_key = {}
        @sql_effects = []
        @sequence = 0
        @evidence_document = nil
        @evidence_by_source = {}
        @effect_target_document = nil
        @predicate_reports = { "duplicates" => [], "contradictions" => [], "unconfirmed" => [] }
      end

      def scan
        started = Time.now
        discover_and_scan_files
        postprocess_routes
        extract_evidence
        attach_evidence_links
        extract_effect_target
        resolve_dependencies
        mark_trivial_heuristic_sites
        analyze_predicates
        build_document(started)
      end

      private

      def discover_and_scan_files
        patterns = {
          "route" => %w[config/routes.rb config/routes/**/*.rb],
          "controller" => %w[app/controllers/**/*.rb],
          "model" => %w[app/models/**/*.rb],
          "policy" => %w[app/policies/**/*.rb app/verified/**/*.rb],
          "service" => %w[app/services/**/*.rb],
          "callback" => %w[app/callbacks/**/*.rb],
          "sql" => %w[db/structure.sql db/schema.sql db/schema.rb db/migrate/**/*.rb db/**/*.sql config/application.rb],
          "test" => %w[spec/**/*.rb test/**/*.rb]
        }
        seen = {}
        patterns.each do |category, globs|
          globs.flat_map { |pattern| Dir.glob(File.join(root, pattern), File::FNM_PATHNAME) }
               .select { |path| File.file?(path) }
               .sort
               .each do |path|
            relative = relative_path(path)
            next if seen[relative]
            seen[relative] = true
            scan_file(path, relative, category)
          end
        end
      end

      def relative_path(path)
        expanded = File.expand_path(path)
        prefix = root.end_with?(File::SEPARATOR) ? root : "#{root}#{File::SEPARATOR}"
        if expanded.start_with?(prefix)
          expanded.delete_prefix(prefix).tr("\\", "/")
        else
          File.basename(expanded)
        end
      end

      def scan_file(path, relative, category)
        source = File.read(path, encoding: "utf-8")
        lines = source.lines
        file = {
          "path" => relative,
          "category" => category,
          "sha256" => Digest::SHA256.hexdigest(source.gsub("\r\n", "\n")),
          "bytes" => File.binread(path).bytesize,
          "line_count" => lines.length,
          "status" => "analyzed",
          "parser" => category == "sql" && !relative.end_with?(".rb") ? "sql_text" : "prism",
          "source" => source,
          "lines" => lines
        }
        @files << file
        if ruby_source?(file)
          parsed = Prism.parse(source, filepath: relative)
          unless parsed.success?
            file["status"] = "unparsed"
            file["reason"] = "prism_parse_error: #{parsed.errors.map(&:message).join('; ')[0, 300]}"
            file.delete("source")
            file.delete("lines")
            return
          end
          file["comments"] = parsed.comments
          if category == "test"
            scan_test_ast(parsed.value, file)
          elsif category == "sql" && relative.end_with?(".rb")
            scan_schema_ast(parsed.value, file)
          else
            scan_ruby_ast(parsed.value, file)
            scan_comment_and_string_misidentifications(parsed, file)
          end
        else
          scan_sql_text(file)
        end
        file.delete("comments")
        file.delete("source")
        file.delete("lines")
      rescue SystemCallError => error
        @files << {
          "path" => relative, "category" => category, "sha256" => Digest::SHA256.hexdigest(""),
          "bytes" => 0, "line_count" => 0, "status" => "unparsed", "parser" => "file_read",
          "reason" => "file_read_error: #{error.class}: #{error.message}"
        }
      end

      def ruby_source?(file)
        file["path"].end_with?(".rb")
      end

      def scan_ruby_ast(program, file)
        root_node = program.respond_to?(:statements) ? program.statements : program
        walk_node(root_node, file, { classes: [] }, nil)
      end

      def walk_node(node, file, context, method_context)
        return unless node

        case node
        when Prism::ClassNode
          name = node.constant_path.slice
          walk_node(node.body, file, context.merge(classes: context[:classes] + [name]), method_context)
        when Prism::ModuleNode
          name = node.constant_path.slice
          walk_node(node.body, file, context.merge(classes: context[:classes] + [name]), method_context)
        when Prism::DefNode
          def_context = register_def(node, file, context)
          walk_node(node.body, file, context, def_context) if node.body
          walk_node(node.parameters, file, context, def_context) if node.parameters
        when Prism::CallNode
          handle_call(node, file, context, method_context)
          node.compact_child_nodes.each { |child| walk_node(child, file, context, method_context) }
        else
          node.compact_child_nodes.each { |child| walk_node(child, file, context, method_context) }
        end
      end

      def register_def(node, file, context)
        method_name = node.name.to_s
        class_name = context[:classes].last.to_s
        symbol = if node.receiver&.slice == "self"
          "#{class_name}.#{method_name}"
        elsif class_name.empty?
          method_name
        else
          "#{class_name}##{method_name}"
        end
        start_line = node.location.start_line
        end_line = node.location.end_line
        context_key = "#{file['path']}:#{start_line}:#{symbol}"
        method_context = {
          key: context_key,
          path: file["path"],
          class_name: class_name,
          method_name: method_name,
          symbol: symbol,
          start_line: start_line,
          end_line: end_line,
          state_reads: [],
          state_writes: [],
          effects: [],
          rule_ids: [],
          body_simple: trivial_body?(node)
        }
        @method_contexts[context_key] = method_context
        @method_context_by_key[context_key] = method_context
        @defs << method_context
        @defs_by_name[method_name] << method_context

        matches = match_rules_for_call(method_name, file, context, method_name: method_name)
        matches.each do |match|
          rule = match[:rule]
          site = emit_site(
            rule: rule,
            category: file["category"],
            construct: "method_definition",
            source: location_slice(file, node.respond_to?(:name_loc) ? node.name_loc : node.location),
            file: file,
            method_context: method_context,
            symbol: method_name,
            confidence: method_context[:body_simple] ? "low" : "high",
            basis: match[:basis] + ["prism_def_node"],
            warnings: method_context[:body_simple] ? ["definition body is a trivial literal; name-heuristic identification requires review"] : [],
            body_span: { "start_line" => start_line, "end_line" => end_line }
          )
          method_context[:rule_ids] |= [rule["id"]]
          @site_context[site["site_id"]] = context_key
        end
        method_context
      end

      def trivial_body?(node)
        body = node.body
        return true unless body
        statements = body.respond_to?(:body) ? body.body : []
        return true if statements.empty?
        return false unless statements.length == 1

        statement = statements.first
        statement.is_a?(Prism::IntegerNode) || statement.is_a?(Prism::StringNode) ||
          statement.is_a?(Prism::TrueNode) || statement.is_a?(Prism::FalseNode) || statement.is_a?(Prism::NilNode)
      end

      def handle_call(node, file, context, method_context)
        name = node.name.to_s
        if CALLBACK_MACROS.include?(name)
          handle_callback(node, file, context, method_context)
          return
        end
        if file["category"] == "route" && ROUTE_METHODS.include?(name)
          handle_route(node, file)
          return
        end
        if DYNAMIC_METHODS.include?(name)
          record_dynamic_call(node, file, context, method_context)
          return
        end
        if COMPARISON_OPERATORS.include?(name)
          handle_comparison(node, file, context, method_context)
          return
        end
        if ARITHMETIC_OPERATORS.include?(name)
          handle_arithmetic(node, file, context, method_context)
          return
        end

        node_effect = analyze_call_effects(node, file, method_context)
        matches = %w[head render raise redirect_to].include?(name) ? [] : match_rules_for_call(name, file, context, node: node)
        matches.each do |match|
          rule = match[:rule]
          site = emit_site(
            rule: rule,
            category: file["category"],
            construct: "method_call",
            source: location_slice(file, node.location),
            file: file,
            method_context: method_context,
            symbol: name,
            confidence: match[:confidence],
            basis: match[:basis] + ["prism_call_node"],
            warnings: match[:warnings],
            call_reference: call_reference(node, name),
            local_reads: node_effect[:reads],
            local_writes: node_effect[:writes],
            local_effects: node_effect[:effects]
          )
          method_context[:rule_ids] |= [rule["id"]] if method_context
          @site_context[site["site_id"]] = method_context ? method_context[:key] : nil
          @site_references[site["site_id"]] ||= []
          @site_references[site["site_id"]] << call_reference(node, name)
        end
      end

      def handle_callback(node, file, context, method_context)
        macro = node.name.to_s
        args = call_arguments(node)
        target = args.first ? args.first.slice : ""
        tokens = [macro, target].compact.join(" ").downcase
        matches = @rules.filter_map do |rule|
          patterns = Array(rule["callback_patterns"]) + (rule["kind"] == "authorization" ? [/(?:authenticate|authorize|require_authenticated)/i] : [])
          explicit = patterns.any? { |pattern| regexp(pattern).match?(macro) || regexp(pattern).match?(target) }
          keyword = Array(rule["keywords"]).any? { |term| tokens.include?(term.downcase) }
          next unless explicit || keyword

          { rule: rule, confidence: explicit ? "high" : "low",
            basis: explicit ? ["callback_pattern"] : ["keyword_heuristic"],
            warnings: explicit ? [] : ["callback matched only by keyword heuristic"] }
        end
        matches.each do |match|
          rule = match[:rule]
          site = emit_site(
            rule: rule, category: "callback", construct: "callback_macro",
            source: location_slice(file, node.location), file: file, method_context: method_context,
            symbol: macro, confidence: match[:confidence], basis: match[:basis] + ["prism_callback_macro"],
            warnings: match[:warnings], call_reference: { "name" => target.sub(/\A:/, ""), "kind" => "callback" }
          )
          method_context[:rule_ids] |= [rule["id"]] if method_context
          @site_context[site["site_id"]] = method_context ? method_context[:key] : nil
          @site_references[site["site_id"]] ||= []
          @site_references[site["site_id"]] << { "name" => target.sub(/\A:/, ""), "kind" => "callback" }
        end
        if macro == "before_action" && target.include?("authenticate")
          analyze_callback_effect(node, file, method_context)
        end
      end

      def handle_route(node, file)
        args = call_arguments(node)
        path_arg = args.first&.slice
        target_arg = args.find { |arg| arg.is_a?(Prism::KeywordHashNode) || arg.is_a?(Prism::HashNode) }
        target = nil
        if target_arg
          assocs = target_arg.respond_to?(:elements) ? target_arg.elements : []
          assocs.each do |assoc|
            next unless assoc.respond_to?(:key) && assoc.key.respond_to?(:slice)
            key_text = assoc.key.slice.to_s.sub(/\A:/, "").sub(/:\z/, "")
            next unless key_text == "to"

            target = assoc.value.slice.to_s.gsub(/\A["']|["']\z/, "")
          end
        end
        @route_records << {
          file: file,
          http_method: node.name.to_s,
          path: path_arg.to_s.gsub(/\A["']|["']\z/, ""),
          target: target,
          source: location_slice(file, node.location)
        }
      end

      def handle_comparison(node, file, context, method_context)
        node_effect = analyze_call_effects(node, file, method_context)
        expression = call_expression(node)
        matches = match_rules_for_predicate(expression, node, file, context)
        matches.each do |match|
          rule = match[:rule]
          site = emit_site(
            rule: rule, category: file["category"], construct: "guard_predicate",
            source: location_slice(file, node.location), file: file, method_context: method_context,
            symbol: node.name.to_s, confidence: match[:confidence], basis: match[:basis] + ["prism_operator_call"],
            warnings: match[:warnings], call_reference: call_reference(node, node.name.to_s),
            local_reads: node_effect[:reads], local_writes: node_effect[:writes], local_effects: node_effect[:effects]
          )
          method_context[:rule_ids] |= [rule["id"]] if method_context
          @site_context[site["site_id"]] = method_context ? method_context[:key] : nil
          predicate = build_predicate(rule, site, expression)
          @site_predicates[site["site_id"]] = predicate
        end
      end

      def handle_arithmetic(node, file, context, method_context)
        node_effect = analyze_call_effects(node, file, method_context)
        slice = call_expression(node)
        calc_rules = @rules.select { |rule| rule["kind"] == "calculation" }
        calc_rules.each do |rule|
          tokens = predicate_tokens(slice, method_context, context)
          score = rule_score(rule, tokens, slice)
          next unless score.positive? || rule_explicit_match?(rule, tokens.join(" "))

          site = emit_site(
            rule: rule, category: file["category"], construct: "arithmetic",
            source: location_slice(file, node.location), file: file, method_context: method_context,
            symbol: node.name.to_s, confidence: score >= 2 ? "high" : "medium",
            basis: score >= 2 ? ["rule_state_or_keyword_match"] : ["calculation_operator_heuristic"],
            warnings: score >= 2 ? [] : ["arithmetic matched by calculation-rule heuristic; confirm rule ownership"],
            call_reference: call_reference(node, node.name.to_s),
            local_reads: node_effect[:reads], local_writes: node_effect[:writes], local_effects: node_effect[:effects]
          )
          method_context[:rule_ids] |= [rule["id"]] if method_context
          @site_context[site["site_id"]] = method_context ? method_context[:key] : nil
        end
      end

      def record_dynamic_call(node, file, context, method_context)
        source = location_slice(file, node.location)
        entry = {
          "id" => next_id("dynamic"),
          "construct" => "dynamic_call",
          "call" => node.name.to_s,
          "receiver" => node.receiver&.slice,
          "arguments" => call_arguments(node).map(&:slice),
          "source" => source,
          "enclosing" => enclosing_info(context, method_context),
          "status" => "dynamic_unresolved",
          "reason" => "dynamic dispatch target cannot be resolved statically; rule coverage at this site is unconfirmed",
          "misidentification_risk" => true
        }
        @dynamic_calls << entry
        analyze_call_effects(node, file, method_context)
      end

      def scan_comment_and_string_misidentifications(parsed, file)
        return if %w[route test sql].include?(file["category"])

        source = file["source"]
        lines = file["lines"]
        parsed.comments.each do |comment|
          register_keyword_misidentification(comment.location, lines[comment.location.start_line - 1].to_s, file, "comment")
        end
        walk_strings(parsed.value) do |node|
          register_keyword_misidentification(node.location, source[node.location.start_offset...node.location.end_offset].to_s, file, "string_literal")
        end
      end

      def walk_strings(node, &block)
        return unless node

        block.call(node) if node.is_a?(Prism::StringNode)
        node.compact_child_nodes.each { |child| walk_strings(child, &block) }
      end

      def register_keyword_misidentification(location, text, file, origin)
        down = text.to_s.downcase
        @rules.each do |rule|
          terms = Array(rule["keywords"]) + Array(rule["call_patterns"]).map { |pattern| pattern.gsub(/\\[Az]/, "").gsub(/[\^$()?]/, "").delete("[").delete("]") }
          hit = terms.find { |term| term.is_a?(String) && term.length >= 4 && down.include?(term.downcase) }
          next unless hit

          @misidentifications << {
            "id" => next_id("misid"),
            "kind" => "keyword_in_#{origin}",
            "rule_id" => rule["id"],
            "source" => location_slice(file, location),
            "status" => "excluded_non_executable",
            "reason" => "rule keyword #{hit.inspect} appears in a #{origin.gsub('_', ' ')}; it is not an executable rule construct",
            "misidentification_risk" => true
          }
          break
        end
      end

      def scan_test_ast(program, file)
        root_node = program.respond_to?(:statements) ? program.statements : program
        walk_test_nodes(root_node, file, nil)
      end

      def walk_test_nodes(node, file, current_example)
        return unless node

        if node.is_a?(Prism::DefNode)
          method_name = node.name.to_s
          if method_name.start_with?("test_")
            label = method_name.tr("_", " ")
            example = { label: label, start_line: node.location.start_line, end_line: node.location.end_line, file: file, rules: [] }
            emit_test_example_site(example, node, file, label)
            walk_test_nodes(node.body, file, example) if node.body
            return
          end
        end

        if node.is_a?(Prism::CallNode)
          name = node.name.to_s
          if %w[describe context].include?(name)
            node.compact_child_nodes.each { |child| walk_test_nodes(child, file, current_example) }
            return
          end
          if %w[it test].include?(name) && node.block
            label = call_arguments(node).first&.slice.to_s.gsub(/\A["']|["']\z/, "")
            example = { label: label, start_line: node.location.start_line, end_line: node.block.location.end_line, file: file, rules: [] }
            emit_test_example_site(example, node, file, label)
            walk_test_nodes(node.block, file, example)
            return
          end
          if assertion_call?(name)
            slice = call_expression(node)
            label = current_example ? current_example[:label] : ""
            matches = match_test_rules("#{label} #{slice} #{file['path']}", file, "#{label} #{slice}")
            matches.each do |rule|
              emit_site(
                rule: rule, category: "test", construct: "test_expectation",
                source: location_slice(file, node.location), file: file, method_context: nil,
                symbol: name, confidence: "high", basis: ["test_assertion_call", "keyword_match"],
                warnings: ["test expectation is an observation, not a normative specification"],
                test_role: "observation", test_example: current_example&.dig(:label)
              )
              current_example[:rules] |= [rule["id"]] if current_example
            end
          end
        end
        node.compact_child_nodes.each { |child| walk_test_nodes(child, file, current_example) }
      end

      def emit_test_example_site(example, node, file, label)
        matches = match_test_rules("#{example[:label]} #{label} #{file['path']}", file, label)
        matches.each do |rule|
          site = emit_site(
            rule: rule, category: "test", construct: "test_example",
            source: location_slice(file, node.location), file: file, method_context: nil,
            symbol: node.is_a?(Prism::DefNode) ? node.name.to_s : node.name.to_s,
            confidence: "high", basis: ["test_dsl_declaration", "keyword_match"],
            warnings: ["test example association is a static keyword link, not a semantic mapping"],
            test_role: "observation"
          )
          @site_context[site["site_id"]] = nil
          example[:rules] |= [rule["id"]]
        end
      end

      def assertion_call?(name)
        name.start_with?("assert", "refute") || name == "expect" || name == "raise"
      end

      def scan_schema_ast(program, file)
        root_node = program.respond_to?(:statements) ? program.statements : program
        walk_schema_nodes(root_node, file)
      end

      def walk_schema_nodes(node, file)
        return unless node

        if node.is_a?(Prism::CallNode)
          name = node.name.to_s
          if %w[create_table add_index remove_index add_column change_column].include?(name) ||
             node.receiver&.slice.to_s.match?(/\A[tT]\z/) && %w[string integer boolean references timestamps].include?(name)
            slice = node.slice
            matched_rules = rules_for_sql_text(slice, name)
            matched_rules.each do |rule|
              fields = fields_in_text(slice)
              site = emit_site(
                rule: rule, category: "sql", construct: "schema_declaration",
                source: location_slice(file, node.location), file: file, method_context: nil,
                symbol: name, confidence: "high", basis: ["active_record_schema_dsl", "state_field_match"],
                warnings: [], local_fields: fields
              )
              @sql_effects << { "kind" => "schema_constraint", "name" => name, "source" => site["source"] }
            end
            return
          end
        end
        node.compact_child_nodes.each { |child| walk_schema_nodes(child, file) }
      end

      def scan_sql_text(file)
        source = file["source"]
        statements = split_sql_statements(source)
        statements.each do |statement|
          text = statement.fetch(:text)
          construct = if text.match?(/\b(CHECK|UNIQUE|FOREIGN\s+KEY|PRIMARY\s+KEY)\b/i)
            "schema_constraint"
          elsif text.match?(/\bCREATE\s+TABLE\b/i)
            "schema_table"
          elsif text.match?(/\A\s*(SELECT|INSERT|UPDATE|DELETE)\b/i)
            "sql_statement"
          else
            "sql_declaration"
          end
          matched_rules = rules_for_sql_text(text, construct)
          matched_rules.each do |rule|
            fields = fields_in_text(text)
            source_hash = {
              "path" => file["path"], "line" => statement.fetch(:line), "column" => statement.fetch(:column),
              "end_line" => statement.fetch(:end_line), "end_column" => statement.fetch(:end_column),
              "sha256" => file["sha256"],
              "snippet" => text.strip.gsub(/\s+/, " ")[0, 200]
            }
            site = emit_site(
              rule: rule, category: "sql", construct: construct, source: source_hash,
              file: file, method_context: nil, symbol: construct, confidence: "high",
              basis: ["sql_text_parse", "state_field_match"], warnings: [], local_fields: fields
            )
            @sql_effects << { "kind" => construct, "name" => construct, "source" => site["source"] }
          end
        end
      end

      def split_sql_statements(source)
        statements = []
        buffer = +""
        start_line = nil
        start_column = nil
        source.lines.each_with_index do |line, index|
          stripped = line.strip
          if stripped.empty? || stripped.start_with?("--")
            next if buffer.empty?

            buffer << line
            next
          end
          start_line ||= index + 1
          start_column ||= line.index(/[^ \t]/) || 0
          buffer << line
          next unless line.include?(";")

          statements << {
            text: buffer.dup, line: start_line, column: start_column,
            end_line: index + 1, end_column: line.rstrip.length
          }
          buffer = +""
          start_line = nil
          start_column = nil
        end
        unless buffer.strip.empty?
          statements << {
            text: buffer.dup, line: start_line, column: start_column || 0,
            end_line: source.lines.length, end_column: source.lines.last.to_s.rstrip.length
          }
        end
        statements
      end

      def rules_for_sql_text(text, construct)
        down = text.downcase
        fields = fields_in_text(text)
        @rules.select do |rule|
          rule_fields = Array(rule["state_fields"]).map(&:downcase)
          keyword_hit = Array(rule["keywords"]).any? { |term| down.include?(term.downcase) }
          field_hit = (fields.map(&:downcase) & rule_fields).any?
          name_hit = rule["title"].to_s.downcase.split.any? { |word| word.length >= 5 && down.include?(word) }
          field_hit || keyword_hit || name_hit
        end
      end

      def fields_in_text(text)
        found = []
        @known_fields.each do |field|
          found << field if text.match?(/(?<![A-Za-z0-9_])#{Regexp.escape(field)}(?![A-Za-z0-9_])/)
        end
        text.scan(/\b([a-z_][a-z0-9_]*)\b/).flatten.each do |token|
          next unless @known_fields.include?(token) || FIELD_NAME_PATTERN.match?(token)
          next if %w[def end if unless else elsif return true false nil class module do next self].include?(token)

          found << token
        end
        found.uniq.sort
      end

      def analyze_call_effects(node, file, method_context)
        name = node.name.to_s
        source = location_slice(file, node.location)
        receiver = node.receiver&.slice.to_s
        args = call_arguments(node)
        fields = fields_in_text(call_expression(node))
        writes = []
        reads = []
        effects = []

        if WRITE_METHODS.include?(name)
          writes.concat(fields)
          effect_kind = case name
          when /\Acreate/, /\Ainsert/, /\Aupsert/ then "db_write"
          when /\Aupdate/, /\Asave/ then "db_write"
          when /\Adestroy/, /\Adelete/ then "db_delete"
          when "audit!" then "audit_write"
          when "mark_approved!", "consume_leave_days!" then "state_write"
          else "state_write"
          end
          effects << { "kind" => effect_kind, "name" => name, "source" => source }
        elsif READ_METHODS.include?(name)
          reads.concat(fields)
          effects << { "kind" => name == "lock!" ? "row_lock" : "db_read", "name" => name, "source" => source }
        elsif name == "transaction"
          effects << { "kind" => "transaction", "name" => name, "source" => source }
        elsif %w[head render].include?(name)
          status = args.map(&:slice).join(" ").downcase
          kind = if status.include?("forbidden") || status.include?("unauthorized") || status.include?("403") || status.include?("401")
            "authorization_response"
          else
            "response"
          end
          effects << { "kind" => kind, "name" => name, "source" => source }
        elsif name.match?(/\Aperform_|deliver_|enqueue/)
          effects << { "kind" => "external_effect", "name" => name, "source" => source }
        end

        # Attribute reads are represented as zero-argument calls in Ruby.
        if !WRITE_METHODS.include?(name) && fields.any? && name.match?(FIELD_NAME_PATTERN) && !COMPARISON_OPERATORS.include?(name) && !ARITHMETIC_OPERATORS.include?(name)
          reads.concat(fields)
        end
        if name.match?(/authorize|authorized\?|permitted\?|allowed\?/i) || receiver.match?(/Authorization/i)
          effects << { "kind" => "authorization_check", "name" => name, "source" => source }
        end
        if name.match?(/calculate|compute|remaining|carryover|fee|tax|gross|net/i) || receiver.match?(/PaidLeave|Payroll|Fee/i)
          effects << { "kind" => "calculation", "name" => name, "source" => source }
        end
        effects = effects.uniq
        key = method_context ? method_context[:key] : nil
        unless key
          return { reads: fields.uniq, writes: writes.uniq, effects: effects }
        end

        ctx = @method_contexts[key]
        fields.each do |field|
          if WRITE_METHODS.include?(name)
            ctx[:state_writes] << { "field" => field, "source" => source } unless ctx[:state_writes].any? { |row| row["field"] == field && row["source"] == source }
          elsif READ_METHODS.include?(name) || name.match?(FIELD_NAME_PATTERN)
            ctx[:state_reads] << { "field" => field, "source" => source } unless ctx[:state_reads].any? { |row| row["field"] == field && row["source"] == source }
          end
        end
        effects.each do |effect|
          ctx[:effects] << effect unless ctx[:effects].any? { |row| row["kind"] == effect["kind"] && row["name"] == effect["name"] && row["source"] == source }
        end
        { reads: (READ_METHODS.include?(name) || name.match?(FIELD_NAME_PATTERN)) ? fields.uniq : [], writes: WRITE_METHODS.include?(name) ? fields.uniq : [], effects: effects }
      end

      def analyze_callback_effect(node, file, method_context)
        source = location_slice(file, node.location)
        return unless method_context

        ctx = @method_contexts[method_context[:key]]
        return unless ctx

        ctx[:effects] << { "kind" => "authentication_callback", "name" => node.name.to_s, "source" => source }
      end

      def match_rules_for_call(name, file, context, node: nil, method_name: nil)
        text = node ? call_expression(node) : name
        tokens = [name, method_name, text, context[:classes].last, file["path"]].compact.join(" ").downcase
        matches = []
        @rules.each do |rule|
          explicit = false
          basis = []
          patterns = Array(rule["call_patterns"])
          patterns.each do |pattern|
            if regexp(pattern).match?(name) || regexp(pattern).match?(method_name.to_s) || regexp(pattern).match?(text)
              explicit = true
              basis << "rule_call_pattern"
              break
            end
          end
          Array(rule["constant_patterns"]).each do |pattern|
            if text.match?(regexp(pattern)) || context[:classes].last.to_s.match?(regexp(pattern))
              explicit = true
              basis << "rule_constant_pattern"
              break
            end
          end
          DEFAULT_PATTERNS.fetch(rule["kind"], []).each do |pattern|
            if pattern.match?(name.to_s) || pattern.match?(method_name.to_s) || (rule["kind"] != "authorization" && pattern.match?(text))
              explicit = true
              basis << "built_in_#{rule['kind']}_pattern"
              break
            end
          end
          keyword_hit = Array(rule["keywords"]).any? { |term| tokens.include?(term.downcase) }
          next unless explicit || keyword_hit

          confidence = explicit ? "high" : "medium"
          warnings = []
          if !explicit && keyword_hit
            warnings << "matched only through rule keyword in call text/context; verify rule ownership"
          end
          if node && node.receiver.nil? && @defs_by_name[node.name.to_s].any? { |ctx| ctx[:body_simple] }
            confidence = "low"
            warnings << "definition body is a trivial literal; heuristic name match may be a misidentification"
          end
          matches << { rule: rule, confidence: confidence, basis: basis.empty? ? ["keyword_heuristic"] : basis, warnings: warnings }
        end
        matches
      end

      def method_keyword_match?(rule, method_name)
        return false if method_name.empty?

        Array(rule["call_patterns"]).any? { |pattern| regexp(pattern).match?(method_name) } ||
          DEFAULT_PATTERNS.fetch(rule["kind"], []).any? { |pattern| pattern.match?(method_name) } ||
          Array(rule["keywords"]).any? { |term| method_name.downcase.include?(term.downcase) }
      end

      def match_rules_for_predicate(expression, node, file, context)
        tokens = predicate_tokens(expression, nil, context)
        matches = []
        @rules.each do |rule|
          explicit = rule_explicit_match?(rule, expression) || explicit_in_context?(rule, file, context)
          score = rule_score(rule, tokens, expression)
          next unless explicit || score.positive?

          confidence = explicit || score >= 2 ? "high" : "medium"
          warnings = confidence == "high" ? [] : ["predicate associated with rule by state-field heuristic; review scope"]
          matches << { rule: rule, confidence: confidence, basis: explicit ? ["rule_expression_pattern"] : ["state_field_match"], warnings: warnings }
        end
        matches
      end

      def match_test_rules(text, file, label)
        down = "#{text} #{label}".downcase
        @rules.select do |rule|
          terms = Array(rule["keywords"])
          file_hit = rule["title"].to_s.downcase.split.any? { |word| word.length >= 7 && file["path"].downcase.include?(word) }
          file_hit || terms.any? { |term| down.include?(term.downcase) }
        end
      end

      def predicate_tokens(expression, method_context, context)
        [
          expression,
          method_context&.dig(:method_name),
          method_context&.dig(:class_name),
          context[:classes].last
        ].compact.join(" ").downcase.split(/[^a-z0-9_?]+/).reject(&:empty?)
      end

      def rule_explicit_match?(rule, text)
        down = text.to_s.downcase
        Array(rule["call_patterns"]).any? { |pattern| regexp(pattern).match?(text) } ||
          Array(rule["constant_patterns"]).any? { |pattern| regexp(pattern).match?(text) } ||
          DEFAULT_PATTERNS.fetch(rule["kind"], []).any? { |pattern| pattern.match?(text) } ||
          Array(rule["keywords"]).any? { |term| down.include?(term.downcase) }
      end

      def explicit_in_context?(rule, file, context)
        text = "#{context[:classes].last} #{file['path']}"
        Array(rule["constant_patterns"]).any? { |pattern| regexp(pattern).match?(text) } ||
          Array(rule["keywords"]).any? { |term| text.downcase.include?(term.downcase) }
      end

      def rule_score(rule, tokens, expression)
        return 0 if tokens.empty?

        score = 0
        Array(rule["state_fields"]).each do |field|
          down = field.downcase
          token_hit = tokens.include?(down) || tokens.any? { |token| token.end_with?("_#{down}") }
          expression_hit = expression.to_s.downcase.match?(/(?<![a-z0-9_])#{Regexp.escape(down)}(?![a-z0-9_])/) ||
                           expression.to_s.downcase.include?(down)
          score += 2 if token_hit || expression_hit
        end
        Array(rule["keywords"]).each do |keyword|
          down = keyword.downcase
          score += 1 if tokens.include?(down) || expression.to_s.downcase.include?(down)
        end
        score
      end

      def build_predicate(rule, site, expression)
        normalized, error = normalize_expression(expression)
        predicate = {
          "rule_id" => rule["id"],
          "site_id" => site["site_id"],
          "raw_expression" => expression,
          "normalized_expression" => normalized,
          "parse_error" => error,
          "source" => site["source"],
          "variables" => normalized ? (RailsFormal::SpecExpression.variables(normalized) rescue []) : []
        }
        predicate
      end

      def normalize_expression(source)
        text = source.to_s.strip
        return [nil, "empty expression"] if text.empty?

        # Normalize Ruby dotted attribute chains to identifiers for the bounded
        # SpecExpression grammar. Anything containing dynamic calls, symbols,
        # indexing, or method-call parentheses fails closed as incomparable.
        normalized = text.dup
        loop do
          updated = normalized.gsub(/\b([a-z_][A-Za-z0-9_]*)\.([a-z_][A-Za-z0-9_]*)/i, '\1_\2')
          break if updated == normalized

          normalized = updated
        end
        if normalized.match?(/[?!:]|\[|\]|@|\b(?:new|nil|self)\b/) || normalized.match?(/[A-Za-z0-9_]\s*\(/) ||
           normalized.match?(/\bdo\b|\{|\}/)
          return [nil, "expression contains constructs outside the total SpecExpression fragment"]
        end
        parsed = RailsFormal::SpecExpression.parse(normalized)
        return [nil, "empty expression"] if parsed.nil?

        [normalized, nil]
      rescue RailsFormal::SpecExpression::ParseError => error
        [nil, error.message]
      end

      def emit_site(rule:, category:, construct:, source:, file:, method_context:, symbol:, confidence:, basis:, warnings:, body_span: nil, call_reference: nil, local_fields: nil, local_reads: nil, local_writes: nil, local_effects: nil, test_role: nil, test_example: nil)
        site_id = next_id("site")
        status = if confidence == "low" || warnings.any? { |warning| warning.include?("misidentification") }
          "unconfirmed"
        else
          "confirmed_static"
        end
        site = {
          "site_id" => site_id,
          "rule_id" => rule["id"],
          "rule_kind" => rule["kind"],
          "category" => category,
          "construct" => construct,
          "source" => source,
          "file_category" => file["category"],
          "enclosing" => enclosing_info({ classes: enclosing_classes(method_context) }, method_context),
          "symbol" => symbol,
          "status" => status,
          "identification" => {
            "method" => "prism_static_heuristic",
            "confidence" => confidence,
            "basis" => basis.uniq,
            "warnings" => warnings,
            "misidentification_risk" => confidence == "low" || warnings.any? { |warning| warning.include?("misidentification") }
          },
          "state" => {
            "reads" => (Array(local_fields) + Array(local_reads)).compact.select { |field| field.to_s.match?(FIELD_NAME_PATTERN) || @known_fields.include?(field) }.uniq,
            "writes" => Array(local_writes).compact.uniq
          },
          "effects" => Array(local_effects).uniq
        }
        site["body_span"] = body_span if body_span
        site["test_role"] = test_role if test_role
        site["test_example"] = test_example if test_example
        site["semantic_status"] = "observation_not_normative" if category == "test"
        @sites << site
        @site_references[site_id] ||= []
        @site_references[site_id] << call_reference if call_reference
        site
      end

      def enclosing_classes(method_context)
        method_context && !method_context[:class_name].to_s.empty? ? [method_context[:class_name]] : []
      end

      def enclosing_info(context, method_context)
        {
          "class" => method_context&.dig(:class_name).to_s.empty? ? (context.dig(:classes)&.last.to_s.empty? ? nil : context.dig(:classes).last) : method_context[:class_name],
          "method" => method_context&.dig(:method_name),
          "symbol" => method_context&.dig(:symbol)
        }
      end

      def call_arguments(node)
        node.arguments ? node.arguments.arguments : []
      end

      def call_expression(node)
        receiver = node.receiver
        args = call_arguments(node)
        if COMPARISON_OPERATORS.include?(node.name.to_s) || ARITHMETIC_OPERATORS.include?(node.name.to_s)
          left = receiver ? receiver.slice : ""
          right = args.first ? args.first.slice : ""
          "#{left} #{node.name} #{right}".strip
        else
          receiver_part = receiver ? "#{receiver.slice}." : ""
          "#{receiver_part}#{node.name}(#{args.map(&:slice).join(', ')})"
        end
      end

      def call_reference(node, name)
        args = call_arguments(node)
        kind = if COMPARISON_OPERATORS.include?(name) || ARITHMETIC_OPERATORS.include?(name)
          "operator"
        elsif node.receiver && args.empty? && (name.match?(FIELD_NAME_PATTERN) || @known_fields.include?(name))
          "attribute"
        else
          "call"
        end
        {
          "name" => name,
          "kind" => kind,
          "receiver" => node.receiver&.slice,
          "arguments" => args.map(&:slice)
        }
      end

      def location_slice(file, location)
        source = file["source"]
        lines = file["lines"]
        start_line = location.start_line
        end_line = location.end_line
        snippet = if source && location.start_offset && location.end_offset
          source[location.start_offset...location.end_offset].to_s
        elsif lines && start_line
          lines[start_line - 1].to_s
        else
          ""
        end
        {
          "path" => file["path"],
          "line" => start_line,
          "column" => location.start_column,
          "end_line" => end_line,
          "end_column" => location.end_column,
          "sha256" => file["sha256"],
          "snippet" => snippet.gsub(/\s+/, " ").strip[0, 240]
        }
      end

      def regexp(pattern)
        pattern.is_a?(Regexp) ? pattern : Regexp.new(pattern.to_s, Regexp::IGNORECASE)
      end

      def next_id(prefix)
        @sequence += 1
        "#{prefix}-#{@sequence.to_s.rjust(5, '0')}"
      end

      def postprocess_routes
        controller_contexts = @method_contexts.values.select { |ctx| ctx[:path].include?("app/controllers/") }
        @route_records.each do |route|
          target = route[:target].to_s
          next unless target.include?("#")

          controller, action = target.split("#", 2)
          expected_class = controller.split("/").last.split("_").map(&:capitalize).join + "Controller"
          context = controller_contexts.find do |ctx|
            ctx[:method_name] == action && (ctx[:class_name].split("::").last == expected_class || ctx[:path].end_with?("/#{controller}_controller.rb"))
          end
          if context
            rule_ids = context[:rule_ids]
            rule_ids.each do |rule_id|
              rule = @rule_by_id.fetch(rule_id)
              site = emit_site(
                rule: rule, category: "route", construct: "route_declaration",
                source: route[:source], file: route[:file], method_context: context,
                symbol: "#{route[:http_method]} #{route[:path]}", confidence: "high",
                basis: ["route_dsl_declaration", "controller_action_static_link"],
                warnings: []
              )
              @site_context[site["site_id"]] = context[:key]
              @site_references[site["site_id"]] ||= []
              @site_references[site["site_id"]] << { "name" => action, "kind" => "route_action", "target" => target }
            end
          else
            matches = match_test_rules("#{route[:http_method]} #{route[:path]} #{target}", route[:file], target)
            matches.each do |rule|
              site = emit_site(
                rule: rule, category: "route", construct: "route_declaration",
                source: route[:source], file: route[:file], method_context: nil,
                symbol: "#{route[:http_method]} #{route[:path]}", confidence: "low",
                basis: ["route_keyword_heuristic"], warnings: ["route action could not be linked to a scanned controller method; heuristic only"]
              )
              @misidentifications << {
                "id" => next_id("misid"), "kind" => "route_action_unresolved", "rule_id" => rule["id"],
                "source" => site["source"], "status" => "unconfirmed",
                "reason" => "route target #{target.inspect} did not resolve to a scanned controller action method",
                "misidentification_risk" => true
              }
            end
          end
        end
      end

      def extract_evidence
        paths = @files.select { |file| file["status"] == "analyzed" && file["path"].match?(/\.(rb|sql)\z/) }.map { |file| file["path"] }
        document = RailsFormal::EvidenceExtractor.new(root: root).extract(paths)
        @evidence_document = document
        document.fetch("evidence").each do |item|
          path = item.dig("source", "path")
          (@evidence_by_source[path] ||= []) << item
        end
      rescue StandardError => error
        @evidence_document = {
          "schema_version" => 1, "extractor_version" => "unknown", "repository" => { "commit" => "unknown" },
          "sources" => [], "evidence" => [], "coverage" => [],
          "extraction_error" => "#{error.class}: #{error.message}"
        }
      end

      def attach_evidence_links
        @sites.each do |site|
          candidates = @evidence_by_source.fetch(site.dig("source", "path"), [])
          line = site.dig("source", "line")
          end_line = site["body_span"] ? site.dig("body_span", "end_line") : site.dig("source", "end_line")
          linked = candidates.select do |item|
            item_line = item.dig("source", "line").to_i
            item_line == line || (end_line && item_line >= line && item_line <= end_line)
          end
          next if linked.empty?

          site["evidence_ids"] = linked.map { |item| item.fetch("id") }.uniq.sort.first(8)
        end
      end

      def extract_effect_target
        path = File.join(root, "app/controllers/rails_leave_requests_controller.rb")
        unless File.file?(path)
          @effect_target_document = {
            "status" => "not_applicable",
            "reused_module" => "RailsFormal::EffectTargetExtractor (tools/extract_effect_target.rb)",
            "reason" => "bounded RailsLeaveRequestsController target is not present in this checkout"
          }
          return
        end
        document = RailsFormal::EffectTargetExtractor.new(path).extract
        @effect_target_document = {
          "status" => "extracted",
          "reused_module" => "RailsFormal::EffectTargetExtractor (tools/extract_effect_target.rb)",
          "source" => { "path" => "app/controllers/rails_leave_requests_controller.rb", "sha256" => document.fetch("source_sha256") },
          "class" => document.fetch("class"),
          "callbacks" => document.fetch("callbacks"),
          "operations" => document.fetch("operations"),
          "limitations" => document.fetch("limitations")
        }
      rescue RailsFormal::EffectTargetExtractor::UnsupportedConstruct => error
        @effect_target_document = {
          "status" => "unsupported",
          "reused_module" => "RailsFormal::EffectTargetExtractor (tools/extract_effect_target.rb)",
          "reason" => error.message
        }
      end

      def resolve_dependencies
        @resolved_dependencies = []
        @unresolved_references = []
        @sites.each do |site|
          site_id = site["site_id"]
          refs = @site_references.fetch(site_id, []).uniq
          refs.each do |ref|
            name = ref["name"].to_s
            receiver = ref["receiver"].to_s
            target_defs = resolve_target_defs(name, receiver, site)
            if target_defs.empty?
              next if %w[operator attribute].include?(ref["kind"])

              @unresolved_references << {
                "id" => next_id("unresolved"),
                "rule_id" => site["rule_id"],
                "site_id" => site_id,
                "reference" => ref,
                "status" => "unresolved_reference",
                "reason" => "no static method definition found in the scanned files",
                "source" => site["source"]
              }
              next
            end
            target_defs.each do |target|
              target_rule_ids = @sites.select { |candidate| @site_context[candidate["site_id"]] == target[:key] }.map { |candidate| candidate["rule_id"] }.uniq
              @resolved_dependencies << {
                "from_site_id" => site_id,
                "from_rule_id" => site["rule_id"],
                "kind" => ref["kind"] == "callback" ? "callback_invokes" : (ref["kind"] == "route_action" ? "route_resolves_to" : "calls"),
                "target" => target[:symbol],
                "target_path" => target[:path],
                "target_line" => target[:start_line],
                "target_rule_ids" => target_rule_ids,
                "status" => "resolved_static",
                "basis" => ref["kind"] == "callback" ? "callback_symbol_definition" : "method_name_and_receiver_resolution"
              }
            end
          end
        end
        @resolved_dependencies << {
          "from_site_id" => nil, "from_rule_id" => nil, "kind" => "effect_target",
          "target" => "app/controllers/rails_leave_requests_controller.rb",
          "target_rule_ids" => [],
          "status" => @effect_target_document&.fetch("status", "not_run"),
          "basis" => "reused EffectTargetExtractor"
        }
      end

      def resolve_target_defs(name, receiver, site)
        return [] if name.empty?

        candidates = @defs_by_name[name]
        return @defs_by_name["#{name}?"] if candidates.empty? && !name.end_with?("?") && @defs_by_name.key?("#{name}?")
        return candidates if candidates.empty?

        if receiver && !receiver.empty?
          receiver_last = receiver.split("::").last
          scoped = candidates.select { |ctx| ctx[:class_name].split("::").last == receiver_last || ctx[:class_name].end_with?(receiver_last) }
          return scoped unless scoped.empty?
        end
        same_class = candidates.select { |ctx| ctx[:class_name] == site.dig("enclosing", "class") }
        same_class.empty? ? candidates : same_class
      end

      def mark_trivial_heuristic_sites
        @sites.each do |site|
          next if site["construct"] == "method_definition"
          next unless %w[method_call guard_predicate].include?(site["construct"])
          next unless @defs_by_name[site["symbol"].to_s].any? { |ctx| ctx[:body_simple] }

          site["status"] = "unconfirmed"
          site["identification"]["confidence"] = "low"
          site["identification"]["misidentification_risk"] = true
          warning = "definition body is a trivial literal; heuristic name match may be a misidentification"
          site["identification"]["warnings"] |= [warning] unless site["identification"]["warnings"].include?(warning)
        end
      end

      def analyze_predicates
        predicates = @site_predicates.values
        duplicates = []
        contradictions = []
        unconfirmed = []

        predicates.each do |predicate|
          next if predicate["normalized_expression"] && predicate["variables"].is_a?(Array) && !predicate["variables"].empty?

          next unless predicate["raw_expression"].to_s.match?(/[<>=!]/)

          unconfirmed << {
            "id" => next_id("unconfirmed"),
            "kind" => "predicate_incomparable",
            "rule_id" => predicate["rule_id"],
            "site_id" => predicate["site_id"],
            "source" => predicate["source"],
            "status" => "unconfirmed",
            "reason" => predicate["parse_error"] || "predicate has no comparable variables"
          }
        end

        @rules.each do |rule|
          rows = predicates.select { |predicate| predicate["rule_id"] == rule["id"] && predicate["normalized_expression"] }
          rows.group_by { |row| row["normalized_expression"] }.each_value do |group|
            next unless group.length > 1

            domain = domain_for(group.first, rule)
            diff = semantic_diff_report(group.first["normalized_expression"], group.first["normalized_expression"], domain)
            duplicates << {
              "id" => next_id("duplicate"),
              "rule_id" => rule["id"],
              "kind" => "potential_duplicate",
              "status" => "candidate_requires_review",
              "normalized_expression" => group.first["normalized_expression"],
              "sites" => group.map { |row| { "site_id" => row["site_id"], "source" => row["source"] } },
              "semantic_check" => diff,
              "reason" => if diff["status"] == "no_observed_difference"
                "the same normalized predicate appears at multiple source sites; finite-domain agreement is a review signal, not a universal equivalence proof"
              else
                "the same normalized predicate text appears at multiple source sites; semantic_diff could not compare this expression fragment (#{diff['status']})"
              end
            }
            unless diff["status"] == "no_observed_difference"
              unconfirmed << {
                "id" => next_id("unconfirmed"),
                "kind" => "duplicate_semantic_check_incomplete",
                "rule_id" => rule["id"],
                "site_ids" => group.map { |row| row["site_id"] },
                "sources" => group.map { |row| row["source"] },
                "status" => "unconfirmed",
                "reason" => "duplicate normalized text was found but semantic_diff returned #{diff['status']}: #{diff['error']}"
              }
            end
          end

          candidates = rows.select { |row| comparisons_signature(row["normalized_expression"]) }
          candidates.combination(2).each do |left, right|
            next if left["normalized_expression"] == right["normalized_expression"]
            next unless left["variables"].sort == right["variables"].sort
            next unless left["variables"].sort == right["variables"].sort && left["variables"].sort == (left["variables"] & right["variables"]).sort

            left_op = comparison_operator(left["normalized_expression"])
            right_op = comparison_operator(right["normalized_expression"])
            next unless left_op && right_op && left_op == right_op

            domain = merge_domains(domain_for(left, rule), domain_for(right, rule))
            diff = semantic_diff_report(left["normalized_expression"], right["normalized_expression"], domain)
            case diff["status"]
            when "differences_found"
              contradictions << {
                "id" => next_id("contradiction"),
                "rule_id" => rule["id"],
                "kind" => "potential_contradiction",
                "status" => "candidate_requires_review",
                "expressions" => [
                  { "expression" => left["normalized_expression"], "site_id" => left["site_id"], "source" => left["source"] },
                  { "expression" => right["normalized_expression"], "site_id" => right["site_id"], "source" => right["source"] }
                ],
                "semantic_check" => diff,
                "witnesses" => diff["witnesses"],
                "reason" => "same variable/operator family yields different outcomes on the supplied finite domain; classify the owner/rule intent before changing behavior"
              }
            when "incomparable", "incomplete"
              unconfirmed << {
                "id" => next_id("unconfirmed"),
                "kind" => "predicate_comparison_unconfirmed",
                "rule_id" => rule["id"],
                "site_ids" => [left["site_id"], right["site_id"]],
                "sources" => [left["source"], right["source"]],
                "status" => "unconfirmed",
                "reason" => diff["error"] || diff["status"].to_s
              }
            end
          end
        end
        @predicate_reports = {
          "duplicates" => duplicates,
          "contradictions" => contradictions,
          "unconfirmed" => unconfirmed
        }
      end

      def comparisons_signature(normalized)
        comparison_operator(normalized) ? true : false
      end

      def comparison_operator(expression)
        return nil unless expression

        expression.scan(/(?:<=|>=|==|!=|<|>)/).first
      end

      def domain_for(predicate, rule)
        domain = {}
        predicate.fetch("variables").each do |variable|
          rule_domains = rule["domains"].is_a?(Hash) ? rule["domains"] : {}
          catalog_domains = @catalog["domains"].is_a?(Hash) ? @catalog["domains"] : {}
          values = rule_domains[variable] || catalog_domains[variable] || inferred_domain_for(variable, predicate["normalized_expression"])
          domain[variable] = values
        end
        domain
      end

      def merge_domains(left, right)
        left.merge(right) { |_key, a, b| (Array(a) + Array(b)).uniq }
      end

      def inferred_domain_for(_variable, expression)
        integers = expression.scan(/\b\d+\b/).map(&:to_i)
        strings = expression.scan(/"((?:[^"\\]|\\.)*)"/).flatten.map { |value| JSON.parse("\"#{value}\"") }
        values = [0, 1]
        integers.each { |value| values.concat([value - 1, value, value + 1]) }
        strings.each { |value| values.concat([value, "other"]) }
        values.select { |value| !value.is_a?(Integer) || value >= 0 }.uniq.sort_by(&:to_s)
      end

      def semantic_diff_report(old_expression, new_expression, domains)
        report = RailsFormal::SemanticDiff.expressions(old_source: old_expression, new_source: new_expression,
                                                      domains: domains, smt: false)
        {
          "reused_module" => "RailsFormal::SemanticDiff.expressions",
          "status" => report.fetch("status"),
          "method" => report.fetch("method", "finite_enumeration"),
          "domain_size" => report.fetch("domain_size", 0),
          "witness_count" => report.fetch("witness_count", 0),
          "witnesses" => report.fetch("witnesses", []),
          "change_counts" => report.fetch("change_counts", {}),
          "complete" => report.fetch("complete", false),
          "error" => report["error"],
          "limitations" => report.fetch("limitations", [])
        }.compact
      rescue RailsFormal::SemanticDiff::InvalidDiff => error
        {
          "reused_module" => "RailsFormal::SemanticDiff.expressions",
          "status" => "incomparable", "error" => error.message, "complete" => false, "witnesses" => []
        }
      end

      def build_document(started)
        files_public = @files.map { |file| file.reject { |key, _value| %w[source lines comments].include?(key) } }
        files_by_category = CATEGORIES.to_h do |category|
          [category, files_public.select { |file| file["category"] == category }.sort_by { |file| file["path"] }]
        end
        categories = files_by_category.transform_values { |files| { "files" => files } }

        sites = @sites.sort_by { |site| [site["rule_id"], site.dig("source", "path"), site.dig("source", "line"), site.dig("source", "column"), site["site_id"]] }
        sites_by_rule = sites.group_by { |site| site["rule_id"] }
        sites_by_category = sites.group_by { |site| site["category"] }
        context_rule_ids = Hash.new { |hash, key| hash[key] = [] }
        @site_context.each do |site_id, context_key|
          site = sites.find { |candidate| candidate["site_id"] == site_id }
          context_rule_ids[context_key] |= [site["rule_id"]] if site && context_key
        end

        rules = @rules.map do |rule|
          rule_sites = sites_by_rule.fetch(rule["id"], [])
          contexts = rule_sites.map { |site| @site_context[site["site_id"]] }.compact.uniq.map { |key| @method_contexts[key] }.compact
          reads = rule_sites.flat_map { |site| site["state"]["reads"].map { |field| { "field" => field, "source" => site["source"] } } }
          writes = rule_sites.flat_map { |site| site["state"]["writes"].map { |field| { "field" => field, "source" => site["source"] } } }
          effects = rule_sites.flat_map { |site| site["effects"] }
          contexts.each do |ctx|
            reads.concat(ctx[:state_reads])
            writes.concat(ctx[:state_writes])
            effects.concat(ctx[:effects])
          end
          reads = dedupe_rows(reads, %w[field])
          writes = dedupe_rows(writes, %w[field])
          effects = dedupe_rows(effects, %w[kind name])

          dependencies = rule_dependencies(rule, rule_sites)
          dynamic = rule_dynamic_calls(rule, rule_sites, contexts)
          misidentifications = @misidentifications.select do |entry|
            entry["rule_id"] == rule["id"]
          end
          low_confidence_sites = rule_sites.select { |site| site["status"] == "unconfirmed" || site.dig("identification", "misidentification_risk") }
          predicate_unconfirmed = @predicate_reports["unconfirmed"].select { |row| row["rule_id"] == rule["id"] }
          unresolved = @unresolved_references.select { |row| row["rule_id"] == rule["id"] }
          unconfirmed_items = []
          unconfirmed_items << {
            "kind" => "normative_specification_not_established", "status" => "unconfirmed",
            "reason" => "this inventory is implementation-derived descriptive evidence; no human-approved normative requirement is bound"
          }
          unconfirmed_items << {
            "kind" => "no_linked_test_evidence", "status" => "unconfirmed",
            "reason" => "no test assertion/example site was statically linked to this rule"
          } if rule_sites.none? { |site| site["category"] == "test" }
          low_confidence_sites.each do |site|
            unconfirmed_items << {
              "kind" => "low_confidence_or_misidentification_risk", "site_id" => site["site_id"],
              "status" => "unconfirmed", "source" => site["source"],
              "reason" => site.dig("identification", "warnings").join("; ")
            }
          end
          dynamic.each do |entry|
            unconfirmed_items << {
              "kind" => "dynamic_call_unresolved", "source" => entry["source"], "status" => "unconfirmed",
              "reason" => entry["reason"]
            }
          end
          unresolved.each do |entry|
            unconfirmed_items << {
              "kind" => "static_reference_unresolved", "source" => entry["source"], "status" => "unconfirmed",
              "reason" => "#{entry.dig('reference', 'name')}: #{entry['reason']}"
            }
          end
          predicate_unconfirmed.each { |entry| unconfirmed_items << entry.merge("kind" => "predicate_comparison_unconfirmed") }

          {
            "id" => rule["id"],
            "kind" => rule["kind"],
            "title" => rule["title"],
            "description" => rule["description"],
            "normative_status" => "not_established",
            "site_count" => rule_sites.length,
            "scattered" => rule_sites.map { |site| site.dig("source", "path") }.uniq.length >= 2,
            "categories" => rule_sites.map { |site| site["category"] }.uniq.sort,
            "files" => rule_sites.map { |site| site.dig("source", "path") }.uniq.sort,
            "source_spans" => rule_sites.map { |site| { "site_id" => site["site_id"], "category" => site["category"], "construct" => site["construct"], "source" => site["source"] } },
            "state" => { "reads" => reads, "writes" => writes },
            "effects" => effects,
            "dependencies" => dependencies,
            "unresolved_dynamic_calls" => dynamic,
            "unconfirmed" => unconfirmed_items,
            "misidentifications" => misidentifications,
            "domain_projection" => domain_projection(rule, rule_sites, reads, writes, dynamic)
          }
        end

        # Attach resolved dependencies to each site without mutating rule summaries.
        sites.each do |site|
          site["dependencies"] = @resolved_dependencies.select { |dep| dep["from_site_id"] == site["site_id"] }
          site["effects"] = site_local_effects(site)
        end

        duplicates = @predicate_reports["duplicates"]
        contradictions = @predicate_reports["contradictions"]
        semantic_unconfirmed = @predicate_reports["unconfirmed"]
        associated_dynamic_ids = rules.flat_map { |rule| rule["unresolved_dynamic_calls"].map { |entry| entry["id"] } }.uniq
        dynamic_global = @dynamic_calls.select { |entry| associated_dynamic_ids.include?(entry["id"]) }
        misidentification_global = @misidentifications

        # Rule-level analysis unconfirmed list for top-level visibility.
        global_unconfirmed = []
        rules.each do |rule|
          rule["unconfirmed"].each do |item|
            next if item["kind"] == "normative_specification_not_established"

            global_unconfirmed << item.merge("rule_id" => rule["id"])
          end
        end
        global_unconfirmed.concat(semantic_unconfirmed)
        dynamic_global.each do |entry|
          global_unconfirmed << {
            "kind" => "dynamic_call_unresolved", "status" => "unconfirmed",
            "source" => entry["source"], "reason" => entry["reason"]
          }
        end
        unparsed_files = files_public.select { |file| file["status"] != "analyzed" }
        unparsed_files.each do |file|
          global_unconfirmed << {
            "kind" => "file_not_analyzed", "status" => "unconfirmed",
            "source" => { "path" => file["path"], "line" => 1, "column" => 0, "end_line" => 1, "end_column" => 0, "sha256" => file["sha256"], "snippet" => "" },
            "reason" => file["reason"]
          }
        end

        file_status_counts = FILE_STATUSES.to_h { |status| [status, files_public.count { |file| file["status"] == status }] }
        site_category_counts = CATEGORIES.to_h { |category| [category, sites_by_category.fetch(category, []).length] }
        site_rule_counts = @rules.to_h { |rule| [rule.fetch("id"), sites_by_rule.fetch(rule.fetch("id"), []).length] }
        catalog_missing_kinds = REQUIRED_RULE_KINDS - @rules.map { |rule| rule["kind"] }

        spec_review = spec_registry_review(rules)
        status = unparsed_files.empty? && global_unconfirmed.empty? && contradictions.empty? && misidentification_global.empty? && dynamic_global.empty? ? "complete" : (unparsed_files.empty? ? "complete_with_unconfirmed" : "incomplete")

        manifest_seed = [
          files_public.sort_by { |file| file["path"] }.map { |file| [file["path"], file["sha256"]] },
          @catalog_sha256
        ]
        input_manifest_sha256 = Digest::SHA256.hexdigest(JSON.generate(manifest_seed))

        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "tool" => {
            "name" => KIND,
            "version" => VERSION,
            "ruby_version" => RUBY_VERSION,
            "prism_version" => Prism::VERSION,
            "llm_used" => false,
            "target_ruby_executed" => false,
            "duration_seconds" => (Time.now - started).round(4)
          },
          "mode" => "static_read_only",
          "status" => status,
          "repository" => repository_info,
          "catalog" => {
            "catalog_version" => @catalog.fetch("catalog_version"),
            "sha256" => @catalog_sha256,
            "rule_ids" => @rules.map { |rule| rule.fetch("id") },
            "missing_required_kinds" => catalog_missing_kinds
          },
          "scan" => {
            "categories" => categories,
            "denominators" => {
              "files" => {
                "total" => files_public.length,
                "analyzed" => file_status_counts["analyzed"],
                "unparsed" => file_status_counts["unparsed"],
                "unsupported" => file_status_counts["unsupported"],
                "balanced" => file_status_counts.values.sum == files_public.length,
                "categories" => CATEGORIES.to_h do |category|
                  files = files_by_category.fetch(category)
                  counts = FILE_STATUSES.to_h { |status_name| [status_name, files.count { |file| file["status"] == status_name }] }
                  [category, { "total" => files.length, "analyzed" => counts["analyzed"], "unparsed" => counts["unparsed"],
                               "unsupported" => counts["unsupported"], "balanced" => counts.values.sum == files.length }]
                end
              },
              "sites" => {
                "total" => sites.length,
                "by_category" => site_category_counts,
                "by_rule" => site_rule_counts,
                "balanced" => site_category_counts.values.sum == sites.length && site_rule_counts.values.sum == sites.length,
                "by_status" => SITE_STATUSES.to_h { |status_name| [status_name, sites.count { |site| site["status"] == status_name }] }
              }
            },
            "display" => "files=#{files_public.length} analyzed=#{file_status_counts['analyzed']} unparsed=#{file_status_counts['unparsed']} " \
                         "sites=#{sites.length} rules=#{@rules.length} duplicates=#{duplicates.length} contradictions=#{contradictions.length} " \
                         "unconfirmed=#{global_unconfirmed.length} dynamic=#{dynamic_global.length}"
          },
          "rules" => rules,
          "sites" => sites,
          "dependencies" => @resolved_dependencies.sort_by { |dep| [dep["from_site_id"].to_s, dep["kind"].to_s, dep["target"].to_s] },
          "analysis" => {
            "duplicates" => duplicates,
            "contradictions" => contradictions,
            "unconfirmed" => global_unconfirmed,
            "misidentifications" => misidentification_global,
            "dynamic_calls" => dynamic_global,
            "unresolved_references" => @unresolved_references,
            "reused_modules" => {
              "semantic_diff" => "RailsFormal::SemanticDiff.expressions (finite enumeration; SMT not used in this inventory)",
              "domain_synthesis" => "RailsFormal::DomainSynthesis::DomainSemanticLayer",
              "spec_views" => "RailsFormal::SpecViews::SpecificationRegistry"
            }
          },
          "governance" => {
            "normative_specification" => {
              "status" => "not_established",
              "llm_used" => false,
              "llm_summary_is_normative" => false,
              "descriptive_only" => true,
              "reason" => "extracted rule sites, tests, and optional summaries are descriptive observations; no human-approved normative specification is inferred or auto-approved"
            },
            "spec_registry" => spec_review,
            "domain_synthesis" => domain_summary(rules)
          },
          "evidence_extraction" => evidence_summary(rules),
          "effect_target_extraction" => @effect_target_document,
          "input_manifest_sha256" => input_manifest_sha256,
          "limitations" => [
            "The inventory is static and heuristic; every low-confidence/misidentification/dynamic-call entry requires review.",
            "Source spans point to the scanned commit; uncommitted changes are recorded through the input manifest digest.",
            "Duplicate and contradiction findings are finite-domain candidates from SemanticDiff, not universal proofs or confirmed defects.",
            "Test expectations and implementation descriptions are observations only and are never promoted to normative specifications.",
            "Unparsed files and unresolved dynamic calls are excluded from confirmed coverage and stay in unconfirmed.",
            "No target Ruby code is loaded or executed and no external LLM/network service is called."
          ]
        }
      end

      def site_local_effects(site)
        @sites.find { |candidate| candidate["site_id"] == site["site_id"] }["effects"] || []
      end

      def dedupe_rows(rows, keys)
        seen = {}
        rows.each_with_object([]) do |row, out|
          signature = keys.map { |key| row[key].to_s }.join("\u0000") + "\u0000" + row.dig("source", "path").to_s + ":" + row.dig("source", "line").to_s + ":" + row.dig("source", "column").to_s
          next if seen[signature]

          seen[signature] = true
          out << row
        end.sort_by { |row| [row["field"] || row["kind"].to_s, row["name"].to_s, row.dig("source", "path").to_s, row.dig("source", "line").to_i, row.dig("source", "column").to_i] }
      end

      def rule_dependencies(rule, rule_sites)
        site_ids = rule_sites.map { |site| site["site_id"] }
        deps = @resolved_dependencies.select { |dep| site_ids.include?(dep["from_site_id"]) }
        grouped = {}
        deps.each do |dep|
          target_rules = Array(dep["target_rule_ids"]).reject { |id| id == rule["id"] }
          if target_rules.empty?
            key = ["symbol", dep["target"].to_s, dep["status"].to_s]
            grouped[key] ||= {
              "kind" => dep["kind"], "target" => dep["target"], "target_path" => dep["target_path"],
              "target_line" => dep["target_line"], "status" => dep["status"], "sites" => []
            }
            grouped[key]["sites"] |= [dep["from_site_id"]]
          else
            target_rules.each do |target_rule_id|
              key = ["rule", target_rule_id, dep["status"].to_s]
              grouped[key] ||= {
                "kind" => "rule_dependency", "target_rule_id" => target_rule_id,
                "via" => dep["target"], "status" => dep["status"], "sites" => []
              }
              grouped[key]["sites"] |= [dep["from_site_id"]]
            end
          end
        end
        # Route links mention the controller action context rather than a def site.
        rule_sites.select { |site| site["category"] == "route" }.each do |site|
          key = ["route_action", site["symbol"].to_s, "resolved_static"]
          grouped[key] ||= {
            "kind" => "route_binding", "target" => site["symbol"], "status" => "resolved_static",
            "sites" => [site["site_id"]]
          }
          grouped[key]["sites"] |= [site["site_id"]]
        end
        grouped.values.sort_by { |dep| [dep["kind"].to_s, dep["target"].to_s, dep["target_rule_id"].to_s] }
      end

      def rule_dynamic_calls(rule, rule_sites, _contexts)
        context_keys = rule_sites.map { |site| @site_context[site["site_id"]] }.compact.uniq
        @dynamic_calls.select do |entry|
          enclosing = entry["enclosing"]
          symbol = enclosing["symbol"].to_s
          source_key = @method_contexts.values.find { |ctx| ctx[:symbol] == symbol && ctx[:path] == entry.dig("source", "path") }&.fetch(:key)
          in_context = source_key && context_keys.include?(source_key)
          term_hit = (Array(rule["keywords"]) + Array(rule["state_fields"]) + [rule["title"]]).any? do |term|
            down = term.to_s.downcase
            down.length >= 3 && (symbol.downcase.include?(down) || entry["arguments"].join(" ").downcase.include?(down))
          end
          in_context || term_hit
        end
      end

      def domain_projection(rule, rule_sites, reads, writes, dynamic)
        fields = {}
        (reads + writes).each do |row|
          field = row["field"].to_s
          next if field.empty? || !field.match?(FIELD_NAME_PATTERN) && !@known_fields.include?(field)

          fields[field] ||= row["source"]
        end
        rule_sites.each do |site|
          test_text = site.dig("source", "snippet").to_s
          fields_in_text(test_text).each { |field| fields[field] ||= site["source"] }
        end
        if dynamic.any?
          fields["dynamic_result"] ||= dynamic.first["source"]
        end
        vocabulary = fields.map do |field, source|
          point = evaluation_point_for(field)
          identifier = IDENTIFIER_PATTERN.match?(field)
          start_rule = rule["kind"] == "authorization" && field.match?(/role|department/) ? "authorization" : rule["kind"]
          {
            "name" => field,
            "concept" => start_rule,
            "type" => infer_field_type(field),
            "relation" => field.end_with?("_id") ? "entity" : "attribute",
            "provenance" => { "source" => source["path"], "line" => source["line"], "evaluation_point" => point },
            "evaluation_point" => point,
            "identifier_constant" => identifier
          }
        end
        vocabulary.each do |entry|
          entry.delete("identifier_constant") unless entry["identifier_constant"]
        end
        layer = RailsFormal::DomainSynthesis::DomainSemanticLayer.new(vocabulary)
        report = layer.filter(vocabulary.map { |entry| entry["name"] })
        {
          "reused_module" => "RailsFormal::DomainSynthesis::DomainSemanticLayer",
          "vocabulary_status" => report.fetch("vocabulary_status"),
          "eligible" => report.fetch("eligible"),
          "excluded" => report.fetch("excluded").map { |row| { "feature" => row["feature"], "status" => row["status"], "reason" => row["reason"] } },
          "fields" => fields.keys.sort
        }
      end

      def evaluation_point_for(field)
        return "post_outcome" if field.match?(%r{\A(?:approved_by_id|remaining_after|leave_used_after|approved_at|response_status|result)\z}) ||
                                 field.end_with?("_after", "_at")
        return "unknown" if field == "dynamic_result"

        "pre_state"
      end

      def infer_field_type(field)
        return "bool" if field.end_with?("?") || field.match?(/\A(?:approved|active|allowed|archived|present)\z/)
        return "int" if field.match?(/(?:used|total|days|amount|fee|tax|net|gross|percent|rate|limit|count|tenure|months|hours|base|deduction|balance|remaining)/)
        return "enum" if field.match?(/(?:role|department|status|kind|state)/)
        return "string" if field.match?(/(?:key|name|detail|error)/)

        "unknown"
      end

      def spec_registry_review(rules)
        descriptive = rules.map do |rule|
          expression = rule["source_spans"].flat_map do |span|
            span.dig("source", "snippet").to_s.scan(/[^()\n]+(?:<=|>=|==|!=|<|>)[^()\n]+/)
          end.first
          expression = expression.to_s.strip
          {
            "id" => rule["id"],
            "kind" => "descriptive",
            "version" => "1",
            "provenance" => {
              "kind" => "implementation_derivation",
              "sha256" => Digest::SHA256.hexdigest(rule["source_spans"].map { |span| JSON.generate(span) }.join("\n"))
            },
            "formal" => { "expression" => expression.empty? ? "unknown" : expression },
            "natural_language" => { "text" => rule["description"] }
          }
        end
        report = RailsFormal::SpecViews::SpecificationRegistry.new(
          descriptive: descriptive, normative: [], domains: {}, smt: false
        ).report
        {
          "reused_module" => "RailsFormal::SpecViews::SpecificationRegistry",
          "status" => report.fetch("status"),
          "problems" => report.fetch("problems"),
          "descriptive_version" => report.fetch("descriptive_version"),
          "normative_version" => report.fetch("normative_version"),
          "approval_required" => report.fetch("approval_required"),
          "entries" => report.fetch("entries").map do |entry|
            { "id" => entry["id"], "descriptive" => entry.dig("descriptive", "hash"),
              "normative" => entry.dig("normative", "hash") }
          end,
          "rules" => report.fetch("rules"),
          "limitations" => report.fetch("limitations")
        }
      end

      def domain_summary(rules)
        {
          "reused_module" => "RailsFormal::DomainSynthesis::DomainSemanticLayer",
          "rules" => rules.to_h do |rule|
            projection = rule["domain_projection"]
            [rule["id"], {
              "vocabulary_status" => projection["vocabulary_status"]["status"],
              "eligible" => projection["eligible"],
              "excluded" => projection["excluded"].map { |row| { "feature" => row["feature"], "status" => row["status"] } }
            }]
          end
        }
      end

      def evidence_summary(rules)
        document = @evidence_document || {}
        coverage = document.fetch("coverage", [])
        evidence = document.fetch("evidence", [])
        {
          "reused_module" => "RailsFormal::EvidenceExtractor",
          "extractor_version" => document["extractor_version"],
          "extraction_error" => document["extraction_error"],
          "source_count" => document.fetch("sources", []).length,
          "evidence_count" => evidence.length,
          "assertion_count" => evidence.count { |item| item["class"] == "test_expectation" },
          "coverage_status_counts" => coverage.group_by { |row| row["status"] }.transform_values(&:length),
          "linked_evidence_ids_by_rule" => rules.to_h do |rule|
            ids = rule["source_spans"].flat_map do |span|
              site = @sites.find { |candidate| candidate["site_id"] == span["site_id"] }
              Array(site && site["evidence_ids"])
            end.uniq.sort
            [rule["id"], ids]
          end
        }
      end

      def repository_info
        commit = git_value("rev-parse", "--verify", "HEAD")
        status = commit ? git_value("status", "--porcelain=v1", "--", ".") : nil
        {
          "name" => @repository_label,
          "git_repository" => !commit.nil?,
          "commit" => commit,
          "dirty" => status.nil? ? nil : !status.strip.empty?,
          "dirty_state" => status.nil? ? "unversioned" : (status.strip.empty? ? "clean" : "dirty")
        }
      end

      def git_value(*args)
        stdout, _stderr, status = Open3.capture3({ "GIT_OPTIONAL_LOCKS" => "0" }, "git", "--no-optional-locks", "-C", root, *args)
        status.success? ? stdout.strip : nil
      rescue StandardError
        nil
      end
    end
  end
end
