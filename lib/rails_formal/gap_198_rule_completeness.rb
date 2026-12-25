# frozen_string_literal: true

require "digest"
require "json"
require "time"
require "timeout"
require "prism"
require_relative "read_only_inventory"
require_relative "business_rule_inventory"
require_relative "validation"

module RailsFormal
  # Issue #198 / GAP.198.1-GAP.198.3:
  # business-rule extraction completeness against an independent ground truth,
  # explicit leak-pattern/unparsed-region accounting, dependency-graph impact
  # tracking, and one-to-one TP/FP/FN/partial/undetermined adjudication.
  #
  # This module reuses RailsFormal::ReadOnlyInventory for the static read-only
  # file/declaration/denominator inventory and RailsFormal::BusinessRuleInventory
  # for existing rule sites, duplicate/contradiction findings, test observations
  # and dynamic-call records. It never loads or executes target Ruby code and
  # never calls an external LLM.
  module Gap198RuleCompleteness
    VERSION = "1.0.0"
    SCHEMA_VERSION = 1
    ISSUE_ID = 198
    WORK_IDS = %w[GAP.198.1 GAP.198.2 GAP.198.3].freeze

    EXTRACTION_KIND = "rails_formal_gap_198_extraction"
    EVALUATION_KIND = "rails_formal_gap_198_evaluation"
    REPORT_KIND = "rails_formal_gap_198_rule_completeness"
    IMPACT_KIND = "rails_formal_gap_198_change_impact"
    GROUND_TRUTH_KIND = "rails_formal_gap_198_ground_truth"

    LEAK_PATTERNS = %w[
      callbacks concerns scopes service_objects policy_delegation dynamic_dispatch
    ].freeze

    COVERAGE_AREAS = %w[
      controller_strong_params validation_callback
      scope_lazy_sql_null_db_constraint authorization job feature_flag
      dsl rspec external_contract
    ].freeze

    RULE_KINDS = %w[
      authorization calculation approval validation callback scope concern
      job feature_flag external_contract input_contract db_constraint
      dynamic_dispatch model_rule service_rule other
    ].freeze

    EXTRACTION_STATUSES = %w[extracted dynamic_unresolved unparsed unsupported].freeze

    CALLBACK_MACROS = RailsFormal::ReadOnlyInventory::CALLBACK_MACROS
    DYNAMIC_METHODS = RailsFormal::ReadOnlyInventory::DYNAMIC_METHODS
    COMPARISON_OPERATORS = %w[<= < >= > == !=].freeze
    ARITHMETIC_OPERATORS = %w[+ - * / %].freeze
    VALIDATION_MACROS = %w[validate validates validates_with validates_each].freeze
    SCOPE_MACROS = %w[scope default_scope].freeze
    DSL_MACROS = (CALLBACK_MACROS + VALIDATION_MACROS + SCOPE_MACROS +
                  %w[has_many has_one belongs_to includes include extend prepend
                     attr_accessor attr_reader attr_writer]).uniq.freeze

    class InvalidInput < ArgumentError; end

    module_function

    def relative_path?(path)
      path.is_a?(String) && !path.empty? && !path.start_with?("/", "\\") &&
        !path.match?(/\A[A-Za-z]:/) && !path.split(/[\\\/]/).include?("..")
    end

    def normalized_ratio(numerator, denominator)
      value = denominator.positive? ? (numerator.to_f / denominator).round(4) : 0.0
      {
        "numerator" => numerator,
        "denominator" => denominator,
        "value" => value,
        "formula" => denominator.positive? ? "#{numerator}/#{denominator}" : "undefined_empty_denominator"
      }
    end

    def deep_copy(value)
      JSON.parse(JSON.generate(value))
    end

    def read_json_file(path, label)
      expanded = File.expand_path(path.to_s)
      raise InvalidInput, "#{label} file not found: #{File.basename(expanded)}" unless File.file?(expanded)

      JSON.parse(File.read(expanded, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidInput, "#{label} JSON is invalid: #{error.message}"
    end

    # ---- Static extraction ---------------------------------------------------------------

    def extract(root:, repository: nil, timeout: 60)
      raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?

      expanded_root = File.expand_path(root.to_s)
      raise InvalidInput, "checkout does not exist" unless File.directory?(expanded_root)

      inventory = begin
        RailsFormal::ReadOnlyInventory.scan(root: expanded_root, repository: repository, timeout: timeout)
      rescue RailsFormal::ReadOnlyInventory::InvalidInput => error
        raise InvalidInput, error.message
      end
      RailsFormal::Validation.read_only_inventory!(inventory)

      business_inventory = nil
      business_error = nil
      begin
        business_inventory = RailsFormal::BusinessRuleInventory.scan(
          root: expanded_root, repository: repository, timeout: timeout
        )
        RailsFormal::Validation.business_rule_inventory!(business_inventory)
      rescue StandardError => error
        business_error = "#{error.class}: #{error.message}"
      end

      extractor = Extractor.new(
        root: expanded_root,
        inventory: inventory,
        business_inventory: business_inventory,
        business_error: business_error
      )
      document = Timeout.timeout(timeout + 5) { extractor.scan }
      validate_extraction!(document)
      document
    rescue Timeout::Error
      raise InvalidInput, "GAP.198 extraction timed out; no partial result accepted"
    rescue SystemCallError => error
      raise InvalidInput, "cannot read checkout: #{error.class}: #{error.message}"
    end

    def scan(root:, repository: nil, timeout: 60)
      extract(root: root, repository: repository, timeout: timeout)
    end

    def validate_extraction!(document)
      raise InvalidInput, "extraction must be an object" unless document.is_a?(Hash)
      raise InvalidInput, "unsupported extraction schema_version" unless document["schema_version"] == SCHEMA_VERSION
      raise InvalidInput, "extraction kind is invalid" unless document["kind"] == EXTRACTION_KIND
      raise InvalidInput, "extraction must be static_read_only" unless document["mode"] == "static_read_only"
      raise InvalidInput, "target Ruby execution is forbidden" unless document.dig("tool", "target_ruby_executed") == false
      raise InvalidInput, "external LLM use is forbidden" unless document.dig("tool", "llm_used") == false

      rules = document["extracted_rules"]
      raise InvalidInput, "extracted_rules must be an array" unless rules.is_a?(Array)
      ids = rules.map { |rule| rule["id"] }
      raise InvalidInput, "extracted rule ids must be unique" unless ids.uniq == ids
      rules.each do |rule|
        raise InvalidInput, "extracted rule id must be nonempty" unless rule["id"].is_a?(String) && !rule["id"].empty?
        raise InvalidInput, "unknown extracted rule kind #{rule['kind'].inspect}" unless RULE_KINDS.include?(rule["kind"])
        raise InvalidInput, "unknown extraction status #{rule['status'].inspect}" unless EXTRACTION_STATUSES.include?(rule["status"])
        source = rule["source"]
        raise InvalidInput, "extracted rule source missing" unless source.is_a?(Hash)
        raise InvalidInput, "extracted rule source path must be relative" unless relative_path?(source["path"])
        %w[line end_line].each do |key|
          value = source[key]
          raise InvalidInput, "extracted rule source #{key} must be a positive integer" unless value.is_a?(Integer) && value >= 1
        end
        raise InvalidInput, "extracted rule source sha256 is malformed" unless source["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
      end

      leak = document["leak_patterns"]
      raise InvalidInput, "leak_patterns must be an object" unless leak.is_a?(Hash)
      LEAK_PATTERNS.each do |pattern|
        entry = leak[pattern]
        raise InvalidInput, "missing leak pattern #{pattern}" unless entry.is_a?(Hash)
        denominator = entry["denominator"]
        raise InvalidInput, "leak pattern #{pattern} denominator missing" unless denominator.is_a?(Hash)
        parts = %w[analyzed dynamic unresolved].sum { |key| denominator[key].to_i }
        raise InvalidInput, "leak pattern #{pattern} denominator mismatch" unless denominator["total"] == parts && denominator["balanced"] == true
      end

      coverage = document["coverage"]
      raise InvalidInput, "coverage must be an object" unless coverage.is_a?(Hash)
      areas = coverage["areas"]
      raise InvalidInput, "coverage.areas must be an object" unless areas.is_a?(Hash)
      COVERAGE_AREAS.each do |area|
        entry = areas[area]
        raise InvalidInput, "missing coverage area #{area}" unless entry.is_a?(Hash)
        denominator = entry["denominator"]
        raise InvalidInput, "coverage area #{area} denominator missing" unless denominator.is_a?(Hash)
        sum = %w[analyzed dynamic unsupported unparsed].sum { |key| denominator[key].to_i }
        raise InvalidInput, "coverage area #{area} denominator mismatch" unless denominator["total"] == sum && denominator["balanced"] == true
      end

      graph = document["dependency_graph"]
      raise InvalidInput, "dependency_graph must be an object" unless graph.is_a?(Hash)
      nodes = graph["nodes"]
      edges = graph["edges"]
      raise InvalidInput, "dependency_graph nodes/edges must be arrays" unless nodes.is_a?(Array) && edges.is_a?(Array)
      node_ids = nodes.map { |node| node["id"] }
      raise InvalidInput, "dependency graph node ids must be unique" unless node_ids.uniq == node_ids
      edges.each do |edge|
        raise InvalidInput, "dependency edge references unknown from node" unless node_ids.include?(edge["from"])
        raise InvalidInput, "dependency edge references unknown to node" unless node_ids.include?(edge["to"])
      end
      document
    end

    class Extractor
      def initialize(root:, inventory:, business_inventory:, business_error:)
        @root = root
        @inventory = inventory
        @business_inventory = business_inventory
        @business_error = business_error
        @files = []
        @file_by_path = {}
        @file_sources = {}
        @rule_drafts = []
        @symbols = []
        @class_files = Hash.new { |hash, key| hash[key] = [] }
        @coverage_constructs = Hash.new { |hash, key| hash[key] = [] }
        @coverage_unparsed = Hash.new { |hash, key| hash[key] = [] }
        @all_unparsed = []
        @callback_targets_by_file = Hash.new { |hash, key| hash[key] = [] }
        @delegation_refs = []
        @service_refs = []
        @model_refs = []
        @external_refs = []
        @concern_include_refs = []
        @callback_refs = []
        @dynamic_refs = []
        @predicate_occurrences = []
        @concern_definition_items = []
        @scope_items = []
        @parse_failures = []
      end

      def scan
        collect_files
        @files.each { |file| scan_file(file) }
        assign_rule_ids
        build_traceability
        leak_patterns = build_leak_patterns
        coverage = build_coverage
        graph = build_dependency_graph
        build_document(leak_patterns, coverage, graph)
      end

      private

      def collect_files
        categories = @inventory.dig("inventory", "categories") || {}
        categories.each do |category, payload|
          Array(payload["files"]).each do |entry|
            file = {
              "path" => entry.fetch("path"),
              "category" => category,
              "status" => entry.fetch("status"),
              "sha256" => entry["sha256"].to_s,
              "line_count" => entry["line_count"].to_i,
              "reason" => entry["reason"],
              "bytes" => entry["bytes"].to_i
            }
            @files << file
            @file_by_path[file["path"]] = file
          end
        end
        @files.sort_by! { |file| file["path"] }
      end

      def scan_file(file)
        path = file["path"]
        areas = coverage_areas_for_file(path, file["category"], file["status"])
        if file["status"] == "unparsed"
          record_unparsed(file, areas, file["reason"] || "unparsed by read-only inventory")
          return
        end

        if path.end_with?(".rb")
          source = begin
            File.read(File.join(@root, path), encoding: "utf-8")
          rescue SystemCallError => error
            record_unparsed(file, areas, "read_error: #{error.class}")
            return
          end
          @file_sources[path] = source
          parsed = Prism.parse(source, filepath: path)
          unless parsed.success?
            message = parsed.errors.first&.message || "prism parse error"
            record_unparsed(file, areas, "prism_parse_error: #{message}")
            return
          end
          collect_callback_targets(parsed.value, path)
          scan_ast(parsed.value, file, { classes: [], symbol_node_id: nil, def_emitted: false })
          if %w[schema migration].include?(file["category"])
            scan_ruby_schema_constraints(parsed.value, file, areas)
          end
          add_file_coverage_for_areas(file, areas)
        elsif path.end_with?(".sql")
          source = begin
            File.read(File.join(@root, path), encoding: "utf-8")
          rescue SystemCallError => error
            record_unparsed(file, areas, "read_error: #{error.class}")
            return
          end
          @file_sources[path] = source
          scan_sql_constraints(source, file)
          add_file_coverage_for_areas(file, areas)
        else
          add_file_coverage_for_areas(file, areas)
        end
      end

      def record_unparsed(file, areas, reason)
        path = file["path"]
        region = {
          "path" => path, "category" => file["category"], "status" => "unparsed",
          "reason" => reason, "sha256" => file["sha256"]
        }
        @all_unparsed << region unless @all_unparsed.any? { |row| row["path"] == path }
        areas.each do |area|
          @coverage_unparsed[area] << region unless @coverage_unparsed[area].any? { |row| row["path"] == path }
        end
      end

      def coverage_areas_for_file(path, category, _status)
        areas = []
        areas << "controller_strong_params" if category == "controller"
        if %w[model controller callback].include?(category) || path.include?("/concerns/") || category == "service"
          areas << "validation_callback"
        end
        if category == "model" || path.include?("/concerns/") || category == "schema" || category == "migration"
          areas << "scope_lazy_sql_null_db_constraint"
        end
        if %w[policy controller model service].include?(category) || path.include?("/concerns/")
          areas << "authorization"
        end
        areas << "job" if category == "job"
        if %w[controller model service job policy].include?(category) || path.include?("/concerns/")
          areas << "feature_flag"
        end
        if %w[model controller].include?(category) || path.include?("/concerns/")
          areas << "dsl"
        end
        areas << "rspec" if category == "spec"
        if %w[lockfile rbs config service job].include?(category)
          areas << "external_contract"
        end
        areas.uniq
      end

      def add_file_coverage_for_areas(file, areas)
        return if file["path"].end_with?(".rb")

        areas.each do |area|
          add_coverage_construct(
            area, file,
            "line" => 1, "kind" => "#{area}_file", "name" => File.basename(file["path"]),
            "status" => file["status"] == "dynamic" ? "dynamic" : "analyzed"
          )
        end
      end

      def add_coverage_construct(area, file, item)
        return unless COVERAGE_AREAS.include?(area)

        entry = {
          "path" => file["path"],
          "area" => area,
          "status" => item["status"] || "analyzed",
          "kind" => item["kind"],
          "name" => item["name"],
          "line" => item["line"].to_i,
          "column" => item["column"].to_i
        }
        @coverage_constructs[area] << entry
      end

      def collect_callback_targets(node, path)
        return unless node

        if node.is_a?(Prism::CallNode) && node.receiver.nil? && CALLBACK_MACROS.include?(node.name.to_s)
          target = literal_argument(node)
          @callback_targets_by_file[path] << target if target && !target.empty?
        end
        node.compact_child_nodes.each { |child| collect_callback_targets(child, path) } if node.respond_to?(:compact_child_nodes)
      end

      def scan_ast(node, file, context)
        return unless node

        case node
        when Prism::ClassNode
          name = constant_path_name(node.constant_path)
          updated = context.merge(classes: context[:classes] + [name])
          @class_files[name] << file["path"] unless name.empty? || @class_files[name].include?(file["path"])
          scan_ast(node.body, file, updated)
        when Prism::ModuleNode
          name = constant_path_name(node.constant_path)
          updated = context.merge(classes: context[:classes] + [name])
          @class_files[name] << file["path"] unless name.empty? || @class_files[name].include?(file["path"])
          if concern_file?(file["path"]) || constant_chain_include_concern?(updated[:classes])
            @concern_definition_items << {
              "path" => file["path"], "line" => node.location.start_line,
              "symbol" => name, "status" => file["status"] == "analyzed" ? "analyzed" : "dynamic"
            }
          end
          scan_ast(node.body, file, updated)
        when Prism::DefNode
          register_symbol_and_maybe_rule(node, file, context)
        when Prism::CallNode
          handle_call(node, file, context)
          node.compact_child_nodes.each { |child| scan_ast(child, file, context) }
        else
          node.compact_child_nodes.each { |child| scan_ast(child, file, context) } if node.respond_to?(:compact_child_nodes)
        end
      end

      def constant_chain_include_concern?(classes)
        classes.any? { |name| name.to_s.end_with?("Concern") }
      end

      def concern_file?(path)
        path.match?(%r{app/(?:models|controllers)/concerns/})
      end

      def register_symbol_and_maybe_rule(node, file, context)
        name = node.name.to_s
        owner = context[:classes].last.to_s
        singleton = !node.receiver.nil?
        start_line = node.location.start_line
        end_line = node.location.end_line
        symbol_node_id = "symbol:#{file['path']}:#{start_line}:#{name}"
        symbol = {
          "id" => symbol_node_id, "path" => file["path"], "line" => start_line,
          "end_line" => end_line, "symbol" => name, "owner" => owner,
          "singleton" => singleton, "kind" => file_node_kind(file["path"], file["category"]),
          "status" => file["status"] == "analyzed" ? "analyzed" : "dynamic"
        }
        @symbols << symbol
        file_kind = file_node_kind(file["path"], file["category"])
        emit_rule = method_rule_candidate?(node, file, file_kind, owner, name)
        kind = emit_rule ? infer_method_kind(name, owner, file_kind, file["path"]) : nil
        if file_kind == "job"
          add_coverage_construct("job", file, "line" => start_line, "column" => node.location.start_column,
                                                "kind" => "job_method", "name" => name)
        end
        if file_kind == "policy" || kind == "authorization"
          add_coverage_construct("authorization", file, "line" => start_line, "column" => node.location.start_column,
                                                     "kind" => "policy_or_auth_method", "name" => name)
        end
        if emit_rule
          pattern = method_pattern(file_kind, file["path"], owner)
          emit_rule_candidate(
            file: file, node: node, kind: kind, symbol: name, pattern: pattern,
            construct: "method_definition", owner: owner
          )
        end
        child_context = context.merge(symbol_node_id: symbol_node_id, def_emitted: emit_rule)
        scan_ast(node.body, file, child_context) if node.body
      end

      def method_rule_candidate?(node, file, file_kind, owner, name)
        return false if %w[controller route spec config lockfile rbs schema migration].include?(file_kind)
        return false if @callback_targets_by_file[file["path"]].include?(name)

        if %w[model concern].include?(file_kind)
          business_name = name.match?(/(?:approv|authoriz|allowed|permitted|balance|suffic|fee|calc|compute|remaining|amount|total|net|valid|normalize|check|ensure_)/i)
          body_text = node.body ? node.body.slice.to_s : ""
          body_signal = body_text.match?(/[<>=!+\-*\/%]/) || body_text.match?(/\b(?:update|save|create|destroy|authorize|nil\?)\b/)
          return business_name || body_signal
        end
        %w[policy service job callback].include?(file_kind)
      end

      def infer_method_kind(name, owner, file_kind, path)
        down = name.to_s.downcase
        return "authorization" if down.match?(/authoriz|allowed|permitted|policy/)
        return "approval" if down.match?(/approv|decision|reject/)
        return "calculation" if down.match?(/fee|calc|compute|balance|remaining|amount|total|net|pay|price/)
        return "validation" if down.match?(/valid|normalize|check|ensure_/)
        return "job" if file_kind == "job"
        return "authorization" if owner.to_s.match?(/Policy/) && path.include?("policy")
        return "service_rule" if file_kind == "service"
        return "model_rule" if %w[model concern].include?(file_kind)
        "other"
      end

      def method_pattern(file_kind, path, owner)
        return "concerns" if file_kind == "concern" || concern_file?(path) || owner.to_s.end_with?("Concern")
        return "service_objects" if file_kind == "service"
        return "policy_definition" if file_kind == "policy"
        return "callbacks" if file_kind == "callback"
        "method_definition"
      end

      def handle_call(node, file, context)
        name = node.name.to_s
        receiver_slice = node.receiver ? node.receiver.slice.to_s : ""
        args = call_arguments(node)
        line = node.location.start_line
        category = file["category"]
        file_kind = file_node_kind(file["path"], category)

        # Dynamic dispatch is explicitly unresolved and never silently accepted.
        if DYNAMIC_METHODS.include?(name)
          draft = emit_rule_candidate(
            file: file, node: node, kind: "dynamic_dispatch", symbol: name,
            pattern: "dynamic_dispatch", construct: "dynamic_call", status: "dynamic_unresolved",
            owner: context[:classes].last
          )
          item = {
            "path" => file["path"], "line" => line, "column" => node.location.start_column,
            "call" => name, "receiver" => receiver_slice.empty? ? nil : receiver_slice,
            "status" => "dynamic_unresolved", "rule_id" => draft["draft_id"],
            "source" => source_for(file, node.location)
          }
          @dynamic_refs << item
          add_coverage_construct("authorization", file, "line" => line, "column" => node.location.start_column,
                                                           "kind" => "dynamic_dispatch", "name" => name,
                                                           "status" => "dynamic")
          return
        end

        # Callback macros.
        if node.receiver.nil? && CALLBACK_MACROS.include?(name)
          target = literal_argument(node)
          status = target ? "extracted" : "dynamic_unresolved"
          emit_rule_candidate(
            file: file, node: node, kind: "callback", symbol: target || name,
            pattern: "callbacks", construct: "callback_macro", status: status,
            owner: context[:classes].last
          )
          @callback_refs << {
            "path" => file["path"], "line" => line, "macro" => name,
            "target" => target, "owner" => context[:classes].last,
            "from_node_id" => context[:symbol_node_id]
          }
          add_coverage_construct("validation_callback", file, "line" => line, "column" => node.location.start_column,
                                                                  "kind" => "callback_macro", "name" => name)
          add_coverage_construct("dsl", file, "line" => line, "column" => node.location.start_column,
                                 "kind" => "callback_macro", "name" => name)
          return
        end

        # Validation DSL.
        if node.receiver.nil? && (VALIDATION_MACROS.include?(name) || name.start_with?("validates_"))
          field = literal_argument(node) || name
          emit_rule_candidate(
            file: file, node: node, kind: "validation", symbol: field,
            pattern: "validation_callback", construct: "validation_macro",
            owner: context[:classes].last
          )
          add_coverage_construct("validation_callback", file, "line" => line, "column" => node.location.start_column,
                                                                  "kind" => "validation_macro", "name" => name)
          add_coverage_construct("dsl", file, "line" => line, "column" => node.location.start_column,
                                 "kind" => "validation_macro", "name" => name)
          return
        end

        # Scope / default_scope (deferred SQL, NULL semantics).
        if node.receiver.nil? && SCOPE_MACROS.include?(name)
          scope_name = name == "default_scope" ? "default_scope" : (literal_argument(node) || "scope")
          emit_rule_candidate(
            file: file, node: node, kind: "scope", symbol: scope_name,
            pattern: "scopes", construct: "scope_macro", owner: context[:classes].last
          )
          @scope_items << {
            "path" => file["path"], "line" => line, "column" => node.location.start_column,
            "name" => scope_name, "default_scope" => name == "default_scope",
            "deferred_sql" => true, "null_semantics" => node.slice.to_s.include?("nil?"),
            "status" => file["status"] == "analyzed" ? "analyzed" : "dynamic"
          }
          add_coverage_construct("scope_lazy_sql_null_db_constraint", file,
                                 "line" => line, "column" => node.location.start_column,
                                 "kind" => "scope_macro", "name" => name)
          add_coverage_construct("dsl", file, "line" => line, "column" => node.location.start_column,
                                 "kind" => "scope_macro", "name" => name)
          return
        end

        # Strong parameters (parameter contract).
        if name == "permit" && node.slice.to_s.include?("params")
          emit_rule_candidate(
            file: file, node: node, kind: "input_contract", symbol: "permit",
            pattern: "controller_strong_params", construct: "strong_params",
            owner: context[:classes].last
          )
          add_coverage_construct("controller_strong_params", file,
                                 "line" => line, "column" => node.location.start_column,
                                 "kind" => "strong_params", "name" => name)
          return
        end
        if %w[require permit fetch].include?(name) && node.slice.to_s.include?("params")
          add_coverage_construct("controller_strong_params", file,
                                 "line" => line, "column" => node.location.start_column,
                                 "kind" => "strong_param_call", "name" => name)
        end

        # Policy delegation calls (call graph edge + leak pattern, not a duplicate rule).
        if receiver_slice.match?(/Policy\z/) || name.match?(/\A(?:authorize|authorise)/)
          @delegation_refs << {
            "path" => file["path"], "line" => line, "column" => node.location.start_column,
            "receiver" => receiver_slice, "name" => name,
            "from_node_id" => context[:symbol_node_id],
            "source" => source_for(file, node.location)
          }
          add_coverage_construct("authorization", file,
                                 "line" => line, "column" => node.location.start_column,
                                 "kind" => "policy_delegation", "name" => name)
          return
        end

        # Feature flag calls.
        if receiver_slice.match?(/\A(?:Feature|FeatureFlag|Flags|Flipper)/) ||
           name.match?(/\A(?:feature_flag|flag_enabled)\?/)
          emit_rule_candidate(
            file: file, node: node, kind: "feature_flag", symbol: name,
            pattern: "feature_flag", construct: "feature_flag_call",
            owner: context[:classes].last
          )
          add_coverage_construct("feature_flag", file,
                                 "line" => line, "column" => node.location.start_column,
                                 "kind" => "feature_flag_call", "name" => name)
          return
        end

        # External contract calls.
        if receiver_slice.match?(/\AExternal/) || name.match?(/\A(?:submit|fetch_external|call_external)\z/)
          emit_rule_candidate(
            file: file, node: node, kind: "external_contract", symbol: name,
            pattern: "external_contract", construct: "external_contract_call",
            owner: context[:classes].last
          )
          @external_refs << {
            "path" => file["path"], "line" => line, "column" => node.location.start_column,
            "receiver" => receiver_slice, "name" => name,
            "from_node_id" => context[:symbol_node_id],
            "source" => source_for(file, node.location)
          }
          add_coverage_construct("external_contract", file,
                                 "line" => line, "column" => node.location.start_column,
                                 "kind" => "external_contract_call", "name" => name)
          return
        end

        # Service object calls.
        if service_owner?(receiver_slice)
          @service_refs << {
            "path" => file["path"], "line" => line, "receiver" => receiver_slice,
            "name" => name, "from_node_id" => context[:symbol_node_id]
          }
        end
        # Model references.
        if model_owner?(receiver_slice)
          @model_refs << {
            "path" => file["path"], "line" => line, "receiver" => receiver_slice,
            "name" => name, "from_node_id" => context[:symbol_node_id]
          }
        end
        # Other service/model constants may be discovered after scan; record here too.
        @service_refs << {
          "path" => file["path"], "line" => line, "receiver" => receiver_slice,
          "name" => name, "from_node_id" => context[:symbol_node_id]
        } if receiver_slice.match?(/Service\z/) && !service_owner?(receiver_slice)
        @model_refs << {
          "path" => file["path"], "line" => line, "receiver" => receiver_slice,
          "name" => name, "from_node_id" => context[:symbol_node_id]
        } if receiver_slice.match?(/\A[A-Z][A-Za-z0-9_]*\z/) && !model_owner?(receiver_slice) &&
             !%w[Feature FeatureFlag Flags Flipper External].include?(receiver_slice) &&
             !receiver_slice.end_with?("Policy", "Service")

        # Concern includes.
        if %w[include extend prepend].include?(name) && args.first
          const = constant_path_name(args.first)
          unless const.empty? || const.include?("ActiveSupport")
            @concern_include_refs << {
              "path" => file["path"], "line" => line, "target" => const,
              "from_node_id" => context[:symbol_node_id]
            }
          end
          add_coverage_construct("dsl", file, "line" => line, "column" => node.location.start_column,
                                 "kind" => "include_constant", "name" => const)
          return
        end

        # Generic DSL constructs coverage.
        if node.receiver.nil? && DSL_MACROS.include?(name)
          add_coverage_construct("dsl", file, "line" => line, "column" => node.location.start_column,
                                 "kind" => "dsl_macro", "name" => name)
        end

        # Lazy relation / NULL coverage.
        if %w[where order limit joins includes].include?(name)
          add_coverage_construct("scope_lazy_sql_null_db_constraint", file,
                                 "line" => line, "column" => node.location.start_column,
                                 "kind" => "lazy_relation", "name" => name)
        elsif name == "nil?"
          add_coverage_construct("scope_lazy_sql_null_db_constraint", file,
                                 "line" => line, "column" => node.location.start_column,
                                 "kind" => "null_check", "name" => name)
        end

        # RSpec DSL coverage.
        if %w[describe context it test expect].include?(name) && category == "spec"
          add_coverage_construct("rspec", file, "line" => line, "column" => node.location.start_column,
                                 "kind" => "rspec_call", "name" => name)
        end

        # Comparisons: record provenance for duplicate/contradiction tracing and
        # emit controller guard rules when the enclosing method is not itself a
        # rule candidate.
        if COMPARISON_OPERATORS.include?(name)
          lhs = node.receiver ? node.receiver.slice.to_s.strip : ""
          rhs = args.first ? args.first.slice.to_s.strip : ""
          @predicate_occurrences << {
            "path" => file["path"], "line" => line, "column" => node.location.start_column,
            "lhs" => lhs, "operator" => name, "rhs" => rhs,
            "expression" => "#{lhs} #{name} #{rhs}".strip,
            "sha256" => file["sha256"],
            "snippet" => source_for(file, node.location)["snippet"]
          }
          if file_kind == "controller" && !context[:def_emitted]
            emit_rule_candidate(
              file: file, node: node, kind: "calculation", symbol: name,
              pattern: "controller_guard", construct: "guard_predicate",
              owner: context[:classes].last
            )
          end
        end
      end

      def scan_ruby_schema_constraints(ast, file, _areas)
        walk_ast_simple(ast) do |node|
          next unless node.is_a?(Prism::CallNode)

          name = node.name.to_s
          slice = node.slice.to_s
          if name == "add_index" && slice.include?("unique: true")
            emit_rule_candidate(file: file, node: node, kind: "db_constraint", symbol: "unique_index",
                                pattern: "db_constraint", construct: "schema_declaration")
            add_coverage_construct("scope_lazy_sql_null_db_constraint", file,
                                   "line" => node.location.start_line, "column" => node.location.start_column,
                                   "kind" => "schema_constraint", "name" => name)
          elsif %w[check_constraint add_check_constraint].include?(name)
            emit_rule_candidate(file: file, node: node, kind: "db_constraint", symbol: name,
                                pattern: "db_constraint", construct: "schema_declaration")
            add_coverage_construct("scope_lazy_sql_null_db_constraint", file,
                                   "line" => node.location.start_line, "column" => node.location.start_column,
                                   "kind" => "schema_constraint", "name" => name)
          end
        end
      end

      def scan_sql_constraints(source, file)
        source.each_line.with_index(1) do |line, index|
          keyword = if line.match?(/\bCHECK\b/i)
                      "CHECK"
                    elsif line.match?(/\bUNIQUE\b/i)
                      "UNIQUE"
                    elsif line.match?(/\bFOREIGN\s+KEY\b/i)
                      "FOREIGN KEY"
                    elsif line.match?(/\bNOT\s+NULL\b/i)
                      "NOT NULL"
                    end
          next unless keyword

          location = AltLocation.new(index, 0, index, line.rstrip.length)
          emit_rule_candidate(
            file: file, node: nil, location: location, kind: "db_constraint", symbol: keyword,
            pattern: "db_constraint", construct: "sql_constraint"
          )
          add_coverage_construct("scope_lazy_sql_null_db_constraint", file,
                                 "line" => index, "column" => 0,
                                 "kind" => "sql_constraint", "name" => keyword)
        end
      end

      def walk_ast_simple(node, &block)
        return unless node

        block.call(node)
        node.compact_child_nodes.each { |child| walk_ast_simple(child, &block) } if node.respond_to?(:compact_child_nodes)
      end

      def service_owner?(receiver)
        !receiver.empty? && receiver.match?(/Service\z/)
      end

      def model_owner?(_receiver)
        false
      end

      def emit_rule_candidate(file:, node:, kind:, symbol:, pattern:, construct:, status: "extracted", owner: nil, location: nil)
        loc = location || (node ? node.location : nil)
        draft_id = "#{file['path']}:#{loc ? loc.start_line : 1}:#{kind}:#{symbol}"
        draft = {
          "draft_id" => draft_id,
          "path" => file["path"],
          "kind" => kind,
          "status" => status,
          "symbol" => symbol.to_s,
          "owner" => owner.to_s.empty? ? nil : owner.to_s,
          "pattern" => pattern,
          "construct" => construct,
          "source" => source_for(file, loc),
          "line_for_sort" => loc ? loc.start_line : 1
        }
        @rule_drafts << draft unless @rule_drafts.any? { |row| row["draft_id"] == draft_id }
        draft
      end

      def source_for(file, location)
        source = @file_sources[file["path"]].to_s
        snippet = if location && source && location.respond_to?(:start_offset) && location.start_offset && location.end_offset
                    source[location.start_offset...location.end_offset].to_s
                  else
                    ""
                  end
        {
          "path" => file["path"],
          "line" => location ? location.start_line : 1,
          "column" => location && location.respond_to?(:start_column) ? location.start_column : 0,
          "end_line" => location && location.respond_to?(:end_line) ? location.end_line : (location ? location.start_line : 1),
          "end_column" => location && location.respond_to?(:end_column) ? location.end_column : 0,
          "sha256" => file["sha256"],
          "snippet" => snippet.gsub(/\s+/, " ").strip[0, 240]
        }
      end

      def assign_rule_ids
        sorted = @rule_drafts.sort_by do |draft|
          [draft["path"], draft["line_for_sort"], draft["kind"], draft["symbol"], draft["construct"]]
        end
        id_by_draft = {}
        sorted.each_with_index do |draft, index|
          id = format("EX-%04d", index + 1)
          draft["draft_id_assigned"] = id
          id_by_draft[draft["draft_id"]] = id
        end
        @rules = sorted.map do |draft|
          rule = draft.reject { |key, _| %w[draft_id line_for_sort].include?(key) }
          rule["id"] = id_by_draft.fetch(draft["draft_id"])
          rule
        end
        @rules_by_id = @rules.to_h { |rule| [rule.fetch("id"), rule] }
        @dynamic_refs.each { |item| item["rule_id"] = id_by_draft[item["rule_id"]] if id_by_draft[item["rule_id"]] }
        @draft_id_by_source = id_by_draft
      end

      def build_traceability
        predicates = @predicate_occurrences.map do |row|
          row.merge("normalized_expression" => "#{row['lhs']} #{row['operator']} #{row['rhs']}".strip.gsub(/\s+/, " "))
        end
        duplicates = []
        predicates.group_by { |row| row["normalized_expression"] }.each do |expression, group|
          next unless group.length > 1 && !expression.empty?

          duplicates << {
            "id" => "GAP198-DUP-#{duplicates.length + 1}",
            "normalized_expression" => expression,
            "status" => "candidate_requires_review",
            "source" => "gap_198_static_predicate_index",
            "sites" => group.map { |row| predicate_site(row) }
          }
        end
        contradictions = []
        predicates.group_by { |row| [row["lhs"], row["operator"]] }.each do |(lhs, operator), group|
          rhs_values = group.map { |row| row["rhs"] }.uniq
          next unless rhs_values.length > 1
          next unless %w[<= < >= >].include?(operator)
          next unless rhs_values.all? { |value| value.match?(/\A-?\d+\z/) }

          numeric = rhs_values.map(&:to_i)
          witness_value = case operator
                          when "<=" then numeric.min + 1
                          when "<" then numeric.min
                          when ">=" then numeric.max - 1
                          when ">" then numeric.max
                          end
          witness = if lhs.match?(/\A[A-Za-z_][A-Za-z0-9_]*\z/)
                      { lhs => witness_value }
                    else
                      { lhs => witness_value }
                    end
          contradictions << {
            "id" => "GAP198-CONFLICT-#{contradictions.length + 1}",
            "status" => "candidate_requires_review",
            "source" => "gap_198_static_predicate_index",
            "expressions" => group.map do |row|
              predicate_site(row).merge("expression" => row["expression"])
            end,
            "witness" => witness,
            "reason" => "same left-hand expression and comparison operator have different constant bounds on the static source"
          }
        end

        test_observations = Array(@business_inventory&.fetch("sites", [])).select { |site| site["category"] == "test" }.map do |site|
          {
            "site_id" => site["site_id"], "rule_id" => site["rule_id"],
            "construct" => site["construct"], "test_role" => site["test_role"],
            "source" => site["source"],
            "warning" => Array(site.dig("identification", "warnings")).first
          }
        end
        source_index = Hash.new { |hash, key| hash[key] = { "rule_ids" => [], "callback_macros" => [], "destinations" => [] } }
        @rules.each do |rule|
          entry = source_index[rule.dig("source", "path")]
          entry["rule_ids"] << rule["id"] unless entry["rule_ids"].include?(rule["id"])
        end
        edges = [] # built later; source index destinations filled after graph
        @traceability = {
          "status" => "static_trace_collected",
          "execution_trace" => {
            "status" => "not_run",
            "reason" => "read-only static analysis does not load or execute target Ruby; runtime trace is not claimed"
          },
          "predicate_occurrences" => predicates.map { |row| predicate_site(row).merge("expression" => row["expression"]) },
          "predicate_duplicates" => duplicates,
          "predicate_contradictions" => contradictions,
          "business_rule_inventory_duplicates" => Array(@business_inventory&.dig("analysis", "duplicates")),
          "business_rule_inventory_contradictions" => Array(@business_inventory&.dig("analysis", "contradictions")),
          "business_rule_inventory_unconfirmed" => Array(@business_inventory&.dig("analysis", "unconfirmed")),
          "business_rule_inventory_dynamic_calls" => Array(@business_inventory&.dig("analysis", "dynamic_calls")),
          "business_rule_inventory_dependencies" => Array(@business_inventory&.fetch("dependencies", [])),
          "test_observations" => test_observations,
          "source_index" => source_index,
          "reused_modules" => {
            "read_only_inventory" => "RailsFormal::ReadOnlyInventory",
            "business_rule_inventory" => "RailsFormal::BusinessRuleInventory"
          }
        }
        @source_index = source_index
      end

      def predicate_site(row)
        {
          "path" => row["path"], "line" => row["line"], "column" => row["column"],
          "sha256" => row["sha256"], "snippet" => row["snippet"]
        }
      end

      def build_leak_patterns
        callback_declarations = Array(@inventory.dig("inventory", "categories", "callback", "declarations"))
        callback_items = callback_declarations.map do |declaration|
          {
            "path" => declaration["path"], "line" => declaration["line"],
            "column" => declaration["column"], "macro" => declaration["macro"],
            "target" => declaration["target"], "sha256" => declaration["source_sha256"],
            "status" => declaration["status"] == "analyzed" ? "analyzed" : "dynamic"
          }
        end

        concern_items = @concern_definition_items.map do |item|
          {
            "path" => item["path"], "line" => item["line"], "kind" => "concern_definition",
            "name" => item["symbol"], "status" => item["status"]
          }
        end
        @concern_include_refs.each do |ref|
          target_paths = @class_files[ref["target"]]
          concern_path = target_paths.find { |path| concern_file?(path) }
          concern_items << {
            "path" => ref["path"], "line" => ref["line"], "kind" => "concern_include",
            "name" => ref["target"], "target_path" => concern_path,
            "status" => concern_path ? "analyzed" : "unresolved"
          }
        end

        scope_items = @scope_items.map do |item|
          item.merge("status" => item["status"] == "analyzed" ? "analyzed" : "dynamic")
        end

        service_files = Array(@inventory.dig("inventory", "categories", "service", "files"))
        service_items = service_files.map do |entry|
          methods = @symbols.select { |symbol| symbol["path"] == entry["path"] }.map { |symbol| symbol["symbol"] }.uniq
          status = case entry["status"]
                   when "analyzed" then "analyzed"
                   when "dynamic" then "dynamic"
                   when "unparsed" then "unresolved"
                   else "unresolved"
                   end
          {
            "path" => entry["path"], "line" => 1, "sha256" => entry["sha256"],
            "methods" => methods, "status" => status
          }
        end

        delegation_items = @delegation_refs.map do |ref|
          target_paths = policy_target_paths(ref["receiver"])
          resolved = target_paths.any? && @symbols.any? { |symbol|
            symbol["symbol"] == ref["name"] && target_paths.include?(symbol["path"])
          }
          ref.merge("status" => resolved ? "resolved" : "unresolved", "target_paths" => target_paths)
        end

        dynamic_items = @dynamic_refs.map do |ref|
          {
            "path" => ref["path"], "line" => ref["line"], "column" => ref["column"],
            "call" => ref["call"], "receiver" => ref["receiver"],
            "rule_id" => ref["rule_id"], "status" => "dynamic_unresolved",
            "source" => ref["source"]
          }
        end

        {
          "callbacks" => leak_entry(callback_items),
          "concerns" => leak_entry(concern_items),
          "scopes" => leak_entry(scope_items),
          "service_objects" => leak_entry(service_items),
          "policy_delegation" => leak_entry(delegation_items),
          "dynamic_dispatch" => leak_entry(dynamic_items)
        }
      end

      def leak_entry(items)
        analyzed = items.count { |item| %w[analyzed resolved].include?(item["status"]) }
        dynamic = items.count { |item| item["status"] == "dynamic" }
        unresolved = items.count { |item| !%w[analyzed resolved dynamic].include?(item["status"]) }
        total = analyzed + dynamic + unresolved
        {
          "detected" => total.positive?,
          "status" => total.zero? ? "not_detected" : (dynamic.positive? || unresolved.positive? ? "incomplete" : "detected"),
          "denominator" => {
            "total" => total, "analyzed" => analyzed, "dynamic" => dynamic,
            "unresolved" => unresolved, "balanced" => total == items.length
          },
          "items" => items
        }
      end

      def policy_target_paths(receiver)
        return [] if receiver.to_s.empty?

        paths = @class_files[receiver] || []
        return paths unless paths.empty?

        @class_files.each do |name, file_paths|
          return file_paths if name.split("::").last == receiver
        end
        []
      end

      def build_coverage
        areas = COVERAGE_AREAS.to_h do |area|
          constructs = @coverage_constructs[area].uniq.sort_by { |row| [row["path"], row["line"], row["kind"], row["name"]] }
          regions = @coverage_unparsed[area].uniq.sort_by { |row| row["path"] }
          analyzed = constructs.count { |row| row["status"] == "analyzed" }
          dynamic = constructs.count { |row| row["status"] == "dynamic" }
          unsupported = constructs.count { |row| row["status"] == "unsupported" }
          unparsed = regions.length + constructs.count { |row| row["status"] == "unparsed" }
          total = analyzed + dynamic + unsupported + unparsed
          status = if unparsed.positive? || dynamic.positive? || unsupported.positive?
                     "incomplete"
                   elsif constructs.empty?
                     "no_constructs_observed"
                   else
                     "covered"
                   end
          [area, {
            "status" => status,
            "denominator" => {
              "total" => total, "analyzed" => analyzed, "dynamic" => dynamic,
              "unsupported" => unsupported, "unparsed" => unparsed,
              "balanced" => total == constructs.length + regions.length
            },
            "constructs" => constructs,
            "unparsed_regions" => regions,
            "display" => "total=#{total} analyzed=#{analyzed} dynamic=#{dynamic} unsupported=#{unsupported} unparsed=#{unparsed}"
          }]
        end
        {
          "definition" => "Per-area denominators count static constructs plus unparsed relevant regions; no construct outside the declared areas is silently promoted to analyzed.",
          "areas" => areas,
          "unparsed_region_count" => @all_unparsed.length,
          "unparsed_regions" => @all_unparsed.sort_by { |row| row["path"] },
          "display" => COVERAGE_AREAS.map { |area| "#{area}[#{areas[area]['display']}]" }.join("; ")
        }
      end

      def build_dependency_graph
        nodes = []
        file_nodes_by_path = {}
        @files.each do |file|
          kind = file_node_kind(file["path"], file["category"])
          next if %w[route config lockfile rbs].include?(kind) && !%w[external_contract].include?(kind) && file["category"] == "config"
          node = {
            "id" => "file:#{file['path']}", "kind" => kind, "path" => file["path"],
            "symbol" => nil, "line" => 1, "end_line" => [file["line_count"], 1].max,
            "sha256" => file["sha256"], "status" => file["status"],
            "rule_ids" => @rules.select { |rule| rule.dig("source", "path") == file["path"] }.map { |rule| rule["id"] }
          }
          nodes << node
          file_nodes_by_path[file["path"]] = node
        end

        symbol_nodes_by_id = {}
        @symbols.each do |symbol|
          node = {
            "id" => symbol["id"], "kind" => symbol["kind"], "path" => symbol["path"],
            "symbol" => symbol["symbol"], "owner" => symbol["owner"],
            "singleton" => symbol["singleton"], "line" => symbol["line"],
            "end_line" => symbol["end_line"], "sha256" => @file_by_path.dig(symbol["path"], "sha256"),
            "status" => symbol["status"],
            "rule_ids" => @rules.select do |rule|
              rule.dig("source", "path") == symbol["path"] &&
                rule.dig("source", "line").to_i >= symbol["line"].to_i &&
                rule.dig("source", "line").to_i <= symbol["end_line"].to_i
            end.map { |rule| rule["id"] }
          }
          nodes << node
          symbol_nodes_by_id[node["id"]] = node
        end

        extra_nodes = {}
        extra_nodes_by_id = {}
        add_extra = lambda do |node|
          extra_nodes_by_id[node["id"]] = node unless extra_nodes_by_id.key?(node["id"])
          node
        end

        @rules.select { |rule| rule["kind"] == "dynamic_dispatch" }.each do |rule|
          add_extra.call({
            "id" => "dynamic:#{rule.dig('source', 'path')}:#{rule.dig('source', 'line')}:#{rule['symbol']}",
            "kind" => "dynamic_dispatch", "path" => rule.dig("source", "path"),
            "symbol" => rule["symbol"], "line" => rule.dig("source", "line"),
            "end_line" => rule.dig("source", "end_line"), "sha256" => rule.dig("source", "sha256"),
            "status" => "dynamic_unresolved", "rule_ids" => [rule["id"]]
          })
        end

        @rules.select { |rule| rule["kind"] == "callback" }.each do |rule|
          add_extra.call({
            "id" => "callback:#{rule.dig('source', 'path')}:#{rule.dig('source', 'line')}:#{rule['symbol']}",
            "kind" => "callback", "path" => rule.dig("source", "path"),
            "symbol" => rule["symbol"], "line" => rule.dig("source", "line"),
            "end_line" => rule.dig("source", "end_line"), "sha256" => rule.dig("source", "sha256"),
            "status" => rule["status"], "rule_ids" => [rule["id"]]
          })
        end

        @external_refs.each do |ref|
          rule = @rules.find do |candidate|
            candidate["kind"] == "external_contract" && candidate.dig("source", "path") == ref["path"] &&
              candidate.dig("source", "line") == ref["line"]
          end
          add_extra.call({
            "id" => "external:#{ref['receiver']}.#{ref['name']}", "kind" => "external_contract",
            "path" => nil, "symbol" => "#{ref['receiver']}.#{ref['name']}",
            "line" => 1, "end_line" => 1, "sha256" => nil,
            "status" => "external_boundary", "rule_ids" => rule ? [rule["id"]] : []
          })
        end

        edges = []
        add_edge = lambda do |from, to, kind, status, rule_ids = []|
          next if from.to_s.empty? || to.to_s.empty?
          key = [from, to, kind]
          existing = edges.find { |edge| [edge["from"], edge["to"], edge["kind"]] == key }
          if existing
            existing["rule_ids"] = (existing["rule_ids"] + Array(rule_ids)).uniq
          else
            edges << {
              "from" => from, "to" => to, "kind" => kind,
              "status" => status, "rule_ids" => Array(rule_ids).uniq
            }
          end
        end

        # Callback macro -> method definition.
        @rules.select { |rule| rule["kind"] == "callback" }.each do |rule|
          path = rule.dig("source", "path")
          line = rule.dig("source", "line")
          ref = @callback_refs.find { |row| row["path"] == path && row["line"] == line }
          next unless ref

          target = ref["target"]
          target_symbols = @symbols.select { |symbol| symbol["symbol"] == target }
          target_symbol = target_symbols.find { |symbol| symbol["path"] == path } || target_symbols.first
          from_id = "callback:#{path}:#{line}:#{rule['symbol']}"
          if target_symbol
            add_edge.call(from_id, target_symbol["id"], "callback_invokes", "resolved_static", [rule["id"]])
          else
            placeholder = add_extra.call({
              "id" => "unresolved:callback:#{target}", "kind" => "unresolved_target",
              "path" => nil, "symbol" => target.to_s, "line" => 1, "end_line" => 1,
              "sha256" => nil, "status" => "unresolved", "rule_ids" => [rule["id"]]
            })
            add_edge.call(from_id, placeholder["id"], "callback_invokes", "unresolved", [rule["id"]])
          end
        end

        # Policy delegation refs.
        @delegation_refs.each do |ref|
          target_paths = policy_target_paths(ref["receiver"])
          target_symbol = @symbols.find do |symbol|
            target_paths.include?(symbol["path"]) && symbol["symbol"] == ref["name"]
          end
          from_id = ref["from_node_id"] || "file:#{ref['path']}"
          if target_symbol
            add_edge.call(from_id, target_symbol["id"], "policy_delegation", "resolved_static")
          else
            placeholder = add_extra.call({
              "id" => "unresolved:policy:#{ref['receiver']}.#{ref['name']}",
              "kind" => "unresolved_target", "path" => nil,
              "symbol" => "#{ref['receiver']}.#{ref['name']}", "line" => 1, "end_line" => 1,
              "sha256" => nil, "status" => "unresolved", "rule_ids" => []
            })
            add_edge.call(from_id, placeholder["id"], "policy_delegation", "unresolved")
          end
        end

        # Service object calls.
        @service_refs.each do |ref|
          target_paths = policy_target_paths(ref["receiver"])
          target_symbol = @symbols.find do |symbol|
            target_paths.include?(symbol["path"]) && symbol["symbol"] == ref["name"]
          end
          from_id = ref["from_node_id"] || "file:#{ref['path']}"
          if target_symbol
            add_edge.call(from_id, target_symbol["id"], "service_call", "resolved_static")
          else
            placeholder = add_extra.call({
              "id" => "unresolved:service:#{ref['receiver']}.#{ref['name']}",
              "kind" => "unresolved_target", "path" => nil,
              "symbol" => "#{ref['receiver']}.#{ref['name']}", "line" => 1, "end_line" => 1,
              "sha256" => nil, "status" => "unresolved", "rule_ids" => []
            })
            add_edge.call(from_id, placeholder["id"], "service_call", "unresolved")
          end
        end

        # Model class references (only statically known model classes).
        @model_refs.each do |ref|
          next unless @class_files.key?(ref["receiver"])

          target_paths = @class_files[ref["receiver"]]
          model_path = target_paths.find { |path| path.start_with?("app/models/") && !path.include?("/concerns/") }
          next unless model_path && file_nodes_by_path[model_path]

          from_id = ref["from_node_id"] || "file:#{ref['path']}"
          add_edge.call(from_id, file_nodes_by_path[model_path]["id"], "model_reference", "resolved_static")
        end

        # Concern includes.
        @concern_include_refs.each do |ref|
          target_paths = @class_files[ref["target"]]
          concern_path = target_paths.find { |path| concern_file?(path) }
          from_id = ref["from_node_id"] || "file:#{ref['path']}"
          if concern_path && file_nodes_by_path[concern_path]
            add_edge.call(from_id, file_nodes_by_path[concern_path]["id"], "includes_concern", "resolved_static")
          elsif @files.any? { |file| concern_file?(file["path"]) }
            placeholder = add_extra.call({
              "id" => "unresolved:concern:#{ref['target']}", "kind" => "unresolved_target",
              "path" => nil, "symbol" => ref["target"], "line" => 1, "end_line" => 1,
              "sha256" => nil, "status" => "unresolved", "rule_ids" => []
            })
            add_edge.call(from_id, placeholder["id"], "includes_concern", "unresolved")
          end
        end

        # External contract calls.
        @external_refs.each do |ref|
          rule = @rules.find do |candidate|
            candidate["kind"] == "external_contract" && candidate.dig("source", "path") == ref["path"] &&
              candidate.dig("source", "line") == ref["line"]
          end
          node_id = "external:#{ref['receiver']}.#{ref['name']}"
          add_extra.call({
            "id" => node_id, "kind" => "external_contract", "path" => nil,
            "symbol" => "#{ref['receiver']}.#{ref['name']}", "line" => 1, "end_line" => 1,
            "sha256" => nil, "status" => "external_boundary",
            "rule_ids" => rule ? [rule["id"]] : []
          })
          from_id = ref["from_node_id"] || "file:#{ref['path']}"
          add_edge.call(from_id, node_id, "external_contract_call", "external_boundary",
                        rule ? [rule["id"]] : [])
        end

        # Dynamic dispatch edges.
        @dynamic_refs.each do |ref|
          rule = @rules.find { |candidate| candidate["id"] == ref["rule_id"] }
          next unless rule

          node_id = "dynamic:#{ref['path']}:#{ref['line']}:#{ref['call']}"
          from_id = symbol_nodes_by_id.values.find do |symbol|
            symbol["path"] == ref["path"] && symbol["line"].to_i <= ref["line"].to_i &&
              symbol["end_line"].to_i >= ref["line"].to_i
          end&.fetch("id") || "file:#{ref['path']}"
          add_edge.call(from_id, node_id, "dynamic_dispatch", "dynamic_unresolved", [rule["id"]])
        end

        # Model -> migration dependency inferred from table name references.
        @class_files.each do |class_name, paths|
          model_path = paths.find { |path| path.start_with?("app/models/") && !path.include?("/concerns/") }
          next unless model_path

          table = table_name_for(class_name)
          next if table.empty?

          migration_nodes = @files.select { |file| file["category"] == "migration" }.filter_map do |file|
            source = @file_sources[file["path"]].to_s
            next unless source.match?(/(?<![A-Za-z0-9_])#{Regexp.escape(table)}(?![A-Za-z0-9_])/)

            file_nodes_by_path[file["path"]]
          end
          migration_nodes.compact.uniq { |node| node["id"] }.each do |migration_node|
            add_edge.call("file:#{model_path}", migration_node["id"], "migration_schema_dependency", "resolved_static")
          end
          schema_nodes = @files.select { |file| file["category"] == "schema" }.filter_map do |file|
            source = @file_sources[file["path"]].to_s
            next unless source.match?(/(?<![A-Za-z0-9_])#{Regexp.escape(table)}(?![A-Za-z0-9_])/)

            file_nodes_by_path[file["path"]]
          end
          schema_nodes.compact.uniq { |node| node["id"] }.each do |schema_node|
            add_edge.call("file:#{model_path}", schema_node["id"], "schema_dependency", "resolved_static")
          end
        end

        all_extra = extra_nodes_by_id.values.sort_by { |node| node["id"] }
        all_nodes = (nodes + all_extra).sort_by { |node| node["id"] }
        # Deduplicate any placeholder that duplicates an existing node id.
        all_nodes = all_nodes.uniq { |node| node["id"] }
        edges = edges.sort_by { |edge| [edge["from"], edge["to"], edge["kind"]] }
        edges.each_with_index { |edge, index| edge["id"] = format("EDGE-%04d", index + 1) }
        node_ids = all_nodes.map { |node| node["id"] }
        edges.select! { |edge| node_ids.include?(edge["from"]) && node_ids.include?(edge["to"]) }

        cycles = detect_cycles(all_nodes, edges)
        counts = {
          "nodes" => all_nodes.length,
          "edges" => edges.length,
          "by_node_kind" => all_nodes.group_by { |node| node["kind"] }.transform_values(&:length).sort.to_h,
          "by_edge_kind" => edges.group_by { |edge| edge["kind"] }.transform_values(&:length).sort.to_h,
          "unresolved_edges" => edges.count { |edge| %w[unresolved dynamic_unresolved].include?(edge["status"]) },
          "cycles" => cycles.length
        }
        @source_index.each do |path, entry|
          entry["destinations"] = edges.select { |edge| edge["from"] == "file:#{path}" || edge["from"].to_s.start_with?("symbol:#{path}:") }
                                         .map { |edge| { "to" => edge["to"], "kind" => edge["kind"], "status" => edge["status"] } }
                                         .uniq
        end
        {
          "schema_version" => 1,
          "nodes" => all_nodes,
          "edges" => edges,
          "counts" => counts,
          "cycles" => cycles,
          "unresolved_edges" => edges.select { |edge| %w[unresolved dynamic_unresolved].include?(edge["status"]) },
          "status" => counts["unresolved_edges"].positive? || cycles.any? ? "incomplete_with_unresolved_dependencies" : "complete"
        }
      end

      def detect_cycles(nodes, edges)
        adjacency = Hash.new { |hash, key| hash[key] = [] }
        edges.each { |edge| adjacency[edge["from"]] << edge["to"] }
        color = {}
        cycles = []
        nodes.each do |node|
          id = node.is_a?(Hash) ? node["id"] : node
          dfs_cycle(id, adjacency, color, [], cycles)
        end
        cycles.uniq
      end

      def dfs_cycle(id, adjacency, color, stack, cycles)
        return if color[id] == :black

        if color[id] == :gray
          index = stack.index(id) || 0
          cycles << (stack[index..] + [id])
          return
        end
        color[id] = :gray
        stack.push(id)
        adjacency[id].each { |next_id| dfs_cycle(next_id, adjacency, color, stack, cycles) }
        stack.pop
        color[id] = :black
      end

      def file_node_kind(path, category)
        return "concern" if concern_file?(path)
        return "model" if category == "model"
        return "policy" if category == "policy"
        return "service" if category == "service"
        return "callback" if category == "callback"
        return "migration" if category == "migration"
        return "schema" if category == "schema"
        return "controller" if category == "controller"
        return "job" if category == "job"
        return "spec" if category == "spec"
        return "route" if category == "route"
        return "external_contract" if %w[lockfile rbs config].include?(category)
        "other"
      end

      def table_name_for(class_name)
        base = class_name.to_s.split("::").last
        return "" if base.empty?

        base.gsub(/([a-z0-9])([A-Z])/, '\1_\2').downcase + "s"
      end

      def literal_argument(node)
        args = call_arguments(node)
        first = args.first
        return nil unless first

        value = literal_value(first)
        value && value.to_s
      end

      def literal_value(node)
        case node
        when Prism::SymbolNode
          value = node.respond_to?(:unescaped) ? node.unescaped.to_s : node.slice.to_s
          value.sub(/\A:/, "")
        when Prism::StringNode
          value = node.respond_to?(:unescaped) ? node.unescaped.to_s : node.slice.to_s
          value.gsub(/\A["']|["']\z/, "")
        else
          nil
        end
      end

      def call_arguments(node)
        return [] unless node.respond_to?(:arguments) && node.arguments

        if node.arguments.respond_to?(:arguments)
          Array(node.arguments.arguments)
        else
          Array(node.arguments)
        end
      end

      def constant_path_name(node)
        return "" unless node

        if node.is_a?(Prism::ConstantReadNode) && node.respond_to?(:name)
          node.name.to_s
        elsif node.is_a?(Prism::ConstantPathNode)
          node.slice.to_s.sub(/\A::/, "")
        elsif node.respond_to?(:slice)
          node.slice.to_s.sub(/\A::/, "")
        else
          ""
        end
      rescue StandardError
        ""
      end

      def business_summary
        return {
          "module" => "RailsFormal::BusinessRuleInventory",
          "status" => "unavailable",
          "error" => @business_error
        } unless @business_inventory

        {
          "module" => "RailsFormal::BusinessRuleInventory",
          "kind" => @business_inventory["kind"],
          "status" => @business_inventory["status"],
          "input_manifest_sha256" => @business_inventory["input_manifest_sha256"],
          "rules" => Array(@business_inventory["rules"]).map do |rule|
            { "id" => rule["id"], "kind" => rule["kind"], "site_count" => rule["site_count"] }
          end,
          "site_count" => Array(@business_inventory["sites"]).length,
          "denominators" => @business_inventory.dig("scan", "denominators"),
          "duplicates" => Array(@business_inventory.dig("analysis", "duplicates")),
          "contradictions" => Array(@business_inventory.dig("analysis", "contradictions")),
          "dynamic_calls" => Array(@business_inventory.dig("analysis", "dynamic_calls")),
          "unresolved_references" => Array(@business_inventory.dig("analysis", "unresolved_references")),
          "misidentifications" => Array(@business_inventory.dig("analysis", "misidentifications")),
          "dependencies" => Array(@business_inventory["dependencies"]),
          "governance" => @business_inventory["governance"]
        }
      end

      def build_document(leak_patterns, coverage, graph)
        inventory_denominators = @inventory["denominators"]
        unparsed_any = coverage["unparsed_region_count"].positive?
        dynamic_any = leak_patterns["dynamic_dispatch"]["denominator"]["total"].positive?
        unresolved_any = graph["counts"]["unresolved_edges"].positive?
        status = unparsed_any || dynamic_any || unresolved_any ? "incomplete" : "complete"
        reasons = []
        reasons << "unparsed_regions_present" if unparsed_any
        reasons << "dynamic_dispatch_unresolved_present" if dynamic_any
        reasons << "dependency_unresolved_present" if unresolved_any
        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => EXTRACTION_KIND,
          "issue_id" => ISSUE_ID,
          "work_ids" => WORK_IDS.dup,
          "mode" => "static_read_only",
          "status" => status,
          "reason" => status == "complete" ? "static extraction completed with explicit denominators and no unparsed/dynamic regions" : "static extraction is incomplete: #{reasons.join(', ')}",
          "gaps" => reasons,
          "tool" => {
            "name" => EXTRACTION_KIND,
            "version" => VERSION,
            "ruby_version" => RUBY_VERSION,
            "prism_version" => Prism::VERSION,
            "llm_used" => false,
            "target_ruby_executed" => false
          },
          "reuse" => {
            "read_only_inventory" => {
              "module" => "RailsFormal::ReadOnlyInventory",
              "kind" => @inventory["kind"],
              "status" => @inventory["status"],
              "version" => @inventory.dig("tool", "version"),
              "input_manifest_sha256" => @inventory["input_manifest_sha256"],
              "denominators" => inventory_denominators,
              "repository" => @inventory["repository"],
              "safety" => @inventory["safety"]
            },
            "business_rule_inventory" => business_summary
          },
          "extracted_rules" => @rules,
          "leak_patterns" => leak_patterns,
          "coverage" => coverage,
          "unparsed_regions" => coverage["unparsed_regions"],
          "dependency_graph" => graph,
          "traceability" => @traceability,
          "execution_trace" => @traceability["execution_trace"],
          "limitations" => [
            "Static AST scan only; target Ruby code is never loaded or executed.",
            "Execution trace was not collected; call/data-flow provenance is static and bounded to parsed source.",
            "Dynamic dispatch, unparsed files and unresolved dependencies remain explicit and are never promoted to extracted rules.",
            "Extracted rules are descriptive candidates, not an approved normative specification."
          ]
        }
      end

      class AltLocation
        attr_reader :start_line, :end_line, :start_column, :end_column

        def initialize(line, column, end_line, end_column)
          @start_line = line
          @start_column = column
          @end_line = end_line
          @end_column = end_column
        end
      end
    end

    # ---- Independent ground-truth validation and one-to-one adjudication -----------------

    def validate_ground_truth!(document)
      raise InvalidInput, "ground truth must be an object" unless document.is_a?(Hash)
      raise InvalidInput, "unsupported ground-truth schema_version" unless document["schema_version"] == SCHEMA_VERSION
      raise InvalidInput, "ground-truth kind is invalid" unless document["kind"] == GROUND_TRUTH_KIND
      app = document["application"]
      raise InvalidInput, "ground truth application.id is required" unless app.is_a?(Hash) && app["id"].is_a?(String) && !app["id"].strip.empty?
      provenance = document["provenance"]
      unless provenance.is_a?(Hash) && provenance["derived_from_extractor"] == false
        raise InvalidInput, "ground truth must be independently authored and derived_from_extractor must be false"
      end
      raise InvalidInput, "ground truth provenance.method is required" unless provenance["method"].is_a?(String) && !provenance["method"].strip.empty?
      rules = document["rules"]
      raise InvalidInput, "ground truth rules must be a nonempty array" unless rules.is_a?(Array) && !rules.empty?
      ids = rules.map { |rule| rule["id"] }
      raise InvalidInput, "ground-truth rule ids must be unique" unless ids.uniq == ids
      rules.each do |rule|
        raise InvalidInput, "ground-truth rule id must be nonempty" unless rule["id"].is_a?(String) && !rule["id"].strip.empty?
        raise InvalidInput, "ground-truth rule kind is invalid: #{rule['kind'].inspect}" unless RULE_KINDS.include?(rule["kind"])
        raise InvalidInput, "ground-truth rule statement is required" unless rule["statement"].is_a?(String) && !rule["statement"].strip.empty?
        source = rule["source"]
        raise InvalidInput, "ground-truth rule source is required" unless source.is_a?(Hash)
        raise InvalidInput, "ground-truth source path must be relative" unless relative_path?(source["path"])
        raise InvalidInput, "ground-truth source line must be positive integer" unless source["line"].is_a?(Integer) && source["line"] >= 1
        if source.key?("end_line") && (!source["end_line"].is_a?(Integer) || source["end_line"] < source["line"])
          raise InvalidInput, "ground-truth source end_line is invalid"
        end
        if rule.key?("dependencies") && !rule["dependencies"].is_a?(Array)
          raise InvalidInput, "ground-truth dependencies must be an array"
        end
      end
      document
    end

    def evaluate(extraction, ground_truth)
      validate_extraction!(extraction)
      validate_ground_truth!(ground_truth)
      adjudications = adjudicate_rules(extraction.fetch("extracted_rules"), ground_truth.fetch("rules"))
      counts = count_verdicts(adjudications, extraction.fetch("extracted_rules").length, ground_truth.fetch("rules").length)
      metrics = build_metrics(counts, adjudications)
      leak_summary = summarize_leak_patterns(extraction)
      unparsed_count = Array(extraction["unparsed_regions"]).length
      unresolved_edges = Array(extraction.dig("dependency_graph", "unresolved_edges")).length
      missing_patterns = leak_summary.select { |_pattern, row| row["detected"] != true }.keys
      gaps = []
      gaps << "false_negatives_present" if counts["false_negative"].positive?
      gaps << "false_positives_present" if counts["false_positive"].positive?
      gaps << "partial_matches_present" if counts["partial_match"].positive?
      gaps << "undetermined_extractions_present" if counts["undetermined"].positive?
      gaps << "unparsed_regions_present" if unparsed_count.positive?
      gaps << "unresolved_dependencies_present" if unresolved_edges.positive?
      missing_patterns.each { |pattern| gaps << "required_leak_pattern_not_detected:#{pattern}" }
      discrepancy = counts["false_negative"].positive? || counts["false_positive"].positive? || counts["partial_match"].positive?
      status = if discrepancy
                 "divergence_detected"
               elsif counts["undetermined"].positive? || unparsed_count.positive? || unresolved_edges.positive? || missing_patterns.any?
                 "incomplete"
               else
                 "complete"
               end
      app_id = ground_truth.dig("application", "id")
      adjudication_summary = {
        "application_id" => app_id,
        "counts" => counts,
        "metrics" => metrics,
        "adjudications" => adjudications,
        "divergence" => divergence_view(adjudications),
        "status" => status,
        "gaps" => gaps
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => EVALUATION_KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "mode" => "static_read_only",
        "tool" => {
          "name" => EVALUATION_KIND, "version" => VERSION,
          "llm_used" => false, "target_ruby_executed" => false
        },
        "application" => ground_truth["application"],
        "ground_truth_provenance" => ground_truth["provenance"],
        "ground_truth_rule_count" => ground_truth.fetch("rules").length,
        "extracted_rule_count" => extraction.fetch("extracted_rules").length,
        "counts" => counts,
        "metrics" => metrics,
        "adjudications" => adjudications,
        "divergence" => divergence_view(adjudications),
        "leak_patterns" => leak_summary,
        "missing_required_leak_patterns" => missing_patterns,
        "coverage_unparsed_region_count" => unparsed_count,
        "unresolved_dependency_edge_count" => unresolved_edges,
        "applications" => { app_id => adjudication_summary },
        "gaps" => gaps,
        "status" => status,
        "reason" => if status == "complete"
                      "all independent ground-truth rules were matched one-to-one with no false positives, false negatives, partial or undetermined results"
                    elsif status == "divergence_detected"
                      "extraction diverges from independent ground truth: #{gaps.join(', ')}"
                    else
                      "extraction has unresolved or undetermined regions: #{gaps.join(', ')}"
                    end
      }
    end

    def ranges_overlap?(gt_source, ex_source)
      gt_end = gt_source["end_line"] || gt_source["line"]
      ex_end = ex_source["end_line"] || ex_source["line"]
      gt_source["line"].to_i <= ex_end.to_i && ex_source["line"].to_i <= gt_end.to_i
    end

    def symbol_matches?(gt_source, ex_rule)
      expected = gt_source["symbol"]
      return true if expected.nil? || expected.to_s.strip.empty?

      expected = expected.to_s
      actual = ex_rule["symbol"].to_s
      qualified = ex_rule["owner"].to_s.empty? ? actual : "#{ex_rule['owner']}.#{actual}"
      actual == expected || qualified == expected || qualified.end_with?(".#{expected}") || qualified.end_with?("##{expected}")
    end

    def full_rule_match?(gt_rule, ex_rule)
      return false unless ex_rule["status"] == "extracted"

      gt_source = gt_rule["source"]
      ex_source = ex_rule["source"]
      gt_rule["kind"] == ex_rule["kind"] &&
        gt_source["path"] == ex_source["path"] &&
        ranges_overlap?(gt_source, ex_source) &&
        symbol_matches?(gt_source, ex_rule)
    end

    def partial_rule_match?(gt_rule, ex_rule)
      return false unless ex_rule["status"] == "extracted"

      gt_source = gt_rule["source"]
      ex_source = ex_rule["source"]
      kind_equal = gt_rule["kind"] == ex_rule["kind"]
      path_equal = gt_source["path"] == ex_source["path"]
      line_equal = ranges_overlap?(gt_source, ex_source)
      symbol_equal = symbol_matches?(gt_source, ex_rule)
      kind_equal && (path_equal || symbol_equal || line_equal)
    end

    def undetermined_rule_match?(gt_rule, ex_rule)
      return false if ex_rule["status"] == "extracted"

      gt_rule["kind"] == ex_rule["kind"] &&
        gt_rule.dig("source", "path") == ex_rule.dig("source", "path") &&
        ranges_overlap?(gt_rule["source"], ex_rule["source"])
    end

    def adjudicate_rules(extracted_rules, ground_truth_rules)
      used_ex = {}
      used_gt = {}
      rows = []

      full_pairs = []
      ground_truth_rules.each_with_index do |gt, gi|
        extracted_rules.each_with_index do |ex, ei|
          full_pairs << [gi, ei] if full_rule_match?(gt, ex)
        end
      end
      full_pairs.sort_by! { |gi, ei| [gi, ei] }
      full_pairs.each do |gi, ei|
        next if used_gt[gi] || used_ex[ei]

        used_gt[gi] = true
        used_ex[ei] = true
        rows << adjudication_row(ground_truth_rules[gi], extracted_rules[ei], "true_positive", "tp",
                                 matched_fields(ground_truth_rules[gi], extracted_rules[ei]), [])
      end

      partial_pairs = []
      ground_truth_rules.each_with_index do |gt, gi|
        next if used_gt[gi]

        extracted_rules.each_with_index do |ex, ei|
          next if used_ex[ei]

          partial_pairs << [gi, ei] if partial_rule_match?(gt, ex)
        end
      end
      partial_pairs.sort_by! { |gi, ei| [gi, ei] }
      partial_pairs.each do |gi, ei|
        next if used_gt[gi] || used_ex[ei]

        used_gt[gi] = true
        used_ex[ei] = true
        gt = ground_truth_rules[gi]
        ex = extracted_rules[ei]
        mismatched = mismatched_fields(gt, ex)
        rows << adjudication_row(gt, ex, "partial_match", "partial_match",
                                 matched_fields(gt, ex), mismatched)
      end

      undetermined_pairs = []
      ground_truth_rules.each_with_index do |gt, gi|
        next if used_gt[gi]

        extracted_rules.each_with_index do |ex, ei|
          next if used_ex[ei]

          undetermined_pairs << [gi, ei] if undetermined_rule_match?(gt, ex)
        end
      end
      undetermined_pairs.sort_by! { |gi, ei| [gi, ei] }
      undetermined_pairs.each do |gi, ei|
        next if used_gt[gi] || used_ex[ei]

        used_gt[gi] = true
        used_ex[ei] = true
        gt = ground_truth_rules[gi]
        ex = extracted_rules[ei]
        rows << adjudication_row(gt, ex, "undetermined", "undetermined",
                                 matched_fields(gt, ex),
                                 ["extraction_status=#{ex['status']}"])
      end

      extracted_rules.each_with_index do |ex, ei|
        next if used_ex[ei]

        if ex["status"] == "extracted"
          rows << adjudication_row(nil, ex, "false_positive", "fp", [], ["no independent ground-truth rule matched this extracted rule"])
        else
          rows << adjudication_row(nil, ex, "undetermined", "undetermined", [], ["extraction_status=#{ex['status']}"])
        end
      end

      ground_truth_rules.each_with_index do |gt, gi|
        next if used_gt[gi]

        rows << adjudication_row(gt, nil, "false_negative", "fn", [], ["no extracted rule matched this independent ground-truth rule"])
      end

      rows
    end

    def matched_fields(gt, ex)
      fields = []
      fields << "kind" if gt["kind"] == ex["kind"]
      fields << "source_path" if gt.dig("source", "path") == ex.dig("source", "path")
      fields << "source_line" if ranges_overlap?(gt["source"], ex["source"])
      fields << "symbol" if symbol_matches?(gt["source"], ex)
      fields
    end

    def mismatched_fields(gt, ex)
      fields = []
      fields << "kind" unless gt["kind"] == ex["kind"]
      fields << "source_path" unless gt.dig("source", "path") == ex.dig("source", "path")
      fields << "source_line" unless ranges_overlap?(gt["source"], ex["source"])
      fields << "symbol" unless symbol_matches?(gt["source"], ex)
      fields
    end

    def adjudication_row(gt, ex, verdict, code, matched, mismatched)
      {
        "verdict" => verdict,
        "code" => code,
        "ground_truth_id" => gt && gt["id"],
        "extracted_id" => ex && ex["id"],
        "kind" => gt ? gt["kind"] : ex["kind"],
        "ground_truth_kind" => gt && gt["kind"],
        "extracted_kind" => ex && ex["kind"],
        "ground_truth_source" => gt && gt["source"],
        "extracted_source" => ex && ex["source"],
        "extracted_status" => ex && ex["status"],
        "matched_fields" => matched,
        "mismatched_fields" => mismatched,
        "reasons" => mismatched
      }
    end

    def count_verdicts(rows, extracted_total, ground_truth_total)
      tp = rows.count { |row| row["verdict"] == "true_positive" }
      fp = rows.count { |row| row["verdict"] == "false_positive" }
      fn = rows.count { |row| row["verdict"] == "false_negative" }
      partial = rows.count { |row| row["verdict"] == "partial_match" }
      undetermined = rows.count { |row| row["verdict"] == "undetermined" }
      {
        "true_positive" => tp, "false_positive" => fp, "false_negative" => fn,
        "partial_match" => partial, "undetermined" => undetermined,
        "tp" => tp, "fp" => fp, "fn" => fn,
        "ground_truth_total" => ground_truth_total,
        "extracted_total" => extracted_total,
        "adjudication_rows" => rows.length
      }
    end

    def build_metrics(counts, _rows)
      tp = counts["true_positive"]
      fp = counts["false_positive"]
      fn = counts["false_negative"]
      partial = counts["partial_match"]
      undetermined = counts["undetermined"]
      gt_total = counts["ground_truth_total"]
      ex_total = counts["extracted_total"]
      {
        "definition" => {
          "precision" => "true_positive / extracted_total; partial, false_positive and undetermined extractions are not successes and remain in the denominator",
          "recall" => "true_positive / ground_truth_total; partial, false_negative and undetermined ground-truth rules remain in the denominator",
          "partial_match" => "same kind and overlapping path/line/symbol but not all required fields agree; one-to-one adjudication consumes both entries",
          "undetermined" => "dynamic/unparsed/unsupported extraction or unresolved ground-truth match; never counted as true_positive"
        },
        "precision" => normalized_ratio(tp, ex_total),
        "recall" => normalized_ratio(tp, gt_total),
        "false_negative_rate" => normalized_ratio(fn, gt_total),
        "false_positive_rate" => normalized_ratio(fp, ex_total),
        "partial_match_rate" => normalized_ratio(partial, gt_total),
        "undetermined_rate" => normalized_ratio(undetermined, ex_total),
        "counts" => counts.dup,
        "denominators" => {
          "ground_truth_total" => gt_total,
          "extracted_total" => ex_total,
          "partial_match" => partial,
          "undetermined" => undetermined
        },
        "false_negatives" => counts["false_negative"],
        "false_positives" => counts["false_positive"]
      }
    end

    def divergence_view(rows)
      {
        "false_negatives" => rows.select { |row| row["verdict"] == "false_negative" },
        "false_positives" => rows.select { |row| row["verdict"] == "false_positive" },
        "partial_matches" => rows.select { |row| row["verdict"] == "partial_match" },
        "undetermined" => rows.select { |row| row["verdict"] == "undetermined" },
        "hidden" => false
      }
    end

    def summarize_leak_patterns(extraction)
      leak = extraction.fetch("leak_patterns")
      unparsed_by_pattern = {
        "callbacks" => extraction.dig("coverage", "areas", "validation_callback", "denominator", "unparsed").to_i,
        "concerns" => extraction.dig("coverage", "areas", "validation_callback", "denominator", "unparsed").to_i,
        "scopes" => extraction.dig("coverage", "areas", "scope_lazy_sql_null_db_constraint", "denominator", "unparsed").to_i,
        "service_objects" => extraction.dig("coverage", "areas", "validation_callback", "denominator", "unparsed").to_i,
        "policy_delegation" => extraction.dig("coverage", "areas", "authorization", "denominator", "unparsed").to_i,
        "dynamic_dispatch" => 0
      }
      LEAK_PATTERNS.to_h do |pattern|
        entry = leak.fetch(pattern)
        denominator = entry.fetch("denominator")
        [pattern, {
          "detected" => denominator["total"].to_i.positive?,
          "status" => entry["status"],
          "denominator" => denominator,
          "unparsed_relevant_regions" => unparsed_by_pattern.fetch(pattern, 0),
          "unresolved_count" => denominator["unresolved"].to_i,
          "dynamic_count" => denominator["dynamic"].to_i
        }]
      end
    end

    def inject_extraction(extraction, extra_rules: [], remove_rule_ids: [])
      copy = deep_copy(extraction)
      rules = copy.fetch("extracted_rules")
      remove_rule_ids = Array(remove_rule_ids)
      rules.reject! { |rule| remove_rule_ids.include?(rule["id"]) }
      Array(extra_rules).each_with_index do |rule, index|
        added = deep_copy(rule)
        added["id"] ||= format("EX-INJECT-%04d", index + 1)
        added["kind"] ||= "other"
        added["status"] ||= "extracted"
        added["symbol"] ||= "injected_rule"
        added["source"] ||= {
          "path" => "app/models/injected.rb", "line" => 1, "column" => 0,
          "end_line" => 1, "end_column" => 0, "sha256" => "0" * 64,
          "snippet" => "injected rule"
        }
        rules << added
      end
      copy
    end

    def inject_ground_truth(ground_truth, extra_rules: [], remove_rule_ids: [])
      copy = deep_copy(ground_truth)
      rules = copy.fetch("rules")
      remove_rule_ids = Array(remove_rule_ids)
      rules.reject! { |rule| remove_rule_ids.include?(rule["id"]) }
      Array(extra_rules).each_with_index do |rule, index|
        added = deep_copy(rule)
        added["id"] ||= format("GT-INJECT-%04d", index + 1)
        added["kind"] ||= "other"
        added["statement"] ||= "injected independent ground-truth rule"
        added["source"] ||= {
          "path" => "app/models/injected.rb", "line" => 1, "symbol" => "injected_rule"
        }
        rules << added
      end
      copy
    end

    # ---- Change-impact analysis over the dependency graph --------------------------------

    def impact_analysis(extraction, changed_paths:, baseline_extraction: nil)
      extraction = extraction["extraction"] if extraction.is_a?(Hash) && extraction["extraction"].is_a?(Hash)
      validate_extraction!(extraction)
      baseline_extraction = baseline_extraction["extraction"] if baseline_extraction.is_a?(Hash) && baseline_extraction["extraction"].is_a?(Hash)
      validate_extraction!(baseline_extraction) if baseline_extraction

      paths = Array(changed_paths).map(&:to_s)
      paths.each do |path|
        raise InvalidInput, "changed path must be repository relative: #{path.inspect}" unless relative_path?(path)
      end
      paths = paths.uniq
      graph = extraction.fetch("dependency_graph")
      nodes = graph.fetch("nodes")
      edges = graph.fetch("edges")
      rules_by_id = extraction.fetch("extracted_rules").to_h { |rule| [rule.fetch("id"), rule] }
      changed_nodes = nodes.select { |node| node["path"] && paths.include?(node["path"]) }
      mapped_paths = nodes.filter_map { |node| node["path"] }.uniq
      unmapped_paths = paths - mapped_paths
      changed_node_ids = changed_nodes.map { |node| node.fetch("id") }
      affected_node_ids = changed_node_ids.dup
      changed = true
      while changed
        changed = false
        edges.each do |edge|
          next unless affected_node_ids.include?(edge["to"])
          next if affected_node_ids.include?(edge["from"])

          affected_node_ids << edge["from"]
          changed = true
        end
      end
      affected_node_ids.uniq!

      baseline_changed_ids = baseline_changed_rule_ids(baseline_extraction, extraction, paths)
      affected_rule_ids = []
      affected_node_ids.each do |node_id|
        node = nodes.find { |row| row["id"] == node_id }
        affected_rule_ids.concat(Array(node && node["rule_ids"]))
      end
      edges.each do |edge|
        next unless affected_node_ids.include?(edge["from"]) || affected_node_ids.include?(edge["to"])

        affected_rule_ids.concat(Array(edge["rule_ids"]))
      end
      affected_rule_ids.concat(baseline_changed_ids)
      affected_rule_ids = affected_rule_ids.uniq.select { |id| rules_by_id.key?(id) }.sort

      affected_rules = affected_rule_ids.map do |id|
        rule = rules_by_id.fetch(id)
        {
          "id" => rule["id"], "kind" => rule["kind"], "symbol" => rule["symbol"],
          "pattern" => rule["pattern"], "status" => rule["status"],
          "source" => rule["source"]
        }
      end
      affected_nodes = affected_node_ids.filter_map do |id|
        node = nodes.find { |row| row["id"] == id }
        next unless node

        {
          "id" => node["id"], "kind" => node["kind"], "path" => node["path"],
          "symbol" => node["symbol"], "status" => node["status"],
          "rule_ids" => Array(node["rule_ids"])
        }
      end
      checks = affected_rules.map do |rule|
        {
          "id" => "recheck:#{rule['id']}", "rule_id" => rule["id"],
          "kind" => rule["kind"], "path" => rule.dig("source", "path"),
          "reason" => "behavior of this rule may be affected by changed path or dependency"
        }
      end

      dynamic_items = Array(extraction.dig("leak_patterns", "dynamic_dispatch", "items"))
      unresolved_edges = Array(graph["unresolved_edges"])
      reasons = []
      has_callback_or_scope_rule = affected_rules.any? do |rule|
        %w[callback scope].include?(rule["kind"]) || %w[callbacks scopes].include?(rule["pattern"])
      end
      reasons << "changed_callback_or_scope_rule" if has_callback_or_scope_rule
      reasons << "changed_rule_source" if baseline_changed_ids.any?
      reasons << "unmapped_changed_path" if unmapped_paths.any?
      reasons << "dynamic_call_unresolved" if dynamic_items.any? || unresolved_edges.any?
      reasons.uniq!
      downgraded = affected_rules.any? || baseline_changed_ids.any? || unmapped_paths.any? ||
                   dynamic_items.any? || unresolved_edges.any?
      status = if paths.empty?
                 "not_assessed"
               elsif unmapped_paths.any?
                 "partial_unmapped_changes"
               else
                 "complete_for_declared_graph"
               end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => IMPACT_KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "status" => status,
        "changed_paths" => paths,
        "unmapped_paths" => unmapped_paths,
        "affected_nodes" => affected_nodes,
        "affected_rules" => affected_rules,
        "affected_rule_ids" => affected_rule_ids,
        "checks_to_run" => checks,
        "changed_rules_from_baseline" => baseline_changed_ids.map do |id|
          rule = rules_by_id.fetch(id)
          { "id" => id, "kind" => rule["kind"], "symbol" => rule["symbol"], "source" => rule["source"] }
        end,
        "dynamic_unresolved" => {
          "status" => dynamic_items.any? || unresolved_edges.any? ? "unresolved" : "none",
          "dynamic_dispatch_count" => dynamic_items.length,
          "unresolved_edge_count" => unresolved_edges.length,
          "items" => dynamic_items
        },
        "guarantee" => {
          "before" => "static_extraction_without_change_recheck",
          "after" => downgraded ? "degraded_requires_recheck" : "unchanged",
          "downgraded" => downgraded,
          "reasons" => reasons,
          "recheck_required" => checks.any? || downgraded
        },
        "reason" => if paths.empty?
                      "no changed paths supplied; impact was not assessed"
                    elsif downgraded
                      "change impact requires recheck and guarantee downgraded: #{reasons.join(', ')}"
                    else
                      "no extracted rule or unresolved dependency is affected by the supplied changed paths"
                    end
      }
    end

    def baseline_changed_rule_ids(baseline_extraction, extraction, changed_paths)
      return [] unless baseline_extraction

      baseline_rules = baseline_extraction.fetch("extracted_rules")
      current_rules = extraction.fetch("extracted_rules")
      key_for = lambda do |rule|
        [rule["kind"], rule.dig("source", "path"), rule.dig("source", "line"), rule["symbol"], rule["construct"]]
      end
      baseline_by_key = baseline_rules.group_by(&key_for)
      current_by_key = current_rules.group_by(&key_for)
      changed_ids = []
      (baseline_by_key.keys | current_by_key.keys).each do |key|
        next unless changed_paths.include?(key[1])

        before = Array(baseline_by_key[key])
        after = Array(current_by_key[key])
        before_snips = before.map { |rule| rule.dig("source", "snippet") }
        after_snips = after.map { |rule| rule.dig("source", "snippet") }
        next if before_snips == after_snips && before.length == after.length && before.length.positive?

        after.each { |rule| changed_ids << rule["id"] if rule["id"] }
      end
      changed_ids.uniq
    end

    # ---- Combined run and report validation ---------------------------------------------

    def run(root:, ground_truth:, repository: nil, timeout: 60)
      extraction = extract(root: root, repository: repository, timeout: timeout)
      gt = ground_truth.is_a?(Hash) ? ground_truth : read_json_file(ground_truth, "ground truth")
      evaluation = evaluate(extraction, gt)
      status = if evaluation["status"] == "complete" && extraction["status"] == "complete"
                 "complete"
               elsif evaluation["status"] == "divergence_detected"
                 "divergence_detected"
               else
                 "incomplete"
               end
      gaps = (Array(extraction["gaps"]) + Array(evaluation["gaps"])).uniq
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "mode" => "static_read_only",
        "status" => status,
        "reason" => if status == "complete"
                      "extraction matches the independent ground truth and all required leak/unparsed regions are accounted for"
                    else
                      "rule completeness is not fully verified: #{gaps.join(', ')}"
                    end,
        "gaps" => gaps,
        "tool" => extraction["tool"],
        "applications" => evaluation["applications"],
        "metrics" => evaluation["metrics"],
        "counts" => evaluation["counts"],
        "adjudications" => evaluation["adjudications"],
        "divergence" => evaluation["divergence"],
        "leak_patterns" => evaluation["leak_patterns"],
        "extraction_status" => extraction["status"],
        "extraction" => extraction,
        "evaluation" => evaluation
      }
    end

    def validate_report!(document)
      raise InvalidInput, "report must be an object" unless document.is_a?(Hash)

      case document["kind"]
      when EXTRACTION_KIND
        validate_extraction!(document)
        { "status" => "valid", "kind" => EXTRACTION_KIND, "issue_id" => ISSUE_ID }
      when EVALUATION_KIND
        raise InvalidInput, "evaluation issue_id mismatch" unless document["issue_id"] == ISSUE_ID
        raise InvalidInput, "evaluation metrics missing" unless document["metrics"].is_a?(Hash)
        raise InvalidInput, "evaluation applications missing" unless document["applications"].is_a?(Hash)
        { "status" => "valid", "kind" => EVALUATION_KIND, "issue_id" => ISSUE_ID }
      when REPORT_KIND
        validate_extraction!(document.fetch("extraction"))
        raise InvalidInput, "report issue_id mismatch" unless document["issue_id"] == ISSUE_ID
        raise InvalidInput, "report evaluation missing" unless document["evaluation"].is_a?(Hash)
        { "status" => "valid", "kind" => REPORT_KIND, "issue_id" => ISSUE_ID }
      when GROUND_TRUTH_KIND
        validate_ground_truth!(document)
        { "status" => "valid", "kind" => GROUND_TRUTH_KIND, "issue_id" => ISSUE_ID }
      when IMPACT_KIND
        raise InvalidInput, "impact issue_id mismatch" unless document["issue_id"] == ISSUE_ID
        raise InvalidInput, "impact guarantee missing" unless document["guarantee"].is_a?(Hash)
        { "status" => "valid", "kind" => IMPACT_KIND, "issue_id" => ISSUE_ID }
      else
        raise InvalidInput, "unknown GAP.198 artifact kind #{document['kind'].inspect}"
      end
    end
  end
end
