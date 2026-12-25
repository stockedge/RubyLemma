# frozen_string_literal: true

require "digest"
require "json"
require "prism"

module RailsFormal
  # Phase 2: Generic Prism-AST Ruby / Rails / ActiveRecord semantic analyzer.
  #
  # Extracts reusable semantic checks without hardcoding any defect IDs,
  # repository names, class names, or specific method names:
  #   1. `time_compared_with_duration`       (ActiveSupport::Duration vs Time)
  #   2. `unsafe_params_nil_dereference`     (unguarded params[:k].<string_op>)
  #   3. `gsub_dynamic_replacement`          (gsub/sub 2nd arg dynamic backreference risk)
  #   4. `activerecord_joins_without_distinct` (joins chain lacking distinct/group/aggregate)
  #   5. `dead_local_reassignment`           (local variable overwritten/unused at end or mid-method)
  #   6. `render_or_head_without_return`     (render/head/redirect_to in branch with trailing statements)
  #   7. `upsert_constant_increment_with_amount_param` (SQL `col = col + 1` ignoring numeric param)
  #
  # Unsupported dynamic Ruby constructs (`eval`, `send`, `public_send`,
  # `define_method`, `class_eval`, `instance_eval`, `method_missing`) are
  # NEVER silently ignored: they are explicitly recorded in `unsupported_constructs`.
  module GenericSemanticAnalyzer
    SCHEMA_VERSION = 1
    KIND = "rails_formal_generic_semantic_analysis"

    DURATION_METHODS = %i[
      second seconds minute minutes hour hours day days week weeks month months year years
    ].freeze

    DURATION_ANCHOR_METHODS = %i[
      ago from_now since until before after to_i to_f in_seconds in_minutes in_hours in_days
    ].freeze

    COMPARISON_OPS = %i[< <= > >=].freeze

    UNSAFE_NIL_STRING_METHODS = %i[
      delete_prefix delete_suffix strip lstrip rstrip chomp chop split
      downcase upcase gsub sub tr match match? start_with? end_with?
    ].freeze

    JOIN_DEDUP_OR_AGG_METHODS = %i[
      distinct uniq group having count sum average minimum maximum exists? any? empty? none? pluck pick
    ].freeze

    CONTROLLER_TERMINAL_METHODS = %i[render head redirect_to].freeze

    DYNAMIC_UNSUPPORTED_METHODS = %i[
      eval instance_eval class_eval module_eval send public_send __send__ define_method method_missing
    ].freeze

    CAPABILITY_MATRIX = {
      "schema_version" => 1,
      "parser" => "Prism",
      "supported_semantic_checks" => [
        { "id" => "time_compared_with_duration", "layer" => "Rails/ActiveSupport", "soundness" => "heuristic_static_candidate" },
        { "id" => "unsafe_params_nil_dereference", "layer" => "Ruby/Rails", "soundness" => "heuristic_static_candidate" },
        { "id" => "gsub_dynamic_replacement", "layer" => "Ruby", "soundness" => "heuristic_static_candidate" },
        { "id" => "activerecord_joins_without_distinct", "layer" => "ActiveRecord", "soundness" => "heuristic_static_candidate" },
        { "id" => "dead_local_reassignment", "layer" => "Ruby", "soundness" => "heuristic_static_candidate" },
        { "id" => "render_or_head_without_return", "layer" => "Rails/ActionController", "soundness" => "heuristic_static_candidate" },
        { "id" => "upsert_constant_increment_with_amount_param", "layer" => "ActiveRecord/SQL", "soundness" => "heuristic_static_candidate" },
        { "id" => "global_state_mutation_without_ensure", "layer" => "Ruby/Rails", "soundness" => "heuristic_static_candidate" }
      ],
      "explicitly_unsupported_constructs" => DYNAMIC_UNSUPPORTED_METHODS.map(&:to_s),
      "out_of_scope_for_static_pass" => %w[
        inter_process_race_conditions
        native_c_rust_extension_memory_safety
        runtime_monkey_patching_across_files
        external_http_service_semantics
      ]
    }.freeze

    module_function

    def analyze_source(source, file_path: "<memory>")
      parsed = Prism.parse(source.to_s)
      unless parsed.errors.empty?
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "file_path" => file_path,
          "source_sha256" => Digest::SHA256.hexdigest(source.to_s),
          "status" => "parse_error",
          "parse_errors" => parsed.errors.map(&:message),
          "findings" => [],
          "unsupported_constructs" => [],
          "capability_matrix" => CAPABILITY_MATRIX
        }
      end

      visitor = SemanticVisitor.new(source.to_s, file_path)
      parsed.value.accept(visitor)

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "file_path" => file_path,
        "source_sha256" => Digest::SHA256.hexdigest(source.to_s),
        "status" => visitor.unsupported.empty? ? "analyzed" : "analyzed_with_unsupported_constructs",
        "finding_count" => visitor.findings.length,
        "findings" => visitor.findings,
        "unsupported_count" => visitor.unsupported.length,
        "unsupported_constructs" => visitor.unsupported,
        "capability_matrix" => CAPABILITY_MATRIX
      }
    end

    def analyze_file(path)
      analyze_source(File.read(path, encoding: "utf-8"), file_path: path)
    end

    class SemanticVisitor < Prism::Visitor
      attr_reader :findings, :unsupported

      def initialize(source, file_path)
        super()
        @source = source
        @file_path = file_path
        @findings = []
        @unsupported = []
        @current_def = nil
        @current_def_node = nil
        @current_params = []
        @local_types = {}
      end

      def visit_def_node(node)
        prev_def = @current_def
        prev_def_node = @current_def_node
        prev_params = @current_params
        prev_types = @local_types
        @current_def = node.name.to_s
        @current_def_node = node
        @current_params = extract_param_names(node.parameters)
        @local_types = {}

        check_dead_local_writes(node)
        check_branch_render_continuation(node.body) if node.body
        check_upsert_constant_increment(node)
        check_global_state_mutation_without_ensure(node)

        super
      ensure
        @current_def = prev_def
        @current_def_node = prev_def_node
        @current_params = prev_params
        @local_types = prev_types
      end

      def visit_local_variable_write_node(node)
        @local_types[node.name] = infer_expr_type(node.value)
        super
      end

      def visit_call_node(node)
        if DYNAMIC_UNSUPPORTED_METHODS.include?(node.name)
          @unsupported << {
            "construct" => node.name.to_s,
            "line" => node.location.start_line,
            "method" => @current_def,
            "reason" => "dynamic_dispatch_or_metaprogramming_not_statically_decidable"
          }
        end

        check_time_duration_comparison(node)
        check_unsafe_params_nil_call(node)
        check_gsub_dynamic_replacement(node)
        check_joins_without_distinct(node)

        super
      end

      private

      def record_finding(check_id, node, detail)
        @findings << {
          "check_id" => check_id,
          "classification" => "SuspectedDefect",
          "file_path" => @file_path,
          "line" => node.location.start_line,
          "method" => @current_def,
          "excerpt" => node.location.slice.lines.first.to_s.strip[0, 140],
          "detail" => detail
        }
      end

      def extract_param_names(params_node)
        return [] unless params_node

        names = []
        names.concat(params_node.requireds.map { |p| p.respond_to?(:name) ? p.name.to_s : nil })
        names.concat(params_node.optionals.map { |p| p.respond_to?(:name) ? p.name.to_s : nil })
        names.concat(params_node.keywords.map { |p| p.respond_to?(:name) ? p.name.to_s : nil })
        names.compact
      end

      # 1. Time vs ActiveSupport::Duration comparison
      def check_time_duration_comparison(node)
        return unless COMPARISON_OPS.include?(node.name)
        return unless node.receiver && node.arguments && node.arguments.arguments.length == 1

        lhs = node.receiver
        rhs = node.arguments.arguments.first
        if (time_like_node?(lhs) && unanchored_duration_node?(rhs)) ||
           (unanchored_duration_node?(lhs) && time_like_node?(rhs))
          record_finding(
            "time_compared_with_duration",
            node,
            "Comparing Time-like expression directly with ActiveSupport::Duration without .ago/.from_now anchor."
          )
        end
      end

      def unanchored_duration_node?(node)
        return false unless node.is_a?(Prism::CallNode)
        return false if DURATION_ANCHOR_METHODS.include?(node.name)
        return false unless DURATION_METHODS.include?(node.name)

        node.receiver.is_a?(Prism::IntegerNode) || node.receiver.is_a?(Prism::FloatNode)
      end

      def time_like_node?(node)
        # Difference of two timestamps (e.g., `last_edited_at - created_at`) yields
        # numeric seconds (Float/Duration), not a Time point.
        return false if node.is_a?(Prism::CallNode) && node.name == :-

        slice = node.location.slice
        slice.match?(/\b\w+_at\b/) || slice.match?(/\b(?:Time|DateTime)\.(?:now|current|zone\.now)\b/)
      end

      # 2. Unguarded params[:k].<string_method>
      def check_unsafe_params_nil_call(node)
        return unless UNSAFE_NIL_STRING_METHODS.include?(node.name)
        return if node.safe_navigation?

        recv = node.receiver
        return unless recv.is_a?(Prism::CallNode) && recv.name == :[]
        return unless recv.receiver.is_a?(Prism::CallNode) && recv.receiver.name == :params

        # Flow-sensitive guard check: ignore when the enclosing method already
        # guards `params[:key]` before this line (e.g., `if params[:k]`,
        # `elsif params[:k]`, `params[:k].present?`, `params[:k].blank?`).
        if @current_def_node
          param_expr = recv.location.slice
          def_start = @current_def_node.location.start_line
          preceding = @source.lines[(def_start - 1)...(node.location.start_line - 1)].to_a.join
          escaped = Regexp.escape(param_expr)
          if preceding.match?(/\b(?:if|elsif|unless)\b[^\n]*#{escaped}/) ||
             preceding.match?(/#{escaped}\.(?:present\?|blank\?|nil\?|is_a\?)/)
            return
          end
        end

        record_finding(
          "unsafe_params_nil_dereference",
          node,
          "Calling #{node.name} directly on params[...] without nil guard (&. or .to_s)."
        )
      end

      # 3. gsub/sub with dynamic string replacement (backreference injection risk)
      def check_gsub_dynamic_replacement(node)
        return unless %i[gsub sub gsub! sub!].include?(node.name)
        return if node.block
        return unless node.arguments && node.arguments.arguments.length == 2

        rep = node.arguments.arguments[1]
        return if rep.is_a?(Prism::StringNode) || infer_expr_type(rep) == :hash

        record_finding(
          "gsub_dynamic_replacement",
          node,
          "#{node.name} with dynamic replacement argument interprets regex backreferences (\\&, \\1, \\'); prefer Hash or block form."
        )
      end

      def infer_expr_type(node)
        case node
        when Prism::HashNode, Prism::KeywordHashNode
          :hash
        when Prism::LocalVariableReadNode
          @local_types[node.name]
        when Prism::CallNode
          if %i[to_h transform_values transform_keys merge slice except index_by].include?(node.name) ||
             (node.name == :new && node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name == :Hash)
            :hash
          end
        end
      end

      # 4. ActiveRecord joins(...) without distinct/group/aggregate in the chain
      def check_joins_without_distinct(node)
        # Only trigger on the outermost call of a fluent chain containing :joins
        return unless node.name == :joins
        return if @seen_join_lines && @seen_join_lines[node.location.start_line]

        # Check enclosing line/statement slice for distinct/group/aggregate
        line_slice = @source.lines[node.location.start_line - 1, 5].to_a.join
        return if JOIN_DEDUP_OR_AGG_METHODS.any? { |m| line_slice.match?(/\.#{Regexp.escape(m.to_s)}\b/) }

        @seen_join_lines ||= {}
        @seen_join_lines[node.location.start_line] = true
        record_finding(
          "activerecord_joins_without_distinct",
          node,
          "ActiveRecord joins(...) without distinct/group/aggregate can return duplicate rows on 1:N associations."
        )
      end

      # 5. Dead local variable assignment (written and never read afterward)
      def check_dead_local_writes(def_node)
        return unless def_node.body.is_a?(Prism::StatementsNode)

        stmts = def_node.body.body
        return if stmts.empty?

        stmts.each_with_index do |stmt, idx|
          next unless stmt.is_a?(Prism::LocalVariableWriteNode)

          var_name = stmt.name
          trailing = stmts[(idx + 1)..] || []
          read_after = trailing.any? { |t| subtree_reads_local?(t, var_name) }
          if !trailing.empty? && !read_after
            record_finding(
              "dead_local_reassignment",
              stmt,
              "Local variable `#{var_name}` is assigned but never read in subsequent statements."
            )
          elsif trailing.empty? && stmts.length >= 2 &&
                stmts[idx - 1].is_a?(Prism::LocalVariableWriteNode) &&
                stmts[idx - 1].name == var_name &&
                !stmt.value.is_a?(Prism::LocalVariableReadNode) &&
                def_node.name.to_s.match?(/\A(apply|set|update|hydrate|assign|sync)_/)
            record_finding(
              "dead_local_reassignment",
              stmt,
              "Local variable `#{var_name}` is reassigned as final statement of side-effecting method without storing to an instance variable or persisted target."
            )
          end
        end
      end

      def subtree_reads_local?(node, var_name)
        found = false
        finder = Class.new(Prism::Visitor) do
          define_method(:initialize) { |target, cb| super(); @target = target; @cb = cb }
          define_method(:visit_local_variable_read_node) do |n|
            @cb.call if n.name == @target
            super(n)
          end
        end.new(var_name, -> { found = true })
        node.accept(finder)
        found
      end

      # 6. Controller render/head/redirect_to inside branch without return when followed by statements
      def check_branch_render_continuation(body_node)
        return unless body_node.is_a?(Prism::StatementsNode)

        stmts = body_node.body
        stmts.each_with_index do |stmt, idx|
          next if idx == stmts.length - 1
          next unless stmt.is_a?(Prism::IfNode) || stmt.is_a?(Prism::UnlessNode)

          branch_stmts = stmt.statements&.body || []
          next if branch_stmts.empty?

          has_terminal = branch_stmts.any? { |s| contains_controller_terminal?(s) }
          has_return = branch_stmts.any? { |s| contains_return_or_raise?(s) }
          if has_terminal && !has_return
            record_finding(
              "render_or_head_without_return",
              stmt,
              "Branch calls render/head/redirect_to without returning, allowing subsequent controller statements to execute."
            )
          end
        end
      end

      def contains_controller_terminal?(node)
        found = false
        v = Class.new(Prism::Visitor) do
          define_method(:initialize) { |cb| super(); @cb = cb }
          define_method(:visit_call_node) do |n|
            @cb.call if CONTROLLER_TERMINAL_METHODS.include?(n.name) && n.receiver.nil?
            super(n)
          end
        end.new(-> { found = true })
        node.accept(v)
        found
      end

      def contains_return_or_raise?(node)
        found = false
        v = Class.new(Prism::Visitor) do
          define_method(:initialize) { |cb| super(); @cb = cb }
          define_method(:visit_return_node) { |n| @cb.call; super(n) }
          define_method(:visit_call_node) do |n|
            @cb.call if %i[raise fail].include?(n.name)
            super(n)
          end
        end.new(-> { found = true })
        node.accept(v)
        found
      end

      # 7. SQL constant increment (+ 1) in upsert on_duplicate despite numeric amount parameter
      def check_upsert_constant_increment(def_node)
        amount_param = @current_params.find { |p| p.match?(/\A(amount|delta|count|increment|step|qty|quantity)\z/i) }
        return unless amount_param

        slice = def_node.location.slice
        return unless slice.include?("upsert") && slice.include?("on_duplicate")
        return unless slice.match?(/\b\w+\s*=\s*\w+\s*\+\s*1\b/)

        record_finding(
          "upsert_constant_increment_with_amount_param",
          def_node,
          "SQL on_duplicate uses constant `+ 1` increment while method accepts parameter `#{amount_param}`."
        )
      end

      # 8. Temporary class-level/global attribute mutation restored without `ensure`
      #    when an intervening statement may raise (e.g., `Model.flag = false; save!; Model.flag = true`).
      def check_global_state_mutation_without_ensure(def_node)
        return unless def_node.body.is_a?(Prism::StatementsNode)

        stmts = def_node.body.body
        return if stmts.length < 3

        writes = []
        stmts.each_with_index do |stmt, idx|
          next unless stmt.is_a?(Prism::CallNode) && stmt.name.to_s.end_with?("=")
          next unless stmt.receiver.is_a?(Prism::ConstantReadNode) || stmt.receiver.is_a?(Prism::ConstantPathNode)

          writes << [idx, "#{stmt.receiver.location.slice}.#{stmt.name}", stmt]
        end

        writes.group_by { |_, key, _| key }.each do |key, group|
          next if group.length < 2

          first_idx, _, first_node = group.first
          last_idx, _, _last_node = group.last
          next if last_idx <= first_idx + 1

          between = stmts[(first_idx + 1)...last_idx]
          has_raising_call = between.any? { |s| s.location.slice.match?(/\b\w+!|\braise\b/) }
          next unless has_raising_call

          record_finding(
            "global_state_mutation_without_ensure",
            first_node,
            "Class/global attribute `#{key}` is mutated and restored without an `ensure` block across potentially raising calls."
          )
        end
      end
    end
  end
end
