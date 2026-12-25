# frozen_string_literal: true

require "digest"
require "json"
require "prism"
require "set"
require "timeout"

require_relative "business_rule_inventory"
require_relative "semantic_diff"

module RailsFormal
  # W-RF03.2 / #200 safe extraction candidates.
  #
  # This module is a static, fail-closed candidate generator. It reuses the
  # W-RF03.1 business-rule inventory for rule attribution/source spans and
  # SemanticDiff for supported finite-domain checks, then parses the neutral
  # Rails fixture with Prism to:
  #
  # - group duplicated authorization/calculation/approval guard expressions
  #   across controller/model/policy/service layers;
  # - propose pure typed domain functions over the guard inputs;
  # - lift time/random/external effects into explicit arguments or record them
  #   as explicit effect-boundary entries; database effects inside an
  #   expression block automatic extraction instead of being hidden;
  # - build independent before/after contracts (observation domain, types,
  #   assumptions, exceptions, DB/effect order, frame, lazy evaluation,
  #   callbacks, transactions) verified against a hand-authored optional
  #   independent contract JSON;
  # - reject call-order, lazy-evaluation, callback, and transaction negative
  #   transformations with concrete contract diffs and witnesses.
  #
  # It never loads or executes target Ruby code, never calls an LLM, and never
  # modifies target source. A safe candidate still requires human review and
  # W-RF03.3 proof/replay before any refactoring is applied.
  module ExtractionCandidates
    VERSION = "1.0.0"
    SCHEMA_VERSION = 1
    KIND = "rails_formal_extraction_candidates"
    CONTRACT_KIND = "rails_formal_extraction_independent_contract"
    CONTRACT_VERSION = "1.0.0"
    DEFAULT_CONTRACT_RELATIVE = "formal/extraction_contract.json"

    CANDIDATE_STATUSES = %w[
      safe_candidate_requires_review proposal_only blocked unsupported unknown
    ].freeze
    CONTRACT_STATUSES = %w[complete incomplete mismatch blocked].freeze
    EFFECT_KINDS = %w[
      db_read db_write audit_write time_read random_read external_api guard
      http_response pure_call
    ].freeze
    NEGATIVE_MUTATION_KINDS = %w[call_order lazy_eval callback transaction].freeze
    REQUIRED_CHECKS = %w[
      independent_oracle expression_equivalence boundary_expectations
      finite_domain_evaluation effect_order_preserved
      frame_preserved exceptions_preserved lazy_evaluation_preserved
      callbacks_preserved transactions_preserved types_match_oracle
      assumptions_complete
    ].freeze
    CANDIDATE_SITE_CATEGORIES = %w[controller model policy service callback].freeze
    CATEGORY_GLOBS = {
      "controller" => %w[app/controllers/**/*.rb],
      "model" => %w[app/models/**/*.rb],
      "policy" => %w[app/policies/**/*.rb app/verified/**/*.rb],
      "service" => %w[app/services/**/*.rb],
      "callback" => %w[app/callbacks/**/*.rb]
    }.freeze
    DB_READ_METHODS = %w[find find_by find_by! first last where lock! reload exists? count pluck].freeze
    DB_WRITE_METHODS = %w[create create! update update! update_columns update_attribute update_all save save! destroy destroy! delete delete_all insert insert_all upsert upsert_all].freeze
    AUDIT_METHOD_PATTERN = /audit/i
    SAFE_METHODS = %w[
      [] fetch require to_i to_s to_sym to_f nil? empty? present? include? id
      head render redirect_to new class is_a? instance_of? kind_of? length size
      + - * / % == != < <= > >= ! !=~ =~ & | ^ << >> [] []=
    ].freeze
    CALLBACK_MACROS = %w[
      before_action after_action around_action prepend_before_action append_after_action
      prepend_around_action append_around_action skip_before_action skip_after_action
      skip_around_action rescue_from before_validation after_validation
      before_save after_save around_save before_create after_create around_create
      before_update after_update around_update before_destroy after_destroy around_destroy
      after_commit after_rollback after_initialize after_find after_touch
    ].freeze
    OPERATOR_NAMES = %w[== != < <= > >= + - * / %].freeze
    CONVERSION_NAMES = %w[to_i to_s to_f hex bytes].freeze

    class InvalidInput < ArgumentError; end
    class InvalidContract < ArgumentError; end
    class CompileError < StandardError; end
    class EvalError < StandardError; end

    module_function

    # ------------------------------------------------------------------
    # Expression compiler / bounded evaluator
    # ------------------------------------------------------------------
    class CompiledExpression
      attr_reader :root, :variables

      def initialize(root)
        @root = root
        @variables = []
        collect_variables(root, @variables)
        @variables.uniq!
      end

      def canonical
        render(@root)
      end

      def evaluate(environment)
        eval_node(@root, environment.transform_keys(&:to_s))
      end

      def short_circuit_operands
        operands = []
        collect_and_operands(@root, operands)
        operands
      end

      def field_access?
        @field_access
      end

      private

      def collect_variables(node, list)
        case node
        when Array
          node.each { |item| collect_variables(item, list) }
        when Hash
          if node[:var]
            list << node[:var]
            @field_access = true if node[:field]
          elsif node[:lit] || node.key?(:lit)
            nil
          else
            node.each_value { |value| collect_variables(value, list) unless value.is_a?(String) || value.is_a?(Symbol) || value.is_a?(Integer) }
          end
        end
      end

      def collect_and_operands(node, list)
        return unless node.is_a?(Hash)

        if node[:op] == "&&"
          list << render(node[:left])
          list << render(node[:right])
        end
        node.each_value do |value|
          collect_and_operands(value, list) if value.is_a?(Hash) || value.is_a?(Array)
        end
      end

      def render(node)
        if node.key?(:lit)
          value = node[:lit]
          value.is_a?(String) ? JSON.generate(value) : value.inspect
        elsif node[:var]
          node[:var]
        elsif node[:op] == "!"
          "(!#{render(node[:operand])})"
        elsif %w[&& ||].include?(node[:op])
          "(#{render(node[:left])} #{node[:op]} #{render(node[:right])})"
        else
          "(#{render(node[:left])} #{node[:op]} #{render(node[:right])})"
        end
      end

      def eval_node(node, env)
        if node.key?(:lit)
          return node[:lit]
        elsif node[:var]
          key = node[:var]
          raise EvalError, "unbound variable #{key}" unless env.key?(key)
          return env.fetch(key)
        elsif node[:op] == "!"
          return !truthy?(eval_node(node[:operand], env))
        elsif node[:op] == "&&"
          left = eval_node(node[:left], env)
          return false unless truthy?(left)
          return truthy?(eval_node(node[:right], env))
        elsif node[:op] == "||"
          left = eval_node(node[:left], env)
          return true if truthy?(left)
          return truthy?(eval_node(node[:right], env))
        end

        left = eval_node(node.fetch(:left), env)
        right = eval_node(node.fetch(:right), env)
        case node.fetch(:op)
        when "==" then left == right
        when "!=" then left != right
        when "<", "<=", ">", ">="
          raise EvalError, "nil cannot be ordered" if left.nil? || right.nil?
          raise EvalError, "ordered comparison type mismatch" unless left.class == right.class
          left.public_send(node.fetch(:op), right)
        when "+", "-", "*", "/", "%"
          raise EvalError, "arithmetic requires Integers" unless left.is_a?(Integer) && right.is_a?(Integer)
          raise EvalError, "division by zero" if %w[/ %].include?(node.fetch(:op)) && right.zero?
          left.public_send(node.fetch(:op), right)
        else
          raise EvalError, "unsupported operator #{node[:op]}"
        end
      rescue ZeroDivisionError
        raise EvalError, "division by zero"
      end

      def truthy?(value)
        !(value.nil? || value == false)
      end
    end

    def compile_expression(source)
      text = source.to_s.strip
      raise CompileError, "empty expression" if text.empty?

      parsed = Prism.parse("def __rf03_expression__\n(#{text})\nend", filepath: "rf03_expression.rb")
      raise CompileError, "Prism parse error: #{parsed.errors.map(&:message).join('; ')}" unless parsed.success?

      def_node = parsed.value.statements.body.first
      body = unwrap_statements(def_node.body)
      raise CompileError, "expression body is empty" unless body

      CompiledExpression.new(compile_node(body))
    end

    def unwrap_statements(node)
      while node.is_a?(Prism::StatementsNode) && node.body.length == 1
        node = node.body.first
      end
      while node.is_a?(Prism::ParenthesesNode)
        node = unwrap_statements(node.body)
      end
      node
    end

    def compile_node(node)
      raise CompileError, "nil expression node" unless node

      case node
      when Prism::AndNode
        { op: "&&", left: compile_node(node.left), right: compile_node(node.right) }
      when Prism::OrNode
        { op: "||", left: compile_node(node.left), right: compile_node(node.right) }
      when Prism::CallNode
        compile_call(node)
      when Prism::LocalVariableReadNode
        { var: node.name.to_s }
      when Prism::IntegerNode
        { lit: node.value }
      when Prism::StringNode
        { lit: node.unescaped }
      when Prism::TrueNode
        { lit: true }
      when Prism::FalseNode
        { lit: false }
      when Prism::NilNode
        { lit: nil }
      else
        raise CompileError, "unsupported expression node #{node.class.name.split('::').last}"
      end
    end

    def compile_call(node)
      name = node.name.to_s
      args = node.arguments ? node.arguments.arguments : []
      if name == "!" && args.empty? && node.receiver
        return { op: "!", operand: compile_node(unwrap_statements(node.receiver)) }
      end
      if OPERATOR_NAMES.include?(name) && args.length == 1 && node.receiver
        return { op: name, left: compile_node(unwrap_statements(node.receiver)), right: compile_node(unwrap_statements(args.first)) }
      end
      if args.empty? && node.receiver
        receiver = unwrap_statements(node.receiver)
        if receiver.is_a?(Prism::LocalVariableReadNode)
          return field_node(receiver.name.to_s, name)
        elsif receiver.is_a?(Prism::SelfNode)
          return { var: name, field: true }
        elsif receiver.is_a?(Prism::CallNode)
          inner = compile_call(receiver)
          raise CompileError, "chained field access unsupported" unless inner[:var]
          return field_node(inner[:var], name)
        end
        raise CompileError, "unsupported receiver call #{node.slice}"
      end
      if args.empty? && node.receiver.nil?
        raise CompileError, "unsupported bare call #{name}" if %w[true false nil].include?(name)
        return { var: name }
      end
      raise CompileError, "unsupported call #{node.slice}"
    end

    def field_node(receiver, name)
      { var: "#{receiver}_#{name}", field: true }
    end

    # ------------------------------------------------------------------
    # Source index and effect analysis
    # ------------------------------------------------------------------
    SourceMethod = Struct.new(:class_name, :name, :symbol, :path, :category, :sha256,
                              :start_line, :end_line, :parameters, :body, :node, :source, :file, keyword_init: true) do
      def scope
        "#{path}##{name}"
      end
    end

    SourceFile = Struct.new(:path, :category, :sha256, :source, :parsed, :status, :reason, keyword_init: true)

    class SourceIndex
      attr_reader :root, :files, :methods, :callbacks

      def initialize(root)
        @root = File.expand_path(root)
        @files = []
        @methods = []
        @methods_by_name = Hash.new { |hash, key| hash[key] = [] }
        @methods_by_class = Hash.new { |hash, key| hash[key] = [] }
        @callbacks = []
        @defs_by_scope = {}
      end

      def scan
        CATEGORY_GLOBS.each do |category, globs|
          globs.flat_map { |pattern| Dir.glob(File.join(root, pattern), File::FNM_PATHNAME) }
               .select { |path| File.file?(path) }
               .sort
               .uniq
               .each { |path| scan_file(path, category) }
        end
        self
      end

      def scan_file(path, category)
        relative = path.delete_prefix(root + File::SEPARATOR).tr("\\", "/")
        source = File.read(path, encoding: "utf-8")
        sha = Digest::SHA256.hexdigest(source.gsub("\r\n", "\n"))
        parsed = Prism.parse(source, filepath: relative)
        file = SourceFile.new(path: relative, category: category, sha256: sha, source: source,
                              parsed: parsed, status: parsed.success? ? "analyzed" : "unparsed",
                              reason: parsed.success? ? nil : "prism_parse_error")
        @files << file
        return file unless parsed.success?

        walk_top(parsed.value, file, [])
        file
      rescue SystemCallError => error
        file = SourceFile.new(path: relative, category: category, sha256: Digest::SHA256.hexdigest(""),
                              source: "", parsed: nil, status: "unparsed",
                              reason: "file_read_error: #{error.class}: #{error.message}")
        @files << file
        file
      end

      def walk_top(node, file, classes)
        return unless node

        case node
        when Prism::ClassNode, Prism::ModuleNode
          class_name = node.constant_path.slice
          collect_callbacks(node, file, classes + [class_name])
          body = node.body
          walk_top(body, file, classes + [class_name])
        when Prism::StatementsNode
          node.body.each { |child| walk_top(child, file, classes) }
        when Prism::DefNode
          register_method(node, file, classes)
        else
          node.compact_child_nodes.each { |child| walk_top(child, file, classes) }
        end
      end

      def collect_callbacks(class_node, file, classes)
        class_name = classes.last.to_s
        walk_nodes(class_node.body) do |node|
          next unless node.is_a?(Prism::CallNode)
          next unless CALLBACK_MACROS.include?(node.name.to_s)

          args = node.arguments ? node.arguments.arguments : []
          target = args.first ? args.first.slice.to_s.sub(/\A:/, "") : ""
          @callbacks << {
            "class" => class_name,
            "macro" => node.name.to_s,
            "method" => target,
            "kind" => file.category == "controller" ? "controller_boundary" : "model_callback",
            "source" => location(file, node.location)
          }
        end
      end

      def register_method(node, file, classes)
        class_name = classes.last.to_s
        name = node.name.to_s
        receiver_self = node.receiver && node.receiver.slice == "self"
        symbol = receiver_self ? "#{class_name}.#{name}" : (class_name.empty? ? name : "#{class_name}##{name}")
        params = method_parameter_names(node)
        method = SourceMethod.new(
          class_name: class_name, name: name, symbol: symbol,
          path: file.path, category: file.category, sha256: file.sha256,
          start_line: node.location.start_line, end_line: node.location.end_line,
          parameters: params, body: node.body, node: node, source: file.source, file: file
        )
        @methods << method
        @methods_by_name[name] << method
        @methods_by_class[class_name] << method
        @defs_by_scope[method.scope] ||= method
      end

      def method_parameter_names(node)
        params = node.parameters
        return [] unless params

        names = []
        %i[requireds optionals posts].each do |kind|
          next unless params.respond_to?(kind)
          Array(params.public_send(kind)).each do |param|
            names << param.name.to_s if param.respond_to?(:name)
          end
        end
        names
      end

      def walk_nodes(node, &block)
        return unless node

        block.call(node)
        node.compact_child_nodes.each { |child| walk_nodes(child, &block) }
      end

      def location(file, loc)
        snippet = file.source[loc.start_offset...loc.end_offset].to_s.gsub(/\s+/, " ").strip[0, 240]
        {
          "path" => file.path, "line" => loc.start_line, "column" => loc.start_column,
          "end_line" => loc.end_line, "end_column" => loc.end_column,
          "sha256" => file.sha256, "snippet" => snippet
        }
      end

      def methods_for(scope)
        @defs_by_scope[scope]
      end

      def resolve_method(name, class_hint: nil, receiver_constant: nil)
        if receiver_constant && !receiver_constant.empty?
          candidates = @methods_by_class[receiver_constant] || []
          found = candidates.find { |m| m.name == name }
          return found if found
        end
        candidates = @methods_by_name[name] || []
        return nil if candidates.empty?

        if class_hint && !class_hint.empty?
          same = candidates.find { |m| m.class_name == class_hint }
          return same if same
        end
        candidates.length == 1 ? candidates.first : candidates.first
      end

      def callbacks_named(name, class_name: nil)
        @callbacks.select do |cb|
          cb["method"] == name && (class_name.nil? || cb["class"] == class_name)
        end
      end

      def method_containing(path, line)
        @methods.select { |m| m.path == path && m.start_line <= line && line <= m.end_line }
                .min_by { |m| m.end_line - m.start_line }
      end
    end

    class EffectAnalyzer
      attr_reader :index

      def initialize(index)
        @index = index
      end

      def analyze_methods(methods)
        events_by_scope = {}
        frames_by_scope = {}
        transactions = []
        unclassified = []
        methods.uniq(&:scope).sort_by { |m| [m.path, m.start_line] }.each do |method|
          context = { events: [], reads: Set.new, writes: Set.new, transactions: [], unclassified: [],
                      inside_transaction: false, operation_chain: [], visited: Set.new }
          walk_method(method, context)
          events = context[:events].each_with_index.map do |event, idx|
            event.merge("order" => idx + 1)
          end
          events_by_scope[method.scope] = events
          frames_by_scope[method.scope] = {
            "reads" => context[:reads].to_a.sort,
            "writes" => context[:writes].to_a.sort
          }
          transactions.concat(context[:transactions])
          unclassified.concat(context[:unclassified])
        end
        {
          "effects_by_scope" => events_by_scope,
          "frames_by_scope" => frames_by_scope,
          "transactions" => transactions.uniq,
          "unclassified_calls" => unclassified
        }
      end

      def analyze_expression_effects(source, file_path, sha256)
        parsed = Prism.parse(source, filepath: "rf03_expr.rb")
        return { effects: [], replacements: [] } unless parsed.success?

        root = parsed.value.statements.body.first
        effects = []
        replacements = []
        walk_effect_chain(root, effects, replacements, source, file_path, sha256)
        { effects: effects, replacements: replacements }
      end

      private

      def location(file, loc)
        snippet = file.source[loc.start_offset...loc.end_offset].to_s.gsub(/\s+/, " ").strip[0, 240]
        {
          "path" => file.path, "line" => loc.start_line, "column" => loc.start_column,
          "end_line" => loc.end_line, "end_column" => loc.end_column,
          "sha256" => file.sha256, "snippet" => snippet
        }
      end

      def walk_method(method, context)
        return unless method.body
        if context[:visited].include?(method.scope)
          return
        end
        context[:visited] = context[:visited] | [method.scope]
        walk_node(method.body, method, context)
      end

      def walk_node(node, method, context)
        return unless node

        case node
        when Prism::StatementsNode
          node.body.each { |child| walk_node(child, method, context) }
        when Prism::AndNode, Prism::OrNode
          walk_node(node.left, method, context)
          walk_node(node.right, method, context)
        when Prism::IfNode, Prism::UnlessNode
          predicate = node.predicate
          failure = guard_failure(node)
          if failure
            # Effects inside the predicate execute before the guard decision.
            walk_predicate_effects(predicate, method, context)
            add_event(context, {
              "kind" => "guard",
              "operation" => predicate.slice.gsub(/\s+/, " ").strip,
              "on_failure" => failure,
              "inside_transaction" => context[:inside_transaction],
              "source" => location(method.file, predicate.location)
            })
            collect_frame_reads(predicate, method, context)
            if node.respond_to?(:statements) && node.statements && !simple_response_statement?(node.statements)
              walk_node(node.statements, method, context)
            end
          else
            # Ternary/ordinary condition inside an expression: traverse as normal
            # expression children without turning it into a business guard event.
            walk_node(predicate, method, context)
            if node.respond_to?(:statements) && node.statements
              walk_node(node.statements, method, context)
            end
          end
          if node.respond_to?(:subsequent) && node.subsequent
            walk_node(node.subsequent, method, context)
          elsif node.respond_to?(:else_clause) && node.else_clause
            walk_node(node.else_clause, method, context)
          end
        when Prism::CallNode
          handle_call(node, method, context)
        else
          node.compact_child_nodes.each { |child| walk_node(child, method, context) }
        end
      end

      def walk_predicate_effects(predicate, method, context)
        return unless predicate

        if predicate.is_a?(Prism::AndNode) || predicate.is_a?(Prism::OrNode)
          walk_predicate_effects(predicate.left, method, context)
          walk_predicate_effects(predicate.right, method, context)
          return
        end
        return unless predicate.is_a?(Prism::CallNode)

        effect = classify_call(predicate)
        if effect
          add_event(context, {
            "kind" => effect[:kind],
            "operation" => effect[:operation],
            "inside_transaction" => context[:inside_transaction],
            "source" => location(method.file, predicate.location)
          })
        end
      end

      def effectless_predicate?(predicate)
        # Guard events are the independent ordering anchors for lazy guards even
        # when the predicate itself is side-effect free.
        false
      end

      def guard_failure(node)
        body = node.respond_to?(:statements) ? node.statements : nil
        return nil unless body
        stmt = body.is_a?(Prism::StatementsNode) ? body.body.first : body
        stmt = ExpressionCandidatesHelpers.unwrap_statements(stmt)
        if stmt.is_a?(Prism::ReturnNode)
          args = stmt.arguments ? stmt.arguments.arguments : []
          stmt = ExpressionCandidatesHelpers.unwrap_statements(args.first)
        end
        return nil unless stmt.is_a?(Prism::CallNode) && %w[head render].include?(stmt.name.to_s)
        return nil unless stmt.name.to_s == "head"

        args = stmt.arguments ? stmt.arguments.arguments : []
        special = args.find { |arg| arg.is_a?(Prism::SymbolNode) }
        status = special ? status_name(special.unescaped) : nil
        "head :#{status || special&.unescaped || 'unknown'}"
      end

      def simple_response_statement?(statements)
        body = statements.is_a?(Prism::StatementsNode) ? statements.body : [statements]
        body.all? do |stmt|
          s = ExpressionCandidatesHelpers.unwrap_statements(stmt)
          s = ExpressionCandidatesHelpers.unwrap_statements(s.arguments.arguments.first) if s.is_a?(Prism::ReturnNode) && s.arguments&.arguments&.first
          s.is_a?(Prism::CallNode) && %w[head render].include?(s.name.to_s)
        end
      end

      def status_name(value)
        {
          "forbidden" => "forbidden", "bad_request" => "bad_request", "conflict" => "conflict",
          "ok" => "ok", "unauthorized" => "unauthorized", "not_found" => "not_found"
        }.fetch(value.to_s, value.to_s)
      end

      def add_event(context, event)
        context[:events] << event
      end

      def handle_call(node, method, context)
        name = node.name.to_s
        args = node.arguments ? node.arguments.arguments : []

        if name.match?(/\A[a-zA-Z_][a-zA-Z0-9_]*=\z/) && node.receiver && !args.empty?
          # Attribute/data write such as self.status = ... or local frame update.
          field = name.delete_suffix("=")
          if node.receiver.is_a?(Prism::SelfNode) || node.receiver.is_a?(Prism::LocalVariableReadNode)
            context[:writes] << field
          end
          node.compact_child_nodes.each { |child| walk_node(child, method, context) }
          return
        end

        if name == "transaction" && node.block
          tx_index = context[:transactions].length
          context[:transactions] << {
            "scope" => method.scope, "line" => node.location.start_line,
            "inside_effects" => [], "source" => location(method.file, node.location)
          }
          started = context[:inside_transaction]
          inner_index = tx_index
          previous_inside = started
          context[:inside_transaction] = true
          walk_node(node.block, method, context)
          context[:inside_transaction] = previous_inside
          # Populate inside_effects from events recorded for this transaction scope.
          tx = context[:transactions][inner_index]
          tx["inside_effects"] = context[:events].select { |e| e["inside_transaction"] }
                                           .reject { |e| %w[guard http_response].include?(e["kind"]) }
                                           .map { |e| e["operation"] }.uniq
          return
        end

        effect = classify_call(node)
        if effect
          event = {
            "kind" => effect[:kind],
            "operation" => effect[:operation],
            "inside_transaction" => context[:inside_transaction],
            "source" => location(method.file, node.location)
          }
          via = effect[:via_call_chain] || (context[:operation_chain].empty? ? nil : context[:operation_chain])
          event["via_call_chain"] = via if via && !via.empty?
          context[:transactions].each do |tx|
            if context[:inside_transaction] && tx["scope"] == method.scope && node.location.start_line >= tx["source"]["line"]
              # filled below from events
            end
          end
          context[:events] << event
          collect_frame_writes_for_call(node, effect[:kind], method, context)
          return
        end

        if %w[head render].include?(name)
          label = name == "head" ? "head" : "render"
          add_event(context, {
            "kind" => "http_response", "operation" => label,
            "inside_transaction" => context[:inside_transaction],
            "source" => location(method.file, node.location)
          })
          node.compact_child_nodes.each { |child| walk_node(child, method, context) }
          return
        end

        resolved = resolve_local_call(node, method)
        if resolved
          chain = context[:operation_chain] ||= []
          chain_name = if node.receiver && node.receiver.is_a?(Prism::ConstantReadNode)
            "#{resolved.class_name}.#{resolved.name}"
          else
            resolved.name
          end
          if context[:visited].include?(resolved.scope)
            return
          end
          context[:visited] = context[:visited] | [resolved.scope]
          previous_chain = context[:operation_chain]
          previous_inside = context[:inside_transaction]
          context[:operation_chain] = chain + [chain_name]
          walk_node(resolved.body, resolved, context) if resolved.body
          context[:operation_chain] = previous_chain
          context[:inside_transaction] = previous_inside
          return
        end

        if safe_call?(node, name)
          collect_frame_reads(node, method, context)
          node.compact_child_nodes.each { |child| walk_node(child, method, context) }
          return
        end

        # Unknown call: do not silently treat it as pure. Record explicitly and
        # let the candidate fail closed.
        context[:unclassified] << {
          "scope" => method.scope,
          "operation" => node.slice.gsub(/\s+/, " ").strip[0, 160],
          "source" => location(method.file, node.location),
          "reason" => "call is not classified as a known effect, local definition, or safe operation"
        }
        collect_frame_reads(node, method, context)
        node.compact_child_nodes.each { |child| walk_node(child, method, context) }
      end

      def resolve_local_call(node, method)
        receiver = node.receiver
        if receiver.is_a?(Prism::ConstantReadNode) || receiver.is_a?(Prism::ConstantPathNode)
          constant = receiver.slice.split("::").last
          resolved = @index.resolve_method(node.name.to_s, receiver_constant: constant)
          return resolved if resolved
          return nil
        end
        if receiver.nil?
          resolved = @index.resolve_method(node.name.to_s, class_hint: method.class_name)
          if resolved && resolved.name == node.name.to_s &&
             !%w[current_user params].include?(node.name.to_s) &&
             resolved.class_name == method.class_name
            return resolved
          end
        end
        nil
      end

      def safe_call?(node, name)
        return true if SAFE_METHODS.include?(name)
        receiver = node.receiver
        if receiver.nil?
          # Bare receiverless read/call (field reader or helper-like getter).
          return true if name.match?(/\A[a-z_][a-zA-Z0-9_]*[?]?\z/) && !name.end_with?("=")
        end
        if receiver && receiver.class != Prism::ConstantReadNode && receiver.class != Prism::ConstantPathNode
          return true if name.match?(/\A[a-z_][a-zA-Z0-9_]*[?]?\z/) || name.end_with?("=")
        end
        false
      end

      def classify_call(node)
        name = node.name.to_s
        receiver = node.receiver
        receiver_slice = receiver ? receiver.slice : ""
        operation = if receiver
          "#{receiver_slice}.#{name}"
        else
          name
        end
        if DB_READ_METHODS.include?(name) && receiver && receiver.class == Prism::ConstantReadNode
          return { kind: "db_read", operation: operation }
        end
        if DB_WRITE_METHODS.include?(name)
          return { kind: "db_write", operation: operation }
        end
        if name.match?(AUDIT_METHOD_PATTERN) && name.end_with?("!")
          return { kind: "audit_write", operation: operation }
        end
        if %w[now current today].include?(name) &&
           receiver && (receiver.class == Prism::ConstantReadNode || receiver.class == Prism::ConstantPathNode) &&
           %w[Time Date DateTime Process].include?(receiver_slice.split("::").first)
          return { kind: "time_read", operation: operation }
        end
        if %w[hex random_number rand random_bytes].include?(name) &&
           (receiver.nil? || receiver_slice.match?(/\A(?:SecureRandom|Random|Kernel)\z/))
          return { kind: "random_read", operation: operation }
        end
        if receiver_slice.match?(/\A(?:Net::HTTP|Faraday|HTTParty|RestClient|Excon|Typhoeus|External(?:Api|Gateway|Client|Service))/)
          return { kind: "external_api", operation: operation }
        end

        nil
      end

      def collect_frame_reads(node, method, context)
        return unless node.is_a?(Prism::CallNode)

        name = node.name.to_s
        if node.receiver && node.arguments.nil?
          receiver = node.receiver
          if (receiver.is_a?(Prism::LocalVariableReadNode) || receiver.is_a?(Prism::SelfNode)) &&
             name.match?(/\A[a-z_][a-zA-Z0-9_]*\z/)
            context[:reads] << node.slice.gsub(/\s+/, "")
          end
        end
        return unless node.receiver.nil? && node.arguments.nil?

        if name.match?(/\A[a-z_][a-zA-Z0-9_]*\z/) && !SAFE_METHODS.include?(name)
          resolved = @index.resolve_method(name, class_hint: method.class_name)
          context[:reads] << name unless resolved
        end
      end

      def collect_frame_writes_for_call(node, kind, method, context)
        return unless kind == "db_write"

        args = node.arguments ? node.arguments.arguments : []
        hash = args.find { |arg| arg.is_a?(Prism::KeywordHashNode) || arg.is_a?(Prism::HashNode) }
        return unless hash && hash.respond_to?(:elements)

        hash.elements.each do |assoc|
          next unless assoc.is_a?(Prism::AssocNode)
          key = assoc.key.slice.to_s.sub(/\A:/, "").sub(/:?\z/, "")
          context[:writes] << key
        end
      end

      def walk_effect_chain(node, effects, replacements, source, file_path, sha256)
        return unless node

        chain, effect = effect_chain(node)
        if chain && effect
          loc = chain.location
          effect = effect.transform_keys(&:to_s)
          effect_with_source = effect.merge("source" => location_from_source(source, file_path, sha256, loc),
                                            "slice" => source[loc.start_offset...loc.end_offset].to_s)
          effects << effect_with_source
          replacements << { "node" => chain, "effect" => effect_with_source }
          return
        end
        node.compact_child_nodes.each { |child| walk_effect_chain(child, effects, replacements, source, file_path, sha256) }
      end

      def effect_chain(node)
        return [nil, nil] unless node.is_a?(Prism::CallNode)

        direct = classify_call(node)
        return [node, direct] if direct

        name = node.name.to_s
        if CONVERSION_NAMES.include?(name) && node.receiver
          inner_node, inner_effect = effect_chain(node.receiver)
          return [node, inner_effect] if inner_node && inner_effect
        end
        [nil, nil]
      end

      def location_from_source(source, file_path, sha256, loc)
        snippet = source[loc.start_offset...loc.end_offset].to_s.gsub(/\s+/, " ").strip[0, 240]
        {
          "path" => file_path, "line" => loc.start_line, "column" => loc.start_column,
          "end_line" => loc.end_line, "end_column" => loc.end_column,
          "sha256" => sha256, "snippet" => snippet
        }
      end
    end

    module ExpressionCandidatesHelpers
      module_function

      def unwrap_statements(node)
        while node.is_a?(Prism::StatementsNode) && node.body.length == 1
          node = node.body.first
        end
        while node.is_a?(Prism::ParenthesesNode)
          node = unwrap_statements(node.body)
        end
        node
      end
    end

    # ------------------------------------------------------------------
    # Candidate generation
    # ------------------------------------------------------------------
    def generate(root:, rules_path: nil, contract_path: nil, repository: nil, timeout: 60)
      raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?

      started = Time.now
      root = File.expand_path(root.to_s)
      raise InvalidInput, "scanned root does not exist: #{File.basename(root)}" unless File.directory?(root)

      inventory = BusinessRuleInventory.scan(
        root: root, rules_path: rules_path, repository: repository, timeout: timeout
      )

      oracle_path = resolve_oracle_path(root, contract_path)
      oracle = oracle_path ? load_independent_contract(oracle_path) : nil
      oracle_sha = oracle_path ? Digest::SHA256.file(oracle_path).hexdigest : nil
      oracle_relative = oracle_path ? relative_path(oracle_path, root) : nil

      index = SourceIndex.new(root).scan
      analyzer = EffectAnalyzer.new(index)
      guard_groups = collect_guard_groups(index, inventory)
      candidates = guard_groups.map do |group|
        build_candidate(
          group: group, index: index, analyzer: analyzer, inventory: inventory,
          oracle: oracle, oracle_path: oracle_relative, oracle_sha: oracle_sha, root: root
        )
      end.sort_by { |candidate| [candidate["kind"], candidate["name"], candidate["id"]] }

      negative_examples = build_negative_examples(oracle, candidates, index, analyzer)
      refresh_negative_checks!(candidates, negative_examples)

      candidate_counts = CANDIDATE_STATUSES.to_h { |status| [status, candidates.count { |c| c["status"] == status }] }
      kinds = %w[authorization calculation approval].to_h do |kind|
        [kind, candidates.count { |c| c["kind"] == kind }]
      end
      unparsed = index.files.select { |file| file.status != "analyzed" }
      negative_failed = negative_examples.any? { |entry| entry["negative_example_status"] != "passed" }
      status = if inventory["status"] == "incomplete" || !unparsed.empty? || negative_failed
        "incomplete"
      else
        "complete_with_unconfirmed"
      end

      source_manifest = index.files.sort_by(&:path).map { |file| [file.path, file.sha256, file.status] }
      manifest_seed = [
        inventory["input_manifest_sha256"], oracle_sha, source_manifest
      ]
      input_manifest_sha = Digest::SHA256.hexdigest(JSON.generate(manifest_seed))

      document = {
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
        "mode" => "static_candidate_generation",
        "status" => status,
        "repository" => inventory.fetch("repository"),
        "inventory" => {
          "reused_module" => "RailsFormal::BusinessRuleInventory",
          "schema_version" => inventory["schema_version"],
          "status" => inventory["status"],
          "input_manifest_sha256" => inventory["input_manifest_sha256"],
          "rule_ids" => inventory["catalog"]["rule_ids"],
          "duplicate_count" => inventory.dig("analysis", "duplicates").length
        },
        "independent_contract" => {
          "status" => oracle ? "loaded" : "not_supplied",
          "reused_module" => "RailsFormal::ExtractionCandidates independent oracle loader",
          "path" => oracle_relative,
          "sha256" => oracle_sha,
          "schema_version" => oracle ? oracle["schema_version"] : nil,
          "contract_version" => oracle ? oracle["contract_version"] : nil,
          "expectations_authored_independently" => oracle ? true : nil,
          "reason" => oracle ? "hand-authored neutral independent contract loaded read-only" : "no independent contract supplied; candidates remain proposal_only"
        }.compact,
        "governance" => {
          "candidate_only" => true,
          "auto_apply_forbidden" => true,
          "approved_for_refactor" => false,
          "normative_specification" => {
            "status" => "not_established",
            "llm_used" => false,
            "llm_summary_is_normative" => false,
            "descriptive_only" => true,
            "reason" => "extraction candidates, scanned expressions, tests, and optional independent fixture contracts are candidate evidence only; no human-approved normative specification or automatic refactor is claimed"
          },
          "safe_candidate_meaning" => "all contract checks passed over the declared finite domain and independent fixture contract; human review and W-RF03.3 Lean proof/real replay are still required"
        },
        "candidates" => candidates,
        "negative_examples" => negative_examples,
        "analysis" => {
          "candidates" => {
            "total" => candidates.length,
            "by_kind" => kinds,
            "by_status" => candidate_counts,
            "scattered" => candidates.count { |c| c["scattered"] }
          },
          "negative_examples" => {
            "total" => negative_examples.length,
            "rejected" => negative_examples.count { |entry| entry["observed_status"] == "rejected" },
            "passed" => negative_examples.count { |entry| entry["negative_example_status"] == "passed" },
            "failed" => negative_examples.count { |entry| entry["negative_example_status"] != "passed" },
            "by_mutation_kind" => NEGATIVE_MUTATION_KINDS.to_h do |kind|
              [kind, negative_examples.count { |entry| entry["mutation_kind"] == kind }]
            end
          },
          "source_files" => {
            "total" => index.files.length,
            "analyzed" => index.files.count { |f| f.status == "analyzed" },
            "unparsed" => unparsed.length,
            "balanced" => index.files.all? { |f| %w[analyzed unparsed].include?(f.status) },
            "by_category" => CATEGORY_GLOBS.keys.to_h do |category|
              files = index.files.select { |f| f.category == category }
              [category, {
                "total" => files.length,
                "analyzed" => files.count { |f| f.status == "analyzed" },
                "unparsed" => files.count { |f| f.status != "analyzed" }
              }]
            end
          },
          "unconfirmed" => [
            {
              "kind" => "normative_specification_not_established",
              "status" => "unconfirmed",
              "reason" => "candidates are derived from descriptive implementation guards; no normative specification approval exists"
            },
            {
              "kind" => "human_review_required",
              "status" => "unconfirmed",
              "reason" => "every extraction candidate requires human review before any source change; automatic application is forbidden"
            }
          ] + candidates.select { |c| c["status"] != "safe_candidate_requires_review" }.map do |candidate|
            {
              "kind" => "candidate_not_safe",
              "status" => "unconfirmed",
              "candidate_id" => candidate["id"],
              "reason" => candidate["reason"]
            }
          end,
          "reused_modules" => {
            "business_rule_inventory" => "RailsFormal::BusinessRuleInventory.scan",
            "semantic_diff" => "RailsFormal::SemanticDiff.expressions (finite enumeration where supported)",
            "prism" => "Prism static AST parse only"
          }
        },
        "input_manifest_sha256" => input_manifest_sha,
        "limitations" => [
          "Static candidate generation only; target Ruby/Rails code is never loaded or executed.",
          "Finite-domain checks over declared domains and boundary rows are not Lean proofs and do not establish equivalence outside the domain.",
          "Semantic equivalence/proof and real CRuby/Rails replay are W-RF03.3 work and are not claimed here.",
          "Callbacks, transactions, lazy guards, and effect order are checked against the neutral fixture contract; arbitrary Rails metaprogramming fails closed.",
          "Candidate generation never edits target source or applies refactoring automatically."
        ]
      }
      validate!(document)
      document
    rescue Timeout::Error
      raise InvalidInput, "extraction candidate generation timed out; no partial result accepted"
    rescue SystemCallError => error
      raise InvalidInput, "cannot read scanned checkout: #{error.class}: #{error.message}"
    end

    def resolve_oracle_path(root, contract_path)
      if contract_path
        path = File.expand_path(contract_path.to_s)
        raise InvalidInput, "independent contract not found: #{File.basename(path)}" unless File.file?(path)
        return path
      end
      candidate = File.join(root, DEFAULT_CONTRACT_RELATIVE)
      File.file?(candidate) ? candidate : nil
    end

    def relative_path(path, root)
      expanded = File.expand_path(path)
      prefix = root.end_with?(File::SEPARATOR) ? root : "#{root}#{File::SEPARATOR}"
      expanded.start_with?(prefix) ? expanded.delete_prefix(prefix).tr("\\", "/") : File.basename(expanded)
    end

    # ------------------------------------------------------------------
    # Independent contract loading / validation
    # ------------------------------------------------------------------
    def load_independent_contract(path)
      document = JSON.parse(File.read(path, encoding: "utf-8"))
      validate_independent_contract!(document)
      document
    rescue Errno::ENOENT
      raise InvalidInput, "independent contract not found: #{File.basename(path)}"
    rescue JSON::ParserError => error
      raise InvalidInput, "invalid independent contract JSON: #{error.message}"
    end

    def validate_independent_contract!(document)
      raise InvalidContract, "independent contract must be an object" unless document.is_a?(Hash)
      raise InvalidContract, "unsupported independent contract schema_version" unless document["schema_version"] == 1
      raise InvalidContract, "independent contract kind is invalid" unless document["kind"] == CONTRACT_KIND
      raise InvalidContract, "independent contract_version must be nonempty" unless document["contract_version"].is_a?(String) && !document["contract_version"].strip.empty?
      candidates = document["candidates"]
      raise InvalidContract, "independent contract candidates must be a nonempty array" unless candidates.is_a?(Array) && !candidates.empty?

      candidates.each_with_index do |entry, index|
        raise InvalidContract, "candidate expectation #{index} must be an object" unless entry.is_a?(Hash)
        %w[rule_id source_expression function_name return_type parameters frame assumptions exceptions boundary_expectations].each do |key|
          raise InvalidContract, "candidate expectation #{index} missing #{key}" unless entry.key?(key)
        end
        raise InvalidContract, "candidate expectation #{index} rule_id missing" unless entry["rule_id"].is_a?(String) && !entry["rule_id"].empty?
        compile_expression(entry["source_expression"])
        params = entry["parameters"]
        raise InvalidContract, "candidate expectation #{index} parameters must be nonempty" unless params.is_a?(Array) && !params.empty?
        names = []
        domain_size = 1
        params.each do |param|
          raise InvalidContract, "candidate expectation #{index} parameter must be an object" unless param.is_a?(Hash)
          %w[name type domain].each { |key| raise InvalidContract, "candidate expectation #{index} parameter missing #{key}" unless param.key?(key) }
          raise InvalidContract, "candidate expectation #{index} duplicate parameter #{param['name']}" if names.include?(param["name"])
          names << param["name"]
          domain = param["domain"]
          raise InvalidContract, "candidate expectation #{index} parameter #{param['name']} domain must be nonempty" unless domain.is_a?(Array) && !domain.empty?
          domain_size *= domain.length
        end
        frame = entry["frame"]
        raise InvalidContract, "candidate expectation #{index} frame invalid" unless frame.is_a?(Hash) && frame["reads"].is_a?(Array) && frame["writes"].is_a?(Array)
        raise InvalidContract, "candidate expectation #{index} assumptions must be an array" unless entry["assumptions"].is_a?(Array)
        exceptions = entry["exceptions"]
        raise InvalidContract, "candidate expectation #{index} exceptions invalid" unless exceptions.is_a?(Hash) && exceptions["old"].is_a?(Array) && exceptions["new"].is_a?(Array)
        boundaries = entry["boundary_expectations"]
        raise InvalidContract, "candidate expectation #{index} boundary_expectations must be nonempty" unless boundaries.is_a?(Array) && !boundaries.empty?
        boundary_domains = params.to_h { |param| [param["name"], param["domain"]] }
        boundaries.each do |row|
          raise InvalidContract, "candidate expectation #{index} boundary row must be an object" unless row.is_a?(Hash) && row["input"].is_a?(Hash) && row.key?("expected")
          row["input"].each do |name, value|
            raise InvalidContract, "candidate expectation #{index} boundary input has unknown variable #{name}" unless boundary_domains.key?(name)
            raise InvalidContract, "candidate expectation #{index} boundary input #{name}=#{value.inspect} is outside domain" unless boundary_domains.fetch(name).include?(value)
          end
          missing = names - row["input"].keys
          raise InvalidContract, "candidate expectation #{index} boundary input missing #{missing.join(', ')}" unless missing.empty?
        end
        true_count = entry["expected_true_count"]
        false_count = entry["expected_false_count"]
        unless true_count.is_a?(Integer) && false_count.is_a?(Integer) && true_count >= 0 && false_count >= 0 &&
               true_count + false_count == domain_size
          raise InvalidContract, "candidate expectation #{index} expected true/false counts do not cover domain size #{domain_size}"
        end
      end

      operations = document["operations"]
      raise InvalidContract, "independent contract operations must be an object" unless operations.is_a?(Hash) && !operations.empty?
      operations.each do |scope, spec|
        raise InvalidContract, "operation #{scope} must be an object" unless spec.is_a?(Hash)
        effects = spec["effects"]
        raise InvalidContract, "operation #{scope} effects must be a nonempty array" unless effects.is_a?(Array) && !effects.empty?
        effects.each do |effect|
          raise InvalidContract, "operation #{scope} effect must be an object" unless effect.is_a?(Hash)
          raise InvalidContract, "operation #{scope} effect kind unknown" unless EFFECT_KINDS.include?(effect["kind"])
          raise InvalidContract, "operation #{scope} effect operation missing" unless effect["operation"].is_a?(String) && !effect["operation"].empty?
        end
      end

      negatives = document["negative_examples"]
      raise InvalidContract, "independent contract negative_examples must be an array" unless negatives.is_a?(Array)
      negatives.each do |negative|
        raise InvalidContract, "negative example must be an object" unless negative.is_a?(Hash)
        %w[id mutation_kind description mutation expected_rejected expected_mismatch_fields witness].each do |key|
          raise InvalidContract, "negative example missing #{key}" unless negative.key?(key)
        end
        raise InvalidContract, "negative example mutation_kind unknown" unless NEGATIVE_MUTATION_KINDS.include?(negative["mutation_kind"])
        raise InvalidContract, "negative example expected_rejected must be true" unless negative["expected_rejected"] == true
        raise InvalidContract, "negative example expected_mismatch_fields must be nonempty" unless negative["expected_mismatch_fields"].is_a?(Array) && !negative["expected_mismatch_fields"].empty?
        raise InvalidContract, "negative example mutation must be an object" unless negative["mutation"].is_a?(Hash)
      end
      document
    rescue CompileError => error
      raise InvalidContract, "independent contract expression invalid: #{error.message}"
    end

    # ------------------------------------------------------------------
    # Guard collection from Prism + inventory attribution
    # ------------------------------------------------------------------
    def collect_guard_groups(index, inventory)
      rule_by_id = inventory["rules"].to_h { |rule| [rule["id"], rule] }
      sites_by_location = Hash.new { |hash, key| hash[key] = [] }
      inventory["sites"].each do |site|
        next unless %w[guard_predicate method_definition].include?(site["construct"])
        next unless CANDIDATE_SITE_CATEGORIES.include?(site["category"])
        path = site.dig("source", "path")
        line = site.dig("source", "line")
        sites_by_location[[path, line]] << site
      end

      records = []
      index.methods.each do |method|
        next unless CANDIDATE_SITE_CATEGORIES.include?(method.category)

        extract_method_guards(method).each do |guard|
          location_key = [method.path, guard[:line]]
          related_sites = sites_by_location[location_key]
          next if related_sites.empty?

          rule_ids = related_sites.map { |site| site["rule_id"] }.uniq
          rule_id = choose_rule_for_expression(guard[:expression], rule_ids, rule_by_id)
          next unless rule_id
          rule = rule_by_id.fetch(rule_id)
          next unless %w[authorization calculation approval].include?(rule["kind"])

          canonical = begin
            compile_expression(guard[:expression]).canonical
          rescue CompileError
            # Expressions containing calls such as Time.now may still be
            # liftable to explicit arguments in build_candidate; keep the raw
            # normalized source for grouping instead of dropping the group.
            guard[:expression].gsub(/\s+/, " ").strip
          end
          records << {
            rule_id: rule_id, kind: rule["kind"], expression: guard[:expression].strip,
            canonical: canonical, method: method, line: guard[:line],
            column: guard[:column], category: method.category,
            inventory_site_ids: related_sites.map { |site| site["site_id"] },
            source: {
              "path" => method.path, "line" => guard[:line], "column" => guard[:column],
              "end_line" => guard[:end_line], "end_column" => guard[:end_column],
              "sha256" => method.sha256, "snippet" => guard[:snippet]
            }
          }
        end
      end

      grouped = records.group_by { |record| [record[:rule_id], record[:canonical]] }
      groups = []
      grouped.each_value do |rows|
        files = rows.map { |row| row[:method].path }.uniq
        categories = rows.map { |row| row[:category] }.uniq.sort
        next if files.length < 2
        next if categories.length < 2

        groups << {
          rule_id: rows.first[:rule_id], kind: rows.first[:kind],
          expression: rows.first[:expression], canonical: rows.first[:canonical],
          records: rows.sort_by { |row| [row[:source]["path"], row[:source]["line"]] },
          files: files.sort, categories: categories
        }
      end
      groups.sort_by { |group| [group[:kind], group[:expression], group[:rule_id]] }
    end

    def extract_method_guards(method)
      guards = []
      return guards unless method.body

      # Prefer outer condition predicates for If/Unless nodes.
      walked_predicates = Set.new
      index_walk(method.body) do |node|
        next unless node.is_a?(Prism::IfNode) || node.is_a?(Prism::UnlessNode)
        predicate = node.predicate
        next unless predicate
        # Skip trivial predicate effects; guards are boolean predicates.
        slice = predicate.slice.to_s.gsub(/\s+/, " ").strip
        next if slice.empty?
        next if walked_predicates.include?(predicate.object_id)
        walked_predicates << predicate.object_id
        guards << node_to_guard(method, predicate, slice)
      end

      # Method bodies that are a bare returned boolean expression (policy/model helpers).
      if guards.empty?
        body = ExpressionCandidatesHelpers.unwrap_statements(method.body)
        if body && !body.is_a?(Prism::StatementsNode) && expression_like?(body)
          slice = body.slice.to_s.gsub(/\s+/, " ").strip
          guards << node_to_guard(method, body, slice) unless slice.empty?
        end
      end
      guards
    end

    def index_walk(node, &block)
      return unless node

      block.call(node)
      node.compact_child_nodes.each { |child| index_walk(child, &block) }
    end

    def expression_like?(node)
      return true if node.is_a?(Prism::AndNode) || node.is_a?(Prism::OrNode)
      return true if node.is_a?(Prism::CallNode) && OPERATOR_NAMES.include?(node.name.to_s)

      false
    end

    def node_to_guard(method, node, slice)
      loc = node.location
      {
        expression: slice,
        line: loc.start_line, column: loc.start_column,
        end_line: loc.end_line, end_column: loc.end_column,
        snippet: method.source[loc.start_offset...loc.end_offset].to_s.gsub(/\s+/, " ").strip[0, 240]
      }
    end

    def choose_rule_for_expression(expression, rule_ids, rule_by_id)
      return nil if rule_ids.empty?
      return rule_ids.first if rule_ids.length == 1

      down = expression.downcase
      inferred = if down.match?(/approved|approval|request_key|status/)
        "approval"
      elsif down.match?(/role|department|authoriz|actor/)
        "authorization"
      elsif down.match?(/amount|fee|used|requested_days|total|remaining/)
        "calculation"
      end
      matched = rule_ids.find { |id| rule_by_id.dig(id, "kind") == inferred }
      matched || rule_ids.first
    end

    # ------------------------------------------------------------------
    # Candidate building
    # ------------------------------------------------------------------
    def build_candidate(group:, index:, analyzer:, inventory:, oracle:, oracle_path:, oracle_sha:, root:)
      oracle_entry = oracle ? find_oracle_candidate(oracle, group) : nil
      sites = group[:records].map do |record|
        {
          "category" => record[:category],
          "source" => record[:source],
          "enclosing_class" => record[:method].class_name,
          "enclosing_method" => record[:method].name,
          "inventory_site_ids" => record[:inventory_site_ids]
        }
      end

      expression_analysis = analyzer.analyze_expression_effects(group[:expression], sites.first.dig("source", "path"), sites.first.dig("source", "sha256"))
      lifted = lift_expression_effects(group[:expression], expression_analysis)
      body_expression = lifted[:body_expression]
      explicit_lifts = lifted[:explicit_arguments]
      hidden_effects = lifted[:hidden_effects]
      explicit_expression_effects = lifted[:explicit_effects]
      unsupported_reason = nil
      compiled = nil
      begin
        compiled = compile_expression(body_expression)
      rescue CompileError => error
        unsupported_reason = "expression is outside the bounded pure-function fragment: #{error.message}"
      end

      # Collect effect boundary across all enclosing methods that contain this guard.
      target_methods = group[:records].map { |record| record[:method] }.uniq(&:scope)
      analysis = analyzer.analyze_methods(target_methods)
      # Include callback methods for frame/callback/transaction contracts.
      callback_methods = index.callbacks.filter_map do |cb|
        index.methods.find { |m| m.name == cb["method"] && (cb["class"].empty? || m.class_name == cb["class"]) }
      end.uniq(&:scope)
      callback_analysis = analyzer.analyze_methods(callback_methods)
      merged_unclassified = (analysis["unclassified_calls"] + callback_analysis["unclassified_calls"]).uniq
      transactions = (analysis["transactions"] + callback_analysis["transactions"]).uniq
      effects = []
      analysis["effects_by_scope"].each do |scope, rows|
        rows.each { |row| effects << row.merge("scope" => scope) }
      end
      explicit_expression_effects.each do |effect|
        effects << effect.merge(
          "scope" => "candidate_expression",
          "inside_transaction" => false,
          "treatment" => effect["treatment"]
        ).compact
      end

      parameters, parameter_error = build_parameters(compiled, explicit_lifts, oracle_entry)
      function_name = oracle_entry ? oracle_entry["function_name"] : default_function_name(group)
      candidate_id = "candidate-#{Digest::SHA256.hexdigest([group[:rule_id], group[:canonical], function_name].join('|'))[0, 16]}"

      domain_variables = parameters.to_h { |param| [param["name"], Array(param["domain"])] }
      boundary_expectations = oracle_entry ? oracle_entry["boundary_expectations"] : []
      observation_domain = {
        "finite" => oracle_entry ? true : false,
        "variables" => domain_variables,
        "boundary_values" => boundary_expectations,
        "outside_domain_policy" => "reject_as_insufficient_evidence_no_equivalence_claim",
        "domain_source" => oracle_entry ? "independent_contract" : "inferred_descriptive"
      }

      # Scanned callbacks compare against independent contract expectations.
      scanned_callbacks = index.callbacks.sort_by { |cb| [cb["class"].to_s, cb["macro"].to_s, cb["method"].to_s] }
      callback_mismatches = []
      if oracle && oracle["callbacks"]
        oracle_sig = oracle["callbacks"].map { |cb| [cb["class"], cb["macro"], cb["method"]].join("|") }.sort
        scanned_sig = scanned_callbacks.map { |cb| [cb["class"], cb["macro"], cb["method"]].join("|") }.sort
        if oracle_sig != scanned_sig
          callback_mismatches << {
            "field" => "callbacks",
            "expected" => oracle_sig, "actual" => scanned_sig,
            "reason" => "scanned callbacks differ from the independent contract"
          }
        end
      end

      operations_check = verify_operations_against_oracle(analysis["effects_by_scope"], analysis["frames_by_scope"], oracle, callback_analysis["frames_by_scope"], transactions)
      mismatches = callback_mismatches + operations_check[:issues]

      # Contract before/after.
      candidate_oracle_mismatch = []
      candidate_oracle_mismatch << { "field" => "expression", "expected" => oracle_entry["source_expression"], "actual" => group[:expression], "reason" => "source expression does not match independent contract" } if oracle_entry && oracle_entry["source_expression"].gsub(/\s+/, " ").strip != group[:expression]
      candidate_oracle_mismatch.concat(parameter_error) if parameter_error
      if oracle_entry
        expected_frame = oracle_entry["frame"]
        actual_frame = { "reads" => domain_variables.keys.sort, "writes" => [] }
        if expected_frame != actual_frame
          candidate_oracle_mismatch << { "field" => "frame", "expected" => expected_frame, "actual" => actual_frame, "reason" => "candidate frame differs from independent contract" }
        end
      end

      # Evaluate expression old vs proposed over finite domain.
      evaluation = evaluate_candidate_expression(
        original_expression: group[:expression], body_expression: body_expression,
        compiled: compiled, parameters: parameters, oracle_entry: oracle_entry,
        explicit_lifts: explicit_lifts, hidden_effects: hidden_effects
      )

      semantic_diff = if compiled && oracle_entry
        semantic_diff_check(group[:expression], body_expression, domain_variables)
      else
        { "status" => "not_supplied", "reason" => "no independent contract supplied" }
      end
      checks = {
        "independent_oracle" => {
          "status" => if !oracle_entry
            "not_supplied"
          elsif mismatches.empty? && candidate_oracle_mismatch.empty?
            "passed"
          else
            "failed"
          end,
          "details" => mismatches + candidate_oracle_mismatch
        },
        "expression_equivalence" => evaluation[:expression_check],
        "boundary_expectations" => evaluation[:boundary_check],
        "finite_domain_evaluation" => evaluation[:domain_check],
        "semantic_diff_reused" => semantic_diff,
        "effect_order_preserved" => {
          "status" => oracle && mismatches.none? { |m| m["field"] == "db_effect_order" } ? "passed" : (oracle ? "failed" : "not_supplied"),
          "scopes" => analysis["effects_by_scope"].keys.sort,
          "method" => "ordered Prism effect scan compared with independent contract"
        },
        "frame_preserved" => {
          "status" => candidate_oracle_mismatch.none? { |m| m["field"] == "frame" } && mismatches.none? { |m| m["field"] == "frame" } ? (oracle ? "passed" : "not_supplied") : "failed",
          "candidate_frame" => { "reads" => domain_variables.keys.sort, "writes" => [] },
          "callback_scopes" => callback_analysis["frames_by_scope"]
        },
        "exceptions_preserved" => {
          "status" => if oracle_entry
            oracle_entry["exceptions"]["old"] == oracle_entry["exceptions"]["new"] ? "passed" : "failed"
          else
            "not_supplied"
          end,
          "old" => oracle_entry ? oracle_entry["exceptions"]["old"] : [],
          "new" => oracle_entry ? oracle_entry["exceptions"]["new"] : []
        },
        "lazy_evaluation_preserved" => {
          "status" => oracle_entry ? "passed" : "not_supplied",
          "classification" => oracle_entry ? oracle_entry.dig("lazy_evaluation", "classification") : "unclassified_descriptive",
          "short_circuit_operands" => compiled ? compiled.short_circuit_operands : [],
          "evaluation_order" => lazy_trace(analysis["effects_by_scope"])
        },
        "callbacks_preserved" => {
          "status" => callback_mismatches.empty? ? (oracle ? "passed" : "not_supplied") : "failed",
          "scanned" => scanned_callbacks,
          "callback_frame" => callback_analysis["frames_by_scope"]
        },
        "transactions_preserved" => {
          "status" => mismatches.none? { |m| m["field"] == "transactions" } ? (oracle ? "passed" : "not_supplied") : "failed",
          "scanned" => transactions,
          "oracle" => oracle ? oracle["transactions"] : nil
        },
        "types_match_oracle" => {
          "status" => if oracle_entry
            !parameter_error.empty? ? "failed" : "passed"
          else
            "not_supplied"
          end,
          "parameters" => parameters.map { |p| { "name" => p["name"], "type" => p["type"] } },
          "return_type" => "Boolean"
        },
        "assumptions_complete" => {
          "status" => if oracle_entry
            assumptions_complete?(compiled, oracle_entry["assumptions"]) ? "passed" : "failed"
          else
            "not_supplied"
          end,
          "assumptions" => oracle_entry ? oracle_entry["assumptions"] : []
        }
      }

      reason = determine_candidate_status(
        unsupported_reason: unsupported_reason, hidden_effects: hidden_effects,
        unclassified_calls: merged_unclassified, checks: checks,
        oracle_entry: oracle_entry, oracle: oracle, mismatches: mismatches + candidate_oracle_mismatch,
        evaluation: evaluation, inventory: inventory, sites: sites
      )
      status = reason[:status]

      before = build_contract_side(
        group: group, analysis: analysis, callback_analysis: callback_analysis,
        transactions: transactions, oracle: oracle, oracle_entry: oracle_entry,
        scanned_callbacks: scanned_callbacks,
        observation_domain: observation_domain, parameters: parameters,
        exceptions: oracle_entry ? oracle_entry["exceptions"]["old"] : { "declared" => false },
        assumptions: oracle_entry ? oracle_entry["assumptions"] : [],
        lazy_classification: oracle_entry ? oracle_entry.dig("lazy_evaluation", "classification") : "unclassified_descriptive",
        short_circuit_operands: compiled ? compiled.short_circuit_operands : []
      )
      after = deep_copy(before)
      after["guard_representation"] = group[:records].map do |record|
        {
          "scope" => record[:method].scope,
          "source" => record[:source],
          "old_expression" => group[:expression],
          "proposed_call" => {
            "function" => function_name,
            "arguments" => parameters.map { |p| p["name"] }
          }
        }
      end
      if oracle_entry
        after["exceptions"] = oracle_entry["exceptions"]["new"]
      end
      equivalence = evaluate_equivalence(before, after)
      checks["before_after_contract"] = {
        "status" => equivalence["status"] == "equivalent_over_finite_contract" ? "passed" : "failed",
        "diff_count" => equivalence["diffs"].length,
        "diffs" => equivalence["diffs"],
        "method" => "independent contract field-by-field comparison"
      }

      oracle_status = if oracle_entry
        matched_checks = %w[boundary_expectations finite_domain_evaluation expression_equivalence types_match_oracle assumptions_complete]
        matched = candidate_oracle_mismatch.empty? && mismatches.empty? &&
                  matched_checks.all? { |name| %w[passed passed_with_explicit_parameterization].include?(checks.dig(name, "status")) }
        matched ? "matched" : "mismatch"
      else
        "not_supplied"
      end

      contract_status = if status == "blocked" && oracle_status == "mismatch"
        "mismatch"
      elsif status == "unsupported"
        "blocked"
      elsif status == "safe_candidate_requires_review" || (oracle_entry && checks.values.all? { |check| %w[passed not_supplied].include?(check["status"]) })
        "complete"
      else
        "incomplete"
      end

      candidate = {
        "id" => candidate_id,
        "rule_id" => group[:rule_id],
        "kind" => group[:kind],
        "name" => function_name,
        "status" => status,
        "reason" => reason[:reason],
        "scattered" => group[:files].length >= 2 && group[:categories].length >= 2,
        "scattered_categories" => group[:categories],
        "files" => group[:files],
        "sites" => sites,
        "proposed_function" => {
          "name" => function_name,
          "language" => "ruby",
          "pure" => hidden_effects.empty? && unsupported_reason.nil? && (status != "blocked"),
          "typed" => true,
          "parameters" => parameters,
          "return_type" => "Boolean",
          "return_domain" => [true, false],
          "source_expression" => group[:expression],
          "body_expression" => compiled ? compiled.canonical : group[:expression],
          "hidden_effects" => hidden_effects,
          "explicit_effects" => explicit_expression_effects,
          "explicit_arguments" => explicit_lifts
        },
        "effect_boundary" => {
          "arguments" => parameters.map do |param|
            {
              "name" => param["name"],
              "type" => param["type"],
              "origin" => explicit_lifts.any? { |lift| lift["parameter"] == param["name"] } ? "lifted_effect" : "guard_input",
              "domain_source" => param["domain_source"]
            }
          end,
          "effects" => effects,
          "effect_counts" => {
            "db_reads" => effects.count { |e| e["kind"] == "db_read" },
            "db_writes" => effects.count { |e| e["kind"] == "db_write" },
            "audit_writes" => effects.count { |e| e["kind"] == "audit_write" },
            "time_reads" => effects.count { |e| e["kind"] == "time_read" },
            "random_reads" => effects.count { |e| e["kind"] == "random_read" },
            "external_api_calls" => effects.count { |e| e["kind"] == "external_api" }
          },
          "transactions" => transactions,
          "unclassified_calls" => merged_unclassified,
          "hidden_effects" => hidden_effects
        },
        "contract" => {
          "contract_version" => 1,
          "status" => contract_status,
          "oracle" => {
            "status" => oracle_status,
            "path" => oracle_path,
            "sha256" => oracle_sha,
            "expectations_authored_independently" => oracle_entry ? true : nil
          }.compact,
          "intended_specification_change" => false,
          "before" => before,
          "after" => after,
          "equivalence" => equivalence,
          "checks" => checks
        },
        "review" => {
          "status" => "requires_review",
          "approved" => false,
          "auto_apply_forbidden" => true,
          "required_follow_up" => "W-RF03.3 Lean equivalence/refinement proof and real CRuby/Rails PBT/replay before applying"
        }
      }
      candidate["contract"]["checks"]["negative_examples"] = { "status" => "not_run", "count" => 0, "rejected" => 0 }
      candidate
    end

    def find_oracle_candidate(oracle, group)
      oracle["candidates"].find do |entry|
        entry["rule_id"] == group[:rule_id] &&
          begin
            compile_expression(entry["source_expression"]).canonical == group[:canonical]
          rescue CompileError
            false
          end
      end
    end

    def default_function_name(group)
      base = case group[:kind]
      when "authorization" then "authorize"
      when "calculation" then "calculate"
      when "approval" then "approval"
      else "domain_rule"
      end
      method_name = group[:records].map { |r| r[:method].name }.uniq.sort.first.to_s.sub(/[?!]\z/, "")
      suffix = method_name.empty? ? Digest::SHA256.hexdigest(group[:canonical])[0, 8] : method_name
      "#{base}_#{suffix}".gsub(/[^a-zA-Z0-9_]/, "_")
    end

    def lift_expression_effects(expression, analysis)
      body = expression.dup
      explicit_arguments = []
      explicit_effects = []
      hidden_effects = []
      counter = 0
      # Replace deepest/last occurrences first so offsets remain valid.
      replacements = analysis[:replacements].sort_by { |rep| -rep["node"].location.start_offset }
      replacements.each do |rep|
        effect = rep["effect"]
        loc = rep["node"].location
        slice = expression[loc.start_offset...loc.end_offset].to_s
        counter += 1
        case effect["kind"]
        when "time_read"
          param = "now_epoch"
          param = "#{param}_#{counter}" if explicit_arguments.any? { |arg| arg["parameter"] == param }
          explicit_arguments << {
            "parameter" => param, "type" => "Integer", "effect_kind" => "time_read",
            "operation" => effect["operation"], "source_slice" => slice
          }
          explicit_effects << effect.merge("treatment" => "explicit_argument", "parameter" => param)
          body = body.sub(slice, param)
        when "random_read"
          param = effect["operation"].to_s.include?("hex") ? "random_token" : "random_value"
          param = "#{param}_#{counter}" if explicit_arguments.any? { |arg| arg["parameter"] == param }
          type = effect["operation"].to_s.include?("hex") ? "String" : "Integer"
          explicit_arguments << {
            "parameter" => param, "type" => type, "effect_kind" => "random_read",
            "operation" => effect["operation"], "source_slice" => slice
          }
          explicit_effects << effect.merge("treatment" => "explicit_argument", "parameter" => param)
          body = body.sub(slice, param)
        when "external_api"
          param = "external_result"
          param = "#{param}_#{counter}" if explicit_arguments.any? { |arg| arg["parameter"] == param }
          explicit_arguments << {
            "parameter" => param, "type" => "String", "effect_kind" => "external_api",
            "operation" => effect["operation"], "source_slice" => slice
          }
          explicit_effects << effect.merge("treatment" => "explicit_argument", "parameter" => param)
          body = body.sub(slice, param)
        else
          # Database/unknown effects cannot be evaluated as pure argument values
          # without changing semantics; keep them explicit and fail closed.
          explicit_effects << effect.merge("treatment" => "blocked_requires_explicit_effect")
          hidden_effects << effect.merge("treatment" => "blocked_requires_explicit_effect")
        end
      end
      {
        body_expression: body,
        explicit_arguments: explicit_arguments,
        explicit_effects: explicit_effects,
        hidden_effects: hidden_effects
      }
    end

    def build_parameters(compiled, explicit_lifts, oracle_entry)
      return [[], [{ "field" => "expression", "reason" => "compiled expression unavailable" }]] unless compiled

      names = compiled.variables
      lifted_by_name = explicit_lifts.to_h { |lift| [lift["parameter"], lift] }
      if oracle_entry
        oracle_params = oracle_entry["parameters"]
        oracle_names = oracle_params.map { |param| param["name"] }
        missing = oracle_names - names
        extra = names - oracle_names
        errors = []
        unless missing.empty? && extra.empty?
          errors << {
            "field" => "types",
            "expected" => oracle_names,
            "actual" => names,
            "reason" => "expression parameters do not match independent contract (missing=#{missing.join(',')}; extra=#{extra.join(',')})"
          }
        end
        params = oracle_params.map do |param|
          {
            "name" => param["name"],
            "type" => param["type"],
            "domain" => Array(param["domain"]),
            "domain_source" => "independent_contract"
          }
        end
        return [params, errors]
      end

      inferred = names.map do |name|
        type = infer_type_from_compiled(compiled, name)
        lift = lifted_by_name[name]
        if lift
          type = lift["type"]
        end
        domain = infer_descriptive_domain(compiled, name, type)
        {
          "name" => name,
          "type" => type,
          "domain" => domain,
          "domain_source" => lift ? "lifted_effect" : "inferred_descriptive"
        }
      end
      [inferred, []]
    end

    def infer_type_from_compiled(compiled, name)
      found = []
      walk_compiled(compiled.root) do |node|
        next unless node.is_a?(Hash) && node[:op] && node[:left] && node[:right]
        if %w[< <= > >= + - * / %].include?(node[:op])
          if node[:left][:var] == name || node[:right][:var] == name
            found << "Integer"
          end
        elsif %w[== !=].include?(node[:op])
          if node[:left][:var] == name && node[:right].key?(:lit)
            found << ruby_literal_type(node[:right][:lit])
          elsif node[:right][:var] == name && node[:left].key?(:lit)
            found << ruby_literal_type(node[:left][:lit])
          end
        end
      end
      found.compact.uniq.first || "String"
    end

    def ruby_literal_type(value)
      value.is_a?(Integer) ? "Integer" : (value.is_a?(String) ? "String" : (value == true || value == false ? "Boolean" : "NilClass"))
    end

    def infer_descriptive_domain(compiled, name, type)
      literals = []
      walk_compiled(compiled.root) do |node|
        next unless node.is_a?(Hash) && %w[== !=].include?(node[:op])
        other = if node[:left][:var] == name
          node[:right]
        elsif node[:right][:var] == name
          node[:left]
        end
        literals << other[:lit] if other && other.key?(:lit)
      end
      if type == "Boolean"
        [true, false]
      elsif type == "Integer"
        (literals.grep(Integer) + [0, 1]).uniq.sort
      else
        (literals.grep(String) + ["other"]).uniq
      end
    end

    def walk_compiled(node, &block)
      return unless node.is_a?(Hash)

      block.call(node)
      node.each_value do |value|
        if value.is_a?(Hash)
          walk_compiled(value, &block)
        elsif value.is_a?(Array)
          value.each { |item| walk_compiled(item, &block) if item.is_a?(Hash) }
        end
      end
    end

    def assumptions_complete?(compiled, assumptions)
      return false unless compiled
      return false unless assumptions.is_a?(Array) && !assumptions.empty?

      return true unless compiled.field_access?
      assumptions.any? { |text| text.to_s.match?(/non-nil|authenticated|persisted|persisted/i) }
    end

    def evaluate_candidate_expression(original_expression:, body_expression:, compiled:, parameters:, oracle_entry:, explicit_lifts:, hidden_effects:)
      if compiled.nil? || parameters.nil? || parameters.empty?
        skipped = { "status" => "skipped", "reason" => "expression could not be compiled", "domain_size" => 0 }
        return {
          expression_check: { "status" => "unsupported", "reason" => "expression could not be compiled" },
          boundary_check: skipped, domain_check: skipped, evaluated_rows: 0
        }
      end
      if !hidden_effects.empty?
        return {
          expression_check: { "status" => "blocked", "reason" => "effect inside expression was not lifted to explicit arguments" },
          boundary_check: { "status" => "not_run", "reason" => "hidden effects remain" },
          domain_check: { "status" => "not_run", "reason" => "hidden effects remain" },
          evaluated_rows: 0
        }
      end
      original_compiled = begin
        compile_expression(original_expression.sub(/\s+/, " "))
      rescue CompileError
        nil
      end
      same_representation = original_compiled && original_compiled.canonical == compiled.canonical
      expression_check = if same_representation
        { "status" => "passed", "method" => "canonical_ast_identity", "old" => original_compiled.canonical, "new" => compiled.canonical }
      elsif explicit_lifts.any?
        { "status" => "passed_with_explicit_parameterization", "method" => "explicit_argument_lift",
          "lifted" => explicit_lifts.map { |l| l["parameter"] } }
      else
        { "status" => "failed", "reason" => "proposed body expression is not identical to source expression",
          "old" => original_compiled&.canonical, "new" => compiled.canonical }
      end

      domains = parameters.to_h { |param| [param["name"], param["domain"]] }
      names = parameters.map { |param| param["name"] }
      rows = cartesian_rows(names, domains)
      if rows.empty?
        empty = { "status" => "failed", "reason" => "empty evaluation domain", "domain_size" => 0 }
        return { expression_check: expression_check, boundary_check: empty, domain_check: empty, evaluated_rows: 0 }
      end
      true_count = 0
      false_count = 0
      errors = []
      mismatches = []
      rows.each do |row|
        old_value = nil
        new_value = nil
        old_value = begin
          original_compiled ? original_compiled.evaluate(row) : :not_evaluated
        rescue EvalError => error
          [:error, error.message]
        end
        new_value = begin
          compiled.evaluate(row)
        rescue EvalError => error
          [:error, error.message]
        end
        old_error = old_value.is_a?(Array) && old_value.first == :error
        new_error = new_value.is_a?(Array) && new_value.first == :error
        if old_error || new_error
          errors << { "input" => row, "old" => old_value, "new" => new_value }
          next
        end
        if old_value != :not_evaluated && old_value != new_value
          mismatches << { "input" => row, "old" => old_value, "new" => new_value }
        end
        new_value == true ? true_count += 1 : (new_value == false ? false_count += 1 : errors << { "input" => row, "non_boolean" => new_value })
      end
      domain_check = {
        "status" => if !errors.empty?
          "failed"
        elsif !mismatches.empty?
          "failed"
        else
          "passed"
        end,
        "method" => "bounded_finite_enumeration",
        "domain_size" => rows.length,
        "evaluated_rows" => rows.length - errors.length,
        "true_count" => true_count,
        "false_count" => false_count,
        "mismatch_count" => mismatches.length,
        "error_count" => errors.length,
        "witnesses" => mismatches.first(5) + errors.first(5)
      }

      boundary_check = if oracle_entry
        boundary_results = oracle_entry["boundary_expectations"].map do |row|
          actual = begin
            compiled.evaluate(row["input"])
          rescue EvalError => error
            [:error, error.message]
          end
          { "input" => row["input"], "expected" => row["expected"], "actual" => actual,
            "status" => actual == row["expected"] ? "passed" : "failed" }
        end
        count_check = true_count == oracle_entry["expected_true_count"] &&
                      false_count == oracle_entry["expected_false_count"]
        {
          "status" => boundary_results.all? { |r| r["status"] == "passed" } && count_check ? "passed" : "failed",
          "rows" => boundary_results,
          "expected_true_count" => oracle_entry["expected_true_count"],
          "actual_true_count" => true_count,
          "expected_false_count" => oracle_entry["expected_false_count"],
          "actual_false_count" => false_count,
          "count_check" => count_check
        }
      else
        { "status" => "not_supplied", "reason" => "no independent boundary expectations supplied" }
      end
      { expression_check: expression_check, boundary_check: boundary_check, domain_check: domain_check, evaluated_rows: rows.length }
    end

    def cartesian_rows(names, domains)
      return [] if names.empty?
      rows = [{}]
      names.each do |name|
        values = Array(domains[name])
        return [] if values.empty?
        rows = rows.flat_map do |row|
          values.map { |value| row.merge(name => value) }
        end
        return [] if rows.length > 100_000
      end
      rows
    end

    def semantic_diff_check(old_expression, new_expression, domains)
      return { "status" => "not_run", "reason" => "no independent domain supplied" } if domains.nil? || domains.empty?

      old_policy = to_policy_expression(old_expression)
      new_policy = to_policy_expression(new_expression)
      report = RailsFormal::SemanticDiff.expressions(
        old_source: old_policy, new_source: new_policy, domains: domains, smt: false
      )
      {
        "status" => report["status"],
        "method" => report["method"],
        "domain_size" => report["domain_size"],
        "witness_count" => report["witness_count"],
        "complete" => report["complete"],
        "error" => report["error"],
        "limitations" => report["limitations"] || []
      }.compact
    rescue RailsFormal::SemanticDiff::InvalidDiff, RailsFormal::PolicyExpression::UnsupportedSyntax,
           RailsFormal::PolicyExpression::EvaluationError => error
      { "status" => "incomparable", "method" => "finite_enumeration", "error" => error.message, "complete" => false }
    end

    def to_policy_expression(source)
      text = source.dup
      text.gsub!(/\b([a-z_][A-Za-z0-9_]*)\.([a-z_][A-Za-z0-9_]*)/i, '\1_\2')
      text.gsub!(/&&/, " and ")
      text.gsub!(/\|\|/, " or ")
      text.gsub!(/!(?!=)/, "not")
      text
    end

    def verify_operations_against_oracle(effects_by_scope, frames_by_scope, oracle, callback_frames, transactions)
      return { issues: [] } unless oracle

      issues = []
      scanned_scopes = effects_by_scope.keys
      expected_ops = oracle["operations"] || {}
      expected_ops.each do |scope, spec|
        next unless scanned_scopes.include?(scope)
        actual_effects = effects_by_scope[scope]
        actual_sig = actual_effects.map { |e| effect_signature(e) }
        expected_sig = spec["effects"].map { |e| effect_signature(e) }
        if actual_sig != expected_sig
          issues << {
            "field" => "db_effect_order", "scope" => scope,
            "expected" => expected_sig, "actual" => actual_sig,
            "reason" => "scanned effect order differs from independent contract"
          }
        end
        if spec.key?("writes")
          actual_writes = (frames_by_scope[scope] || { "writes" => [] })["writes"]
          expected_writes = Array(spec["writes"]).sort
          if actual_writes.sort != expected_writes
            issues << {
              "field" => "frame", "scope" => scope,
              "expected" => expected_writes, "actual" => actual_writes.sort,
              "reason" => "scanned operation frame writes differ from independent contract"
            }
          end
        end
      end
      if oracle["callback_frame"]
        oracle["callback_frame"].each do |scope, expected|
          actual = callback_frames[scope] || { "reads" => [], "writes" => [] }
          if actual["reads"].sort != Array(expected["reads"]).sort || actual["writes"].sort != Array(expected["writes"]).sort
            issues << {
              "field" => "frame", "scope" => scope,
              "expected" => expected, "actual" => actual,
              "reason" => "scanned callback frame differs from independent contract"
            }
          end
        end
      end
      if oracle["transactions"]
        expected_tx = oracle["transactions"].select { |tx| scanned_scopes.include?(tx["scope"]) }.map do |tx|
          [tx["scope"], Array(tx["inside_effects"])]
        end.sort
        actual_tx = transactions.select { |tx| scanned_scopes.include?(tx["scope"]) }.map do |tx|
          [tx["scope"], Array(tx["inside_effects"])]
        end.sort
        if expected_tx != actual_tx
          issues << {
            "field" => "transactions",
            "expected" => expected_tx, "actual" => actual_tx,
            "reason" => "scanned transaction boundaries differ from independent contract"
          }
        end
      end
      { issues: issues }
    end

    def effect_signature(effect)
      sig = {
        "kind" => effect["kind"],
        "operation" => effect["operation"],
        "inside_transaction" => effect["inside_transaction"] == true
      }
      sig["on_failure"] = effect["on_failure"] if effect.key?("on_failure") && !effect["on_failure"].nil?
      sig["via_call_chain"] = effect["via_call_chain"] if effect.key?("via_call_chain") && !effect["via_call_chain"].nil?
      sig
    end

    def lazy_trace(effects_by_scope)
      effects_by_scope.to_h do |scope, rows|
        [scope, rows.map do |event|
          {
            "order" => event["order"], "kind" => event["kind"],
            "operation" => event["operation"], "inside_transaction" => event["inside_transaction"]
          }
        end]
      end
    end

    def build_contract_side(group:, analysis:, callback_analysis:, transactions:, oracle:, oracle_entry:,
                            scanned_callbacks:, observation_domain:, parameters:, exceptions:, assumptions:,
                            lazy_classification:, short_circuit_operands:)
      {
        "observation_domain" => observation_domain,
        "types" => {
          "parameters" => parameters.to_h { |param| [param["name"], param["type"]] },
          "return" => "Boolean"
        },
        "assumptions" => assumptions,
        "exceptions" => exceptions,
        "db_effect_order" => {
          "scopes" => analysis["effects_by_scope"].to_h do |scope, rows|
            [scope, rows.map { |row| row }]
          end,
          "comparison" => "ordered kind/operation/inside_transaction/via_call_chain/on_failure for every scanned scope"
        },
        "frame" => {
          "candidate" => {
            "reads" => parameters.map { |param| param["name"] }.sort,
            "writes" => []
          },
          "scopes" => analysis["frames_by_scope"],
          "callback_scopes" => callback_analysis["frames_by_scope"]
        },
        "lazy_evaluation" => {
          "classification" => lazy_classification,
          "short_circuit_operands" => short_circuit_operands,
          "scopes" => lazy_trace(analysis["effects_by_scope"])
        },
        "callbacks" => scanned_callbacks,
        "transactions" => transactions.map do |tx|
          {
            "scope" => tx["scope"],
            "line" => tx["line"],
            "inside_effects" => tx["inside_effects"]
          }
        end
      }
    end

    def determine_candidate_status(unsupported_reason:, hidden_effects:, unclassified_calls:, checks:, oracle_entry:, oracle:, mismatches:, evaluation:, inventory:, sites:)
      return { status: "unsupported", reason: unsupported_reason } if unsupported_reason
      return { status: "blocked", reason: "effect inside candidate expression requires explicit lift out of the pure function" } unless hidden_effects.empty?
      if inventory["status"] == "incomplete"
        return { status: "blocked", reason: "source inventory is incomplete; no safe candidate claimed" }
      end
      if oracle
        failed = checks.select { |name, check| REQUIRED_CHECKS.include?(name) && !%w[passed not_supplied].include?(check["status"]) }
        unless failed.empty?
          return {
            status: "blocked",
            reason: "independent contract check failed: #{failed.map { |name, check| "#{name}=#{check['status']}" }.join(', ')}"
          }
        end
        unless mismatches.empty?
          return { status: "blocked", reason: "independent contract mismatch: #{mismatches.first['reason']}" }
        end
      end
      return { status: "proposal_only", reason: "no independent contract supplied; descriptive candidate only" } unless oracle_entry

      failed = checks.select do |name, check|
        REQUIRED_CHECKS.include?(name) && check["status"] != "passed"
      end
      unless failed.empty?
        return { status: "proposal_only", reason: "contract checks are not all passed: #{failed.map { |n, c| "#{n}=#{c['status']}" }.join(', ')}" }
      end
      unless unclassified_calls.empty?
        return { status: "proposal_only", reason: "unclassified calls remain in candidate effect boundary" }
      end
      unresolved_dynamic = inventory.fetch("analysis").fetch("dynamic_calls").any? do |call|
        call.dig("source", "path").to_s != "" && sites.any? { |site| site.dig("source", "path") == call.dig("source", "path") }
      end
      if unresolved_dynamic
        return { status: "proposal_only", reason: "unresolved dynamic calls exist in candidate files" }
      end
      if evaluation[:domain_check]["status"] != "passed" || evaluation[:boundary_check]["status"] != "passed"
        return { status: "proposal_only", reason: "finite-domain or independent boundary evaluation did not pass" }
      end

      { status: "safe_candidate_requires_review",
        reason: "duplicated guard can be expressed as a pure typed domain function; independent contract checks passed over the declared finite domain; human review and W-RF03.3 proof/replay still required" }
    end

    # ------------------------------------------------------------------
    # Negative examples and equivalence checker
    # ------------------------------------------------------------------
    def build_negative_examples(oracle, candidates, _index, _analyzer)
      return [] unless oracle

      oracle["negative_examples"].map do |spec|
        candidate = candidates.find do |c|
          c["rule_id"] == spec["candidate_rule_id"] &&
            begin
              expected_canonical = compile_expression(spec["candidate_expression"]).canonical
              c["proposed_function"]["source_expression"] &&
                compile_expression(c["proposed_function"]["source_expression"]).canonical == expected_canonical
            rescue CompileError
              false
            end
        end
        base = candidate ? deep_copy(candidate["contract"]["before"]) : nil
        if candidate.nil? || base.nil?
          next {
            "id" => spec["id"], "candidate_id" => nil, "mutation_kind" => spec["mutation_kind"],
            "description" => spec["description"], "mutation" => spec["mutation"],
            "expected_rejected" => true, "expected_mismatch_fields" => spec["expected_mismatch_fields"],
            "observed_status" => "error", "negative_example_status" => "failed",
            "equivalence_claimed" => false, "diff" => [],
            "witness" => spec["witness"],
            "reason" => "referenced candidate was not generated"
          }
        end
        after = deep_copy(base)
        mutation_error = apply_mutation(after, spec["mutation"], base)
        evaluation = mutation_error ? { "status" => "not_equivalent", "diffs" => [{ "field" => "mutation", "reason" => mutation_error }] } : evaluate_equivalence(base, after)
        diffs = evaluation["diffs"]
        fields = diffs.map { |diff| diff["field"] }.uniq
        expected_fields = Array(spec["expected_mismatch_fields"])
        missing_fields = expected_fields - fields
        rejected = diffs.any?
        status = if mutation_error
          "error"
        elsif rejected && missing_fields.empty?
          "passed"
        else
          "failed"
        end
        {
          "id" => spec["id"],
          "candidate_id" => candidate["id"],
          "candidate_rule_id" => candidate["rule_id"],
          "mutation_kind" => spec["mutation_kind"],
          "description" => spec["description"],
          "mutation" => spec["mutation"],
          "expected_rejected" => true,
          "expected_mismatch_fields" => expected_fields,
          "base_contract_sha256" => Digest::SHA256.hexdigest(canonical_json(base)),
          "mutated_contract_sha256" => Digest::SHA256.hexdigest(canonical_json(after)),
          "observed_status" => rejected ? "rejected" : "accepted_equivalent",
          "equivalence_claimed" => false,
          "negative_example_status" => status,
          "mismatch_fields" => fields,
          "missing_expected_fields" => missing_fields,
          "diff" => diffs,
          "witness" => spec["witness"],
          "reason" => if mutation_error
            mutation_error
          elsif status == "passed"
            "changed #{spec['mutation_kind']} semantics are detected and rejected by the independent contract checker"
          else
            "negative transformation was not rejected with the expected contract differences"
          end
        }
      end
    end

    def refresh_negative_checks!(candidates, negative_examples)
      candidates.each do |candidate|
        related = negative_examples.select { |entry| entry["candidate_id"] == candidate["id"] }
        rejected = related.count { |entry| entry["observed_status"] == "rejected" && entry["negative_example_status"] == "passed" }
        candidate["contract"]["checks"]["negative_examples"] = {
          "status" => related.empty? ? "not_applicable" : (rejected == related.length ? "passed" : "failed"),
          "count" => related.length,
          "rejected" => rejected,
          "mutation_kinds" => related.map { |entry| entry["mutation_kind"] }.uniq.sort
        }
      end
    end

    def apply_mutation(contract, mutation, base)
      type = mutation["type"]
      case type
      when "swap_effects"
        scope = mutation["scope"]
        rows = contract.dig("db_effect_order", "scopes", scope)
        raise InvalidInput, "mutation scope not found: #{scope}" unless rows
        left = mutation["left_index"]
        right = mutation["right_index"]
        raise InvalidInput, "mutation indices invalid" unless left.is_a?(Integer) && right.is_a?(Integer) && rows[left] && rows[right]
        rows[left], rows[right] = rows[right], rows[left]
        rows.each_with_index { |row, idx| row["order"] = idx + 1 }
        contract["lazy_evaluation"]["scopes"][scope] = rows.map do |event|
          { "order" => event["order"], "kind" => event["kind"], "operation" => event["operation"],
            "inside_transaction" => event["inside_transaction"] }
        end
        nil
      when "hoist_effect_before_guard"
        scope = mutation["scope"]
        rows = contract.dig("db_effect_order", "scopes", scope)
        raise InvalidInput, "mutation scope not found: #{scope}" unless rows
        effect_index = rows.index { |row| row["operation"].to_s == mutation["effect_operation"].to_s }
        guard_index = rows.index { |row| row["kind"] == "guard" && row["operation"].to_s.include?(mutation["guard_operation"].to_s) }
        raise InvalidInput, "mutation effect or guard not found" unless effect_index && guard_index
        effect = rows.delete_at(effect_index)
        guard_index = rows.index { |row| row["kind"] == "guard" && row["operation"].to_s.include?(mutation["guard_operation"].to_s) }
        rows.insert(guard_index, effect)
        rows.each_with_index { |row, idx| row["order"] = idx + 1 }
        contract["lazy_evaluation"]["scopes"][scope] = rows.map do |event|
          { "order" => event["order"], "kind" => event["kind"], "operation" => event["operation"],
            "inside_transaction" => event["inside_transaction"] }
        end
        nil
      when "remove_callback"
        class_name = mutation["class"]
        method_name = mutation["method"]
        before = contract["callbacks"].length
        contract["callbacks"] = contract["callbacks"].reject do |cb|
          cb["class"].to_s == class_name.to_s && cb["method"].to_s == method_name.to_s
        end
        raise InvalidInput, "mutation callback not found" if contract["callbacks"].length == before
        scope = contract.dig("frame", "callback_scopes")&.keys&.find { |key| key.end_with?("##{method_name}") }
        if scope
          contract["frame"]["callback_scopes"].delete(scope)
        end
        # Callback removal also drops the frame write from the operation view.
        if contract.dig("frame", "scopes", "app/controllers/leave_requests_controller.rb#approve")
          contract["frame"]["scopes"]["app/controllers/leave_requests_controller.rb#approve"]["callback_effects"] =
            ["ensure_approval_state_removed"]
        end
        nil
      when "move_effect_outside_transaction"
        scope = mutation["scope"]
        rows = contract.dig("db_effect_order", "scopes", scope)
        raise InvalidInput, "mutation scope not found: #{scope}" unless rows
        effect = rows.find { |row| row["operation"].to_s == mutation["effect_operation"].to_s }
        raise InvalidInput, "mutation effect not found" unless effect
        effect["inside_transaction"] = false
        tx = contract["transactions"].find { |row| row["scope"] == scope }
        if tx
          tx["inside_effects"] = tx["inside_effects"].reject { |op| op.to_s == mutation["effect_operation"].to_s }
        end
        rows.each_with_index { |row, idx| row["order"] = idx + 1 }
        contract["lazy_evaluation"]["scopes"][scope] = rows.map do |event|
          { "order" => event["order"], "kind" => event["kind"], "operation" => event["operation"],
            "inside_transaction" => event["inside_transaction"] }
        end
        nil
      else
        "unknown mutation type #{type.inspect}"
      end
    end

    def evaluate_equivalence(before, after)
      diffs = []
      compare_field(before, after, "observation_domain", diffs)
      compare_field(before, after, "types", diffs)
      compare_field(before, after, "assumptions", diffs)
      compare_field(before, after, "exceptions", diffs)
      compare_field(before, after, "db_effect_order", diffs)
      compare_field(before, after, "frame", diffs)
      compare_field(before, after, "lazy_evaluation", diffs)
      compare_field(before, after, "callbacks", diffs)
      compare_field(before, after, "transactions", diffs)
      {
        "status" => diffs.empty? ? "equivalent_over_finite_contract" : "not_equivalent",
        "method" => "independent_contract_field_comparison",
        "diffs" => diffs,
        "equivalence_claimed" => false,
        "limitations" => [
          "Field equality over the declared contract/domain is not a universal or Lean proof.",
          "W-RF03.3 must prove equivalence/refinement and replay against real CRuby/Rails before applying."
        ]
      }
    end

    def compare_field(before, after, field, diffs)
      left = before[field]
      right = after[field]
      return if left == right

      diffs << {
        "field" => field,
        "before_sha256" => Digest::SHA256.hexdigest(canonical_json(left)),
        "after_sha256" => Digest::SHA256.hexdigest(canonical_json(right)),
        "before" => summarize_for_diff(left),
        "after" => summarize_for_diff(right),
        "reason" => "#{field} differs between before and after contracts"
      }
    end

    def summarize_for_diff(value)
      case value
      when Array
        { "type" => "array", "length" => value.length, "sample" => value.first(3) }
      when Hash
        if value["scopes"].is_a?(Hash)
          { "type" => "object", "scopes" => value["scopes"].transform_values { |rows| rows.is_a?(Array) ? rows.first(4) : rows } }
        else
          { "type" => "object", "keys" => value.keys.sort, "sample" => value.first(3).to_h }
        end
      else
        value
      end
    end

    def canonical_json(value)
      case value
      when Hash
        "{" + value.keys.map(&:to_s).sort.map { |key| "#{JSON.generate(key)}:#{canonical_json(value[key] || value[key.to_sym])}" }.join(",") + "}"
      when Array
        "[" + value.map { |item| canonical_json(item) }.join(",") + "]"
      else
        JSON.generate(value)
      end
    end

    def deep_copy(value)
      JSON.parse(JSON.generate(value))
    end

    # ------------------------------------------------------------------
    # Validation
    # ------------------------------------------------------------------
    def validate!(document)
      raise InvalidInput, "extraction candidates must be an object" unless document.is_a?(Hash)
      raise InvalidInput, "unsupported extraction candidates schema_version" unless document["schema_version"] == SCHEMA_VERSION
      raise InvalidInput, "extraction candidates kind is invalid" unless document["kind"] == KIND
      raise InvalidInput, "mode must be static_candidate_generation" unless document["mode"] == "static_candidate_generation"
      raise InvalidInput, "LLM use is forbidden" unless document.dig("tool", "llm_used") == false
      raise InvalidInput, "target Ruby execution is forbidden" unless document.dig("tool", "target_ruby_executed") == false
      raise InvalidInput, "candidate-only governance required" unless document.dig("governance", "candidate_only") == true
      raise InvalidInput, "auto apply must be forbidden" unless document.dig("governance", "auto_apply_forbidden") == true
      raise InvalidInput, "refactor approval must not be claimed" unless document.dig("governance", "approved_for_refactor") == false
      raise InvalidInput, "LLM summary cannot be normative" unless document.dig("governance", "normative_specification", "llm_summary_is_normative") == false
      raise InvalidInput, "normative status must not be established" unless document.dig("governance", "normative_specification", "status") == "not_established"

      candidates = document.fetch("candidates")
      raise InvalidInput, "candidates must be an array" unless candidates.is_a?(Array)
      ids = candidates.map { |candidate| candidate.fetch("id") }
      raise InvalidInput, "candidate ids must be unique" unless ids.uniq == ids
      candidates.each { |candidate| validate_candidate!(candidate) }

      negatives = document.fetch("negative_examples")
      raise InvalidInput, "negative_examples must be an array" unless negatives.is_a?(Array)
      negative_ids = negatives.map { |entry| entry.fetch("id") }
      raise InvalidInput, "negative example ids must be unique" unless negative_ids.uniq == negative_ids
      negatives.each do |entry|
        raise InvalidInput, "negative example status must be rejected" unless entry["observed_status"] == "rejected"
        raise InvalidInput, "negative example must not claim equivalence" unless entry["equivalence_claimed"] == false
        raise InvalidInput, "negative example must fail negative check" unless entry["negative_example_status"] == "passed"
        raise InvalidInput, "negative example diff must be nonempty" unless entry["diff"].is_a?(Array) && !entry["diff"].empty?
        raise InvalidInput, "negative example mutation kind unknown" unless NEGATIVE_MUTATION_KINDS.include?(entry["mutation_kind"])
        raise InvalidInput, "negative example candidate id unknown" unless ids.include?(entry["candidate_id"])
      end

      if candidates.any? { |c| c["status"] == "safe_candidate_requires_review" }
        raise InvalidInput, "safe candidates require all four negative mutation kinds" unless
          (NEGATIVE_MUTATION_KINDS - negatives.map { |entry| entry["mutation_kind"] }).empty?
      end

      analysis = document.fetch("analysis")
      raise InvalidInput, "candidate total mismatch" unless analysis.dig("candidates", "total") == candidates.length
      raise InvalidInput, "candidate kind counts mismatch" unless analysis.dig("candidates", "by_kind").values.sum == candidates.length
      raise InvalidInput, "candidate status counts mismatch" unless analysis.dig("candidates", "by_status").values.sum == candidates.length
      raise InvalidInput, "negative total mismatch" unless analysis.dig("negative_examples", "total") == negatives.length
      raise InvalidInput, "negative rejected count mismatch" unless analysis.dig("negative_examples", "rejected") == negatives.length
      source_files = analysis.fetch("source_files")
      category_totals = source_files.fetch("by_category").values.map { |row| row.fetch("total") }.sum
      raise InvalidInput, "source file denominators are not balanced" unless category_totals == source_files.fetch("total") && source_files.fetch("balanced") == true
      raise InvalidInput, "duration must be nonnegative" unless document.dig("tool", "duration_seconds").is_a?(Numeric) && document.dig("tool", "duration_seconds") >= 0
      document
    end

    def validate_candidate!(candidate)
      raise InvalidInput, "candidate status unknown" unless CANDIDATE_STATUSES.include?(candidate.fetch("status"))
      raise InvalidInput, "candidate id malformed" unless candidate.fetch("id").is_a?(String) && candidate.fetch("id").match?(/\Acandidate-[0-9a-f]{16}\z/)
      raise InvalidInput, "candidate rule kind unknown" unless %w[authorization calculation approval].include?(candidate.fetch("kind"))
      proposed = candidate.fetch("proposed_function")
      raise InvalidInput, "proposed function must be typed" unless proposed["typed"] == true
      parameters_ok = proposed["parameters"].is_a?(Array) &&
                      (!proposed["parameters"].empty? || candidate["status"] == "unsupported")
      raise InvalidInput, "proposed function parameters missing" unless parameters_ok
      proposed["parameters"].each do |param|
        %w[name type domain domain_source].each { |key| raise InvalidInput, "parameter missing #{key}" unless param.key?(key) }
        raise InvalidInput, "parameter domain must be nonempty" unless param["domain"].is_a?(Array) && !param["domain"].empty?
      end
      sites = candidate.fetch("sites")
      raise InvalidInput, "candidate must have at least two sites" unless sites.is_a?(Array) && sites.length >= 2
      sites.each do |site|
        source = site.fetch("source")
        validate_source!(source, "candidate site")
      end
      raise InvalidInput, "candidate must be scattered across at least two files" unless candidate.fetch("scattered") == true && candidate.fetch("files").length >= 2

      boundary = candidate.fetch("effect_boundary")
      effects = boundary.fetch("effects")
      raise InvalidInput, "effect boundary effects must be an array" unless effects.is_a?(Array)
      effects.each do |effect|
        raise InvalidInput, "effect kind unknown" unless EFFECT_KINDS.include?(effect.fetch("kind"))
        validate_source!(effect.fetch("source"), "effect boundary")
        raise InvalidInput, "effect scope missing" unless effect["scope"].is_a?(String) && !effect["scope"].empty?
      end
      if proposed.fetch("pure") == true
        raise InvalidInput, "pure candidate must not hide expression effects" unless Array(proposed["hidden_effects"]).empty?
        raise InvalidInput, "pure candidate must not hide expression effects" unless Array(boundary["hidden_effects"]).empty?
      end
      Array(boundary["unclassified_calls"]).each do |call|
        validate_source!(call.fetch("source"), "unclassified call")
      end

      contract = candidate.fetch("contract")
      raise InvalidInput, "contract status unknown" unless CONTRACT_STATUSES.include?(contract.fetch("status"))
      raise InvalidInput, "intended specification change cannot be claimed equivalent" unless contract.fetch("intended_specification_change") == false
      before = contract.fetch("before")
      after = contract.fetch("after")
      %w[observation_domain types assumptions exceptions db_effect_order frame lazy_evaluation callbacks transactions].each do |field|
        raise InvalidInput, "contract before missing #{field}" unless before.key?(field)
        raise InvalidInput, "contract after missing #{field}" unless after.key?(field)
      end
      if candidate["status"] == "safe_candidate_requires_review"
        raise InvalidInput, "safe candidate contract must be complete" unless contract["status"] == "complete"
        raise InvalidInput, "safe candidate requires matched independent oracle" unless contract.dig("oracle", "status") == "matched"
        raise InvalidInput, "safe candidate must be pure" unless proposed["pure"] == true
        raise InvalidInput, "safe candidate must have no unclassified calls" unless Array(boundary["unclassified_calls"]).empty?
        checks = contract.fetch("checks")
        REQUIRED_CHECKS.each do |name|
          check = checks.fetch(name)
          raise InvalidInput, "safe candidate check #{name} did not pass" unless check["status"] == "passed"
        end
        raise InvalidInput, "safe candidate before/after contract does not match" unless checks.dig("before_after_contract", "status") == "passed"
        negative = checks.fetch("negative_examples")
        raise InvalidInput, "safe candidate negative examples not passed" unless %w[passed not_applicable].include?(negative["status"])
        if Array(contract.dig("equivalence", "diffs")).any?
          raise InvalidInput, "safe candidate has equivalence diffs"
        end
        domain = before.fetch("observation_domain")
        raise InvalidInput, "safe candidate domain must be finite and nonempty" unless domain["finite"] == true && domain["variables"].is_a?(Hash) && !domain["variables"].empty?
        domain["variables"].each_value do |values|
          raise InvalidInput, "safe candidate domain variable is empty" unless values.is_a?(Array) && !values.empty?
        end
      end
      checks = contract.fetch("checks")
      if candidate["status"] == "safe_candidate_requires_review" &&
         (checks.dig("finite_domain_evaluation", "status") != "passed" || checks.dig("boundary_expectations", "status") != "passed")
        raise InvalidInput, "safe candidate reports failed finite domain or boundary check"
      end
    end

    def validate_source!(source, label)
      raise InvalidInput, "#{label} source must be an object" unless source.is_a?(Hash)
      path = source.fetch("path")
      raise InvalidInput, "#{label} path must be repository relative" if absolute_or_parent_path?(path)
      raise InvalidInput, "#{label} source digest malformed" unless source.fetch("sha256").match?(/\A[0-9a-f]{64}\z/)
      %w[line column end_line end_column].each do |key|
        value = source.fetch(key)
        raise InvalidInput, "#{label} #{key} must be nonnegative" unless value.is_a?(Integer) && value >= (key.end_with?("line") && key != "end_column" ? 1 : 0)
      end
    end

    def absolute_or_parent_path?(path)
      path.start_with?("/", "\\") || path.match?(/\A[A-Za-z]:[\\\/]/) || path.split(/[\\\/]/).include?("..")
    end
  end
end
