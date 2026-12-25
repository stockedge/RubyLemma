# frozen_string_literal: true

require "digest"
require "json"
require "ripper"

begin
  require "prism"
rescue LoadError
  # Ripper is the fail-closed fallback when Prism is unavailable.
end

module RailsFormal
  # Issue #125 (GAP.125.1 / GAP.125.2 and the appended Ruby acceptance addendum):
  # real Prism/Ripper AST analysis for dynamic Ruby constructs, RBS-vs-Ruby
  # mismatch checks, explicit deterministic-boundary classification for
  # exceptions/time and runtime-sensitive features, and denominator-complete
  # coverage accounting over a neutral Ruby corpus.
  #
  # The module never silently accepts dynamic dispatch, RBS inconsistencies,
  # exception/time behavior or unknown syntax. Unsupported constructs stay in
  # the coverage denominator and are reported as unsupported/rejected/
  # dynamic_blocked with source spans.
  module Gap125RubyCoverage
    SCHEMA_VERSION = 1
    ISSUE_ID = 125
    WORK_IDS = %w[GAP.125.1 GAP.125.2].freeze
    SUBSET_PROFILE = "ruby125-deterministic-pure-subset/1"
    ANALYSIS_KIND = "rails_formal_gap_125_ruby_analysis"
    COVERAGE_KIND = "rails_formal_gap_125_ruby_coverage"
    RBS_CHECK_KIND = "rails_formal_gap_125_rbs_check"

    COVERAGE_STATUSES = %w[supported unsupported rejected dynamic_blocked].freeze

    DYNAMIC_CALL_NAMES = %w[
      send public_send __send__ define_method define_singleton_method
      eval instance_eval class_eval module_eval instance_exec class_exec
      const_get const_set remove_const const_missing
      binding remove_method undef_method
    ].freeze

    DYNAMIC_DEF_NAMES = %w[method_missing respond_to_missing?].freeze

    DYNAMIC_KIND_MAP = {
      "send" => "dynamic_dispatch",
      "public_send" => "dynamic_dispatch",
      "__send__" => "dynamic_dispatch",
      "define_method" => "dynamic_method_definition",
      "define_singleton_method" => "dynamic_method_definition",
      "method_missing" => "method_missing",
      "respond_to_missing?" => "method_missing",
      "eval" => "dynamic_eval",
      "instance_eval" => "dynamic_eval",
      "class_eval" => "dynamic_eval",
      "module_eval" => "dynamic_eval",
      "instance_exec" => "dynamic_eval",
      "class_exec" => "dynamic_eval",
      "const_get" => "dynamic_constant",
      "const_set" => "dynamic_constant",
      "const_missing" => "dynamic_constant",
      "binding" => "dynamic_binding",
      "remove_method" => "dynamic_method_mutation",
      "undef_method" => "dynamic_method_mutation"
    }.freeze

    TIME_METHODS = %w[now today current].freeze

    UNIVERSAL_METHODS = %w[
      == != === eql? equal? nil? class inspect to_s respond_to? is_a? kind_of?
      instance_of? frozen? hash object_id send __send__ public_send tap then
    ].freeze

    KERNEL_METHODS = %w[
      raise fail puts print p warn sprintf format require require_relative
      attr_reader attr_writer attr_accessor include extend prepend private
      protected public module_function block_given? lambda proc loop catch
      throw binding eval respond_to? is_a? kind_of? instance_of? nil? class
      frozen? equal? eql? hash object_id send __send__ public_send
      initialize initialize_copy method_missing respond_to_missing?
      Integer Float String Array Hash Rational Complex
      BigDecimal Date Time DateTime
    ].freeze

    BUILTIN_METHODS = {
      "Integer" => %w[
        + - * / % ** < <= > >= == != <=> & | ^ << >> ~ -@ +@
        abs ceil floor round truncate to_i to_f to_s to_r inspect
        div modulo remainder fdiv divmod gcd lcm even? odd? zero? positive?
        negative? between? times upto downto step succ pred next chr ord
        bit_length digits magnitude clamp coerce
      ],
      "Float" => %w[
        + - * / % ** < <= > >= == != <=> abs ceil floor round truncate
        to_i to_f to_s to_r inspect nan? infinite? finite? zero? positive?
        negative? between? round
      ],
      "Rational" => %w[+ - * / % ** < <= > >= == != <=> abs to_i to_f to_s to_r],
      "String" => %w[
        + * << length size bytesize empty? start_with? end_with? include?
        upcase downcase capitalize swapcase strip lstrip rstrip chomp chomp!
        split reverse sub gsub tr to_i to_f to_s to_sym inspect each_char
        each_line chars bytes lines [] slice byteslice match match? =~ !~
      ],
      "Symbol" => %w[to_s to_sym to_proc length size empty? start_with? end_with? match? =~],
      "bool" => %w[to_s inspect ! & | ^ == !=],
      "Array" => %w[
        length size empty? first last [] at fetch push pop shift unshift
        include? index each map select reject filter reduce inject sum min max
        sort sort_by uniq compact flatten zip join to_a to_h
      ],
      "Hash" => %w[
        length size empty? keys values [] fetch key? has_key? include? each
        each_pair map select reject merge transform_keys transform_values to_h
        dig default delete
      ],
      "Date" => %w[year month day wday yday strftime to_s to_time to_datetime + - next_day prev_day],
      "Time" => %w[year month day hour min sec wday yday strftime to_s to_i to_f to_date utc?],
      "Regexp" => %w[match? =~ match source options],
      "BigDecimal" => %w[round ceil floor truncate to_i to_f to_s abs],
      "Numeric" => %w[+ - * / % ** < <= > >= == != abs to_i to_f to_s],
      "Object" => %w[== != nil? class inspect to_s respond_to? is_a? kind_of? instance_of? frozen? hash object_id]
    }.freeze

    ALLOWED_NODE_CLASSES = %w[
      ProgramNode StatementsNode DefNode ClassNode ModuleNode
      ConstantReadNode ConstantPathNode ConstantWriteNode ConstantPathWriteNode
      ConstantOperatorWriteNode ConstantOrWriteNode ConstantAndWriteNode
      LocalVariableReadNode LocalVariableWriteNode LocalVariableOperatorWriteNode
      LocalVariableOrWriteNode LocalVariableAndWriteNode
      InstanceVariableReadNode InstanceVariableWriteNode InstanceVariableOperatorWriteNode
      InstanceVariableOrWriteNode InstanceVariableAndWriteNode
      IntegerNode FloatNode RationalNode StringNode InterpolatedStringNode
      EmbeddedStatementsNode SymbolNode InterpolatedSymbolNode TrueNode FalseNode
      NilNode SelfNode ArrayNode HashNode AssocNode KeywordHashNode SplatNode
      CallNode ArgumentsNode BlockNode BlockParameterNode BlockParametersNode
      BlockArgumentNode BlockLocalVariableNode NumberedParametersNode
      ItLocalVariableReadNode ItParametersNode IfNode UnlessNode ElseNode
      AndNode OrNode ParenthesesNode ReturnNode RangeNode
      RequiredParameterNode OptionalParameterNode RestParameterNode
      KeywordParameterNode OptionalKeywordParameterNode
      RequiredKeywordParameterNode KeywordRestParameterNode BlockParameterNode
      ParametersNode ForwardingParameterNode ForwardingArgumentsNode
      BeginNode RescueNode EnsureNode RetryNode RedoNode BreakNode NextNode
      YieldNode SuperNode ForwardingSuperNode LambdaNode
      RegularExpressionNode InterpolatedRegularExpressionNode
      MatchLastLineNode MatchWriteNode AliasNode AliasMethodNode UndefNode
      RescueModifierNode ImplicitNode
    ].freeze

    class InvalidInput < ArgumentError; end
    class MissingFile < StandardError; end

    module_function

    def normalize_rel(path)
      path.to_s.tr("\\", "/").sub(%r{\A\./}, "")
    end

    def node_class_name(node)
      return "" if node.nil?

      node.class.name.to_s.split("::").last
    rescue StandardError
      ""
    end

    def safe_slice(node)
      return "" if node.nil?

      node.respond_to?(:slice) ? node.slice.to_s : ""
    rescue StandardError
      ""
    end

    def node_span(node)
      loc = node.respond_to?(:location) ? node.location : nil
      return { "line" => nil, "column" => nil } if loc.nil?

      start_line = loc.respond_to?(:start_line) ? loc.start_line : nil
      start_column = loc.respond_to?(:start_column) ? loc.start_column : nil
      {
        "line" => start_line,
        "column" => start_column,
        "start_line" => start_line,
        "start_column" => start_column,
        "end_line" => loc.respond_to?(:end_line) ? loc.end_line : start_line,
        "end_column" => loc.respond_to?(:end_column) ? loc.end_column : start_column,
        "start_offset" => loc.respond_to?(:start_offset) ? loc.start_offset : nil,
        "end_offset" => loc.respond_to?(:end_offset) ? loc.end_offset : nil
      }
    rescue StandardError
      { "line" => nil, "column" => nil }
    end

    def line_span(line, column = 0)
      {
        "line" => line,
        "column" => column,
        "start_line" => line,
        "start_column" => column,
        "end_line" => line,
        "end_column" => column,
        "start_offset" => nil,
        "end_offset" => nil
      }
    end

    def prism_available?
      defined?(::Prism) && ::Prism.respond_to?(:parse)
    end

    def parse_ruby(source, path:)
      if prism_available?
        parsed = ::Prism.parse(source.to_s, filepath: path)
        if parsed.respond_to?(:success?) && parsed.success?
          return { "ok" => true, "parser" => "prism", "value" => parsed.value }
        end

        errors = if parsed.respond_to?(:errors)
                   parsed.errors.map do |error|
                     loc = error.respond_to?(:location) ? error.location : nil
                     {
                       "message" => error.respond_to?(:message) ? error.message.to_s : "Prism parse error",
                       "line" => loc && loc.respond_to?(:start_line) ? loc.start_line : nil
                     }
                   end
                 else
                   [{ "message" => "Prism parse error", "line" => nil }]
                 end
        return { "ok" => false, "parser" => "prism", "errors" => errors }
      end

      sexp = Ripper.sexp(source.to_s)
      unless sexp
        return {
          "ok" => false,
          "parser" => "ripper",
          "errors" => [{ "message" => "Ripper parse error", "line" => nil }]
        }
      end

      { "ok" => true, "parser" => "ripper", "value" => sexp }
    rescue StandardError => error
      {
        "ok" => false,
        "parser" => prism_available? ? "prism" : "ripper",
        "errors" => [{ "message" => "#{error.class}: #{error.message}", "line" => nil }]
      }
    end

    # ---- AST walking -------------------------------------------------------

    def walk_prism(node, ancestors = [], &block)
      return if node.nil?

      yield node, ancestors
      children = if node.respond_to?(:compact_child_nodes)
                   node.compact_child_nodes
                 elsif node.respond_to?(:child_nodes)
                   node.child_nodes.compact
                 else
                   []
                 end
      children.each { |child| walk_prism(child, ancestors + [node], &block) }
    end

    def walk_sexp(node, ancestors = [], &block)
      return unless node.is_a?(Array)

      yield node, ancestors
      node.each do |child|
        next unless child.is_a?(Array)

        walk_sexp(child, ancestors + [node], &block)
      end
    end

    def span_signature(span)
      return "" unless span.is_a?(Hash)

      [
        span["path"], span["span_source"], span["start_offset"], span["end_offset"],
        span["line"], span["start_line"], span["column"], span["start_column"]
      ].compact.join(":")
    end

    def add_diagnostic(ctx, category:, kind:, name:, status:, reason:, span:, span_source: "ruby", extra: {})
      span ||= { "line" => nil, "column" => nil }
      diagnostic = {
        "category" => category,
        "kind" => kind,
        "name" => name.to_s,
        "status" => status,
        "reason" => reason,
        "path" => ctx[:path],
        "span" => span,
        "span_source" => span_source
      }.merge(extra)
      key = [category, kind, name.to_s, span_source, span_signature(span)]
      duplicate = ctx[:diagnostics].any? do |existing|
        [existing["category"], existing["kind"], existing["name"], existing["span_source"],
         span_signature(existing["span"])] == key
      end
      ctx[:diagnostics] << diagnostic unless duplicate
      diagnostic
    end

    def add_dynamic(ctx, name, span, reason, kind: nil)
      kind ||= DYNAMIC_KIND_MAP[name.to_s] || "dynamic_ruby"
      diagnostic = add_diagnostic(
        ctx, category: "dynamic", kind: kind, name: name, status: "dynamic_blocked",
        reason: reason, span: span, extra: { "construct_kind" => kind }
      )
      unless ctx[:dynamic_features].any? do |entry|
        entry["name"] == name.to_s && span_signature(entry["span"]) == span_signature(span)
      end
        ctx[:dynamic_features] << {
          "kind" => kind,
          "name" => name.to_s,
          "status" => "dynamic_blocked",
          "reason" => reason,
          "parser" => ctx[:parser],
          "span" => span,
          "source_span" => span
        }
      end
      diagnostic
    end

    def add_exception(ctx, kind, name, span)
      reason = "exception/control-flow construct #{name} is outside the deterministic subset"
      add_diagnostic(
        ctx, category: "exception", kind: kind, name: name, status: "unsupported",
        reason: reason, span: span,
        extra: { "deterministic_boundary" => true, "boundary_category" => "exception" }
      )
      unless ctx[:exception_constructs].any? do |entry|
        entry["kind"] == kind && entry["name"] == name.to_s &&
          span_signature(entry["span"]) == span_signature(span)
      end
        ctx[:exception_constructs] << {
          "kind" => kind,
          "name" => name.to_s,
          "status" => "unsupported",
          "deterministic_boundary" => true,
          "reason" => reason,
          "span" => span,
          "source_span" => span
        }
      end
    end

    def add_time_dependency(ctx, label, span)
      reason = "time dependency #{label} is deterministic-boundary data and is not accepted as supported"
      add_diagnostic(
        ctx, category: "time_dependency", kind: "time_dependency", name: label,
        status: "unsupported", reason: reason, span: span,
        extra: { "deterministic_boundary" => true, "boundary_category" => "time_dependency" }
      )
      unless ctx[:time_dependencies].any? do |entry|
        entry["label"] == label && span_signature(entry["span"]) == span_signature(span)
      end
        ctx[:time_dependencies] << {
          "kind" => "time_dependency",
          "label" => label,
          "name" => label,
          "status" => "unsupported",
          "deterministic_boundary" => true,
          "reason" => reason,
          "span" => span,
          "source_span" => span
        }
      end
    end

    def add_boundary(ctx, category, name, reason, span)
      add_diagnostic(
        ctx, category: "boundary", kind: category, name: name, status: "unsupported",
        reason: reason, span: span,
        extra: { "deterministic_boundary" => true, "boundary_category" => category }
      )
      unless ctx[:boundaries].any? do |entry|
        entry["category"] == category && entry["name"] == name.to_s &&
          span_signature(entry["span"]) == span_signature(span)
      end
        ctx[:boundaries] << {
          "category" => category,
          "name" => name.to_s,
          "status" => "unsupported",
          "deterministic_boundary" => true,
          "fixed_runtime_comparison_required" => true,
          "reason" => reason,
          "span" => span,
          "source_span" => span
        }
      end
    end

    # ---- Ruby scanning -----------------------------------------------------

    def new_context(path, source, parser)
      {
        path: path,
        source: source,
        parser: parser,
        parse_ok: true,
        parse_error: nil,
        diagnostics: [],
        dynamic_features: [],
        exception_constructs: [],
        time_dependencies: [],
        boundaries: [],
        methods: [],
        seen_defs: {},
        tree: nil
      }
    end

    def scan_source(source, path: "inline.rb")
      source = source.to_s
      parsed = parse_ruby(source, path: path)
      ctx = new_context(path, source, parsed["parser"])
      unless parsed["ok"]
        ctx[:parse_ok] = false
        ctx[:parse_error] = parsed["errors"]
        first = Array(parsed["errors"]).first || {}
        span = line_span(first["line"], 0)
        add_diagnostic(
          ctx, category: "parse_error", kind: "parse_error", name: "parse_error",
          status: "rejected", reason: "Ruby parse error: #{first['message']}", span: span
        )
        return ctx
      end

      ctx[:tree] = parsed["value"]
      if parsed["parser"] == "prism"
        scan_prism_tree(parsed["value"], ctx)
      else
        scan_ripper_tree(parsed["value"], ctx)
      end
      ctx
    end

    def scan_prism_tree(tree, ctx)
      walk_prism(tree) do |node, ancestors|
        klass = node_class_name(node)
        span = node_span(node)

        case klass
        when "DefNode"
          register_prism_def(node, ancestors, ctx, span)
        when "CallNode"
          inspect_prism_call(node, ancestors, ctx, span)
        when "SuperNode", "ForwardingSuperNode"
          add_diagnostic(
            ctx, category: "metaprogramming", kind: "prepend_or_super", name: "super",
            status: "unsupported",
            reason: "super dispatch requires ancestor resolution outside the deterministic subset",
            span: span
          )
        when "AliasNode", "AliasMethodNode"
          add_diagnostic(
            ctx, category: "metaprogramming", kind: "alias_redefinition", name: "alias",
            status: "unsupported",
            reason: "alias/redefinition may mutate dispatch and is fail-closed",
            span: span
          )
        when "UndefNode"
          add_diagnostic(
            ctx, category: "metaprogramming", kind: "alias_redefinition", name: "undef",
            status: "unsupported",
            reason: "undef can break existing method dispatch and is fail-closed",
            span: span
          )
        when "RescueNode", "RescueModifierNode"
          add_exception(ctx, "rescue", "rescue", span)
        when "EnsureNode"
          add_exception(ctx, "ensure", "ensure", span)
        when "RetryNode"
          add_exception(ctx, "retry", "retry", span)
        when "RedoNode"
          add_exception(ctx, "redo", "redo", span)
        when "RegularExpressionNode", "InterpolatedRegularExpressionNode",
             "MatchWriteNode", "MatchLastLineNode"
          add_boundary(
            ctx, "encoding_regexp", klass,
            "regular-expression/encoding semantics require fixed CRuby comparison", span
          )
        when "LambdaNode"
          add_boundary(
            ctx, "block_proc", "lambda",
            "Proc/lambda execution is outside the deterministic subset", span
          )
        when "YieldNode"
          add_boundary(
            ctx, "block_proc", "yield",
            "block yield control flow is outside the deterministic subset", span
          )
        when "ReturnNode"
          if non_local_return?(ancestors)
            add_diagnostic(
              ctx, category: "metaprogramming", kind: "non_local_return", name: "return",
              status: "unsupported",
              reason: "return from a non-lambda block has non-local control flow",
              span: span
            )
          end
        when "ConstantPathNode"
          const_text = safe_slice(node).sub(/\A::/, "")
          if const_text.start_with?("Gem::", "Bundler::")
            add_boundary(
              ctx, "gem_version", const_text,
              "Gem/Bundler version-dependent behavior requires fixed lockfile/runtime comparison", span
            )
          end
        end

        unless ALLOWED_NODE_CLASSES.include?(klass)
          add_diagnostic(
            ctx, category: "unsupported_syntax", kind: "unknown_syntax", name: klass,
            status: "unsupported",
            reason: "Ruby AST node #{klass} is outside the pinned deterministic subset",
            span: span
          )
        end
      end
    end

    def register_prism_def(node, ancestors, ctx, span)
      name = node.respond_to?(:name) ? node.name.to_s : ""
      return if name.empty?

      singleton = node.respond_to?(:receiver) && !node.receiver.nil?
      owner = owner_name_from_ancestors(ancestors)
      parameters = extract_prism_parameters(node)
      method = {
        "owner" => owner,
        "name" => name,
        "singleton" => singleton,
        "span" => span,
        "parameters" => parameters,
        "__body_node" => node.respond_to?(:body) ? node.body : nil
      }
      ctx[:methods] << method

      if DYNAMIC_DEF_NAMES.include?(name)
        add_dynamic(
          ctx, name, span,
          "defining or invoking dynamic dispatch hook #{name} is not supported",
          kind: DYNAMIC_KIND_MAP[name]
        )
      end

      key = [owner, singleton, name]
      if ctx[:seen_defs].key?(key)
        add_diagnostic(
          ctx, category: "metaprogramming", kind: "redefinition", name: name,
          status: "unsupported",
          reason: "method #{owner}##{name} is redefined in the same source and may change dispatch",
          span: span
        )
      else
        ctx[:seen_defs][key] = true
      end
    end

    def owner_name_from_ancestors(ancestors)
      owners = ancestors.select do |ancestor|
        %w[ClassNode ModuleNode].include?(node_class_name(ancestor))
      end
      names = owners.map { |owner| constant_node_name(owner) }.compact.reject(&:empty?)
      names.empty? ? "(top)" : names.join("::")
    end

    def constant_node_name(node)
      return nil if node.nil?

      if node.respond_to?(:constant_path)
        path = node.constant_path
        text = safe_slice(path).sub(/\A::/, "") unless path.nil?
        return text if text && !text.empty?
      end
      if node.respond_to?(:name) && node.name
        text = node.name.to_s
        return text unless text.empty?
      end
      nil
    rescue StandardError
      nil
    end

    def extract_prism_parameters(def_node)
      params = def_node.respond_to?(:parameters) ? def_node.parameters : nil
      result = {
        "required" => [],
        "optional" => [],
        "rest" => nil,
        "keywords" => [],
        "optional_keywords" => [],
        "keyword_rest" => nil,
        "block" => nil
      }
      return result if params.nil?

      result["required"] = param_name_list(params.respond_to?(:requireds) ? params.requireds : [])
      if params.respond_to?(:posts)
        result["required"] += param_name_list(params.posts)
      end
      result["optional"] = param_name_list(params.respond_to?(:optionals) ? params.optionals : [])
      if params.respond_to?(:rest) && params.rest
        rest = params.rest
        result["rest"] = rest.respond_to?(:name) && rest.name ? rest.name.to_s : "*"
      end
      keywords = params.respond_to?(:keywords) ? Array(params.keywords) : []
      keywords.each do |keyword|
        next if keyword.nil?

        keyword_name = keyword.respond_to?(:name) && keyword.name ? keyword.name.to_s : nil
        next unless keyword_name

        if node_class_name(keyword).include?("Optional")
          result["optional_keywords"] << keyword_name
        else
          result["keywords"] << keyword_name
        end
      end
      if params.respond_to?(:keyword_rest) && params.keyword_rest
        rest = params.keyword_rest
        result["keyword_rest"] = rest.respond_to?(:name) && rest.name ? rest.name.to_s : "**"
      end
      if params.respond_to?(:block) && params.block
        block = params.block
        result["block"] = block.respond_to?(:name) && block.name ? block.name.to_s : "&"
      end
      result
    end

    def param_name_list(list)
      Array(list).filter_map do |param|
        if param.respond_to?(:name) && param.name
          param.name.to_s
        end
      end
    end

    def call_arguments(node)
      return [] unless node.respond_to?(:arguments)

      arguments = node.arguments
      return [] if arguments.nil?

      if arguments.respond_to?(:arguments)
        Array(arguments.arguments)
      else
        Array(arguments)
      end
    end

    def receiver_constant(node)
      name = node_class_name(node)
      if name == "ConstantReadNode"
        return node.respond_to?(:name) && node.name ? node.name.to_s : nil
      end
      if name == "ConstantPathNode"
        text = safe_slice(node).sub(/\A::/, "")
        return text unless text.empty?
      end
      nil
    end

    def constant_label(node)
      const = receiver_constant(node)
      return const if const

      if node_class_name(node) == "CallNode"
        inner = node.respond_to?(:receiver) ? node.receiver : nil
        inner_label = constant_label(inner)
        call_name = node.respond_to?(:name) ? node.name.to_s : ""
        return "#{inner_label}.#{call_name}" if inner_label && !call_name.empty?
      end
      nil
    end

    def last_expression(node)
      return nil if node.nil?

      if node_class_name(node) == "StatementsNode" && node.respond_to?(:body)
        Array(node.body).last
      else
        node
      end
    end

    def literal_zero?(node)
      return false if node.nil?

      klass = node_class_name(node)
      if klass == "IntegerNode" || klass == "FloatNode"
        node.respond_to?(:value) && node.value.to_f.zero?
      elsif klass == "ParenthesesNode"
        body = node.respond_to?(:body) ? node.body : nil
        literal_zero?(last_expression(body))
      else
        false
      end
    end

    def leap_day_literal_call?(args)
      return false if args.length < 3

      month = args[1]
      day = args[2]
      node_class_name(month) == "IntegerNode" && month.respond_to?(:value) && month.value == 2 &&
        node_class_name(day) == "IntegerNode" && day.respond_to?(:value) && day.value == 29
    end

    def time_dependency_label(node, name, receiver, receiver_const, args)
      if receiver_const == "Time" && %w[now current].include?(name)
        return "Time.#{name}"
      end
      if receiver_const == "Date" && name == "today"
        return "Date.today"
      end
      if receiver_const == "DateTime" && name == "now"
        return "DateTime.now"
      end
      if receiver_const == "Time" && name == "new" && args.empty?
        return "Time.new"
      end
      if TIME_METHODS.include?(name)
        owner = constant_label(receiver)
        return "#{owner}.#{name}" if owner == "Time.zone"
      end
      nil
    end

    def inspect_prism_call(node, ancestors, ctx, span)
      name = node.name.to_s
      receiver = node.respond_to?(:receiver) ? node.receiver : nil
      receiver_const = receiver_constant(receiver)
      args = call_arguments(node)

      if DYNAMIC_CALL_NAMES.include?(name)
        add_dynamic(
          ctx, name, span,
          "dynamic Ruby feature #{name} is detected from the real AST and is unsupported (fail closed)"
        )
      end

      if name == "prepend"
        add_diagnostic(
          ctx, category: "metaprogramming", kind: "prepend_or_super", name: "prepend",
          status: "unsupported",
          reason: "prepend changes ancestor lookup order and requires resolution outside the subset",
          span: span
        )
      elsif %w[alias_method].include?(name)
        add_diagnostic(
          ctx, category: "metaprogramming", kind: "alias_redefinition", name: name,
          status: "unsupported",
          reason: "alias_method may destroy/override existing method dispatch and is fail-closed",
          span: span
        )
      end

      if %w[raise fail].include?(name) && (receiver.nil? || receiver_const == "Kernel")
        add_exception(ctx, "raise", name, span)
      end

      if %w[/ % div modulo].include?(name) && literal_zero?(args.first)
        add_exception(ctx, "zero_division", name, span)
      end

      label = time_dependency_label(node, name, receiver, receiver_const, args)
      add_time_dependency(ctx, label, span) if label

      if name == "BigDecimal" || receiver_const == "BigDecimal"
        add_boundary(
          ctx, "bigdecimal_rounding", "BigDecimal.#{name}",
          "BigDecimal rounding/precision depends on fixed CRuby and rounding mode", span
        )
      end

      if %w[encode decode force_encoding valid_encoding? unicode_normalize].include?(name) ||
         %w[Encoding Regexp].include?(receiver_const)
        add_boundary(
          ctx, "encoding_regexp", "#{receiver_const ? "#{receiver_const}." : ''}#{name}",
          "Encoding/regexp behavior requires fixed CRuby comparison", span
        )
      end

      if receiver_const == "Date" && name == "new" && leap_day_literal_call?(args)
        add_boundary(
          ctx, "calendar_leap_day", "Date.new(year, 2, 29)",
          "leap-day calendar behavior requires fixed CRuby/Date comparison", span
        )
      end

      if %w[getlocal utc_offset in_time_zone tzinfo localtime].include?(name) ||
         (receiver_const == "Time" && name == "zone")
        add_boundary(
          ctx, "timezone", "#{receiver_const ? "#{receiver_const}." : ''}#{name}",
          "timezone behavior requires fixed CRuby/TZ data comparison", span
        )
      end

      if %w[Gem Bundler].include?(receiver_const)
        add_boundary(
          ctx, "gem_version", "#{receiver_const}.#{name}",
          "Gem/Bundler version differences require a pinned lockfile/runtime", span
        )
      end

      if receiver.nil? && %w[proc lambda].include?(name)
        add_boundary(
          ctx, "block_proc", name,
          "Proc/lambda creation is outside the deterministic subset", span
        )
      end
    end

    def non_local_return?(ancestors)
      ancestors.reverse_each do |ancestor|
        klass = node_class_name(ancestor)
        return true if klass == "BlockNode"
        return false if %w[LambdaNode DefNode ClassNode ModuleNode].include?(klass)
      end
      false
    end

    # ---- Ripper fallback ---------------------------------------------------

    def ripper_token(token)
      return [nil, nil, nil] unless token.is_a?(Array)

      name = token[1].to_s
      pos = token[2]
      line = pos.is_a?(Array) ? pos[0] : nil
      column = pos.is_a?(Array) ? pos[1] : nil
      [name, line, column]
    end

    def ripper_line(node)
      return nil unless node.is_a?(Array)

      text = node.flatten.grep(Array).find { |entry| entry[0].to_s.start_with?("@") && entry[2].is_a?(Array) }
      return nil unless text

      text[2][0]
    end

    def register_ripper_def(token, ctx, ancestors)
      name, line, column = ripper_token(token)
      return if name.nil? || name.empty?

      span = line_span(line, column)
      owner_nodes = ancestors.select { |entry| entry.is_a?(Array) && %i[class module].include?(entry[0]) }
      owner = "(top)"
      # Ripper sexp does not expose the class name conveniently here; keep
      # fail-closed owner marker for coverage accounting.
      owner = "(ripper_unknown_owner)" unless owner_nodes.empty?
      method = {
        "owner" => owner,
        "name" => name,
        "singleton" => false,
        "span" => span,
        "parameters" => {
          "required" => [], "optional" => [], "rest" => nil,
          "keywords" => [], "optional_keywords" => [], "keyword_rest" => nil,
          "block" => nil
        },
        "__body_node" => nil
      }
      ctx[:methods] << method
      if DYNAMIC_DEF_NAMES.include?(name)
        add_dynamic(
          ctx, name, span,
          "defining dynamic dispatch hook #{name} is unsupported (Ripper AST fallback)",
          kind: DYNAMIC_KIND_MAP[name]
        )
      end
      key = [owner, false, name]
      if ctx[:seen_defs].key?(key)
        add_diagnostic(
          ctx, category: "metaprogramming", kind: "redefinition", name: name,
          status: "unsupported", reason: "duplicate method definition detected by Ripper AST",
          span: span
        )
      else
        ctx[:seen_defs][key] = true
      end
    end

    def scan_ripper_tree(sexp, ctx)
      walk_sexp(sexp) do |node, ancestors|
        tag = node[0]
        case tag
        when :def
          register_ripper_def(node[1], ctx, ancestors)
        when :rescue
          add_exception(ctx, "rescue", "rescue", line_span(ripper_line(node)))
        when :ensure
          add_exception(ctx, "ensure", "ensure", line_span(ripper_line(node)))
        when :rescue_mod
          add_exception(ctx, "rescue", "rescue", line_span(ripper_line(node)))
        when :alias, :var_alias
          add_diagnostic(
            ctx, category: "metaprogramming", kind: "alias_redefinition", name: "alias",
            status: "unsupported", reason: "alias/redefinition detected by Ripper AST",
            span: line_span(ripper_line(node))
          )
        when :binary
          op_name, _line, _col = ripper_token(node[2])
          rhs = node[3]
          if %w[/ %].include?(op_name) && rhs.is_a?(Array) && rhs[0] == :@int && rhs[1].to_s == "0"
            add_exception(ctx, "zero_division", op_name, line_span(ripper_line(node)))
          end
        when :call
          receiver_label = ripper_constant_label(node[1])
          call_name, line, column = ripper_token(node[3])
          if call_name
            span = line_span(line, column)
            if %w[Time Date DateTime].include?(receiver_label) &&
               ((receiver_label == "Time" && %w[now current].include?(call_name)) ||
                (receiver_label == "Date" && call_name == "today") ||
                (receiver_label == "DateTime" && call_name == "now"))
              add_time_dependency(ctx, "#{receiver_label}.#{call_name}", span)
            end
            if %w[prepend].include?(call_name)
              add_diagnostic(
                ctx, category: "metaprogramming", kind: "prepend_or_super", name: call_name,
                status: "unsupported",
                reason: "prepend detected by Ripper AST", span: span
              )
            end
            if %w[alias_method].include?(call_name)
              add_diagnostic(
                ctx, category: "metaprogramming", kind: "alias_redefinition", name: call_name,
                status: "unsupported",
                reason: "alias_method detected by Ripper AST", span: span
              )
            end
          end
        end

        if tag == :@ident || tag == :@kw
          name, line, column = ripper_token(node)
          span = line_span(line, column)
          if tag == :@ident && DYNAMIC_CALL_NAMES.include?(name)
            add_dynamic(ctx, name, span, "dynamic Ruby feature #{name} detected by Ripper AST")
          end
          if tag == :@kw && name == "super"
            add_diagnostic(
              ctx, category: "metaprogramming", kind: "prepend_or_super", name: "super",
              status: "unsupported", reason: "super dispatch detected by Ripper AST", span: span
            )
          end
          if tag == :@ident && %w[raise fail].include?(name)
            add_exception(ctx, "raise", name, span)
          end
          if tag == :@kw && name == "retry"
            add_exception(ctx, "retry", "retry", span)
          end
          if tag == :@kw && name == "return"
            block_before_boundary = nil
            ancestors.reverse_each do |ancestor|
              ancestor_tag = ancestor.is_a?(Array) ? ancestor[0] : nil
              next unless %i[do_block brace_block lambda def class module].include?(ancestor_tag)

              block_before_boundary = ancestor_tag
              break
            end
            if %i[do_block brace_block].include?(block_before_boundary)
              add_diagnostic(
                ctx, category: "metaprogramming", kind: "non_local_return", name: "return",
                status: "unsupported", reason: "return from block detected by Ripper AST", span: span
              )
            end
          end
        end
      end
    end

    def ripper_constant_label(node)
      return nil unless node.is_a?(Array)

      case node[0]
      when :var_ref
        token = node[1]
        token.is_a?(Array) && token[0] == :@const ? token[1].to_s : nil
      when :const_path_ref
        token = node[2]
        token.is_a?(Array) && token[0] == :@const ? token[1].to_s : nil
      else
        nil
      end
    end

    # ---- RBS parsing -------------------------------------------------------

    def bracket_depth(text)
      depth = 0
      text.each_char do |char|
        case char
        when "(", "[", "{" then depth += 1
        when ")", "]", "}" then depth -= 1
        end
      end
      depth
    end

    def balanced_outer?(text)
      return false if text.length < 2

      open = text[0]
      close = text[-1]
      expected_open = { ")" => "(", "]" => "[", "}" => "{" }[close]
      return false unless open == expected_open

      depth = 0
      text.each_char.with_index do |char, index|
        depth += 1 if ["(", "[", "{"].include?(char)
        depth -= 1 if [")", "]", "}"].include?(char)
        return false if depth.zero? && index < text.length - 1
        return false if depth.negative?
      end
      depth.zero?
    end

    def split_top_level(text, delimiter)
      parts = []
      current = +""
      depth = 0
      index = 0
      while index < text.length
        char = text[index]
        if delimiter == "->" && depth.zero? && char == "-" && text[index + 1] == ">"
          parts << current
          current = +""
          index += 2
          next
        elsif char == delimiter && depth.zero?
          parts << current
          current = +""
          index += 1
          next
        end
        depth += 1 if ["(", "[", "{"].include?(char)
        depth -= 1 if [")", "]", "}"].include?(char)
        current << char
        index += 1
      end
      parts << current
      parts
    end

    def split_arrow(text)
      parts = split_top_level(text, "->")
      return nil unless parts.length >= 2

      [parts[0], parts[1..].join("->")]
    end

    def split_type_name(token)
      depth = 0
      last_ws = nil
      token.each_char.with_index do |char, index|
        if char == "(" || char == "[" || char == "{"
          depth += 1
        elsif char == ")" || char == "]" || char == "}"
          depth -= 1
        elsif char.match?(/\s/) && depth.zero?
          last_ws = index
        end
      end
      if last_ws
        type_part = token[0...last_ws].strip
        name_part = token[(last_ws + 1)..].to_s.strip
        if name_part.match?(/\A[a-z_][A-Za-z0-9_]*[!?]?\z/) && !type_part.empty?
          return [type_part, name_part]
        end
      end
      [token.strip, nil]
    end

    def normalize_type_name(name)
      name.to_s.strip.sub(/\A::/, "")
    end

    def nominal_type(name, nullable: false)
      normalized = normalize_type_name(name)
      {
        "kind" => "nominal",
        "name" => normalized,
        "nullable" => nullable || normalized == "nil",
        "text" => normalized
      }
    end

    def parse_type(raw)
      text = raw.to_s.strip
      return nominal_type("untyped") if text.empty?

      while balanced_outer?(text)
        text = text[1...-1].strip
      end

      parts = split_top_level(text, "|")
      if parts.length > 1
        return make_union(parts.map { |part| parse_type(part) })
      end

      if text.end_with?("?") && text.length > 1
        return make_union([parse_type(text[0...-1]), nominal_type("nil")])
      end

      if text.match?(/\A\[.*\]\z/m) && balanced_outer?(text)
        inner = text[1...-1].strip
        members = inner.empty? ? [] : split_top_level(inner, ",").map { |part| parse_type(part) }
        return {
          "kind" => "tuple",
          "name" => "Tuple",
          "members" => members,
          "nullable" => false,
          "text" => text
        }
      end

      if (match = /\A([A-Za-z_][\w:]*)\[(.+)\]\z/m.match(text)) && balanced_outer?(match[2].empty? ? "[]" : "[#{match[2]}]")
        args = split_top_level(match[2], ",").map { |part| parse_type(part) }
        return {
          "kind" => "generic",
          "name" => normalize_type_name(match[1]),
          "args" => args,
          "nullable" => false,
          "text" => text
        }
      end

      nominal_type(text)
    end

    def type_label(type)
      return "untyped" unless type.is_a?(Hash)

      case type["kind"]
      when "union"
        Array(type["members"]).map { |member| type_label(member) }.join(" | ")
      when "tuple"
        "[#{Array(type['members']).map { |member| type_label(member) }.join(', ')}]"
      when "generic"
        "#{type['name']}[#{Array(type['args']).map { |arg| type_label(arg) }.join(', ')}]"
      else
        type["name"].to_s
      end
    end

    def make_union(types)
      flat = []
      Array(types).each do |type|
        next if type.nil?

        if type["kind"] == "union"
          flat.concat(Array(type["members"]))
        else
          flat << type
        end
      end
      unique = []
      flat.each do |type|
        label = type_label(type)
        unique << type unless unique.any? { |existing| type_label(existing) == label }
      end
      return nominal_type("nil") if unique.empty?
      return unique.first if unique.length == 1

      has_nil = unique.any? { |type| nil_type?(type) }
      {
        "kind" => "union",
        "name" => nil,
        "members" => unique,
        "nullable" => has_nil,
        "text" => unique.map { |type| type_label(type) }.join(" | ")
      }
    end

    def nil_type?(type)
      return false unless type.is_a?(Hash)

      if type["kind"] == "nominal"
        type["name"].to_s == "nil"
      elsif type["kind"] == "union"
        Array(type["members"]).any? { |member| nil_type?(member) }
      else
        false
      end
    end

    def nullable_type?(type)
      return true if nil_type?(type)
      return true if type.is_a?(Hash) && type["nullable"] == true
      return Array(type["members"]).any? { |member| nullable_type?(member) } if type.is_a?(Hash) && type["kind"] == "union"

      false
    end

    def concrete_members(type)
      return [] unless type.is_a?(Hash)

      if type["kind"] == "union"
        Array(type["members"]).flat_map { |member| concrete_members(member) }
      elsif nil_type?(type)
        []
      else
        [type]
      end
    end

    def type_ambiguous?(type)
      return false unless type.is_a?(Hash)

      if type["kind"] == "union" || type["kind"] == "tuple"
        return Array(type["members"]).any? { |member| type_ambiguous?(member) }
      end
      if type["kind"] == "generic"
        return Array(type["args"]).any? { |arg| type_ambiguous?(arg) }
      end
      %w[untyped any top bot].include?(type["name"].to_s)
    end

    def concrete_compatible?(actual, expected)
      return true if expected.nil? || actual.nil?

      expected_name = expected["name"].to_s
      actual_name = actual["name"].to_s
      return true if expected["kind"] == "union" &&
                     Array(expected["members"]).any? { |member| concrete_compatible?(actual, member) }
      return true if actual["kind"] == "union" &&
                     Array(actual["members"]).all? { |member| concrete_compatible?(member, expected) }
      return true if %w[untyped any top void never].include?(expected_name)
      return true if %w[untyped any never].include?(actual_name)
      return true if expected_name == actual_name
      return true if expected_name == "bool" && %w[bool TrueClass FalseClass].include?(actual_name)
      return true if actual_name == "bool" && %w[bool TrueClass FalseClass].include?(expected_name)
      return true if expected_name == "Numeric" && %w[Integer Float Rational BigDecimal].include?(actual_name)
      return true if expected_name == "Integer" && actual_name == "Integer"
      return true if expected_name == "Array" && %w[Array Tuple].include?(actual_name)
      return true if expected_name == "Tuple" && %w[Tuple Array].include?(actual_name)
      return true if expected["kind"] == "generic" &&
                     (actual_name == expected_name || (expected_name == "Array" && actual_name == "Tuple"))
      false
    end

    def split_rbs_params(params_text)
      text = params_text.to_s.strip
      text = text[1...-1] if text.start_with?("(") && text.end_with?(")") && balanced_outer?(text)
      return [] if text.strip.empty?

      split_top_level(text, ",").map(&:strip).reject(&:empty?)
    end

    def parse_rbs_param(token)
      token = token.to_s.strip
      return nil if token.empty?

      if token.start_with?("**")
        rest = token[2..].to_s
        if (match = /\A([a-z_][A-Za-z0-9_]*)\s*:\s*(.+)\z/.match(rest))
          type_text = match[2].strip
          name = match[1]
        else
          type_text, name = split_type_name(rest)
        end
        return {
          "kind" => "keyword_rest", "name" => name,
          "type_text" => type_text, "type" => parse_type(type_text)
        }
      end

      if token.start_with?("*") && !token.start_with?("**")
        rest = token[1..].to_s
        if (match = /\A([a-z_][A-Za-z0-9_]*)\s*:\s*(.+)\z/.match(rest))
          type_text = match[2].strip
          name = match[1]
        else
          type_text, name = split_type_name(rest)
        end
        return {
          "kind" => "rest", "name" => name,
          "type_text" => type_text, "type" => parse_type(type_text)
        }
      end

      if token.start_with?("&")
        rest = token[1..].to_s
        type_text, name = split_type_name(rest)
        return {
          "kind" => "block", "name" => name,
          "type_text" => type_text, "type" => parse_type(type_text)
        }
      end

      if (match = /\A\?([a-z_][A-Za-z0-9_]*)\s*:\s*(.+)\z/.match(token))
        type_text = match[2].strip
        return {
          "kind" => "optional_keyword", "name" => match[1],
          "type_text" => type_text, "type" => parse_type(type_text)
        }
      end

      if (match = /\A([a-z_][A-Za-z0-9_]*)\s*:\s*(.+)\z/.match(token))
        type_text = match[2].strip
        return {
          "kind" => "keyword", "name" => match[1],
          "type_text" => type_text, "type" => parse_type(type_text)
        }
      end

      type_text, name = split_type_name(token)
      {
        "kind" => "required", "name" => name,
        "type_text" => type_text, "type" => parse_type(type_text)
      }
    end

    def parse_rbs_method(signature, line:, path:)
      match = /\Adef\s+(self\.)?([A-Za-z_][A-Za-z0-9_]*[!?=]?)\s*:\s*(.+)\z/m.match(signature.strip)
      return nil unless match

      singleton = !match[1].nil?
      name = match[2]
      rest = match[3].strip
      pieces = split_arrow(rest)
      return nil unless pieces

      params_text, return_text = pieces
      params = split_rbs_params(params_text).map { |token| parse_rbs_param(token) }.compact
      return_type = parse_type(return_text.strip)
      {
        "name" => name,
        "singleton" => singleton,
        "params" => params,
        "return_type" => return_type,
        "return_type_text" => return_text.strip,
        "line" => line,
        "path" => path,
        "raw" => signature.strip
      }
    end

    def rbs_needs_continuation?(text, next_line)
      return true if bracket_depth(text).positive?
      return true if text.rstrip.end_with?(",", "|", "->")
      return true if next_line.to_s.strip.start_with?("|")

      false
    end

    def qualify_rbs_name(owners, raw_name)
      name = raw_name.to_s.strip
      return name.sub(/\A::/, "") if name.start_with?("::")
      return name if name.include?("::") || owners.empty?

      "#{owners.last}::#{name}"
    end

    def parse_rbs(source, path: "signature.rbs")
      lines = source.to_s.gsub("\r\n", "\n").split("\n")
      owners = []
      declarations = {}
      errors = []
      index = 0
      while index < lines.length
        raw_line = lines[index]
        stripped = raw_line.strip
        if stripped.empty? || stripped.start_with?("#")
          index += 1
          next
        end

        if stripped == "end"
          owners.pop unless owners.empty?
          index += 1
          next
        end

        if (match = /\A(class|module)\s+([A-Za-z_][\w:]*)(?:\s*<\s*([A-Za-z_][\w:]*))?\s*\z/.match(stripped))
          kind = match[1]
          name = qualify_rbs_name(owners, match[2])
          declarations[name] ||= {
            "kind" => kind,
            "name" => name,
            "superclass" => match[3] ? qualify_rbs_name(owners, match[3]) : nil,
            "methods" => {},
            "line" => index + 1,
            "path" => path
          }
          owners << name
          index += 1
          next
        end

        if stripped.start_with?("def ")
          declaration = stripped
          declaration_line = index + 1
          while index + 1 < lines.length &&
                rbs_needs_continuation?(declaration, lines[index + 1])
            index += 1
            declaration = "#{declaration} #{lines[index].strip}"
          end
          owner = owners.last
          method = parse_rbs_method(declaration, line: declaration_line, path: path)
          if owner && method
            methods = declarations.fetch(owner).fetch("methods")
            if methods.key?(method["name"])
              existing = methods.fetch(method["name"])
              if existing["overloads"]
                existing["overloads"] << method
              else
                existing["overloads"] = [existing, method]
              end
            else
              methods[method["name"]] = method
            end
          else
            errors << { "line" => declaration_line, "path" => path, "message" => "unparsed RBS method declaration" }
          end
          index += 1
          next
        end

        if (match = /\Aattr_(reader|accessor)\s+([a-z_][A-Za-z0-9_]*)\s*:\s*(.+)\z/.match(stripped))
          owner = owners.last
          if owner
            type = parse_type(match[3])
            declarations.fetch(owner).fetch("methods")[match[2]] = {
              "name" => match[2], "singleton" => false, "params" => [],
              "return_type" => type, "return_type_text" => match[3].strip,
              "line" => index + 1, "path" => path, "raw" => stripped
            }
            if match[1] == "accessor"
              writer_name = "#{match[2]}="
              declarations.fetch(owner).fetch("methods")[writer_name] = {
                "name" => writer_name, "singleton" => false,
                "params" => [{ "kind" => "required", "name" => "value", "type_text" => match[3].strip, "type" => type }],
                "return_type" => type, "return_type_text" => match[3].strip,
                "line" => index + 1, "path" => path, "raw" => stripped
              }
            end
          end
          index += 1
          next
        end

        index += 1
      end

      { "path" => path, "declarations" => declarations, "errors" => errors }
    end

    # ---- RBS vs Ruby consistency ------------------------------------------

    def rbs_methods_for(declaration)
      methods = declaration["methods"] || {}
      result = []
      methods.each_value do |method|
        if method["overloads"]
          result << method
        else
          result << method
        end
      end
      result
    end

    def find_rbs_method(rbs, owner_name, method_name, singleton:)
      declarations = rbs["declarations"] || {}
      seen = {}
      current = owner_name
      while current && !seen[current]
        seen[current] = true
        declaration = declarations[current]
        break unless declaration

        method = declaration["methods"][method_name]
        return method if method && !method["overloads"] && method["singleton"] == singleton

        current = declaration["superclass"]
      end
      nil
    end

    def find_rbs_method_any_owner(rbs, method_name, singleton:)
      declarations = rbs["declarations"] || {}
      matches = []
      declarations.each do |owner_name, declaration|
        method = declaration["methods"][method_name]
        next unless method && !method["overloads"] && method["singleton"] == singleton

        matches << [owner_name, method]
      end
      matches.length == 1 ? matches.first[1] : nil
    end

    def method_defined_in_ruby?(ctx, owner_name, name, singleton:)
      ctx[:methods].any? do |method|
        method["owner"] == owner_name && method["name"] == name &&
          method["singleton"] == singleton
      end
    end

    def method_defined_anywhere_in_ruby?(ctx, owner_name, name, rbs)
      return true if method_defined_in_ruby?(ctx, owner_name, name, singleton: false)
      return true if method_defined_in_ruby?(ctx, owner_name, name, singleton: true)

      declaration = (rbs["declarations"] || {})[owner_name]
      super_name = declaration && declaration["superclass"]
      while super_name
        return true if method_defined_in_ruby?(ctx, super_name, name, singleton: false)
        return true if method_defined_in_ruby?(ctx, super_name, name, singleton: true)

        parent = (rbs["declarations"] || {})[super_name]
        super_name = parent && parent["superclass"]
      end
      false
    end

    def method_span(span)
      {
        "line" => span["line"],
        "column" => span["column"],
        "start_line" => span["start_line"],
        "start_column" => span["start_column"],
        "end_line" => span["end_line"],
        "end_column" => span["end_column"],
        "start_offset" => span["start_offset"],
        "end_offset" => span["end_offset"]
      }
    end

    def rbs_mismatch(kind, name, reason, span:, path:, span_source: "ruby", extra: {})
      {
        "kind" => kind,
        "name" => name.to_s,
        "reason" => reason,
        "path" => path,
        "span" => span,
        "span_source" => span_source,
        "source_span" => span
      }.merge(extra)
    end

    def check_rbs(ruby_source, rbs_source, path: "inline.rb", rbs_path: "inline.rbs")
      ctx = scan_source(ruby_source, path: path)
      mismatches = []
      rbs = parse_rbs(rbs_source, path: rbs_path)

      Array(rbs["errors"]).each do |error|
        span = line_span(error["line"], 0)
        mismatches << rbs_mismatch(
          "rbs_parse_error", "rbs_parse_error", error["message"],
          span: span, path: rbs_path, span_source: "rbs"
        )
      end

      unless ctx[:parse_ok]
        mismatches << rbs_mismatch(
          "ruby_parse_error", "parse_error", "Ruby source could not be parsed",
          span: ctx[:diagnostics].first["span"], path: path
        )
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => RBS_CHECK_KIND,
          "issue_id" => ISSUE_ID,
          "status" => "inconsistent",
          "consistent" => false,
          "accepted" => false,
          "source_path" => path,
          "rbs_path" => rbs_path,
          "mismatches" => mismatches,
          "rbs" => rbs
        }
      end

      if ctx[:parser] != "prism"
        mismatches << rbs_mismatch(
          "rbs_check_unavailable", "rbs_check_unavailable",
          "RBS/type consistency requires the Prism AST frontend; Ripper fallback fails closed",
          span: line_span(1, 0), path: path
        )
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => RBS_CHECK_KIND,
          "issue_id" => ISSUE_ID,
          "status" => "inconsistent",
          "consistent" => false,
          "accepted" => false,
          "source_path" => path,
          "rbs_path" => rbs_path,
          "mismatches" => mismatches,
          "rbs" => rbs
        }
      end

      declarations = rbs["declarations"] || {}
      declarations.each do |owner_name, declaration|
        rbs_methods_for(declaration).each do |rbs_method|
          rbs_span = line_span(rbs_method["line"], 0)
          if rbs_method["overloads"]
            mismatches << rbs_mismatch(
              "ambiguous_rbs_overload", rbs_method["name"],
              "overloaded RBS declaration is ambiguous for deterministic lowering",
              span: rbs_span, path: rbs_path, span_source: "rbs"
            )
            next
          end

          rbs_params = Array(rbs_method["params"])
          rbs_params.each do |param|
            if type_ambiguous?(param["type"])
              mismatches << rbs_mismatch(
                "ambiguous_rbs_type", rbs_method["name"],
                "RBS parameter type #{param['type_text']} is ambiguous/untyped",
                span: rbs_span, path: rbs_path, span_source: "rbs",
                extra: { "expected_type" => param["type_text"] }
              )
            end
          end
          if type_ambiguous?(rbs_method["return_type"])
            mismatches << rbs_mismatch(
              "ambiguous_rbs_type", rbs_method["name"],
              "RBS return type #{rbs_method['return_type_text']} is ambiguous/untyped",
              span: rbs_span, path: rbs_path, span_source: "rbs",
              extra: { "expected_type" => rbs_method["return_type_text"] }
            )
          end
        end
      end

      declarations.each do |owner_name, declaration|
        ruby_owner_methods = ctx[:methods].select { |method| method["owner"] == owner_name }
        if ruby_owner_methods.empty? && !declaration["methods"].empty?
          mismatches << rbs_mismatch(
            "undefined_implementation_class", owner_name,
            "RBS declares #{owner_name} but the Ruby source defines no matching class/module methods",
            span: line_span(declaration["line"], 0), path: rbs_path, span_source: "rbs"
          )
          next
        end

        declaration["methods"].each do |method_name, rbs_method|
          next if rbs_method["overloads"]

          rbs_span = line_span(rbs_method["line"], 0)
          ruby_method = ctx[:methods].find do |method|
            method["owner"] == owner_name && method["name"] == method_name &&
              method["singleton"] == rbs_method["singleton"]
          end
          unless ruby_method
            mismatches << rbs_mismatch(
              "undefined_implementation_method", method_name,
              "RBS declares #{owner_name}#{rbs_method['singleton'] ? '.' : '#'}#{method_name} but Ruby implementation is missing",
              span: rbs_span, path: rbs_path, span_source: "rbs"
            )
            next
          end

          compare_parameter_shape(
            owner_name, ruby_method, rbs_method, mismatches, path: path, rbs_path: rbs_path
          )
          check_method_body_types(
            owner_name, ruby_method, rbs_method, ctx, rbs, mismatches,
            path: path, rbs_path: rbs_path
          )
        end
      end

      check_callsites(ctx, rbs, mismatches, path: path)

      consistent = mismatches.empty?
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => RBS_CHECK_KIND,
        "issue_id" => ISSUE_ID,
        "status" => consistent ? "consistent" : "inconsistent",
        "consistent" => consistent,
        "accepted" => consistent,
        "source_path" => path,
        "rbs_path" => rbs_path,
        "mismatch_count" => mismatches.length,
        "mismatches" => mismatches,
        "rbs" => {
          "path" => rbs_path,
          "declaration_count" => declarations.length,
          "method_count" => declarations.values.sum { |decl| decl["methods"].length },
          "errors" => Array(rbs["errors"])
        }
      }
    end

    def compare_parameter_shape(owner_name, ruby_method, rbs_method, mismatches, path:, rbs_path:)
      ruby_params = ruby_method["parameters"]
      rbs_params = Array(rbs_method["params"])
      required_rbs = rbs_params.select { |param| param["kind"] == "required" }
      optional_rbs = rbs_params.select { |param| param["kind"] == "optional" }
      rest_rbs = rbs_params.select { |param| param["kind"] == "rest" }
      keyword_rbs = rbs_params.select { |param| param["kind"] == "keyword" }
      optional_keyword_rbs = rbs_params.select { |param| param["kind"] == "optional_keyword" }
      keyword_rest_rbs = rbs_params.select { |param| param["kind"] == "keyword_rest" }

      ruby_required = Array(ruby_params["required"])
      ruby_optional = Array(ruby_params["optional"])
      shape_mismatch =
        required_rbs.length != ruby_required.length ||
        optional_rbs.length != ruby_optional.length ||
        (rest_rbs.any? != !ruby_params["rest"].nil?) ||
        keyword_rbs.map { |param| param["name"] }.sort != Array(ruby_params["keywords"]).sort ||
        optional_keyword_rbs.map { |param| param["name"] }.sort != Array(ruby_params["optional_keywords"]).sort ||
        (keyword_rest_rbs.any? != !ruby_params["keyword_rest"].nil?)

      if shape_mismatch
        mismatches << rbs_mismatch(
          "argument_count_mismatch", rbs_method["name"],
          "RBS parameter shape does not match Ruby method #{owner_name}#{rbs_method['singleton'] ? '.' : '#'}#{rbs_method['name']}",
          span: method_span(ruby_method["span"]), path: path,
          extra: {
            "expected" => rbs_params.map { |param| { "kind" => param["kind"], "name" => param["name"], "type" => param["type_text"] } },
            "observed" => ruby_params
          }
        )
      end

      expected_positional_names = (required_rbs + optional_rbs).map { |param| param["name"] }.compact
      observed_positional_names = ruby_required + ruby_optional
      unless expected_positional_names == observed_positional_names
        mismatches << rbs_mismatch(
          "parameter_name_mismatch", rbs_method["name"],
          "RBS positional/total parameter names #{expected_positional_names.inspect} differ from Ruby #{observed_positional_names.inspect}",
          span: method_span(ruby_method["span"]), path: path,
          extra: {
            "expected" => expected_positional_names,
            "observed" => observed_positional_names
          }
        )
      end
    end

    def env_from_rbs_params(rbs_method)
      env = {}
      Array(rbs_method["params"]).each do |param|
        next if param["name"].to_s.empty?

        env[param["name"]] = param["type"]
      end
      env
    end

    def check_method_body_types(owner_name, ruby_method, rbs_method, ctx, rbs, mismatches,
                                path:, rbs_path:)
      body = ruby_method["__body_node"]
      rbs_span = line_span(rbs_method["line"], 0)
      return if body.nil?

      env = env_from_rbs_params(rbs_method)
      expected_return = rbs_method["return_type"]

      # Parameter type usages inside the method body.
      walk_prism(body) do |node, _ancestors|
        next unless node_class_name(node) == "CallNode"

        receiver = node.respond_to?(:receiver) ? node.receiver : nil
        next unless node_class_name(receiver) == "LocalVariableReadNode"

        var_name = receiver.respond_to?(:name) ? receiver.name.to_s : ""
        declared = env[var_name]
        next if declared.nil? || type_ambiguous?(declared)

        call_name = node.name.to_s
        call_span = node_span(node)
        next if UNIVERSAL_METHODS.include?(call_name)

        concrete = concrete_members(declared)
        next if concrete.empty?

        # Only check single nominal/uniform types; union member dispatch needs
        # narrowing that this subset does not perform.
        names = concrete.map { |member| member["name"].to_s }.uniq
        next unless names.length == 1

        type_name = names.first
        builtin = BUILTIN_METHODS[type_name]
        if builtin
          unless builtin.include?(call_name)
            mismatches << rbs_mismatch(
              "argument_type_mismatch", rbs_method["name"],
              "parameter #{var_name} is declared #{type_label(declared)} but calls #{call_name} which is not defined for that type",
              span: call_span, path: path,
              extra: {
                "parameter" => var_name,
                "expected_type" => type_label(declared),
                "operation" => call_name
              }
            )
          end

          args = call_arguments(node)
          if %w[+ - * / %].include?(call_name) && args.first
            arg_type = infer_expr(args.first, env, ctx, rbs)
            arg_names = concrete_members(arg_type).map { |member| member["name"].to_s }.uniq
            numeric = %w[Integer Float Rational BigDecimal]
            if numeric.include?(type_name) && arg_names.include?("String")
              mismatches << rbs_mismatch(
                "argument_type_mismatch", rbs_method["name"],
                "parameter #{var_name} is declared #{type_name} but arithmetic uses String",
                span: call_span, path: path,
                extra: {
                  "parameter" => var_name,
                  "expected_type" => type_label(declared),
                  "actual_type" => type_label(arg_type)
                }
              )
            elsif type_name == "String" && numeric.any? { |name| arg_names.include?(name) }
              mismatches << rbs_mismatch(
                "argument_type_mismatch", rbs_method["name"],
                "parameter #{var_name} is declared String but arithmetic uses a numeric argument",
                span: call_span, path: path,
                extra: {
                  "parameter" => var_name,
                  "expected_type" => type_label(declared),
                  "actual_type" => type_label(arg_type)
                }
              )
            end
          end
        elsif (rbs["declarations"] || {}).key?(type_name)
          found = find_rbs_method(rbs, type_name, call_name, singleton: false)
          unless found || method_defined_anywhere_in_ruby?(ctx, type_name, call_name, rbs)
            mismatches << rbs_mismatch(
              "undefined_method", call_name,
              "call #{var_name}.#{call_name} is undefined for declared RBS type #{type_name}",
              span: call_span, path: path,
              extra: {
                "receiver_type" => type_name,
                "method" => call_name,
                "declared_at" => rbs_span
              }
            )
          end
        end
      end

      # Bare/self calls inside the method body against RBS and Ruby definitions.
      current_rbs_methods = ((rbs["declarations"] || {})[owner_name] || {})["methods"] || {}
      walk_prism(body) do |node, _ancestors|
        next unless node_class_name(node) == "CallNode"

        receiver = node.respond_to?(:receiver) ? node.receiver : nil
        call_name = node.name.to_s
        next if DYNAMIC_CALL_NAMES.include?(call_name)
        next if UNIVERSAL_METHODS.include?(call_name) || KERNEL_METHODS.include?(call_name)
        next unless receiver.nil? || node_class_name(receiver) == "SelfNode"

        singleton = node_class_name(receiver) == "SelfNode" && rbs_method["singleton"]
        found_rbs = find_rbs_method(rbs, owner_name, call_name, singleton: singleton) ||
                    current_rbs_methods[call_name]
        found_ruby = method_defined_anywhere_in_ruby?(ctx, owner_name, call_name, rbs)
        next if found_rbs || found_ruby

        mismatches << rbs_mismatch(
          "undefined_method", call_name,
          "call to undefined method #{owner_name}#{singleton ? '.' : '#'}#{call_name}",
          span: node_span(node), path: path,
          extra: { "owner" => owner_name, "method" => call_name }
        )
      end

      # Return type and nilability checking.
      return_types = infer_method_return_types(ruby_method, ctx, rbs, env)
      actual_union = make_union(return_types)
      return if actual_union.nil?

      unless type_ambiguous?(expected_return)
        if nullable_type?(actual_union) && !nullable_type?(expected_return)
          mismatches << rbs_mismatch(
            "nilability_mismatch", rbs_method["name"],
            "RBS return #{type_label(expected_return)} is non-nullable but implementation may return nil (inferred #{type_label(actual_union)})",
            span: method_span(ruby_method["span"]), path: path,
            extra: {
              "expected_type" => type_label(expected_return),
              "observed_type" => type_label(actual_union),
              "scope" => "return"
            }
          )
        else
          concrete_members(actual_union).each do |actual|
            next if concrete_compatible?(actual, expected_return)

            mismatches << rbs_mismatch(
              "return_type_mismatch", rbs_method["name"],
              "RBS return #{type_label(expected_return)} conflicts with inferred implementation return #{type_label(actual_union)}",
              span: method_span(ruby_method["span"]), path: path,
              extra: {
                "expected_type" => type_label(expected_return),
                "observed_type" => type_label(actual_union),
                "scope" => "return"
              }
            )
            break
          end
        end
      end
    end

    def check_callsites(ctx, rbs, mismatches, path:)
      tree = ctx[:tree]
      return unless tree

      declarations = rbs["declarations"] || {}
      walk_prism(tree) do |node, ancestors|
        next unless node_class_name(node) == "CallNode"

        name = node.name.to_s
        receiver = node.respond_to?(:receiver) ? node.receiver : nil
        target = resolve_callsite_target(node, receiver, name, ancestors, ctx, rbs)
        next if target.nil?

        owner_name, rbs_method = target
        rbs_params = Array(rbs_method["params"])
        positional = rbs_params.select { |param| %w[required optional].include?(param["kind"]) }
        args = call_arguments(node)
        keyword_elements = {}
        positional_args = []

        args.each do |arg|
          if node_class_name(arg) == "KeywordHashNode"
            Array(arg.respond_to?(:elements) ? arg.elements : []).each do |element|
              next unless node_class_name(element) == "AssocNode"

              key = element.respond_to?(:key) ? element.key : nil
              key_name = if node_class_name(key) == "SymbolNode" && key.respond_to?(:unescaped)
                           key.unescaped.to_s
                         elsif node_class_name(key) == "StringNode" && key.respond_to?(:unescaped)
                           key.unescaped.to_s
                         end
              keyword_elements[key_name] = element.respond_to?(:value) ? element.value : nil if key_name
            end
          else
            positional_args << arg
          end
        end

        if rbs_params.none? { |param| param["kind"] == "rest" } &&
           positional_args.length > positional.length
          mismatches << rbs_mismatch(
            "argument_count_mismatch", name,
            "call to #{owner_name}.#{name} passes #{positional_args.length} positional arguments but RBS declares #{positional.length}",
            span: node_span(node), path: path,
            extra: { "expected_count" => positional.length, "observed_count" => positional_args.length }
          )
        end

        positional_args.each_with_index do |arg, index|
          param = positional[index]
          break unless param

          actual = infer_expr(arg, {}, ctx, rbs)
          expected = param["type"]
          next if type_ambiguous?(expected) || type_ambiguous?(actual)

          check_argument_type(
            name, param, actual, expected, node_span(node), mismatches, path,
            "call argument ##{index + 1} to #{owner_name}.#{name}"
          )
        end

        keyword_elements.each do |key_name, value_node|
          param = rbs_params.find { |entry| entry["name"] == key_name && %w[keyword optional_keyword].include?(entry["kind"]) }
          next unless param

          actual = infer_expr(value_node, {}, ctx, rbs)
          expected = param["type"]
          next if type_ambiguous?(expected) || type_ambiguous?(actual)

          check_argument_type(
            name, param, actual, expected, node_span(node), mismatches, path,
            "keyword argument #{key_name}: to #{owner_name}.#{name}"
          )
        end
      end
    end

    def check_argument_type(method_name, param, actual, expected, span, mismatches, path, context_label)
      if nullable_type?(actual) && !nullable_type?(expected)
        mismatches << rbs_mismatch(
          "nilability_mismatch", method_name,
          "#{context_label}: nil argument conflicts with non-nullable RBS parameter #{param['name']} of type #{type_label(expected)}",
          span: span, path: path,
          extra: {
            "parameter" => param["name"],
            "expected_type" => type_label(expected),
            "observed_type" => type_label(actual),
            "scope" => "argument"
          }
        )
        return
      end

      concrete_members(actual).each do |member|
        next if concrete_compatible?(member, expected)

        mismatches << rbs_mismatch(
          "argument_type_mismatch", method_name,
          "#{context_label}: argument type #{type_label(actual)} conflicts with RBS parameter #{param['name']} of type #{type_label(expected)}",
          span: span, path: path,
          extra: {
            "parameter" => param["name"],
            "expected_type" => type_label(expected),
            "observed_type" => type_label(actual),
            "scope" => "argument"
          }
        )
        break
      end
    end

    def resolve_callsite_target(node, receiver, name, ancestors, ctx, rbs)
      declarations = rbs["declarations"] || {}
      if receiver && %w[ConstantReadNode ConstantPathNode].include?(node_class_name(receiver))
        const_name = receiver_constant(receiver)
        return nil unless const_name && declarations.key?(const_name)

        method = find_rbs_method(rbs, const_name, name, singleton: true)
        return [const_name, method] if method && !method["overloads"]

        return nil
      end

      if receiver.nil? || node_class_name(receiver) == "SelfNode"
        owner = owner_name_from_ancestors(ancestors)
        method = find_rbs_method(rbs, owner, name, singleton: node_class_name(receiver) == "SelfNode")
        return [owner, method] if method && !method["overloads"]

        # Bare calls in a class body/method can target a singleton module function.
        method = find_rbs_method(rbs, owner, name, singleton: true)
        return [owner, method] if method && !method["overloads"]
      end
      nil
    end

    # ---- Lightweight expression type inference ----------------------------

    def global_rbs_method_return(rbs, name, singleton:)
      matches = []
      (rbs["declarations"] || {}).each_value do |declaration|
        declaration["methods"].each_value do |method|
          next if method["overloads"]

          matches << method if method["name"] == name && method["singleton"] == singleton
        end
      end
      matches.length == 1 ? matches.first["return_type"] : nil
    end

    def rbs_return_for_receiver(rbs, receiver_type, name)
      return nil unless receiver_type.is_a?(Hash) && receiver_type["kind"] == "nominal"

      owner = receiver_type["name"].to_s
      method = find_rbs_method(rbs, owner, name, singleton: false)
      method["return_type"] if method && !method["overloads"]
    end

    def numeric_type?(type)
      concrete_members(type).any? do |member|
        %w[Integer Float Rational BigDecimal Numeric].include?(member["name"].to_s)
      end
    end

    def boolean_type?(type)
      concrete = concrete_members(type)
      !concrete.empty? && concrete.all? { |member| %w[bool TrueClass FalseClass].include?(member["name"].to_s) }
    end

    def wider_numeric(left, right)
      names = (concrete_members(left) + concrete_members(right)).map { |member| member["name"].to_s }
      return nominal_type("BigDecimal") if names.include?("BigDecimal")
      return nominal_type("Float") if names.include?("Float")
      return nominal_type("Rational") if names.include?("Rational")
      return nominal_type("Integer") if names.include?("Integer")

      nominal_type("Numeric")
    end

    def branch_statements(node)
      return nil if node.nil?

      if node.respond_to?(:statements) && node.statements
        node.statements
      elsif node_class_name(node) == "StatementsNode"
        node
      else
        node
      end
    end

    def infer_sequence(node_or_array, env, ctx, rbs)
      return nominal_type("nil") if node_or_array.nil?

      list = if node_or_array.is_a?(Array)
               node_or_array
             elsif node_class_name(node_or_array) == "StatementsNode"
               node_or_array.respond_to?(:body) ? Array(node_or_array.body) : []
             elsif node_or_array.respond_to?(:body) && node_or_array.body.is_a?(Array)
               node_or_array.body
             else
               [node_or_array]
             end
      local_env = env.dup
      result = nominal_type("nil")
      list.each do |statement|
        next if statement.nil?

        klass = node_class_name(statement)
        if %w[LocalVariableWriteNode LocalVariableOrWriteNode LocalVariableAndWriteNode].include?(klass)
          value = statement.respond_to?(:value) ? infer_expr(statement.value, local_env, ctx, rbs) : nominal_type("untyped")
          if statement.respond_to?(:name) && statement.name
            local_env[statement.name.to_s] = value
          end
          result = value
        else
          result = infer_expr(statement, local_env, ctx, rbs)
        end
      end
      result
    end

    def infer_expr(node, env, ctx, rbs)
      return nominal_type("nil") if node.nil?

      klass = node_class_name(node)
      case klass
      when "IntegerNode" then nominal_type("Integer")
      when "FloatNode" then nominal_type("Float")
      when "RationalNode" then nominal_type("Rational")
      when "StringNode", "InterpolatedStringNode" then nominal_type("String")
      when "SymbolNode", "InterpolatedSymbolNode" then nominal_type("Symbol")
      when "TrueNode", "FalseNode" then nominal_type("bool")
      when "NilNode" then nominal_type("nil")
      when "SelfNode" then nominal_type("self")
      when "LocalVariableReadNode"
        name = node.respond_to?(:name) ? node.name.to_s : ""
        env[name] || nominal_type("untyped")
      when "InstanceVariableReadNode" then nominal_type("untyped")
      when "ConstantReadNode", "ConstantPathNode"
        const_name = receiver_constant(node) || safe_slice(node).sub(/\A::/, "")
        nominal_type(const_name)
      when "ArrayNode" then nominal_type("Array")
      when "HashNode", "KeywordHashNode" then nominal_type("Hash")
      when "RegularExpressionNode", "InterpolatedRegularExpressionNode" then nominal_type("Regexp")
      when "LambdaNode" then nominal_type("Proc")
      when "ParenthesesNode"
        body = node.respond_to?(:body) ? node.body : nil
        infer_sequence(body, env, ctx, rbs)
      when "StatementsNode"
        infer_sequence(node, env, ctx, rbs)
      when "AndNode", "OrNode"
        left = infer_expr(node.respond_to?(:left) ? node.left : nil, env, ctx, rbs)
        right = infer_expr(node.respond_to?(:right) ? node.right : nil, env, ctx, rbs)
        if boolean_type?(left) && boolean_type?(right)
          nominal_type("bool")
        else
          make_union([left, right])
        end
      when "IfNode", "UnlessNode"
        then_type = infer_sequence(branch_statements(node.respond_to?(:statements) ? node.statements : nil), env, ctx, rbs)
        subsequent = if node.respond_to?(:subsequent)
                       node.subsequent
                     elsif node.respond_to?(:else_clause)
                       node.else_clause
                     end
        else_type = subsequent.nil? ? nominal_type("nil") : infer_expr(subsequent, env, ctx, rbs)
        make_union([then_type, else_type])
      when "ElseNode"
        statements = branch_statements(node.respond_to?(:statements) ? node.statements : nil)
        infer_sequence(statements, env, ctx, rbs)
      when "BeginNode"
        statements = node.respond_to?(:statements) ? node.statements : nil
        statements ? infer_sequence(statements, env, ctx, rbs) : nominal_type("untyped")
      when "ReturnNode"
        args = call_arguments(node)
        args.first ? infer_expr(args.first, env, ctx, rbs) : nominal_type("nil")
      when "CallNode"
        infer_call(node, env, ctx, rbs)
      else
        nominal_type("untyped")
      end
    end

    def infer_call(node, env, ctx, rbs)
      name = node.respond_to?(:name) ? node.name.to_s : ""
      receiver = node.respond_to?(:receiver) ? node.receiver : nil
      args = call_arguments(node)

      if receiver.nil?
        return nominal_type("never") if %w[raise fail].include?(name)
        return nominal_type(name) if %w[Integer Float String Array Hash Rational BigDecimal lambda proc].include?(name)

        found = global_rbs_method_return(rbs, name, singleton: true) ||
                global_rbs_method_return(rbs, name, singleton: false)
        return found if found

        return nominal_type("untyped")
      end

      receiver_type = infer_expr(receiver, env, ctx, rbs)
      case name
      when "+"
        other = args.first ? infer_expr(args.first, env, ctx, rbs) : nominal_type("untyped")
        if numeric_type?(receiver_type) && numeric_type?(other)
          wider_numeric(receiver_type, other)
        elsif concrete_members(receiver_type).any? { |member| member["name"] == "String" } &&
              concrete_members(other).any? { |member| member["name"] == "String" }
          nominal_type("String")
        elsif concrete_members(receiver_type).any? { |member| member["name"] == "Array" }
          nominal_type("Array")
        else
          receiver_type
        end
      when "-", "*", "/", "%", "**"
        other = args.first ? infer_expr(args.first, env, ctx, rbs) : nominal_type("untyped")
        if numeric_type?(receiver_type) && numeric_type?(other)
          wider_numeric(receiver_type, other)
        else
          receiver_type
        end
      when "==", "!=", "<", "<=", ">", ">=", "===", "=~", "!~", "!"
        nominal_type("bool")
      when "to_s", "inspect", "upcase", "downcase", "capitalize", "swapcase",
           "strip", "lstrip", "rstrip", "chomp", "reverse", "sub", "gsub", "tr"
        nominal_type("String")
      when "to_i" then nominal_type("Integer")
      when "to_f" then nominal_type("Float")
      when "to_r" then nominal_type("Rational")
      when "to_sym" then nominal_type("Symbol")
      when "length", "size", "bytesize", "count"
        nominal_type("Integer")
      when "empty?", "nil?", "include?", "between?", "start_with?", "end_with?",
           "match?", "positive?", "negative?", "zero?", "even?", "odd?",
           "valid_encoding?", "frozen?", "respond_to?", "is_a?", "kind_of?",
           "instance_of?", "eql?", "equal?"
        nominal_type("bool")
      when "abs", "floor", "ceil", "round", "truncate"
        numeric_type?(receiver_type) ? make_union(concrete_members(receiver_type)) : receiver_type
      when "now" then nominal_type("Time")
      when "today" then nominal_type("Date")
      when "new"
        const_name = receiver_constant(receiver)
        const_name ? nominal_type(const_name) : nominal_type("untyped")
      when "keys", "values", "to_a", "first", "last", "map", "select", "reject", "split"
        nominal_type("Array")
      when "to_h" then nominal_type("Hash")
      else
        rbs_return_for_receiver(rbs, receiver_type, name) || nominal_type("untyped")
      end
    end

    def return_argument(node)
      call_arguments(node).first
    end

    def collect_return_types(node, env, ctx, rbs, results = [])
      return results if node.nil?

      klass = node_class_name(node)
      if %w[DefNode ClassNode ModuleNode LambdaNode].include?(klass)
        return results
      end
      if klass == "ReturnNode"
        arg = return_argument(node)
        results << (arg ? infer_expr(arg, env, ctx, rbs) : nominal_type("nil"))
      end
      children = if node.respond_to?(:compact_child_nodes)
                   node.compact_child_nodes
                 elsif node.respond_to?(:child_nodes)
                   node.child_nodes.compact
                 else
                   []
                 end
      children.each { |child| collect_return_types(child, env, ctx, rbs, results) }
      results
    end

    def infer_method_return_types(ruby_method, ctx, rbs, env)
      body = ruby_method["__body_node"]
      return [nominal_type("nil")] if body.nil?

      returns = collect_return_types(body, env.dup, ctx, rbs, [])
      last = infer_sequence(branch_statements(body), env.dup, ctx, rbs)
      returns << last unless last.nil?
      returns = [nominal_type("nil")] if returns.empty?
      returns
    end

    def infer_return_types(ruby_method, ctx, rbs, env = {})
      infer_method_return_types(ruby_method, ctx, rbs, env)
    end

    # ---- Public analysis ---------------------------------------------------

    def status_from_diagnostics(diagnostics)
      return "rejected" if diagnostics.any? do |diag|
        diag["status"] == "rejected" || %w[rbs_mismatch parse_error].include?(diag["category"])
      end
      return "dynamic_blocked" if diagnostics.any? do |diag|
        diag["status"] == "dynamic_blocked" || diag["category"] == "dynamic"
      end
      return "unsupported" if diagnostics.any? { |diag| diag["status"] == "unsupported" }

      "supported"
    end

    def public_method(method)
      method.reject { |key, _value| key.to_s.start_with?("__") }
    end

    def analyze_source(source, path: "inline.rb", rbs: nil, rbs_path: nil)
      source = source.to_s
      ctx = scan_source(source, path: path)
      rbs_source = rbs.nil? ? nil : rbs.to_s
      rbs_provided = !rbs_source.nil? && !rbs_source.strip.empty?
      rbs_check_result = nil
      rbs_mismatches = []

      if rbs_provided
        rbs_check_result = check_rbs(source, rbs_source, path: path, rbs_path: rbs_path || path.sub(/\.rb\z/, ".rbs"))
        rbs_mismatches = Array(rbs_check_result["mismatches"])
        rbs_mismatches.each do |mismatch|
          span = mismatch["span"] || { "line" => nil, "column" => nil }
          span_source = mismatch["span_source"] || "ruby"
          add_diagnostic(
            ctx,
            category: "rbs_mismatch",
            kind: mismatch["kind"],
            name: mismatch["name"],
            status: "rejected",
            reason: mismatch["reason"],
            span: span,
            span_source: span_source,
            extra: {
              "mismatch" => mismatch,
              "expected_type" => mismatch["expected_type"],
              "observed_type" => mismatch["observed_type"]
            }.compact
          )
        end
      end

      diagnostics = ctx[:diagnostics]
      status = status_from_diagnostics(diagnostics)
      dynamic_features = ctx[:dynamic_features]
      exception_constructs = ctx[:exception_constructs]
      time_dependencies = ctx[:time_dependencies]
      boundaries = ctx[:boundaries]
      boundary_categories = (
        boundaries.map { |entry| entry["category"] } +
        (exception_constructs.empty? ? [] : ["exception"]) +
        (time_dependencies.empty? ? [] : ["time_dependency"])
      ).uniq

      classification = case status
                       when "supported" then "within_supported_subset"
                       when "dynamic_blocked" then "dynamic_outside_subset"
                       when "rejected"
                         diagnostics.any? { |diag| diag["category"] == "rbs_mismatch" } ?
                           "rbs_mismatch_rejected" : "rejected_parse_or_input"
                       else
                         boundary_categories.empty? ? "unsupported_outside_subset" : "deterministic_boundary_outside"
                       end
      reason = case status
               when "supported" then "supported_subset"
               when "dynamic_blocked" then "dynamic_ruby_feature_blocked"
               when "rejected"
                 diagnostics.any? { |diag| diag["category"] == "rbs_mismatch" } ?
                   "rbs_mismatch_detected" : "parse_or_input_rejected"
               else
                 boundary_categories.empty? ? "unsupported_syntax" : "deterministic_boundary_outside"
               end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => ANALYSIS_KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "subset_profile" => SUBSET_PROFILE,
        "status" => status,
        "accepted" => status == "supported",
        "reason" => reason,
        "path" => path,
        "parser" => ctx[:parser],
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "determinism" => {
          "classification" => classification,
          "deterministic" => status == "supported",
          "fixed_runtime_comparison_required" => !boundary_categories.empty?,
          "boundary_categories" => boundary_categories,
          "exception_construct_count" => exception_constructs.length,
          "time_dependency_count" => time_dependencies.length,
          "note" => "Dynamic Ruby, RBS mismatches, exceptions, time reads, BigDecimal/encoding/regexp/leap-day/timezone/Gem-version behavior are fail-closed and never accepted silently."
        },
        "methods" => ctx[:methods].map { |method| public_method(method) },
        "dynamic_features" => dynamic_features,
        "exception_constructs" => exception_constructs,
        "time_dependencies" => time_dependencies,
        "boundaries" => boundaries,
        "rbs_mismatches" => rbs_mismatches,
        "rbs" => if rbs_provided
                   {
                     "provided" => true,
                     "path" => rbs_path || path.sub(/\.rb\z/, ".rbs"),
                     "status" => rbs_check_result["status"],
                     "consistent" => rbs_check_result["consistent"],
                     "mismatch_count" => rbs_mismatches.length
                   }
                 else
                   { "provided" => false, "status" => "not_provided", "mismatch_count" => 0 }
                 end,
        "diagnostics" => diagnostics
      }
    end

    def analyze(source, path: "inline.rb", rbs: nil, rbs_path: nil)
      analyze_source(source, path: path, rbs: rbs, rbs_path: rbs_path)
    end

    def analyze_file(path, rbs_path: nil, root: nil)
      base = root ? File.expand_path(root) : Dir.pwd
      absolute = File.expand_path(path.to_s, base)
      raise MissingFile, "missing_file: #{path}" unless File.file?(absolute)

      source = File.read(absolute, encoding: "utf-8")
      rbs = nil
      rbs_relative = nil
      if rbs_path
        rbs_absolute = File.expand_path(rbs_path.to_s, base)
        raise MissingFile, "missing_file: #{rbs_path}" unless File.file?(rbs_absolute)

        rbs = File.read(rbs_absolute, encoding: "utf-8")
        rbs_relative = normalize_rel(rbs_path)
      end
      analyze_source(source, path: normalize_rel(path), rbs: rbs, rbs_path: rbs_relative)
    end

    # ---- Coverage accounting ----------------------------------------------

    def normalize_corpus(corpus, root: nil)
      base = root ? File.expand_path(root) : Dir.pwd
      if corpus.is_a?(Hash)
        corpus.map do |path, value|
          if value.is_a?(Hash)
            source = value["source"] || value[:source]
            rbs = value["rbs"] || value[:rbs]
            rbs_path = value["rbs_path"] || value[:rbs_path]
            raise InvalidInput, "corpus entry #{path} has no source" if source.nil?

            if rbs.nil? && rbs_path
              rbs_abs = File.expand_path(rbs_path.to_s, base)
              rbs = File.read(rbs_abs, encoding: "utf-8") if File.file?(rbs_abs)
            end
            rbs_path ||= rbs ? path.to_s.sub(/\.rb\z/, ".rbs") : nil
            {
              path: normalize_rel(path),
              source: source.to_s,
              rbs: rbs && rbs.to_s,
              rbs_path: rbs_path && normalize_rel(rbs_path)
            }
          else
            { path: normalize_rel(path), source: value.to_s, rbs: nil, rbs_path: nil }
          end
        end
      elsif corpus.is_a?(Array)
        corpus.each_with_index.map do |entry, index|
          case entry
          when String
            absolute = File.expand_path(entry, base)
            raise MissingFile, "missing_file: #{entry}" unless File.file?(absolute)

            source = File.read(absolute, encoding: "utf-8")
            rbs_abs = absolute.sub(/\.rb\z/, ".rbs")
            rbs = File.file?(rbs_abs) ? File.read(rbs_abs, encoding: "utf-8") : nil
            {
              path: normalize_rel(entry),
              source: source,
              rbs: rbs,
              rbs_path: rbs ? normalize_rel(entry.sub(/\.rb\z/, ".rbs")) : nil
            }
          when Hash
            path = entry["path"] || entry[:path] || "inline_#{index}.rb"
            normalized = normalize_corpus({ path => entry }, root: root)
            normalized.first
          else
            raise InvalidInput, "unsupported corpus entry #{entry.class}"
          end
        end
      else
        raise InvalidInput, "corpus must be a Hash or Array"
      end
    end

    def default_corpus
      {
        "neutral_pricing.rb" => {
          "source" => <<~RUBY,
            # frozen_string_literal: true

            module NeutralPricing
              def self.fee(amount)
                amount / 10 + (amount < 375 ? 5 : 3)
              end

              def self.approved?(role, amount)
                (role == 1 || role == 2) && amount >= 1 && amount <= 750
              end
            end
          RUBY
          "rbs" => <<~RBS
            module NeutralPricing
              def self.fee: (Integer amount) -> Integer
              def self.approved?: (Integer role, Integer amount) -> bool
            end
          RBS
        },
        "neutral_rbs_mismatch.rb" => {
          "source" => <<~RUBY,
            # frozen_string_literal: true

            module NeutralRbsMismatch
              def self.total(amount)
                return nil if amount.negative?

                amount + 1
              end
            end
          RUBY
          "rbs" => <<~RBS
            module NeutralRbsMismatch
              def self.total: (Integer amount) -> Integer
            end
          RBS
        },
        "neutral_dynamic.rb" => {
          "source" => <<~RUBY,
            # frozen_string_literal: true

            class NeutralDynamic
              def dispatch(name, value)
                public_send(name, value)
              end

              def method_missing(name, *args)
                0
              end

              define_method(:generated) { 1 }
            end
          RUBY
          "rbs" => nil
        },
        "neutral_boundary.rb" => {
          "source" => <<~RUBY,
            # frozen_string_literal: true

            require "date"

            module NeutralBoundary
              def self.today_key
                Date.today.strftime("%Y%m%d")
              end

              def self.safe_ratio(a, b)
                raise ArgumentError if b.zero?

                a / b
              rescue ZeroDivisionError
                0
              ensure
                nil
              end

              def self.broken_ratio
                1 / 0
              end
            end
          RUBY
          "rbs" => nil
        },
        "neutral_syntax_error.rb" => {
          "source" => <<~RUBY,
            module NeutralSyntaxError
              def self.broken(
            end
          RUBY
          "rbs" => nil
        }
      }
    end

    def span_contains?(outer, inner)
      return false unless outer.is_a?(Hash) && inner.is_a?(Hash)

      outer_start = outer["start_offset"]
      outer_end = outer["end_offset"]
      inner_start = inner["start_offset"]
      inner_end = inner["end_offset"]
      if [outer_start, outer_end, inner_start, inner_end].all? { |value| value.is_a?(Integer) }
        return inner_start >= outer_start && inner_end <= outer_end
      end

      outer_line = outer["line"] || outer["start_line"]
      inner_line = inner["line"] || inner["start_line"]
      return false unless outer_line.is_a?(Integer) && inner_line.is_a?(Integer)

      outer_end_line = outer["end_line"] || outer_line
      inner_line >= outer_line && inner_line <= outer_end_line
    end

    def unit_status_for(report, method, diagnostics)
      return "rejected" if report["diagnostics"].any? { |diag| diag["category"] == "parse_error" }

      relevant = diagnostics.select do |diag|
        diag["span_source"] == "ruby" && span_contains?(method["span"], diag["span"])
      end
      status_from_diagnostics(relevant)
    end

    def build_coverage_unit(id, path, kind, status, method, diagnostics)
      {
        "id" => id,
        "path" => path,
        "kind" => kind,
        "status" => status,
        "in_denominator" => true,
        "method" => method && {
          "owner" => method["owner"], "name" => method["name"],
          "singleton" => method["singleton"], "span" => method["span"]
        },
        "diagnostic_kinds" => diagnostics.map { |diag| diag["kind"] }.uniq,
        "source_spans" => diagnostics.map { |diag| diag["span"] }.compact
      }
    end

    def coverage(corpus = nil, root: nil)
      entries = normalize_corpus(corpus || default_corpus, root: root)
      raise InvalidInput, "corpus is empty" if entries.empty?

      reports = entries.map do |entry|
        analyze_source(
          entry[:source], path: entry[:path], rbs: entry[:rbs], rbs_path: entry[:rbs_path]
        )
      end

      units = []
      file_summaries = []
      reports.each do |report|
        path = report["path"]
        methods = Array(report["methods"])
        diagnostics = Array(report["diagnostics"])
        file_units = []

        if methods.empty?
          status = status_from_diagnostics(diagnostics)
          unit = build_coverage_unit("#{path}:(file)", path, "file", status, nil, diagnostics)
          units << unit
          file_units << unit
        else
          methods.each do |method|
            status = unit_status_for(report, method, diagnostics)
            relevant = diagnostics.select do |diag|
              diag["span_source"] == "ruby" && span_contains?(method["span"], diag["span"])
            end
            unit = build_coverage_unit(
              "#{path}:#{method['owner']}#{method['singleton'] ? '.' : '#'}#{method['name']}",
              path, "method", status, method, relevant
            )
            units << unit
            file_units << unit
          end

          outside_diagnostics = diagnostics.reject do |diag|
            diag["span_source"] == "ruby" &&
              methods.any? { |method| span_contains?(method["span"], diag["span"]) }
          end
          unless outside_diagnostics.empty?
            status = status_from_diagnostics(outside_diagnostics)
            unit = build_coverage_unit(
              "#{path}:(top_level)", path, "top_level", status, nil, outside_diagnostics
            )
            units << unit
            file_units << unit
          end
        end

        counts = COVERAGE_STATUSES.to_h { |status| [status, file_units.count { |unit| unit["status"] == status }] }
        file_summaries << {
          "path" => path,
          "parser" => report["parser"],
          "status" => report["status"],
          "accepted" => report["accepted"],
          "unit_count" => file_units.length,
          "counts" => counts,
          "excluded_count" => 0,
          "rbs_provided" => report.dig("rbs", "provided"),
          "determinism" => report.dig("determinism", "classification")
        }
      end

      counts = COVERAGE_STATUSES.to_h { |status| [status, units.count { |unit| unit["status"] == status }] }
      denominator = units.length
      rates = COVERAGE_STATUSES.to_h do |status|
        rate = denominator.zero? ? nil : (counts[status].to_f / denominator * 100.0).round(2)
        [status, rate]
      end
      supported_plus_partial = counts["supported"]

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => COVERAGE_KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "status" => denominator.zero? ? "unknown" : "measured",
        "measurement_complete" => denominator.positive?,
        "denominator" => denominator,
        "denominator_includes_unsupported" => true,
        "denominator_includes_rejected" => true,
        "denominator_includes_dynamic_blocked" => true,
        "excluded_count" => 0,
        "exclusion_policy" => "No unsupported, rejected, or dynamic_blocked method/file unit is excluded from the denominator.",
        "counts" => counts,
        "rates_percent" => rates,
        "supported_numerator" => supported_plus_partial,
        "supported_rate_percent" => denominator.zero? ? nil : rates["supported"],
        "file_count" => reports.length,
        "files" => file_summaries,
        "units" => units,
        "non_claims" => {
          "language_wide_equivalence" => false,
          "all_ruby_supported" => false,
          "unsupported_removed_from_denominator" => false,
          "scope_note" => "Coverage is limited to the listed neutral corpus and explicit pinned subset; every unsupported/rejected/dynamic_blocked unit remains in the denominator."
        }
      }
    end

    def classify_boundaries(source, path: "inline.rb")
      report = analyze_source(source, path: path)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_125_boundary_classification",
        "issue_id" => ISSUE_ID,
        "status" => report["status"],
        "accepted" => report["accepted"],
        "determinism" => report["determinism"],
        "exception_constructs" => report["exception_constructs"],
        "time_dependencies" => report["time_dependencies"],
        "boundaries" => report["boundaries"],
        "dynamic_features" => report["dynamic_features"],
        "diagnostics" => report["diagnostics"]
      }
    end
  end
end
