# frozen_string_literal: true

require "prism"

module RailsFormal
  # GEN-01.W1: conservative static RSpec syntax preparation for GEN-01.
  #
  # This module performs AST-based (Prism) source rewriting only.  It never
  # executes Ruby and never claims semantic equivalence.  It resolves a small,
  # explicitly bounded subset (simple literal `let`, `subject`, `is_expected`,
  # `described_class`, nested context scopes, and one-level local
  # `shared_examples` inclusion via `include_examples`) and records every
  # rewrite plus explicit exclusions for unresolved or dynamic constructs.
  module Gen01Syntax
    SCHEMA_VERSION = 1
    EXAMPLE_NAMES = %i[it specify example].freeze
    SKIPPED_EXAMPLE_NAMES = %i[xit xspecify xexample].freeze
    GROUP_NAMES = %i[describe context].freeze
    HOOK_NAMES = %i[before after around prepend_before append_before].freeze
    SHARED_DEF_NAMES = %i[shared_examples shared_examples_for shared_context].freeze
    SHARED_INCLUSION_NAMES = %i[include_examples it_behaves_like include_context].freeze
    SIMPLE_LITERAL_CLASSES = [
      Prism::IntegerNode, Prism::FloatNode, Prism::TrueNode, Prism::FalseNode,
      Prism::NilNode, Prism::StringNode, Prism::SymbolNode
    ].freeze
    LET_NAME_PATTERN = /\A[a-z_][a-zA-Z0-9_]*[?!]?\z/

    module_function

    def normalize(source)
      original = source.to_s
      source_text = original.dup
      parsed = Prism.parse(source_text)
      unless parsed.errors.empty?
        error = parsed.errors.first
        return {
          "source" => original,
          "changes" => [],
          "exclusions" => [{
            "line" => error.location&.start_line || 1,
            "reason" => "parse_error: #{parsed.errors.map(&:message).join('; ')}"
          }],
          "line_map" => original.empty? ? [] : (1..original.lines.length).to_a
        }
      end

      ctx = Context.new(source_text)
      state = State.new
      program = parsed.value
      statements = program&.statements

      collect_top_shared_definitions(statements, state)
      root_scope = build_scope(nil, nil, statements, ctx, state)
      process_statements(statements, root_scope, ctx, state, top_level: true)
      finalize_shared_definitions(ctx, state)

      normalized_source, line_map = apply_edits(source_text, ctx.edits)
      exclusions = ctx.exclusions.uniq.sort_by { |row| [row["line"], row["reason"]] }
      {
        "source" => normalized_source,
        "changes" => ctx.changes,
        "exclusions" => exclusions,
        "line_map" => line_map
      }
    end

    def empty_result(source, exclusions)
      {
        "source" => source,
        "changes" => [],
        "exclusions" => exclusions,
        "line_map" => source.empty? ? [] : (1..source.lines.length).to_a
      }
    end

    # ------------------------------------------------------------------
    # Scope / state
    # ------------------------------------------------------------------

    class Scope
      attr_reader :parent, :described_class, :lets, :subjects, :hooks, :defs

      def initialize(parent:, described_class:, lets:, subjects:, hooks:, defs:)
        @parent = parent
        @described_class = described_class
        @lets = lets
        @subjects = subjects
        @hooks = hooks
        @defs = defs
      end

      def lookup_let(name)
        return lets[name] if lets.key?(name)

        parent&.lookup_let(name)
      end

      def lookup_subject(name)
        return subjects[name] if subjects.key?(name)

        parent&.lookup_subject(name)
      end

      def def_shadow?(name)
        return true if defs.include?(name)

        parent ? parent.def_shadow?(name) : false
      end

      def effective_hooks
        inherited = parent ? parent.effective_hooks : []
        inherited + hooks
      end
    end

    class State
      attr_reader :top_defs, :defs_by_name, :top_def_node_ids, :used_defs

      def initialize
        @top_defs = []
        @defs_by_name = Hash.new { |h, k| h[k] = [] }
        @top_def_node_ids = {}
        @used_defs = {}
      end
    end

    class Context
      attr_reader :source, :edits, :changes, :exclusions

      def initialize(source)
        @source = source
        @edits = []
        @changes = []
        @exclusions = []
      end

      def add_edit(node, replacement, reason)
        loc = node.location
        original = loc.slice.to_s
        replacement = replacement.to_s
        return if original == replacement

        @edits << {
          start: loc.start_offset,
          end: loc.end_offset,
          replacement: replacement,
          line: loc.start_line,
          original: original,
          reason: reason
        }
        @changes << {
          "line" => loc.start_line,
          "original" => original,
          "replacement" => replacement,
          "reason" => reason
        }
      end

      def exclude(line, reason)
        @exclusions << { "line" => line, "reason" => reason }
      end
    end

    # ------------------------------------------------------------------
    # Shared definitions bookkeeping
    # ------------------------------------------------------------------

    def collect_top_shared_definitions(statements, state)
      return unless statements.is_a?(Prism::StatementsNode)

      statements.body.each do |stmt|
        next unless shared_definition_call?(stmt)

        state.top_def_node_ids[stmt.object_id] = true
        entry = shared_definition_info(stmt)
        state.top_defs << entry
        state.defs_by_name[entry[:name]] << entry if entry[:name]
      end
    end

    def shared_definition_call?(node)
      node.is_a?(Prism::CallNode) && SHARED_DEF_NAMES.include?(node.name) && rspec_receiver?(node.receiver)
    end

    def shared_definition_info(node)
      line = node.location.start_line
      args = node.arguments ? node.arguments.arguments : []
      name = nil
      if args.length == 1 && (args.first.is_a?(Prism::SymbolNode) || args.first.is_a?(Prism::StringNode))
        name = args.first.unescaped.to_s
      end
      entry = { node: node, name: name, line: line, valid: true, reason: nil, body: nil }
      invalid = lambda do |reason|
        entry[:valid] = false
        entry[:reason] ||= reason
      end

      invalid.call("shared_examples name is not a literal symbol or string") unless name
      unless args.length == 1
        invalid.call("shared_examples expects exactly one literal name argument")
      end
      block = node.block
      unless block.is_a?(Prism::BlockNode)
        invalid.call("shared_examples has no block")
        return entry
      end
      if block.parameters
        invalid.call("shared_examples block has parameters; args-dependent shared examples are not inlined")
      end
      body = block.body
      entry[:body] = body.is_a?(Prism::StatementsNode) ? body : nil
      if body && tree_has_call_named?(body, SHARED_INCLUSION_NAMES + SHARED_DEF_NAMES)
        invalid.call("shared_examples body contains nested inclusion or definition (one-level only)")
      end
      if node.name == :shared_context
        invalid.call("shared_context is not normalized; only shared_examples with include_examples is supported")
      end
      entry
    end

    def lookup_shared_definition(state, name)
      list = state.defs_by_name[name]
      return [nil, "local shared_examples `#{name}` is not defined"] if list.empty?
      return [nil, "local shared_examples `#{name}` is ambiguous (multiple definitions)"] if list.length > 1

      entry = list.first
      return [nil, entry[:reason] || "local shared_examples `#{name}` is not safe to inline"] unless entry[:valid]

      [entry, nil]
    end

    def finalize_shared_definitions(ctx, state)
      state.top_defs.each do |entry|
        node = entry[:node]
        name = entry[:name]
        used = state.used_defs[node.object_id]
        original = node.location.slice
        if used
          ctx.add_edit(node, "nil", "remove local shared_examples `#{name}` definition after inlining at include site")
          next
        end

        reason = if name && state.defs_by_name[name].length > 1
                   "local shared_examples `#{name}` is ambiguous (multiple definitions); definitions excluded"
                 elsif entry[:reason]
                   entry[:reason]
                 else
                   "local shared_examples `#{name}` is not included in this file; definition excluded from normalized source"
                 end
        ctx.exclude(entry[:line], reason)
        ctx.add_edit(node, "nil", "remove local shared_examples definition from executable normalized source")
        original
      end
    end

    # ------------------------------------------------------------------
    # Scope construction
    # ------------------------------------------------------------------

    def build_scope(parent, described_class, statements, ctx, state)
      lets = {}
      subjects = {}
      hooks = []
      defs = []
      return Scope.new(parent: parent, described_class: described_class, lets: lets, subjects: subjects, hooks: hooks, defs: defs) unless statements.is_a?(Prism::StatementsNode)

      statements.body.each do |stmt|
        if stmt.is_a?(Prism::DefNode)
          defs << stmt.name
          next
        end
        next unless stmt.is_a?(Prism::CallNode) && stmt.receiver.nil?

        case stmt.name
        when :let, :let!
          register_let(stmt, lets, hooks, ctx)
        when :subject, :subject!
          register_subject(stmt, subjects, hooks, ctx)
        when *HOOK_NAMES
          hooks << { name: stmt.name.to_s, line: stmt.location.start_line }
          ctx.exclude(stmt.location.start_line, "hook `#{stmt.name}` is not modeled; expectations in its scope are not normalized")
        end
      end

      Scope.new(parent: parent, described_class: described_class, lets: lets, subjects: subjects, hooks: hooks, defs: defs)
    end

    def definition_name(call_node)
      args = call_node.arguments ? call_node.arguments.arguments : []
      return [nil, false] unless args.length == 1

      arg = args.first
      unless arg.is_a?(Prism::SymbolNode) || arg.is_a?(Prism::StringNode)
        return [nil, false]
      end

      name = arg.unescaped.to_s
      return [nil, false] unless LET_NAME_PATTERN.match?(name)

      [name.to_sym, true]
    end

    def register_let(stmt, lets, hooks, ctx)
      line = stmt.location.start_line
      name, name_ok = definition_name(stmt)
      unless name_ok
        ctx.exclude(line, "let name is not a literal symbol or string; definition not normalized")
        return
      end
      unless stmt.block.is_a?(Prism::BlockNode)
        ctx.exclude(line, "let `#{name}` has no block; definition not normalized")
        mark_unsafe_let(lets, name, line, "let `#{name}` has no literal block")
        return
      end

      if stmt.name == :let!
        hooks << { name: "let!", line: line }
        ctx.exclude(line, "let! `#{name}` executes eagerly as a hook; definition and reads are excluded")
        mark_unsafe_let(lets, name, line, "let! `#{name}` executes eagerly and is not normalized")
        return
      end

      entry = if stmt.block.parameters
                { safe: false, reason: "let `#{name}` block has parameters", line: line }
              elsif stmt.block.body.is_a?(Prism::StatementsNode) &&
                    stmt.block.body.body.length == 1 &&
                    simple_literal_node?(stmt.block.body.body.first)
                value = stmt.block.body.body.first
                {
                  safe: true,
                  source: value.location.slice,
                  shape: (value.is_a?(Prism::IntegerNode) || value.is_a?(Prism::TrueNode) || value.is_a?(Prism::FalseNode)) ? :primitive_literal : :literal,
                  integer: value.is_a?(Prism::IntegerNode),
                  line: line
                }
              else
                { safe: false, reason: "let `#{name}` body is not a simple literal", line: line }
              end

      entry = entry.merge(safe: false, reason: "duplicate let `#{name}` definition in same scope") if lets.key?(name)
      lets[name] = entry
      ctx.exclude(line, entry[:reason]) unless entry[:safe]
    end

    def mark_unsafe_let(lets, name, line, reason)
      if lets.key?(name)
        lets[name] = { safe: false, reason: "duplicate let `#{name}` definition in same scope", line: line }
      else
        lets[name] = { safe: false, reason: reason, line: line }
      end
    end

    def register_subject(stmt, subjects, hooks, ctx)
      line = stmt.location.start_line
      args = stmt.arguments ? stmt.arguments.arguments : []
      name = nil
      name_valid = true
      if args.length == 1
        if args.first.is_a?(Prism::SymbolNode) || args.first.is_a?(Prism::StringNode)
          candidate = args.first.unescaped.to_s
          if LET_NAME_PATTERN.match?(candidate)
            name = candidate.to_sym
          else
            name_valid = false
          end
        else
          name_valid = false
        end
      elsif args.length > 1
        name_valid = false
      end

      keys = [:subject]
      keys << name if name

      if stmt.name == :subject!
        hooks << { name: "subject!", line: line }
        ctx.exclude(line, "subject! executes eagerly as a hook; definition and reads are excluded")
        register_subject_entry(subjects, keys, { safe: false, reason: "subject! executes eagerly and is not normalized", line: line })
        return
      end

      unless name_valid
        ctx.exclude(line, "subject name is dynamic or not a literal symbol or string")
        register_subject_entry(subjects, [:subject], { safe: false, reason: "subject name is dynamic", line: line })
        return
      end

      entry = if !stmt.block.is_a?(Prism::BlockNode)
                { safe: false, reason: "subject has no block", line: line }
              elsif stmt.block.parameters
                { safe: false, reason: "subject block has parameters", line: line }
              elsif stmt.block.body.is_a?(Prism::StatementsNode) && stmt.block.body.body.length == 1
                { safe: true, node: stmt.block.body.body.first, line: line }
              else
                { safe: false, reason: "subject body is not a single expression", line: line }
              end
      register_subject_entry(subjects, keys, entry)
      ctx.exclude(line, entry[:reason]) unless entry[:safe]
    end

    def register_subject_entry(subjects, keys, entry)
      duplicate = keys.any? { |key| subjects.key?(key) }
      entry = entry.merge(safe: false, reason: "duplicate subject definition in same scope") if duplicate
      keys.each { |key| subjects[key] = entry }
    end

    def simple_literal_node?(node)
      SIMPLE_LITERAL_CLASSES.any? { |klass| node.is_a?(klass) } && node.location.slice.to_s.lines.length == 1
    end

    # ------------------------------------------------------------------
    # Statement processing
    # ------------------------------------------------------------------

    def process_statements(statements, scope, ctx, state, top_level: false)
      return unless statements.is_a?(Prism::StatementsNode)

      statements.body.each do |stmt|
        if shared_definition_call?(stmt)
          if top_level && state.top_def_node_ids[stmt.object_id]
            next
          end
          ctx.exclude(stmt.location.start_line, "shared_examples definition inside a group is not inlined; definition excluded")
          ctx.add_edit(stmt, "nil", "remove nested shared_examples definition from normalized source")
          next
        end

        next unless stmt.is_a?(Prism::CallNode)

        if group_call?(stmt)
          process_group(stmt, scope, ctx, state)
        elsif example_call?(stmt)
          process_example(stmt, scope, ctx, state)
        elsif inclusion_call?(stmt)
          process_inclusion(stmt, scope, ctx, state)
        elsif stmt.receiver.nil? && ([:let, :let!].include?(stmt.name) || [:subject, :subject!].include?(stmt.name) || HOOK_NAMES.include?(stmt.name))
          # Already accounted for while building the scope.
          next
        elsif expectation_call?(stmt)
          ctx.exclude(stmt.location.start_line, "expectation is outside an example block; left for Gen01 exclusion")
        end
      end
    end

    def group_call?(node)
      node.is_a?(Prism::CallNode) && GROUP_NAMES.include?(node.name) &&
        rspec_receiver?(node.receiver) && node.block.is_a?(Prism::BlockNode)
    end

    def rspec_receiver?(node)
      return true if node.nil?
      return true if node.is_a?(Prism::ConstantReadNode) && node.name == :RSpec

      node.is_a?(Prism::ConstantPathNode) && node.location.slice.to_s.delete_prefix("::") == "RSpec"
    end

    def example_call?(node)
      return false unless node.is_a?(Prism::CallNode) && node.receiver.nil?
      return false unless (EXAMPLE_NAMES + SKIPPED_EXAMPLE_NAMES).include?(node.name)

      node.block.is_a?(Prism::BlockNode)
    end

    def inclusion_call?(node)
      node.is_a?(Prism::CallNode) && SHARED_INCLUSION_NAMES.include?(node.name) && rspec_receiver?(node.receiver)
    end

    def expectation_call?(node)
      return false unless node.is_a?(Prism::CallNode) && %i[to not_to to_not].include?(node.name)

      receiver = node.receiver
      receiver.is_a?(Prism::CallNode) && receiver.receiver.nil? &&
        (receiver.name == :expect || receiver.name == :is_expected)
    end

    def group_described_class(node, parent_scope)
      return parent_scope&.described_class if node.name == :context

      args = node.arguments ? node.arguments.arguments : []
      return parent_scope&.described_class if args.empty?

      first = args.first
      constant = constant_path_source(first)
      return constant if constant

      if first.is_a?(Prism::StringNode) || first.is_a?(Prism::SymbolNode)
        parent_scope&.described_class
      else
        nil
      end
    end

    def process_group(node, scope, ctx, state)
      described = group_described_class(node, scope)
      body = node.block&.body
      return unless body.is_a?(Prism::StatementsNode)

      child = build_scope(scope, described, body, ctx, state)
      process_statements(body, child, ctx, state, top_level: false)
    end

    def process_inclusion(node, scope, ctx, state)
      unless node.name == :include_examples && node.receiver.nil?
        ctx.exclude(node.location.start_line, "shared example inclusion `#{node.name}` is outside one-level include_examples normalization")
        return
      end
      if node.block
        ctx.exclude(node.location.start_line, "include_examples with a block is not normalized")
        return
      end
      args = node.arguments ? node.arguments.arguments : []
      unless args.length == 1 && (args.first.is_a?(Prism::StringNode) || args.first.is_a?(Prism::SymbolNode))
        ctx.exclude(node.location.start_line, "include_examples name is not a literal symbol or string")
        return
      end
      name = args.first.unescaped.to_s
      entry, reason = lookup_shared_definition(state, name)
      unless entry
        ctx.exclude(node.location.start_line, reason)
        return
      end

      body = entry[:body]
      if body
        local_ctx = Context.new(ctx.source)
        child_scope = build_scope(scope, scope.described_class, body, local_ctx, state)
        process_statements(body, child_scope, local_ctx, state, top_level: false)
        rendered = apply_edits_to_node_slice(ctx.source, body, local_ctx.edits)
        ctx.changes.concat(local_ctx.changes)
        ctx.exclusions.concat(local_ctx.exclusions)
      else
        rendered = "nil"
      end
      rendered = "nil" if rendered.strip.empty?
      ctx.add_edit(node, rendered, "inline local shared_examples `#{name}` at include site")
      state.used_defs[entry[:node].object_id] = true
    end

    # ------------------------------------------------------------------
    # Examples
    # ------------------------------------------------------------------

    def process_example(node, scope, ctx, state)
      return unless EXAMPLE_NAMES.include?(node.name)
      return if skipped_example?(node)
      return if metadata_conditional?(node)

      body = node.block&.body
      return unless body.is_a?(Prism::StatementsNode)

      hooks = scope.effective_hooks
      unless hooks.empty?
        description = hooks.map { |h| "#{h[:name]}@L#{h[:line]}" }.join(",")
        body.body.each do |stmt|
          next unless expectation_call?(stmt)

          ctx.add_edit(stmt, "nil", "exclude expectation: enclosing scope has hook(s) #{description}")
          ctx.exclude(stmt.location.start_line, "expectation excluded because enclosing scope has hook(s) #{description}")
        end
        return
      end

      body.body.each do |stmt|
        if expectation_call?(stmt)
          process_expectation(stmt, scope, ctx, state)
        else
          nested_expectation_calls(stmt).each do |nested|
            ctx.exclude(nested.location.start_line, "expectation is not a direct example statement; not normalized")
          end
        end
      end
    end

    def skipped_example?(node)
      return true unless EXAMPLE_NAMES.include?(node.name)

      tree_has_call_named?(node.block, %i[pending skip])
    end

    def metadata_conditional?(node)
      args = node.arguments ? node.arguments.arguments : []
      keyword_hashes = args.select { |arg| arg.is_a?(Prism::KeywordHashNode) }
      keyword_hashes.any? do |hash|
        hash.elements.any? do |element|
          if element.respond_to?(:key) && element.key
            %w[if unless skip pending].include?(element.key.slice.to_s.delete(":"))
          else
            true
          end
        end
      end
    end

    def nested_expectation_calls(node)
      result = []
      collect_expectation_calls(node, result)
      result
    end

    def collect_expectation_calls(node, result)
      return unless node

      if expectation_call?(node)
        result << node
        return
      end
      node.compact_child_nodes.each { |child| collect_expectation_calls(child, result) }
    end

    def tree_has_call_named?(node, names)
      return false unless node

      stack = [node]
      until stack.empty?
        current = stack.pop
        return true if current.is_a?(Prism::CallNode) && names.include?(current.name)

        current.compact_child_nodes.each { |child| stack << child }
      end
      false
    end

    # ------------------------------------------------------------------
    # Expectations
    # ------------------------------------------------------------------

    def process_expectation(to_node, scope, ctx, state)
      receiver = to_node.receiver
      is_expected = receiver.name == :is_expected
      expect_shape = receiver.name == :expect

      unless to_node.arguments && to_node.arguments.arguments.length == 1 && !to_node.block
        ctx.exclude(to_node.location.start_line, "unsupported #{receiver.name} expectation shape; not normalized")
        return
      end
      matcher = to_node.arguments.arguments.first
      eq_matcher = matcher.is_a?(Prism::CallNode) && matcher.name == :eq && matcher.receiver.nil? &&
                   !matcher.block && matcher.arguments && matcher.arguments.arguments.length == 1

      if is_expected
        unless receiver.arguments.nil? && !receiver.block
          ctx.exclude(to_node.location.start_line, "unsupported is_expected receiver shape; not normalized")
          return
        end
        subject_result = resolve_subject(:subject, scope, [], ctx.source)
        if !subject_result[:ok]
          target_result = subject_result
        else
          edit = {
            node: receiver,
            replacement: "expect(#{subject_result[:text]})",
            reason: "expand is_expected with local subject defined at line #{subject_result[:line]}"
          }
          target_result = subject_result.merge(edits: [edit])
        end
      elsif expect_shape
        expect_args = receiver.arguments ? receiver.arguments.arguments : []
        unless receiver.receiver.nil? && !receiver.block && expect_args.length == 1
          ctx.exclude(to_node.location.start_line, "unsupported expect shape; not normalized")
          return
        end
        target_node = expect_args.first
        target_result = resolve_expr(target_node, scope, [], ctx.source)
      else
        return
      end

      unless eq_matcher
        unless target_result[:ok]
          ctx.exclude(to_node.location.start_line, "target is unresolved or dynamic: #{target_result[:reason]}")
        end
        return
      end

      unless target_result[:ok]
        neutralize_expectation(ctx, to_node, "target is unresolved or dynamic: #{target_result[:reason]}")
        return
      end

      classification, reason = classify_target(target_result)
      if classification == :bad
        neutralize_expectation(ctx, to_node, reason)
        return
      end

      target_result[:edits].each do |edit|
        ctx.add_edit(edit[:node], edit[:replacement], edit[:reason])
      end
      if classification == :nonliteral
        ctx.exclude(to_node.location.start_line, "target argument is not a literal; expectation kept for Gen01 exclusion")
      end

      expected_node = matcher.arguments.arguments.first
      expected_result = resolve_expr(expected_node, scope, [], ctx.source)
      if !expected_result[:ok]
        ctx.exclude(expected_node.location.start_line, "expected value is unresolved or dynamic: #{expected_result[:reason]}")
      else
        expected_result[:edits].each do |edit|
          ctx.add_edit(edit[:node], edit[:replacement], edit[:reason])
        end
        unless [:primitive_literal, :literal, :arithmetic_literal].include?(expected_result[:shape])
          ctx.exclude(expected_node.location.start_line, "expected value is not a literal (#{expected_result[:shape]})")
        end
      end
    end

    def classify_target(result)
      case result[:shape]
      when :call_on_constant
        result[:nonliteral] ? [:nonliteral, nil] : [:direct, nil]
      when :primitive_literal, :literal, :constant
        [:resolved_noncall, nil]
      when :arithmetic_literal
        [:bad, "target is an arithmetic literal, not a direct constant method call"]
      when :call_chain
        [:bad, "target is a call chain, not a direct constant method call"]
      else
        [:bad, "target is not a direct constant method call"]
      end
    end

    def neutralize_expectation(ctx, to_node, reason)
      ctx.add_edit(to_node, "nil", "exclude expectation: #{reason}")
      ctx.exclude(to_node.location.start_line, "expectation excluded: #{reason}")
    end

    # ------------------------------------------------------------------
    # Expression resolution
    # ------------------------------------------------------------------

    def ok_result(shape, edits: [], nonliteral: false, integer: false, text: nil, line: nil)
      { ok: true, shape: shape, reason: nil, edits: edits, nonliteral: nonliteral, integer: integer, text: text, line: line }
    end

    def fail_result(reason)
      { ok: false, shape: nil, reason: reason, edits: [], nonliteral: false, integer: false, text: nil, line: nil }
    end

    def literal_shape?(shape)
      [:primitive_literal, :literal, :arithmetic_literal].include?(shape)
    end

    def first_failure(results)
      failed = results.find { |r| !r[:ok] }
      failed ? failed[:reason] : nil
    end

    def resolve_expr(node, scope, stack, source)
      case node
      when Prism::IntegerNode
        ok_result(:primitive_literal, integer: true)
      when Prism::TrueNode, Prism::FalseNode
        ok_result(:primitive_literal)
      when Prism::FloatNode, Prism::NilNode, Prism::StringNode, Prism::SymbolNode, Prism::RegularExpressionNode
        ok_result(:literal)
      when Prism::ConstantReadNode
        ok_result(:constant)
      when Prism::ConstantPathNode
        constant_path_source(node) ? ok_result(:constant) : fail_result("unsupported constant path")
      when Prism::ArrayNode
        if node.elements.any? { |element| element.is_a?(Prism::SplatNode) }
          return fail_result("array literal contains splat")
        end
        results = node.elements.map { |element| resolve_expr(element, scope, stack, source) }
        return fail_result(first_failure(results)) unless results.all? { |r| r[:ok] }

        ok_result(:literal, edits: results.flat_map { |r| r[:edits] }, nonliteral: results.any? { |r| !literal_shape?(r[:shape]) })
      when Prism::HashNode
        results = []
        node.elements.each do |element|
          return fail_result("hash literal contains splat") unless element.is_a?(Prism::AssocNode)

          results << resolve_expr(element.key, scope, stack, source)
          results << resolve_expr(element.value, scope, stack, source)
        end
        return fail_result(first_failure(results)) unless results.all? { |r| r[:ok] }

        ok_result(:literal, edits: results.flat_map { |r| r[:edits] }, nonliteral: results.any? { |r| !literal_shape?(r[:shape]) })
      when Prism::ParenthesesNode
        body = node.body
        unless body.is_a?(Prism::StatementsNode) && body.body.length == 1
          return fail_result("unsupported parenthesized expression")
        end
        resolve_expr(body.body.first, scope, stack, source)
      when Prism::CallNode
        resolve_call_expr(node, scope, stack, source)
      when Prism::LocalVariableReadNode
        fail_result("local variable `#{node.name}` is not a literal (shadowed)")
      when Prism::InstanceVariableReadNode
        fail_result("instance variable `#{node.name}` is not a literal")
      when Prism::GlobalVariableReadNode
        fail_result("global variable `#{node.name}` is not a literal")
      when Prism::ClassVariableReadNode
        fail_result("class variable `#{node.name}` is not a literal")
      when Prism::SelfNode
        fail_result("self is not a static literal")
      else
        fail_result("unsupported expression #{node.class.name.to_s.split('::').last}")
      end
    end

    def resolve_call_expr(node, scope, stack, source)
      return fail_result("call `#{node.name}` has a block") if node.block

      raw_args = node.arguments ? node.arguments.arguments : []
      if raw_args.any? { |arg| arg.is_a?(Prism::SplatNode) || arg.is_a?(Prism::KeywordHashNode) || arg.is_a?(Prism::BlockArgumentNode) }
        return fail_result("call `#{node.name}` has dynamic argument syntax")
      end

      receiver = node.receiver
      if receiver.nil?
        if node.name == :described_class
          return fail_result("described_class with arguments is not supported") unless raw_args.empty?
          cls = scope.described_class
          unless cls.is_a?(String) && !cls.empty?
            return fail_result("described_class has no enclosing constant describe group")
          end
          return ok_result(:constant, edits: [{
            node: node, replacement: cls, reason: "substitute described_class from enclosing describe"
          }])
        end
        return fail_result("is_expected is not a value expression") if node.name == :is_expected
        return fail_result("local method `#{node.name}` shadows let/subject") if scope.def_shadow?(node.name)
        return fail_result("call `#{node.name}` has arguments but is not a known helper") unless raw_args.empty?

        subject_entry = scope.lookup_subject(node.name)
        if subject_entry
          subject_result = resolve_subject(node.name, scope, stack, source)
          return fail_result(subject_result[:reason]) unless subject_result[:ok]

          return ok_result(
            subject_result[:shape],
            edits: [{
              node: node,
              replacement: subject_result[:text],
              reason: "inline subject `#{node.name}` defined at line #{subject_result[:line]}"
            }],
            nonliteral: subject_result[:nonliteral],
            integer: subject_result[:integer]
          )
        end

        let_entry = scope.lookup_let(node.name)
        if let_entry
          unless let_entry[:safe]
            return fail_result(let_entry[:reason] || "let `#{node.name}` is not a simple literal")
          end

          return ok_result(
            let_entry[:shape],
            edits: [{
              node: node,
              replacement: let_entry[:source],
              reason: "substitute simple literal let `#{node.name}`"
            }],
            integer: let_entry[:integer]
          )
        end

        return fail_result("unresolved receiverless call `#{node.name}`")
      end

      rec = resolve_expr(receiver, scope, stack, source)
      return fail_result(rec[:reason]) unless rec[:ok]

      arg_results = raw_args.map { |arg| resolve_expr(arg, scope, stack, source) }
      return fail_result(first_failure(arg_results)) unless arg_results.all? { |r| r[:ok] }

      edits = rec[:edits] + arg_results.flat_map { |r| r[:edits] }
      if %i[+ - * **].include?(node.name) && rec[:integer] && arg_results.length == 1 && arg_results.first[:integer]
        return ok_result(:arithmetic_literal, edits: edits, integer: true)
      end

      case rec[:shape]
      when :constant
        nonliteral = arg_results.any? { |r| !literal_shape?(r[:shape]) }
        ok_result(:call_on_constant, edits: edits, nonliteral: nonliteral)
      when :call_on_constant
        ok_result(:call_chain, edits: edits, nonliteral: true)
      else
        fail_result("call `#{node.name}` receiver is not a constant")
      end
    end

    def constant_path_source(node)
      case node
      when Prism::ConstantReadNode
        node.location.slice
      when Prism::ConstantPathNode
        return node.location.slice if node.parent.nil?

        parent_source = constant_path_source(node.parent)
        parent_source ? node.location.slice : nil
      end
    end

    def resolve_subject(name, scope, stack, source)
      return fail_result("local method `#{name}` shadows subject") if scope.def_shadow?(name)

      entry = scope.lookup_subject(name)
      return fail_result("subject `#{name}` is not defined in scope") unless entry
      return fail_result(entry[:reason] || "subject `#{name}` is not a simple expression") unless entry[:safe]

      key = [:subject, entry[:node].object_id]
      return fail_result("cyclic subject reference `#{name}`") if stack.include?(key)

      internal = resolve_expr(entry[:node], scope, stack + [key], source)
      return fail_result(internal[:reason]) unless internal[:ok]

      text = apply_edits_to_node_slice(source, entry[:node], internal[:edits])
      ok_result(internal[:shape], nonliteral: internal[:nonliteral], integer: internal[:integer], text: text, line: entry[:line])
    end

    def apply_edits_to_node_slice(source, node, edits)
      bytes = source.b
      base = node.location.start_offset
      finish = node.location.end_offset
      if edits.empty?
        return bytes.byteslice(base, finish - base).to_s.force_encoding(source.encoding)
      end

      ranges = edits.map do |edit|
        if edit[:node]
          { start: edit[:node].location.start_offset, end: edit[:node].location.end_offset, replacement: edit[:replacement].to_s }
        else
          { start: edit[:start], end: edit[:end], replacement: edit[:replacement].to_s }
        end
      end
      sorted = ranges.sort_by { |edit| edit[:start] }
      out = +"".b
      cursor = base
      sorted.each do |edit|
        start_offset = edit[:start]
        end_offset = edit[:end]
        raise ArgumentError, "edit outside expression node" if start_offset < base || end_offset > finish || start_offset < cursor

        out << bytes.byteslice(cursor, start_offset - cursor)
        out << edit[:replacement].b
        cursor = end_offset
      end
      out << bytes.byteslice(cursor, finish - cursor)
      out.force_encoding(source.encoding)
    end

    # ------------------------------------------------------------------
    # Byte-level edit application and line_map
    # ------------------------------------------------------------------

    def apply_edits(source, edits)
      return [source.dup, source.empty? ? [] : (1..source.lines.length).to_a] if edits.empty?

      bytes = source.b
      sorted = edits.sort_by { |edit| [edit[:start], edit[:end]] }
      sorted.each_cons(2) do |left, right|
        raise ArgumentError, "overlapping normalization edits" if right[:start] < left[:end]
      end

      out = +"".b
      line_map = [1]
      cursor = 0
      orig_line = 1
      sorted.each do |edit|
        unchanged = bytes.byteslice(cursor, edit[:start] - cursor).to_s
        orig_line = append_unchanged(out, line_map, unchanged, orig_line)
        replaced = bytes.byteslice(edit[:start], edit[:end] - edit[:start]).to_s
        append_replacement(out, line_map, edit[:replacement].to_s, edit[:line])
        orig_line += replaced.count("\n")
        cursor = edit[:end]
      end
      tail = bytes.byteslice(cursor, bytes.bytesize - cursor).to_s
      append_unchanged(out, line_map, tail, orig_line)

      result = out.force_encoding(source.encoding)
      line_count = result.lines.length
      line_map = line_map.first(line_count)
      line_map << (line_map.last || 1) while line_map.length < line_count
      [result, line_map]
    end

    def append_unchanged(out, line_map, text, orig_line)
      text.b.each_byte do |byte|
        out << byte.chr
        if byte == 10
          orig_line += 1
          line_map << orig_line
        end
      end
      orig_line
    end

    def append_replacement(out, line_map, text, source_line)
      text.b.each_byte do |byte|
        out << byte.chr
        line_map << source_line if byte == 10
      end
    end
  end
end
